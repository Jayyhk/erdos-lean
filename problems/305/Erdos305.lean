import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos305

/-
# Erdős Problem 305

For integers $1\leq a<b$ let $D(a,b)$ be the minimal value of $n_k$ such that there exist integers
$1\leq n_1<\cdots <n_k$ with
\[\frac{a}{b}=\frac{1}{n_1}+\cdots+\frac{1}{n_k}.\]
Estimate $D(b)=\max_{1\leq a<b}D(a,b)$. Is it true that
\[D(b) \ll b(\log b)^{1+o(1)}?\]

The answer is **yes**, by Yokota (improved by Liu and Sawhney): `erdos_305` proves $D(b) \leq C\, b
(\log b)^{1 + \delta(b)}$ for all large $b$, with $\delta(b) \to 0$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos305.lean`), with Codex and GPT-5.6
Sol as formal authors; the 46 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_305` does not depend on have been removed.
-/
/-! ### Upstream module `Util/PolynomialEgyptianSums.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 283.
https://www.erdosproblems.com/forum/thread/283

Informal authors:
- GPT-5.5 Pro
- Liam Price

Formal authors:
- Opus 4.7
- GPT-5.5 Pro
- Pawan Sasanka Ammanamanchi

URLs:
- https://www.erdosproblems.com/forum/thread/283#post-6290
- https://www.overleaf.com/read/gdmnffbshxsq#ef2000
- https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P283/Proof_flat.lean
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/283.lean
- https://raw.githubusercontent.com/Shashi456/erdos-formalizations/refs/heads/main/Erdos/P283/Proof_flat.lean
-/
/-
**STANDALONE FLAT BUNDLE** of Erdős Problems #283 + #351 — POLYNOMIAL EGYPTIAN SUMS.

This file concatenates the P283-local RSG proof plus the 10-module P283/P351 development.
It is intended as a one-file snapshot: one `import Mathlib`, no project-local imports.

Trust boundary (verify with `#print axioms` at the bottom):
  Mathlib core (propext, Classical.choice, Quot.sound)

The May 3 2026 proof (GPT-5.5 Pro, cleaned up by Liam Price; Kevin Barreto
noticed #351 follows) — see proof.pdf.
-/

/-! =============================================================
    Section from: Erdos/P283/RSG/CompleteSequences.lean
    ============================================================= -/

/-
Copyright (c) 2026

Basic complete-sequence infrastructure for Graham's theorem on complete
sequences of polynomial values.
-/

namespace Erdos.P283.RSG

/-! ## Finite subset sums -/

/-- Finite `0/1` subset sums of an integer sequence. This is Graham's `P(S)`. -/
def FS (s : ℕ → ℤ) : Set ℤ :=
  {x | ∃ I : Finset ℕ, x = ∑ i ∈ I, s i}

/-- Finite `0/1` subset sums of `s` using only indices from `A`. -/
def FSOf (s : ℕ → ℤ) (A : Finset ℕ) : Set ℤ :=
  {x | ∃ I : Finset ℕ, I ⊆ A ∧ x = ∑ i ∈ I, s i}

/-- Finite subset sums of `s` contain every residue class modulo `m`. -/
def CoversResidues (s : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ r : ZMod m, ∃ x ∈ FS s, ((x : ℤ) : ZMod m) = r

/-! ## Elementary API for `FS` and `SignedFS` -/

/-! ## Simple sequence combinators -/

/-! ## Residue-cover API -/

lemma zmod_addSubgroup_eq_top_of_one_mem {m : ℕ} [NeZero m]
    {H : AddSubgroup (ZMod m)}
    (h1 : (1 : ZMod m) ∈ H) :
    H = ⊤ := by
  apply eq_top_iff.mpr
  intro x _hx
  have hxval : x.val • (1 : ZMod m) ∈ H := H.nsmul_mem h1 x.val
  simpa [ZMod.natCast_zmod_val] using hxval

/-! ### Finite Bezout helpers for residue generation -/

/-- If all residue classes are covered by arbitrary finite subset sums, then a
single finite prefix already contains witnesses for every residue class. -/
lemma CoversResidues.exists_prefix {S : ℕ → ℤ} {m : ℕ}
    [Finite (ZMod m)] (hcov : CoversResidues S m) :
    ∃ N : ℕ, ∀ r : ZMod m,
      ∃ x ∈ FSOf S (Finset.range N), ((x : ℤ) : ZMod m) = r := by
  let := Fintype.ofFinite (ZMod m)
  classical
  let x : ZMod m → ℤ := fun r => Classical.choose (hcov r)
  have hx : ∀ r : ZMod m, x r ∈ FS S ∧ ((x r : ℤ) : ZMod m) = r := by
    intro r
    exact Classical.choose_spec (hcov r)
  let I : ZMod m → Finset ℕ := fun r => Classical.choose (hx r).1
  have hI_sum : ∀ r : ZMod m, x r = ∑ i ∈ I r, S i := by
    intro r
    exact Classical.choose_spec (hx r).1
  let A : Finset ℕ := Finset.univ.biUnion I
  refine ⟨A.sup id + 1, ?_⟩
  intro r
  refine ⟨x r, ?_, (hx r).2⟩
  refine ⟨I r, ?_, hI_sum r⟩
  intro i hi
  rw [Finset.mem_range]
  have hiA : i ∈ A := by
    change i ∈ Finset.univ.biUnion I
    rw [Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, hi⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (s := A) (f := id) hiA)

/-! ## First Sigma-sequence lemma -/

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialDifferences.lean
    ============================================================= -/

/-
Copyright (c) 2026

Finite-difference operators used in Graham's proof of complete polynomial
sequences.
-/

namespace Erdos.P283.RSG

/-! ## Graham's fourth-step difference operator -/

/-! ## Elementary structure of the `Delta` expansion -/

/-! ## Standard forward-difference helpers from Mathlib -/

/-! ## Polynomial ratio limits -/

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialResidues.lean
    ============================================================= -/

/-
Copyright (c) 2026

Denominator-clearing and residue lemmas for Graham's complete polynomial
sequence theorem.
-/

namespace Erdos.P283.RSG

/-! ## Denominator clearing -/

/-! ## Polynomial congruences -/

/-! ## Infinitely many nonzero prime residues -/

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialValues.lean
    ============================================================= -/

/-
Copyright (c) 2026

Integer-valued polynomial value sequences for Graham's complete polynomial
sequence theorem.
-/

namespace Erdos.P283.RSG

/-! ## Chosen integer values of a rational polynomial -/

/-! ## Finite differences as signed sums of even tails -/

/-! ## The odd polynomial tail is a Sigma-sequence -/

/-! ## Conditional Graham assembly -/

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/Basic.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — Foundational definitions.

Predicates and helpers used throughout the formalization:

  * `IsEgyptianPattern E` — `E ⊆ {2, 3, …}` with `∑_{e ∈ E} 1/e = 1`.
  * `IntValued p`         — `p : ℚ[X]` takes integer values on ℤ.
  * `intEval p hp z`      — extract the integer value (via `Classical.choose`).
  * `NoFixedDivisor p hp` — no `d ≥ 2` divides every `p(n)` for `n ≥ 1`.
  * `HasIntegralMultiple B p` — `B p(x) ∈ ℤ[x]` (denominator-cleared form).
  * `FS s`                — finite subset sums of a sequence (used by RSG).
  * `roth_szekeres_graham` — Graham's complete-polynomial-values theorem,
                              supplied by `Erdos.P283.RSG`.

This file is imported by every other P283 file.
-/

namespace PolynomialEgyptianSums

open _root_.Polynomial _root_.Filter

/-! ## Egyptian patterns -/

/-- `E ⊆ {2, 3, …}` is an **Egyptian pattern** if `∑_{e ∈ E} 1/e = 1`. Used
throughout the proof for the switch identity and the residue-correction trick. -/
def IsEgyptianPattern (E : Finset ℕ) : Prop :=
  (∀ e ∈ E, 2 ≤ e) ∧ (∑ e ∈ E, (1 : ℚ) / (e : ℚ)) = 1

/-! ## Integer-valued polynomials -/

/-- `p : ℚ[X]` takes integer values on every `z ∈ ℤ`. -/
def IntValued (p : ℚ[X]) : Prop :=
  ∀ z : ℤ, ∃ k : ℤ, (k : ℚ) = p.eval (z : ℚ)

/-- The integer value of an integer-valued polynomial at `z ∈ ℤ`. -/
noncomputable def intEval (p : ℚ[X]) (hp : IntValued p) (z : ℤ) : ℤ :=
  (hp z).choose

/-- The defining specification of `intEval`. -/
lemma intEval_spec (p : ℚ[X]) (hp : IntValued p) (z : ℤ) :
    ((intEval p hp z : ℤ) : ℚ) = p.eval (z : ℚ) :=
  (hp z).choose_spec

/-! ### Closure of `IntValued` -/

lemma IntValued.add {p q : ℚ[X]} (hp : IntValued p) (hq : IntValued q) :
    IntValued (p + q) := by
  intro z
  obtain ⟨a, ha⟩ := hp z
  obtain ⟨b, hb⟩ := hq z
  refine ⟨a + b, ?_⟩
  rw [Polynomial.eval_add, ← ha, ← hb]
  push_cast; ring

lemma IntValued.sub {p q : ℚ[X]} (hp : IntValued p) (hq : IntValued q) :
    IntValued (p - q) := by
  intro z
  obtain ⟨a, ha⟩ := hp z
  obtain ⟨b, hb⟩ := hq z
  refine ⟨a - b, ?_⟩
  rw [Polynomial.eval_sub, ← ha, ← hb]
  push_cast; ring

lemma IntValued.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, IntValued (f i)) :
    IntValued (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z
    refine ⟨0, ?_⟩
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine IntValued.add (hf a (Finset.mem_insert_self a s)) ?_
    apply ih
    intro i hi
    exact hf i (Finset.mem_insert_of_mem hi)

/-! ## Fixed-divisor predicate -/

/-! ## Integral multiples (denominator clearing) -/

/-! ## Roth–Szekeres–Graham -/

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/Egyptian.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §1 Egyptian switches, Lemmas 3 & 4.

  * `Lemma 3 (egyptian_expansion)` — every `R ∈ ℚ_{>0}` has Egyptian expansions
    (sums of distinct unit fractions with denominators `> L`) of all sufficiently
    large lengths.
  * `Lemma 4 (egyptian_pattern_with_period)` — for any `T, M ≥ 1` and residue
    `ρ ∈ ZMod M`, an Egyptian pattern `E` exists with `T ∣ e` for every `e ∈ E`
    and `|E| ≡ ρ (mod M)`.

Both are axiom-free. Lemma 4 is a direct corollary of Lemma 3.

Internal helper lemmas (broken out for clarity):
  * `egyptian_split_*`        — properties of the `1/y → 1/(y+1) + 1/(y(y+1))`
                                 step that extends an expansion by one term.
  * `egyptian_expansion_exists` — a single expansion exists (greedy).
  * `egyptian_expansion_all_large_cardinalities` — all sufficiently large
                                                    lengths.
-/

namespace PolynomialEgyptianSums

/-! ## Splitting step (extends an expansion by one term) -/

/-! ## Lemma 3 — Egyptian expansion existence and arbitrary length -/

/-! ### Helpers for the existence proof -/

/-! ## Lemma 4 — Egyptian patterns with prescribed period and cardinality -/

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/PolynomialPeriod.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §1 Egyptian switches, Lemma 5 (polynomial periodicity).

  * `int_poly_eval_congr` — `x ≡ y (mod M) → P.eval x ≡ P.eval y (mod M)` for
                            `P : ℤ[X]`.
  * `polynomial_periodicity` — Lemma 5 for ℚ-polynomials with integral multiple.

The proof goes via denominator clearing: pick `B` with `B p ∈ ℤ[X]`, get the
ℤ-version periodicity, and divide back by `B` using integer-valuedness.

All axiom-free.
-/

/-! =============================================================
    Section from: Erdos/P283/Switching.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §1 Egyptian switches, switching polynomials & Lemma 6.

  * `switchingPoly p E := ∑_{e ∈ E} p(e·) - p`  — the switching polynomial.
  * `switchingPoly_leadingCoeff` — `lc(Q_E) = lc(p) · (∑_{e ∈ E} e^r - 1) > 0`.
  * `switchValueSet`             — the set of all integer values `Q_E(n)` over
                                    all Egyptian patterns `E` and `n ≥ 1`.
  * `switching_values_span_top`  — Lemma 6 (corrected): `Ideal.span (switchValueSet) = ⊤`,
                                    i.e. the gcd of all switching values is 1.
  * `finite_switch_values_generate_zmod` — finite version usable for the
                                            correction-slot construction.

Lemma 6 is axiom-free; uses Lemmas 4, 5 and `IntValued p`.
-/

namespace PolynomialEgyptianSums

open _root_.Polynomial _root_.Finset

/-- The **switching polynomial** `Q_E(x) := ∑_{e ∈ E} p(e·x) - p(x)` for an
Egyptian pattern `E`. -/
noncomputable def switchingPoly (p : ℚ[X]) (E : Finset ℕ) : ℚ[X] :=
  (E.sum fun e => p.comp ((Polynomial.C (e : ℚ)) * Polynomial.X)) - p

/-! ### Exact `natDegree` and `leadingCoeff` formulas for `switchingPoly`

These are needed in Theorem 1 for the asymptotic comparison `λ < μ < a Θ P^{2r}`,
where `Θ = ∑_{e ∈ E} e^r - 1` for `E = E0`. -/

/-! ### Closure of `IntValued` under `switchingPoly` -/

/-- Composition `p(e · x)` of an integer-valued polynomial with `e ∈ ℕ` is
integer-valued. -/
lemma IntValued.comp_nat_mul_X (p : ℚ[X]) (hp : IntValued p) (e : ℕ) :
    IntValued (p.comp (Polynomial.C (e : ℚ) * Polynomial.X)) := by
  intro z
  obtain ⟨k, hk⟩ := hp ((e : ℤ) * z)
  refine ⟨k, ?_⟩
  rw [hk, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  push_cast
  ring

/-- `switchingPoly p E` is integer-valued whenever `p` is. -/
lemma switchingPoly_intValued (p : ℚ[X]) (hp : IntValued p) (E : Finset ℕ) :
    IntValued (switchingPoly p E) := by
  unfold switchingPoly
  exact IntValued.sub
    (IntValued.sum E _ (fun e _ => IntValued.comp_nat_mul_X p hp e))
    hp

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/MainSlots.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §2 main-slot construction.

The explicit family of denominators that powers Theorem 1:

  P := 36
  u j := P j + 1
  D j := u j · u (j+1)
  τ N := P · u (N+1)
  E0 := {2, 3, 6}
  A p := switchingPoly p E0  (= p(2x) + p(3x) + p(6x) - p(x))

Telescoping identity:

  ∑_{j=J}^N 1/D j = 1/(P u_J) - 1/τ_N

The fixed divisor `g := gcd { A(D j) : j ≥ J }` is then extracted as the
nonnegative generator of an `Ideal.span` over ℤ, and we form

  Dpoly p J x  := (P (J + x - 1) + 1)(P (J + x) + 1)
  q p J        := (A p) ∘ Dpoly p J / g

with the goal of applying `roth_szekeres_graham` to `q`.

This file declares the construction objects and proves the supporting
lemmas; the `theorem_1` assembly lives in `Theorem1.lean`.
-/

namespace PolynomialEgyptianSums

open _root_.Polynomial _root_.Finset

/-- The constant `P = 36 = 2² · 3²`, chosen so that `u j = P j + 1` is coprime to
`6`, giving the v₂/v₃ valuation profiles needed for collision avoidance. -/
def P : ℕ := 36

/-- `u j := P j + 1`. -/
def u (j : ℕ) : ℕ := P * j + 1

/-- `D j := u j · u (j+1)`, the main-slot denominators. Telescopes via
`1/D j = (1/P) · (1/u_j - 1/u_{j+1})`. -/
def D (j : ℕ) : ℕ := u j * u (j + 1)

/-- `τ N := P · u (N+1)`. The "endpoint" denominator that closes the telescoping
sum and provides a (v₂, v₃) = (2, 2) signature distinct from main slots. -/
def tau (N : ℕ) : ℕ := P * u (N + 1)

/-- The base Egyptian pattern `{2, 3, 6}` underlying the `1/x = 1/(2x) + 1/(3x)
+ 1/(6x)` switch identity. -/
def E0 : Finset ℕ := {2, 3, 6}

/-- The switching polynomial of the base pattern: `A p (x) = p(2x) + p(3x) +
p(6x) - p(x)`. -/
noncomputable def A (p : ℚ[X]) : ℚ[X] := switchingPoly p E0

/-! ## Reciprocal identity (the heart of telescoping) -/

/-! ## E0 is an Egyptian pattern -/

/-! ## Leading coefficient of A and the constant Θ

The asymptotic comparison in Theorem 1 needs the *exact* leading coefficient of
`A p`, not just positivity. Specifically, `lc(A p) = lc(p) · (Θ_r) > 0` where
`Θ_r := 2^r + 3^r + 6^r − 1`. -/

/-- `A p` is integer-valued whenever `p` is. -/
lemma A_intValued (p : ℚ[X]) (hp : IntValued p) : IntValued (A p) :=
  switchingPoly_intValued p hp E0

/-! ## Asymptotic constants for Theorem 1

`λ`, `μ`, `aΘP^{2r}` bracket the rescaled-polynomial leading term. Theorem 1's
attainable-interval / overlap argument needs `λ < μ < a Θ_r P^{2r}`; the
midpoint choice `μ := a P^{2r} (1 + Θ_r) / 2` works in ℚ. -/

/-! ## The set of main-slot increments -/

/-- The set of integer values `A(D j)` for `j ≥ J`. Used to define `g`. The
`IntValued (A p)` witness is derived automatically via `A_intValued` so
callers only need `hp : IntValued p`. -/
noncomputable def mainValueSet (p : ℚ[X]) (hp : IntValued p) (J : ℕ) : Set ℤ :=
  { z | ∃ j : ℕ, J ≤ j ∧ z = intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ) }

/-! ## The polynomial `Dpoly` and rescaled `q` -/

/-- `Dpoly p J x := (P(J + x - 1) + 1)(P(J + x) + 1)`, a polynomial of degree 2
with leading coefficient `P²`. Substituting `t ≥ 1` gives `D (J + t - 1)`.

Defined with explicit ℚ-subtraction inside `ℚ[X]` (not Nat subtraction) so the
formula matches the paper for every `J`, including `J = 0`. -/
noncomputable def Dpoly (J : ℕ) : ℚ[X] :=
  (Polynomial.C (P : ℚ) *
      (Polynomial.C (J : ℚ) + Polynomial.X - Polynomial.C (1 : ℚ)) + 1) *
  (Polynomial.C (P : ℚ) *
      (Polynomial.C (J : ℚ) + Polynomial.X) + 1)

/-- `Dpoly J` applied at `t : ℕ` (with `1 ≤ t`) gives `D (J + t - 1)`. -/
lemma Dpoly_eval_at_succ (J t : ℕ) (ht : 1 ≤ t) :
    (Dpoly J).eval (t : ℚ) = (D (J + t - 1) : ℚ) := by
  have h_pos : 1 ≤ J + t := by omega
  have h_succ : J + t - 1 + 1 = J + t := by omega
  have h_cast : ((J + t - 1 : ℕ) : ℚ) = (J : ℚ) + (t : ℚ) - 1 := by
    rw [Nat.cast_sub h_pos]; push_cast; ring
  unfold Dpoly D u
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
             Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [h_succ]
  push_cast
  rw [h_cast]

/-! ### `Dpoly` natDegree and leadingCoeff -/

/-! ### Composition `(A p) ∘ (Dpoly J)`

The rescaled polynomial in Theorem 1 is `q := (A p).comp (Dpoly J) / g` where
`g` is the gcd of the main-slot values. Before dividing by `g`, we have:

  * natDegree `(A p).comp (Dpoly J) = 2 r` where `r = natDegree p`
  * leadingCoeff `(A p).comp (Dpoly J) = lc(p) · Θ_r · P^{2r}`

These follow from `Polynomial.natDegree_comp` and `Polynomial.leadingCoeff_comp`,
combined with `A_natDegree_eq`, `A_leadingCoeff_eq`, `Dpoly_natDegree`,
`Dpoly_leadingCoeff`. -/

/-- `(A p).comp (Dpoly J)` evaluated at a positive integer `t` equals the
integer value `intEval (A p) (D (J + t - 1))`. This is the bridge between the
rescaled polynomial (used by RSG) and the main-slot value set used to define
the gcd `g`. -/
lemma A_comp_Dpoly_eval_at_succ (p : ℚ[X]) (hp : IntValued p) (J t : ℕ)
    (ht : 1 ≤ t) :
    ((A p).comp (Dpoly J)).eval (t : ℚ) =
      ((intEval (A p) (A_intValued p hp) ((D (J + t - 1) : ℕ) : ℤ) : ℤ) : ℚ) := by
  rw [Polynomial.eval_comp, Dpoly_eval_at_succ J t ht]
  rw [intEval_spec (A p) (A_intValued p hp) ((D (J + t - 1) : ℕ) : ℤ)]
  push_cast
  rfl

/-! ## The rescaled polynomial `qPoly`

`qPoly p J g := (A p) ∘ (Dpoly J) / g`, where `g` will be the gcd of
`(A p).intEval (D j)` for `j ≥ J` (constructed inside `Theorem1.lean`'s
case-neg). The structural facts below cover the post-division layer:
natDegree, leadingCoeff (with explicit `1/g`), and positivity. The RSG-input
predicates (positivity at positive integers + no-prime-fixed-divisor for the
quotient values) live in `Theorem1.lean` since they require `J` and the
ideal/gcd construction. -/

/-- The divided rescaled polynomial `qPoly p J g := (1/g) · (A p ∘ Dpoly J)`. -/
noncomputable def qPoly (p : ℚ[X]) (J g : ℕ) : ℚ[X] :=
  Polynomial.C ((g : ℚ)⁻¹) * ((A p).comp (Dpoly J))

/-- `qPoly p J g` evaluated at `t : ℕ` (with `1 ≤ t`) equals `intEval (A p) at
D (J + t - 1)` divided by `g`. Direct corollary of `A_comp_Dpoly_eval_at_succ`. -/
lemma qPoly_eval_at_succ (p : ℚ[X]) (hp : IntValued p) (J g t : ℕ)
    (ht : 1 ≤ t) :
    (qPoly p J g).eval (t : ℚ) =
      ((intEval (A p) (A_intValued p hp)
        ((D (J + t - 1) : ℕ) : ℤ) : ℤ) : ℚ) / (g : ℚ) := by
  unfold qPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C,
      A_comp_Dpoly_eval_at_succ p hp J t ht]
  ring

/-! ### RSG-indexing note

`roth_szekeres_graham` returns subset sums of `f.eval ((i + 1 : ℕ) : ℚ)` indexed
by `i : ℕ`. Substituting `t := i + 1` into `qPoly_eval_at_succ` gives:

  `(qPoly p J g).eval ((i + 1 : ℕ) : ℚ) = (intEval (A p) (D (J + i))) / g`

so the natural index correspondence in the window-representation is `i ↦ J + i`,
*not* `t ↦ J + t - 1`. The latter is internal to `Dpoly_eval_at_succ`'s proof. -/

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/Collision.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §2 collision avoidance via 2-adic / 3-adic valuations.

For all sufficiently large `N`, all denominators that may appear after any
collection of switches are pairwise distinct. The argument uses
`(v₂(d), v₃(d))` valuation profiles:

  D j        : (0, 0)        u_j is coprime to 6
  2 D j      : (1, 0)
  3 D j      : (0, 1)
  6 D j      : (1, 1)
  τ_N        : (2, 2)        τ_N = 36 u_{N+1}
  Λ f        : v₂ ≥ 3        (we choose 8 ∣ Λ)
  c_ν, e c_ν : avoided by construction during correction-slot setup

The pairwise-distinctness theorem `all_denominators_distinct_after_switches`
is the goal; sub-lemmas formalize the per-pair valuation argument.
-/

namespace PolynomialEgyptianSums

/-! ## Collision avoidance master lemma

For all sufficiently large `N`, given the collection of all main-slot copies
(`h · D j` for `h ∈ {1,2,3,6}`, `J ≤ j ≤ N`), the endpoint `τ_N`, the
correction denominators (and their `e ∈ G_ν` multiples), and the filler
denominators `Λ f`, all values are pairwise distinct.

Full statement deferred — assembled inside `Theorem1.lean`. -/

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/Corrections.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §2 correction-slot construction.

If `g := gcd { A(D j) : j ≥ J } = 1`, no correction is needed.
Otherwise, we build correction slots (denominators `c_ν`, patterns `G_ν`)
whose switch increments `b_ν = Q_{G_ν}(c_ν)` represent every residue class
mod `g` as a subset sum.

Two main supporting results:

  * `duplicated_generators_subset_sum_all_residues` — given residues
    generating `ZMod g`, duplicating each `g − 1` times allows representing
    every residue as a subset sum.
  * `exists_large_correction_denominator` — given a forbidden finite set and
    forbidden multiples-of-D-multiplied set, an arithmetic-progression element
    avoiding all forbidden values exists arbitrarily far out.

Plus the bookkeeping for `B_*`, `R_c`, `C_0`.
-/

namespace PolynomialEgyptianSums

open _root_.Finset _root_.Polynomial

/-! ## Subset-sum representability -/

/-! ## Correction-denominator existence (density argument) -/

set_option maxHeartbeats 1600000 in
-- Needed for the density-counting inequalities in this declaration.
set_option maxRecDepth 2048 in
/-- A density argument: an arithmetic progression `{a + k T_g : k ∈ ℕ}` has
positive density `1/T_g`, while the union of finitely many specific values
plus the curves `{(h/e) D j : j ≥ J}` (parametrized by `j`, contributing
`O(√X)` elements up to `X`) has density zero. So the AP eventually contains
elements avoiding all forbidden values.

The hypothesis `hQpos : 0 < (switchingPoly p Gν).leadingCoeff` makes
`Q_{Gν}(c) > 0` for `c` past the largest real root. This is supplied at the
call site from `switchingPoly_leadingCoeff`.

The forbidden-finite avoidance is stated in the same shape as the
main-denominator avoidance (`∀ e ∈ insert 1 Gν, e * c ∉ forbiddenFinite`)
so the caller can stuff "all previous correction-denominator candidates"
directly into `forbiddenFinite` without extra division-by-`e` bookkeeping.

`hQGν : IntValued (switchingPoly p Gν)` is derived from `hp` via
`switchingPoly_intValued`; the caller doesn't need to plumb it manually.

This is the second-hardest sub-lemma of the whole proof (after Lemma 3). -/
theorem exists_large_correction_denominator
    (p : ℚ[X]) (hp : IntValued p)
    (Tg aσ J L lower : ℕ) (Gν : Finset ℕ) (hGν : IsEgyptianPattern Gν)
    (hQpos : 0 < (switchingPoly p Gν).leadingCoeff)
    (forbiddenFinite : Finset ℕ) (hTg : 1 ≤ Tg) :
    ∃ c : ℕ,
      c ≡ aσ [MOD Tg] ∧
      lower < c ∧ L < c ∧
      0 < intEval (switchingPoly p Gν)
            (switchingPoly_intValued p hp Gν) ((c : ℕ) : ℤ) ∧
      (∀ e ∈ insert 1 Gν, e * c ∉ forbiddenFinite) ∧
      (∀ j, J ≤ j → ∀ h ∈ ({1, 2, 3, 6} : Finset ℕ),
        ∀ e ∈ insert 1 Gν, e * c ≠ h * D j) := by
  classical
  -- Notation.
  set Q : ℚ[X] := switchingPoly p Gν with hQ_def
  set hQint : IntValued Q := switchingPoly_intValued p hp Gν with hQint_def
  set EE : Finset ℕ := insert 1 Gν with hEE_def
  -- All elements of EE are positive (1 or ≥ 2 from Egyptian pattern).
  have hEE_pos : ∀ e ∈ EE, 1 ≤ e := by
    intro e he
    rw [hEE_def] at he
    rcases Finset.mem_insert.mp he with h1 | h2
    · omega
    · exact le_trans (by norm_num) (hGν.1 e h2)
  -- Pick a uniform upper bound on EE for sqrt-style counting.
  set maxE : ℕ := (EE.sup id) + 1 with hmaxE_def
  have hmaxE_ge : ∀ e ∈ EE, e ≤ maxE := by
    intro e he
    have := Finset.le_sup (f := id) he
    simp at this; omega
  have hmaxE_pos : 1 ≤ maxE := by rw [hmaxE_def]; omega
  -- Step 1: positivity threshold for Q on naturals.
  -- Cast Q to ℝ[X], use leading coefficient positivity to find threshold.
  obtain ⟨Npos, hNpos⟩ : ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      0 < intEval Q hQint ((x : ℕ) : ℤ) := by
    set Qr : ℝ[X] := Q.map (algebraMap ℚ ℝ) with hQr_def
    have h_inj : Function.Injective ((algebraMap ℚ ℝ) : ℚ →+* ℝ) :=
      (algebraMap ℚ ℝ).injective
    have hQr_lc : (0 : ℝ) < Qr.leadingCoeff := by
      rw [hQr_def, Polynomial.leadingCoeff_map_of_injective h_inj]
      have : (0 : ℝ) < (Q.leadingCoeff : ℝ) := by exact_mod_cast hQpos
      simpa [algebraMap] using this
    by_cases hd : 0 < Qr.degree
    · have h_tendsto :
          Filter.Tendsto (fun x : ℝ => Qr.eval x) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Qr hd hQr_lc.le
      obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp h_tendsto 1
      refine ⟨Nat.ceil (max N0 0) + 1, ?_⟩
      intro x hx
      have hx_real : ((Nat.ceil (max N0 0) : ℕ) : ℝ) + 1 ≤ (x : ℝ) := by
        exact_mod_cast hx
      have h_max_le : N0 ≤ ((Nat.ceil (max N0 0) : ℕ) : ℝ) := by
        have h1 : N0 ≤ max N0 0 := le_max_left _ _
        have h2 : (max N0 0) ≤ ((Nat.ceil (max N0 0) : ℕ) : ℝ) := Nat.le_ceil _
        linarith
      have h_x_ge : N0 ≤ (x : ℝ) := by linarith
      have h_eval : 1 ≤ Qr.eval ((x : ℕ) : ℝ) := hN0 _ h_x_ge
      -- Convert to ℚ.
      have h_eval_cast :
          Qr.eval ((x : ℕ) : ℝ) = ((Q.eval ((x : ℕ) : ℚ) : ℚ) : ℝ) := by
        rw [hQr_def]
        have h1 : ((x : ℕ) : ℝ) = (algebraMap ℚ ℝ) ((x : ℕ) : ℚ) := by
          simp [algebraMap]
        rw [h1, Polynomial.eval_map_apply]
        simp [algebraMap]
      have h_eval_q : 1 ≤ Q.eval ((x : ℕ) : ℚ) := by
        have : ((1 : ℚ) : ℝ) ≤ ((Q.eval ((x : ℕ) : ℚ) : ℚ) : ℝ) := by
          rw [show ((1 : ℚ) : ℝ) = (1 : ℝ) by norm_num]
          rw [← h_eval_cast]; exact h_eval
        exact_mod_cast this
      have h_intEval_eq :
          ((intEval Q hQint ((x : ℕ) : ℤ) : ℤ) : ℚ) = Q.eval ((x : ℕ) : ℚ) := by
        rw [intEval_spec]; push_cast; rfl
      have h_pos_q : 0 < Q.eval ((x : ℕ) : ℚ) := by linarith
      have h_pos_int : (0 : ℚ) < ((intEval Q hQint ((x : ℕ) : ℤ) : ℤ) : ℚ) := by
        rw [h_intEval_eq]; exact h_pos_q
      exact_mod_cast h_pos_int
    · -- Q has degree ≤ 0. Then Q is constant, equal to its leading coefficient.
      push Not at hd
      have hQr_ne : Qr ≠ 0 := by
        intro h0; rw [h0] at hQr_lc; simp at hQr_lc
      have hQr_natDeg : Qr.natDegree = 0 := by
        have h_deg_eq : Qr.degree = (Qr.natDegree : WithBot ℕ) :=
          Polynomial.degree_eq_natDegree hQr_ne
        rw [h_deg_eq] at hd
        have hle : (Qr.natDegree : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by
          exact_mod_cast hd
        exact Nat.le_antisymm (by exact_mod_cast hle) (Nat.zero_le _)
      have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0] at hQr_def
        have : Qr = 0 := by rw [hQr_def]; simp
        exact hQr_ne this
      have hQ_natDeg : Q.natDegree = 0 := by
        rw [hQr_def] at hQr_natDeg
        rw [Polynomial.natDegree_map_eq_of_injective h_inj] at hQr_natDeg
        exact hQr_natDeg
      have hQ_eq : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hQ_natDeg
      have hQ_coeff_eq : Q.coeff 0 = Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hQ_natDeg]
      refine ⟨0, fun x _ => ?_⟩
      have h_eval : Q.eval ((x : ℕ) : ℚ) = Q.leadingCoeff := by
        conv_lhs => rw [hQ_eq]
        rw [Polynomial.eval_C, hQ_coeff_eq]
      have h_intEval_eq :
          ((intEval Q hQint ((x : ℕ) : ℤ) : ℤ) : ℚ) = Q.eval ((x : ℕ) : ℚ) := by
        rw [intEval_spec]; push_cast; rfl
      rw [h_eval] at h_intEval_eq
      have : (0 : ℚ) < ((intEval Q hQint ((x : ℕ) : ℤ) : ℤ) : ℚ) := by
        rw [h_intEval_eq]; exact hQpos
      exact_mod_cast this
  -- Step 2: combine all "large enough" thresholds.
  set X₀ : ℕ := max (max Npos (lower + 1)) (L + 1) with hX₀_def
  have hX₀_Npos : Npos ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX₀_lower : lower < X₀ := by
    have h1 : lower + 1 ≤ X₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hX₀_L : L < X₀ := by
    have h1 : L + 1 ≤ X₀ := le_max_right _ _
    omega
  -- Step 3: collect forbidden values from forbiddenFinite, expressed as constraints on c.
  -- For each e ∈ EE and f ∈ forbiddenFinite, if e ∣ f then c = f / e is forbidden.
  set badFinSet : Finset ℕ :=
    EE.biUnion (fun e =>
      forbiddenFinite.image (fun f => f / e)) with hbadFinSet_def
  have hbadFin_forbid : ∀ c : ℕ, (∀ e ∈ EE, e * c ∉ forbiddenFinite) ∨ c ∈ badFinSet := by
    intro c
    by_cases h : ∀ e ∈ EE, e * c ∉ forbiddenFinite
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨e, heE, hfE⟩ := h
      rw [hbadFinSet_def]
      refine Finset.mem_biUnion.mpr ⟨e, heE, ?_⟩
      refine Finset.mem_image.mpr ⟨e * c, hfE, ?_⟩
      have he_pos : 0 < e := hEE_pos e heE
      exact Nat.mul_div_cancel_left c he_pos
  -- Step 4: Bound the maximum value in badFinSet ∪ {X₀ - 1} so the AP starts past it.
  set XbadMax : ℕ :=
    (badFinSet ∪ {X₀ - 1}).sup id + 1 with hXbadMax_def
  have hXbadMax_ge_X₀ : X₀ ≤ XbadMax := by
    have h1 : X₀ - 1 ∈ (badFinSet ∪ {X₀ - 1}) := by
      apply Finset.mem_union_right; exact Finset.mem_singleton.mpr rfl
    have h2 : X₀ - 1 ≤ (badFinSet ∪ {X₀ - 1}).sup id := by
      exact Finset.le_sup (f := id) h1
    rw [hXbadMax_def]
    -- X₀ - 1 + 1 ≤ ... + 1, and X₀ ≤ X₀ - 1 + 1 (since X₀ ≥ 1 from hX₀_lower)
    have hX₀_ge_1 : 1 ≤ X₀ := by omega
    omega
  have hXbadMax_avoid : ∀ c : ℕ, XbadMax ≤ c → c ∉ badFinSet := by
    intro c hc hmem
    have h1 : c ∈ (badFinSet ∪ {X₀ - 1}) := Finset.mem_union_left _ hmem
    have h2 : c ≤ (badFinSet ∪ {X₀ - 1}).sup id := by
      exact Finset.le_sup (f := id) h1
    rw [hXbadMax_def] at hc; omega
  -- Step 5: The remaining counting/density step.
  --
  -- We seek `k : ℕ` such that, setting `c := aσ + k*Tg`, we have:
  --   (a) `c ≥ XbadMax` (covers lower, L, Npos, badFinSet via the threshold reductions),
  --   (b) `∀ j ≥ J, ∀ h ∈ {1,2,3,6}, ∀ e ∈ EE, e*c ≠ h*D j` (no main-slot collisions).
  --
  -- Mathematical content: the AP `{aσ + k*Tg : k ∈ ℕ}` has positive density `1/Tg`,
  -- while the main-collision forbidden set `{h*D j/e : j ≥ J, h ∈ {1,2,3,6}, e ∈ EE}`
  -- has density 0 — for c ≤ X, we need D j ≤ maxE * X, hence j ≤ √(maxE*X)/36
  -- (since D j ≥ 1296 j² for j ≥ 1), giving O(√X) forbidden values up to X.
  -- So for K large, the AP segment `{aσ + k*Tg : 0 ≤ k ≤ K}` of size K+1 in [X₀, X₀+K*Tg]
  -- exceeds the O(√(X₀+K*Tg)) forbidden values, hence contains a good `c`.
  --
  -- The focused claim below packages the final pigeonhole step after the
  -- bookkeeping reductions: positivity threshold, finite-forbidden reduction,
  -- and AP setup.
  obtain ⟨k, hk_AP, hk_main⟩ : ∃ k : ℕ,
      XbadMax ≤ aσ + k * Tg ∧
      (∀ j, J ≤ j → ∀ h ∈ ({1, 2, 3, 6} : Finset ℕ),
        ∀ e ∈ EE, e * (aσ + k * Tg) ≠ h * D j) := by
    -- Pigeonhole. The AP segment {aσ + k*Tg : kStart ≤ k ≤ kStart + N} (size N+1)
    -- must exceed the count of "bad" k's: those with e*(aσ + k*Tg) = h*D j for
    -- some h ∈ {1,2,3,6}, e ∈ EE, j ≥ J.
    --
    -- Bound on bad k's: any j contributing such a k must satisfy
    --   D j = e*(aσ+k*Tg)/h ≤ maxE * UpperC, where UpperC = aσ + (kStart+N)*Tg.
    -- Since D j ≥ (j+1)² (as D j = (36j+1)(36j+37) ≥ (j+1)·1 = j+1 ≥ ... wait
    -- D j ≥ (j+1)²? Actually D j ≥ 36j+1 ≥ j+1 always; for the sqrt bound, we
    -- use D j ≥ j+1 only.
    --
    -- Crude (linear) bound: count of j ≥ J with D j ≤ M is at most M
    -- (since D j ≥ j+1 means j ≤ M-1 ≤ M). With this, the bound is:
    --   |bad k's| ≤ 4 * card(EE) * M
    -- which grows linearly. We can't beat AP linear growth this way.
    --
    -- Hence we use the sqrt bound: D j ≥ (j+1)² for j ≥ 0 (since D j =
    -- (36j+1)(36(j+1)+1) ≥ (j+1)(j+1) when 36j+1 ≥ j+1 [iff 35j ≥ 0] and
    -- 36(j+1)+1 ≥ j+1 [iff 35(j+1) ≥ 0], both trivially true).
    -- Hence j+1 ≤ Nat.sqrt(M) (where M = max value of D j).
    classical
    set HE_set : Finset (ℕ × ℕ) := (({1,2,3,6} : Finset ℕ) ×ˢ EE) with hHE_def
    -- Choose kStart so that the AP starts past XbadMax.
    set kStart : ℕ := XbadMax + 1 with hkStart_def
    have hkStart_AP : ∀ k : ℕ, kStart ≤ k → XbadMax ≤ aσ + k * Tg := by
      intro k hk
      have : kStart ≤ k * 1 := by simpa using hk
      have h1 : kStart ≤ k * Tg := by
        calc kStart ≤ k * 1 := this
          _ ≤ k * Tg := Nat.mul_le_mul_left k hTg
      omega
    -- Constant for pigeonhole: each j contributes ≤ |HE_set| bad k's.
    set HEcard : ℕ := HE_set.card with hHEcard_def
    -- Crude size choice.
    -- We need N + 1 > HEcard * (Nat.sqrt(maxE * (aσ + (kStart+N)*Tg)) + 1).
    -- Trick: ensure Nat.sqrt(maxE * (aσ + (kStart+N)*Tg)) ≤ N/(HEcard+1) - 1 (roughly).
    -- Concretely, pick N = (HEcard+1)² * maxE * Tg * 4 + (HEcard+1) * (aσ + kStart*Tg) * 4 + 100.
    set Cbig : ℕ := HEcard + 1 with hCbig_def
    have hCbig_ge : 1 ≤ Cbig := by rw [hCbig_def]; omega
    set baseShift : ℕ := aσ + kStart * Tg with hbaseShift_def
    -- Choose N huge enough that the pigeonhole works.
    -- N = 100 * Cbig² * T + 100, where T = maxE * baseShift + maxE * Tg + 1.
    set N : ℕ := 100 * Cbig * Cbig * (maxE * baseShift + maxE * Tg + 1) + 100 with hN_def
    -- Upper bound on c we'll consider.
    set UpperC : ℕ := aσ + (kStart + N) * Tg with hUpperC_def
    have hUpperC_eq : UpperC = baseShift + N * Tg := by
      rw [hUpperC_def, hbaseShift_def]; ring
    -- The relevant j-range: j ∈ [J, Jbound) where Jbound = Nat.sqrt(maxE * UpperC) + 2.
    set Jbound : ℕ := Nat.sqrt (maxE * UpperC) + 2 with hJbound_def
    -- All j ≥ Jbound have D j > maxE * UpperC, hence e*(aσ + k*Tg) ≠ h*D j for k ≤ kStart+N.
    have hD_lower : ∀ j : ℕ, (j + 1) * (j + 1) ≤ D j := by
      intro j
      unfold D u P
      -- D j = (36j+1) * (36(j+1)+1) ≥ (j+1)*(j+1)
      have h1 : j + 1 ≤ 36 * j + 1 := by omega
      have h2 : j + 1 ≤ 36 * (j + 1) + 1 := by omega
      exact Nat.mul_le_mul h1 h2
    -- For j ≥ Jbound, D j > maxE * UpperC.
    have hD_big : ∀ j : ℕ, Jbound ≤ j → maxE * UpperC < D j := by
      intro j hj
      have h1 : (j + 1) * (j + 1) ≤ D j := hD_lower j
      have hj_lower : Nat.sqrt (maxE * UpperC) + 2 ≤ j := by rw [hJbound_def] at hj; exact hj
      -- (Nat.sqrt(maxE*UpperC) + 1)² > maxE * UpperC
      have h2 :
          maxE * UpperC <
            (Nat.sqrt (maxE * UpperC) + 1) * (Nat.sqrt (maxE * UpperC) + 1) := by
        have h := Nat.lt_succ_sqrt (maxE * UpperC)
        -- h : maxE * UpperC < (maxE*UpperC).sqrt.succ * (maxE*UpperC).sqrt.succ
        change maxE * UpperC <
          (Nat.sqrt (maxE * UpperC) + 1) * (Nat.sqrt (maxE * UpperC) + 1)
        convert h using 2
      have h3 :
          (Nat.sqrt (maxE * UpperC) + 1) * (Nat.sqrt (maxE * UpperC) + 1) ≤
            (j + 1) * (j + 1) := by
        have hjp : Nat.sqrt (maxE * UpperC) + 1 ≤ j + 1 := by omega
        exact Nat.mul_le_mul hjp hjp
      omega
    -- Define the "bad k" finset within our range.
    set badK_finset : Finset ℕ :=
      (Finset.Ico J Jbound).biUnion (fun j =>
        HE_set.filter (fun he =>
          he.1 * D j ≥ he.2 * aσ ∧
            he.2 ∣ (he.1 * D j - he.2 * aσ) ∧
              he.2 * Tg ∣ (he.1 * D j - he.2 * aσ))
          |>.image (fun he => (he.1 * D j - he.2 * aσ) / (he.2 * Tg))) with hbadK_def
    -- Key: any k that is "bad" with some j in the relevant range is in badK_finset.
    -- More precisely: if e*(aσ + k*Tg) = h*D j for j ≥ J, h ∈ HE, e ∈ EE, and k ≤ kStart+N,
    -- then j < Jbound, and k ∈ badK_finset.
    have hbadK_contains : ∀ k : ℕ, k ≤ kStart + N →
        (∃ j h e, J ≤ j ∧ h ∈ ({1,2,3,6} : Finset ℕ) ∧ e ∈ EE ∧
          e * (aσ + k * Tg) = h * D j) →
        k ∈ badK_finset := by
      intro k hk_le ⟨j, h, e, hjJ, hh, he, heq⟩
      -- Step 1: j < Jbound.
      have hcle : aσ + k * Tg ≤ UpperC := by
        rw [hUpperC_def]
        have : k * Tg ≤ (kStart + N) * Tg := Nat.mul_le_mul_right Tg hk_le
        omega
      have he_pos : 1 ≤ e := hEE_pos e he
      have he_le : e ≤ maxE := hmaxE_ge e he
      -- e*(aσ + k*Tg) = h * D j ⇒ D j = h⁻¹ * e * (...) ≤ maxE * UpperC (since h ≥ 1)
      have hh_pos : 1 ≤ h := by
        rcases Finset.mem_insert.mp hh with rfl | h2
        · omega
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · omega
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · omega
            · simp at h4; omega
      have hD_bound : D j ≤ maxE * UpperC := by
        have h1 : h * D j = e * (aσ + k * Tg) := heq.symm
        have h2 : e * (aσ + k * Tg) ≤ maxE * UpperC :=
          le_trans (Nat.mul_le_mul he_le hcle) (le_refl _)
        have h3 : 1 * D j ≤ h * D j := Nat.mul_le_mul_right _ hh_pos
        have h4 : D j ≤ h * D j := by simpa using h3
        omega
      have hj_lt : j < Jbound := by
        by_contra hj_ge
        push Not at hj_ge
        exact absurd (hD_big j hj_ge) (not_lt.mpr hD_bound)
      -- Step 2: k ∈ badK_finset.
      rw [hbadK_def]
      refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
      · exact Finset.mem_Ico.mpr ⟨hjJ, hj_lt⟩
      -- Now k ∈ HE_set.filter(...).image(...).
      refine Finset.mem_image.mpr ⟨(h, e), ?_, ?_⟩
      · rw [Finset.mem_filter]
        change (h, e) ∈ HE_set ∧ h * D j ≥ e * aσ ∧
             e ∣ h * D j - e * aσ ∧ e * Tg ∣ h * D j - e * aσ
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hHE_def]; exact Finset.mem_product.mpr ⟨hh, he⟩
        · -- h * D j ≥ e * aσ since h * D j = e * (aσ + k * Tg) ≥ e * aσ.
          have h0 : e * (aσ + k * Tg) ≥ e * aσ :=
            Nat.mul_le_mul_left e (Nat.le_add_right aσ (k * Tg))
          omega
        · -- e ∣ (h * D j - e * aσ) = e * k * Tg.
          have : h * D j - e * aσ = e * (k * Tg) := by
            have h2 : e * aσ + e * (k * Tg) = h * D j := by
              have := heq
              linarith [Nat.mul_add e aσ (k*Tg)]
            omega
          rw [this]; exact ⟨k * Tg, rfl⟩
        · -- e * Tg ∣ (h * D j - e * aσ).
          have : h * D j - e * aσ = e * (k * Tg) := by
            have h2 : e * aσ + e * (k * Tg) = h * D j := by
              have := heq
              linarith [Nat.mul_add e aσ (k*Tg)]
            omega
          rw [this]
          -- e * Tg ∣ e * (k * Tg) = e * Tg * k
          refine ⟨k, ?_⟩; ring
      · -- the image element equals k
        change (h * D j - e * aσ) / (e * Tg) = k
        have : h * D j - e * aσ = e * (k * Tg) := by
          have h2 : e * aσ + e * (k * Tg) = h * D j := by
            have := heq
            linarith [Nat.mul_add e aσ (k * Tg)]
          omega
        rw [this]
        -- (e * (k * Tg)) / (e * Tg) = k.
        have he_pos' : 0 < e := he_pos
        have hTg_pos : 0 < Tg := hTg
        have heTg_pos : 0 < e * Tg := Nat.mul_pos he_pos' hTg_pos
        have h_eq : e * (k * Tg) = (e * Tg) * k := by ring
        rw [h_eq, Nat.mul_div_cancel_left _ heTg_pos]
    -- Bound on cardinality: badK_finset has card ≤ (Jbound - J) * HEcard.
    have hbadK_card : badK_finset.card ≤ (Jbound - J) * HEcard := by
      rw [hbadK_def]
      calc ((Finset.Ico J Jbound).biUnion (fun j =>
              HE_set.filter (fun he =>
                he.1 * D j ≥ he.2 * aσ ∧
                  he.2 ∣ (he.1 * D j - he.2 * aσ) ∧
                    he.2 * Tg ∣ (he.1 * D j - he.2 * aσ))
                |>.image (fun he => (he.1 * D j - he.2 * aσ) / (he.2 * Tg)))).card
          ≤ ∑ j ∈ Finset.Ico J Jbound, (HE_set.filter _ |>.image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.Ico J Jbound, HEcard := by
            apply Finset.sum_le_sum
            intro j _
            exact le_trans (Finset.card_image_le) (Finset.card_filter_le _ _)
        _ = (Finset.Ico J Jbound).card * HEcard := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Jbound - J) * HEcard := by
            have : (Finset.Ico J Jbound).card ≤ Jbound - J := by
              rw [Nat.card_Ico]
            exact Nat.mul_le_mul_right _ this
    -- AP segment finset.
    set APseg : Finset ℕ := Finset.Icc kStart (kStart + N) with hAPseg_def
    have hAPseg_card : APseg.card = N + 1 := by
      rw [hAPseg_def, Nat.card_Icc]; omega
    -- Pigeonhole: APseg.card > badK_finset.card means ∃ k ∈ APseg, k ∉ badK_finset.
    have hcard_lt : badK_finset.card < APseg.card := by
      rw [hAPseg_card]
      -- Need: badK_finset.card < N + 1.
      have hbk_le : badK_finset.card ≤ Jbound * HEcard :=
        le_trans hbadK_card (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      -- Goal: `badK_finset.card < N + 1`.
      -- It suffices to show `Nat.sqrt(maxE * UpperC) * Cbig + 2 * Cbig ≤ N`.
      -- Squaring: (Nat.sqrt(maxE * UpperC) * Cbig)² ≤ maxE * UpperC * Cbig² ≤ ?
      -- maxE * UpperC = maxE * baseShift + maxE * Tg * N.
      -- Bound the baseShift and `Tg * N` terms separately.
      -- Second: maxE * Tg * Cbig² ≤ N/32, which holds since N ≥ 16 * Cbig² * maxE * Tg.
      -- First: use `N ≥ 16 * Cbig² * maxE * baseShift` and square it.
      -- So Nat.sqrt(maxE * UpperC) * Cbig ≤ N/4 (approximately).
      -- Then `(Nat.sqrt + 2) * Cbig ≤ N/4 + 2 * Cbig < N`.
      have hsqUC :
          Nat.sqrt (maxE * UpperC) * Nat.sqrt (maxE * UpperC) ≤ maxE * UpperC :=
        Nat.sqrt_le _
      have hUpperC_eq2 : maxE * UpperC = maxE * baseShift + maxE * Tg * N := by
        rw [hUpperC_eq]; ring
      -- Strategy: prove (Nat.sqrt(maxE * UpperC) + 2) * Cbig ≤ N by squaring.
      -- We use: a ≤ b ↔ a * a ≤ b * b for naturals (when b ≥ 0, which is always).
      -- Actually use: (a ≤ b) follows from (a * a ≤ b * b) when b ≥ a.
      -- Cleanest: prove via `Nat.le_sqrt`.
      -- ≤ ((sqrt(M))*Cbig)² + 2*((sqrt(M))*Cbig)*(2*Cbig) + (2*Cbig)²
      -- = SS²*Cbig² + 4*SS*Cbig² + 4*Cbig²
      -- ≤ M*Cbig² + 4*M*Cbig² + 4*Cbig² (using SS ≤ M when M ≥ 1, else SS = 0)
      -- ... hmm.
      -- OK let me take a direct path using polynomial inequalities.
      set T : ℕ := maxE * baseShift + maxE * Tg + 1 with hT_def
      have hT_ge : 1 ≤ T := by rw [hT_def]; omega
      have hN_def2 : N = 100 * Cbig * Cbig * T + 100 := by
        rw [hN_def, hT_def]
      -- `maxE * UpperC ≤ T * (N + 1)`.
      have hUpperC_T : maxE * UpperC ≤ T * (N + 1) := by
        rw [hUpperC_eq2, hT_def]
        have h1 : maxE * baseShift ≤ (maxE * baseShift + maxE * Tg + 1) := by omega
        have h2 : maxE * Tg ≤ (maxE * baseShift + maxE * Tg + 1) := by omega
        have h3 : maxE * Tg * N ≤ (maxE * baseShift + maxE * Tg + 1) * N :=
          Nat.mul_le_mul_right N h2
        calc maxE * baseShift + maxE * Tg * N
            ≤ (maxE * baseShift + maxE * Tg + 1) +
                (maxE * baseShift + maxE * Tg + 1) * N := by omega
          _ = (maxE * baseShift + maxE * Tg + 1) * (N + 1) := by ring
      -- Substantial bound: SS² ≤ M ≤ T * (N + 1).
      set SS : ℕ := Nat.sqrt (maxE * UpperC) with hSS_def
      have hSSsq : SS * SS ≤ T * (N + 1) := le_trans hsqUC hUpperC_T
      -- We want (SS + 2) * Cbig ≤ N. Since both sides are naturals, suffices ((SS+2)*Cbig)² ≤ N².
      -- ((SS+2)*Cbig)² = (SS+2)² * Cbig² = (SS² + 4*SS + 4) * Cbig².
      -- We have SS² ≤ T*(N+1) and SS ≤ T*(N+1) (as shown below).
      -- So ((SS+2)*Cbig)² ≤ (5*T*(N+1) + 4) * Cbig².
      -- Need (5*T*(N+1) + 4) * Cbig² ≤ N².
      -- Expand: 5 * T * Cbig² * (N+1) + 4 * Cbig² ≤ N².
      -- We have: T * Cbig² ≤ N/100 (since 100 * T * Cbig² ≤ N).
      -- So 5 * T * Cbig² * (N+1) ≤ N/100 * 5 * (N+1) ≤ N² * 5/100 + 5N/100 ≤ N²/20 + N/20.
      -- Also `4 * Cbig² ≤ 4 * Cbig² * T * 100 ≤ N`.
      -- Total: ≤ N²/20 + N/20 + N²/20 = 2*N²/20 + N/20 ≤ N²/10 + N/20 ≤ N²/2 ≤ N². ✓
      have hSS_le_TN : SS ≤ T * (N + 1) := by
        rcases Nat.eq_zero_or_pos SS with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · -- SS² ≤ T*(N+1), and SS ≤ SS² when SS ≥ 1.
          have : SS * 1 ≤ SS * SS := Nat.mul_le_mul_left SS hpos
          rw [Nat.mul_one] at this
          exact le_trans this hSSsq
      have hT_Cbig_le_N : 100 * (Cbig * Cbig * T) ≤ N := by
        have : 100 * (Cbig * Cbig * T) = 100 * Cbig * Cbig * T := by ring
        rw [this, hN_def2]; omega
      -- Auxiliary: T * Cbig² * (N+1) ≤ T * Cbig² * N + T * Cbig².
      -- 100 * T * Cbig² ≤ N, so T * Cbig² ≤ N / 100, so 100 * T * Cbig² ≤ N.
      have hT_Cbig_N : T * Cbig * Cbig ≤ N := by
        have : T * Cbig * Cbig ≤ 100 * T * Cbig * Cbig := by
          have : 1 ≤ 100 := by norm_num
          calc T * Cbig * Cbig = 1 * (T * Cbig * Cbig) := (one_mul _).symm
            _ ≤ 100 * (T * Cbig * Cbig) := Nat.mul_le_mul_right _ this
            _ = 100 * T * Cbig * Cbig := by ring
        have h2 : 100 * T * Cbig * Cbig = 100 * (Cbig * Cbig * T) := by ring
        omega
      -- The big inequality, proved by nlinarith.
      have hkey : (SS + 2) * Cbig ≤ N := by
        -- We use: a ≤ b ↔ a*a ≤ b*b (for a, b nat, equivalent direction).
        -- Suffices: ((SS+2)*Cbig)² ≤ N².
        -- ((SS+2)*Cbig)² = (SS² + 4 SS + 4) * Cbig²
        -- Use SS² ≤ T(N+1), SS ≤ T(N+1).
        -- ≤ (5T(N+1) + 4) * Cbig²
        -- = 5 * T * Cbig² * N + 5 * T * Cbig² + 4 * Cbig².
        -- Each term controlled.
        have hsq_le : ((SS + 2) * Cbig) * ((SS + 2) * Cbig) ≤ N * N := by
          -- LHS = (SS + 2)^2 * Cbig^2 = (SS² + 4 SS + 4) * Cbig²
          have hLHS : ((SS + 2) * Cbig) * ((SS + 2) * Cbig) =
              SS * SS * (Cbig * Cbig) + 4 * SS * (Cbig * Cbig) + 4 * (Cbig * Cbig) := by ring
          rw [hLHS]
          -- Bound each term.
          have hb1 : SS * SS * (Cbig * Cbig) ≤ T * (N + 1) * (Cbig * Cbig) :=
            Nat.mul_le_mul_right _ hSSsq
          have hb2 : 4 * SS * (Cbig * Cbig) ≤ 4 * (T * (N + 1)) * (Cbig * Cbig) := by
            have : 4 * SS ≤ 4 * (T * (N + 1)) := Nat.mul_le_mul_left 4 hSS_le_TN
            exact Nat.mul_le_mul_right _ this
          -- Sum: ≤ 5 * T * (N + 1) * Cbig² + 4 * Cbig².
          have hsum_le : SS * SS * (Cbig * Cbig) + 4 * SS * (Cbig * Cbig) + 4 * (Cbig * Cbig) ≤
              5 * (T * (N + 1)) * (Cbig * Cbig) + 4 * (Cbig * Cbig) := by
            have : SS * SS * (Cbig * Cbig) + 4 * SS * (Cbig * Cbig) ≤
                T * (N + 1) * (Cbig * Cbig) + 4 * (T * (N + 1)) * (Cbig * Cbig) := by
              omega
            have h2 : T * (N + 1) * (Cbig * Cbig) + 4 * (T * (N + 1)) * (Cbig * Cbig) =
                5 * (T * (N + 1)) * (Cbig * Cbig) := by ring
            omega
          -- Final: 5 * T * (N+1) * Cbig² + 4 * Cbig² ≤ N².
          -- Expand: 5 * T * Cbig² * N + 5 * T * Cbig² + 4 * Cbig² ≤ N².
          -- Use first a coarse bound, then the tighter `100 * T * Cbig² ≤ N`.
          -- Sum: 5N² + 5N + 4N = 5N² + 9N. We need ≤ N². NOPE. So 100 not big enough.
          -- WAIT: I need to use that 100 * T * Cbig² ≤ N, NOT just T * Cbig² ≤ N.
          -- So T * Cbig² ≤ N/100. So 5 * T * Cbig² * N ≤ 5N²/100 = N²/20.
          -- Hmm but I wrote hT_Cbig_N : T * Cbig² ≤ N. Looser.
          -- Let me get a tighter bound.
          have hT_Cbig_N_tight : 100 * (T * (Cbig * Cbig)) ≤ N := by
            have h1 : 100 * (T * (Cbig * Cbig)) = 100 * (Cbig * Cbig * T) := by ring
            rw [h1]; exact hT_Cbig_le_N
          -- Now: 5 * T * (N+1) * Cbig² + 4 * Cbig²
          --    = 5 * T * Cbig² * N + 5 * T * Cbig² + 4 * Cbig².
          -- Bound 5 * T * Cbig² * N ≤ 5 * N * N / 100 = N²/20 ≤ N².
          -- Bound 5 * T * Cbig² ≤ 5 * N / 100 ≤ N.
          -- Bound 4 * Cbig² ≤ 4 * (T * Cbig²) ≤ 4 * N / 100 ≤ N.
          -- Sum: N²/20 + N + N ≤ N² (for N large).
          -- Concrete: N²/20 + 2N ≤ N² requires N²/20 - N² + 2N ≤ 0, i.e., -19N²/20 + 2N ≤ 0,
          -- i.e., 2N ≤ 19N²/20, i.e., 40 ≤ 19N, i.e., N ≥ 40/19 ≈ 2.1. Easy since N ≥ 100.
          -- Use nlinarith.
          have hN_100 : 100 ≤ N := by rw [hN_def2]; omega
          -- Let Y := T * (Cbig * Cbig). Have: 100 * Y ≤ N.
          -- Cbig * Cbig ≤ Y (since T ≥ 1).
          have hCsq_le_Y : Cbig * Cbig ≤ T * (Cbig * Cbig) := by
            calc Cbig * Cbig = 1 * (Cbig * Cbig) := (one_mul _).symm
              _ ≤ T * (Cbig * Cbig) := Nat.mul_le_mul_right _ hT_ge
          -- Rewrite LHS in terms of Y.
          -- 5 * (T * (N + 1)) * (Cbig * Cbig) = 5 * (T * (Cbig * Cbig)) * (N + 1)
          --                                  = 5 * Y * N + 5 * Y.
          -- 4 * (Cbig * Cbig) ≤ 4 * Y.
          -- So total ≤ 5*Y*N + 5*Y + 4*Y = 5*Y*N + 9*Y.
          have hLHS_le : 5 * (T * (N + 1)) * (Cbig * Cbig) + 4 * (Cbig * Cbig) ≤
              5 * (T * (Cbig * Cbig)) * N + 9 * (T * (Cbig * Cbig)) := by
            have h1 : 5 * (T * (N + 1)) * (Cbig * Cbig) =
                5 * (T * (Cbig * Cbig)) * N + 5 * (T * (Cbig * Cbig)) := by ring
            have h2 : 4 * (Cbig * Cbig) ≤ 4 * (T * (Cbig * Cbig)) := by
              apply Nat.mul_le_mul_left; exact hCsq_le_Y
            omega
          -- Now: 5*Y*N + 9*Y ≤ N².
          -- Multiply 100*Y ≤ N by N: 100*Y*N ≤ N*N. So 5*Y*N ≤ N*N/20 ≤ N*N.
          -- Multiply 100*Y ≤ N by 1: 100*Y ≤ N. So 9*Y ≤ 9*N/100 ≤ N (for N ≥ 9*N/100 iff N ≥ 0).
          -- 5*Y*N + 9*Y ≤ ?
          -- It remains to compare `100 * (5 * Y * N + 9 * Y)` with `100 * N^2`.
          have hY_bound : 5 * (T * (Cbig * Cbig)) * N + 9 * (T * (Cbig * Cbig)) ≤ N * N := by
            -- 100 * (5*Y*N + 9*Y) ≤ 5*N² + 9*N ≤ 100*N² (for N ≥ 1).
            -- Step 1: 100 * Y * N ≤ N * N (from 100 * Y ≤ N).
            have step1 : 100 * (T * (Cbig * Cbig)) * N ≤ N * N := by
              have := Nat.mul_le_mul_right N hT_Cbig_N_tight
              linarith
            -- Step 2: 5 * Y * N ≤ N * N (since 5 ≤ 100).
            have step2 : 5 * (T * (Cbig * Cbig)) * N ≤ N * N := by
              have h : 5 * (T * (Cbig * Cbig)) * N ≤ 100 * (T * (Cbig * Cbig)) * N := by
                have : (5 : ℕ) ≤ 100 := by norm_num
                nlinarith
              linarith
            -- Step 3: 9 * Y ≤ N (from 100 * Y ≤ N and 9 ≤ 100).
            have step3 : 9 * (T * (Cbig * Cbig)) ≤ N := by
              have : 9 * (T * (Cbig * Cbig)) ≤ 100 * (T * (Cbig * Cbig)) := by
                have : (9 : ℕ) ≤ 100 := by norm_num
                nlinarith
              linarith
            -- Step 4: combine with the tighter `100 * Y ≤ N`.
            have step4 :
                100 * (5 * (T * (Cbig * Cbig)) * N +
                    9 * (T * (Cbig * Cbig))) ≤ 5 * (N * N) + 9 * N := by
              -- = 500 * Y * N + 900 * Y. Bound each.
              -- 500 * Y * N = 5 * (100 * Y * N) ≤ 5 * (N * N) = 5*N².
              -- 900 * Y = 9 * (100 * Y) ≤ 9 * N.
              have ha : 500 * (T * (Cbig * Cbig)) * N ≤ 5 * (N * N) := by
                have :
                    5 * (100 * (T * (Cbig * Cbig)) * N) =
                      500 * (T * (Cbig * Cbig)) * N := by ring
                have h2 := Nat.mul_le_mul_left 5 step1
                linarith
              have hb : 900 * (T * (Cbig * Cbig)) ≤ 9 * N := by
                have : 9 * (100 * (T * (Cbig * Cbig))) = 900 * (T * (Cbig * Cbig)) := by ring
                have h2 := Nat.mul_le_mul_left 9 hT_Cbig_N_tight
                linarith
              -- 100 * (5*Y*N + 9*Y) = 500 * Y * N + 900 * Y ≤ 5*N² + 9*N.
              have hexpand :
                  100 * (5 * (T * (Cbig * Cbig)) * N +
                      9 * (T * (Cbig * Cbig))) =
                  500 * (T * (Cbig * Cbig)) * N + 900 * (T * (Cbig * Cbig)) := by ring
              linarith
            -- Now 5 * N² + 9 * N ≤ 100 * N² for N ≥ 1.
            have step5 : 5 * (N * N) + 9 * N ≤ 100 * (N * N) := by
              have h1 : 9 * N ≤ 95 * (N * N) := by
                -- 9 N ≤ 95 N² iff 9 ≤ 95 N iff N ≥ 9/95 ≈ 0.1. Since N ≥ 100, easy.
                have hN_le_NN : N ≤ N * N := by
                  rcases Nat.eq_zero_or_pos N with hn | hp
                  · rw [hn]
                  · calc N = N * 1 := (Nat.mul_one _).symm
                      _ ≤ N * N := Nat.mul_le_mul_left _ hp
                have h2 : 9 * N ≤ 9 * (N * N) := Nat.mul_le_mul_left 9 hN_le_NN
                have h3 : 9 * (N * N) ≤ 95 * (N * N) :=
                  Nat.mul_le_mul_right _ (by norm_num : (9 : ℕ) ≤ 95)
                linarith
              linarith
            -- Combine: 100 * (5 Y N + 9 Y) ≤ 5N² + 9N ≤ 100 N², so 5YN + 9Y ≤ N².
            have h6 :
                100 * (5 * (T * (Cbig * Cbig)) * N +
                    9 * (T * (Cbig * Cbig))) ≤ 100 * (N * N) :=
              le_trans step4 step5
            exact Nat.le_of_mul_le_mul_left h6 (by norm_num : 0 < 100)
          linarith
        -- Convert ((SS+2)*Cbig)² ≤ N² to (SS+2)*Cbig ≤ N.
        have hh : (SS + 2) * Cbig ≤ N := by
          rw [show N * N = N ^ 2 from by ring,
              show ((SS + 2) * Cbig) * ((SS + 2) * Cbig) =
                ((SS + 2) * Cbig) ^ 2 from by ring] at hsq_le
          have := (Nat.pow_le_pow_iff_left (n := 2) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq_le
          exact this
        exact hh
      have hbk_lt : badK_finset.card < N + 1 := by
        have h1 : Jbound = Nat.sqrt (maxE * UpperC) + 2 := hJbound_def
        have h2 : Jbound * HEcard ≤ Jbound * Cbig := by
          apply Nat.mul_le_mul_left
          rw [hCbig_def]; omega
        have h3 : Jbound * Cbig ≤ N := by rw [h1]; exact hkey
        omega
      exact hbk_lt
    obtain ⟨k, hk_mem, hk_notin⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rw [hAPseg_def] at hk_mem
    have hk_ge : kStart ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hk_le : k ≤ kStart + N := (Finset.mem_Icc.mp hk_mem).2
    refine ⟨k, hkStart_AP k hk_ge, ?_⟩
    intro j hjJ h hh e he heq
    apply hk_notin
    exact hbadK_contains k hk_le ⟨j, h, e, hjJ, hh, he, heq⟩
  -- Step 6: assemble the final witness from k.
  refine ⟨aσ + k * Tg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- AP membership.
    exact (Nat.add_mul_modulus_modEq_iff).mpr (Nat.ModEq.refl aσ)
  · -- lower < c.
    have : XbadMax ≤ aσ + k * Tg := hk_AP
    have : X₀ ≤ aσ + k * Tg := le_trans hXbadMax_ge_X₀ this
    omega
  · -- L < c.
    have : XbadMax ≤ aσ + k * Tg := hk_AP
    have : X₀ ≤ aσ + k * Tg := le_trans hXbadMax_ge_X₀ this
    omega
  · -- Q positivity.
    have hX₀_le : X₀ ≤ aσ + k * Tg := le_trans hXbadMax_ge_X₀ hk_AP
    have hNpos_le : Npos ≤ aσ + k * Tg := le_trans hX₀_Npos hX₀_le
    exact hNpos (aσ + k * Tg) hNpos_le
  · -- Avoid forbiddenFinite.
    rcases hbadFin_forbid (aσ + k * Tg) with h | h
    · -- Goal: ∀ e ∈ insert 1 Gν, e * (aσ + k*Tg) ∉ forbiddenFinite. Note EE = insert 1 Gν.
      intro e he
      have heE : e ∈ EE := by rw [hEE_def]; exact he
      exact h e heE
    · exfalso; exact hXbadMax_avoid (aσ + k * Tg) hk_AP h
  · -- Avoid main collisions.
    intro j hj h hh e he
    have heE : e ∈ EE := by rw [hEE_def]; exact he
    exact hk_main j hj h hh e heE
/-! ## Correction slots (assembled)

The full correction-slot setup. Given `g ≥ 1` and the data needed for
`finite_switch_values_generate_zmod`, produce the list of correction
denominators `c_ν`, patterns `G_ν`, and increments `b_ν` such that:

  * `b_ν > 0` (positivity of `Q_{G_ν}`)
  * `b_ν ≡ ρ_σ (mod g)` for the assigned residue
  * Reciprocal sum `C_0 := ∑_ν 1/c_ν < δ` (made small by choosing `c_ν` large)
  * Subset sums of `{b_ν}` represent every residue mod `g`
  * No collisions with main slots, between correction slots, etc.

Statement deferred — assembled inside `Theorem1.lean`. -/

end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/Theorem1.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §2 main theorem assembly.

`theorem_1`: For `α ∈ ℚ_{>0}`, `L ≥ 1`, and `p ∈ ℚ[x]` integer-valued, with
positive leading coefficient and no fixed divisor on positive integers, all
sufficiently large integers `m` admit an expression `m = ∑ p(n_i)` with
distinct `L < n_1 < ⋯ < n_k` and `∑ 1/n_i = α`.

Sub-results:
  * `main_window_representation` — multiples of `g` in `[M_0, μ N^{2r}]` are
    subset sums of `A(D j)`, by RSG applied to `q := A ∘ Dpoly / g`.
  * `attainable_interval` — every integer in `[B_N + B_* + M_0, B_N + μ N^{2r}]`
    is an attainable p-sum.
  * `B_diff_tendsto` — `(B_{N+1} - B_N) / N^{2r} → λ` (for explicit `λ`).
  * `intervals_overlap_eventually` — consecutive intervals overlap for large `N`.

The RSG input is supplied by the proved `roth_szekeres_graham` wrapper in
`Basic.lean`.
-/

namespace PolynomialEgyptianSums

open _root_.Filter _root_.Polynomial _root_.Finset

/-! ## Construction-data records

The non-constant branch of `theorem_1` constructs auxiliary data in two
phases. Splitting them into records keeps the proof modular and makes the
RSG inputs explicit. -/

/-- **First phase**: choose `J` so that the asymptotic threshold conditions
hold. The key facts are:
  * `1 ≤ J`,
  * `A(D j) > 0` for all `j ≥ J` (positivity past the leading-coefficient
    threshold of `A p`),
  * `1/(P u_J) < α` (the telescoping head leaves room for filler),
  * `L < D J` and `L < τ J` (denominator threshold respected). -/
structure MainChoice (α : ℚ) (L : ℕ) (p : ℚ[X]) (hp : IntValued p) : Type where
  J : ℕ
  hJ_pos : 1 ≤ J
  hA_pos :
    ∀ j : ℕ, J ≤ j →
      0 < intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ)
  hleft_small :
    (1 : ℚ) / ((P : ℚ) * (u J : ℚ)) < α
  hD_gt_L : L < D J
  htau_base_gt_L : L < tau J

/-- **Second phase**: extract the gcd `g` of `A(D j)` values for `j ≥ J`,
along with the no-prime-fixed-divisor RSG hypothesis for the quotient
polynomial `qPoly p md.J g`. The `hg_no_prime_fixed_quot` field is the key
RSG bridge: it says that for every prime `ℓ`, some quotient value
`(qPoly p md.J g).eval (t : ℚ) ≠ 0 (mod ℓ)` for `t ≥ 1`. -/
structure MainGCDData
    {α : ℚ} {L : ℕ} (p : ℚ[X]) (hp : IntValued p)
    (md : MainChoice α L p hp) : Type where
  g : ℕ
  hg_pos : 1 ≤ g
  hg_dvd :
    ∀ j : ℕ, md.J ≤ j →
      (g : ℤ) ∣
        intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ)
  hg_no_prime_fixed_quot :
    ∀ ℓ : ℕ, ℓ.Prime →
      ∃ t : ℕ, 1 ≤ t ∧ ∃ z : ℤ,
        (z : ℚ) = (qPoly p md.J g).eval (t : ℚ) ∧
        ¬ ((ℓ : ℤ) ∣ z)

set_option linter.unusedVariables false in
/-- Constructor for `MainGCDData`: given a fixed `MainChoice md` (so `J` is
chosen and `A(D j) > 0` for `j ≥ J`), extract the gcd `g` of the integer
values `A(D j) : j ≥ J` (as the natAbs of the generator of
`Ideal.span (mainValueSet p hp md.J)`), prove `1 ≤ g` and divisibility,
and prove the no-prime-fixed-divisor RSG hypothesis for the quotient
values. -/
lemma chooseMainGCDData {α : ℚ} {L : ℕ} (p : ℚ[X]) (hp : IntValued p)
    (h_nonconst : 1 ≤ p.natDegree) (h_lead_pos : 0 < p.leadingCoeff)
    (md : MainChoice α L p hp) :
    Nonempty (MainGCDData p hp md) := by
  classical
  -- The ideal we extract a generator from.
  set I : Ideal ℤ := Ideal.span (mainValueSet p hp md.J) with hI_def
  -- ℤ is a PID, so I is principal.
  have hI_principal : Submodule.IsPrincipal I := IsPrincipalIdealRing.principal I
  set z : ℤ := Submodule.IsPrincipal.generator I with hz_def
  set g : ℕ := z.natAbs with hg_def
  -- Span = ⟨z⟩.
  have hI_span : Ideal.span ({z} : Set ℤ) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  -- The value at j = md.J is in mainValueSet, hence in I, and is positive.
  have hA_J_pos : 0 < intEval (A p) (A_intValued p hp) ((D md.J : ℕ) : ℤ) :=
    md.hA_pos md.J (le_refl _)
  have hA_J_in_set :
      intEval (A p) (A_intValued p hp) ((D md.J : ℕ) : ℤ)
        ∈ mainValueSet p hp md.J := ⟨md.J, le_refl _, rfl⟩
  have hA_J_in_I :
      intEval (A p) (A_intValued p hp) ((D md.J : ℕ) : ℤ) ∈ I :=
    Ideal.subset_span hA_J_in_set
  -- I ≠ ⊥ since it contains a positive integer.
  have hI_ne_bot : I ≠ ⊥ := by
    intro h_bot
    have : intEval (A p) (A_intValued p hp) ((D md.J : ℕ) : ℤ) = 0 := by
      have hmem : intEval (A p) (A_intValued p hp) ((D md.J : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := by
        rw [← h_bot]; exact hA_J_in_I
      simpa [Ideal.mem_bot] using hmem
    omega
  -- Hence z ≠ 0, so g ≥ 1.
  have hz_ne_zero : z ≠ 0 := by
    intro hz0
    apply hI_ne_bot
    rw [Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, ← hz_def]
    exact hz0
  have hg_pos : 1 ≤ g := by
    have : 0 < g := Int.natAbs_pos.mpr hz_ne_zero
    omega
  -- Divisibility: for j ≥ md.J, intEval (A p) (D j) ∈ I, hence z ∣ it, hence g ∣ it.
  have hg_dvd :
      ∀ j : ℕ, md.J ≤ j →
        (g : ℤ) ∣ intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ) := by
    intro j hj
    have hmem : intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ) ∈ I :=
      Ideal.subset_span ⟨j, hj, rfl⟩
    rw [← hI_span, Ideal.mem_span_singleton] at hmem
    -- z ∣ value, hence (z.natAbs : ℤ) ∣ value.
    rw [hg_def, Int.natAbs_dvd]
    exact hmem
  -- Step 4: no-prime-fixed-quot. Use that g ∈ I (the generator) is a finite ℤ-combo
  -- of values from mainValueSet. Dividing by g yields 1 = ∑ cᵢ (sᵢ/g), so any prime
  -- dividing every quotient would divide 1 — contradiction.
  have hg_no_prime_fixed_quot :
      ∀ ℓ : ℕ, ℓ.Prime →
        ∃ t : ℕ, 1 ≤ t ∧ ∃ z' : ℤ,
          (z' : ℚ) = (qPoly p md.J g).eval (t : ℚ) ∧
          ¬ ((ℓ : ℤ) ∣ z') := by
    intro ℓ hℓ
    -- We argue by contradiction: assume ℓ divides every quotient (qPoly).eval(t).
    by_contra h_no
    push Not at h_no
    -- After negating ∃ t, ∃ z', ..., we get ∀ t ≥ 1, ∀ z', if (z' = ...) then ℓ ∣ z'.
    have hℓ_dvd_quot : ∀ t : ℕ, 1 ≤ t → ∀ z' : ℤ,
        (z' : ℚ) = (qPoly p md.J g).eval (t : ℚ) → (ℓ : ℤ) ∣ z' := h_no
    -- The key idea: derive (ℓ * g : ℤ) ∣ a for every a ∈ mainValueSet,
    -- hence (ℓ * g : ℤ) ∣ z (the principal generator). But z.natAbs = g, so |z| = g,
    -- so ℓ * g ∣ ±g, forcing ℓ ∣ 1, contradiction.
    -- For each j ≥ md.J, ℓ * g ∣ intEval (A p) (D j).
    have hℓg_dvd : ∀ j : ℕ, md.J ≤ j →
        ((ℓ : ℤ) * (g : ℤ)) ∣ intEval (A p) (A_intValued p hp) ((D j : ℕ) : ℤ) := by
      intro j hj
      -- t := j - md.J + 1
      set t : ℕ := j - md.J + 1 with ht_def
      have ht_pos : 1 ≤ t := by omega
      have ht_eq : md.J + t - 1 = j := by omega
      -- Quotient value as integer:
      have hg_dvd_j := hg_dvd j hj
      obtain ⟨q, hq⟩ := hg_dvd_j
      -- (q : ℚ) = (qPoly).eval (t : ℚ)
      have hq_eq_eval : (q : ℚ) = (qPoly p md.J g).eval (t : ℚ) := by
        rw [qPoly_eval_at_succ p hp md.J g t ht_pos, ht_eq]
        rw [hq]
        push_cast
        have hg_ne : (g : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mp hg_pos)
        field_simp
      -- ℓ ∣ q.
      have hℓ_dvd_q : (ℓ : ℤ) ∣ q := hℓ_dvd_quot t ht_pos q hq_eq_eval
      -- So ℓ * g ∣ g * q = intEval (A p) (D j).
      obtain ⟨q', hq'⟩ := hℓ_dvd_q
      refine ⟨q', ?_⟩
      rw [hq, hq']
      ring
    -- Hence I ⊆ ⟨ℓ * g⟩.
    have hI_le : I ≤ Ideal.span ({(ℓ : ℤ) * (g : ℤ)} : Set ℤ) := by
      rw [hI_def]
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨j, hj, hx_eq⟩ := hx
      have : x ∈ Ideal.span ({(ℓ : ℤ) * (g : ℤ)} : Set ℤ) := by
        rw [Ideal.mem_span_singleton, hx_eq]
        exact hℓg_dvd j hj
      exact this
    -- z ∈ I ⊆ ⟨ℓ * g⟩, so ℓ * g ∣ z.
    have hz_mem_I : z ∈ I := Submodule.IsPrincipal.generator_mem I
    have hℓg_dvd_z : ((ℓ : ℤ) * (g : ℤ)) ∣ z := by
      have hz_in : z ∈ Ideal.span ({(ℓ : ℤ) * (g : ℤ)} : Set ℤ) := hI_le hz_mem_I
      rwa [Ideal.mem_span_singleton] at hz_in
    -- (g : ℤ) = z.natAbs, so |z| = g, so z = ±g. Hence ℓ * g ∣ ±g, so ℓ ∣ 1.
    have hg_eq_natAbs : (g : ℤ) = z.natAbs := by rw [hg_def]
    -- z = g or z = -g.
    rcases Int.natAbs_eq z with hpos | hneg
    · -- z = z.natAbs = g
      have hz_eq_g : z = (g : ℤ) := by rw [hpos, hg_eq_natAbs]
      rw [hz_eq_g] at hℓg_dvd_z
      -- (ℓ * g : ℤ) ∣ (g : ℤ).
      have hg_pos_int : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
      have : (ℓ : ℤ) ∣ 1 := by
        rcases hℓg_dvd_z with ⟨k, hk⟩
        -- (g : ℤ) = ℓ * g * k = g * (ℓ * k), cancel g.
        have hg_ne : (g : ℤ) ≠ 0 := ne_of_gt hg_pos_int
        have hk' : (1 : ℤ) = ℓ * k := by
          have : (g : ℤ) * 1 = (g : ℤ) * (ℓ * k) := by linarith
          exact (mul_left_cancel₀ hg_ne this)
        exact ⟨k, hk'⟩
      -- ℓ prime, so ℓ ≥ 2, so ℓ ∤ 1.
      have hℓ_ge_two : 2 ≤ ℓ := hℓ.two_le
      have h_le : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) this
      have h_ℓ_ge2_int : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ_ge_two
      omega
    · -- z = -z.natAbs = -g
      have hz_eq_neg_g : z = -(g : ℤ) := by rw [hneg, hg_eq_natAbs]
      rw [hz_eq_neg_g] at hℓg_dvd_z
      have hg_pos_int : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
      have hℓg_dvd_g : ((ℓ : ℤ) * (g : ℤ)) ∣ (g : ℤ) := by
        rcases hℓg_dvd_z with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        linarith
      have hℓ_dvd_one : (ℓ : ℤ) ∣ 1 := by
        rcases hℓg_dvd_g with ⟨k, hk⟩
        have hg_ne : (g : ℤ) ≠ 0 := ne_of_gt hg_pos_int
        have hk' : (1 : ℤ) = ℓ * k := by
          have : (g : ℤ) * 1 = (g : ℤ) * (ℓ * k) := by linarith
          exact (mul_left_cancel₀ hg_ne this)
        exact ⟨k, hk'⟩
      have hℓ_ge_two : 2 ≤ ℓ := hℓ.two_le
      have h_le : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hℓ_dvd_one
      have h_ℓ_ge2_int : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ_ge_two
      omega
  exact ⟨{ g := g, hg_pos := hg_pos, hg_dvd := hg_dvd,
           hg_no_prime_fixed_quot := hg_no_prime_fixed_quot }⟩

/-! ### Construction-data records: corrections and fillers

These records package the correction-slot and filler-denominator data for
the non-constant branch of `theorem_1`. Together with `MainChoice` and
`MainGCDData` (above), they form the four structural pieces needed for the
final assembly. -/

/-! ### Bookkeeping for the final interval assembly -/

/-! ### Explicit final denominator blocks

The final construction starts with one denominator for each main slot and
correction slot, then replaces selected slots by their Egyptian-pattern
multiples. These definitions keep the concrete final `Finset ℕ` separate from
the indexed sum identities below. -/

abbrev MainUnswitchedIndex {α : ℚ} {L : ℕ} {p : ℚ[X]} {hp : IntValued p}
    (md : MainChoice α L p hp) (N : ℕ) (S : Finset ℕ) :=
  {j : ℕ // j ∈ Finset.Icc md.J N \ S}

noncomputable instance mainUnswitchedIndexFintype
    {α : ℚ} {L : ℕ} {p : ℚ[X]} {hp : IntValued p}
    (md : MainChoice α L p hp) (N : ℕ) (S : Finset ℕ) :
    Fintype (MainUnswitchedIndex md N S) :=
  Fintype.ofFinset (Finset.Icc md.J N \ S) (by intro x; rfl)

lemma mainUnswitchedIndex_sum {α : ℚ} {L : ℕ} {p : ℚ[X]} {hp : IntValued p}
    (md : MainChoice α L p hp) (N : ℕ) (S : Finset ℕ)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ j : MainUnswitchedIndex md N S, f j.1) =
      ∑ j ∈ Finset.Icc md.J N \ S, f j := by
  rw [← Finset.sum_attach (Finset.Icc md.J N \ S) f]
  rfl

lemma intEval_fintype_sum_cast (p : ℚ[X]) (hp : IntValued p)
    {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    ((∑ i : ι, intEval p hp ((d i : ℕ) : ℤ) : ℤ) : ℚ) =
      ∑ i : ι, p.eval ((d i : ℕ) : ℚ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [intEval_spec]
  rfl

lemma witness_of_denominator_finset (α : ℚ) (L m : ℕ) (p : ℚ[X])
    (E : Finset ℕ) (hE_nonempty : E.Nonempty)
    (hE_gt_L : ∀ n ∈ E, L < n)
    (hrecip : α = ∑ n ∈ E, (1 : ℚ) / (n : ℚ))
    (hsum : (m : ℚ) = ∑ n ∈ E, p.eval ((n : ℕ) : ℚ)) :
    ∃ (k : ℕ) (n : Fin (k + 1) → ℕ),
      StrictMono n ∧ (L < n 0) ∧
      (α = ∑ i, (1 : ℚ) / (n i)) ∧
      ((m : ℚ) = ∑ i, p.eval ((n i : ℕ) : ℚ)) := by
  classical
  let c : ℕ := E.card
  have hc_pos : 1 ≤ c := by
    dsimp [c]
    exact Finset.card_pos.mpr hE_nonempty
  let g : Fin c ↪o ℕ := E.orderEmbOfFin (by rfl : E.card = c)
  have hc_succ : c - 1 + 1 = c := Nat.sub_add_cancel hc_pos
  refine ⟨c - 1, fun i => g (Fin.cast hc_succ i), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply g.strictMono
    exact Fin.cast_lt_cast hc_succ |>.mpr hij
  · have h0_mem : g (Fin.cast hc_succ 0) ∈ E :=
      E.orderEmbOfFin_mem (by rfl : E.card = c) _
    exact hE_gt_L _ h0_mem
  · rw [hrecip]
    have h_image : Finset.image (⇑g) Finset.univ = E :=
      E.image_orderEmbOfFin_univ (by rfl : E.card = c)
    rw [← h_image]
    rw [Finset.sum_image (fun a _ b _ hab => g.injective hab)]
    symm
    apply Finset.sum_equiv (Fin.castOrderIso hc_succ).toEquiv
    · intro i
      simp
    · intro i _
      rfl
  · rw [hsum]
    have h_image : Finset.image (⇑g) Finset.univ = E :=
      E.image_orderEmbOfFin_univ (by rfl : E.card = c)
    rw [← h_image]
    rw [Finset.sum_image (fun a _ b _ hab => g.injective hab)]
    symm
    apply Finset.sum_equiv (Fin.castOrderIso hc_succ).toEquiv
    · intro i
      simp
    · intro i _
      rfl

lemma witness_of_fintype_denominators (α : ℚ) (L m : ℕ) (p : ℚ[X])
    {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ)
    (hd_inj : Function.Injective d) (hd_gt_L : ∀ i, L < d i)
    (hrecip : α = ∑ i : ι, (1 : ℚ) / (d i : ℚ))
    (hsum : (m : ℚ) = ∑ i : ι, p.eval ((d i : ℕ) : ℚ)) :
    ∃ (k : ℕ) (n : Fin (k + 1) → ℕ),
      StrictMono n ∧ (L < n 0) ∧
      (α = ∑ i, (1 : ℚ) / (n i)) ∧
      ((m : ℚ) = ∑ i, p.eval ((n i : ℕ) : ℚ)) := by
  classical
  let E : Finset ℕ := Finset.univ.image d
  have hE_nonempty : E.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨d i, by simp [E]⟩
  have hE_gt_L : ∀ n ∈ E, L < n := by
    intro n hn
    change n ∈ Finset.univ.image d at hn
    rw [Finset.mem_image] at hn
    obtain ⟨i, _, rfl⟩ := hn
    exact hd_gt_L i
  have hE_recip : α = ∑ n ∈ E, (1 : ℚ) / (n : ℚ) := by
    rw [hrecip]
    dsimp [E]
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact hd_inj hab
  have hE_sum : (m : ℚ) = ∑ n ∈ E, p.eval ((n : ℕ) : ℚ) := by
    rw [hsum]
    dsimp [E]
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact hd_inj hab
  exact witness_of_denominator_finset α L m p E hE_nonempty hE_gt_L hE_recip hE_sum

/-! ### Quotient-gcd bridge reference statement

If `g` is the positive generator of `Ideal.span (mainValueSet p hp md.J)`,
then the quotient values `(qPoly p md.J g).eval (t : ℚ)` (for `t ≥ 1`)
generate the unit ideal in `ℤ`. Equivalently, no prime `ℓ` divides every
quotient value.

Mathematically: `g = gcd { A(D j) : j ≥ J }` by construction. Dividing the
spanning set by `g` gives values whose gcd is 1, so no prime divides them
all. RSG's `h_gcd_one` hypothesis is exactly this.

The full proof is implemented in `chooseMainGCDData`; the definition below
keeps the target statement shape available by name. -/
end PolynomialEgyptianSums

/-! =============================================================
    Section from: Erdos/P283/Corollary351.lean
    ============================================================= -/

/-
Erdős Problems 283 + 351 — §3 Corollary 7 (strong completeness, #351).

Three cases:

  * `corollary_7_zero`             — `p = 0`: every positive integer is a sum
                                      of distinct unit reciprocals (Lemma 3).
  * `corollary_7_pos_leading`      — `p ≠ 0` with positive leading coefficient:
                                      reduce to integer polynomial `q := Dp/h`,
                                      apply `theorem_1` for each residue
                                      `r ∈ {1, …, h}`.
  * `not_strongly_complete_of_neg_leadingCoeff` — `p` has negative leading
                                                   coefficient: bounded above,
                                                   so not strongly complete
                                                   (optional; FC #351 doesn't
                                                   need it).
-/

namespace PolynomialEgyptianSums

/-! ## Case `p = 0` -/

/-! ## Case positive leading coefficient -/

/-! ### Helper lemmas for `corollary_7_pos_leading` -/

/-! ## Case negative leading coefficient (impossibility) -/

/-! ## Combined corollary 7 statement -/

end PolynomialEgyptianSums

end

/-! ### Upstream module `UnitFractions/Definitions.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace UnitFractions

open _root_.Filter _root_.Real _root_.Finset _root_.Nat
noncomputable section
attribute [local instance] Classical.propDecidable

def rec_sum (A : Finset ℕ) : ℚ := A.sum fun n ↦ (1 : ℚ) / n

lemma rec_sum_disjoint {A B : Finset ℕ} (h : Disjoint A B) :
    rec_sum (A ∪ B) = rec_sum A + rec_sum B := by
  simpa [rec_sum] using (Finset.sum_union h (f := fun n : ℕ ↦ (1 : ℚ) / n))

@[simp] lemma rec_sum_empty : rec_sum ∅ = 0 := by simp [rec_sum]

lemma rec_sum_nonneg {A : Finset ℕ} : 0 ≤ rec_sum A :=
  by
    simpa [rec_sum] using
      (sum_nonneg fun i (_hi : i ∈ A) ↦
        div_nonneg zero_le_one (show 0 ≤ (i : ℚ) by exact_mod_cast Nat.zero_le i))

/--
This is A_q in the paper.
-/
def local_part (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  A.filter fun n ↦ q ∣ n ∧ Nat.Coprime q (n / q)

lemma mem_local_part {A : Finset ℕ} {q : ℕ} (n : ℕ) :
    n ∈ local_part A q ↔ n ∈ A ∧ q ∣ n ∧ Nat.Coprime q (n / q) := by
  rw [local_part, mem_filter]

/--
This is Q_A in the paper. The definition looks a bit different, but `mem_ppowers_in_set` shows
it's the same thing.
-/
def ppowers_in_set (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun n ↦ n.divisors.filter fun q ↦ IsPrimePow q ∧ Nat.Coprime q (n / q)

@[simp] lemma ppowers_in_set_empty : ppowers_in_set ∅ = ∅ := Finset.biUnion_empty

lemma ppowers_in_set_insert_zero (A : Finset ℕ) :
    ppowers_in_set (insert 0 A) = ppowers_in_set A := by
  rw [ppowers_in_set, ppowers_in_set, Finset.biUnion_insert, Nat.divisors_zero, filter_empty,
    empty_union]

lemma mem_ppowers_in_set {A : Finset ℕ} {q : ℕ} :
    q ∈ ppowers_in_set A ↔ IsPrimePow q ∧ (local_part A q).Nonempty := by
  constructor
  · intro h
    rcases mem_biUnion.mp h with ⟨n, hnA, hq⟩
    rw [mem_filter, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hqdiv, _hn0⟩, hpp, hcop⟩
    exact ⟨hpp, ⟨n, by simpa [local_part, hnA, hqdiv, hcop]⟩⟩
  · rintro ⟨hpp, ⟨n, hnlocal⟩⟩
    rcases (mem_local_part (A := A) (q := q) n).mp hnlocal with ⟨hnA, hqdiv, hcop⟩
    have hn0 : n ≠ 0 := by
      intro hn0
      have : q = 1 := by simpa [hn0] using hcop
      exact hpp.ne_one this
    refine mem_biUnion.mpr ⟨n, hnA, ?_⟩
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hqdiv, hn0⟩, hpp, hcop⟩

namespace Nat

lemma pow_eq_one_iff {n k : ℕ} : n ^ k = 1 ↔ n = 1 ∨ k = 0 := by
  exact _root_.pow_eq_one_iff

end Nat

lemma factorization_disjoint_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Disjoint a.factorization.support b.factorization.support ↔ a.Coprime b := by
  simpa [Nat.support_factorization] using (Nat.disjoint_primeFactors ha hb)

lemma factorization_eq_iff {n p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ∣ n ∧ (p ^ k).Coprime (n / p ^ k) ↔ n.factorization p = k := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hpow : p ^ k = 1 := by simpa using h₂
      exact (hk ((Nat.pow_eq_one_iff.mp hpow).resolve_left hp.ne_one)).elim
    have hp_mem : p ∈ (p ^ k).primeFactorsList := by
      rw [Nat.mem_primeFactorsList_iff_dvd (pow_ne_zero _ hp.ne_zero) hp]
      exact dvd_pow_self _ hk
    have hfac :=
      Nat.factorization_eq_of_coprime_left (a := p ^ k) (b := n / p ^ k) h₂ hp_mem
    rw [Nat.mul_div_cancel' h₁] at hfac
    rw [hfac, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  · intro hk'
    have hn : n ≠ 0 := by
      intro hn0
      simp [hn0] at hk'
      exact hk hk'.symm
    have hdvd : p ^ k ∣ n := by
      have hkle : k ≤ n.factorization p := hk'.ge
      exact (hp.pow_dvd_iff_le_factorization hn).2 hkle
    refine ⟨hdvd, ?_⟩
    have hdiv0 : n / p ^ k ≠ 0 := by
      exact Nat.ne_of_gt <| Nat.div_pos (Nat.le_of_dvd hn.bot_lt hdvd) (pow_pos hp.pos _)
    rw [← factorization_disjoint_iff (pow_ne_zero _ hp.ne_zero) hdiv0]
    rw [Nat.factorization_div hdvd, Nat.Prime.factorization_pow hp,
      Finsupp.support_single _ hk,
      disjoint_singleton_left, Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply, ne_eq,
      tsub_eq_zero_iff_le, not_not, Finsupp.single_eq_same, hk']

lemma mem_ppowers_in_set' {A : Finset ℕ} {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ∈ ppowers_in_set A ↔ ∃ n ∈ A, n.factorization p = k := by
  rw [mem_ppowers_in_set, and_iff_right (hp.isPrimePow.pow hk)]
  constructor
  · rintro ⟨n, hnlocal⟩
    rcases (mem_local_part (A := A) (q := p ^ k) n).mp hnlocal with ⟨hnA, hdvd, hcop⟩
    exact ⟨n, hnA, (factorization_eq_iff hp hk).1 ⟨hdvd, hcop⟩⟩
  · rintro ⟨n, hnA, hfac⟩
    have hq := (factorization_eq_iff hp hk).2 hfac
    exact ⟨n, (mem_local_part (A := A) (q := p ^ k) n).2 ⟨hnA, hq.1, hq.2⟩⟩

lemma ppowers_in_set_nonempty {A : Finset ℕ} (hA : ∃ n ∈ A, 2 ≤ n) :
    (ppowers_in_set A).Nonempty := by
  obtain ⟨n, hn, hn'⟩ := hA
  have hne : n ≠ 1 := by linarith
  have hn0 : n ≠ 0 := by linarith
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpk : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn0 hpdvd).ne'
  exact ⟨p ^ n.factorization p, (mem_ppowers_in_set' hp hpk).2 ⟨n, hn, rfl⟩⟩

def is_smooth (y : ℝ) (n : ℕ) : Prop := ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ y

end

end UnitFractions

end

/-! ### Upstream module `UnitFractions/ForMathlib/IntegralRPow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
noncomputable section

/-!
This file is mostly a compatibility layer for the old Lean 3 `for_mathlib/integral_rpow` file.
All of the main half-line `rpow` lemmas are now available in Mathlib 4 under standard names.
-/

end
end

/-! ### Upstream module `UnitFractions/ForMathlib/Misc.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
This file only reintroduces the pieces of `src/for_mathlib/misc.lean` that are not already
available in Mathlib4 under the same names.

In particular, Mathlib4 already provides results such as:
* `Rat.cast_sum`
* `Finset.filter_comm`
* `Finset.one_le_prod`
* `Real.finsetProd_rpow`
* `Real.self_le_rpow_of_one_le`
* `Real.self_le_rpow_of_le_one`
* the add-one interval lemmas in `Finset` and `Set`
-/

@[simp] theorem Ico_inter_Icc_consecutive {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (a b c : α) : Finset.Ico a b ∩ Finset.Icc b c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
  exact (not_lt_of_ge (Finset.mem_Icc.mp hx₂).1) (Finset.mem_Ico.mp hx₁).2

theorem one_le_prod {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
    [PosMulMono R] {f : ι → R} {s : Finset ι}
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ (∏ i ∈ s, f i) := by
  simpa using (Finset.one_le_prod (s := s) (f := f) h1)

@[to_additive]
theorem prod_powerset_compl {α β : Type*} [DecidableEq α] [CommMonoid β]
    (s : Finset α) (f : Finset α → β) :
    (∏ x ∈ s.powerset, f (s \ x)) = ∏ x ∈ s.powerset, f x := by
  refine Finset.prod_bij' (fun x _ ↦ s \ x) (fun x _ ↦ s \ x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro x hx
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro x hx
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hx)
  · intro x hx
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hx)
  · intro x hx
    rfl

end

/-! ### Upstream module `UnitFractions/ForMathlib/BasicEstimates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
noncomputable section

open _root_.Asymptotics _root_.Filter _root_.Finset _root_.MeasureTheory _root_.Real _root_.Set
open scoped _root_.ArithmeticFunction ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators
open scoped _root_.Chebyshev Nat.Prime _root_.Topology

/-!
This file contains the Lean 4 statement port of the old Lean 3
`for_mathlib/basic_estimates` file.

When a result already exists upstream in Mathlib 4, this file prefers the
Mathlib version instead of reintroducing a duplicate local theorem.
-/

theorem tendsto_log_coe_at_top : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

section Summatory

variable {M : Type*} [AddCommMonoid M]

/--
Given a function `a : ℕ → M`, this is the sum `∑ k ≤ n ≤ x, a n`.
-/
def summatory (a : ℕ → M) (k : ℕ) (x : ℝ) : M :=
  ∑ n ∈ Finset.Icc k ⌊x⌋₊, a n

theorem summatory_nat (a : ℕ → M) (k n : ℕ) :
    summatory a k n = ∑ i ∈ Finset.Icc k n, a i := by
  simp [summatory]

theorem summatory_eq_floor (a : ℕ → M) {k : ℕ} (x : ℝ) :
    summatory a k x = summatory a k ⌊x⌋₊ := by
  rw [summatory, summatory, Nat.floor_natCast]

end Summatory

section PrimeSummatory

variable {M : Type*} [AddCommMonoid M]

/--
Given a function `a : ℕ → M`, this is the sum `∑ k ≤ p ≤ x, a p`
where `p` ranges over primes.
-/
def prime_summatory (a : ℕ → M) (k : ℕ) (x : ℝ) : M :=
  ∑ n ∈ (Finset.Icc k ⌊x⌋₊).filter Nat.Prime, a n

theorem prime_summatory_eq_summatory (a : ℕ → M) :
    prime_summatory a = summatory (fun n => if n.Prime then a n else 0) := by
  ext k x
  simp [prime_summatory, summatory, Finset.sum_filter]

end PrimeSummatory

open _root_.Nat in
theorem _root_.Nat.cast_floor_eq_cast_int_floor {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋₊ : ℝ) = ⌊a⌋ := by
  exact natCast_floor_eq_intCast_floor ha

theorem log_le_log_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  Real.strictMonoOn_log.monotoneOn (by simpa) (by simpa using lt_of_lt_of_le hx hxy) hxy

theorem von_mangoldt_upper {n : ℕ} : Λ n ≤ log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log

abbrev chebyshev_first : ℝ → ℝ := Chebyshev.theta
abbrev chebyshev_second : ℝ → ℝ := Chebyshev.psi

theorem prime_counting_eq_card_primes {x : ℕ} :
    π x = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting' (x + 1)]
  congr 1
  ext p
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, and_assoc]
  constructor
  · rintro ⟨hp1, hp2⟩
    exact ⟨hp2.one_le, hp1, hp2⟩
  · rintro ⟨hp1, hp2, hp3⟩
    exact ⟨hp2, hp3⟩

theorem my_mul_thing : ∀ {n : ℕ}, (0 : ℝ) ≤ (n - 1) * n
  | 0 => by norm_num
  | n + 1 => by
      simpa using (show (0 : ℝ) ≤ (n : ℝ) * (n + 1) by positivity)

section SummatoryExtra

variable {M : Type*} [AddCommMonoid M] (a : ℕ → M)

lemma summatory_eq_of_lt_one {k : ℕ} {x : ℝ} (hk : k ≠ 0) (hx : x < k) :
  summatory a k x = 0 := by
  rw [summatory, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
  exact (Nat.floor_lt' hk).2 hx

@[simp] lemma summatory_self {k : ℕ} : summatory a k k = a k := by
  simp [summatory]

lemma summatory_succ (k n : ℕ) (hk : k ≤ n + 1) :
  summatory a k (n+1) = a (n + 1) + summatory a k n := by
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by exact_mod_cast rfl]
  rw [summatory_nat, summatory_nat]
  have hIcc : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
    ext i
    simp [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert]
  · intro hmem
    exact Nat.not_succ_le_self n (Finset.mem_Icc.mp hmem).2

lemma summatory_succ_sub {M : Type*} [AddCommGroup M] (a : ℕ → M) (k : ℕ) (n : ℕ)
  (hk : k ≤ n + 1) :
  a (n + 1) = summatory a k (n + 1) - summatory a k n := by
  rw [summatory_succ (a := a) k n hk, add_sub_cancel_right]

lemma abs_summatory_le_sum {M : Type*} [SeminormedAddCommGroup M] (a : ℕ → M)
    {k : ℕ} {x : ℝ} :
  ‖summatory a k x‖ ≤ ∑ i ∈ Finset.Icc k (⌊x⌋₊), ‖a i‖ := by
  simpa [summatory] using
    (norm_sum_le (s := Finset.Icc k (⌊x⌋₊)) (f := fun i => a i))

lemma summatory_const_one {x : ℝ} :
  summatory (fun _ ↦ (1 : ℝ)) 1 x = (⌊x⌋₊ : ℝ) := by
  simp [summatory]

lemma summatory_nonneg' {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] {a : ℕ → M}
    (k : ℕ) (x : ℝ) (ha : ∀ (i : ℕ), k ≤ i → (i : ℝ) ≤ x → 0 ≤ a i)
    (hk : k ≠ 0) :
  0 ≤ summatory a k x := by
  rw [summatory]
  refine Finset.sum_nonneg ?_
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi0 : i ≠ 0 := by
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_iff_ne_zero.mpr hk) hi.1)
  exact ha i hi.1 ((Nat.le_floor_iff' hi0).1 hi.2)

lemma summatory_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] (a : ℕ → M)
    (x : ℝ) (k : ℕ) (ha : ∀ (i : ℕ), 0 ≤ a i) :
  0 ≤ summatory a k x := by
  rw [summatory]
  exact Finset.sum_nonneg (fun i _ ↦ ha i)

lemma summatory_monotone_of_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (a : ℕ → M)
  (k : ℕ)
  (ha : ∀ (i : ℕ), 0 ≤ a i) :
  Monotone (summatory a k) := by
  intro i j hij
  rw [summatory, summatory]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hij)
  · intro n _ _; exact ha n

lemma abs_summatory_bound {M : Type*} [SeminormedAddCommGroup M] (a : ℕ → M) (k z : ℕ)
  {x : ℝ} (hx : x ≤ z) :
  ‖summatory a k x‖ ≤ ∑ i ∈ Finset.Icc k z, ‖a i‖ := by
  exact (abs_summatory_le_sum a).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_of_le hx))
      (by intro i _ _; exact norm_nonneg _)

@[fun_prop] lemma measurable_summatory {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
  {k : ℕ} {a : ℕ → M} :
  Measurable (summatory a k) := by
  change Measurable ((fun y ↦ ∑ i ∈ Finset.Icc k y, a i) ∘ Nat.floor)
  exact measurable_from_nat.comp Nat.measurable_floor

end SummatoryExtra

open _root_.Finset in
lemma _root_.Finset.Icc_eq_insert_Icc_succ {a b : ℕ} (h : a ≤ b) :
    Finset.Icc a b = insert a (_root_.Finset.Icc (a + 1) b) := by
  simpa using (Finset.insert_Icc_succ_left_eq_Icc h).symm

@[simp] lemma _root_.Nat.floor_two {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    [IsStrictOrderedRing R] :
  ⌊(2 : R)⌋₊ = 2 := by
  simp

lemma partial_summation_integrable {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    {f : ℝ → 𝕜} {x y : ℝ} {k : ℕ} (hf' : IntegrableOn f (Icc x y)) :
  IntegrableOn (summatory a k * f) (Icc x y) := by
  let b := ∑ i ∈ Finset.Icc k ⌈y⌉₊, ‖a i‖
  have hsmul : IntegrableOn (b • f) (Icc x y) := Integrable.smul b hf'
  refine hsmul.integrable.mono ?_ ?_
  · exact measurable_summatory.aestronglyMeasurable.mul hf'.1
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun z hz => ?_)
    rw [Pi.mul_apply, norm_mul, Pi.smul_apply, norm_smul]
    refine mul_le_mul_of_nonneg_right ((abs_summatory_bound _ _ ⌈y⌉₊ ?_).trans ?_)
      (norm_nonneg _)
    · exact hz.2.trans (Nat.le_ceil y)
    · rw [Real.norm_eq_abs]
      exact le_abs_self b

theorem partial_summation {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (f f' : ℝ → 𝕜)
    {k : ℕ} {x : ℝ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Icc (k : ℝ) x, HasDerivAt f (f' i) i)
    (hf' : IntegrableOn f' (Icc k x)) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  by_cases h : x < k
  · rw [Icc_eq_empty_of_lt h, Measure.restrict_empty, integral_zero_measure, sub_zero,
      summatory_eq_of_lt_one (a := fun n ↦ a n * f n) hk h,
      summatory_eq_of_lt_one (a := a) hk h, zero_mul]
  · have hle : (k : ℝ) ≤ x := le_of_not_gt h
    have hx : k ≤ ⌊x⌋₊ := by rwa [Nat.le_floor_iff' hk]
    let c : ℕ → 𝕜 := fun n => if k ≤ n then a n else 0
    have hderiv_eq : f' =ᵐ[volume.restrict (Set.Icc (k : ℝ) x)] deriv f := by
      change ∀ᵐ t ∂(volume.restrict (Set.Icc (k : ℝ) x)), f' t = deriv f t
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall ?_
      intro t ht
      exact (hf t ht).deriv.symm
    have habel := sum_mul_eq_sub_sub_integral_mul (c := c) (f := f)
      (show 0 ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k) hle
      (fun t ht => (hf t ht).differentiableAt) (hf'.congr_fun_ae hderiv_eq)
    rw [Nat.floor_natCast] at habel
    have hc_partial : ∀ t : ℝ, (∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i) = summatory a k t := by
      intro t
      calc
        ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i = ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro i hi
            simp only [Finset.mem_Icc] at hi ⊢
            exact ⟨Nat.zero_le _, hi.2⟩
          · intro i hi0 hi
            have hi0' := Finset.mem_Icc.mp hi0
            have hki : ¬ k ≤ i := by
              intro hk
              exact hi (Finset.mem_Icc.mpr ⟨hk, hi0'.2⟩)
            simp [c, hki]
        _ = ∑ i ∈ Finset.Icc k ⌊t⌋₊, a i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hk : k ≤ i := (Finset.mem_Icc.mp hi).1
          simp [c, hk]
        _ = summatory a k t := by rw [summatory]
    have hsum :
        ∑ n ∈ Finset.Icc k ⌊x⌋₊, a n * f n = f k * c k + ∑ n ∈ Finset.Ioc k ⌊x⌋₊, f n * c n := by
      rw [show Finset.Icc k ⌊x⌋₊ = (Finset.Ioc k ⌊x⌋₊).cons k Finset.left_notMem_Ioc by
        simpa using (Finset.Icc_eq_cons_Ioc hx)]
      rw [Finset.sum_cons]
      have htail :
          ∑ n ∈ Finset.Ioc k ⌊x⌋₊, a n * f n =
            ∑ n ∈ Finset.Ioc k ⌊x⌋₊, if k ≤ n then a n * f n else 0 := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        have hk : k ≤ n := (Finset.mem_Ioc.mp hn).1.le
        simp [hk]
      simp [c, mul_comm, htail]
    have hcongr :
        ∀ᵐ t ∂volume,
          t ∈ Set.Ioc (k : ℝ) x →
            deriv f t * ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i = summatory a k t * f' t := by
      refine Filter.Eventually.of_forall ?_
      intro t ht
      rw [(hf t ⟨ht.1.le, ht.2⟩).deriv, hc_partial, mul_comm]
    have hIocIcc :
        (∫ t in Set.Ioc (k : ℝ) x, deriv f t * ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i) =
          ∫ t in Set.Icc (k : ℝ) x, summatory a k t * f' t := by
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hcongr,
        setIntegral_congr_set Ioc_ae_eq_Icc]
    have hc_k : ∑ i ∈ Finset.Icc 0 k, c i = summatory a k k := by
      simpa using hc_partial (k : ℝ)
    rw [summatory, hsum, habel, hc_partial x, hc_k, summatory_self, hIocIcc]
    simp [c, mul_comm]
    ring

theorem partial_summation_cont {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (f f' : ℝ → 𝕜)
    {k : ℕ} {x : ℝ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Icc (k : ℝ) x, HasDerivAt f (f' i) i)
    (hf' : ContinuousOn f' (Icc k x)) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  exact partial_summation _ _ _ hk hf hf'.integrableOn_Icc

theorem partial_summation_cont' {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (f f' : ℝ → 𝕜) {k : ℕ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Ici (k : ℝ), HasDerivAt f (f' i) i)
    (hf' : ContinuousOn f' (Ici k)) (x : ℝ) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  exact partial_summation_cont _ _ _ hk (fun i hi => hf i hi.1) (hf'.mono Icc_subset_Ici_self)

lemma fract_mul_integrable {f : ℝ → ℝ} (s : Set ℝ)
  (hf' : IntegrableOn f s) :
  IntegrableOn (Int.fract * f) s := by
  refine Integrable.mono hf' ?_ (Filter.Eventually.of_forall ?_)
  · exact measurable_fract.aestronglyMeasurable.mul hf'.1
  · intro x
    simp only [norm_mul, Pi.mul_apply, norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

lemma is_O_with_one_fract_mul (f : ℝ → ℝ) :
  Asymptotics.IsBigOWith 1 atTop (fun (x : ℝ) ↦ Int.fract x * f x) f := by
  apply Asymptotics.IsBigOWith.of_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [one_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one x).le

lemma summatory_log_aux {x : ℝ} (hx : 1 ≤ x) :
  summatory (fun i ↦ log i) 1 x - (x * log x - x) =
    1 + ((∫ t in 1..x, Int.fract t * t⁻¹) - Int.fract x * log x) := by
  rw [intervalIntegral.integral_of_le hx]
  have diff : ∀ i ∈ Ici (1 : ℝ), HasDerivAt log (i⁻¹) i := by
    intro i hi
    exact Real.hasDerivAt_log (show i ≠ 0 by exact (zero_lt_one.trans_le hi).ne')
  have cont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ici 1) := by
    refine ContinuousOn.inv₀ (f := fun x : ℝ ↦ x) (s := Ici 1) continuousOn_id ?_
    intro x hx
    exact (zero_lt_one.trans_le hx).ne'
  have ps := partial_summation_cont' (fun _ ↦ (1 : ℝ)) _ _ one_ne_zero
    (by exact_mod_cast diff) (by exact_mod_cast cont) x
  simp only [one_mul] at ps
  simp only [ps, integral_Icc_eq_integral_Ioc]
  clear ps
  rw [summatory_const_one, Nat.cast_floor_eq_cast_int_floor (zero_le_one.trans hx),
    ← Int.self_sub_fract, sub_mul, sub_sub (x * log x), sub_sub_sub_cancel_left,
    sub_eq_iff_eq_add, add_assoc, ← sub_eq_iff_eq_add', ← add_assoc, sub_add_cancel, Nat.cast_one,
    ← integral_add]
  · have hEqOn :
        EqOn (fun _ : ℝ ↦ (1 : ℝ))
          (fun y : ℝ ↦ Int.fract y * y⁻¹ + summatory (fun _ ↦ (1 : ℝ)) 1 y * y⁻¹) (Ioc 1 x) := by
      intro y hy
      have hy' : 0 < y := zero_lt_one.trans hy.1
      have hs : summatory (fun _ ↦ (1 : ℝ)) 1 y = (⌊y⌋ : ℝ) := by
        simpa [Nat.cast_floor_eq_cast_int_floor hy'.le] using (summatory_const_one (x := y))
      dsimp
      rw [hs]
      have hyinv : y * y⁻¹ = (1 : ℝ) := by
        field_simp [hy'.ne']
      calc
        (1 : ℝ) = y * y⁻¹ := by simpa using hyinv.symm
        _ = (Int.fract y + (⌊y⌋ : ℝ)) * y⁻¹ := by
          rw [Int.fract_add_floor]
        _ = Int.fract y * y⁻¹ + (⌊y⌋ : ℝ) * y⁻¹ := by ring
    rw [← integral_one, intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioc hEqOn]
  · refine fract_mul_integrable _ ?_
    exact (cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact
      (partial_summation_integrable _ ((cont.mono Icc_subset_Ici_self).integrableOn_Icc)).mono_set
        Ioc_subset_Icc_self

lemma is_o_const_of_tendsto_at_top (f : ℝ → ℝ) (l : Filter ℝ) (h : Tendsto f l atTop)
    (c : ℝ) :
  Asymptotics.IsLittleO l (fun _ : ℝ ↦ c) f := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hbound : ∀ᶠ x : ℝ in atTop, ‖c‖ ≤ ε * ‖x‖ := by
    filter_upwards [eventually_ge_atTop (‖c‖ * ε⁻¹), eventually_ge_atTop (0 : ℝ)] with x hx₁ hx₂
    rw [norm_of_nonneg hx₂]
    calc
      ‖c‖ = ε * (‖c‖ * ε⁻¹) := by
        field_simp [hε.ne']
      _ ≤ ε * x := mul_le_mul_of_nonneg_left hx₁ hε.le
  exact h.eventually hbound

lemma is_o_one_log (c : ℝ) : Asymptotics.IsLittleO atTop (fun _ : ℝ ↦ c) log := by
  exact is_o_const_of_tendsto_at_top _ _ Real.tendsto_log_atTop _

lemma summatory_log {c : ℝ} (hc : 2 < c) :
  Asymptotics.IsBigOWith c atTop
    (fun x ↦ summatory (fun i ↦ log i) 1 x - (x * log x - x))
    (fun x ↦ log x) := by
  have f₁ : Asymptotics.IsBigOWith 1 atTop (fun x : ℝ ↦ Int.fract x * log x) log :=
    is_O_with_one_fract_mul _
  have f₂ : Asymptotics.IsLittleO atTop (fun x : ℝ ↦ (1 : ℝ)) log := is_o_one_log _
  have f₃ : Asymptotics.IsBigOWith 1 atTop (fun x : ℝ ↦ ∫ t in 1..x, Int.fract t * t⁻¹) log := by
    simp only [Asymptotics.isBigOWith_iff, eventually_atTop, one_mul]
    refine ⟨1, ?_⟩
    intro x hx
    rw [norm_of_nonneg (Real.log_nonneg hx), norm_of_nonneg, ← div_one x,
      ← integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]
    · have h₁ : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 1 x := by
        simpa [one_div] using
          (intervalIntegral.intervalIntegrable_one_div (μ := volume)
            (fun y hy => by
              rw [uIcc_of_le hx] at hy
              exact (zero_lt_one.trans_le hy.1).ne')
            continuousOn_id)
      have hInvOn : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Icc 1 x) := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        exact h₁
      have hfract :
          IntervalIntegrable (fun y : ℝ ↦ Int.fract y * y⁻¹) volume 1 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        change IntegrableOn (Int.fract * fun y : ℝ ↦ y⁻¹) (Icc 1 x)
        exact fract_mul_integrable (s := Icc 1 x) hInvOn
      have h₂ : ∀ y ∈ Icc 1 x, Int.fract y * y⁻¹ ≤ y⁻¹ := by
        intro y hy
        refine mul_le_of_le_one_left (inv_nonneg.2 (zero_le_one.trans hy.1)) (Int.fract_lt_one _).le
      exact intervalIntegral.integral_mono_on (μ := volume) hx hfract h₁ h₂
    · refine intervalIntegral.integral_nonneg hx ?_
      intro y hy
      exact mul_nonneg (Int.fract_nonneg _) (inv_nonneg.2 (zero_le_one.trans hy.1))
  refine (f₂.add_isBigOWith (f₃.sub f₁) ?_).congr' rfl ?_ Filter.EventuallyEq.rfl
  · norm_num [hc]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa using (summatory_log_aux hx).symm

lemma summatory_mul_floor_eq_summatory_sum_divisors {x y : ℝ}
  (hy : 0 ≤ x) (xy : x ≤ y) (f : ℕ → ℝ) :
  summatory (fun n ↦ f n * ⌊x / n⌋) 1 y =
    summatory (fun n ↦ ∑ i ∈ n.divisors, f i) 1 x := by
  simp_rw [summatory, ← Nat.cast_floor_eq_cast_int_floor (div_nonneg hy (Nat.cast_nonneg _)),
    ← summatory_const_one, summatory, Finset.mul_sum, mul_one]
  calc
    ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / i⌋₊, f i
      = ∑ i ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ n ∈ (Finset.Icc 1 ⌊x / i⌋₊).image (fun j => i * j), f i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            symm
            refine Finset.sum_image ?_
            intro a ha b hb hab
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            exact Nat.eq_of_mul_eq_mul_left (Nat.succ_le_iff.mp hi1) hab
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ i ∈ n.divisors, f i := by
          refine Finset.sum_comm'
            (t := fun i : ℕ => (Finset.Icc 1 ⌊x / i⌋₊).image fun j : ℕ => i * j)
            (t' := (Finset.Icc 1 ⌊x⌋₊ : Finset ℕ)) (s' := fun n : ℕ => n.divisors)
            (f := fun i (_n : ℕ) => f i) ?_
          intro i n
          constructor
          · rintro ⟨hi, hn⟩
            rw [Finset.mem_image] at hn
            rcases hn with ⟨j, hj, rfl⟩
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjx : (j : ℝ) ≤ x / i := by
              exact
                (Nat.le_floor_iff (div_nonneg hy (Nat.cast_nonneg i))).1
                  ((Finset.mem_Icc.mp hj).2)
            have hxij : ((i * j : ℕ) : ℝ) ≤ x := by
              have hmul : (i : ℝ) * j ≤ (i : ℝ) * (x / i) :=
                mul_le_mul_of_nonneg_left hjx (show 0 ≤ (i : ℝ) by positivity)
              have hdiv : (i : ℝ) * (x / i) = x := by
                field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.succ_le_iff.mp hi1))]
              simpa [Nat.cast_mul, hdiv] using hmul
            have hi_ne : i ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hi1)
            have hj_ne : j ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hj1)
            have hij_ne : i * j ≠ 0 := Nat.mul_ne_zero hi_ne hj_ne
            refine ⟨?_, ?_⟩
            · rw [Nat.mem_divisors]
              exact ⟨dvd_mul_right i j, hij_ne⟩
            · rw [Finset.mem_Icc]
              exact ⟨Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hij_ne),
                (Nat.le_floor_iff hy).2 hxij⟩
          · rintro ⟨hin, hn⟩
            rw [Nat.mem_divisors] at hin
            rcases hin with ⟨⟨j, rfl⟩, hij_ne⟩
            have hi_ne : i ≠ 0 := by
              intro hi0
              exact hij_ne (by simp [hi0])
            have hj_ne : j ≠ 0 := by
              intro hj0
              exact hij_ne (by simp [hj0])
            have hi1 : 1 ≤ i := Nat.succ_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hi_ne)
            have hj1 : 1 ≤ j := Nat.succ_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hj_ne)
            have hxij : ((i * j : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hy).1 (Finset.mem_Icc.mp hn).2
            have hix : (i : ℝ) ≤ x := by
              exact
                le_trans
                  (by
                    exact_mod_cast Nat.le_mul_of_pos_right i
                      (Nat.pos_iff_ne_zero.mpr hj_ne))
                  hxij
            have hiy : (i : ℝ) ≤ y := le_trans hix xy
            have hjx : (j : ℝ) ≤ x / i := by
              exact
                (le_div_iff₀ (Nat.cast_pos.2 hi1)).2
                  (by simpa [Nat.cast_mul, mul_comm] using hxij)
            refine ⟨Finset.mem_Icc.mpr ⟨hi1, (Nat.le_floor_iff (hy.trans xy)).2 hiy⟩, ?_⟩
            rw [Finset.mem_image]
            exact ⟨j, Finset.mem_Icc.mpr ⟨hj1,
              (Nat.le_floor_iff (div_nonneg hy (Nat.cast_nonneg i))).2 hjx⟩, rfl⟩

lemma prod_of_subset_le_prod_of_one_le {ι N : Type*} [CommSemiring N] [Preorder N]
    [ZeroLEOneClass N] [PosMulMono N]
    {s t : Finset ι} {f : ι → N} (h : t ⊆ s) (hs : ∀ i ∈ t, 0 ≤ f i)
    (hf : ∀ i ∈ s, i ∉ t → 1 ≤ f i) :
  ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  exact Finset.prod_le_prod_of_subset_of_one_le h hs hf

lemma von_mangoldt_summatory {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
  summatory (fun n ↦ Λ n * ⌊x / n⌋) 1 y = summatory (fun n ↦ Real.log n) 1 x := by
  simpa using
    (summatory_mul_floor_eq_summatory_sum_divisors hx xy (fun n => Λ n)).trans <| by
      simp_rw [ArithmeticFunction.vonMangoldt_sum]

lemma helpful_floor_identity {x : ℝ} :
  ⌊x⌋ - 2 * ⌊x/2⌋ ≤ 1 := by
  have h : (⌊x⌋ - 2 * ⌊x / 2⌋ : Int) < 2 := by
    exact_mod_cast (show ((⌊x⌋ : ℝ) - 2 * ⌊x / 2⌋) < 2 by
      linarith [Int.sub_one_lt_floor (x / 2), Int.floor_le x])
  linarith

lemma helpful_floor_identity2 {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x < 2) :
  ⌊x⌋ - 2 * ⌊x/2⌋ = 1 := by
  have h₁ : ⌊x⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simpa using hx₁, by simpa [one_add_one_eq_two] using hx₂⟩
  have h₂ : ⌊x / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  rw [h₁, h₂]
  simp

lemma helpful_floor_identity3 {x : ℝ} :
  2 * ⌊x/2⌋ ≤ ⌊x⌋ := by
  have h₄ : (2 * ⌊x / 2⌋ : Int) - 1 < ⌊x⌋ := by
    exact_mod_cast (show (2 : ℝ) * ⌊x / 2⌋ - 1 < ⌊x⌋ by
      linarith [Int.floor_le (x / 2), Int.sub_one_lt_floor x])
  exact Int.sub_one_lt_iff.mp h₄

def chebyshev_error (x : ℝ) : ℝ := by
  exact
    (summatory (fun i ↦ Real.log i) 1 x - (x * log x - x)) -
      2 * (summatory (fun i ↦ Real.log i) 1 (x / 2) - (x / 2 * log (x / 2) - x / 2))

lemma von_mangoldt_floor_sum {x : ℝ} (hx₀ : 0 < x) :
  summatory (fun n ↦ Λ n * (⌊x / n⌋ - 2 * ⌊x / n / 2⌋)) 1 x =
    Real.log 2 * x + chebyshev_error x := by
  have hhalf :
      summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x =
        summatory (fun n ↦ Real.log n) 1 (x / 2) := by
    rw [show summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x =
        summatory (fun n ↦ Λ n * ⌊(x / 2) / n⌋) 1 x by
          rw [summatory]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [div_right_comm]]
    exact von_mangoldt_summatory (div_nonneg hx₀.le zero_le_two) (half_le_self hx₀.le)
  have hx2 : (2 : ℝ) * (x / 2) = x := by
    simpa using (mul_div_cancel₀ x two_ne_zero)
  calc
    summatory (fun n ↦ Λ n * (⌊x / n⌋ - 2 * ⌊x / n / 2⌋)) 1 x
      = summatory (fun n ↦ Λ n * ⌊x / n⌋) 1 x -
          2 * summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x := by
            rw [summatory, summatory, summatory, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
    _ = summatory (fun n ↦ Real.log n) 1 x - 2 * summatory (fun n ↦ Real.log n) 1 (x / 2) := by
          rw [von_mangoldt_summatory hx₀.le le_rfl, hhalf]
    _ = Real.log 2 * x + chebyshev_error x := by
          rw [chebyshev_error, mul_sub, Real.log_div hx₀.ne' two_ne_zero, mul_sub, hx2]
          ring

lemma chebyshev_first_le_chebyshev_second : chebyshev_first ≤ chebyshev_second := by
  intro x
  exact Chebyshev.theta_le_psi x

lemma chebyshev_first_nonneg : 0 ≤ chebyshev_first := by
  intro x
  exact Chebyshev.theta_nonneg x

lemma chebyshev_second_nonneg : 0 ≤ chebyshev_second := by
  intro x
  exact Chebyshev.psi_nonneg x

lemma is_O_chebyshev_first_chebyshev_second :
    Asymptotics.IsBigO atTop chebyshev_first chebyshev_second := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with x
  rw [one_mul, norm_of_nonneg (chebyshev_first_nonneg x),
    norm_of_nonneg (chebyshev_second_nonneg x)]
  exact chebyshev_first_le_chebyshev_second x

lemma chebyshev_second_eq_summatory : chebyshev_second = summatory Λ 1 := by
  ext x
  change Chebyshev.psi x = summatory (⇑Λ) 1 x
  rw [Chebyshev.psi_eq_sum_Icc, summatory]
  rw [Finset.Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · simp
  · simp

lemma chebyshev_lower_aux {x : ℝ} (hx : 0 < x) :
  chebyshev_error x ≤ chebyshev_second x - Real.log 2 * x := by
  rw [le_sub_iff_add_le', ← von_mangoldt_floor_sum hx, chebyshev_second_eq_summatory, summatory]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hfloor : (↑⌊x / ↑i⌋ - 2 * ↑⌊x / ↑i / 2⌋ : ℝ) ≤ 1 := by
    exact_mod_cast helpful_floor_identity
  simpa using mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg

lemma chebyshev_upper_aux {x : ℝ} (hx : 0 < x) :
  chebyshev_second x - chebyshev_second (x / 2) - Real.log 2 * x ≤ chebyshev_error x := by
  rw [sub_le_iff_le_add', ← von_mangoldt_floor_sum hx, chebyshev_second_eq_summatory, summatory]
  have hs : Finset.Icc 1 ⌊x / 2⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (half_le_self hx.le))
  rw [summatory, ← Finset.sum_sdiff hs, add_sub_cancel_right]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_)
  · simp_rw [Finset.mem_sdiff, Finset.mem_Icc, and_imp, not_and, not_le, Nat.le_floor_iff hx.le,
      Nat.floor_lt (div_nonneg hx.le zero_le_two), Nat.succ_le_iff]
    intro i hi₁ hi₂ hi₃
    replace hi₃ := hi₃ hi₁
    have hge1 : 1 ≤ x / i := by
      refine (one_le_div₀ ?_).2 hi₂
      exact_mod_cast hi₁
    have hlt2 : x / i < 2 := by
      have hi_pos : (0 : ℝ) < i := by
        exact_mod_cast hi₁
      have hmul : x < 2 * i := by
        linarith
      exact (div_lt_iff₀ hi_pos).2 (by simpa [mul_comm] using hmul)
    have hEq : (↑⌊x / ↑i⌋ - 2 * ↑⌊x / ↑i / 2⌋ : ℝ) = 1 := by
      exact_mod_cast (helpful_floor_identity2 (x := x / i) hge1 hlt2)
    rw [hEq, mul_one]
  · intro i _ _
    have hcoeff' : (2 : ℝ) * ↑⌊x / ↑i / 2⌋ ≤ ↑⌊x / ↑i⌋ := by
      exact_mod_cast (helpful_floor_identity3 (x := x / i))
    have hcoeff : 0 ≤ (↑⌊x / ↑i⌋ - 2 * ↑⌊x / ↑i / 2⌋ : ℝ) := by
      linarith
    simpa [mul_sub, mul_assoc, mul_left_comm, mul_comm] using
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hcoeff)

lemma chebyshev_error_O :
  Asymptotics.IsBigO atTop chebyshev_error log := by
  have h23 : (2 : ℝ) < 3 := by norm_num
  refine (summatory_log h23).isBigO.sub ?_
  refine (((summatory_log h23).isBigO.comp_tendsto
    (tendsto_id.atTop_div_const zero_lt_two)).const_mul_left 2).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hxhalf : 1 ≤ x / 2 := by linarith
  have hxlog : log (x / 2) ≤ log x := log_le_log_of_le (by linarith) (by linarith)
  simpa [Function.comp_apply, one_mul, norm_of_nonneg (log_nonneg hxhalf),
    norm_of_nonneg (log_nonneg (one_le_two.trans hx))] using hxlog

lemma chebyshev_lower_explicit {c : ℝ} (hc : c < Real.log 2) :
  ∀ᶠ x : ℝ in atTop, c * x ≤ chebyshev_second x := by
  have h₁ := (chebyshev_error_O.trans_isLittleO isLittleO_log_id_atTop).bound (sub_pos_of_lt hc)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁] with x hx₁ hx₂
  have hx₂' : ‖chebyshev_error x‖ ≤ (Real.log 2 - c) * x := by
    simpa [id, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx₁)] using hx₂
  have hmain := (neg_le_of_abs_le hx₂').trans (chebyshev_lower_aux (zero_lt_one.trans_le hx₁))
  linarith

lemma chebyshev_trivial_upper_nat (n : ℕ) :
  chebyshev_second n ≤ n * Real.log n := by
  rw [chebyshev_second_eq_summatory, summatory_nat, ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ (Real.log n) ?_).trans ?_
  · intro i hi
    apply von_mangoldt_upper.trans
    simp only [Finset.mem_Icc] at hi
    exact log_le_log_of_le (by exact_mod_cast hi.1) (by exact_mod_cast hi.2)
  · simp

lemma chebyshev_trivial_upper {x : ℝ} (hx : 1 ≤ x) :
  chebyshev_second x ≤ x * log x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [chebyshev_second_eq_summatory, summatory_eq_floor, ← chebyshev_second_eq_summatory]
  refine (chebyshev_trivial_upper_nat _).trans ?_
  refine mul_le_mul (Nat.floor_le hx₀.le)
    ?_ (log_nonneg (by
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by
        exact_mod_cast (Nat.one_le_floor_iff x).2 hx
      exact this)) hx₀.le
  · exact log_le_log_of_le (by
      have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr hx)
      exact hfloorpos) (Nat.floor_le hx₀.le)

lemma chebyshev_upper_inductive {c : ℝ} (hc : Real.log 2 < c) :
  ∃ C, 1 ≤ C ∧ ∀ x : ℕ, chebyshev_second x ≤ 2 * c * x + C * log C := by
  have h₁ := (chebyshev_error_O.trans_isLittleO isLittleO_log_id_atTop).bound (sub_pos_of_lt hc)
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp h₁
  let C : ℝ := max 1 C₀
  refine ⟨C, le_max_left _ _, ?_⟩
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : (n : ℝ) ≤ C
  · rw [chebyshev_second_eq_summatory]
    refine
      (summatory_monotone_of_nonneg _ _ (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hn).trans
        ?_
    rw [← chebyshev_second_eq_summatory]
    refine (chebyshev_trivial_upper (le_max_left _ _)).trans ?_
    refine le_add_of_nonneg_left (mul_nonneg ?_ (Nat.cast_nonneg _))
    exact mul_nonneg zero_le_two ((Real.log_nonneg one_le_two).trans hc.le)
  · have hn : C < n := lt_of_not_ge hn
    have hn' : 0 < n := by
      refine Nat.succ_le_iff.mp ?_
      exact Nat.one_le_cast.mp ((le_max_left _ _).trans hn.le)
    have h₁ := chebyshev_upper_aux (Nat.cast_pos.mpr hn')
    rw [sub_sub, sub_le_iff_le_add] at h₁
    apply h₁.trans
    rw [chebyshev_second_eq_summatory, summatory_eq_floor, ← Nat.cast_two,
      Nat.floor_div_eq_div, Nat.cast_two, ← add_assoc]
    have h₃ := hC₀ (n : ℝ) ((le_max_right _ _).trans hn.le)
    rw [Real.norm_eq_abs] at h₃
    replace h₃ := le_of_abs_le h₃
    have h₂ := ih (n / 2) (Nat.div_lt_self hn' one_lt_two)
    rw [← chebyshev_second_eq_summatory]
    have hsum :
        chebyshev_error (n : ℝ) + chebyshev_second (n / 2 : ℕ) + Real.log 2 * (n : ℝ) ≤
          (c - Real.log 2) * ‖(n : ℝ)‖ + (2 * c * (n / 2 : ℕ) + C * log C) +
            Real.log 2 * (n : ℝ) := by
      simpa [add_assoc, add_left_comm, add_comm] using
        add_le_add_right (add_le_add h₃ h₂) (Real.log 2 * (n : ℝ))
    refine hsum.trans ?_
    have hc0 : 0 ≤ c := (Real.log_nonneg one_le_two).trans hc.le
    have hdiv : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith

lemma chebyshev_upper_real {c : ℝ} (hc : 2 * Real.log 2 < c) :
  ∃ C, 1 ≤ C ∧
    Asymptotics.IsBigOWith 1 atTop chebyshev_second (fun x ↦ c * x + C * log C) := by
  have hc' : Real.log 2 < c / 2 := by
    nlinarith
  obtain ⟨C, hC₁, hC⟩ := chebyshev_upper_inductive hc'
  refine ⟨C, hC₁, ?_⟩
  apply Asymptotics.IsBigOWith.of_bound
  rw [eventually_atTop]
  refine ⟨0, ?_⟩
  intro x hx
  rw [Real.norm_of_nonneg (chebyshev_second_nonneg x), chebyshev_second_eq_summatory,
    summatory_eq_floor, ← chebyshev_second_eq_summatory, one_mul]
  refine (hC ⌊x⌋₊).trans (le_trans ?_ (le_abs_self _))
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 ≤ c := by nlinarith
  have hmul : c * (⌊x⌋₊ : ℝ) ≤ c * x := mul_le_mul_of_nonneg_left hfloor hc0
  have hEq : 2 * (c / 2) * (⌊x⌋₊ : ℝ) = c * (⌊x⌋₊ : ℝ) := by ring
  simpa [hEq, add_assoc, add_left_comm, add_comm] using add_le_add_right hmul (C * log C)

lemma chebyshev_upper_explicit {c : ℝ} (hc : 2 * Real.log 2 < c) :
  Asymptotics.IsBigOWith c atTop chebyshev_second id := by
  let c' : ℝ := Real.log 2 + c / 2
  have hc'₁ : c' < c := by
    dsimp [c']
    nlinarith
  have hc'₂ : 2 * Real.log 2 < c' := by
    dsimp [c']
    nlinarith
  have hc'₀ : 0 ≤ c' := by
    dsimp [c']
    nlinarith [Real.log_nonneg one_le_two, hc]
  obtain ⟨C, hC₁, hC⟩ := chebyshev_upper_real hc'₂
  have hconst : (fun _ : ℝ ↦ C * log C) =o[atTop] id := by
    exact (isLittleO_const_left.2 <| Or.inr tendsto_abs_atTop_atTop)
  have hmain : Asymptotics.IsBigOWith c atTop (fun x ↦ c' * x + C * log C) id := by
    have hc'₁' : ‖c'‖ < c := by
      simpa [Real.norm_of_nonneg hc'₀] using hc'₁
    simpa [c'] using
      (Asymptotics.isBigOWith_const_mul_self c' id atTop).add_isLittleO hconst hc'₁'
  exact (hC.trans hmain zero_le_one).congr_const (one_mul c)

lemma chebyshev_upper : Asymptotics.IsBigO atTop chebyshev_second id := by
  exact (chebyshev_upper_explicit (lt_add_one _)).isBigO

lemma chebyshev_first_upper : Asymptotics.IsBigO atTop chebyshev_first id := by
  exact is_O_chebyshev_first_chebyshev_second.trans chebyshev_upper

lemma is_O_sum_one_of_summable {f : ℕ → ℝ} (hf : Summable f) :
  Asymptotics.IsBigO atTop (fun (n : ℕ) ↦ ∑ i ∈ Finset.range n, f i)
    (fun _ ↦ (1 : ℝ)) := by
  simpa using hf.hasSum.tendsto_sum_nat.isBigO_one ℝ

lemma log_le_thing {x : ℝ} (hx : 1 ≤ x) :
  log x ≤ x^(1/2 : ℝ) - x^(-1/2 : ℝ) := by
  set f : ℝ → ℝ := log
  set g : ℝ → ℝ := fun x ↦ x^(1 / 2 : ℝ) - x^(-1 / 2 : ℝ)
  set f' : ℝ → ℝ := Inv.inv
  set g' : ℝ → ℝ := fun x ↦ 1 / 2 * x^(-3 / 2 : ℝ) + 1 / 2 * x^(-1 / 2 : ℝ)
  suffices h : ∀ y ∈ Icc (1 : ℝ) x, f y ≤ g y by
    exact h x ⟨hx, le_rfl⟩
  have f_deriv : ∀ y ∈ Ico (1 : ℝ) x, HasDerivWithinAt f (f' y) (Ici y) y := by
    intro y hy
    exact (hasDerivAt_log (zero_lt_one.trans_le hy.1).ne').hasDerivWithinAt
  have g_deriv : ∀ y ∈ Ico (1 : ℝ) x, HasDerivWithinAt g (g' y) (Ici y) y := by
    intro y hy
    have hy' : 0 < y := zero_lt_one.trans_le hy.1
    change HasDerivWithinAt _ (_ + _) _ _
    rw [add_comm, ← sub_neg_eq_add, neg_mul_eq_neg_mul]
    refine HasDerivWithinAt.sub ?_ ?_
    · have hpow : (2⁻¹ : ℝ) - 1 = -1 / 2 := by norm_num
      simpa [Set.Ici, id, one_mul, hpow] using
        ((hasDerivWithinAt_id y (Set.Ici y)).rpow_const
          (p := (1 / 2 : ℝ)) (Or.inl hy'.ne'))
    · have hpow : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
      have hpow' : (-2⁻¹ : ℝ) - 1 = -3 / 2 := by norm_num
      have hcoef : (-1 / 2 : ℝ) = -2⁻¹ := by norm_num
      have hderiv :=
        ((hasDerivWithinAt_id y (Set.Ici y)).rpow_const
          (p := (-1 / 2 : ℝ)) (Or.inl hy'.ne'))
      simpa [Set.Ici, id, one_mul, hpow, hpow', hcoef, neg_mul, mul_assoc] using hderiv
  have hmain :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := f) (f' := f') (a := 1) (b := x)
      (continuousOn_log.mono fun y hy ↦ (zero_lt_one.trans_le hy.1).ne')
      f_deriv
      (by simp [f])
      ((continuousOn_id.rpow_const (by simp)).sub
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (zero_lt_one.trans_le hy.1).ne'))
      g_deriv
      (by
        intro y hy
        dsimp [f', g']
        rw [← mul_add, mul_comm, ← div_eq_mul_one_div,
          le_div_iff₀ (show (0 : ℝ) < 2 by norm_num), ← sub_nonneg, ← Real.rpow_neg_one]
        convert sq_nonneg (y^(-1 / 4 : ℝ) - y^(-3 / 4 : ℝ)) using 1
        have hy' : 0 < y := zero_lt_one.trans_le hy.1
        rw [sub_sq, ← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_two,
          ← Real.rpow_mul hy'.le, mul_assoc, ← Real.rpow_add hy', ← Real.rpow_mul hy'.le]
        norm_num
        ring)
  intro y hy
  exact hmain hy

lemma log_div_sq_sub_le {x : ℝ} (hx : 1 < x) :
  log x * ((x⁻¹)^2 / (1 - x⁻¹)) ≤ x^(-3/2 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx' : x ≠ 0 := hx0.ne'
  have hden : 0 < x * (x - 1) := by nlinarith
  have hrewrite : (x⁻¹)^2 / (1 - x⁻¹) = 1 / (x * (x - 1)) := by
    field_simp [hx']
  rw [hrewrite, ← div_eq_mul_one_div]
  rw [div_le_iff₀ hden]
  calc
    log x ≤ x ^ (1 / 2 : ℝ) - x ^ (-1 / 2 : ℝ) := log_le_thing hx.le
    _ = x ^ (-3 / 2 : ℝ) * (x * (x - 1)) := by
      have hx1 : x ^ (-3 / 2 : ℝ) * x = x ^ (-1 / 2 : ℝ) := by
        calc
          x ^ (-3 / 2 : ℝ) * x = x ^ (-3 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hx0 (-3 / 2 : ℝ) 1]; norm_num
      have hx2 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
        calc
          x ^ (-1 / 2 : ℝ) * x = x ^ (-1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0 (-1 / 2 : ℝ) 1]; norm_num
      calc
        x ^ (1 / 2 : ℝ) - x ^ (-1 / 2 : ℝ)
            = x ^ (-1 / 2 : ℝ) * x - x ^ (-1 / 2 : ℝ) := by rw [hx2]
        _ = x ^ (-1 / 2 : ℝ) * (x - 1) := by ring
        _ = (x ^ (-3 / 2 : ℝ) * x) * (x - 1) := by rw [hx1]
        _ = x ^ (-3 / 2 : ℝ) * (x * (x - 1)) := by ring

@[to_additive]
lemma prod_prime_powers' {M : Type*} [CommMonoid M] {x : ℕ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 x).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 x).filter (fun k ↦ p ^ k ≤ x), f (p ^ k) := by
  rw [Finset.prod_sigma', eq_comm]
  refine Finset.prod_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    simp only [Finset.mem_filter, Finset.mem_Icc, isPrimePow_nat_iff]
    exact ⟨⟨Nat.one_le_pow _ _ hpk.1.1.1, hpk.2.2⟩, p, k, hpk.1.2, hpk.2.1.1, rfl⟩
  · intro a₁ h₁ a₂ h₂ h
    rcases a₁ with ⟨p₁, k₁⟩
    rcases a₂ with ⟨p₂, k₂⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have hp : p₁ = p₂ := eq_of_prime_pow_eq (Nat.prime_iff.mp h₁.1.2) (Nat.prime_iff.mp h₂.1.2)
      h₁.2.1.1 h
    subst hp
    have hk : k₁ = k₂ := Nat.pow_right_injective h₂.1.2.two_le h
    subst hk
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (isPrimePow_nat_iff n).1 hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpkx : p ^ k ≤ x := hn.1.2
    have hpk : p ≤ x := (Nat.le_self_pow hk.ne' p).trans hpkx
    have hkx : k ≤ x := by
      exact (Nat.le_of_lt k.lt_two_pow_self).trans <|
        (Nat.pow_le_pow_left hp.two_le k).trans hpkx
    exact ⟨⟨p, k⟩, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp.one_le, hpk⟩, hp⟩, ⟨⟨hk, hkx⟩, hpkx⟩⟩, rfl⟩
  · simp

@[to_additive]
lemma prod_prime_powers {M : Type*} [CommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k ↦ (p ^ k : ℝ) ≤ x), f (p ^ k) := by
  rw [prod_prime_powers']
  refine Finset.prod_congr rfl ?_
  intro p hp
  refine Finset.prod_congr (Finset.filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl
  rw [Nat.le_floor_iff']
  · simp [Nat.cast_pow]
  · rw [Finset.mem_filter] at hp
    exact pow_ne_zero _ hp.2.ne_zero

lemma sum_prime_powers' {M : Type*} [AddCommMonoid M] {x : ℕ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 x).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 x).filter (fun k ↦ p ^ k ≤ x), f (p ^ k) := by
  rw [Finset.sum_sigma', eq_comm]
  refine Finset.sum_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    simp only [Finset.mem_filter, Finset.mem_Icc, isPrimePow_nat_iff]
    exact ⟨⟨Nat.one_le_pow _ _ hpk.1.1.1, hpk.2.2⟩, p, k, hpk.1.2, hpk.2.1.1, rfl⟩
  · intro a₁ h₁ a₂ h₂ h
    rcases a₁ with ⟨p₁, k₁⟩
    rcases a₂ with ⟨p₂, k₂⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have hp : p₁ = p₂ := eq_of_prime_pow_eq (Nat.prime_iff.mp h₁.1.2) (Nat.prime_iff.mp h₂.1.2)
      h₁.2.1.1 h
    subst hp
    have hk : k₁ = k₂ := Nat.pow_right_injective h₂.1.2.two_le h
    subst hk
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (isPrimePow_nat_iff n).1 hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpkx : p ^ k ≤ x := hn.1.2
    have hpk : p ≤ x := (Nat.le_self_pow hk.ne' p).trans hpkx
    have hkx : k ≤ x := by
      exact (Nat.le_of_lt k.lt_two_pow_self).trans <|
        (Nat.pow_le_pow_left hp.two_le k).trans hpkx
    exact ⟨⟨p, k⟩, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp.one_le, hpk⟩, hp⟩, ⟨⟨hk, hkx⟩, hpkx⟩⟩, rfl⟩
  · simp

lemma sum_prime_powers {M : Type*} [AddCommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k ↦ (p ^ k : ℝ) ≤ x), f (p ^ k) := by
  rw [sum_prime_powers']
  refine Finset.sum_congr rfl ?_
  intro p hp
  refine Finset.sum_congr (Finset.filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl
  rw [Nat.le_floor_iff']
  · simp [Nat.cast_pow]
  · rw [Finset.mem_filter] at hp
    exact pow_ne_zero _ hp.2.ne_zero

@[to_additive]
lemma exact_prod_prime_powers {M : Type*} [CommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  refine prod_prime_powers.trans (Finset.prod_congr rfl fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc] at hp
  rcases hp with ⟨hp₁, hp₂, hpPrime⟩
  have hp2' : (p : ℝ) ≤ x := (Nat.le_floor_iff' hpPrime.ne_zero).1 hp₂
  have hx : 0 < x := zero_lt_one.trans_le ((Nat.one_le_cast.2 hp₁).trans hp2')
  refine Finset.prod_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, Nat.le_floor_iff hx.le, and_assoc,
    and_congr_right fun hk ↦ ?_]
  rw [Nat.le_floor_iff' (Nat.succ_le_iff.1 hk).ne', Real.log_div_log,
    Real.le_logb_iff_rpow_le (by exact_mod_cast hpPrime.one_lt) hx, Real.rpow_natCast,
    and_iff_right_iff_imp]
  intro hk'
  apply le_trans _ hk'
  exact_mod_cast (Nat.lt_pow_self hpPrime.one_lt).le

lemma exact_sum_prime_powers {M : Type*} [AddCommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  refine sum_prime_powers.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc] at hp
  rcases hp with ⟨hp₁, hp₂, hpPrime⟩
  have hp2' : (p : ℝ) ≤ x := (Nat.le_floor_iff' hpPrime.ne_zero).1 hp₂
  have hx : 0 < x := zero_lt_one.trans_le ((Nat.one_le_cast.2 hp₁).trans hp2')
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, Nat.le_floor_iff hx.le, and_assoc,
    and_congr_right fun hk ↦ ?_]
  rw [Nat.le_floor_iff' (Nat.succ_le_iff.1 hk).ne', Real.log_div_log,
    Real.le_logb_iff_rpow_le (by exact_mod_cast hpPrime.one_lt) hx, Real.rpow_natCast,
    and_iff_right_iff_imp]
  intro hk'
  apply le_trans _ hk'
  exact_mod_cast (Nat.lt_pow_self hpPrime.one_lt).le

theorem geom_sum_Ico'_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x : α} (hx₀ : 0 ≤ x) (hx₁ : x < 1) {m n : ℕ} (_hmn : m ≤ n) :
  ∑ i ∈ Finset.Ico m n, x ^ i ≤ x ^ m / (1 - x) := by
  exact geom_sum_Ico_le_of_lt_one hx₀ hx₁

lemma abs_von_mangoldt_div_self_sub_log_div_self_le {x : ℝ} :
  |∑ n ∈ Icc 1 (⌊x⌋₊), Λ n / (n : ℝ) -
      ∑ p ∈ filter Nat.Prime (Icc 1 (⌊x⌋₊)), Real.log p / (p : ℝ)| ≤
    ∑ n ∈ Icc 1 (⌊x⌋₊), (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have h₁ : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) =
      ∑ n ∈ filter IsPrimePow (Icc 1 ⌊x⌋₊), Λ n / (n : ℝ) := by
    symm
    refine Finset.sum_filter_of_ne ?_
    intro n hn hne
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp <| by
      intro hΛ
      exact hne (by simp [hΛ])
  have h₂ : ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p / (p : ℝ) =
      ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Λ p / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [h₁, h₂, sum_prime_powers, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  simp only [Finset.mem_Icc, Nat.cast_pow, and_imp]
  intro p hp₁ hp₂
  split_ifs with hp
  · have hp₃ : (p : ℝ) ≤ x := (Nat.le_floor_iff' hp.ne_zero).1 hp₂
    have hInsert :
        insert 1 (filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊)) =
          filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 1 ⌊x⌋₊) := by
      rw [Finset.Icc_eq_insert_Icc_succ (hp₁.trans hp₂), filter_insert, pow_one, if_pos]
      exact hp₃
    have hnotmem : 1 ∉ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊) := by
      simp
    rw [← hInsert, Finset.sum_insert hnotmem, add_comm, pow_one, pow_one]
    have hcancel :
        (∑ x ∈ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊), Λ (p ^ x) / (p ^ x : ℝ)) +
            Λ p / (p : ℝ) - Λ p / (p : ℝ) =
          ∑ x ∈ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊), Λ (p ^ x) / (p ^ x : ℝ) := by
      ring
    rw [hcancel]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
    · intro i hi hmem
      exact abs_nonneg _
    have hsum :
        (∑ i ∈ Icc 2 ⌊x⌋₊, |Λ (p ^ i) / (p ^ i : ℝ)|) =
          ∑ i ∈ Icc 2 ⌊x⌋₊, Λ p / (p ^ i : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow
          ((zero_lt_two.trans_le (Finset.mem_Icc.mp hk).1).ne'), abs_div,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_pow, Nat.abs_cast]
    rw [hsum, ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [div_eq_mul_inv, ← mul_sum, ← inv_pow]
    refine le_trans ?_ (log_div_sq_sub_le (by exact_mod_cast hp.one_lt))
    rw [show Finset.Icc 2 ⌊x⌋₊ = Finset.Ico 2 (⌊x⌋₊ + 1) by
      ext i
      simp]
    refine mul_le_mul_of_nonneg_left (geom_sum_Ico'_le ?_ ?_ ?_) ?_
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    · exact Nat.succ_le_succ (hp₁.trans hp₂)
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · rw [abs_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma is_O_von_mangoldt_div_self_sub_log_div_self :
  Asymptotics.IsBigO atTop
    (fun x ↦
      ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹ -
        ∑ p ∈ filter Nat.Prime (Icc 1 (⌊x⌋₊)), Real.log p * (p : ℝ)⁻¹)
    (fun _ : ℝ ↦ (1 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ Finset.sum (range (⌊x⌋₊ + 1)) (fun n ↦ (n : ℝ) ^ (-3 / 2 : ℝ))
  have hbound : ∀ x : ℝ,
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) -
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p / (p : ℝ)‖ ≤ ‖g x‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_von_mangoldt_div_self_sub_log_div_self_le (x := x)).trans ?_
    refine le_trans ?_ (le_abs_self _)
    dsimp [g]
    rw [range_eq_Ico]
    exact Finset.sum_mono_set_of_nonneg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Icc_subset_Icc_left zero_le_one)
  have hbound' : ∀ x : ℝ,
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (n : ℝ)⁻¹ -
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p * (p : ℝ)⁻¹‖ ≤ 1 * ‖g x‖ := by
    intro x
    simpa [g, div_eq_mul_inv, one_mul] using hbound x
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall hbound')).trans ?_
  refine (is_O_sum_one_of_summable ((Real.summable_nat_rpow).2 (by norm_num))).comp_tendsto ?_
  exact (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop

lemma summatory_log_sub :
  Asymptotics.IsBigO atTop
    (fun x ↦
      (∑ n ∈ Icc 1 (⌊x⌋₊), log (n : ℝ)) -
        x * ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹)
    (fun x ↦ x) := by
  have hbound : ∀ x : ℝ, 0 ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, log (n : ℝ)) - x * ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)| ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    intro x hx
    rw [← summatory, ← von_mangoldt_summatory hx le_rfl, mul_sum, summatory,
      ← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [mul_div_left_comm x, abs_sub_comm, ← mul_sub, abs_mul,
      ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg, Int.self_sub_floor, Int.fract_nonneg]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (Int.fract_lt_one _).le
  refine Asymptotics.IsBigO.trans ?_ chebyshev_upper
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [one_mul, norm_eq_abs, chebyshev_second_eq_summatory,
    norm_of_nonneg (summatory_nonneg _ _ _ (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg))]
  exact hbound x hx

lemma is_O_von_mangoldt_div_self :
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦ ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹ - log x)
    (fun _ ↦ (1 : ℝ)) := by
  suffices h :
      Asymptotics.IsBigO atTop
        (fun x : ℝ ↦ x * ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (n : ℝ)⁻¹ - x * log x)
        (fun x ↦ x) by
    refine ((isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop).mul h).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← mul_sub, inv_mul_cancel_left₀ hx.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [inv_mul_cancel₀ hx.ne']
  refine summatory_log_sub.symm.triangle ?_
  have h₁ := (summatory_log (lt_add_one 2)).isBigO
  refine ((h₁.trans isLittleO_log_id_atTop.isBigO).sub (isBigO_refl _ _)).congr_left ?_
  intro x
  dsimp [summatory]
  ring

lemma prime_summatory_one_eq_prime_summatory_two {M : Type*} [AddCommMonoid M] (a : ℕ → M) :
  prime_summatory a 1 = prime_summatory a 2 := by
  ext x
  rw [prime_summatory, prime_summatory]
  refine (Finset.sum_subset_zero_on_sdiff
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_left one_le_two))
    (fun y hy => ?_) (fun _ _ => rfl)).symm
  rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy2⟩
  rcases Finset.mem_filter.mp hy1 with ⟨hyIcc, hyPrime⟩
  exact False.elim <| hy2 <|
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hyPrime.two_le, (Finset.mem_Icc.mp hyIcc).2⟩, hyPrime⟩

lemma log_reciprocal :
  Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ Real.log p / p) 1 x - log x)
    (fun _ ↦ (1 : ℝ)) := by
  exact is_O_von_mangoldt_div_self_sub_log_div_self.symm.triangle is_O_von_mangoldt_div_self

lemma prime_counting_le_self (x : ℕ) : π x ≤ x := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have :
      (Finset.range (x + 1)).filter Nat.Prime ⊆ Finset.Ioc 0 x := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Ioc.mpr ⟨hn.2.pos, Nat.lt_succ_iff.mp hn.1⟩
  exact (Finset.card_le_card this).trans (by simp)

lemma chebyshev_first_eq_prime_summatory :
  chebyshev_first = prime_summatory (fun n ↦ Real.log n) 1 := by
  ext x
  change Chebyshev.theta x = prime_summatory (fun n ↦ Real.log n) 1 x
  rw [Chebyshev.theta_eq_sum_Icc, prime_summatory]
  congr 1

lemma prime_counting_eq_prime_summatory {x : ℕ} :
  π x = prime_summatory (fun _ ↦ 1) 1 x := by
  simp [prime_summatory, prime_counting_eq_card_primes]

lemma prime_counting_eq_prime_summatory' {x : ℝ} :
  (π ⌊x⌋₊ : ℝ) = prime_summatory (fun _ ↦ (1 : ℝ)) 1 x := by
  rw [prime_counting_eq_prime_summatory]
  simp [prime_summatory]

lemma chebyshev_first_sub_prime_counting_mul_log_eq {x : ℝ} :
  (π ⌊x⌋₊ : ℝ) * log x - chebyshev_first x = ∫ t in Icc 1 x, π ⌊t⌋₊ * t⁻¹ := by
  have hmul :
      (fun n : ℕ ↦ ite (Nat.Prime n) (Real.log n : ℝ) 0) =
        fun n : ℕ ↦ ite (Nat.Prime n) (1 : ℝ) 0 * Real.log n := by
    funext n
    rw [boole_mul]
  simp only [chebyshev_first_eq_prime_summatory, prime_summatory_eq_summatory,
    prime_counting_eq_prime_summatory']
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', hmul,
    partial_summation_cont' (fun n ↦ ite (Nat.Prime n) (1 : ℝ) 0) Real.log (fun y ↦ y⁻¹)
      one_ne_zero (fun y hy ↦ hasDerivAt_log <| by
        have hy' : (1 : ℝ) ≤ y := by simpa using hy
        intro hzero
        rw [hzero] at hy'
        norm_num at hy')
      (by
        refine ContinuousOn.inv₀ continuousOn_id ?_
        intro y hy hzero
        have hy' : (1 : ℝ) ≤ y := by simpa using hy
        rw [hzero] at hy'
        norm_num at hy') x, Nat.cast_one]

lemma is_O_chebyshev_first_sub_prime_counting_mul_log :
  Asymptotics.IsBigO atTop
    (fun x ↦ (π ⌊x⌋₊ : ℝ) * Real.log x - chebyshev_first x) id := by
  simp only [chebyshev_first_sub_prime_counting_mul_log_eq]
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  change ‖∫ t in Icc 1 x, (π ⌊t⌋₊ : ℝ) * t⁻¹‖ ≤ 1 * ‖x‖
  rw [one_mul, Real.norm_of_nonneg hx0]
  have b₁ : ∀ y : ℝ, 1 ≤ y → 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹ := by
    intro y hy
    exact mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (by linarith))
  have b₃ :
      (fun a : ℝ ↦ (π ⌊a⌋₊ : ℝ) * a⁻¹) ≤ᵐ[volume.restrict (Icc 1 x)] fun _ : ℝ ↦ (1 : ℝ) := by
    change ∀ᵐ y ∂ volume.restrict (Icc 1 x), (π ⌊y⌋₊ : ℝ) * y⁻¹ ≤ 1
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      rw [← div_eq_mul_inv]
      have hy0 : 0 < y := by linarith [hy.1]
      rw [div_le_one hy0]
      simpa using
        le_trans (Nat.cast_le.2 (prime_counting_le_self _))
          (Nat.floor_le (zero_le_one.trans hy.1))
  have hnonneg :
      0 ≤ ∫ t in Icc 1 x, (π ⌊t⌋₊ : ℝ) * t⁻¹ := by
    refine integral_nonneg_of_ae ?_
    change ∀ᵐ y ∂ volume.restrict (Icc 1 x), 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ b₁ y hy.1
  rw [norm_eq_abs, abs_of_nonneg hnonneg]
  refine (integral_mono_of_nonneg ?_ (by simp) b₃).trans ?_
  · change ∀ᵐ y ∂ volume.restrict (Icc 1 x), 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ b₁ y hy.1
  · have hconst : ∫ _ in Icc 1 x, (1 : ℝ) = x - 1 := by
      simp [hx.le]
    rw [hconst]
    linarith

lemma is_O_prime_counting_div_log :
  Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ : ℝ)) (fun x ↦ x / log x) := by
  have h :
      Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ : ℝ) * Real.log x) id := by
    refine (is_O_chebyshev_first_sub_prime_counting_mul_log.add chebyshev_first_upper).congr_left ?_
    intro x
    ring
  refine (Asymptotics.IsBigO.mul h (isBigO_refl (fun x ↦ (Real.log x)⁻¹) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [mul_assoc, mul_inv_cancel₀ (Real.log_pos hx).ne', mul_one]
  · filter_upwards with x
    simp [div_eq_mul_inv]

def prime_log_div_sum_error (x : ℝ) : ℝ := by
  exact prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 1 x - log x

lemma prime_summatory_log_mul_inv_eq :
  prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 2 = log + prime_log_div_sum_error := by
  ext x
  rw [Pi.add_apply, prime_log_div_sum_error, prime_summatory_one_eq_prime_summatory_two]
  ring

lemma is_O_prime_log_div_sum_error :
    Asymptotics.IsBigO atTop prime_log_div_sum_error (fun _ ↦ (1 : ℝ)) := by
  exact log_reciprocal

@[fun_prop] lemma measurable_prime_log_div_sum_error :
  Measurable prime_log_div_sum_error := by
  change Measurable fun x ↦ prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 1 x - log x
  simp only [prime_summatory_one_eq_prime_summatory_two, prime_summatory_eq_summatory]
  measurability

def prime_reciprocal_integral : ℝ := by
  exact ∫ x in Ioi 2, prime_log_div_sum_error x * (x * log x ^ 2)⁻¹

lemma my_func_continuous_on : ContinuousOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ioi 1) := by
  refine (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)).inv₀ ?_
  · intro x hx hzero
    rw [hzero] at hx
    norm_num at hx
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    have hx0 : x ≠ 0 := by
      intro hzero
      rw [hzero] at hx'
      norm_num at hx'
    exact mul_ne_zero hx0 (pow_ne_zero 2 (Real.log_pos hx').ne')

lemma integral_inv_self_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
  ∫ x in a..b, (x * log x ^ 2)⁻¹ = (log a)⁻¹ - (log b)⁻¹ := by
  have hderiv :
      ∀ y ∈ Set.uIcc a b, HasDerivAt (fun x ↦ - (log x)⁻¹) ((y * log y ^ 2)⁻¹) y := by
    intro y hy
    have hy1 : 1 < y := (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
    have hrewrite : (y * log y ^ 2)⁻¹ = -((-y⁻¹) / (log y)^2) := by
      rw [neg_div, neg_neg, div_eq_mul_inv, mul_inv]
    rw [hrewrite]
    exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hy1).ne').neg
  have hcont : ContinuousOn (fun x ↦ (x * log x ^ 2)⁻¹) (Set.uIcc a b) := by
    exact my_func_continuous_on.mono fun y hy ↦ (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont),
    neg_sub_neg]

lemma integral_Ioi_my_func_tendsto_aux {a : ℝ} (ha : 1 < a)
  {ι : Type*} {b : ι → ℝ} {l : Filter ι} (hb : Tendsto b l atTop) :
  Tendsto (fun i ↦ ∫ x in a..b i, (x * log x ^ 2)⁻¹) l (𝓝 (log a)⁻¹) := by
  suffices h :
      Tendsto (fun i ↦ ∫ x in a..b i, (x * log x ^ 2)⁻¹) l (𝓝 ((log a)⁻¹ - 0)) by
    simpa using h
  have hEq :
      ∀ᶠ i in l, ∫ x in a..b i, (x * log x ^ 2)⁻¹ = (log a)⁻¹ - (log (b i))⁻¹ := by
    filter_upwards [hb.eventually (eventually_ge_atTop a)] with i hi
    rw [integral_inv_self_mul_log_sq ha (ha.trans_le hi)]
  rw [tendsto_congr' hEq]
  exact (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hb)).const_sub _

lemma integrable_on_my_func_Ioi {a : ℝ} (ha : 1 < a) :
  IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (log a)⁻¹ a (fun x ↦ ?_) tendsto_id ?_
  · by_cases hx : a ≤ x
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      exact my_func_continuous_on.mono fun y hy ↦ ha.trans_le hy.1
    · simp [Set.Ioc_eq_empty_of_le (le_of_not_ge hx)]
  · refine (integral_Ioi_my_func_tendsto_aux ha tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop a] with x hx
    have hax : a ≤ x := le_of_lt hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ∈ Set.Icc a x := by simpa [Set.uIcc_of_le hax] using hy
    rw [Real.norm_of_nonneg]
    exact inv_nonneg.2 (mul_nonneg (le_trans (by linarith) hy'.1) (sq_nonneg _))

lemma integral_my_func_Ioi {a : ℝ} (ha : 1 < a) :
  ∫ x in Ioi a, (x * log x ^ 2)⁻¹ = (log a)⁻¹ := by
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi a (integrable_on_my_func_Ioi ha) tendsto_id)
    (integral_Ioi_my_func_tendsto_aux ha tendsto_id)

lemma my_func2_continuous_on : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Ioi 1) := by
  refine (continuousOn_id.mul (Real.continuousOn_log.mono ?_)).inv₀ ?_
  · intro x hx hzero
    rw [hzero] at hx
    norm_num at hx
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    have hx0 : x ≠ 0 := by
      intro hzero
      rw [hzero] at hx'
      norm_num at hx'
    exact mul_ne_zero hx0 (Real.log_pos hx').ne'

lemma integral_inv_self_mul_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
  ∫ x in a..b, (x * log x)⁻¹ = log (log b) - log (log a) := by
  have hderiv :
      ∀ y ∈ Set.uIcc a b, HasDerivAt (fun x ↦ log (log x)) ((y * log y)⁻¹) y := by
    intro y hy
    have hy1 : 1 < y := (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
    rw [mul_inv, ← div_eq_mul_inv]
    exact (Real.hasDerivAt_log (by linarith)).log (Real.log_pos hy1).ne'
  have hcont : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Set.uIcc a b) := by
    exact my_func2_continuous_on.mono fun y hy ↦ (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont)]

lemma integrable_on_prime_log_div_sum_error :
  IntegrableOn (fun x ↦ prime_log_div_sum_error x * (x * log x ^ 2)⁻¹) (Ici 2) := by
  obtain ⟨c, hcpos, hcO⟩ := is_O_prime_log_div_sum_error.exists_pos
  obtain ⟨k, hk₂, hk : ∀ y, k ≤ y → ‖prime_log_div_sum_error y‖ ≤ c * ‖(1 : ℝ)‖⟩ :=
    (atTop_basis' 2).mem_iff.1 hcO.bound
  have hsplit : Ici (2 : ℝ) = Ico 2 k ∪ Ici k := by
    rw [Ico_union_Ici_eq_Ici hk₂]
  rw [hsplit]
  have hlog : ContinuousOn log (Icc 2 k) := by
    refine Real.continuousOn_log.mono ?_
    intro y hy hy0
    rw [hy0] at hy
    norm_num at hy
  have hlog' : ContinuousOn (fun i : ℝ ↦ (i * log i ^ 2)⁻¹) (Icc 2 k) := by
    refine (continuousOn_id.mul (hlog.pow 2)).inv₀ ?_
    intro y hy
    have hy2 : 2 ≤ y := hy.1
    have hy0 : 0 < y := by linarith
    exact mul_ne_zero hy0.ne' (pow_ne_zero _ (Real.log_pos (by linarith)).ne')
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_congr_set_ae Ico_ae_eq_Icc).2 ?_
    simp only [prime_log_div_sum_error, prime_summatory_one_eq_prime_summatory_two,
      prime_summatory_eq_summatory, sub_mul]
    refine (partial_summation_integrable _ (ContinuousOn.integrableOn_Icc hlog')).sub ?_
    exact (hlog.mul hlog').integrableOn_Icc
  · have hbound :
        ∀ᵐ x : ℝ ∂volume.restrict (Ici k),
          ‖prime_log_div_sum_error x * (x * log x ^ 2)⁻¹‖ ≤ ‖c * (x * log x ^ 2)⁻¹‖ := by
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards with x hx
      rw [norm_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hk _ hx) (norm_nonneg _)).trans ?_
      have hcnorm : c * |(1 : ℝ)| ≤ ‖c‖ := by
        simp [Real.norm_eq_abs, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_right hcnorm (norm_nonneg _)
    refine Integrable.mono (g := fun x ↦ c * (x * log x ^ 2)⁻¹) ?_
      (Measurable.aestronglyMeasurable <| by measurability) hbound
    have hbase : IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ici k) := by
      refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).1 ?_
      exact integrable_on_my_func_Ioi (one_lt_two.trans_le hk₂)
    exact hbase.const_mul c

lemma prime_reciprocal_eq {x : ℝ} (hx : 2 ≤ x) :
  prime_summatory (fun p ↦ (p : ℝ)⁻¹) 2 x -
    (log (log x) + (1 - log (Real.log 2) + prime_reciprocal_integral))
    = prime_log_div_sum_error x / log x -
      ∫ t in Ici x, prime_log_div_sum_error t / (t * log t ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ if n.Prime then Real.log n * (n : ℝ)⁻¹ else 0
  let f : ℝ → ℝ := fun x ↦ (log x)⁻¹
  let f' : ℝ → ℝ := fun x ↦ (-x⁻¹) / log x ^ 2
  have hdiff : ∀ i ∈ Ici (2 : ℝ), HasDerivAt f (f' i) i := by
    intro i hi
    rw [show f = fun x ↦ (Real.log x)⁻¹ by rfl, show f' i = (-i⁻¹) / log i ^ 2 by rfl]
    have hi2 : (2 : ℝ) ≤ i := hi
    have hi0 : i ≠ 0 := by linarith
    have hi1 : 1 < i := by linarith
    exact (Real.hasDerivAt_log hi0).inv (ne_of_gt (Real.log_pos hi1))
  have hne : ∀ y : ℝ, y ∈ Ici (2 : ℝ) → y ≠ 0 := by
    intro y hy hy0
    rw [hy0] at hy
    norm_num at hy
  have hcont : ContinuousOn f' (Ici (2 : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_inv₀.mono hne).neg
    · exact (Real.continuousOn_log.mono hne).pow _
    · intro y hy
      exact pow_ne_zero _ (Real.log_pos (one_lt_two.trans_le hy)).ne'
  have hps := partial_summation_cont' a f f' two_ne_zero hdiff hcont x
  rw [sub_eq_iff_eq_add]
  convert hps using 1
  · rw [prime_summatory_eq_summatory]
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases hpy : y.Prime
    · have hy1 : (1 : ℝ) < y := by
        rw [Nat.one_lt_cast, ← Nat.succ_le_iff]
        exact (Finset.mem_Icc.mp hy).1
      simp [a, f, hpy]
      field_simp [(show (y : ℝ) ≠ 0 by positivity), (Real.log_pos hy1).ne']
    · simp [a, hpy]
  · rw [← prime_summatory_eq_summatory, prime_summatory_log_mul_inv_eq]
    rw [prime_reciprocal_integral]
    simp only [div_eq_mul_inv, Pi.add_apply, add_mul, f', f, neg_mul, mul_neg, integral_neg,
      sub_neg_eq_add, ← mul_inv]
    have h₁ :
        Integrable (fun a ↦ (a * Real.log a)⁻¹)
          (volume.restrict (Icc (((2 : ℕ) : ℝ)) x)) := by
      exact (my_func2_continuous_on.mono fun y hy ↦ one_lt_two.trans_le hy.1).integrableOn_Icc
    have hEq :
        ∫ a in Icc (((2 : ℕ) : ℝ)) x, Real.log a * (a * Real.log a ^ 2)⁻¹ +
            prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ =
          ∫ a in Icc (((2 : ℕ) : ℝ)) x, (a * Real.log a)⁻¹ +
            prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro y hy
      dsimp
      rw [mul_inv, mul_inv, mul_left_comm, ← div_eq_mul_inv, sq, div_self_mul_self']
    have hErrIcc :
        ∫ a in Icc (((2 : ℕ) : ℝ)) x, prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ =
          ∫ a in Ioc (((2 : ℕ) : ℝ)) x, prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ := by
      convert
        (integral_Icc_eq_integral_Ioc
          (f := fun a : ℝ ↦ prime_log_div_sum_error a * (a * log a ^ 2)⁻¹)
          (x := (((2 : ℕ) : ℝ))) (y := x) (μ := volume))
        using 1
    have hErrTail :
        ∫ t in Ici x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
          ∫ t in Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ := by
      convert
        (integral_Ici_eq_integral_Ioi
          (f := fun t : ℝ ↦ prime_log_div_sum_error t * (t * log t ^ 2)⁻¹)
          (x := x) (μ := volume))
        using 1
    have hInvIcc :
        ∫ t in Icc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ =
          ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ := by
      simpa using
        (integral_Icc_eq_integral_Ioc (f := fun t : ℝ ↦ (t * log t)⁻¹)
          (x := (((2 : ℕ) : ℝ))) (y := x) (μ := volume))
    have hInv :
        ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ = log (log x) - log (log 2) := by
      calc
        ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ = ∫ t in (2 : ℝ)..x, (t * log t)⁻¹ := by
          symm
          exact intervalIntegral.integral_of_le (f := fun t : ℝ ↦ (t * log t)⁻¹) hx
        _ = log (log x) - log (log 2) := by
          simpa using integral_inv_self_mul_log one_lt_two (one_lt_two.trans_le hx)
    have hUnion :
        ∫ t in Ioi (2 : ℝ), prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
          (∫ t in Ioc (2 : ℝ) x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹) +
            ∫ t in Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ := by
      simpa [Ioc_union_Ioi_eq_Ioi hx, add_assoc] using
        (setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrable_on_prime_log_div_sum_error.mono_set
            (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
          (integrable_on_prime_log_div_sum_error.mono_set <| by
            intro y hy
            exact hx.trans hy.le) :
          ∫ t in Set.Ioc (2 : ℝ) x ∪ Set.Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
            (∫ t in Set.Ioc (2 : ℝ) x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹) +
              ∫ t in Set.Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹)
    rw [mul_inv_cancel₀ (Real.log_pos (one_lt_two.trans_le hx)).ne', hEq,
      integral_add h₁ (integrable_on_prime_log_div_sum_error.mono_set Icc_subset_Ici_self),
      hInvIcc, hInv, hErrIcc, hErrTail, hUnion]
    ring_nf

lemma prime_reciprocal_error :
  Asymptotics.IsBigO atTop (fun x ↦ prime_log_div_sum_error x / log x -
      ∫ t in Ici x, prime_log_div_sum_error t / (t * log t ^ 2)) (fun x ↦ (log x)⁻¹) := by
  simp only [div_eq_mul_inv]
  refine Asymptotics.IsBigO.sub ?_ ?_
  · refine (is_O_prime_log_div_sum_error.mul (isBigO_refl _ _)).trans ?_
    simpa using isBigO_refl (fun x : ℝ ↦ (log x)⁻¹) atTop
  · obtain ⟨c, hc⟩ := is_O_prime_log_div_sum_error.bound
    obtain ⟨k, hk₂, hk : ∀ y, k ≤ y → ‖prime_log_div_sum_error y‖ ≤ c * ‖(1 : ℝ)‖⟩ :=
      (atTop_basis' 2).mem_iff.1 hc
    have hbound :
        ∀ y, k ≤ y → ∀ᵐ x : ℝ ∂volume.restrict (Ici y),
          ‖prime_log_div_sum_error x * (x * log x ^ 2)⁻¹‖ ≤ c * (x * log x ^ 2)⁻¹ := by
      intro y hy
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards with x hx
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (hk _ (hy.trans hx)) (norm_nonneg _)).trans ?_
      rw [norm_eq_abs, abs_one, mul_one, norm_eq_abs, abs_inv, abs_mul, abs_sq, abs_of_nonneg]
      exact zero_le_two.trans (hk₂.trans (hy.trans hx))
    have hI :
        Asymptotics.IsBigO atTop
          (fun y ↦ ∫ x in Ici y, prime_log_div_sum_error x * (x * log x ^ 2)⁻¹)
          (fun y ↦ ∫ x in Ici y, c * (x * log x ^ 2)⁻¹) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop k] with y hy
      apply (norm_integral_le_integral_norm _).trans
      rw [norm_eq_abs, one_mul]
      refine le_trans ?_ (le_abs_self _)
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
        ?_ (hbound _ hy)
      have hbase : IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ici y) := by
        refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).1 ?_
        exact integrable_on_my_func_Ioi (one_lt_two.trans_le (hk₂.trans hy))
      exact hbase.const_mul c
    have hEq :
        (fun y ↦ ∫ x in Ici y, c * (x * log x ^ 2)⁻¹) =ᶠ[atTop] fun y ↦ c * (log y)⁻¹ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_my_func_Ioi hy]
    exact hI.trans_eventuallyEq hEq |>.trans (Asymptotics.isBigO_const_mul_self c _ _)

def meissel_mertens : ℝ := by
  exact 1 - log (Real.log 2) + prime_reciprocal_integral

lemma prime_reciprocal :
  Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x - (log (log x) + meissel_mertens))
    (fun x ↦ (log x)⁻¹) := by
  refine prime_reciprocal_error.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [prime_summatory_one_eq_prime_summatory_two, meissel_mertens, ← prime_reciprocal_eq hx]

lemma mul_add_one_inv (x : ℝ) (hx₀ : x ≠ 0) (hx₁ : x + 1 ≠ 0) :
  (x * (x + 1))⁻¹ = x⁻¹ - (x + 1)⁻¹ := by
  field_simp [hx₀, hx₁]
  ring

lemma sum_thing_has_sum (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + k + 1) * (n + k + 2) : ℝ)⁻¹) ((k + 1 : ℝ)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => inv_nonneg.2 (by positivity))]
  have htel :
      ∀ i : ℕ,
        ((i + k + 1 : ℝ) * (i + k + 2))⁻¹ =
          (↑(i + (k + 1)) : ℝ)⁻¹ - (↑(i + 1 + (k + 1)) : ℝ)⁻¹ := by
    intro i
    simp only [Nat.cast_add_one, Nat.cast_add, add_right_comm (i : ℝ) 1, ← add_assoc]
    convert mul_add_one_inv (i + k + 1) ?_ ?_ using 2
    · norm_num [add_assoc]
    · exact_mod_cast Nat.succ_ne_zero (i + k)
    · exact_mod_cast Nat.succ_ne_zero (i + k + 1)
  simp only [htel, Finset.sum_range_sub', zero_add, Nat.cast_add_one]
  simpa using
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (k + 1))).const_sub
      ((k + 1 : ℝ)⁻¹)

lemma sum_thing'_has_sum : HasSum (fun n : ℕ ↦ ((n - 1) * n : ℝ)⁻¹) 1 := by
  refine (hasSum_nat_add_iff' 2).1 ?_
  have hzero :
      (∑ i ∈ Finset.range 2, (((i : ℝ) - 1) * (i : ℝ))⁻¹) = 0 := by
    norm_num [Finset.sum_range_succ]
  rw [hzero]
  norm_num
  have hbase :
      HasSum (fun n : ℕ ↦ ((↑n + ↑0 + 1) * (↑n + ↑0 + 2) : ℝ)⁻¹) 1 := by
    simpa using sum_thing_has_sum 0
  refine HasSum.congr_fun hbase ?_
  intro n
  have hn2 : (↑n + 2 : ℝ) ≠ 0 := by positivity
  have hn1 : (↑n + 2 - 1 : ℝ) ≠ 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  field_simp [hn1, hn2, Nat.cast_add]
  ring

lemma sum_thing'''_has_sum {k : ℕ} (hk : 1 ≤ k) :
  HasSum (fun n : ℕ ↦ ((n + k) * (n + k + 1) : ℝ)⁻¹) ((k : ℝ)⁻¹) := by
  convert sum_thing_has_sum (k - 1) using 1
  · ext n
    rw [add_assoc, add_assoc, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel, add_sub, sub_add]
    norm_num [add_assoc]
  · simp [hk]

lemma indicator_mono {α β : Type*} [Zero β] [Preorder β] {s t : Set α} {f : α → β}
    (h : s ⊆ t) (hf : ∀ x, x ∉ s → x ∈ t → 0 ≤ f x) :
  indicator s f ≤ indicator t f := by
  intro x
  by_cases hs : x ∈ s
  · simp [Set.indicator_of_mem, hs, h hs]
  · by_cases ht : x ∈ t
    · simp [Set.indicator_of_notMem, hs, ht, hf x hs ht]
    · simp [Set.indicator_of_notMem, hs, ht]

lemma my_mul_thing' : ∀ {n : ℕ}, (0 : ℝ) ≤ (((n - 1) * n : ℝ)⁻¹) := by
  intro n
  exact inv_nonneg.2 my_mul_thing

lemma is_O_partial_of_bound {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ range (⌊x⌋₊ + 1), f i - c)
    (fun x ↦ x⁻¹) := by
  have hf'' : Summable f := (sum_thing'_has_sum.summable).of_nonneg_of_le hf' hf
  refine ⟨tsum f, (Asymptotics.IsBigO.of_bound 2 ?_).symm⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 1 ≤ ⌊x⌋₊ := by
    rwa [Nat.le_floor_iff' one_ne_zero, Nat.cast_one]
  have hx'' : (1 : ℝ) ≤ ⌊x⌋₊ := by simpa
  rw [← Summable.sum_add_tsum_nat_add _ hf'', add_tsub_cancel_left, norm_inv,
    norm_of_nonneg (tsum_nonneg fun i ↦ hf' (i + _)), norm_of_nonneg (zero_le_one.trans hx)]
  transitivity (⌊x⌋₊ : ℝ)⁻¹
  · refine hasSum_le (fun n ↦ ?_) ((summable_nat_add_iff _).2 hf'').hasSum
      (sum_thing'''_has_sum hx')
    have hsub : (↑n : ℝ) + (↑⌊x⌋₊ + 1) - 1 = ↑n + ↑⌊x⌋₊ := by ring
    simpa [Nat.cast_add, Nat.cast_add_one, add_assoc, add_left_comm, add_comm, mul_comm,
      mul_left_comm, mul_assoc, hsub] using hf (n + (⌊x⌋₊ + 1))
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := zero_lt_one.trans_le hx''
  field_simp [hxpos.ne', hfloorpos.ne']
  nlinarith [Nat.lt_floor_add_one x]

lemma is_O_partial_of_bound' {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ Icc 1 ⌊x⌋₊, f i - c)
    (fun x ↦ x⁻¹) := by
  obtain ⟨c, hc⟩ := is_O_partial_of_bound hf hf'
  refine ⟨c, hc.congr_left ?_⟩
  intro x
  have hIco : Finset.Ico 0 (⌊x⌋₊ + 1) = Finset.Icc 0 ⌊x⌋₊ := by
    simpa using (Finset.Ico_succ_right_eq_Icc 0 ⌊x⌋₊)
  rw [Finset.range_eq_Ico, hIco, Finset.Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · have h0 : f 0 = 0 := ((hf' 0).antisymm (by simpa using hf 0)).symm
    simp [h0]
  · simp

lemma intermediate_bound :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x - c)
    (fun x ↦ x⁻¹) := by
  simp only [prime_summatory, Finset.sum_filter]
  refine is_O_partial_of_bound' (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs with h
    · rfl
    · exact my_mul_thing'
  · split_ifs with h
    · exact my_mul_thing'
    · simp

lemma prime_proper_powers {x : ℝ} {f : ℕ → ℝ} :
  (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f q) - prime_summatory f 1 x =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 2 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  rw [exact_sum_prime_powers, prime_summatory, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp0 : 0 < p := hp.1.1
  rw [Nat.le_floor_iff' hp0.ne'] at hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hx : 0 < x := hp0'.trans_le hp.1.2
  have hk : 1 ≤ ⌊log x / Real.log p⌋₊ := by
    rw [Nat.le_floor_iff' one_ne_zero, Nat.cast_one, Real.log_div_log, ← Real.logb_self_eq_one hp1]
    exact (Real.logb_le_logb hp1 hp0' hx).2 hp.1.2
  rw [Finset.Icc_eq_insert_Icc_succ hk, Finset.sum_insert, pow_one, add_comm]
  · rw [Finset.mem_Icc]
    norm_num

lemma is_O_reciprocal_difference_aux {x : ℝ} :
  |(∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
      prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x -
      prime_summatory (fun p ↦ (((p - 1) * p : ℝ)⁻¹)) 1 x| ≤
    ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) := by
  rw [prime_proper_powers, prime_summatory, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp0 : 0 < p := hp.1.1
  rw [Nat.le_floor_iff' hp0.ne'] at hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by simpa using hp.2.one_lt
  have hx : 0 < x := hp0'.trans_le hp.1.2
  let N : ℕ := ⌊log x / Real.log p⌋₊
  have hk : 1 ≤ N := by
    dsimp [N]
    rw [Nat.le_floor_iff' one_ne_zero, Nat.cast_one, Real.log_div_log, ← Real.logb_self_eq_one hp1]
    exact (Real.logb_le_logb hp1 hp0' hx).2 hp.1.2
  have hgeom :
      ∑ k ∈ Finset.Icc 2 N, (p ^ k : ℝ)⁻¹ =
        (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
    simpa only [← Finset.Ico_succ_right_eq_Icc, inv_pow, Nat.succ_eq_add_one,
      Nat.succ_eq_succ] using
      (geom_sum_Ico' (x := (p : ℝ)⁻¹)
        (by simpa using (inv_ne_one.mpr hp1.ne'))
        (Nat.succ_le_succ hk))
  have hdiff :
      |(∑ k ∈ Finset.Icc 2 N, (p ^ k : ℝ)⁻¹) - (((p - 1) * p : ℝ)⁻¹)| =
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) := by
    rw [hgeom]
    have hpne1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hstep :
        (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) -
            (((p - 1) * p : ℝ)⁻¹) =
          -(((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1)) := by
      field_simp [hp0'.ne', hpne1, pow_ne_zero N hp0'.ne', pow_ne_zero (N + 1) hp0'.ne']
      have haux : (p : ℝ) ^ 2 * (p : ℝ) ^ N * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ N = p := by
        rw [inv_pow]
        field_simp [hp0'.ne', pow_ne_zero N hp0'.ne']
      have hrewrite :
          (1 - (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ (N + 1) - 1) * (p : ℝ) ^ N =
            -((p : ℝ) ^ 2 * (p : ℝ) ^ N * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ N) := by
        ring_nf
      rw [hrewrite, haux]
    rw [hstep, abs_neg, abs_of_nonneg]
    exact div_nonneg (inv_nonneg.2 (pow_nonneg hp0'.le _)) (sub_nonneg.2 hp1.le)
  have hdiff' :
      |(∑ k ∈ Finset.Icc 2 ⌊log x / Real.log p⌋₊, (↑(p ^ k) : ℝ)⁻¹) -
          (((p - 1) * p : ℝ)⁻¹)| =
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) := by
    simpa [N, Nat.cast_pow] using hdiff
  rw [hdiff']
  have hratio :
      ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) ≤ 2 * ((p : ℝ) ^ (N + 1))⁻¹ := by
    have hpne1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hstep :
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) =
          ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (N + 1))⁻¹ := by
      field_simp [hp0'.ne', hpne1, pow_ne_zero N hp0'.ne', pow_ne_zero (N + 1) hp0'.ne']
      ring_nf
    rw [hstep]
    have hp_ratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      have hp_sub : 0 < (p : ℝ) - 1 := sub_pos_of_lt hp1
      rw [div_le_iff₀ hp_sub]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      nlinarith
    exact mul_le_mul_of_nonneg_right hp_ratio (inv_nonneg.2 (pow_nonneg hp0'.le _))
  have hxp : x < (p : ℝ) ^ (N + 1) := by
    have hlogb : Real.logb p x < (N + 1 : ℝ) := by
      dsimp [N]
      simpa [Real.log_div_log] using Nat.lt_floor_add_one (log x / Real.log p)
    have hxpow : x < (p : ℝ) ^ ((N + 1 : ℕ) : ℝ) := by
      convert (Real.logb_lt_iff_lt_rpow hp1 hx).1 hlogb using 1
      norm_num
    rwa [Real.rpow_natCast] at hxpow
  have hinv : ((p : ℝ) ^ (N + 1))⁻¹ ≤ x⁻¹ := by
    simpa [one_div] using (one_div_le_one_div_of_le hx hxp.le)
  exact hratio.trans (mul_le_mul_of_nonneg_left hinv (by positivity))

lemma is_O_reciprocal_difference : ∃ c,
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
        prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x - c)
    (fun x ↦ (log x)⁻¹) := by
  obtain ⟨c, hc⟩ := intermediate_bound
  refine ⟨c, ?_⟩
  have hc' : Asymptotics.IsBigO atTop
      (fun x ↦ prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x - c)
      (fun x ↦ (log x)⁻¹) := by
    refine hc.trans (isLittleO_log_id_atTop.isBigO.inv_rev ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx i using ((Real.log_pos hx).ne' i).elim
  refine Asymptotics.IsBigO.triangle ?_ hc'
  have haux0 : Asymptotics.IsBigO atTop (fun x : ℝ ↦ (π ⌊x⌋₊ : ℝ) * x⁻¹)
      (fun x ↦ (log x)⁻¹) := by
    refine (is_O_prime_counting_div_log.mul (isBigO_refl _ _)).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul]
  have haux : Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ * (2 * x⁻¹) : ℝ))
      (fun x ↦ (log x)⁻¹) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (haux0.const_mul_left 2)
  have hbound :
      Asymptotics.IsBigO atTop
        (fun x : ℝ ↦
          (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
            prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x -
            prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x)
        (fun x ↦ (π ⌊x⌋₊ * (2 * x⁻¹) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [one_mul, norm_eq_abs, norm_eq_abs]
    have hcard :
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
          (π ⌊x⌋₊ : ℝ) * (2 * x⁻¹) := by
      have hcard' :
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
            (π ⌊x⌋₊) • (2 * x⁻¹) := by
        rw [Finset.sum_const, prime_counting_eq_card_primes]
      calc
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
            (π ⌊x⌋₊) • (2 * x⁻¹) := hcard'
        _ = (π ⌊x⌋₊ : ℝ) * (2 * x⁻¹) := by
          exact nsmul_eq_mul (π ⌊x⌋₊) (2 * x⁻¹)
    exact (is_O_reciprocal_difference_aux).trans (le_trans (le_of_eq hcard) (le_abs_self _))
  exact hbound.trans haux

lemma prime_power_reciprocal : ∃ b,
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) - (log (log x) + b))
    (fun x ↦ (log x)⁻¹) := by
  obtain ⟨c, hc⟩ := is_O_reciprocal_difference
  refine ⟨meissel_mertens + c, ?_⟩
  exact (hc.add prime_reciprocal).congr_left fun x ↦ by ring_nf

lemma summable_indicator_iff_subtype {α β : Type*} [TopologicalSpace α] [AddCommMonoid α]
  {s : Set β} (f : β → α) :
  Summable (f ∘ Subtype.val : s → α) ↔ Summable (s.indicator f) := by
  simpa [Function.comp_def] using (summable_subtype_iff_indicator (s := s) (f := f))

lemma is_unit_of_is_unit_pow {α : Type*} [CommMonoid α] {a : α} :
  ∀ n, n ≠ 0 → (IsUnit (a ^ n) ↔ IsUnit a) := by
  intro n
  induction n with
  | zero =>
      intro h
      exact (h rfl).elim
  | succ n ih =>
      cases n with
      | zero =>
          intro _
          simp
      | succ n =>
          intro _
          rw [pow_succ, IsUnit.mul_iff, ih (Nat.succ_ne_zero _), and_self]

lemma is_prime_pow_and_not_prime_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α]
    (x : α) :
  IsPrimePow x ∧ ¬ Prime x ↔ (∃ p k, Prime p ∧ 1 < k ∧ p ^ k = x) := by
  constructor
  · rintro ⟨⟨p, k, hp, hk, rfl⟩, hx⟩
    refine ⟨p, k, hp, ?_, rfl⟩
    rw [← Nat.succ_le_iff] at hk
    exact lt_of_le_of_ne hk fun h => hx (h ▸ by simpa using hp)
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hk0 : k ≠ 0 := by omega
    refine ⟨IsPrimePow.pow hp.isPrimePow hk0, fun hx => ?_⟩
    have hpow : p ^ k = p * p ^ (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, pow_add]
      simp [pow_one, mul_comm]
    have hu : IsUnit (p ^ (k - 1)) :=
      (hx.irreducible.isUnit_or_isUnit hpow).resolve_left hp.not_isUnit
    exact hp.not_isUnit <| (is_unit_of_is_unit_pow (a := p) (k - 1) (by omega)).mp hu

lemma cobounded_of_frequently {α : Type*} [ConditionallyCompleteLattice α]
  {f : Filter α} (c : α) (hc : ∃ᶠ x in f, c ≤ x) :
  Filter.IsCobounded (· ≤ ·) f := by
  refine ⟨c, ?_⟩
  intro d hd
  obtain ⟨x, hxc, hxd⟩ := (hc.and_eventually hd).exists
  exact hxc.trans hxd

end
end

/-! ### Upstream module `UnitFractions/AuxiliaryLemmas.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace UnitFractions

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-!
This file ports the statement surface of the old `src/aux_lemmas.lean`.

Several results from the Lean 3 file are now available directly in Mathlib 4, sometimes under
slightly different names. In particular, this file mainly re-exports or lightly repackages:

* `tendsto_mul_exp_add_div_pow_atTop`
* `tendsto_nat_ceil_atTop`
* `Nat.dvd_iff_prime_pow_dvd_dvd`
* `ArithmeticFunction.sigma_zero_apply`
* the harmonic-series asymptotics around `Real.eulerMascheroniConstant`

The remaining declarations below are included for API coverage.
-/

theorem tendsto_mul_add_div_pow_log_at_top (b c : ℝ) (n : ℕ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (b * x + c) / log x ^ n) atTop atTop :=
  ((tendsto_mul_exp_add_div_pow_atTop b c n hb).comp tendsto_log_atTop).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Real.exp_log hx]

section

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

theorem sum_bUnion_le_sum_of_nonneg {f : ℕ → M} {s : Finset ℕ} {t : ℕ → Finset ℕ}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    (s.biUnion t).sum f ≤ ∑ x ∈ s, ∑ i ∈ t x, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert n s hns hs =>
      have hunion :
          (insert n s).biUnion t = s.biUnion t ∪ (t n \ s.biUnion t) := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
          rcases Finset.mem_insert.mp hm with rfl | hm
          · by_cases hxs : x ∈ s.biUnion t
            · exact Finset.mem_union.mpr <| Or.inl hxs
            · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_sdiff.mpr ⟨hxm, hxs⟩
          · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_biUnion.mpr ⟨m, hm, hxm⟩
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
            exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_insert_of_mem hm, hxm⟩
          · exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_insert_self n s, (Finset.mem_sdiff.mp hx).1⟩
      have hf' : ∀ x ∈ s.biUnion t, 0 ≤ f x := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
        exact hf x <| Finset.mem_biUnion.mpr ⟨m, Finset.mem_insert_of_mem hm, hxm⟩
      rw [hunion, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert hns, add_comm]
      have htail :
          Finset.sum (t n \ s.biUnion t) f ≤ Finset.sum (t n) f := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
        intro x hx _
        exact hf x <| Finset.mem_biUnion.mpr ⟨n, Finset.mem_insert_self n s, hx⟩
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add (hs hf') htail

end

theorem sum_le_card_mul_real {A : Finset ℕ} {M : ℝ} {f : ℕ → ℝ}
    (h : ∀ n ∈ A, f n ≤ M) :
    A.sum f ≤ A.card * M := by
  simpa [nsmul_eq_mul] using (Finset.sum_le_card_nsmul A f M h)

theorem rec_sum_le_card_div {A : Finset ℕ} {M : ℝ} (hM : 0 < M) (h : ∀ n ∈ A, M ≤ (n : ℝ)) :
    (rec_sum A : ℝ) ≤ A.card / M := by
  have hsum : (rec_sum A : ℝ) = Finset.sum A (fun n => (1 : ℝ) / n) := by
    simp [rec_sum]
  calc
    (rec_sum A : ℝ) = Finset.sum A (fun n => (1 : ℝ) / n) := hsum
    _ ≤ A.card * (1 / M) := sum_le_card_mul_real fun n hn => by
      exact one_div_le_one_div_of_le hM (h n hn)
    _ = A.card / M := by simp [div_eq_mul_inv]

/-!
Compatibility declarations from the remainder of `src/aux_lemmas.lean`.

Theorems already available directly from Mathlib, such as `sum_pow`, `sum_pow'`, and
`sum_add_sum`, are not duplicated here.
-/

end

end UnitFractions

end

/-! ### Upstream module `UnitFractions/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace UnitFractions

open _root_.Real _root_.Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-!
This file ports the declaration surface of `src/fourier.lean`.

Mathlib 4 already provides much of the analytic API used here, especially the complex
exponential/trigonometric identities around:

* `Complex.exp_int_mul_two_pi_mul_I`
* `Complex.exp_ofReal_mul_I_re`
* `Complex.norm_exp_ofReal_mul_I`
* `Complex.two_cos`
-/

/-- Lean 3 used a local notation `[A]` for `A.lcm id`; we use an explicit alias in Lean 4. -/
abbrev lcmA (A : Finset ℕ) : ℕ := A.lcm id

lemma lcm_ne_zero_of_zero_not_mem {A : Finset ℕ} (hA : 0 ∉ A) : A.lcm id ≠ 0 := by
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨x, hx, hx0⟩
  subst hx0
  exact hA hx

lemma Finset.sup_eq_mem {α β : Type*} {s : Finset α} (f : α → β)
    [LinearOrder β] [OrderBot β] (hs : s.Nonempty) :
    ∃ x ∈ s, s.sup f = f x := by
  classical
  refine Finset.induction_on s ?_ ?_ hs
  · intro hs
    cases hs.ne_empty rfl
  · intro a s ha ih hs
    by_cases hs' : s.Nonempty
    · rcases ih hs' with ⟨x, hx, hsup⟩
      by_cases hax : f a ≤ f x
      · refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
        rw [Finset.sup_insert, hsup, sup_eq_right.2 hax]
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.sup_insert, hsup, sup_eq_left.2 (le_of_not_ge hax)]
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      rw [hs0]
      refine ⟨a, by simp, ?_⟩
      simp

/-- Lemma 4.9. -/
lemma cos_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    |cos (π * x)| ≤ exp (-(2 * x ^ 2)) := by
  have hcos_nonneg : 0 ≤ cos (π * x) := by
    refine Real.cos_nonneg_of_mem_Icc ?_
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [hx', Real.pi_pos]
  rw [abs_of_nonneg hcos_nonneg]
  have hπx : |π * x| ≤ π := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx)]
    nlinarith [hx', Real.pi_pos]
  have hcos :
      cos (π * x) ≤ 1 - 2 * x ^ 2 := by
    calc
      cos (π * x) ≤ 1 - 2 / π ^ 2 * (π * x) ^ 2 := Real.cos_le_one_sub_mul_cos_sq hπx
      _ = 1 - 2 * x ^ 2 := by
        field_simp [pow_two, Real.pi_ne_zero]
  have hexp : 1 - 2 * x ^ 2 ≤ exp (-(2 * x ^ 2)) := by
    simpa using Real.one_sub_le_exp_neg (2 * x ^ 2)
  exact hcos.trans hexp

lemma cos_bound_abs {x : ℝ} (hx' : |x| ≤ 1 / 2) :
    |cos (π * x)| ≤ exp (-(2 * x ^ 2)) := by
  rcases le_or_gt 0 x with hx | hx
  · exact cos_bound hx (by simpa [abs_of_nonneg hx] using hx')
  · have hxneg : 0 ≤ -x := by linarith
    have hxneg' : -x ≤ 1 / 2 := by
      have hxabs : |-x| ≤ 1 / 2 := by simpa [abs_neg] using hx'
      simpa [abs_of_nonneg hxneg] using hxabs
    have h := cos_bound hxneg hxneg'
    simpa [neg_mul, Real.cos_neg, pow_two] using h

lemma sum_powerset_prod {ι : Type*} (I : Finset ι) (x : ι → ℂ) :
    I.powerset.sum (fun J => J.prod x) = I.prod (fun i => 1 + x i) := by
  simpa using (Finset.prod_one_add (s := I) (f := x)).symm

lemma prod_sdiff' {α M : Type*} [DecidableEq α] [CommGroup M]
    (f : α → M) (s₁ s₂ : Finset α) (h : s₁ ⊆ s₂) :
    (s₂ \ s₁).prod f = (s₂.prod f) / s₁.prod f := by
  rw [eq_div_iff_mul_eq', Finset.prod_sdiff h]

lemma lcm_Q {A : Finset ℕ} (hA : 0 ∉ A) : lcmA (ppowers_in_set A) = lcmA A := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd_iff.2 ?_
    intro i hi
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff i).1 (mem_ppowers_in_set.1 hi).1
    rw [mem_ppowers_in_set' hp hk.ne'] at hi
    obtain ⟨n, hn, rfl⟩ := hi
    exact (Nat.ordProj_dvd _ _).trans (Finset.dvd_lcm hn)
  · refine Finset.lcm_dvd_iff.2 ?_
    intro n hn
    have hn' : n ≠ 0 := ne_of_mem_of_not_mem hn hA
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have hpow : p ^ n.factorization p ∣ lcmA (ppowers_in_set A) := by
      by_cases hnp : n.factorization p = 0
      · simp [hnp]
      · apply Finset.dvd_lcm
        rw [mem_ppowers_in_set' hp hnp]
        exact ⟨n, hn, rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn').1 hpk)).trans hpow

lemma count_multiples {m n : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 n).filter fun k => m ∣ k).card = n / m := by
  have hcard : (Finset.Icc 1 (n / m)).card = n / m := by
    simp [Nat.card_Icc]
  rw [← hcard]
  refine (Finset.card_bij (fun i _ => i * m) ?_ ?_ ?_).symm
  · intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ?_, dvd_mul_left _ _⟩
    constructor
    · exact one_le_mul (Finset.mem_Icc.1 hi).1 hm
    · exact (Nat.le_div_iff_mul_le (lt_of_lt_of_le Nat.zero_lt_one hm)).1
        (Finset.mem_Icc.1 hi).2
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right (lt_of_lt_of_le Nat.zero_lt_one hm)
      (by simpa [Nat.mul_comm] using hij)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxdiv⟩
    rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hx2⟩
    rcases hxdiv with ⟨z, rfl⟩
    refine ⟨z, Finset.mem_Icc.2 ?_, by simp [Nat.mul_comm]⟩
    constructor
    · exact Nat.succ_le_of_lt <|
        Nat.pos_of_mul_pos_left (lt_of_lt_of_le Nat.zero_lt_one hx1)
    · exact (Nat.le_div_iff_mul_le (lt_of_lt_of_le Nat.zero_lt_one hm)).2
        (by simpa [Nat.mul_comm] using hx2)

end

end UnitFractions

end

/-! ### Upstream module `ErdosProblems/Erdos285/PrimePowers.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime-power infrastructure for Erdős Problem 285

Martin's denominator-elimination argument measures an integer by its largest
*exact* prime-power part: if `p ^ e ∣ n` but `p ^ (e + 1) ∤ n`, the relevant
part is `p ^ e`.  Equivalently, it is a prime power `q ∣ n` for which
`q` is coprime to `n / q`.

This file packages that notion, the counting function `π⋆`, elementary linear
bounds for `π⋆`, reduced-rational denominator descent, and the exponential LCM
bound already available in the unit-fractions development.
-/

namespace Erdos285.PrimePowers

open _root_.Filter _root_.Finset
noncomputable section

/-- The exact prime-power parts of `n`.  For example, the parts of
`12 = 2^2 * 3` are `4` and `3`, rather than `2`, `4`, and `3`. -/
def primePowerParts (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun q ↦ IsPrimePow q ∧ Nat.Coprime q (n / q)

/-- Martin's `P*(n)`, with the harmless convention `P*(0) = P*(1) = 0`. -/
def largestPrimePowerPart (n : ℕ) : ℕ :=
  (primePowerParts n).sup id

/-- A natural-number formulation of smoothness in terms of exact prime-power
parts. -/
def PrimePowerSmooth (y n : ℕ) : Prop :=
  ∀ q ∈ primePowerParts n, q ≤ y

/-- The finite set of prime powers in `[2,y]`. -/
def primePowersUpTo (y : ℕ) : Finset ℕ :=
  (Icc 2 y).filter IsPrimePow

/-- Martin's prime-power counting function `π*(y)`. -/
def piStar (y : ℕ) : ℕ :=
  (primePowersUpTo y).card

/-- `lcm(1,2,...,y)`. -/
def initialLcm (y : ℕ) : ℕ :=
  (Icc 1 y).lcm id

lemma mem_primePowerParts {n q : ℕ} (hn : n ≠ 0) :
    q ∈ primePowerParts n ↔
      IsPrimePow q ∧ q ∣ n ∧ Nat.Coprime q (n / q) := by
  simp [primePowerParts, Nat.mem_divisors, hn, and_left_comm]

lemma primePowerParts_eq_ppowers_in_singleton (n : ℕ) :
    primePowerParts n = UnitFractions.ppowers_in_set {n} := by
  ext q
  by_cases hn : n = 0
  · subst n
    have hzero : UnitFractions.ppowers_in_set ({0} : Finset ℕ) = ∅ := by
      simpa using UnitFractions.ppowers_in_set_insert_zero (∅ : Finset ℕ)
    rw [hzero]
    simp [primePowerParts]
  · constructor
    · intro hq
      rcases (mem_primePowerParts hn).mp hq with ⟨hqpp, hqdiv, hqcop⟩
      rw [UnitFractions.mem_ppowers_in_set]
      refine ⟨hqpp, ⟨n, ?_⟩⟩
      exact (UnitFractions.mem_local_part n).mpr ⟨by simp, hqdiv, hqcop⟩
    · intro hq
      rcases UnitFractions.mem_ppowers_in_set.mp hq with ⟨hqpp, ⟨m, hm⟩⟩
      rcases (UnitFractions.mem_local_part m).mp hm with ⟨hm, hqdiv, hqcop⟩
      simp only [Finset.mem_singleton] at hm
      subst m
      exact (mem_primePowerParts hn).mpr ⟨hqpp, hqdiv, hqcop⟩

lemma primePowerParts_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (primePowerParts n).Nonempty := by
  rw [primePowerParts_eq_ppowers_in_singleton]
  exact UnitFractions.ppowers_in_set_nonempty ⟨n, by simp, hn⟩

lemma primePowerParts_empty_iff {n : ℕ} :
    primePowerParts n = ∅ ↔ n < 2 := by
  constructor
  · intro h
    by_contra hn
    exact (primePowerParts_nonempty (Nat.le_of_not_gt hn)).ne_empty h
  · intro hn
    interval_cases n <;> simp [primePowerParts, not_isPrimePow_one]

lemma le_largestPrimePowerPart {n q : ℕ} (hq : q ∈ primePowerParts n) :
    q ≤ largestPrimePowerPart n := by
  exact Finset.le_sup (f := id) hq

lemma largestPrimePowerPart_le_iff {n y : ℕ} :
    largestPrimePowerPart n ≤ y ↔ PrimePowerSmooth y n := by
  simp [largestPrimePowerPart, PrimePowerSmooth, Finset.sup_le_iff]

lemma largestPrimePowerPart_mem {n : ℕ} (hn : 2 ≤ n) :
    largestPrimePowerPart n ∈ primePowerParts n := by
  have hs : (primePowerParts n).sup id ∈ id '' (primePowerParts n : Set ℕ) :=
    Finset.sup_mem_of_nonempty (f := id) (primePowerParts_nonempty hn)
  rcases hs with ⟨q, hq, hqeq⟩
  simpa [largestPrimePowerPart] using hqeq ▸ hq

lemma largestPrimePowerPart_spec {n : ℕ} (hn : 2 ≤ n) :
    IsPrimePow (largestPrimePowerPart n) ∧
      largestPrimePowerPart n ∣ n ∧
      Nat.Coprime (largestPrimePowerPart n) (n / largestPrimePowerPart n) := by
  exact (mem_primePowerParts (by omega)).mp (largestPrimePowerPart_mem hn)

lemma largestPrimePowerPart_le {n : ℕ} : largestPrimePowerPart n ≤ n := by
  rw [largestPrimePowerPart_le_iff]
  intro q hq
  by_cases hn : n = 0
  · subst n
    simp [primePowerParts] at hq
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((mem_primePowerParts hn).mp hq).2.1

@[simp] lemma mem_primePowersUpTo {y q : ℕ} :
    q ∈ primePowersUpTo y ↔ IsPrimePow q ∧ q ≤ y := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hqIcc, hqpp⟩
    exact ⟨hqpp, (Finset.mem_Icc.mp hqIcc).2⟩
  · rintro ⟨hqpp, hqy⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqpp.one_lt, hqy⟩, hqpp⟩

lemma primePowersUpTo_mono : Monotone primePowersUpTo := by
  intro x y hxy q hq
  rw [mem_primePowersUpTo] at hq ⊢
  exact ⟨hq.1, hq.2.trans hxy⟩

lemma piStar_mono : Monotone piStar := by
  intro x y hxy
  exact Finset.card_le_card (primePowersUpTo_mono hxy)

lemma piStar_le (y : ℕ) : piStar y ≤ y := by
  calc
    piStar y ≤ (Icc 2 y).card := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ y := by simp

lemma den_eq_one_iff_primePowerParts_empty (r : ℚ) :
    r.den = 1 ↔ primePowerParts r.den = ∅ := by
  rw [primePowerParts_empty_iff]
  have := r.den_pos
  omega

/-- If no exact prime-power part remains, the reduced rational is an integer. -/
lemma isInt_of_primePowerParts_empty {r : ℚ}
    (h : primePowerParts r.den = ∅) : ∃ z : ℤ, r = z := by
  have hden : r.den = 1 := (den_eq_one_iff_primePowerParts_empty r).2 h
  exact ⟨r.num, (Rat.den_eq_one_iff r).mp hden |>.symm⟩

/-- The reduced denominator of a finite unit-fraction sum divides the LCM of
its displayed denominators. -/
lemma recSum_den_dvd_lcm (A : Finset ℕ) :
    (UnitFractions.rec_sum A).den ∣ A.lcm id := by
  refine (Rat.den_sum_dvd_lcm_den A (fun n ↦ (1 : ℚ) / n)).trans ?_
  apply Finset.lcm_dvd
  intro n hn
  have hden : ((1 : ℚ) / n).den ∣ n := by
    have hdenZ : ((Rat.divInt 1 (n : ℤ)).den : ℤ) ∣ (n : ℤ) :=
      Rat.den_dvd 1 (n : ℤ)
    have heq : Rat.divInt 1 (n : ℤ) = (1 : ℚ) / n := by
      rw [Rat.divInt_eq_div]
      norm_num
    rw [heq] at hdenZ
    exact_mod_cast hdenZ
  exact hden.trans (Finset.dvd_lcm hn)

end

end Erdos285.PrimePowers

end

/-! ### Upstream module `ErdosProblems/Erdos285/ExactCorrection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exact finite correction and cardinality padding

This file isolates the algebraic part of Martin's exact-correction argument for
Erdős Problem 285.  All reciprocal sums here are rational.  The analytic
construction converts its error into a rational number, so this loses no
information and makes divisibility arguments available.

The final quantitative bound on the largest denominator requires Martin's
prime-power elimination lemmas.  The results below provide the exact
telescoping identity, the odd-prime inverse-pair construction, and the
displayed-fraction cancellation identities used by those lemmas.
-/

namespace Erdos285.ExactCorrection

open _root_.Finset
noncomputable section

/-- A finite version of the telescoping split.

For `m = 1` this is `unitFraction_split`.  In Martin's padding step it replaces
one denominator `n` by `m + 1` unit fractions while preserving the sum.
-/
theorem unitFraction_telescoping (n m : ℕ) (hn : 0 < n) :
    (1 : ℚ) / n = 1 / (n + m : ℕ) +
      ∑ j ∈ range m, (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) := by
  have hterm : ∀ j : ℕ,
      (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) =
        1 / (n + j : ℕ) - 1 / (n + j + 1 : ℕ) := by
    intro j
    have hj : (0 : ℚ) < n + j := by exact_mod_cast Nat.add_pos_left hn j
    have hj1 : (0 : ℚ) < n + j + 1 := by positivity
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  have htel := sum_range_sub' (fun j : ℕ ↦ (1 : ℚ) / (n + j : ℕ)) m
  simpa [Nat.add_assoc] using congrArg (fun x : ℚ ↦ 1 / (n + m : ℕ) + x) htel.symm

/-! ## The inverse-pair core of the odd-prime case -/

/-- Source-faithful pigeonhole core of Martin's Lemma 14 for primes at least
five.  The numbers `s,t` are the small positive complements of the desired
integers near a prime power. -/
theorem exists_inverse_pair_complements (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (a : ZMod p) :
    ∃ s t : ℕ,
      1 ≤ s ∧ s ≤ (p + 3) / 2 ∧
      1 ≤ t ∧ t ≤ (p + 3) / 2 ∧
      s ≠ t ∧
      (-((s : ℕ) : ZMod p))⁻¹ + (-((t : ℕ) : ZMod p))⁻¹ = a := by
  let _ : Fact p.Prime := ⟨hp⟩
  let h : ℕ := (p + 3) / 2
  let D : Finset ℕ := Icc 1 h
  let f : ℕ → ZMod p := fun s ↦ (-((s : ℕ) : ZMod p))⁻¹
  let A : Finset (ZMod p) := D.image f
  let B : Finset (ZMod p) := A.image fun x ↦ a - x
  have hpne2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hpne2
  have heven : Even (p + 3) := by
    rcases hpodd with ⟨w, hw⟩
    refine ⟨w + 2, ?_⟩
    omega
  have htwoh : 2 * h = p + 3 := by
    exact Nat.two_mul_div_two_of_even heven
  have hltp : h < p := by
    dsimp [h]
    omega
  have hDcard : D.card = h := by
    simp [D]
  have hfinj : Set.InjOn f D := by
    intro s hs t ht hst
    have hsD := Finset.mem_Icc.mp hs
    have htD := Finset.mem_Icc.mp ht
    have hcast : (s : ZMod p) = (t : ZMod p) := by
      apply neg_injective
      exact inv_inj.mp hst
    have hmod : s ≡ t [MOD p] :=
      (ZMod.natCast_eq_natCast_iff s t p).mp hcast
    exact hmod.eq_of_lt_of_lt (hsD.2.trans_lt hltp) (htD.2.trans_lt hltp)
  have hAcard : A.card = h := by
    change (D.image f).card = h
    rw [Finset.card_image_iff.mpr hfinj, hDcard]
  have hBcard : B.card = h := by
    change (A.image (fun x ↦ a - x)).card = h
    rw [Finset.card_image_iff.mpr, hAcard]
    intro x _ y _ hxy
    exact sub_right_injective hxy
  have hunion : (A ∪ B).card ≤ p := by
    simpa [ZMod.card] using Finset.card_le_univ (A ∪ B)
  have hinter : 3 ≤ (A ∩ B).card := by
    have hcount := Finset.card_inter_add_card_union A B
    rw [hAcard, hBcard] at hcount
    omega
  have hexists : ∃ r ∈ A ∩ B, r ≠ a / 2 := by
    by_contra hnone
    push Not at hnone
    have hsub : A ∩ B ⊆ {a / 2} := by
      intro r hr
      simpa using hnone r hr
    have hsmall := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hsmall
    omega
  obtain ⟨r, hr, hrhalf⟩ := hexists
  obtain ⟨s, hsD, hsr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
  obtain ⟨x, hxA, hxr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).2
  obtain ⟨t, htD, htx⟩ := Finset.mem_image.mp hxA
  have hsum : f s + f t = a := by
    rw [hsr, htx]
    exact ((sub_eq_iff_eq_add).mp hxr).symm
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    omega
  have hst : s ≠ t := by
    intro hst
    subst t
    have hfxr : f s = r := hsr
    have hfx : f s = x := htx
    apply hrhalf
    rw [← hfxr, ← hfx] at hxr
    rw [← hfxr, eq_div_iff htwo, mul_two]
    exact ((sub_eq_iff_eq_add).mp hxr).symm
  rcases Finset.mem_Icc.mp hsD with ⟨hs1, hsh⟩
  rcases Finset.mem_Icc.mp htD with ⟨ht1, hth⟩
  exact ⟨s, t, hs1, hsh, ht1, hth, hst, hsum⟩

/-- Martin's Lemma 14 for prime powers whose underlying prime is at least
five.  The inverse congruence is modulo `p`, exactly as used to remove one
power of `p` from the reduced denominator. -/
theorem martin_lemma14_of_five_le {p ν : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hν : 0 < ν) (a : ZMod p) :
    ∃ m₁ m₂ : ℕ,
      (p ^ ν - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < p ^ ν ∧
      ¬ p ∣ m₁ * m₂ ∧
      ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹) = a := by
  obtain ⟨s, t, hs1, hsh, ht1, hth, hst, hsum⟩ :=
    exists_inverse_pair_complements p hp hp5 a
  let q : ℕ := p ^ ν
  let h : ℕ := (p + 3) / 2
  have hp0 : 0 < p := hp.pos
  have hpq : p ≤ q := by
    dsimp [q]
    exact Nat.le_pow hν
  have hq5 : 5 ≤ q := hp5.trans hpq
  have htwoh : 2 * h = p + 3 := by
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have heven : Even (p + 3) := by
      rcases hpodd with ⟨w, hw⟩
      exact ⟨w + 2, by omega⟩
    exact Nat.two_mul_div_two_of_even heven
  have hhp : h < p := by
    dsimp [h]
    omega
  have hsq : s ≤ q := hsh.trans (hhp.le.trans hpq)
  have htq : t ≤ q := hth.trans (hhp.le.trans hpq)
  have hqh : h ≤ q := hhp.le.trans hpq
  have hlower : (q - 3) / 2 ≤ q - h := by
    omega
  have hqdiv : p ∣ q := by
    dsimp [q]
    exact dvd_pow_self p (Nat.ne_zero_of_lt hν)
  have hnotdvd_s : ¬ p ∣ q - s := by
    intro hdiff
    have hps : p ∣ s := by
      rw [Nat.dvd_add_iff_left hdiff]
      rw [show s + (q - s) = q by omega]
      exact hqdiv
    have hple : p ≤ s := Nat.le_of_dvd (by omega) hps
    omega
  have hnotdvd_t : ¬ p ∣ q - t := by
    intro hdiff
    have hpt : p ∣ t := by
      rw [Nat.dvd_add_iff_left hdiff]
      rw [show t + (q - t) = q by omega]
      exact hqdiv
    have hple : p ≤ t := Nat.le_of_dvd (by omega) hpt
    omega
  have hqcast : (q : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff q p).mpr
    exact hqdiv
  have hinv_s : (((q - s : ℕ) : ZMod p)⁻¹) = (-((s : ℕ) : ZMod p))⁻¹ := by
    rw [Nat.cast_sub hsq, hqcast, zero_sub]
  have hinv_t : (((q - t : ℕ) : ZMod p)⁻¹) = (-((t : ℕ) : ZMod p))⁻¹ := by
    rw [Nat.cast_sub htq, hqcast, zero_sub]
  rcases lt_or_gt_of_ne hst with hstlt | htslt
  · refine ⟨q - t, q - s, ?_, ?_, ?_, ?_, ?_⟩
    · exact hlower.trans (Nat.sub_le_sub_left hth q)
    · omega
    · omega
    · intro hdvd
      rcases (hp.dvd_mul.mp hdvd) with hdvd | hdvd
      · exact hnotdvd_t hdvd
      · exact hnotdvd_s hdvd
    · rw [hinv_t, hinv_s, add_comm]
      exact hsum
  · refine ⟨q - s, q - t, ?_, ?_, ?_, ?_, ?_⟩
    · exact hlower.trans (Nat.sub_le_sub_left hsh q)
    · omega
    · omega
    · intro hdvd
      rcases (hp.dvd_mul.mp hdvd) with hdvd | hdvd
      · exact hnotdvd_s hdvd
      · exact hnotdvd_t hdvd
    · rw [hinv_s, hinv_t]
      exact hsum

/-! ## Displayed-fraction cancellation -/

/-- If a common natural factor divides both the displayed numerator and
denominator of a rational, then the reduced denominator divides the displayed
denominator after that factor is cancelled.

This is the bridge from the modular numerator congruence in Martin's Lemmas
15 and 16 to strict descent of the reduced denominator's prime-power part. -/
theorem rat_den_dvd_div_of_eq_divInt {r : ℚ} {a : ℤ} {b p : ℕ}
    (hb : b ≠ 0) (hp : p ≠ 0) (hpb : p ∣ b)
    (hpa : (p : ℤ) ∣ a) (hr : r = Rat.divInt a b) :
    r.den ∣ b / p := by
  obtain ⟨b', rfl⟩ := hpb
  obtain ⟨a', ha'⟩ := hpa
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hrepr : r = Rat.divInt a' b' := by
    rw [hr, ha']
    push_cast
    exact Rat.divInt_mul_left hpZ
  rw [hrepr]
  have hdenZ : (((Rat.divInt a' b').den : ℕ) : ℤ) ∣ (b' : ℤ) :=
    Rat.den_dvd a' b'
  have hden : (Rat.divInt a' b').den ∣ b' := by
    exact_mod_cast hdenZ
  simpa [hp] using hden

end

end Erdos285.ExactCorrection

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma14.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's two-inverse lemma

This file gives the source-faithful form of Lemma 14 in Greg Martin's
*Denser Egyptian fractions*.  If the odd prime power `q = p ^ ν` is at
least five, then every residue modulo its underlying prime is a sum of the
inverses of two distinct integers in `[(q - 3) / 2, q)`.

The prime-three case is the separate explicit construction from the paper.
For primes at least five we reuse the finite pigeonhole proof in
`Erdos285.ExactCorrection`.
-/

namespace Erdos285.MartinCorrection

private theorem martin_lemma14_three {q ν : ℕ} (hν : 0 < ν)
    (hqpow : q = 3 ^ ν) (hq5 : 5 ≤ q) (a : ZMod 3) :
    ∃ m₁ m₂ : ℕ,
      (q - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < q ∧
      ¬ 3 ∣ m₁ * m₂ ∧
      ((m₁ : ZMod 3)⁻¹ + (m₂ : ZMod 3)⁻¹) = a := by
  have hν2 : 2 ≤ ν := by
    by_contra h
    have hν1 : ν = 1 := by omega
    subst ν
    norm_num [hqpow] at hq5
  have hq9 : 9 ≤ q := by
    rw [hqpow]
    exact Nat.pow_le_pow_right (n := 3) (by omega) hν2
  have hqdiv : 3 ∣ q := by
    rw [hqpow]
    exact dvd_pow_self 3 (Nat.ne_zero_of_lt hν)
  have hqcast : (q : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff q 3).2 hqdiv
  have hthree : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have hinv_two : ((2 : ZMod 3)⁻¹) = 2 := by
    apply ZMod.inv_eq_of_mul_eq_one
    linear_combination hthree
  have hneg_one : (-((1 : ℕ) : ZMod 3)) = 2 := by
    linear_combination -hthree
  have hneg_two : (-((2 : ℕ) : ZMod 3)) = 1 := by
    linear_combination -hthree
  have hneg_four : (-((4 : ℕ) : ZMod 3)) = 2 := by
    linear_combination -2 * hthree
  have hneg_five : (-((5 : ℕ) : ZMod 3)) = 1 := by
    linear_combination -2 * hthree
  fin_cases a
  · refine ⟨q - 2, q - 1, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 2) * (q - 1) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 2) * (q - 1)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((2 : ℕ) : ZMod 3))⁻¹ + (-((1 : ℕ) : ZMod 3))⁻¹ = 0
      simp only [hneg_two, hneg_one, ZMod.inv_one, hinv_two]
      exact hthree
  · refine ⟨q - 4, q - 1, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 4) * (q - 1) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 4) * (q - 1)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 4 := (ZMod.natCast_eq_zero_iff 4 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((4 : ℕ) : ZMod 3))⁻¹ + (-((1 : ℕ) : ZMod 3))⁻¹ = 1
      simp only [hneg_four, hneg_one, hinv_two]
      linear_combination hthree
  · refine ⟨q - 5, q - 2, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 5) * (q - 2) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 5) * (q - 2)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 10 := (ZMod.natCast_eq_zero_iff 10 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((5 : ℕ) : ZMod 3))⁻¹ + (-((2 : ℕ) : ZMod 3))⁻¹ = 2
      simp only [hneg_five, hneg_two, ZMod.inv_one]
      ring

/--
Martin's Lemma 14.  The congruence in the conclusion is modulo the underlying
prime `p`, rather than modulo the prime power `q`.
-/
theorem martin_lemma14 {p q ν : ℕ} (hp : p.Prime) (hν : 0 < ν)
    (hqpow : q = p ^ ν) (hqodd : Odd q) (hq5 : 5 ≤ q) (a : ZMod p) :
    ∃ m₁ m₂ : ℕ,
      (q - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < q ∧
      ¬ p ∣ m₁ * m₂ ∧
      ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹) = a := by
  by_cases hp3 : p = 3
  · subst p
    exact martin_lemma14_three hν hqpow hq5 a
  · have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      have htwo_dvd : 2 ∣ q := by
        rw [hqpow]
        exact dvd_pow_self 2 (Nat.ne_zero_of_lt hν)
      exact (Nat.not_even_iff_odd.mpr hqodd) (even_iff_two_dvd.mpr htwo_dvd)
    have hp5 : 5 ≤ p := by
      have hp_one := hp.one_lt
      have hp_odd := hp.odd_of_ne_two hp2
      rcases hp_odd with ⟨k, hk⟩
      omega
    simpa [hqpow] using
      (Erdos285.ExactCorrection.martin_lemma14_of_five_le hp hp5 hν a)

end Erdos285.MartinCorrection

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma15.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's prime-power elimination lemma

This file formalizes the bounded two-term (or one-term at the prime `2`)
denominator correction used in the exact-correction stage of the proof of
Erdős Problem 285.
-/

namespace Erdos285.MartinCorrection

noncomputable section

open PrimePowers

/-- Every exact prime-power part of an LCM is already an exact part of one of
the two inputs.  The exponent in an LCM is the maximum of the two exponents. -/
lemma primePowerParts_lcm_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePowerParts (Nat.lcm a b) ⊆ primePowerParts a ∪ primePowerParts b := by
  intro q hq
  rcases (mem_primePowerParts (Nat.lcm_ne_zero ha hb)).mp hq with
    ⟨hqpp, hqdiv, hqcop⟩
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, k, hp, hk, rfl⟩
  have hlcmfac : (Nat.lcm a b).factorization p = k :=
    (UnitFractions.factorization_eq_iff hp hk.ne').mp ⟨hqdiv, hqcop⟩
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hlcmfac
  have hcases : a.factorization p = k ∨ b.factorization p = k := by
    omega
  rw [Finset.mem_union]
  rcases hcases with hafac | hbfac
  · left
    apply (mem_primePowerParts ha).mpr
    exact ⟨hp.isPrimePow.pow hk.ne',
      (UnitFractions.factorization_eq_iff hp hk.ne').mpr hafac⟩
  · right
    apply (mem_primePowerParts hb).mpr
    exact ⟨hp.isPrimePow.pow hk.ne',
      (UnitFractions.factorization_eq_iff hp hk.ne').mpr hbfac⟩

/-- Taking an LCM preserves a common upper bound for exact prime-power parts. -/
lemma largestPrimePowerPart_lcm_le {a b y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha_bound : largestPrimePowerPart a ≤ y)
    (hb_bound : largestPrimePowerPart b ≤ y) :
    largestPrimePowerPart (Nat.lcm a b) ≤ y := by
  rw [largestPrimePowerPart_le_iff] at ha_bound hb_bound ⊢
  intro q hq
  rcases Finset.mem_union.mp (primePowerParts_lcm_subset ha hb hq) with hqa | hqb
  · exact ha_bound q hqa
  · exact hb_bound q hqb

/-- A positive prime power is its own largest exact prime-power part. -/
lemma largestPrimePowerPart_primePower {q : ℕ} (hq : IsPrimePow q) :
    largestPrimePowerPart q = q := by
  apply le_antisymm largestPrimePowerPart_le
  apply le_largestPrimePowerPart
  apply (mem_primePowerParts hq.ne_zero).mpr
  refine ⟨hq, dvd_rfl, ?_⟩
  rw [Nat.div_self hq.pos]
  exact (Nat.coprime_one_right_iff q).mpr trivial

/-- Multiplying a prime power by a smaller coprime factor leaves that prime
power as the largest exact prime-power part. -/
lemma largestPrimePowerPart_mul_eq_left {q m : ℕ} (hq : IsPrimePow q)
    (hm : m < q) (hcop : Nat.Coprime q m) :
    largestPrimePowerPart (q * m) = q := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hm0 : m ≠ 0 := by
    intro hm0
    subst m
    have hq1 : q = 1 := by simpa using hcop
    exact hq.ne_one hq1
  have hmul : Nat.lcm q m = q * m := hcop.lcm_eq_mul
  have hle : largestPrimePowerPart (q * m) ≤ q := by
    rw [← hmul]
    apply largestPrimePowerPart_lcm_le hq0 hm0
    · exact (largestPrimePowerPart_primePower hq).le
    · exact largestPrimePowerPart_le.trans (Nat.le_of_lt hm)
  apply le_antisymm hle
  apply le_largestPrimePowerPart
  apply (mem_primePowerParts (mul_ne_zero hq0 hm0)).mpr
  refine ⟨hq, dvd_mul_right q m, ?_⟩
  simpa [Nat.mul_div_cancel_left _ hq.pos] using hcop

/-- If the first input has no exact prime-power part larger than the prime
power `q`, then `q` is an exact part of its LCM with `q`. -/
lemma primePower_mem_parts_lcm_right {a q : ℕ} (ha : a ≠ 0)
    (hq : IsPrimePow q) (ha_bound : largestPrimePowerPart a ≤ q) :
    q ∈ primePowerParts (Nat.lcm a q) := by
  rcases (isPrimePow_nat_iff q).mp hq with ⟨p, ν, hp, hν, rfl⟩
  have hfac_le : a.factorization p ≤ ν := by
    by_cases hfac0 : a.factorization p = 0
    · omega
    · have hpart : p ^ a.factorization p ∈ primePowerParts a := by
        apply (mem_primePowerParts ha).mpr
        exact ⟨hp.isPrimePow.pow hfac0,
          (UnitFractions.factorization_eq_iff hp hfac0).mpr rfl⟩
      have hpw_le : p ^ a.factorization p ≤ p ^ ν :=
        (le_largestPrimePowerPart hpart).trans ha_bound
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpw_le
  have hlcm0 : Nat.lcm a (p ^ ν) ≠ 0 :=
    Nat.lcm_ne_zero ha (pow_ne_zero _ hp.ne_zero)
  apply (mem_primePowerParts hlcm0).mpr
  refine ⟨hp.isPrimePow.pow hν.ne', ?_⟩
  apply (UnitFractions.factorization_eq_iff hp hν.ne').mpr
  rw [Nat.factorization_lcm ha (pow_ne_zero _ hp.ne_zero),
    Finsupp.sup_apply, hp.factorization_pow]
  simp [hfac_le]

/-- If all exact parts are at most `q`, but `q` itself does not divide the
integer, then the largest exact part is strictly smaller than `q`. -/
lemma largestPrimePowerPart_lt_of_le_of_not_dvd {n q : ℕ}
    (hq : IsPrimePow q) (hbound : largestPrimePowerPart n ≤ q)
    (hnotdvd : ¬ q ∣ n) : largestPrimePowerPart n < q := by
  by_cases hn : n < 2
  · have hempty : primePowerParts n = ∅ := primePowerParts_empty_iff.mpr hn
    simp [largestPrimePowerPart, hempty, hq.pos]
  · have hn2 : 2 ≤ n := Nat.le_of_not_gt hn
    have hmem := largestPrimePowerPart_mem hn2
    have hne : largestPrimePowerPart n ≠ q := by
      intro heq
      have hspec := (mem_primePowerParts (by omega)).mp hmem
      exact hnotdvd (heq ▸ hspec.2.1)
    omega

/-- Exact prime-power parts can only decrease on passing to a divisor. -/
lemma largestPrimePowerPart_le_of_dvd {a b : ℕ} (hb : b ≠ 0)
    (hab : a ∣ b) : largestPrimePowerPart a ≤ largestPrimePowerPart b := by
  rw [largestPrimePowerPart_le_iff]
  intro q hqa
  rcases (mem_primePowerParts (fun ha ↦ hb (zero_dvd_iff.mp (ha ▸ hab)))).mp hqa with
    ⟨hqpp, hqdiva, hqcop⟩
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, k, hp, hk, rfl⟩
  have hafac : a.factorization p = k :=
    (UnitFractions.factorization_eq_iff hp hk.ne').mp ⟨hqdiva, hqcop⟩
  have hfac_le : a.factorization p ≤ b.factorization p := by
    exact (Nat.factorization_le_iff_dvd
      (fun ha ↦ hb (zero_dvd_iff.mp (ha ▸ hab))) hb).mpr hab p
  let K := b.factorization p
  have hK : K ≠ 0 := by
    dsimp [K]
    omega
  have hpart : p ^ K ∈ primePowerParts b := by
    apply (mem_primePowerParts hb).mpr
    exact ⟨hp.isPrimePow.pow hK,
      (UnitFractions.factorization_eq_iff hp hK).mpr rfl⟩
  calc
    p ^ k ≤ p ^ K := Nat.pow_le_pow_right hp.pos (by simpa [K, hafac] using hfac_le)
    _ ≤ largestPrimePowerPart b := le_largestPrimePowerPart hpart

/-- A finite LCM has bounded exact prime-power parts when every member does. -/
lemma largestPrimePowerPart_finset_lcm_le {A : Finset ℕ} {q : ℕ}
    (hzero : 0 ∉ A) (hA : ∀ n ∈ A, largestPrimePowerPart n ≤ q) :
    largestPrimePowerPart (A.lcm id) ≤ q := by
  induction A using Finset.induction with
  | empty =>
      have hparts : primePowerParts 1 = ∅ := primePowerParts_empty_iff.mpr (by omega)
      simp [largestPrimePowerPart, hparts]
  | @insert n A hn ih =>
      have hn0 : n ≠ 0 := by
        intro hn0
        exact hzero (hn0 ▸ Finset.mem_insert_self n A)
      have hA0 : 0 ∉ A := fun h ↦ hzero (Finset.mem_insert_of_mem h)
      rw [Finset.lcm_insert]
      apply largestPrimePowerPart_lcm_le hn0 (UnitFractions.lcm_ne_zero_of_zero_not_mem hA0)
      · exact hA n (Finset.mem_insert_self n A)
      · apply ih hA0
        intro m hm
        exact hA m (Finset.mem_insert_of_mem hm)

/-- The residual denominator remains `q`-smooth after subtracting a finite
sum whose displayed denominators all have largest exact part `q`. -/
lemma residual_largestPrimePowerPart_le (q : ℕ) (r : ℚ) (U : Finset ℕ)
    (hq : IsPrimePow q) (hr : largestPrimePowerPart r.den ≤ q)
    (hU : ∀ n ∈ U, largestPrimePowerPart n = q) :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q := by
  have hzero : 0 ∉ U := by
    intro h0
    have hz := hU 0 h0
    simp [largestPrimePowerPart, primePowerParts] at hz
    exact hq.ne_zero hz.symm
  have hlcm0 : U.lcm id ≠ 0 := UnitFractions.lcm_ne_zero_of_zero_not_mem hzero
  have hUlcm : largestPrimePowerPart (U.lcm id) ≤ q := by
    apply largestPrimePowerPart_finset_lcm_le hzero
    intro n hn
    rw [hU n hn]
  let L := Nat.lcm r.den (U.lcm id)
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero r.den_ne_zero hlcm0
  have hLbound : largestPrimePowerPart L ≤ q :=
    largestPrimePowerPart_lcm_le r.den_ne_zero hlcm0 hr hUlcm
  have hrec : (UnitFractions.rec_sum U).den ∣ U.lcm id :=
    recSum_den_dvd_lcm U
  have hden : (r - UnitFractions.rec_sum U).den ∣ L := by
    exact (Rat.sub_den_dvd_lcm r (UnitFractions.rec_sum U)).trans
      (lcm_dvd_lcm dvd_rfl hrec)
  exact (largestPrimePowerPart_le_of_dvd hL0 hden).trans hLbound

/-- Put a rational and two unit fractions over a common displayed
denominator.  The LCM applications below take `D = lcm r.den q`. -/
lemma two_term_residual_eq_divInt (r : ℚ) (q m₁ m₂ D : ℕ)
    (hq : q ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hD0 : D ≠ 0)
    (hdenD : r.den ∣ D) (hqD : q ∣ D) :
    r - ((1 : ℚ) / (q * m₁) + 1 / (q * m₂)) =
      Rat.divInt
        (r.num * (D / r.den : ℕ) * m₁ * m₂ -
          ((D / q : ℕ) * (m₁ + m₂) : ℕ))
        (D * m₁ * m₂ : ℕ) := by
  have hden0 : r.den ≠ 0 := r.den_ne_zero
  have hDden : r.den * (D / r.den) = D := Nat.mul_div_cancel' hdenD
  have hDq : q * (D / q) = D := Nat.mul_div_cancel' hqD
  have hDdenQ : (r.den : ℚ) * (D / r.den : ℕ) = D := by exact_mod_cast hDden
  have hDqQ : (q : ℚ) * (D / q : ℕ) = D := by exact_mod_cast hDq
  have hcastDen : (D : ℚ) / r.den = (D / r.den : ℕ) := by
    rw [div_eq_iff]
    · exact_mod_cast hDden.symm.trans (mul_comm _ _)
    · exact_mod_cast hden0
  have hcastQ : (D : ℚ) / q = (D / q : ℕ) := by
    rw [div_eq_iff]
    · exact_mod_cast hDq.symm.trans (mul_comm _ _)
    · exact_mod_cast hq
  rw [Rat.divInt_eq_div]
  nth_rw 1 [← r.num_div_den]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
  field_simp
  simp only [Int.cast_add, Int.cast_natCast]
  ring_nf at hDdenQ hDqQ ⊢
  rw [hDdenQ]
  linear_combination ((r.den : ℚ) * m₁ + r.den * m₂) * hDqQ

/-- One-term version of the displayed-denominator identity. -/
lemma one_term_residual_eq_divInt (r : ℚ) (q m : ℕ)
    (hq : q ≠ 0) (hm : m ≠ 0) (hqd : q ∣ r.den) :
    r - (1 : ℚ) / (q * m : ℕ) =
      Rat.divInt (r.num * m - (r.den / q : ℕ)) (r.den * m) := by
  let d := r.den / q
  change r - (1 : ℚ) / (q * m : ℕ) =
    Rat.divInt (r.num * m - (d : ℕ)) (r.den * m)
  have hden : q * d = r.den := Nat.mul_div_cancel' hqd
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hdenQ : (q : ℚ) * d = r.den := by exact_mod_cast hden
  rw [Rat.divInt_eq_div]
  nth_rw 1 [← r.num_div_den]
  push_cast
  field_simp
  rw [← hdenQ]
  ring

/-- Cancelling one copy of the underlying prime from a displayed denominator
whose exact `p`-part is `p^ν` makes that prime power cease to divide. -/
lemma primePow_not_dvd_mul_div_prime {p ν q D m : ℕ} (hp : p.Prime)
    (hν : 0 < ν) (hq : q = p ^ ν) (hpart : q ∈ primePowerParts D)
    (hpm : ¬ p ∣ m) : ¬ q ∣ (D * m) / p := by
  subst q
  have hD0 : D ≠ 0 := by
    intro h
    subst D
    simp [primePowerParts] at hpart
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    exact hpm (dvd_zero p)
  have hDfac : D.factorization p = ν := by
    have hs := (mem_primePowerParts hD0).mp hpart
    exact (UnitFractions.factorization_eq_iff hp hν.ne').mp hs.2
  have hpD : p ∣ D := by
    exact (dvd_pow_self p hν.ne').trans ((mem_primePowerParts hD0).mp hpart).2.1
  have hpDm : p ∣ D * m := hpD.trans (dvd_mul_right D m)
  have hDm0 : D * m ≠ 0 := mul_ne_zero hD0 hm0
  have hB0 : (D * m) / p ≠ 0 := by
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hDm0.bot_lt hpDm) hp.pos)
  have hfac : ((D * m) / p).factorization p = ν - 1 := by
    rw [Nat.factorization_div hpDm]
    simp [Nat.factorization_mul hD0 hm0, hDfac,
      Nat.factorization_eq_zero_of_not_dvd hpm, hp.factorization_self]
  intro hdvd
  have hνle : ν ≤ ((D * m) / p).factorization p :=
    (hp.pow_dvd_iff_le_factorization hB0).mp hdvd
  rw [hfac] at hνle
  omega

/-- Martin's prime-power elimination step.  The inequalities
`q^2 ≤ 5*n` and `n ≤ q^2` are the integral form of
`n ∈ [q^2/5,q^2]`. -/
theorem exists_elimination_set (q : ℕ) (hqpp : IsPrimePow q) (hq4 : 4 ≤ q)
    (r : ℚ) (hr : largestPrimePowerPart r.den ≤ q) :
    ∃ U : Finset ℕ,
      (∀ n ∈ U, q ^ 2 ≤ 5 * n ∧ n ≤ q ^ 2) ∧
      (Odd q → U.card = 2) ∧
      (Even q → U.card ≤ 1) ∧
      (∀ n ∈ U, largestPrimePowerPart n = q) ∧
      largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q := by
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, ν, hp, hν, hqpow⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hq0 : q ≠ 0 := hqpp.ne_zero
  by_cases hqodd : Odd q
  · have hq5 : 5 ≤ q := by
      rcases hqodd with ⟨k, hk⟩
      omega
    let D := Nat.lcm r.den q
    have hD0 : D ≠ 0 := Nat.lcm_ne_zero r.den_ne_zero hq0
    have hdenD : r.den ∣ D := Nat.dvd_lcm_left _ _
    have hqD : q ∣ D := Nat.dvd_lcm_right _ _
    have hDpart : q ∈ primePowerParts D :=
      primePower_mem_parts_lcm_right r.den_ne_zero hqpp hr
    have hDspec := (mem_primePowerParts hD0).mp hDpart
    have hpq : p ∣ q := by
      rw [← hqpow]
      exact dvd_pow_self p hν.ne'
    have hpe : ¬ p ∣ D / q := by
      exact hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left hpq hDspec.2.2)
    let C : ℤ := r.num * (D / r.den : ℕ)
    let a : ZMod p := (C : ZMod p) * ((D / q : ℕ) : ZMod p)⁻¹
    obtain ⟨m₁, m₂, hm₁lo, hm₁m₂, hm₂q, hpm, hinv⟩ :=
      martin_lemma14 hp hν hqpow.symm hqodd hq5 a
    have hm₁pos : 0 < m₁ := by
      have : 1 ≤ (q - 3) / 2 := by omega
      omega
    have hm₂pos : 0 < m₂ := hm₁pos.trans hm₁m₂
    have hpm₁ : ¬ p ∣ m₁ := fun h ↦ hpm (h.trans (dvd_mul_right m₁ m₂))
    have hpm₂ : ¬ p ∣ m₂ := fun h ↦ hpm (h.trans (dvd_mul_left m₂ m₁))
    have hcop₁ : Nat.Coprime q m₁ := by
      rw [← hqpow]
      exact (hp.coprime_pow_of_not_dvd hpm₁).symm
    have hcop₂ : Nat.Coprime q m₂ := by
      rw [← hqpow]
      exact (hp.coprime_pow_of_not_dvd hpm₂).symm
    let n₁ := q * m₁
    let n₂ := q * m₂
    have hn₁ne : n₁ ≠ n₂ := by
      dsimp [n₁, n₂]
      intro h
      exact (Nat.ne_of_lt hm₁m₂) (mul_left_cancel₀ hq0 h)
    let U : Finset ℕ := {n₁, n₂}
    have hn₁largest : largestPrimePowerPart n₁ = q := by
      exact largestPrimePowerPart_mul_eq_left hqpp (hm₁m₂.trans hm₂q) hcop₁
    have hn₂largest : largestPrimePowerPart n₂ = q := by
      exact largestPrimePowerPart_mul_eq_left hqpp hm₂q hcop₂
    have hUlargest : ∀ n ∈ U, largestPrimePowerPart n = q := by
      intro n hn
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact hn₁largest
      · exact hn₂largest
    have hinterval : ∀ n ∈ U, q ^ 2 ≤ 5 * n ∧ n ≤ q ^ 2 := by
      have hbase : q ≤ 5 * ((q - 3) / 2) := by
        obtain ⟨t, ht⟩ := hqodd
        omega
      have hqm₁ : q ≤ 5 * m₁ :=
        hbase.trans (Nat.mul_le_mul_left 5 hm₁lo)
      have hqm₂ : q ≤ 5 * m₂ := hqm₁.trans (Nat.mul_le_mul_left 5 hm₁m₂.le)
      intro n hn
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · dsimp [n₁]
        constructor <;> nlinarith
      · dsimp [n₂]
        constructor <;> nlinarith
    let z : ℤ := C * m₁ * m₂ - ((D / q) * (m₁ + m₂) : ℕ)
    have hecast : ((D / q : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpe
    have hm₁cast : (m₁ : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpm₁
    have hm₂cast : (m₂ : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpm₂
    have hzcast : (z : ZMod p) = 0 := by
      simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
        Nat.cast_add]
      calc
        (C : ZMod p) * m₁ * m₂ -
            (D / q : ℕ) * ((m₁ : ZMod p) + (m₂ : ZMod p)) =
            (D / q : ℕ) * m₁ * m₂ *
              ((C : ZMod p) * ((D / q : ℕ) : ZMod p)⁻¹ -
                ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹)) := by
                  field_simp
                  ring
        _ = 0 := by rw [hinv]; simp [a]
    have hpz : (p : ℤ) ∣ z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzcast
    have hrepr : r - UnitFractions.rec_sum U =
        Rat.divInt z (D * m₁ * m₂) := by
      have hraw := two_term_residual_eq_divInt r q m₁ m₂ D hq0
        hm₁pos.ne' hm₂pos.ne' hD0 hdenD hqD
      dsimp [z, C]
      simpa [U, n₁, n₂, UnitFractions.rec_sum, hn₁ne, sub_eq_add_neg,
        add_assoc] using hraw
    have hpB : p ∣ D * m₁ * m₂ := by
      exact (hpq.trans hDspec.2.1).trans
        (dvd_mul_of_dvd_left (dvd_mul_right D m₁) m₂)
    have hdenDiv : (r - UnitFractions.rec_sum U).den ∣
        (D * (m₁ * m₂)) / p := by
      have := ExactCorrection.rat_den_dvd_div_of_eq_divInt
        (r := r - UnitFractions.rec_sum U) (a := z)
        (b := D * m₁ * m₂) (p := p)
        (mul_ne_zero (mul_ne_zero hD0 hm₁pos.ne') hm₂pos.ne') hp.ne_zero hpB hpz hrepr
      simpa [mul_assoc] using this
    have hqnotB : ¬ q ∣ (D * (m₁ * m₂)) / p :=
      primePow_not_dvd_mul_div_prime hp hν hqpow.symm hDpart hpm
    have hqnotden : ¬ q ∣ (r - UnitFractions.rec_sum U).den :=
      fun h ↦ hqnotB (h.trans hdenDiv)
    have hresle : largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q :=
      residual_largestPrimePowerPart_le q r U hqpp hr hUlargest
    refine ⟨U, hinterval, ?_, ?_, hUlargest,
      largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hresle hqnotden⟩
    · intro _
      simp [U, hn₁ne]
    · intro heven
      exact ((Nat.not_even_iff_odd.mpr hqodd) heven).elim
  · have hqeven : Even q := Nat.not_odd_iff_even.mp hqodd
    by_cases hqd : q ∣ r.den
    · -- The even correction is the single denominator `q(q-1)`.
      have hp2 : p = 2 := by
        rcases hp.eq_two_or_odd' with hp2 | hpodd
        · exact hp2
        · exfalso
          apply hqodd
          rw [← hqpow]
          exact hpodd.pow
      subst p
      have hqpow2 : q = 2 ^ ν := hqpow.symm
      have h2q : 2 ∣ q := by
        rw [hqpow2]
        exact dvd_pow_self 2 hν.ne'
      let m := q - 1
      have hmpos : 0 < m := by dsimp [m]; omega
      have hcop : Nat.Coprime q m := by
        apply (Nat.coprime_sub_self_left (Nat.sub_le q 1)).mp
        have hsub : q - (q - 1) = 1 := by omega
        rw [hsub]
        exact (Nat.coprime_one_left_iff (q - 1)).mpr trivial
      have h2m : ¬ 2 ∣ m := by
        exact Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.Coprime.of_dvd_left h2q hcop)
      let n := q * m
      let U : Finset ℕ := {n}
      have hnlargest : largestPrimePowerPart n = q := by
        apply largestPrimePowerPart_mul_eq_left hqpp
        · dsimp [m]
          omega
        · exact hcop
      have hUlargest : ∀ x ∈ U, largestPrimePowerPart x = q := by
        intro x hx
        have hx' : x = n := by simpa [U] using hx
        rw [hx']
        exact hnlargest
      have hinterval : ∀ x ∈ U, q ^ 2 ≤ 5 * x ∧ x ≤ q ^ 2 := by
        intro x hx
        have hx' : x = n := by simpa [U] using hx
        subst x
        dsimp [n, m]
        constructor
        · have hsmall : q ≤ 5 * (q - 1) := by omega
          have := Nat.mul_le_mul_left q hsmall
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        · have := Nat.mul_le_mul_left q (Nat.sub_le q 1)
          simpa [pow_two] using this
      have hlcm : Nat.lcm r.den q = r.den := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd dvd_rfl hqd
        · exact Nat.dvd_lcm_left _ _
      have hdenpart : q ∈ primePowerParts r.den := by
        have h := primePower_mem_parts_lcm_right r.den_ne_zero hqpp hr
        rwa [hlcm] at h
      have hdenspec := (mem_primePowerParts r.den_ne_zero).mp hdenpart
      have h2den : 2 ∣ r.den := h2q.trans hqd
      have hnumcop : Nat.Coprime 2 r.num.natAbs :=
        Nat.Coprime.of_dvd_left h2den r.reduced.symm
      have hquotcop : Nat.Coprime 2 (r.den / q) :=
        Nat.Coprime.of_dvd_left h2q hdenspec.2.2
      have hnumcast : (r.num : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact fun hdiv ↦ (Nat.prime_two.coprime_iff_not_dvd.mp hnumcop)
          (Int.natCast_dvd.mp hdiv)
      have hmcast : (m : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact h2m
      have hquotcast : ((r.den / q : ℕ) : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.prime_two.coprime_iff_not_dvd.mp hquotcop
      have hnum1 : (r.num : ZMod 2) = 1 := Fin.eq_one_of_ne_zero _ hnumcast
      have hm1 : (m : ZMod 2) = 1 := Fin.eq_one_of_ne_zero _ hmcast
      have hquot1 : ((r.den / q : ℕ) : ZMod 2) = 1 :=
        Fin.eq_one_of_ne_zero _ hquotcast
      let z : ℤ := r.num * m - (r.den / q : ℕ)
      have hzcast : (z : ZMod 2) = 0 := by
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [hnum1, hm1, hquot1]
        ring
      have h2z : (2 : ℤ) ∣ z :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hzcast
      have hrepr : r - UnitFractions.rec_sum U =
          Rat.divInt z (r.den * m) := by
        have hraw := one_term_residual_eq_divInt r q m hq0 hmpos.ne' hqd
        dsimp [z]
        simpa [U, n, UnitFractions.rec_sum] using hraw
      have h2B : 2 ∣ r.den * m := h2den.trans (dvd_mul_right r.den m)
      have hdenDiv : (r - UnitFractions.rec_sum U).den ∣ (r.den * m) / 2 :=
        ExactCorrection.rat_den_dvd_div_of_eq_divInt
          (r := r - UnitFractions.rec_sum U) (a := z) (b := r.den * m) (p := 2)
          (mul_ne_zero r.den_ne_zero hmpos.ne') (by norm_num) h2B h2z hrepr
      have hqnotB : ¬ q ∣ (r.den * m) / 2 :=
        primePow_not_dvd_mul_div_prime Nat.prime_two hν hqpow2 hdenpart h2m
      have hqnotden : ¬ q ∣ (r - UnitFractions.rec_sum U).den :=
        fun h ↦ hqnotB (h.trans hdenDiv)
      have hresle : largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q :=
        residual_largestPrimePowerPart_le q r U hqpp hr hUlargest
      refine ⟨U, hinterval, ?_, ?_, hUlargest,
        largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hresle hqnotden⟩
      · intro h
        exact (hqodd h).elim
      · intro _
        simp [U]
    · refine ⟨∅, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro h
        exact (hqodd h).elim
      · simp
      · simp
      · simpa using largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hr hqd

end

end Erdos285.MartinCorrection

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma16.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's small-prime-power elimination lemma

This file formalizes the elementary LCM step used for the small prime powers
in Martin's exact correction.  If `q = p ^ e` is the largest exact
prime-power part of the reduced denominator of a rational `r`, we subtract a
single unit fraction whose denominator is `lcm(1,...,q) / a`, where
`1 ≤ a ≤ p - 1`.  The residue `a` is chosen so that reduction cancels one
additional factor of `p`; all other prime-power parts were already strictly
smaller than `q`.
-/

namespace Erdos285.Lemma16

open _root_.Finset
noncomputable section

open PrimePowers

/-- A prime power dividing `lcm(1,...,y)` is at most `y`. -/
lemma isPrimePow_le_of_dvd_initialLcm {y t : ℕ} (ht : IsPrimePow t)
    (htL : t ∣ initialLcm y) : t ≤ y := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 ht
  have hL0 : initialLcm y ≠ 0 := by
    simp [initialLcm]
  have hkL : k ≤ (initialLcm y).factorization p :=
    (hp.pow_dvd_iff_le_factorization hL0).1 htL
  have hfac : (initialLcm y).factorization p =
      (Icc 1 y).sup (fun a ↦ a.factorization p) := by
    rw [initialLcm]
    simpa only [id_eq] using
      (Finset.factorization_lcm
        (s := Icc 1 y) (f := id) (by
          intro a ha
          exact Nat.ne_of_gt (Finset.mem_Icc.mp ha).1) p)
  rw [hfac] at hkL
  have hIcc : (Icc 1 y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hkL
    omega
  obtain ⟨a, ha, hsup⟩ :=
    UnitFractions.Finset.sup_eq_mem (s := Icc 1 y)
      (f := fun a ↦ a.factorization p) hIcc
  rw [hsup] at hkL
  have ha0 : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ha).1
  have hpa : p ^ k ∣ a := (hp.pow_dvd_iff_le_factorization ha0).2 hkL
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa).trans (Finset.mem_Icc.mp ha).2

/-- If all exact prime-power parts of `d` are at most `y`, then `d` divides
`lcm(1,...,y)`. -/
lemma dvd_initialLcm_of_primePowerSmooth {d y : ℕ} (hd : d ≠ 0)
    (hdy : PrimePowerSmooth y d) : d ∣ initialLcm y := by
  have hparts : (primePowerParts d).lcm id ∣ initialLcm y := by
    apply Finset.lcm_dvd
    intro t ht
    exact (Finset.dvd_lcm (s := Icc 1 y) (f := id)
      (Finset.mem_Icc.mpr
        ⟨((mem_primePowerParts hd).mp ht).1.one_lt.le, hdy t ht⟩))
  have hpartsEq : (primePowerParts d).lcm id = d := by
    calc
      (primePowerParts d).lcm id =
          UnitFractions.lcmA (UnitFractions.ppowers_in_set {d}) := by
            rw [primePowerParts_eq_ppowers_in_singleton]
      _ = UnitFractions.lcmA ({d} : Finset ℕ) :=
        UnitFractions.lcm_Q (by simpa using hd.symm)
      _ = d := by simp [UnitFractions.lcmA]
  rwa [hpartsEq] at hparts

/-- At the endpoint `q = p^e`, the `p`-part of `lcm(1,...,q)` is exactly
`q`. -/
lemma primePower_mem_initialLcm_parts {p e q : ℕ} (hp : p.Prime)
    (he : 0 < e) (hq : q = p ^ e) :
    q ∈ primePowerParts (initialLcm q) := by
  subst q
  have hqpp : IsPrimePow (p ^ e) := ⟨p, e, hp.prime, he, rfl⟩
  have hqmem : p ^ e ∈ Icc 1 (p ^ e) := by
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩
  have hqL : p ^ e ∣ initialLcm (p ^ e) :=
    Finset.dvd_lcm (s := Icc 1 (p ^ e)) (f := id) hqmem
  rw [mem_primePowerParts (by simp [initialLcm])]
  refine ⟨hqpp, hqL, ?_⟩
  rw [Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd]
  intro hpdiv
  have hsuccDiv : p ^ (e + 1) ∣ initialLcm (p ^ e) := by
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div hqL hpdiv
  have hle := isPrimePow_le_of_dvd_initialLcm
    (show IsPrimePow (p ^ (e + 1)) from
      ⟨p, e + 1, hp.prime, Nat.succ_pos e, rfl⟩) hsuccDiv
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e))) hle

/-- Dividing the endpoint LCM by its base prime removes the only possible
exact prime-power part of size `q = p^e`. -/
lemma largestPrimePowerPart_lt_of_dvd_initialLcm_div_prime
    {p e q d : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hd : d ∣ initialLcm q / p) :
    largestPrimePowerPart d < q := by
  subst q
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hqL : p ^ e ∣ initialLcm (p ^ e) :=
    Finset.dvd_lcm (s := Icc 1 (p ^ e)) (f := id)
      (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩)
  have hpL : p ∣ initialLcm (p ^ e) := hpq.trans hqL
  have hbound : PrimePowerSmooth (p ^ e - 1) d := by
    intro t ht
    have hd0 : d ≠ 0 := by
      intro hzero
      subst d
      simp [primePowerParts] at ht
    have htSpec := (mem_primePowerParts hd0).mp ht
    have htLdiv : t ∣ initialLcm (p ^ e) / p := htSpec.2.1.trans hd
    have htL : t ∣ initialLcm (p ^ e) :=
      htLdiv.trans (Nat.div_dvd_of_dvd hpL)
    have htle : t ≤ p ^ e :=
      isPrimePow_le_of_dvd_initialLcm htSpec.1 htL
    have htne : t ≠ p ^ e := by
      intro hteq
      subst t
      have hsuccDiv : p ^ (e + 1) ∣ initialLcm (p ^ e) := by
        simpa [pow_succ, mul_comm] using
          (Nat.mul_dvd_of_dvd_div hpL htLdiv)
      have hle := isPrimePow_le_of_dvd_initialLcm
        (show IsPrimePow (p ^ (e + 1)) from
          ⟨p, e + 1, hp.prime, Nat.succ_pos e, rfl⟩) hsuccDiv
      exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e))) hle
    omega
  have hle : largestPrimePowerPart d ≤ p ^ e - 1 :=
    largestPrimePowerPart_le_iff.mpr hbound
  have hqpos : 0 < p ^ e := pow_pos hp.pos e
  omega

/-- Cancel a displayed common natural factor before bounding a rational's
reduced denominator. -/
lemma rat_den_dvd_div_of_eq_divInt {r : ℚ} {a : ℤ} {b p : ℕ}
    (hb : b ≠ 0) (hp0 : p ≠ 0) (hpb : p ∣ b)
    (hpa : (p : ℤ) ∣ a) (hr : r = Rat.divInt a b) :
    r.den ∣ b / p := by
  obtain ⟨b', rfl⟩ := hpb
  obtain ⟨a', ha'⟩ := hpa
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hrepr : r = Rat.divInt a' b' := by
    rw [hr, ha']
    push_cast
    exact Rat.divInt_mul_left hpZ
  rw [hrepr]
  have hdenZ : (((Rat.divInt a' b').den : ℕ) : ℤ) ∣ (b' : ℤ) :=
    Rat.den_dvd a' b'
  have hden : (Rat.divInt a' b').den ∣ b' := by
    exact_mod_cast hdenZ
  simpa [hp0] using hden

/-- Martin's Lemma 16 (the small-prime-power step).

The returned numerator `a` is the least positive residue of
`r.num * (L / r.den)` modulo `p`, and the unit-fraction denominator is
`n = L / a`, where `L = lcm(1,...,q)`. -/
theorem smallPrimePower_elimination (r : ℚ) {p e q : ℕ}
    (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hqmax : q = largestPrimePowerPart r.den) :
    ∃ a n : ℕ,
      1 ≤ a ∧ a ≤ p - 1 ∧ Nat.Coprime p a ∧
      a ∣ initialLcm q ∧ n = initialLcm q / a ∧
      initialLcm q / (p - 1) ≤ n ∧
      q ∣ n ∧ q ∈ primePowerParts n ∧
      PrimePowerSmooth q n ∧ largestPrimePowerPart n = q ∧
      largestPrimePowerPart (r - (1 : ℚ) / n).den < q := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hqpp : IsPrimePow q := by
    subst q
    exact ⟨p, e, hp.prime, he, rfl⟩
  have hqpos : 0 < q := hqpp.pos
  have hqleDen : q ≤ r.den := by
    rw [hqmax]
    exact largestPrimePowerPart_le
  have hden2 : 2 ≤ r.den := hqpp.two_le.trans hqleDen
  have hqDen : q ∈ primePowerParts r.den := by
    rw [hqmax]
    exact largestPrimePowerPart_mem hden2
  have hdenSmooth : PrimePowerSmooth q r.den := by
    rw [← largestPrimePowerPart_le_iff, ← hqmax]
  have hdenL : r.den ∣ initialLcm q :=
    dvd_initialLcm_of_primePowerSmooth r.den_ne_zero hdenSmooth
  have hqLpart : q ∈ primePowerParts (initialLcm q) :=
    primePower_mem_initialLcm_parts hp he hq
  have hLpos : 0 < initialLcm q :=
    Nat.pos_of_ne_zero (by simp [initialLcm])
  have hqDenSpec := (mem_primePowerParts r.den_ne_zero).mp hqDen
  have hqLSpec := (mem_primePowerParts (by simp [initialLcm])).mp hqLpart
  have hpq : p ∣ q := by
    subst q
    exact dvd_pow_self p he.ne'
  have hpDen : p ∣ r.den := hpq.trans hqDenSpec.2.1
  have hpNumCoprime : Nat.Coprime p r.num.natAbs :=
    Nat.Coprime.of_dvd_left hpDen r.reduced.symm
  have hratioDvd : initialLcm q / r.den ∣ initialLcm q / q :=
    Nat.div_dvd_div_left hdenL hqDenSpec.2.1
  have hpRatioCoprime : Nat.Coprime p (initialLcm q / r.den) := by
    have hpLquot : Nat.Coprime p (initialLcm q / q) :=
      Nat.Coprime.of_dvd_left hpq hqLSpec.2.2
    exact Nat.Coprime.of_dvd_right hratioDvd hpLquot
  have hnumCast : (r.num : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdiv ↦ (hp.coprime_iff_not_dvd.mp hpNumCoprime)
      (Int.natCast_dvd.mp hdiv)
  have hratioCast : ((initialLcm q / r.den : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hpRatioCoprime
  let u : ZMod p :=
    (r.num : ZMod p) * ((initialLcm q / r.den : ℕ) : ZMod p)
  have hu : u ≠ 0 := mul_ne_zero hnumCast hratioCast
  let a : ℕ := u.val
  have haPos : 0 < a := ZMod.val_pos.mpr hu
  have haLt : a < p := ZMod.val_lt u
  have haLe : a ≤ p - 1 := by omega
  have hpa : Nat.Coprime p a := by
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt haPos haLt
  have hpLeq : p ≤ q := by
    rw [hq]
    exact Nat.le_self_pow he.ne' p
  have haq : a ≤ q := haLt.le.trans hpLeq
  have haL : a ∣ initialLcm q := by
    exact Finset.dvd_lcm (s := Icc 1 q) (f := id)
      (Finset.mem_Icc.mpr ⟨haPos, haq⟩)
  let n : ℕ := initialLcm q / a
  have hnEq : n = initialLcm q / a := rfl
  have hlower : initialLcm q / (p - 1) ≤ n := by
    rw [hnEq]
    exact Nat.div_le_div le_rfl haLe haPos.ne'
  have haqCoprime : Nat.Coprime a q := by
    rw [hq]
    exact hpa.symm.pow_right e
  have haLquot : a ∣ initialLcm q / q := by
    rw [← haqCoprime.dvd_mul_right]
    simpa [Nat.mul_div_cancel' hqLSpec.2.1, mul_comm] using haL
  have hnFactor : n = q * ((initialLcm q / q) / a) := by
    rw [hnEq, ← Nat.mul_div_assoc q haLquot, Nat.mul_div_cancel' hqLSpec.2.1]
  have hqN : q ∣ n := hnFactor.symm ▸ dvd_mul_right q _
  have hqNquot : n / q = (initialLcm q / q) / a := by
    rw [hnFactor, Nat.mul_div_cancel_left _ hqpos]
  have hqNcoprime : Nat.Coprime q (n / q) := by
    rw [hqNquot]
    exact Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd haLquot) hqLSpec.2.2
  have hqNpart : q ∈ primePowerParts n := by
    have hn0 : n ≠ 0 := by
      exact Nat.ne_of_gt
        (Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos)
    exact (mem_primePowerParts hn0).mpr ⟨hqpp, hqN, hqNcoprime⟩
  have hnSmooth : PrimePowerSmooth q n := by
    intro t ht
    have hn0 : n ≠ 0 := by
      exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos)
    have htSpec := (mem_primePowerParts hn0).mp ht
    exact isPrimePow_le_of_dvd_initialLcm htSpec.1
      (htSpec.2.1.trans (Nat.div_dvd_of_dvd haL))
  have hnLargest : largestPrimePowerPart n = q := by
    apply Nat.le_antisymm
    · exact largestPrimePowerPart_le_iff.mpr hnSmooth
    · exact le_largestPrimePowerPart hqNpart
  let m : ℕ := initialLcm q / r.den
  let z : ℤ := r.num * (m : ℤ) - a
  have hzCast : (z : ZMod p) = 0 := by
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [show (a : ZMod p) = u by exact ZMod.natCast_zmod_val u]
    simp [u, m]
  have hpz : (p : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzCast
  have hresidual : r - (1 : ℚ) / n = Rat.divInt z (initialLcm q) := by
    rw [Rat.divInt_eq_div]
    change r - (1 : ℚ) / n = (z : ℚ) / (initialLcm q : ℚ)
    have hzRat : (z : ℚ) = (r.num : ℚ) * (m : ℚ) - (a : ℚ) := by
      simp [z]
    rw [hzRat]
    nth_rewrite 1 [← Rat.num_div_den r]
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast haPos.ne'
    rw [hnEq, Nat.cast_div haL haQ]
    have hLdecomp : (initialLcm q : ℚ) =
        (r.den : ℚ) * (m : ℕ) := by
      dsimp [m]
      exact_mod_cast (Nat.mul_div_cancel' hdenL).symm
    have hmPos : 0 < m := by
      dsimp [m]
      exact Nat.div_pos (Nat.le_of_dvd hLpos hdenL) r.den_pos
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hmPos.ne'
    have hdQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [hLdecomp]
    field_simp [haQ, hmQ, hdQ]
  have hpL : p ∣ initialLcm q := hpq.trans hqLSpec.2.1
  have hresDen : (r - (1 : ℚ) / n).den ∣ initialLcm q / p :=
    rat_den_dvd_div_of_eq_divInt hLpos.ne' hp.ne_zero hpL hpz hresidual
  have hdescent :
      largestPrimePowerPart (r - (1 : ℚ) / n).den < q :=
    largestPrimePowerPart_lt_of_dvd_initialLcm_div_prime hp he hq hresDen
  exact ⟨a, n, haPos, haLe, hpa, haL, hnEq, hlower, hqN, hqNpart,
    hnSmooth, hnLargest, hdescent⟩

end

end Erdos285.Lemma16

end

/-! ### Upstream module `ErdosProblems/Erdos285/LcmTelescope.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# LCM increments and the small-prime-power telescope

For a prime power `q = p ^ e`, the least common multiple of `1, ..., q`
acquires exactly one new factor `p` at `q`.  At every other positive integer
the least common multiple is unchanged.  These two facts turn the cost of
Martin's small-prime-power eliminations into an exact telescoping sum.
-/

namespace Erdos285.LcmTelescope

noncomputable section

open PrimePowers

private lemma prime_log_pow_sub_one {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    p.log (p ^ e - 1) = e - 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have hepos : 0 < e := Nat.pos_of_ne_zero he
    have hexp : e - 1 < e := Nat.sub_lt hepos (by omega)
    have hpows : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt hexp
    omega
  · have hepos : 0 < e := Nat.pos_of_ne_zero he
    have hexp : e - 1 + 1 = e := by omega
    rw [hexp]
    exact Nat.sub_lt (pow_pos hp.pos e) (by omega)

private lemma prime_log_pow_eq_log_pred_of_ne {p e r : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hr : r.Prime) (hrp : r ≠ p) :
    r.log (p ^ e) = r.log (p ^ e - 1) := by
  have hq2 : 2 ≤ p ^ e := by
    exact IsPrimePow.two_le (hp.isPrimePow.pow he)
  have hpred : p ^ e - 1 ≠ 0 := by omega
  have hsucc : p ^ e - 1 + 1 = p ^ e := by omega
  symm
  rw [← hsucc]
  apply (Nat.log_eq_log_succ_iff hr.one_lt hpred).2
  intro hpow
  rw [hsucc] at hpow
  have hlog : r.log (p ^ e) ≠ 0 := by
    intro hz
    simp [hz] at hpow
    omega
  have hrdiv : r ∣ p ^ e := by
    rw [← hpow]
    exact dvd_pow_self r hlog
  exact hrp (Nat.prime_eq_prime_of_dvd_pow hr hp hrdiv)

/-- At a prime power `p ^ e`, the initial LCM acquires exactly one new factor
`p`. -/
theorem initialLcm_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    initialLcm (p ^ e) = p * initialLcm (p ^ e - 1) := by
  apply Nat.eq_of_factorization_eq
  · simp [initialLcm]
  · exact mul_ne_zero hp.ne_zero (by simp [initialLcm])
  · intro r
    by_cases hr : r.Prime
    · rw [show initialLcm (p ^ e) = Nat.lcmUpto (p ^ e) by rfl]
      rw [show initialLcm (p ^ e - 1) = Nat.lcmUpto (p ^ e - 1) by rfl]
      rw [Nat.factorization_lcmUpto (p ^ e) hr,
        Nat.factorization_mul hp.ne_zero (Nat.lcmUpto_ne_zero (p ^ e - 1))]
      simp only [Finsupp.add_apply]
      rw [Nat.factorization_lcmUpto (p ^ e - 1) hr]
      by_cases hrp : r = p
      · subst r
        rw [Nat.log_pow hp.one_lt, prime_log_pow_sub_one hp he]
        simp [hp]
        omega
      · rw [prime_log_pow_eq_log_pred_of_ne hp he hr hrp]
        simp [hp.factorization, hrp]
    · simp [Nat.factorization_eq_zero_of_not_prime, hr]

/-- Away from prime powers, adjoining the right endpoint does not change the
initial LCM. -/
theorem initialLcm_eq_pred_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) :
    initialLcm q = initialLcm (q - 1) := by
  by_cases hq0 : q = 0
  · subst q
    simp [initialLcm]
  by_cases hq1 : q = 1
  · subst q
    simp [initialLcm]
  have hq2 : 2 ≤ q := by omega
  have hpred : q - 1 ≠ 0 := by omega
  have hsucc : q - 1 + 1 = q := by omega
  apply Nat.eq_of_factorization_eq
  · simp [initialLcm]
  · simp [initialLcm]
  · intro r
    by_cases hr : r.Prime
    · rw [show initialLcm q = Nat.lcmUpto q by rfl]
      rw [show initialLcm (q - 1) = Nat.lcmUpto (q - 1) by rfl]
      rw [Nat.factorization_lcmUpto q hr,
        Nat.factorization_lcmUpto (q - 1) hr]
      symm
      rw [← hsucc]
      apply (Nat.log_eq_log_succ_iff hr.one_lt hpred).2
      intro hpow
      rw [hsucc] at hpow
      have hlog : r.log q ≠ 0 := by
        intro hz
        simp [hz] at hpow
        omega
      apply hq
      rw [← hpow]
      exact hr.isPrimePow.pow hlog
    · simp [Nat.factorization_eq_zero_of_not_prime, hr]

/-- The LCM increment at `p ^ e` is equivalently a difference of two unit
fractions. -/
theorem prime_pow_cost_identity {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    (((p - 1 : ℕ) : ℚ) / initialLcm (p ^ e)) =
      (1 : ℚ) / initialLcm (p ^ e - 1) -
        (1 : ℚ) / initialLcm (p ^ e) := by
  rw [initialLcm_prime_pow hp he]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hL0 : (initialLcm (p ^ e - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (show initialLcm (p ^ e - 1) ≠ 0 by simp [initialLcm])
  push_cast [Nat.cast_sub hp.one_le]
  field_simp

/-- The cost attached to a prime power.  It will only be summed at arguments
which satisfy `IsPrimePow`. -/
def primePowerCost (q : ℕ) : ℚ :=
  ((q.minFac - 1 : ℕ) : ℚ) / initialLcm q

/-- The accumulated cost of the prime powers at most `lo`. -/
def smallPrimePowerCost (lo : ℕ) : ℚ :=
  (primePowersUpTo lo).sum primePowerCost

lemma primePowerCost_eq_sub {q : ℕ} (hq : IsPrimePow q) :
    primePowerCost q =
      (1 : ℚ) / initialLcm (q - 1) - (1 : ℚ) / initialLcm q := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  simpa [primePowerCost, hp.pow_minFac he.ne'] using
    prime_pow_cost_identity hp he.ne'

private lemma primePowersUpTo_eq_insert_pred {q : ℕ} (hq : IsPrimePow q) :
    primePowersUpTo q = insert q (primePowersUpTo (q - 1)) := by
  have hqnot : q ∉ primePowersUpTo (q - 1) := by
    intro hmem
    have hle := (mem_primePowersUpTo.mp hmem).2
    have hqpos := hq.pos
    omega
  ext t
  simp only [mem_primePowersUpTo, Finset.mem_insert]
  constructor
  · rintro ⟨htpp, htq⟩
    by_cases ht : t = q
    · exact Or.inl ht
    · exact Or.inr ⟨htpp, by omega⟩
  · rintro (rfl | ⟨htpp, htq⟩)
    · exact ⟨hq, le_rfl⟩
    · exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩

private lemma primePowersUpTo_eq_pred {q : ℕ} (hq : ¬ IsPrimePow q) :
    primePowersUpTo q = primePowersUpTo (q - 1) := by
  ext t
  simp only [mem_primePowersUpTo]
  constructor
  · rintro ⟨htpp, htq⟩
    exact ⟨htpp, by
      by_cases ht : t = q
      · exact False.elim (hq (ht ▸ htpp))
      · omega⟩
  · rintro ⟨htpp, htq⟩
    exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩

/-- Exact telescope for all small-prime-power costs. -/
theorem smallPrimePowerCost_eq (lo : ℕ) :
    smallPrimePowerCost lo =
      1 - (1 : ℚ) / initialLcm lo := by
  induction lo with
  | zero => simp [smallPrimePowerCost, primePowersUpTo, initialLcm]
  | succ n ih =>
      by_cases hq : IsPrimePow (n + 1)
      · have hnot : n + 1 ∉ primePowersUpTo n := by
          rw [mem_primePowersUpTo]
          omega
        have hset : primePowersUpTo (n + 1) =
            insert (n + 1) (primePowersUpTo n) := by
          simpa only [Nat.add_sub_cancel] using primePowersUpTo_eq_insert_pred hq
        rw [smallPrimePowerCost, hset, Finset.sum_insert hnot]
        rw [← smallPrimePowerCost, ih, primePowerCost_eq_sub hq]
        simp only [Nat.add_sub_cancel]
        ring
      · have hset : primePowersUpTo (n + 1) = primePowersUpTo n := by
          simpa only [Nat.add_sub_cancel] using primePowersUpTo_eq_pred hq
        rw [smallPrimePowerCost, hset]
        rw [← smallPrimePowerCost, ih,
          initialLcm_eq_pred_of_not_isPrimePow hq]
        simp only [Nat.add_sub_cancel]

/-- The one-step form of the telescope, arranged for direct use in a strong
induction which descends from a prime power `q` to a value below `q`. -/
theorem primePowerCost_add_smallPrimePowerCost_pred {q : ℕ}
    (hq : IsPrimePow q) :
    primePowerCost q + smallPrimePowerCost (q - 1) =
      smallPrimePowerCost q := by
  rw [primePowerCost_eq_sub hq, smallPrimePowerCost_eq,
    smallPrimePowerCost_eq]
  ring

lemma primePowerCost_nonneg (q : ℕ) : 0 ≤ primePowerCost q := by
  rw [primePowerCost]
  exact div_nonneg (by positivity) (by positivity)

theorem smallPrimePowerCost_mono : Monotone smallPrimePowerCost := by
  intro x y hxy
  rw [smallPrimePowerCost, smallPrimePowerCost]
  exact Finset.sum_le_sum_of_subset_of_nonneg (primePowersUpTo_mono hxy)
    (fun q _ _ ↦ primePowerCost_nonneg q)

/-- Budget inequality for a strict descent `q' < q`. -/
theorem primePowerCost_add_smallPrimePowerCost_of_lt {q' q : ℕ}
    (hq' : q' < q) (hq : IsPrimePow q) :
    primePowerCost q + smallPrimePowerCost q' ≤
      smallPrimePowerCost q := by
  calc
    primePowerCost q + smallPrimePowerCost q' ≤
        primePowerCost q + smallPrimePowerCost (q - 1) := by
      have hmono : smallPrimePowerCost q' ≤ smallPrimePowerCost (q - 1) :=
        smallPrimePowerCost_mono (show q' ≤ q - 1 by omega)
      linarith
    _ = smallPrimePowerCost q :=
      primePowerCost_add_smallPrimePowerCost_pred hq

/-- The total small-prime-power cost is strictly less than one. -/
theorem smallPrimePowerCost_lt_one (lo : ℕ) :
    smallPrimePowerCost lo < 1 := by
  rw [smallPrimePowerCost_eq]
  have hLpos : (0 : ℚ) < initialLcm lo := by
    exact_mod_cast (Nat.pos_of_ne_zero (by simp [initialLcm] : initialLcm lo ≠ 0))
  have hinvpos : (0 : ℚ) < 1 / initialLcm lo := div_pos zero_lt_one hLpos
  linarith

end

end Erdos285.LcmTelescope

end

/-! ### Upstream module `ErdosProblems/Erdos285/RoughCounts.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 285: rough-denominator counting

This file isolates the finite union bound in Martin's Lemma 9.  An integer whose
largest exact prime-power part exceeds `y` is a multiple of a prime power in
`(y,x]`.  Consequently its count, and its reciprocal mass in an interval bounded
away from zero, are controlled by the reciprocal mass of those prime powers.

The last section combines this finite estimate with the prime-power Mertens
estimate already proved in `UnitFractions.ForMathlib.BasicEstimates`.  It is
phrased for a general moving cutoff.  In particular it applies as soon as one
has the elementary logarithmic calculation for `y = x / log(x)^A`.
-/

namespace Erdos285.RoughCounts

open _root_.Filter _root_.Finset _root_.Real
open scoped BigOperators _root_.Topology

noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285.PrimePowers

/-- Prime powers in the half-open interval `(y,x]`. -/
def largePrimePowers (x y : ℕ) : Finset ℕ :=
  (Icc (y + 1) x).filter IsPrimePow

/-- Integers in `[L,x]` whose largest exact prime-power part is larger than `y`. -/
def roughNumbersIn (L x y : ℕ) : Finset ℕ :=
  (Icc L x).filter fun n ↦ y < largestPrimePowerPart n

/-- Multiples of `q` in `[1,x]`. -/
def multiplesUpTo (x q : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n ↦ q ∣ n

/-- Reciprocal mass of the prime powers in `(y,x]`. -/
def primePowerReciprocalTail (x y : ℕ) : ℝ :=
  ∑ q ∈ largePrimePowers x y, (q : ℝ)⁻¹

/-- Reciprocal mass of a finite set of natural numbers. -/
def reciprocalMass (A : Finset ℕ) : ℝ :=
  ∑ n ∈ A, (n : ℝ)⁻¹

/-- The prime-power Mertens summatory function. -/
def primePowerReciprocalUpTo (x : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 x).filter IsPrimePow, (q : ℝ)⁻¹

/-- Martin's standard logarithmic cutoff, rounded down to a natural number. -/
def logPowerCutoff (A x : ℕ) : ℕ :=
  ⌊(x : ℝ) / Real.log (x : ℝ) ^ A⌋₊

/-- Natural left endpoint of a terminal interval `[alpha*x,x]`. -/
def proportionalLeftEndpoint (α : ℝ) (x : ℕ) : ℕ :=
  ⌈α * x⌉₊

@[simp] lemma mem_largePrimePowers {x y q : ℕ} :
    q ∈ largePrimePowers x y ↔ y < q ∧ q ≤ x ∧ IsPrimePow q := by
  simp only [largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hyq, hqx⟩, hq⟩
    exact ⟨Nat.lt_of_succ_le hyq, hqx, hq⟩
  · rintro ⟨hyq, hqx, hq⟩
    exact ⟨⟨hyq, hqx⟩, hq⟩

@[simp] lemma mem_roughNumbersIn {L x y n : ℕ} :
    n ∈ roughNumbersIn L x y ↔ L ≤ n ∧ n ≤ x ∧ y < largestPrimePowerPart n := by
  simp [roughNumbersIn, and_assoc]

@[simp] lemma mem_multiplesUpTo {x q n : ℕ} :
    n ∈ multiplesUpTo x q ↔ 1 ≤ n ∧ n ≤ x ∧ q ∣ n := by
  simp [multiplesUpTo, and_assoc]

lemma reciprocalMass_nonneg (A : Finset ℕ) : 0 ≤ reciprocalMass A := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

lemma primePowerReciprocalTail_nonneg (x y : ℕ) :
    0 ≤ primePowerReciprocalTail x y := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Every rough integer is covered by the multiples of its largest exact
prime-power part. -/
lemma roughNumbersIn_subset_biUnion (L x y : ℕ) :
    roughNumbersIn L x y ⊆
      (largePrimePowers x y).biUnion (multiplesUpTo x) := by
  intro n hn
  rw [mem_roughNumbersIn] at hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnlt : n < 2 := Nat.lt_of_not_ge h
    have hempty : primePowerParts n = ∅ := primePowerParts_empty_iff.mpr hnlt
    have hz : largestPrimePowerPart n = 0 := by
      simp [largestPrimePowerPart, hempty]
    omega
  let q := largestPrimePowerPart n
  have hqmem : q ∈ primePowerParts n := largestPrimePowerPart_mem hn2
  have hqspec := (mem_primePowerParts (by omega : n ≠ 0)).mp hqmem
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · rw [mem_largePrimePowers]
    exact ⟨hn.2.2, largestPrimePowerPart_le.trans hn.2.1, hqspec.1⟩
  · rw [mem_multiplesUpTo]
    exact ⟨by omega, hn.2.1, hqspec.2.1⟩

/-- The number of rough integers is at most the sum of the numbers of multiples
of the relevant prime powers. -/
lemma roughNumbersIn_card_le_sum_div (L x y : ℕ) :
    (roughNumbersIn L x y).card ≤
      ∑ q ∈ largePrimePowers x y, x / q := by
  calc
    (roughNumbersIn L x y).card ≤
        ((largePrimePowers x y).biUnion (multiplesUpTo x)).card :=
      Finset.card_le_card (roughNumbersIn_subset_biUnion L x y)
    _ ≤ ∑ q ∈ largePrimePowers x y, (multiplesUpTo x q).card :=
      Finset.card_biUnion_le
    _ = ∑ q ∈ largePrimePowers x y, x / q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq1 : 1 ≤ q := (mem_largePrimePowers.mp hq).2.2.one_lt.le
      exact UnitFractions.count_multiples hq1

/-- Real-valued form of the union bound. -/
lemma roughNumbersIn_card_le_mul_tail (L x y : ℕ) :
    ((roughNumbersIn L x y).card : ℝ) ≤
      (x : ℝ) * primePowerReciprocalTail x y := by
  have hcast :
      ((↑(∑ q ∈ largePrimePowers x y, x / q) : ℕ) : ℝ) =
        ∑ q ∈ largePrimePowers x y, ((x / q : ℕ) : ℝ) := by
    norm_cast
  calc
    ((roughNumbersIn L x y).card : ℝ) ≤
        (↑(∑ q ∈ largePrimePowers x y, x / q) : ℕ) := by
      exact_mod_cast roughNumbersIn_card_le_sum_div L x y
    _ = ∑ q ∈ largePrimePowers x y, ((x / q : ℕ) : ℝ) := hcast
    _ ≤ ∑ q ∈ largePrimePowers x y, (x : ℝ) / q := by
      apply Finset.sum_le_sum
      intro q hq
      exact Nat.cast_div_le
    _ = (x : ℝ) * primePowerReciprocalTail x y := by
      simp only [primePowerReciprocalTail, div_eq_mul_inv, Finset.mul_sum]

/-- On an interval with positive left endpoint, reciprocal mass is bounded by
cardinality divided by that endpoint. -/
lemma reciprocalMass_le_card_div {A : Finset ℕ} {L : ℕ} (hL : 1 ≤ L)
    (hA : ∀ n ∈ A, L ≤ n) :
    reciprocalMass A ≤ (A.card : ℝ) / L := by
  calc
    reciprocalMass A ≤ ∑ n ∈ A, (L : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hL.trans (hA n hn)
      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
      have hLn : (L : ℝ) ≤ n := by exact_mod_cast hA n hn
      exact (inv_le_inv₀ hnpos hLpos).2 hLn
    _ = (A.card : ℝ) / L := by
      simp [div_eq_mul_inv, nsmul_eq_mul]

/-- Reciprocal-mass version of the rough-number union bound. -/
lemma roughNumbersIn_reciprocalMass_le (L x y : ℕ) (hL : 1 ≤ L) :
    reciprocalMass (roughNumbersIn L x y) ≤
      ((x : ℝ) / L) * primePowerReciprocalTail x y := by
  calc
    reciprocalMass (roughNumbersIn L x y) ≤
        ((roughNumbersIn L x y).card : ℝ) / L := by
      apply reciprocalMass_le_card_div hL
      intro n hn
      exact (mem_roughNumbersIn.mp hn).1
    _ ≤ ((x : ℝ) * primePowerReciprocalTail x y) / L := by
      exact div_le_div_of_nonneg_right (roughNumbersIn_card_le_mul_tail L x y)
        (Nat.cast_nonneg L)
    _ = ((x : ℝ) / L) * primePowerReciprocalTail x y := by ring

/-- The tail is the difference of the two prime-power Mertens sums. -/
lemma primePowerReciprocalTail_eq_sub {x y : ℕ} (hyx : y ≤ x) :
    primePowerReciprocalTail x y =
      primePowerReciprocalUpTo x - primePowerReciprocalUpTo y := by
  let A := (Icc 1 x).filter IsPrimePow
  let B := (Icc 1 y).filter IsPrimePow
  have hBA : B ⊆ A := by
    intro q hq
    simp only [B, A, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans hyx⟩, hq.2⟩
  change (∑ q ∈ largePrimePowers x y, (q : ℝ)⁻¹) =
    (∑ q ∈ A, (q : ℝ)⁻¹) - ∑ q ∈ B, (q : ℝ)⁻¹
  rw [← Finset.sum_sdiff hBA]
  rw [add_sub_cancel_right]
  apply Finset.sum_congr
  · ext q
    simp only [largePrimePowers, A, B, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hyq, hqx⟩, hqpp⟩
      refine ⟨⟨⟨hqpp.one_lt.le, hqx⟩, hqpp⟩, ?_⟩
      intro hqy
      omega
    · rintro ⟨⟨⟨hq1, hqx⟩, hqpp⟩, hnot⟩
      refine ⟨⟨?_, hqx⟩, hqpp⟩
      by_contra hyq
      apply hnot
      exact ⟨⟨hq1, Nat.le_of_not_gt hyq⟩, hqpp⟩
  · intro q hq
    rfl

/-- The error term in the prime-power Mertens formula tends to zero along the
natural numbers. -/
lemma exists_primePowerReciprocalUpTo_error_tendsto_zero :
    ∃ b : ℝ,
      Tendsto
        (fun x : ℕ ↦
          primePowerReciprocalUpTo x - (Real.log (Real.log (x : ℝ)) + b))
        atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := prime_power_reciprocal
  refine ⟨b, ?_⟩
  have hb' := hb.comp_tendsto tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun x : ℕ ↦ (Real.log (x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_coe_at_top
  have hzero := hb'.trans_tendsto hinv
  simpa [Function.comp_def, primePowerReciprocalUpTo, Nat.floor_natCast] using hzero

/-! ## The cutoff `x / log(x)^A` -/

lemma logPowerScale_tendsto_atTop (A : ℕ) :
    Tendsto (fun x : ℕ ↦ (x : ℝ) / Real.log (x : ℝ) ^ A) atTop atTop := by
  have h := (UnitFractions.tendsto_mul_add_div_pow_log_at_top
    (1 : ℝ) 0 A zero_lt_one).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

lemma logPowerCutoff_tendsto_atTop (A : ℕ) :
    Tendsto (logPowerCutoff A) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (logPowerScale_tendsto_atTop A)

lemma logPowerCutoff_eventually_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, logPowerCutoff A x ≤ x := by
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hx
  have hden : (1 : ℝ) ≤ Real.log (x : ℝ) ^ A := one_le_pow₀ hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hscale0 : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
    div_nonneg hx0 (zero_le_one.trans hden)
  have hfloor : (logPowerCutoff A x : ℝ) ≤
      (x : ℝ) / Real.log (x : ℝ) ^ A := by
    exact Nat.floor_le hscale0
  have hscale : (x : ℝ) / Real.log (x : ℝ) ^ A ≤ x :=
    div_le_self hx0 hden
  exact_mod_cast hfloor.trans hscale

lemma proportionalLeftEndpoint_eventually_one_le {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℕ in atTop, 1 ≤ proportionalLeftEndpoint α x := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [proportionalLeftEndpoint, Nat.one_le_ceil_iff]
  exact mul_pos hα (by exact_mod_cast hx)

lemma proportionalLeftEndpoint_eventually_ratio_le_inv {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℕ in atTop,
      (x : ℝ) / proportionalLeftEndpoint α x ≤ α⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hceilpos : (0 : ℝ) < proportionalLeftEndpoint α x := by
    exact_mod_cast (Nat.ceil_pos.mpr (mul_pos hα hxpos))
  rw [div_le_iff₀ hceilpos, inv_mul_eq_div, le_div_iff₀ hα]
  simpa [proportionalLeftEndpoint, mul_comm] using Nat.le_ceil (α * (x : ℝ))

lemma loglog_div_log_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_log_coe_at_top
  simpa [id, Function.comp_def] using h

lemma logPowerCutoff_ratio_tendsto_one (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦
        (logPowerCutoff A x : ℝ) /
          ((x : ℝ) / Real.log (x : ℝ) ^ A))
      atTop (𝓝 1) := by
  exact tendsto_nat_floor_div_atTop.comp (logPowerScale_tendsto_atTop A)

lemma log_logPowerCutoff_ratio_tendsto_zero (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦ Real.log
        ((logPowerCutoff A x : ℝ) /
          ((x : ℝ) / Real.log (x : ℝ) ^ A)))
      atTop (𝓝 0) := by
  have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto
  exact hcont.comp (logPowerCutoff_ratio_tendsto_one A)

lemma log_logPowerCutoff_div_log_tendsto_one (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦ Real.log (logPowerCutoff A x : ℝ) /
        Real.log (x : ℝ)) atTop (𝓝 1) := by
  let scale : ℕ → ℝ := fun x ↦ (x : ℝ) / Real.log (x : ℝ) ^ A
  let ratio : ℕ → ℝ := fun x ↦ (logPowerCutoff A x : ℝ) / scale x
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    simpa [ratio, scale] using logPowerCutoff_ratio_tendsto_one A
  have hlogratio : Tendsto (fun x ↦ Real.log (ratio x)) atTop (𝓝 0) := by
    simpa [ratio, scale] using log_logPowerCutoff_ratio_tendsto_zero A
  have hlogratio_div : Tendsto
      (fun x : ℕ ↦ Real.log (ratio x) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    hlogratio.div_atTop tendsto_log_coe_at_top
  have hmain : Tendsto
      (fun x : ℕ ↦
        1 - (A : ℝ) *
          (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          Real.log (ratio x) / Real.log (x : ℝ)) atTop (𝓝 1) := by
    have hmiddle : Tendsto
        (fun x : ℕ ↦ -(A : ℝ) *
          (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
        atTop (𝓝 0) := by
      simpa using (loglog_div_log_tendsto_zero.const_mul (-(A : ℝ)))
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds.add hmiddle).add hlogratio_div
  apply hmain.congr'
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      (logPowerScale_tendsto_atTop A).eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (Ioi_mem_nhds zero_lt_one)] with x hlogx hxone hscale hratioPos
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hxone
  have hlogne : Real.log (x : ℝ) ≠ 0 := hlogx.ne'
  have hpowpos : 0 < Real.log (x : ℝ) ^ A := pow_pos hlogx A
  have hscalene : scale x ≠ 0 := hscale.ne'
  have hratione : ratio x ≠ 0 := hratioPos.ne'
  have hcutoff : (logPowerCutoff A x : ℝ) = ratio x * scale x := by
    dsimp [ratio]
    exact (div_mul_cancel₀ _ hscalene).symm
  rw [hcutoff, Real.log_mul hratione hscalene]
  dsimp [scale]
  rw [Real.log_div hxpos.ne' (pow_ne_zero A hlogne), Real.log_pow]
  field_simp
  ring

lemma logPowerCutoff_loglog_sub_tendsto_zero (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
        Real.log (Real.log (logPowerCutoff A x : ℝ)))
      atTop (𝓝 0) := by
  have hratio := log_logPowerCutoff_div_log_tendsto_one A
  have hlogratio : Tendsto
      (fun x : ℕ ↦ Real.log
        (Real.log (logPowerCutoff A x : ℝ) / Real.log (x : ℝ)))
      atTop (𝓝 0) := by
    have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hcont.comp hratio
  have hneg := hlogratio.neg
  have hneg0 : Tendsto
      (fun x : ℕ ↦ -Real.log
        (Real.log (logPowerCutoff A x : ℝ) / Real.log (x : ℝ)))
      atTop (𝓝 0) := by simpa using hneg
  apply hneg0.congr'
  have hlogCutoffTop : Tendsto
      (fun x : ℕ ↦ Real.log (logPowerCutoff A x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (logPowerCutoff_tendsto_atTop A))
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hlogCutoffTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hcut
  rw [Real.log_div hcut.ne' hx.ne']
  ring

/-- A moving prime-power tail tends to zero whenever both endpoints tend to
infinity and their logarithmic logarithms become equal.  This is the exact
analytic interface needed for cutoffs such as `x / log(x)^A`. -/
lemma primePowerReciprocalTail_tendsto_zero {y : ℕ → ℕ}
    (hy_le : ∀ᶠ x in atTop, y x ≤ x)
    (hy_top : Tendsto y atTop atTop)
    (hlog : Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
        Real.log (Real.log (y x : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ ↦ primePowerReciprocalTail x (y x)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_primePowerReciprocalUpTo_error_tendsto_zero
  have hby := hb.comp hy_top
  have hsum := hlog.add (hb.sub hby)
  have hsum0 : Tendsto
      (fun x : ℕ ↦
        Real.log (Real.log (x : ℝ)) - Real.log (Real.log (y x : ℝ)) +
          ((primePowerReciprocalUpTo x - (Real.log (Real.log (x : ℝ)) + b)) -
            (primePowerReciprocalUpTo (y x) -
              (Real.log (Real.log (y x : ℝ)) + b)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hsum
  apply hsum0.congr'
  filter_upwards [hy_le] with x hyx
  rw [primePowerReciprocalTail_eq_sub hyx]
  ring

/-- The three moving-cutoff facts used when specializing Martin's union bound. -/
theorem logPowerCutoff_spec (A : ℕ) :
    (∀ᶠ x : ℕ in atTop, logPowerCutoff A x ≤ x) ∧
      Tendsto (logPowerCutoff A) atTop atTop ∧
      Tendsto
        (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
          Real.log (Real.log (logPowerCutoff A x : ℝ)))
        atTop (𝓝 0) :=
  ⟨logPowerCutoff_eventually_le A, logPowerCutoff_tendsto_atTop A,
    logPowerCutoff_loglog_sub_tendsto_zero A⟩

/-- Reciprocal mass tends to zero in any family of terminal intervals whose
left endpoint remains a fixed positive proportion of the right endpoint. -/
lemma roughNumbersIn_reciprocalMass_tendsto_zero
    {L y : ℕ → ℕ} {C : ℝ}
    (hL : ∀ᶠ x : ℕ in atTop, 1 ≤ L x)
    (hratio : ∀ᶠ x : ℕ in atTop, (x : ℝ) / L x ≤ C)
    (hy_le : ∀ᶠ x : ℕ in atTop, y x ≤ x)
    (hy_top : Tendsto y atTop atTop)
    (hlog : Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
        Real.log (Real.log (y x : ℝ))) atTop (𝓝 0)) :
    Tendsto
      (fun x : ℕ ↦ reciprocalMass (roughNumbersIn (L x) x (y x)))
      atTop (𝓝 0) := by
  have htail := primePowerReciprocalTail_tendsto_zero hy_le hy_top hlog
  have hupper : Tendsto
      (fun x : ℕ ↦ C * primePowerReciprocalTail x (y x)) atTop (𝓝 0) := by
    simpa using htail.const_mul C
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun x ↦ reciprocalMass_nonneg _
  · filter_upwards [hL, hratio] with x hLx hrat
    calc
      reciprocalMass (roughNumbersIn (L x) x (y x)) ≤
          ((x : ℝ) / L x) * primePowerReciprocalTail x (y x) :=
        roughNumbersIn_reciprocalMass_le (L x) x (y x) hLx
      _ ≤ C * primePowerReciprocalTail x (y x) :=
        mul_le_mul_of_nonneg_right hrat (primePowerReciprocalTail_nonneg _ _)
  · exact hupper

/-- Concrete reciprocal-mass form for Martin's interval
`[ceil(alpha*x),x]` and logarithmic prime-power cutoff. -/
lemma roughNumbersIn_logPowerCutoff_reciprocalMass_tendsto_zero
    (A : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun x : ℕ ↦ reciprocalMass
        (roughNumbersIn (proportionalLeftEndpoint α x) x
          (logPowerCutoff A x)))
      atTop (𝓝 0) := by
  exact roughNumbersIn_reciprocalMass_tendsto_zero
    (proportionalLeftEndpoint_eventually_one_le hα)
    (proportionalLeftEndpoint_eventually_ratio_le_inv hα)
    (logPowerCutoff_eventually_le A)
    (logPowerCutoff_tendsto_atTop A)
    (logPowerCutoff_loglog_sub_tendsto_zero A)

/-! ## A quantitative logarithmic-cutoff estimate -/

/-! ## Square tails for the exact-correction stage -/

/-- The elementary telescoping majorant `1/n^2 <= 1/(n-1)-1/n`. -/
lemma inv_sq_le_inv_pred_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ 2)⁻¹ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpredR : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsub : (n : ℝ) - 1 ≠ 0 := by nlinarith
  have heq : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ =
      ((n : ℝ) * (n - 1 : ℕ))⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp [hnR.ne', hpredR.ne', hnsub]
    ring
  rw [heq]
  refine (inv_le_inv₀ (sq_pos_of_pos hnR) (mul_pos hnR hpredR)).2 ?_
  nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast (by omega : n - 1 ≤ n)]

/-- The finite integer square tail above `L` is at most `1/L`. -/
lemma sum_Icc_inv_sq_le_inv (L X : ℕ) (hL : 1 ≤ L) :
    (∑ n ∈ Icc (L + 1) X, ((n : ℝ) ^ 2)⁻¹) ≤ (L : ℝ)⁻¹ := by
  by_cases hLX : L < X
  · have hrewrite :
        (∑ n ∈ Icc (L + 1) X, ((n : ℝ) ^ 2)⁻¹) =
          ∑ i ∈ range (X - L), ((((L + i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hsets : Icc (L + 1) X = Ico (L + 1) (X + 1) := by
        ext n
        simp
      rw [hsets, Finset.sum_Ico_eq_sum_range]
      have hlen : X + 1 - (L + 1) = X - L := by omega
      rw [hlen]
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      omega
    rw [hrewrite]
    calc
      (∑ i ∈ range (X - L), ((((L + i + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤
          ∑ i ∈ range (X - L),
            (((L + i : ℕ) : ℝ)⁻¹ - ((L + i + 1 : ℕ) : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [Nat.add_assoc] using
          (inv_sq_le_inv_pred_sub_inv (n := L + i + 1) (by omega))
      _ = (L : ℝ)⁻¹ - (X : ℝ)⁻¹ := by
        change (range (X - L)).sum (fun i ↦
          (fun j : ℕ ↦ ((L + j : ℕ) : ℝ)⁻¹) i -
            (fun j : ℕ ↦ ((L + j : ℕ) : ℝ)⁻¹) (i + 1)) = _
        rw [Finset.sum_range_sub']
        simp [Nat.add_sub_of_le hLX.le]
      _ ≤ (L : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg X))
  · have hempty : Icc (L + 1) X = ∅ := by
      rw [Finset.Icc_eq_empty]
      omega
    simp [hempty, inv_nonneg.mpr (show (0 : ℝ) ≤ L by positivity)]

/-- Square reciprocal mass of prime powers in `(L,X]`. -/
def primePowerSquareTail (X L : ℕ) : ℝ :=
  ∑ q ∈ largePrimePowers X L, ((q : ℝ) ^ 2)⁻¹

/-- A logarithmically dilated intermediate cutoff. -/
def logDilate (L : ℕ) : ℕ :=
  L * ⌈Real.log (L : ℝ)⌉₊

/-- The small-prime/large-prime transition used by Martin's exact correction. -/
def naturalLogCutoff (y : ℕ) : ℕ :=
  ⌊Real.log (y : ℝ)⌋₊

lemma primePowerSquareTail_nonneg (X L : ℕ) :
    0 ≤ primePowerSquareTail X L := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)

/-- Split a square tail at an intermediate point `U`.  Below `U` one gains a
factor `1/L` against the Mertens tail; above `U` the full integer square tail
costs only `1/U`. -/
lemma primePowerSquareTail_le_split (X L U : ℕ) (hL : 1 ≤ L) (hU : 1 ≤ U) :
    primePowerSquareTail X L ≤
      (L : ℝ)⁻¹ * primePowerReciprocalTail U L + (U : ℝ)⁻¹ := by
  let S := largePrimePowers X L
  have hsplit :
      primePowerSquareTail X L =
        ∑ q ∈ S.filter (fun q ↦ q ≤ U), ((q : ℝ) ^ 2)⁻¹ +
          ∑ q ∈ S.filter (fun q ↦ U < q), ((q : ℝ) ^ 2)⁻¹ := by
    change (∑ q ∈ S, ((q : ℝ) ^ 2)⁻¹) = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun q ↦ q ≤ U)]
    simp only [not_le]
  rw [hsplit]
  apply add_le_add
  · calc
      (∑ q ∈ S.filter (fun q ↦ q ≤ U), ((q : ℝ) ^ 2)⁻¹) ≤
          ∑ q ∈ S.filter (fun q ↦ q ≤ U),
            (L : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        have hLq : L ≤ q := by
          rcases Finset.mem_filter.mp hq with ⟨hqS, -⟩
          exact (mem_largePrimePowers.mp hqS).1.le
        have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hL.trans hLq
        rw [show ((q : ℝ) ^ 2)⁻¹ = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ by
          rw [sq, mul_inv]]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ hqpos hLpos).2 (by exact_mod_cast hLq))
          (inv_nonneg.mpr hqpos.le)
      _ ≤ ∑ q ∈ largePrimePowers U L,
          (L : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqS, hqU⟩
          rw [mem_largePrimePowers] at hqS ⊢
          exact ⟨hqS.1, hqU, hqS.2.2⟩
        · intro q hq hqnot
          positivity
      _ = (L : ℝ)⁻¹ * primePowerReciprocalTail U L := by
        simp [primePowerReciprocalTail, Finset.mul_sum]
  · calc
      (∑ q ∈ S.filter (fun q ↦ U < q), ((q : ℝ) ^ 2)⁻¹) ≤
          ∑ q ∈ Icc (U + 1) X, ((q : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqS, hUq⟩
          rw [Finset.mem_Icc]
          exact ⟨hUq, (mem_largePrimePowers.mp hqS).2.1⟩
        · intro q hq hqnot
          positivity
      _ ≤ (U : ℝ)⁻¹ := by
        exact sum_Icc_inv_sq_le_inv U X hU

/-- Moving-endpoint form of the prime-power Mertens tail. -/
lemma primePowerReciprocalTail_between_tendsto_zero {L U : ℕ → ℕ}
    (hLU : ∀ᶠ n : ℕ in atTop, L n ≤ U n)
    (hLtop : Tendsto L atTop atTop)
    (hlog : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (U n : ℝ)) -
        Real.log (Real.log (L n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ primePowerReciprocalTail (U n) (L n)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_primePowerReciprocalUpTo_error_tendsto_zero
  have hUtop : Tendsto U atTop atTop := by
    exact tendsto_atTop_mono' atTop hLU hLtop
  have hbL := hb.comp hLtop
  have hbU := hb.comp hUtop
  have hsum := hlog.add (hbU.sub hbL)
  have hsum0 : Tendsto
      (fun n : ℕ ↦
        Real.log (Real.log (U n : ℝ)) - Real.log (Real.log (L n : ℝ)) +
          ((primePowerReciprocalUpTo (U n) -
              (Real.log (Real.log (U n : ℝ)) + b)) -
            (primePowerReciprocalUpTo (L n) -
              (Real.log (Real.log (L n : ℝ)) + b)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hsum
  apply hsum0.congr'
  filter_upwards [hLU] with n hle
  rw [primePowerReciprocalTail_eq_sub hle]
  ring

lemma logDilate_eventually_one_le :
    ∀ᶠ L : ℕ in atTop, 1 ≤ logDilate L := by
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  exact Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (Nat.one_le_iff_ne_zero.mp hL)
      (Nat.one_le_iff_ne_zero.mp (Nat.one_le_ceil_iff.mpr hlog)))

lemma eventually_le_logDilate :
    ∀ᶠ L : ℕ in atTop, L ≤ logDilate L := by
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hlog
  exact Nat.le_mul_of_pos_right L (Nat.ceil_pos.mpr hlog)

lemma logDilate_tendsto_atTop : Tendsto logDilate atTop atTop := by
  exact tendsto_atTop_mono' atTop eventually_le_logDilate tendsto_id

lemma ceil_log_ratio_tendsto_one :
    Tendsto
      (fun L : ℕ ↦ (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
  exact tendsto_nat_ceil_div_atTop.comp tendsto_log_coe_at_top

lemma log_ceil_log_div_log_tendsto_zero :
    Tendsto
      (fun L : ℕ ↦ Real.log (⌈Real.log (L : ℝ)⌉₊ : ℝ) /
        Real.log (L : ℝ)) atTop (𝓝 0) := by
  let ratio : ℕ → ℝ := fun L ↦
    (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ)
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    simpa [ratio] using ceil_log_ratio_tendsto_one
  have hlogratio : Tendsto (fun L ↦ Real.log (ratio L)) atTop (𝓝 0) := by
    have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hcont.comp hratio
  have hlogratioDiv : Tendsto
      (fun L ↦ Real.log (ratio L) / Real.log (L : ℝ)) atTop (𝓝 0) :=
    hlogratio.div_atTop tendsto_log_coe_at_top
  have hsum := hlogratioDiv.add loglog_div_log_tendsto_zero
  have hsum0 : Tendsto
      (fun L : ℕ ↦ Real.log (ratio L) / Real.log (L : ℝ) +
        Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      atTop (𝓝 0) := by simpa using hsum
  apply hsum0.congr'
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (Ioi_mem_nhds zero_lt_one)] with L hlog hrat
  have hceilpos : (0 : ℝ) < ⌈Real.log (L : ℝ)⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr hlog
  have heq : (⌈Real.log (L : ℝ)⌉₊ : ℝ) = ratio L * Real.log (L : ℝ) := by
    dsimp [ratio]
    exact (div_mul_cancel₀ _ hlog.ne').symm
  rw [heq, Real.log_mul hrat.ne' hlog.ne']
  ring

lemma log_logDilate_div_log_tendsto_one :
    Tendsto
      (fun L : ℕ ↦ Real.log (logDilate L : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
  have hmain : Tendsto
      (fun L : ℕ ↦ (1 : ℝ) +
        Real.log (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add log_ceil_log_div_log_tendsto_zero)
  apply hmain.congr'
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hceil : 0 < ⌈Real.log (L : ℝ)⌉₊ := Nat.ceil_pos.mpr hlog
  rw [logDilate, Nat.cast_mul,
    Real.log_mul hLR.ne' (by exact_mod_cast hceil.ne')]
  field_simp

lemma logDilate_loglog_sub_tendsto_zero :
    Tendsto
      (fun L : ℕ ↦ Real.log (Real.log (logDilate L : ℝ)) -
        Real.log (Real.log (L : ℝ))) atTop (𝓝 0) := by
  have hratio := log_logDilate_div_log_tendsto_one
  have hlogratio : Tendsto
      (fun L : ℕ ↦ Real.log
        (Real.log (logDilate L : ℝ) / Real.log (L : ℝ)))
      atTop (𝓝 0) := by
    have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hcont.comp hratio
  apply hlogratio.congr'
  have hlogDilateTop : Tendsto (fun L ↦ Real.log (logDilate L : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp logDilate_tendsto_atTop)
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hlogDilateTop.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hU
  rw [Real.log_div hU.ne' hL.ne']

lemma logDilate_ratio_tendsto_zero :
    Tendsto (fun L : ℕ ↦ (L : ℝ) / logDilate L) atTop (𝓝 0) := by
  have hceilTop : Tendsto (fun L : ℕ ↦ (⌈Real.log (L : ℝ)⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp tendsto_log_coe_at_top)
  have hinv := tendsto_inv_atTop_zero.comp hceilTop
  apply hinv.congr'
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hceil : (⌈Real.log (L : ℝ)⌉₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ceil_pos.mpr hlog).ne'
  simp only [logDilate, Nat.cast_mul]
  dsimp [Function.comp_def]
  field_simp [hLR, hceil]

lemma naturalLogCutoff_tendsto_atTop :
    Tendsto naturalLogCutoff atTop atTop := by
  exact tendsto_nat_floor_atTop.comp tendsto_log_coe_at_top

lemma primePowerSquareTail_scaled_tendsto_zero
    {X L U : ℕ → ℕ}
    (hLone : ∀ᶠ n : ℕ in atTop, 1 ≤ L n)
    (hUone : ∀ᶠ n : ℕ in atTop, 1 ≤ U n)
    (hLU : ∀ᶠ n : ℕ in atTop, L n ≤ U n)
    (hLtop : Tendsto L atTop atTop)
    (hlog : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (U n : ℝ)) -
        Real.log (Real.log (L n : ℝ))) atTop (𝓝 0))
    (hratio : Tendsto (fun n : ℕ ↦ (L n : ℝ) / U n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (L n : ℝ) * primePowerSquareTail (X n) (L n))
      atTop (𝓝 0) := by
  have hpp := primePowerReciprocalTail_between_tendsto_zero hLU hLtop hlog
  have hupper : Tendsto
      (fun n : ℕ ↦ primePowerReciprocalTail (U n) (L n) +
        (L n : ℝ) / U n) atTop (𝓝 0) := by
    simpa using hpp.add hratio
  apply squeeze_zero'
  · filter_upwards with n
    exact mul_nonneg (Nat.cast_nonneg _) (primePowerSquareTail_nonneg _ _)
  · filter_upwards [hLone, hUone] with n hLn hUn
    have hLpos : (0 : ℝ) < L n := by exact_mod_cast hLn
    calc
      (L n : ℝ) * primePowerSquareTail (X n) (L n) ≤
          (L n : ℝ) *
            ((L n : ℝ)⁻¹ * primePowerReciprocalTail (U n) (L n) +
              (U n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (primePowerSquareTail_le_split (X n) (L n) (U n) hLn hUn)
          (Nat.cast_nonneg _)
      _ = primePowerReciprocalTail (U n) (L n) + (L n : ℝ) / U n := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
        rfl
  · exact hupper

lemma naturalLogCutoff_ratio_tendsto_one :
    Tendsto
      (fun y : ℕ ↦ (naturalLogCutoff y : ℝ) / Real.log (y : ℝ))
      atTop (𝓝 1) := by
  exact tendsto_nat_floor_div_atTop.comp tendsto_log_coe_at_top

/-- Proposition 7 square-cost estimate in limit form.  Multiplying the finite
prime-power square tail above `floor(log y)` by `log y` still tends to zero. -/
theorem ten_mul_primePowerSquareTail_mul_log_tendsto_zero :
    Tendsto
      (fun y : ℕ ↦
        10 * primePowerSquareTail y (naturalLogCutoff y) * Real.log (y : ℝ))
      atTop (𝓝 0) := by
  let L := naturalLogCutoff
  let U : ℕ → ℕ := fun y ↦ logDilate (L y)
  have hLtop : Tendsto L atTop atTop := naturalLogCutoff_tendsto_atTop
  have hscaled : Tendsto
      (fun y : ℕ ↦ (L y : ℝ) * primePowerSquareTail y (L y))
      atTop (𝓝 0) := by
    apply primePowerSquareTail_scaled_tendsto_zero
    · exact hLtop.eventually (eventually_ge_atTop 1)
    · exact logDilate_eventually_one_le.filter_mono hLtop
    · exact eventually_le_logDilate.filter_mono hLtop
    · exact hLtop
    · exact logDilate_loglog_sub_tendsto_zero.comp hLtop
    · exact logDilate_ratio_tendsto_zero.comp hLtop
  have hreverse : Tendsto
      (fun y : ℕ ↦ Real.log (y : ℝ) / (L y : ℝ)) atTop (𝓝 1) := by
    have hinv := naturalLogCutoff_ratio_tendsto_one.inv₀ one_ne_zero
    have hinv1 : Tendsto
        (fun y : ℕ ↦ ((naturalLogCutoff y : ℝ) / Real.log (y : ℝ))⁻¹)
        atTop (𝓝 1) := by simpa using hinv
    apply hinv1.congr'
    filter_upwards
      [hLtop.eventually (eventually_ge_atTop 1),
        tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
        with y hLy hlog
    dsimp [L]
    field_simp
  have hprod := hreverse.mul hscaled
  have hprod0 : Tendsto
      (fun y : ℕ ↦ Real.log (y : ℝ) *
        primePowerSquareTail y (L y)) atTop (𝓝 0) := by
    have hprod' : Tendsto
        (fun y : ℕ ↦ Real.log (y : ℝ) / (L y : ℝ) *
          ((L y : ℝ) * primePowerSquareTail y (L y)))
        atTop (𝓝 0) := by simpa using hprod
    apply hprod'.congr'
    filter_upwards
      [hLtop.eventually (eventually_ge_atTop 1)] with y hLy
    have hLne : (L y : ℝ) ≠ 0 := by exact_mod_cast (by omega : L y ≠ 0)
    field_simp
  simpa [L, mul_assoc, mul_comm, mul_left_comm] using hprod0.const_mul 10

/-- Epsilon form consumed by the exact-correction recursion. -/
theorem eventually_ten_mul_primePowerSquareTail_lt_div_log
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in atTop,
      10 * primePowerSquareTail y (naturalLogCutoff y) <
        c / Real.log (y : ℝ) := by
  have hsmall := ten_mul_primePowerSquareTail_mul_log_tendsto_zero.eventually
    (Metric.ball_mem_nhds 0 hc)
  filter_upwards
    [hsmall,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with y hy hlog
  rw [_root_.dist_zero_right, Real.norm_eq_abs] at hy
  rw [lt_div_iff₀ hlog]
  exact (le_abs_self _).trans_lt hy

/-- The weighted square tail in the literal finite-sum form used by the recursion. -/
lemma ten_mul_primePowerSquareTail_eq_sum (X L : ℕ) :
    10 * primePowerSquareTail X L =
      ∑ q ∈ largePrimePowers X L, 10 / (q : ℝ) ^ 2 := by
  simp [primePowerSquareTail, Finset.mul_sum, div_eq_mul_inv]

/-- Direct finite-sum form of the Proposition 7 square-cost estimate. -/
theorem eventually_sum_ten_div_primePower_sq_lt_div_log
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in atTop,
      (∑ q ∈ largePrimePowers y (naturalLogCutoff y), 10 / (q : ℝ) ^ 2) <
        c / Real.log (y : ℝ) := by
  filter_upwards [eventually_ten_mul_primePowerSquareTail_lt_div_log hc] with y hy
  rw [← ten_mul_primePowerSquareTail_eq_sum]
  exact hy

end

end Erdos285.RoughCounts

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition7.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's Proposition 7: descent and cardinality bookkeeping

This file contains the part of Proposition 7 which is independent of the
congruence calculations in Lemmas 15 and 16.  An `EliminationStep` records the
output of either lemma.  Its new rational has a strictly smaller largest exact
prime-power part, and every denominator introduced at the step is tagged by
the part which was eliminated.  Strong induction then proves termination,
pairwise distinctness of all denominators, and the bound `2 * piStar y` on the
number of terms.

The final section proves the finite-set bookkeeping for Martin's telescoping
padding operation.  Replacing the largest denominator `n` by `m + 1` larger
denominators increases the cardinality by exactly `m`, preserves the reciprocal
sum, and gives an explicit square bound for every new denominator.
-/

namespace Erdos285.Proposition7

open _root_.Finset
noncomputable section

open PrimePowers

lemma initialLcm_mono {x y : ℕ} (hxy : x ≤ y) :
    initialLcm x ≤ initialLcm y := by
  have hdiv : initialLcm x ∣ initialLcm y := by
    apply Finset.lcm_dvd
    intro n hn
    exact Finset.dvd_lcm (s := Icc 1 y) (f := id)
      (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hxy⟩)
  have hpos : 0 < initialLcm y := Nat.pos_of_ne_zero (by simp [initialLcm])
  exact Nat.le_of_dvd hpos hdiv

/-! ## Strict growth of the prime-power counting function -/

/-- Passing a prime-power endpoint strictly increases `piStar`. -/
lemma piStar_lt_of_lt_of_isPrimePow {x q : ℕ} (hxq : x < q)
    (hq : IsPrimePow q) : piStar x < piStar q := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨primePowersUpTo_mono hxq.le, ?_⟩
  intro heq
  have hqmem : q ∈ primePowersUpTo q := mem_primePowersUpTo.mpr ⟨hq, le_rfl⟩
  have : q ∈ primePowersUpTo x := heq.symm ▸ hqmem
  exact (not_le_of_gt hxq) (mem_primePowersUpTo.mp this).2

lemma piStar_eq_succ_pred_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    piStar q = piStar (q - 1) + 1 := by
  have hqpos : 0 < q := hq.pos
  have hqnot : q ∉ primePowersUpTo (q - 1) := by
    intro hmem
    have hle := (mem_primePowersUpTo.mp hmem).2
    omega
  have heq : primePowersUpTo q = insert q (primePowersUpTo (q - 1)) := by
    ext t
    rw [mem_primePowersUpTo]
    simp only [Finset.mem_insert, mem_primePowersUpTo]
    constructor
    · rintro ⟨htpp, htq⟩
      by_cases ht : t = q
      · exact Or.inl ht
      · exact Or.inr ⟨htpp, by omega⟩
    · rintro (rfl | ⟨htpp, htq⟩)
      · exact ⟨hq, le_rfl⟩
      · exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩
  rw [piStar, piStar, heq, Finset.card_insert_of_notMem hqnot]

lemma piStar_eq_pred_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) :
    piStar q = piStar (q - 1) := by
  have heq : primePowersUpTo q = primePowersUpTo (q - 1) := by
    ext t
    rw [mem_primePowersUpTo, mem_primePowersUpTo]
    constructor
    · rintro ⟨htpp, htq⟩
      exact ⟨htpp, by
        by_cases ht : t = q
        · exact False.elim (hq (ht ▸ htpp))
        · have htpos := htpp.pos
          omega⟩
    · rintro ⟨htpp, htq⟩
      exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩
  change (primePowersUpTo q).card = (primePowersUpTo (q - 1)).card
  exact congrArg Finset.card heq

/-! ## A generic Lemma 15/16 step -/

/--
The common output needed from Martin's Lemmas 15 and 16 at a rational `r`.

The concrete lemmas additionally provide interval and exponential estimates.
Those estimates imply `le_bound`; the recursion itself needs only the fields
below.  `tagged` is what makes denominators introduced at different stages
automatically distinct.
-/
structure EliminationStep (B : ℕ) (r : ℚ) (U : Finset ℕ) : Prop where
  card_le_two : U.card ≤ 2
  zero_not_mem : 0 ∉ U
  le_bound : ∀ n ∈ U, n ≤ B
  tagged : ∀ n ∈ U,
    largestPrimePowerPart n = largestPrimePowerPart r.den
  descends :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den <
      largestPrimePowerPart r.den

/-- A Lemma 16 step together with its exact share of the telescoping
reciprocal budget. -/
structure SmallEliminationStep (B : ℕ) (r : ℚ) (U : Finset ℕ) : Prop
    extends EliminationStep B r U where
  card_le_one : U.card ≤ 1
  rec_sum_le_cost : UnitFractions.rec_sum U ≤
    LcmTelescope.primePowerCost (largestPrimePowerPart r.den)

theorem exists_smallEliminationStep_of_lemma16
    (B lo : ℕ) (hL : initialLcm lo ≤ B)
    (r : ℚ) (hden : r.den ≠ 1)
    (hrlo : largestPrimePowerPart r.den ≤ lo) :
    ∃ U : Finset ℕ, SmallEliminationStep B r U := by
  have hden2 : 2 ≤ r.den := by
    have := r.den_pos
    omega
  let q := largestPrimePowerPart r.den
  have hqpp : IsPrimePow q := (largestPrimePowerPart_spec hden2).1
  obtain ⟨p, e, hp, he, hqpow⟩ := (isPrimePow_nat_iff q).mp hqpp
  obtain ⟨a, n, haPos, haLe, hpa, haL, hnEq, hnLower, hqN, hqNpart,
      hnSmooth, hnLargest, hdesc⟩ :=
    Lemma16.smallPrimePower_elimination (p := p) (e := e) (q := q)
      r hp he hqpow.symm rfl
  have hLpos : 0 < initialLcm q :=
    Nat.pos_of_ne_zero (by simp [initialLcm])
  have hnPos : 0 < n := by
    rw [hnEq]
    exact Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos
  have hnLeLq : n ≤ initialLcm q := by
    rw [hnEq]
    exact Nat.div_le_self _ _
  have hnB : n ≤ B :=
    hnLeLq.trans ((initialLcm_mono hrlo).trans hL)
  have hunitEq : (1 : ℚ) / n = (a : ℚ) / initialLcm q := by
    rw [hnEq, Nat.cast_div_charZero haL]
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLQ : (initialLcm q : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hLpos.ne'
    field_simp [haQ, hLQ]
  have hcost : (1 : ℚ) / n ≤ LcmTelescope.primePowerCost q := by
    have hmin : q.minFac = p := by
      rw [← hqpow, hp.pow_minFac he.ne']
    rw [hunitEq, LcmTelescope.primePowerCost, hmin]
    exact (div_le_div_iff_of_pos_right (by exact_mod_cast hLpos)).2
      (by exact_mod_cast haLe)
  refine ⟨{n}, ?_⟩
  refine
    { toEliminationStep :=
        { card_le_two := by simp
          zero_not_mem := by simpa using hnPos.ne
          le_bound := by
            intro m hm
            simp only [Finset.mem_singleton] at hm
            subst m
            exact hnB
          tagged := by
            intro m hm
            simp only [Finset.mem_singleton] at hm
            subst m
            exact hnLargest
          descends := by simpa [UnitFractions.rec_sum] using hdesc }
      card_le_one := by simp
      rec_sum_le_cost := by simpa [UnitFractions.rec_sum, q] using hcost }

/-- The Lemma 16 descent with the reciprocal cost retained.  Since Lemma 16
adds one denominator at each visited prime power, its cost is bounded by the
exact LCM telescope below the initial largest part. -/
structure SmallEliminationResult (B : ℕ) (r : ℚ) (E : Finset ℕ) : Prop where
  zero_not_mem : 0 ∉ E
  le_bound : ∀ n ∈ E, n ≤ B
  card_le : E.card ≤ piStar (largestPrimePowerPart r.den)
  tag_le : ∀ n ∈ E,
    largestPrimePowerPart n ≤ largestPrimePowerPart r.den
  residual_isInt : ∃ z : ℤ, r - UnitFractions.rec_sum E = z
  rec_sum_le_cost : UnitFractions.rec_sum E ≤
    LcmTelescope.smallPrimePowerCost (largestPrimePowerPart r.den)

/-- Complete current-factor Lemma 16 descent, including Martin's telescoping
budget. -/
theorem exists_smallEliminationResult_of_lemma16
    (B lo : ℕ) (hL : initialLcm lo ≤ B)
    (r : ℚ) (hrlo : largestPrimePowerPart r.den ≤ lo) :
    ∃ E : Finset ℕ, SmallEliminationResult B r E := by
  suffices hmain : ∀ q : ℕ, ∀ s : ℚ,
      largestPrimePowerPart s.den = q → q ≤ lo →
        ∃ E : Finset ℕ, SmallEliminationResult B s E by
    exact hmain (largestPrimePowerPart r.den) r rfl hrlo
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro s hqeq hqlo
      by_cases hden : s.den = 1
      · refine ⟨∅, ?_⟩
        refine
          { zero_not_mem := by simp
            le_bound := by simp
            card_le := by simp
            tag_le := by simp
            residual_isInt := ?_
            rec_sum_le_cost := ?_ }
        · simpa using isInt_of_primePowerParts_empty
            ((den_eq_one_iff_primePowerParts_empty s).mp hden)
        · simp only [UnitFractions.rec_sum, Finset.sum_empty]
          rw [LcmTelescope.smallPrimePowerCost]
          exact Finset.sum_nonneg fun t _ ↦
            LcmTelescope.primePowerCost_nonneg t
      · obtain ⟨U, hU⟩ :=
          exists_smallEliminationStep_of_lemma16 B lo hL s hden
            (hqeq.trans_le hqlo)
        let s' : ℚ := s - UnitFractions.rec_sum U
        have hdesc : largestPrimePowerPart s'.den < q := by
          simpa [s', hqeq] using hU.descends
        obtain ⟨E, hE⟩ := ih (largestPrimePowerPart s'.den) hdesc s' rfl
          (hdesc.le.trans hqlo)
        have hden2 : 2 ≤ s.den := by
          have := s.den_pos
          omega
        have hqpp : IsPrimePow q := by
          rw [← hqeq]
          exact (largestPrimePowerPart_spec hden2).1
        have hpi : piStar (largestPrimePowerPart s'.den) < piStar q :=
          piStar_lt_of_lt_of_isPrimePow hdesc hqpp
        have hdisjoint : Disjoint U E := by
          rw [Finset.disjoint_left]
          intro n hnU hnE
          have htagU : largestPrimePowerPart n = q := by
            simpa [hqeq] using hU.tagged n hnU
          have htagE := hE.tag_le n hnE
          omega
        refine ⟨U ∪ E, ?_⟩
        refine
          { zero_not_mem := ?_
            le_bound := ?_
            card_le := ?_
            tag_le := ?_
            residual_isInt := ?_
            rec_sum_le_cost := ?_ }
        · simpa only [Finset.mem_union, not_or] using
            ⟨hU.zero_not_mem, hE.zero_not_mem⟩
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnE
          · exact hU.le_bound n hnU
          · exact hE.le_bound n hnE
        · rw [Finset.card_union_of_disjoint hdisjoint]
          calc
            U.card + E.card ≤ 1 + piStar (largestPrimePowerPart s'.den) :=
              Nat.add_le_add hU.card_le_one hE.card_le
            _ ≤ piStar q := by omega
            _ = piStar (largestPrimePowerPart s.den) := by rw [hqeq]
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnE
          · rw [hU.tagged n hnU, hqeq]
          · exact (hE.tag_le n hnE).trans hdesc.le |>.trans_eq hqeq.symm
        · obtain ⟨z, hz⟩ := hE.residual_isInt
          refine ⟨z, ?_⟩
          rw [UnitFractions.rec_sum_disjoint hdisjoint]
          dsimp [s'] at hz
          linarith
        · rw [UnitFractions.rec_sum_disjoint hdisjoint]
          calc
            UnitFractions.rec_sum U + UnitFractions.rec_sum E ≤
                LcmTelescope.primePowerCost q +
                  LcmTelescope.smallPrimePowerCost
                    (largestPrimePowerPart s'.den) := by
              exact add_le_add (by simpa [hqeq] using hU.rec_sum_le_cost)
                hE.rec_sum_le_cost
            _ ≤ LcmTelescope.smallPrimePowerCost q :=
              LcmTelescope.primePowerCost_add_smallPrimePowerCost_of_lt
                hdesc hqpp
            _ = LcmTelescope.smallPrimePowerCost
                (largestPrimePowerPart s.den) := by rw [hqeq]

/-- A rational integer of absolute value less than one is zero. -/
lemma eq_zero_of_isInt_of_abs_lt_one {r : ℚ} (hint : ∃ z : ℤ, r = z)
    (hr : |r| < 1) : r = 0 := by
  obtain ⟨z, rfl⟩ := hint
  have hz : |z| < 1 := by exact_mod_cast hr
  have hznonneg : 0 ≤ |z| := abs_nonneg z
  have habs : |z| = 0 := by omega
  simp only [abs_eq_zero] at habs
  simp [habs]

/-! ## Scheduling Lemma 15 through all large prime powers -/

/-- The output of Lemma 15 when it is run at a scheduled prime power `q`.
Unlike `EliminationStep`, the scheduled `q` need not currently occur in the
reduced denominator. -/
structure ScheduledStep (r : ℚ) (q : ℕ) (U : Finset ℕ) : Prop where
  card_le_two : U.card ≤ 2
  card_eq_two_of_odd : Odd q → U.card = 2
  zero_not_mem : 0 ∉ U
  tagged : ∀ n ∈ U, largestPrimePowerPart n = q
  lower : ∀ n ∈ U, q ^ 2 ≤ 5 * n
  upper : ∀ n ∈ U, n ≤ q ^ 2
  descends :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q

/-- The total reciprocal majorant charged to the prime-power stages in
`(lo,q]`.  Each Lemma 15 stage costs at most `10/t^2`. -/
def largeSquareCost (lo q : ℕ) : ℝ :=
  ∑ t ∈ RoughCounts.largePrimePowers q lo, 10 / (t : ℝ) ^ 2

lemma largePrimePowers_succ_of_isPrimePow {lo q : ℕ} (hloq : lo < q)
    (hq : IsPrimePow q) :
    RoughCounts.largePrimePowers q lo =
      insert q (RoughCounts.largePrimePowers (q - 1) lo) := by
  ext t
  simp only [RoughCounts.largePrimePowers, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    by_cases htq : t = q
    · exact Or.inl htq
    · exact Or.inr ⟨⟨hlt, by omega⟩, htpp⟩
  · rintro (rfl | ⟨⟨hlt, htle⟩, htpp⟩)
    · exact ⟨⟨by omega, le_rfl⟩, hq⟩
    · exact ⟨⟨hlt, htle.trans (Nat.sub_le q 1)⟩, htpp⟩

lemma largePrimePowers_pred_of_not_isPrimePow {lo q : ℕ}
    (hq : ¬ IsPrimePow q) :
    RoughCounts.largePrimePowers q lo =
      RoughCounts.largePrimePowers (q - 1) lo := by
  ext t
  simp only [RoughCounts.largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    exact ⟨⟨hlt, by
      by_cases htq : t = q
      · exact False.elim (hq (htq ▸ htpp))
      · omega⟩, htpp⟩
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    exact ⟨⟨hlt, htle.trans (Nat.sub_le q 1)⟩, htpp⟩

lemma largeSquareCost_succ_of_isPrimePow {lo q : ℕ} (hloq : lo < q)
    (hq : IsPrimePow q) :
    largeSquareCost lo q = largeSquareCost lo (q - 1) + 10 / (q : ℝ) ^ 2 := by
  rw [largeSquareCost, largeSquareCost,
    largePrimePowers_succ_of_isPrimePow hloq hq]
  have hnot : q ∉ RoughCounts.largePrimePowers (q - 1) lo := by
    rw [RoughCounts.largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_insert hnot]
  ring

lemma largeSquareCost_pred_of_not_isPrimePow {lo q : ℕ}
    (hq : ¬ IsPrimePow q) :
    largeSquareCost lo q = largeSquareCost lo (q - 1) := by
  simp only [largeSquareCost,
    largePrimePowers_pred_of_not_isPrimePow hq]

lemma ScheduledStep.rec_sum_le_cost {r : ℚ} {q : ℕ} {U : Finset ℕ}
    (hq : IsPrimePow q) (h : ScheduledStep r q U) :
    (UnitFractions.rec_sum U : ℝ) ≤ 10 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hterm : ∀ n ∈ U, (1 : ℝ) / n ≤ 5 / (q : ℝ) ^ 2 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (Nat.pos_of_ne_zero (fun hn0 ↦ h.zero_not_mem (hn0 ▸ hn)))
    rw [div_le_div_iff₀ hnpos (sq_pos_of_pos hqpos)]
    norm_num
    exact_mod_cast h.lower n hn
  rw [UnitFractions.rec_sum]
  push_cast
  calc
    (∑ n ∈ U, (1 : ℝ) / n) ≤ U.card * (5 / (q : ℝ) ^ 2) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul U (fun n ↦ (1 : ℝ) / n)
        (5 / (q : ℝ) ^ 2) hterm
    _ ≤ 2 * (5 / (q : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_le_two)
        (div_nonneg (by positivity) (sq_nonneg _))
    _ = 10 / (q : ℝ) ^ 2 := by ring

/-- The concrete scheduled step supplied by Martin's Lemma 15. -/
theorem exists_scheduledStep_of_lemma15
    (q : ℕ) (hqpp : IsPrimePow q) (hq4 : 4 ≤ q)
    (r : ℚ) (hr : largestPrimePowerPart r.den ≤ q) :
    ∃ U : Finset ℕ, ScheduledStep r q U := by
  obtain ⟨U, hinterval, hodd, heven, htag, hdesc⟩ :=
    MartinCorrection.exists_elimination_set q hqpp hq4 r hr
  have hcard : U.card ≤ 2 := by
    rcases Nat.even_or_odd q with hqeven | hqodd
    · exact (heven hqeven).trans (by omega)
    · rw [hodd hqodd]
  have hzero : 0 ∉ U := by
    intro h0
    have hlower := (hinterval 0 h0).1
    have hqpos := hqpp.pos
    norm_num at hlower
    omega
  exact ⟨U,
    { card_le_two := hcard
      card_eq_two_of_odd := hodd
      zero_not_mem := hzero
      tagged := htag
      lower := fun n hn ↦ (hinterval n hn).1
      upper := fun n hn ↦ (hinterval n hn).2
      descends := hdesc }⟩

/-- The result of processing every prime power in `(lo,q]`, in decreasing
order. -/
structure ScheduledResult (lo q : ℕ) (r : ℚ)
    (E : Finset ℕ) (s : ℚ) : Prop where
  zero_not_mem : 0 ∉ E
  card_le : E.card ≤ 2 * (piStar q - piStar lo)
  tag_range : ∀ n ∈ E,
    lo < largestPrimePowerPart n ∧ largestPrimePowerPart n ≤ q
  denominator_range : ∀ n ∈ E,
    largestPrimePowerPart n ^ 2 ≤ 5 * n ∧
      n ≤ largestPrimePowerPart n ^ 2
  residual_eq : s = r - UnitFractions.rec_sum E
  residual_smooth : largestPrimePowerPart s.den ≤ lo
  rec_sum_le_cost : (UnitFractions.rec_sum E : ℝ) ≤ largeSquareCost lo q
  odd_stage : ∀ t, lo < t → t ≤ q → IsPrimePow t → Odd t →
    ∃ U ⊆ E, U.card = 2 ∧
      ∀ n ∈ U, largestPrimePowerPart n = t

/--
Run Lemma 15 at every large prime power, including prime powers which do not
occur in the current reduced denominator.  This is the source-faithful
schedule responsible for the eventual near-exact term count.
-/
theorem exists_scheduledResult
    (lo : ℕ) (hlo : 1 ≤ lo)
    (step : ∀ q : ℕ, ∀ r : ℚ, lo < q → IsPrimePow q →
      largestPrimePowerPart r.den ≤ q →
        ∃ U : Finset ℕ, ScheduledStep r q U)
    (q : ℕ) (r : ℚ) (hrq : largestPrimePowerPart r.den ≤ q) :
    ∃ E : Finset ℕ, ∃ s : ℚ, ScheduledResult lo q r E s := by
  induction q using Nat.strong_induction_on generalizing r with
  | h q ih =>
      by_cases hqlo : q ≤ lo
      · refine ⟨∅, r, ?_⟩
        refine
          { zero_not_mem := by simp
            card_le := by
              simp only [Finset.card_empty, zero_le]
            tag_range := by simp
            denominator_range := by simp
            residual_eq := by simp
            residual_smooth := hrq.trans hqlo
            rec_sum_le_cost := by
              simp only [UnitFractions.rec_sum, Finset.sum_empty, Rat.cast_zero]
              exact Finset.sum_nonneg fun _ _ ↦
                div_nonneg (by positivity) (sq_nonneg _)
            odd_stage := ?_ }
        intro t hlot htq
        omega
      · have hloq : lo < q := Nat.lt_of_not_ge hqlo
        by_cases hqpp : IsPrimePow q
        · obtain ⟨U, hU⟩ := step q r hloq hqpp hrq
          let r' : ℚ := r - UnitFractions.rec_sum U
          have hdesc : largestPrimePowerPart r'.den < q := by
            simpa [r'] using hU.descends
          obtain ⟨E, s, hE⟩ := ih (q - 1) (by omega) r' (by omega)
          have hdisjoint : Disjoint U E := by
            rw [Finset.disjoint_left]
            intro n hnU hnE
            have htagU := hU.tagged n hnU
            have htagE := (hE.tag_range n hnE).2
            omega
          refine ⟨U ∪ E, s, ?_⟩
          refine
            { zero_not_mem := ?_
              card_le := ?_
              tag_range := ?_
              denominator_range := ?_
              residual_eq := ?_
              residual_smooth := hE.residual_smooth
              rec_sum_le_cost := ?_
              odd_stage := ?_ }
          · simpa only [Finset.mem_union, not_or] using
              ⟨hU.zero_not_mem, hE.zero_not_mem⟩
          · rw [Finset.card_union_of_disjoint hdisjoint]
            calc
              U.card + E.card ≤ 2 + 2 * (piStar (q - 1) - piStar lo) :=
                Nat.add_le_add hU.card_le_two hE.card_le
              _ = 2 * (piStar q - piStar lo) := by
                have hloPred : lo ≤ q - 1 := by omega
                have hpiLo : piStar lo ≤ piStar (q - 1) := piStar_mono hloPred
                rw [piStar_eq_succ_pred_of_isPrimePow hqpp]
                omega
          · intro n hn
            rcases Finset.mem_union.mp hn with hnU | hnE
            · rw [hU.tagged n hnU]
              exact ⟨hloq, le_rfl⟩
            · have hnrange := hE.tag_range n hnE
              exact ⟨hnrange.1, hnrange.2.trans (Nat.sub_le q 1)⟩
          · intro n hn
            rcases Finset.mem_union.mp hn with hnU | hnE
            · rw [hU.tagged n hnU]
              exact ⟨hU.lower n hnU, hU.upper n hnU⟩
            · exact hE.denominator_range n hnE
          · rw [hE.residual_eq, UnitFractions.rec_sum_disjoint hdisjoint]
            dsimp [r']
            ring
          · rw [UnitFractions.rec_sum_disjoint hdisjoint, Rat.cast_add,
              largeSquareCost_succ_of_isPrimePow hloq hqpp]
            nlinarith [hU.rec_sum_le_cost hqpp, hE.rec_sum_le_cost]
          · intro t hlot htq htpp htodd
            rcases lt_or_eq_of_le htq with htlt | rfl
            · obtain ⟨V, hVE, hVcard, hVtag⟩ :=
                hE.odd_stage t hlot (by omega) htpp htodd
              exact ⟨V, hVE.trans subset_union_right, hVcard, hVtag⟩
            · exact ⟨U, subset_union_left, hU.card_eq_two_of_odd htodd, hU.tagged⟩
        · have hnext : largestPrimePowerPart r.den ≤ q - 1 := by
            by_contra hnot
            have heq : largestPrimePowerPart r.den = q := by omega
            have hden2 : 2 ≤ r.den := by
              have hpartle := largestPrimePowerPart_le (n := r.den)
              omega
            exact hqpp (heq ▸ (largestPrimePowerPart_spec hden2).1)
          obtain ⟨E, s, hE⟩ := ih (q - 1) (by omega) r hnext
          refine ⟨E, s, ?_⟩
          refine
            { zero_not_mem := hE.zero_not_mem
              card_le := ?_
              tag_range := ?_
              denominator_range := hE.denominator_range
              residual_eq := hE.residual_eq
              residual_smooth := hE.residual_smooth
              rec_sum_le_cost := by
                simpa [largeSquareCost_pred_of_not_isPrimePow hqpp] using
                  hE.rec_sum_le_cost
              odd_stage := ?_ }
          · simpa [piStar_eq_pred_of_not_isPrimePow hqpp] using hE.card_le
          · intro n hn
            have hnrange := hE.tag_range n hn
            exact ⟨hnrange.1, hnrange.2.trans (Nat.sub_le q 1)⟩
          · intro t hlot htq htpp htodd
            have htlt : t < q := lt_of_le_of_ne htq (fun heq ↦ hqpp (heq ▸ htpp))
            exact hE.odd_stage t hlot (by omega) htpp htodd

/-! ## Mixed Lemma 15 / Lemma 16 recursion -/

/-- The complete preliminary correction before the final cardinality padding
step. -/
structure PreliminaryResult (B lo y : ℕ) (r : ℚ) (E : Finset ℕ) : Prop where
  zero_not_mem : 0 ∉ E
  le_bound : ∀ n ∈ E, n ≤ B
  card_le : E.card ≤ 2 * piStar y
  tag_le : ∀ n ∈ E, largestPrimePowerPart n ≤ y
  residual_isInt : ∃ z : ℤ, r - UnitFractions.rec_sum E = z
  odd_large_stage : ∀ t, lo < t → t ≤ y → IsPrimePow t → Odd t →
    ∃ U ⊆ E, U.card = 2 ∧
      (∀ n ∈ U, largestPrimePowerPart n = t) ∧
      ∀ n ∈ U, t ^ 2 ≤ 5 * n

lemma PreliminaryResult.residual_eq_zero {B lo y : ℕ} {r : ℚ}
    {E : Finset ℕ} (h : PreliminaryResult B lo y r E)
    (hsmall : |r - UnitFractions.rec_sum E| < 1) :
    r - UnitFractions.rec_sum E = 0 :=
  eq_zero_of_isInt_of_abs_lt_one h.residual_isInt hsmall

/-- A preliminary correction carrying the quantitative estimate needed to
show that its terminal integer is zero. -/
structure BudgetedPreliminaryResult (lo y : ℕ) (r : ℚ)
    (E : Finset ℕ) : Prop extends PreliminaryResult (y ^ 2) lo y r E where
  rec_sum_lt : (UnitFractions.rec_sum E : ℝ) < 1 + largeSquareCost lo y

/-- Lemmas 15 and 16, combined with the exact small-prime-power telescope. -/
theorem exists_budgetedPreliminaryResult_of_lemmas
    (lo y : ℕ) (hlo : 3 ≤ lo) (hloy : lo ≤ y)
    (hL : initialLcm lo ≤ y ^ 2)
    (r : ℚ) (hry : largestPrimePowerPart r.den ≤ y) :
    ∃ E : Finset ℕ, BudgetedPreliminaryResult lo y r E := by
  obtain ⟨A, s, hA⟩ := exists_scheduledResult lo (by omega)
    (fun q t hloq hqpp ht ↦
      exists_scheduledStep_of_lemma15 q hqpp (by omega) t ht)
    y r hry
  obtain ⟨C, hC⟩ :=
    exists_smallEliminationResult_of_lemma16 (y ^ 2) lo hL s
      hA.residual_smooth
  have hdisjoint : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro n hnA hnC
    have hnAlo := (hA.tag_range n hnA).1
    have hnCle := (hC.tag_le n hnC).trans hA.residual_smooth
    omega
  refine ⟨A ∪ C, ?_⟩
  refine
    { toPreliminaryResult :=
        { zero_not_mem := by
            simpa only [Finset.mem_union, not_or] using
              ⟨hA.zero_not_mem, hC.zero_not_mem⟩
          le_bound := ?_
          card_le := ?_
          tag_le := ?_
          residual_isInt := ?_
          odd_large_stage := ?_ }
      rec_sum_lt := ?_ }
  · intro n hn
    rcases Finset.mem_union.mp hn with hnA | hnC
    · exact (hA.denominator_range n hnA).2.trans
        (Nat.pow_le_pow_left (hA.tag_range n hnA).2 2)
    · exact hC.le_bound n hnC
  · rw [Finset.card_union_of_disjoint hdisjoint]
    calc
      A.card + C.card ≤
          2 * (piStar y - piStar lo) +
            piStar (largestPrimePowerPart s.den) :=
        Nat.add_le_add hA.card_le hC.card_le
      _ ≤ 2 * (piStar y - piStar lo) + piStar lo := by
        exact Nat.add_le_add_left (piStar_mono hA.residual_smooth) _
      _ ≤ 2 * (piStar y - piStar lo) + 2 * piStar lo := by omega
      _ = 2 * piStar y := by
        have hpile : piStar lo ≤ piStar y := piStar_mono hloy
        omega
  · intro n hn
    rcases Finset.mem_union.mp hn with hnA | hnC
    · exact (hA.tag_range n hnA).2
    · exact (hC.tag_le n hnC).trans hA.residual_smooth |>.trans hloy
  · obtain ⟨z, hz⟩ := hC.residual_isInt
    refine ⟨z, ?_⟩
    rw [UnitFractions.rec_sum_disjoint hdisjoint]
    linarith [hA.residual_eq]
  · intro t hlot hty htpp htodd
    obtain ⟨U, hUA, hUcard, hUtag⟩ :=
      hA.odd_stage t hlot hty htpp htodd
    refine ⟨U, hUA.trans subset_union_left, hUcard, hUtag, ?_⟩
    intro n hn
    have hden := hA.denominator_range n (hUA hn)
    simpa [hUtag n hn] using hden.1
  · have hCltQ : UnitFractions.rec_sum C < 1 :=
      hC.rec_sum_le_cost.trans_lt
        (LcmTelescope.smallPrimePowerCost_lt_one _)
    have hClt : (UnitFractions.rec_sum C : ℝ) < 1 := by
      exact_mod_cast hCltQ
    rw [UnitFractions.rec_sum_disjoint hdisjoint, Rat.cast_add]
    linarith [hA.rec_sum_le_cost]

/-! ## Telescoping padding -/

/-- The denominators in the telescoping replacement of `1/n`. -/
def paddingTerms (n m : ℕ) : Finset ℕ :=
  {n + m} ∪ (Finset.range m).image (fun j ↦ (n + j) * (n + j + 1))

lemma paddingProduct_strictMono (n : ℕ) (hn : 0 < n) :
    StrictMono (fun j : ℕ ↦ (n + j) * (n + j + 1)) := by
  intro a b hab
  nlinarith [Nat.add_pos_left hn a, Nat.add_pos_left hn b]

lemma paddingTerms_product_gt {n m j : ℕ} (hn : 0 < n) (_hj : j < m) :
    n < (n + j) * (n + j + 1) := by
  nlinarith [Nat.add_pos_left hn j]

lemma paddingTerms_product_le {n m j : ℕ} (hj : j < m) :
    (n + j) * (n + j + 1) ≤ (n + m) ^ 2 := by
  have h1 : n + j + 1 ≤ n + m := by omega
  have h2 : n + j ≤ n + m := by omega
  nlinarith

/-- The telescoping replacement has exactly `m + 1` distinct denominators.
The condition `m < n` prevents the linear denominator `n+m` from colliding
with a quadratic denominator. -/
lemma card_paddingTerms (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    (paddingTerms n m).card = m + 1 := by
  have hinj : Set.InjOn (fun j : ℕ ↦ (n + j) * (n + j + 1)) (Finset.range m) :=
    (paddingProduct_strictMono n hn).injective.injOn
  have hcardImage : ((Finset.range m).image
      (fun j ↦ (n + j) * (n + j + 1))).card = m := by
    rw [Finset.card_image_iff.mpr hinj]
    simp
  have hnotmem : n + m ∉ (Finset.range m).image
      (fun j ↦ (n + j) * (n + j + 1)) := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    have hjm : j < m := Finset.mem_range.mp hj
    have hquad : 2 * n ≤ (n + j) * (n + j + 1) := by
      nlinarith [Nat.add_pos_left hn j]
    have hlin : n + m < 2 * n := by omega
    omega
  rw [paddingTerms, Finset.card_union_of_disjoint]
  · simp [hcardImage, Nat.add_comm]
  · simpa [Finset.disjoint_left] using hnotmem

lemma zero_not_mem_paddingTerms {n m : ℕ} (hn : 0 < n) :
    0 ∉ paddingTerms n m := by
  rw [paddingTerms, Finset.mem_union, not_or]
  refine ⟨?_, ?_⟩
  · intro h
    simp only [Finset.mem_singleton] at h
    omega
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro j hj
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.add_pos_left hn j) (by omega))

lemma mem_paddingTerms_le_square {n m a : ℕ} (ha : a ∈ paddingTerms n m) :
    a ≤ (n + m) ^ 2 := by
  rcases Finset.mem_union.mp ha with ha | ha
  · simp only [Finset.mem_singleton] at ha
    subst a
    nlinarith
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact paddingTerms_product_le (Finset.mem_range.mp hj)

lemma paddingTerms_above {n m a : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ha : a ∈ paddingTerms n m) : n < a := by
  rcases Finset.mem_union.mp ha with ha | ha
  · have heq : a = n + m := Finset.mem_singleton.mp ha
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact paddingTerms_product_gt hn (Finset.mem_range.mp hj)

/-- The reciprocal sum of all padding terms is exactly the original unit
fraction. -/
lemma rec_sum_paddingTerms (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    UnitFractions.rec_sum (paddingTerms n m) = (1 : ℚ) / n := by
  have hdisj : Disjoint ({n + m} : Finset ℕ)
      ((Finset.range m).image (fun j ↦ (n + j) * (n + j + 1))) := by
    rw [Finset.disjoint_left]
    intro a ha haImage
    simp only [Finset.mem_singleton] at ha
    subst a
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp haImage
    have hjm : j < m := Finset.mem_range.mp hj
    have hquad : 2 * n ≤ (n + j) * (n + j + 1) := by
      nlinarith [Nat.add_pos_left hn j]
    have hlin : n + m < 2 * n := by omega
    omega
  rw [paddingTerms, UnitFractions.rec_sum_disjoint hdisj]
  simp only [UnitFractions.rec_sum, Finset.sum_singleton]
  have himage :
      ∑ a ∈ (Finset.range m).image (fun j ↦ (n + j) * (n + j + 1)),
          (1 : ℚ) / a =
        ∑ j ∈ Finset.range m, (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact (paddingProduct_strictMono n hn).injective hab
  rw [himage]
  exact (ExactCorrection.unitFraction_telescoping n m hn).symm

/-- Replace the largest member of `A` by the telescoping padding set. -/
def padAt (A : Finset ℕ) (n m : ℕ) : Finset ℕ :=
  A.erase n ∪ paddingTerms n m

/--
Source-faithful exact-cardinality padding interface.

If `n` is the largest denominator of a nonempty positive finite set and the
required deficit `m` is smaller than `n`, then `padAt A n m` has exactly
`A.card + m` members, has the same reciprocal sum, remains positive, and all
its denominators are at most `(n+m)^2`.
-/
theorem padAt_spec {A : Finset ℕ} {n m : ℕ}
    (hnA : n ∈ A) (hnmax : ∀ a ∈ A, a ≤ n)
    (hzero : 0 ∉ A) (hm : m < n) :
    (padAt A n m).card = A.card + m ∧
      UnitFractions.rec_sum (padAt A n m) = UnitFractions.rec_sum A ∧
      0 ∉ padAt A n m ∧
      ∀ a ∈ padAt A n m, a ≤ (n + m) ^ 2 := by
  have hn : 0 < n := by
    have : n ≠ 0 := by
      intro hn0
      exact hzero (hn0 ▸ hnA)
    omega
  have hdisj : Disjoint (A.erase n) (paddingTerms n m) := by
    rw [Finset.disjoint_left]
    intro a haA haP
    have han : a ≤ n := hnmax a (Finset.mem_of_mem_erase haA)
    rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hmpos
    · subst m
      simp [paddingTerms] at haP
      subst a
      simp at haA
    · exact (not_lt_of_ge han) (paddingTerms_above hn hmpos haP)
  have hcardErase : (A.erase n).card = A.card - 1 := by
    rw [Finset.card_erase_of_mem hnA]
  have hsumErase : UnitFractions.rec_sum (A.erase n) + (1 : ℚ) / n =
      UnitFractions.rec_sum A := by
    simpa [UnitFractions.rec_sum] using
      (Finset.sum_erase_add (s := A) (f := fun a : ℕ ↦ (1 : ℚ) / a) hnA)
  have hcardPos : 0 < A.card := Finset.card_pos.mpr ⟨n, hnA⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [padAt, Finset.card_union_of_disjoint hdisj, hcardErase,
      card_paddingTerms n m hn hm]
    omega
  · rw [padAt, UnitFractions.rec_sum_disjoint hdisj,
      rec_sum_paddingTerms n m hn hm]
    exact hsumErase
  · rw [padAt, Finset.mem_union, not_or]
    exact ⟨fun h ↦ hzero (Finset.mem_of_mem_erase h), zero_not_mem_paddingTerms hn⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with haA | haP
    · have han : a ≤ n := hnmax a (Finset.mem_of_mem_erase haA)
      calc
        a ≤ n := han
        _ ≤ (n + m) ^ 2 := by nlinarith
    · exact mem_paddingTerms_le_square haP

/-- Padding directly to a prescribed target cardinality. -/
theorem exists_padded_to_card {A : Finset ℕ} {n K : ℕ}
    (hnA : n ∈ A) (hnmax : ∀ a ∈ A, a ≤ n)
    (hzero : 0 ∉ A) (hcard : A.card ≤ K)
    (hdeficit : K - A.card < n) :
    ∃ E : Finset ℕ,
      E.card = K ∧
      UnitFractions.rec_sum E = UnitFractions.rec_sum A ∧
      0 ∉ E ∧
      ∀ a ∈ E, a ≤ (n + (K - A.card)) ^ 2 := by
  let m := K - A.card
  refine ⟨padAt A n m, ?_⟩
  obtain ⟨hcardPad, hsumPad, hzeroPad, hboundPad⟩ :=
    padAt_spec hnA hnmax hzero hdeficit
  refine ⟨?_, hsumPad, hzeroPad, hboundPad⟩
  dsimp [m] at hcardPad ⊢
  omega

/-! ## Final padding bound -/

/--
Turn a preliminary exact correction into the exact cardinality
`2 * piStar y`.  Bertrand's postulate supplies an odd prime in `(y/2,y]`;
the scheduled Lemma 15 stage at that prime provides a denominator large enough
to absorb the entire cardinality deficit.  The square estimate from
`padAt_spec` is then at most `2*y^4`.
-/
theorem exists_exactCard_of_preliminary
    {lo y : ℕ} {r : ℚ} {A : Finset ℕ}
    (hy : 40 ≤ y) (hlo : lo < y / 2)
    (hA : PreliminaryResult (y ^ 2) lo y r A)
    (hsmall : |r - UnitFractions.rec_sum A| < 1) :
    ∃ E : Finset ℕ,
      E.card = 2 * piStar y ∧
      UnitFractions.rec_sum E = r ∧
      0 ∉ E ∧
      ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  have hyhalf : y / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hyhp, hpyle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (y / 2) hyhalf
  have hpy : p ≤ y := hpyle.trans (by omega)
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hpp : IsPrimePow p := ⟨p, 1, hp.prime, by omega, by simp⟩
  obtain ⟨U, hUA, hUcard, hUtag, hUlower⟩ :=
    hA.odd_large_stage p (hlo.trans hyhp) hpy hpp hpodd
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨n, hnU⟩ := hUne
  have hnA : n ∈ A := hUA hnU
  have hAne : A.Nonempty := ⟨n, hnA⟩
  let N : ℕ := A.max' hAne
  have hnN : n ≤ N := by
    exact Finset.le_max' A n hnA
  have hNmem : N ∈ A := Finset.max'_mem A hAne
  have hNmax : ∀ a ∈ A, a ≤ N := by
    intro a ha
    exact Finset.le_max' A a ha
  have hNupper : N ≤ y ^ 2 := hA.le_bound N hNmem
  let K : ℕ := 2 * piStar y
  let d : ℕ := K - A.card
  have hcardAK : A.card ≤ K := by
    simpa [K] using hA.card_le
  have hKle : K ≤ 2 * y := by
    dsimp [K]
    exact Nat.mul_le_mul_left 2 (piStar_le y)
  have hdle : d ≤ 2 * y := by
    exact (Nat.sub_le K A.card).trans hKle
  have hyhalfBound : y ≤ 2 * (y / 2) + 1 := by omega
  have hpSq : 10 * y < p ^ 2 := by
    nlinarith
  have hpn : p ^ 2 ≤ 5 * n := hUlower n hnU
  have hnlarge : 2 * y < n := by nlinarith
  have hdN : d < N := hdle.trans_lt (hnlarge.trans_le hnN)
  obtain ⟨E, hEcard, hEsum, hEzero, hEbound⟩ :=
    exists_padded_to_card hNmem hNmax hA.zero_not_mem hcardAK hdN
  have hAsum : UnitFractions.rec_sum A = r := by
    have hz := hA.residual_eq_zero hsmall
    linarith
  have hsumBound : N + d ≤ y ^ 2 + 2 * y := Nat.add_le_add hNupper hdle
  have hfour : 4 * (N + d) ≤ 5 * y ^ 2 := by
    nlinarith [show 8 * y ≤ y ^ 2 by nlinarith]
  have hsquare : (N + d) ^ 2 ≤ 2 * y ^ 4 := by
    nlinarith [sq_nonneg (4 * (N + d)), sq_nonneg (5 * y ^ 2)]
  refine ⟨E, ?_, ?_, hEzero, ?_⟩
  · simpa [K] using hEcard
  · exact hEsum.trans hAsum
  · intro a ha
    exact (hEbound a ha).trans (by simpa [N, d] using hsquare)

/-- Converting a Chebyshev bound at a cutoff into the concrete `y^2` LCM
bound required by the small-prime-power construction. -/
lemma initialLcm_le_sq_of_chebyshev {lo y : ℕ} (hy : 1 ≤ y)
    (hlo : (lo : ℝ) ≤ Real.log (y : ℝ))
    (hpsi : chebyshev_second (lo : ℝ) ≤ 2 * (lo : ℝ)) :
    initialLcm lo ≤ y ^ 2 := by
  have hLpos : (0 : ℝ) < initialLcm lo := by
    exact_mod_cast
      (Nat.pos_of_ne_zero (by simp [initialLcm] : initialLcm lo ≠ 0))
  have hypos : (0 : ℝ) < y := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hy)
  have hlogL : Real.log (initialLcm lo : ℝ) =
      chebyshev_second (lo : ℝ) := by
    change Real.log (Nat.lcmUpto lo : ℝ) = Chebyshev.psi (lo : ℝ)
    exact (Chebyshev.psi_eq_log_lcmUpto lo).symm
  have hlogle : Real.log (initialLcm lo : ℝ) ≤
      2 * Real.log (y : ℝ) := by
    rw [hlogL]
    linarith
  have hexp := Real.exp_le_exp.mpr hlogle
  rw [Real.exp_log hLpos] at hexp
  have hrhs : Real.exp (2 * Real.log (y : ℝ)) = (y : ℝ) ^ 2 := by
    rw [show 2 * Real.log (y : ℝ) =
      Real.log (y : ℝ) + Real.log (y : ℝ) by ring,
      Real.exp_add, Real.exp_log hypos]
    ring
  rw [hrhs] at hexp
  exact_mod_cast hexp

/-- A convenient elementary cutoff separation used by the eventual wrapper. -/
lemma log_lt_quarter_natCast (y : ℕ) (hy : 40 ≤ y) :
    Real.log (y : ℝ) < (y : ℝ) / 4 := by
  have hyR : (0 : ℝ) < y := by positivity
  have hdiv : 0 < (y : ℝ) / 8 := div_pos hyR (by norm_num)
  have hbase := Real.log_le_sub_one_of_pos hdiv
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    nlinarith [Real.log_two_lt_d9]
  have hlog8 : Real.log (8 : ℝ) < 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith
  have hdecomp : Real.log (y : ℝ) =
      Real.log 8 + Real.log ((y : ℝ) / 8) := by
    rw [Real.log_div hyR.ne' (by norm_num : (8 : ℝ) ≠ 0)]
    linarith
  rw [hdecomp]
  have hyR40 : (40 : ℝ) ≤ y := by exact_mod_cast hy
  nlinarith

lemma naturalLogCutoff_lt_half (y : ℕ) (hy : 40 ≤ y) :
    RoughCounts.naturalLogCutoff y < y / 2 := by
  have hy1 : 1 ≤ y := by omega
  have hlognonneg : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy1)
  have hfloor : ((RoughCounts.naturalLogCutoff y : ℕ) : ℝ) ≤
      Real.log (y : ℝ) := Nat.floor_le hlognonneg
  have hlog := log_lt_quarter_natCast y hy
  have hnat : y < 4 * (y / 2) := by omega
  have hreal : (y : ℝ) < 4 * ((y / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hquarter : (y : ℝ) / 4 < ((y / 2 : ℕ) : ℝ) := by
    nlinarith
  exact_mod_cast hfloor.trans_lt (hlog.trans hquarter)

/-- Finite, quantitative form of Martin's Proposition 7.  The positive
constant `c` is arbitrary; the source's `1/log y` is the case `c = 1`, while
the upper-bound assembly uses `c = 1/6` to absorb the fifth-root floor. -/
theorem proposition7_of_cutoff
    {c : ℝ} (_hc : 0 < c) {lo y : ℕ} {r : ℚ}
    (hy : 40 ≤ y) (hlo : 3 ≤ lo) (hloy : lo ≤ y)
    (hlohalf : lo < y / 2) (hL : initialLcm lo ≤ y ^ 2)
    (hry : largestPrimePowerPart r.den ≤ y)
    (hrLower : c / Real.log (y : ℝ) < (r : ℝ))
    (hrUpper : (r : ℝ) < 1)
    (htail : largeSquareCost lo y < c / Real.log (y : ℝ)) :
    ∃ E : Finset ℕ,
      E.card = 2 * piStar y ∧
      UnitFractions.rec_sum E = r ∧
      0 ∉ E ∧
      ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  obtain ⟨A, hA⟩ :=
    exists_budgetedPreliminaryResult_of_lemmas lo y hlo hloy hL r hry
  have hsumlt : (UnitFractions.rec_sum A : ℝ) < 1 + (r : ℝ) := by
    linarith [hA.rec_sum_lt]
  have hsum_nonnegQ : 0 ≤ UnitFractions.rec_sum A :=
    UnitFractions.rec_sum_nonneg
  have hsum_nonneg : (0 : ℝ) ≤ UnitFractions.rec_sum A := by
    exact_mod_cast hsum_nonnegQ
  have hresLower : (-1 : ℝ) < (r : ℝ) - UnitFractions.rec_sum A := by
    linarith
  have hresUpper : (r : ℝ) - UnitFractions.rec_sum A < 1 := by
    linarith
  have hsmallR : |(r : ℝ) - UnitFractions.rec_sum A| < 1 :=
    (abs_lt).2 ⟨hresLower, hresUpper⟩
  have hsmall : |r - UnitFractions.rec_sum A| < (1 : ℚ) := by
    exact_mod_cast hsmallR
  exact exists_exactCard_of_preliminary hy hlohalf hA.toPreliminaryResult hsmall

/-- At the natural logarithmic cutoff, the small denominators supplied by
Lemma 16 are eventually at most `y^2`. -/
lemma eventually_initialLcm_naturalLogCutoff_le_sq :
    ∀ᶠ y : ℕ in Filter.atTop,
      initialLcm (RoughCounts.naturalLogCutoff y) ≤ y ^ 2 := by
  have hc2 : 2 * Real.log 2 < (2 : ℝ) := by
    nlinarith [Real.log_two_lt_d9]
  have hpsiReal := (chebyshev_upper_explicit hc2).bound
  have hcutReal : Filter.Tendsto
      (fun y : ℕ ↦ (RoughCounts.naturalLogCutoff y : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      RoughCounts.naturalLogCutoff_tendsto_atTop
  have hpsi := hcutReal.eventually hpsiReal
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hpsi]
      with y hy hpsiY
  have hlognonneg : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hcutle : (RoughCounts.naturalLogCutoff y : ℝ) ≤
      Real.log (y : ℝ) := Nat.floor_le hlognonneg
  apply initialLcm_le_sq_of_chebyshev hy hcutle
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (chebyshev_second_nonneg _)] using hpsiY

/-- Unconditional eventual form of Martin's Proposition 7.  All congruence,
descent, reciprocal-mass, and LCM estimates have been discharged; the only
remaining assumptions are the mathematical hypotheses on the input rational.
-/
theorem eventually_proposition7 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in Filter.atTop, ∀ r : ℚ,
      largestPrimePowerPart r.den ≤ y →
      c / Real.log (y : ℝ) < (r : ℝ) →
      (r : ℝ) < 1 →
      ∃ E : Finset ℕ,
        E.card = 2 * piStar y ∧
        UnitFractions.rec_sum E = r ∧
        0 ∉ E ∧
        ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  have htail :=
    RoughCounts.eventually_sum_ten_div_primePower_sq_lt_div_log hc
  have hcut3 := RoughCounts.naturalLogCutoff_tendsto_atTop.eventually
    (Filter.eventually_ge_atTop (3 : ℕ))
  filter_upwards [Filter.eventually_ge_atTop (40 : ℕ), htail, hcut3,
    eventually_initialLcm_naturalLogCutoff_le_sq]
      with y hy htailY hcut3Y hLY
  intro r hry hrLower hrUpper
  apply proposition7_of_cutoff hc hy hcut3Y
  · exact (naturalLogCutoff_lt_half y hy).le.trans (Nat.div_le_self y 2)
  · exact naturalLogCutoff_lt_half y hy
  · exact hLY
  · exact hry
  · exact hrLower
  · exact hrUpper
  · simpa [largeSquareCost] using htailY

end

end Erdos285.Proposition7

end

/-! ### Upstream module `ErdosProblems/Erdos285/Analytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Analytic infrastructure for Erdős Problem 285

This file records the elementary harmonic-interval estimate, algebraic facts
about the constant `e / (e - 1)`, and generic ratio/error-term conversions used
in the proof of the formal-conjectures statement.
-/

namespace Erdos285.Analytic

noncomputable section

/-! ## The constant `e / (e - 1)` -/

/-! ## Terminal intervals of the harmonic series -/

/-! ## Little-error and ratio packaging -/

end

end Erdos285.Analytic

end

/-! ### Upstream module `ErdosProblems/Erdos285/Approximation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: Martin's approximate-representation interface

This file isolates the finite bookkeeping in Proposition 6 of Greg Martin's
*Denser Egyptian fractions*.  The analytic and modular-number-theory inputs are
represented by hypotheses of the theorems which use them; no global assumption
is introduced here.

There are three layers.

* `ApproximationState` and `ApproximationStep` implement Martin's recursion.  A
  state remembers both the currently selected denominators and every denominator
  that has ever been used.  A valid step may remove selected terms and may add
  only terms which have never been used.
* `ApproximationCertificate` is a finite, quantitative version of Proposition 6.
  The condition `q ^ 5 ≤ x` is the integral form of `q ≤ x^(1/5)` and avoids
  rounding ambiguity.
* `HasMartinApproximation` is the epsilon form of the cardinality asymptotic.

The actual construction of the blocks used in a valid step is the deep part of
Martin's argument (modular subset sums and smooth-number estimates).  Once those
blocks are supplied, all cardinality, reciprocal-sum, interval, and non-reuse
claims are proved below.
-/

namespace Erdos285

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The exact finite certificate -/

/-- The integer fifth-root scale passed from Proposition 6 to the exact
small-denominator correction in Proposition 7. -/
def approximationCorrectionScale (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊

/--
A finite certificate for Martin's Proposition 6 at scale `x` and target
cardinality `R`.

The interval starts at `exp (-r) * x / 2`, because the smooth reservoir used for
cardinality adjustment lies immediately below the main interval.  The main
interval itself begins at `exp (-r) * x` up to the quantified error.
-/
structure ApproximationCertificate (r : ℚ) (x R : ℕ) where
  denominators : Finset ℕ
  numerator : ℕ
  denominator : ℕ
  denominator_pos : 0 < denominator
  numerator_pos : 0 < numerator
  reduced : Nat.Coprime numerator denominator
  card_eq : denominators.card = R
  zero_not_mem : 0 ∉ denominators
  interval : ∀ n ∈ denominators,
    Real.exp (-(r : ℝ)) * (x : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x
  sum_add_residual :
    UnitFractions.rec_sum denominators + (numerator : ℚ) / denominator = r
  residual_lower :
    (Real.log (x : ℝ))⁻¹ < (numerator : ℝ) / denominator
  residual_upper : (numerator : ℝ) / denominator < 1
  denominator_primePower_bound :
    ∀ q : ℕ, IsPrimePow q → q ∣ denominator → q ^ 5 ≤ x

/-- The residual rational represented by an approximation certificate. -/
def ApproximationCertificate.residual {r : ℚ} {x R : ℕ}
    (C : ApproximationCertificate r x R) : ℚ :=
  (C.numerator : ℚ) / C.denominator

/-! ## Removal/addition recursion with a no-reuse invariant -/

/--
A state in the prime-power elimination recursion.  `selected` is the current
Egyptian-fraction set; `used` additionally retains terms removed at earlier
stages, so they cannot be selected again.
-/
structure ApproximationState where
  selected : Finset ℕ
  used : Finset ℕ

/-- A stage removes some current terms and inserts a fresh correction block. -/
structure ApproximationStep where
  remove : Finset ℕ
  add : Finset ℕ

/-- Execute one removal/addition stage. -/
def ApproximationState.applyStep (s : ApproximationState) (d : ApproximationStep) :
    ApproximationState where
  selected := (s.selected \ d.remove) ∪ d.add
  used := s.used ∪ d.add

/--
Validity of one stage.  The old selected set must already lie in `used`; removed
terms must actually be selected; and new terms must be disjoint from all terms
ever used.
-/
def ApproximationStep.Valid (s : ApproximationState) (d : ApproximationStep) : Prop :=
  s.selected ⊆ s.used ∧ d.remove ⊆ s.selected ∧ Disjoint d.add s.used

lemma ApproximationStep.Valid.add_disjoint_selected
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    Disjoint d.add s.selected :=
  h.2.2.mono_right h.1

lemma ApproximationStep.Valid.add_disjoint_remaining
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    Disjoint (s.selected \ d.remove) d.add := by
  exact h.add_disjoint_selected.symm.mono_left (Finset.sdiff_subset)

lemma ApproximationStep.Valid.selected_subset_used_after
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    (s.applyStep d).selected ⊆ (s.applyStep d).used := by
  intro n hn
  rw [ApproximationState.applyStep, Finset.mem_union] at hn ⊢
  rcases hn with hn | hn
  · exact Or.inl (h.1 (Finset.sdiff_subset hn))
  · exact Or.inr hn

/-- Exact reciprocal-sum balance for one recursion stage. -/
lemma ApproximationStep.Valid.rec_sum_balance
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    UnitFractions.rec_sum (s.applyStep d).selected + UnitFractions.rec_sum d.remove =
      UnitFractions.rec_sum s.selected + UnitFractions.rec_sum d.add := by
  have hnew := UnitFractions.rec_sum_disjoint h.add_disjoint_remaining
  have hold := UnitFractions.rec_sum_disjoint
    (Finset.sdiff_disjoint : Disjoint (s.selected \ d.remove) d.remove)
  rw [Finset.sdiff_union_of_subset h.2.1] at hold
  rw [ApproximationState.applyStep, hnew, hold]
  ring

/-! ## Exact-cardinality selection from the smooth reservoir -/

/-! ## Finite epsilon/asymptotic interface -/

end

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/Modular.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The modular subset-sum core of Martin's construction

This file isolates the finite cyclic-group argument used when eliminating a
prime-power factor from the denominator of a residual rational number.  The
objects being added are the inverses of the auxiliary denominators modulo the
prime power.

The first result below is the Cauchy--Davenport--Chowla branch of Martin's
subset-sum lemma: at least `n - 1` invertible residues modulo `n`, with the
choices indexed separately even when residues repeat, represent every residue
as a subset sum.  Keeping the indices separate is essential in the application
to distinct Egyptian-fraction denominators.
-/

namespace Erdos285.Modular

open _root_.Finset

noncomputable section

/-- Multiplicity of a residue among all indexed inverse subset sums, embedded
in `ℂ` for Fourier inversion. -/
def inverseSubsetMass (n : ℕ) (M : Finset ℕ) (a : ZMod n) : ℂ :=
  ∑ K ∈ M.powerset,
    if K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a then 1 else 0

theorem inverseSubsetMass_eq_card (n : ℕ) (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a =
      ((M.powerset.filter fun K ↦
        K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a).card : ℂ) := by
  rw [inverseSubsetMass, ← sum_filter]
  simp

theorem inverseSubsetMass_ne_zero_iff (n : ℕ) (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a ≠ 0 ↔
      ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  rw [inverseSubsetMass_eq_card]
  simp

/-- The Fourier transform of the inverse-subset multiplicity is Martin's
product `∏ (1 + e_n(-h / m))`. -/
theorem dft_inverseSubsetMass {n : ℕ} [NeZero n] (M : Finset ℕ) (h : ZMod n) :
    ZMod.dft (inverseSubsetMass n M) h =
      M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, inverseSubsetMass]
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_ite, mul_one, mul_zero]
  have hinner (K : Finset ℕ) :
      (∑ j : ZMod n, if K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = j then
        ZMod.stdAddChar (-(j * h)) else 0) =
          ZMod.stdAddChar (-(K.sum (fun m ↦ ((m : ZMod n)⁻¹)) * h)) := by
    let s := K.sum (fun m ↦ ((m : ZMod n)⁻¹))
    change (∑ j : ZMod n, if s = j then ZMod.stdAddChar (-(j * h)) else 0) = _
    have hfun :
        (fun j : ZMod n ↦ if s = j then ZMod.stdAddChar (-(j * h)) else 0) =
          fun j ↦ if j = s then ZMod.stdAddChar (-(j * h)) else 0 := by
      funext j
      by_cases heq : s = j
      · rw [if_pos heq, if_pos heq.symm]
      · rw [if_neg heq, if_neg (fun hjs ↦ heq hjs.symm)]
    rw [hfun]
    simp [s]
  have hchar (K : Finset ℕ) :
      ZMod.stdAddChar (-(K.sum (fun m ↦ ((m : ZMod n)⁻¹)) * h)) =
        K.prod fun m ↦ ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)) := by
    induction K using Finset.induction with
    | empty => simp
    | @insert m K hm ih =>
        rw [sum_insert hm, prod_insert hm, ← ih, ← AddChar.map_add_eq_mul]
        congr 1
        ring
  simp_rw [hinner, hchar]
  exact UnitFractions.sum_powerset_prod M _

/-- Fourier inversion formula for the exact subset count. -/
theorem inverseSubsetMass_fourier {n : ℕ} [NeZero n] (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a =
      (n : ℂ)⁻¹ * ∑ h : ZMod n,
        ZMod.stdAddChar (h * a) *
          (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))) := by
  have hinv := congr_fun (ZMod.dft.symm_apply_apply (inverseSubsetMass n M)) a
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul, dft_inverseSubsetMass] at hinv
  exact hinv.symm

/-- Contribution of all nonzero frequencies in the inverse-subset Fourier
formula. -/
def inverseSubsetFourierError (n : ℕ) [NeZero n] (M : Finset ℕ) (a : ZMod n) : ℂ :=
  ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
    ZMod.stdAddChar (h * a) *
      (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))

/-- If the nonzero Fourier modes have total norm smaller than the zero mode,
then every prescribed residue has an inverse subset-sum representation. -/
theorem inverse_subset_sum_surjective_of_fourier_error {n : ℕ} [NeZero n]
    (M : Finset ℕ) (a : ZMod n)
    (herror : ‖inverseSubsetFourierError n M a‖ < (2 : ℝ) ^ M.card) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply (inverseSubsetMass_ne_zero_iff n M a).mp
  rw [inverseSubsetMass_fourier]
  apply mul_ne_zero
  · exact inv_ne_zero (by exact_mod_cast NeZero.ne n)
  · have hsplit :
        (∑ h : ZMod n,
          ZMod.stdAddChar (h * a) *
            (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))) =
          (2 : ℂ) ^ M.card + inverseSubsetFourierError n M a := by
        change (∑ h : ZMod n,
          ZMod.stdAddChar (h * a) *
            (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))) =
          (2 : ℂ) ^ M.card +
            ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
              ZMod.stdAddChar (h * a) *
                (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))
        rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
        rw [add_comm]
        congr 1
        simp
        norm_num
    rw [hsplit]
    intro hzero
    have herr_eq : inverseSubsetFourierError n M a = -((2 : ℂ) ^ M.card) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using hzero
    have hnorm : ‖inverseSubsetFourierError n M a‖ = (2 : ℝ) ^ M.card := by
      rw [herr_eq, norm_neg, norm_pow]
      norm_num
    linarith

/-- Pointwise Fourier coefficient control implies the total-error hypothesis.
This is the exact analytic interface used after Martin's inverse-dispersion
estimate bounds each nonzero product. -/
theorem inverse_subset_sum_surjective_of_fourier_bound {n : ℕ} [NeZero n]
    (M : Finset ℕ) (a : ZMod n) (E : ℝ)
    (hcoeff : ∀ h : ZMod n, h ≠ 0 →
      ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤ E)
    (hdom : ((n - 1 : ℕ) : ℝ) * E < (2 : ℝ) ^ M.card) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply inverse_subset_sum_surjective_of_fourier_error M a
  calc
    ‖inverseSubsetFourierError n M a‖
        ≤ ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
            ‖ZMod.stdAddChar (h * a) *
              (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))‖ :=
          by
            simpa only [inverseSubsetFourierError] using
              norm_sum_le (univ.erase 0 : Finset (ZMod n)) (fun h ↦
                ZMod.stdAddChar (h * a) *
                  (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))))
    _ ≤ ∑ _h ∈ (univ.erase 0 : Finset (ZMod n)), E := by
          apply sum_le_sum
          intro h hh
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact hcoeff h (ne_of_mem_erase hh)
    _ = ((n - 1 : ℕ) : ℝ) * E := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : ZMod n)), card_univ,
            ZMod.card]
    _ < (2 : ℝ) ^ M.card := hdom

/-- Residues obtained by summing inverses of a subset of the indexed integers. -/
def inverseSubsetSums (n : ℕ) (M : Finset ℕ) : Finset (ZMod n) :=
  M.powerset.image fun K : Finset ℕ ↦ K.sum fun m ↦ ((m : ZMod n)⁻¹)

@[simp] theorem inverseSubsetSums_empty (n : ℕ) : inverseSubsetSums n ∅ = {0} := by
  simp [inverseSubsetSums]

theorem mem_inverseSubsetSums_iff {n : ℕ} {M : Finset ℕ} {a : ZMod n} :
    a ∈ inverseSubsetSums n M ↔
      ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  simp [inverseSubsetSums]

theorem inverseSubsetSums_insert {n m : ℕ} {M : Finset ℕ} (hm : m ∉ M) :
    inverseSubsetSums n (insert m M) =
      inverseSubsetSums n M ∪
        (inverseSubsetSums n M).image (fun x ↦ ((m : ZMod n)⁻¹) + x) := by
  ext a
  constructor
  · intro ha
    obtain ⟨K, hK, rfl⟩ := mem_inverseSubsetSums_iff.mp ha
    by_cases hmem : m ∈ K
    · rw [mem_union]
      right
      refine mem_image.mpr ⟨(K.erase m).sum (fun x ↦ ((x : ZMod n)⁻¹)), ?_, ?_⟩
      · apply mem_inverseSubsetSums_iff.mpr
        refine ⟨K.erase m, ?_, rfl⟩
        intro x hx
        have hxK : x ∈ K := mem_of_mem_erase hx
        have hxInsert := hK hxK
        rcases mem_insert.mp hxInsert with hxm | hxM
        · exact False.elim ((ne_of_mem_erase hx) hxm)
        · exact hxM
      · simpa [add_comm] using sum_erase_add K (fun x ↦ ((x : ZMod n)⁻¹)) hmem
    · rw [mem_union]
      left
      apply mem_inverseSubsetSums_iff.mpr
      refine ⟨K, ?_, rfl⟩
      intro x hx
      rcases mem_insert.mp (hK hx) with hxm | hxM
      · exact False.elim (hmem (hxm ▸ hx))
      · exact hxM
  · intro ha
    rw [mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨K, hK, rfl⟩ := mem_inverseSubsetSums_iff.mp ha
      apply mem_inverseSubsetSums_iff.mpr
      exact ⟨K, hK.trans (subset_insert m M), rfl⟩
    · obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
      obtain ⟨K, hK, hxK⟩ := mem_inverseSubsetSums_iff.mp hx
      apply mem_inverseSubsetSums_iff.mpr
      refine ⟨insert m K, ?_, ?_⟩
      · exact insert_subset_insert m hK
      · rw [sum_insert]
        · rw [hxK, hxa]
        · exact fun h ↦ hm (hK h)

/-- An invertible residue additively generates the cyclic group `ZMod n`. -/
theorem nsmul_unit_hits {n : ℕ} [NeZero n] {u y : ZMod n} (hu : IsUnit u) :
    ∃ k : ℕ, k • u = y := by
  let k : ℕ := (y * u⁻¹).val
  refine ⟨k, ?_⟩
  simp only [nsmul_eq_mul]
  rw [show (k : ZMod n) = y * u⁻¹ by simp [k]]
  rw [mul_assoc, ZMod.inv_mul_of_unit u hu, mul_one]

/-- A nonempty proper subset cannot be stable under translation by a unit. -/
theorem unit_translate_not_subset {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) {A : Finset (ZMod n)} (hzero : 0 ∈ A) (hproper : A ≠ univ) :
    ¬ A.image (fun x ↦ u + x) ⊆ A := by
  intro hstable
  have hnsmul : ∀ k : ℕ, k • u ∈ A := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
        apply hstable
        exact mem_image.mpr ⟨k • u, ih, by
          simp only [nsmul_eq_mul, Nat.cast_succ]
          ring⟩
  apply hproper
  apply eq_univ_of_forall
  intro y
  obtain ⟨k, hk⟩ := nsmul_unit_hits (y := y) hu
  rw [← hk]
  exact hnsmul k

theorem card_lt_card_union_unit_translate {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) {A : Finset (ZMod n)} (hzero : 0 ∈ A)
    (hcard : A.card < n) :
    A.card < (A ∪ A.image (fun x ↦ u + x)).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
  intro heq
  have hproper : A ≠ univ := by
    intro hA
    have : A.card = n := by simp [hA]
    omega
  exact unit_translate_not_subset hu hzero hproper (by
    intro x hx
    have hx' : x ∈ A ∪ A.image (fun z ↦ u + z) := mem_union_right A hx
    rw [← heq] at hx'
    exact hx')

/-- Quantitative Chowla growth for the indexed inverse subset sums. -/
theorem min_card_succ_le_card_inverseSubsetSums (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n) :
    min (M.card + 1) n ≤ (inverseSubsetSums n M).card := by
  induction M using Finset.induction with
  | empty => simp
  | @insert m M hm ih =>
      have hcoprimeM : ∀ x ∈ M, Nat.Coprime x n :=
        fun x hx ↦ hcoprime x (mem_insert_of_mem hx)
      have hcm := ih hcoprimeM
      rw [inverseSubsetSums_insert hm]
      have hunit0 : IsUnit (m : ZMod n) :=
        (ZMod.isUnit_iff_coprime m n).mpr (hcoprime m (mem_insert_self m M))
      have hunit : IsUnit ((m : ZMod n)⁻¹) :=
        isUnit_of_dvd_one ⟨(m : ZMod n), (ZMod.inv_mul_of_unit (m : ZMod n) hunit0).symm⟩
      have hzero : 0 ∈ inverseSubsetSums n M := by
        apply mem_inverseSubsetSums_iff.mpr
        exact ⟨∅, empty_subset _, by simp⟩
      by_cases hfull : n ≤ (inverseSubsetSums n M).card
      · have heq : (inverseSubsetSums n M).card = n := by
          apply le_antisymm
          · simpa [ZMod.card] using card_le_univ (inverseSubsetSums n M)
          · exact hfull
        have hset : inverseSubsetSums n M = univ := by
          apply eq_univ_of_card
          simpa [ZMod.card] using heq
        rw [hset, Finset.union_eq_left.mpr (subset_univ _), card_univ, ZMod.card]
        simp only [card_insert_of_notMem hm]
        omega
      · have hlt : (inverseSubsetSums n M).card < n := Nat.lt_of_not_ge hfull
        have hgrowth := card_lt_card_union_unit_translate hunit hzero hlt
        simp only [card_insert_of_notMem hm]
        omega

/-- If the indexed set has at least `n - 1` elements, every residue modulo
`n` is a sum of inverses of a subset.  Martin invokes the slightly weaker
hypothesis `n ≤ M.card` in this branch. -/
theorem inverse_subset_sum_surjective (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hcard : n ≤ M.card + 1) (a : ZMod n) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  have hle := min_card_succ_le_card_inverseSubsetSums n M hcoprime
  have hcount : n ≤ (inverseSubsetSums n M).card := by
    simpa [min_eq_right hcard] using hle
  have hall : inverseSubsetSums n M = univ := by
    apply eq_univ_of_card
    apply le_antisymm
    · simpa [ZMod.card] using card_le_univ (inverseSubsetSums n M)
    · rw [ZMod.card]
      exact hcount
  apply mem_inverseSubsetSums_iff.mp
  simp [hall]

/-- Martin's stated large-cardinality branch, with the paper's hypothesis
`n ≤ |M|` rather than the slightly sharper cutoff proved above. -/
theorem inverse_subset_sum_surjective_of_card (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hcard : n ≤ M.card) (a : ZMod n) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply inverse_subset_sum_surjective n M hcoprime (a := a)
  omega

end

end Erdos285.Modular

end

/-! ### Upstream module `ErdosProblems/Erdos285/Dispersion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's modular-inverse dispersion lemma

This file formalizes the modular inverse dispersion estimate used in Greg
Martin's proof of Erdős Problem 285.  The formulation follows Lemma 10 of the
published version of *Denser Egyptian fractions* (Lemma 11 in the arXiv
version).  The distance to the nearest integer is represented by the absolute
value of `ZMod.valMinAbs`.
-/

namespace Erdos285.Dispersion

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-- `m` is a product of exactly `k` distinct primes, none dividing `n`. -/
def IsKPrimeProductAway (k n m : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧
    (∀ p ∈ P, p.Prime ∧ ¬ p ∣ n) ∧ m = P.prod id

/-- Martin's distance `‖h m̅/n‖`, where `m̅` denotes the inverse modulo `n`. -/
def centeredInverse (n h m : ℕ) : ℤ :=
  ((h : ZMod n) * (m : ZMod n)⁻¹).valMinAbs

/-- Martin's distance `‖h m̅/n‖`, where `m̅` denotes the inverse modulo `n`. -/
def inverseDistance (n h m : ℕ) : ℝ :=
  (centeredInverse n h m).natAbs / n

/-- The right-hand side in Martin's inverse-dispersion inequality. -/
def dispersionThreshold (n k : ℕ) (B C : ℝ) : ℝ :=
  C * Real.log (Real.log n) ^ k / (200 * B * Real.log n ^ k)

lemma factorial_card_le_prod_of_one_le (s : Finset ℕ)
    (hs : ∀ x ∈ s, 1 ≤ x) :
    Nat.factorial s.card ≤ ∏ x ∈ s, x := by
  let f : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hidx : ∀ i : ℕ, ∀ hi : i < s.card, i + 1 ≤ f ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero =>
        have hmem : f ⟨0, hi⟩ ∈ s := by simp [f]
        simpa [f] using hs (f ⟨0, hi⟩) hmem
    | succ i ih =>
        have hi' : i < s.card := Nat.lt_of_succ_lt hi
        have hprev : i + 1 ≤ f ⟨i, hi'⟩ := ih hi'
        have hlt : f ⟨i, hi'⟩ < f ⟨i + 1, hi⟩ :=
          f.strictMono (Nat.lt_succ_self i)
        exact le_trans (Nat.succ_le_succ hprev) (Nat.succ_le_of_lt hlt)
  have hprod : (∏ i : Fin s.card, (i.1 + 1)) ≤ ∏ i : Fin s.card, f i := by
    exact Finset.prod_le_prod' fun i _ ↦ hidx i.1 i.2
  have hleft : (∏ i : Fin s.card, (i.1 + 1)) = Nat.factorial s.card := by
    calc
      (∏ i : Fin s.card, (i.1 + 1)) = ∏ i ∈ Finset.range s.card, (i + 1) := by
        simpa using (Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ i + 1) s.card)
      _ = Nat.factorial s.card := Finset.prod_range_add_one_eq_factorial s.card
  have hright : (∏ i : Fin s.card, f i) = ∏ x ∈ s, x := by
    calc
      (∏ i : Fin s.card, f i) =
          ∏ x ∈ Finset.map (s.orderEmbOfFin rfl).toEmbedding Finset.univ, x := by
        symm
        simpa [f] using
          (Finset.prod_map (s := Finset.univ)
            (e := (s.orderEmbOfFin rfl).toEmbedding) (f := fun x : ℕ ↦ x))
      _ = ∏ x ∈ s, x := by rw [Finset.map_orderEmbOfFin_univ (s := s) (h := rfl)]
  exact hleft ▸ hright ▸ hprod

lemma factorial_card_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    Nat.factorial m.primeFactors.card ≤ m := by
  refine (factorial_card_le_prod_of_one_le m.primeFactors ?_).trans ?_
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).one_le
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- The elementary maximal-order estimate for the number of distinct prime
factors, in precisely the uniform form used by Martin. -/
lemma eventually_primeFactors_card_lt_four_log_div_loglog :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (m.primeFactors.card : ℝ) <
        4 * Real.log n / Real.log (Real.log n) := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hloglog.eventually (eventually_gt_atTop (16 : ℝ))] with n hn
  intro m hm hm_lt
  let r := m.primeFactors.card
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnle : n ≤ 1 := by omega
    interval_cases n <;> norm_num at hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (by norm_num) hn
  by_contra hbound
  have hr_lower : 4 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) :=
    le_of_not_gt hbound
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_lower
  have hlogll_le_half :
      Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (Real.log (n : ℝ)) / 2 := by
    let u := Real.log (Real.log (n : ℝ))
    have hu : 16 ≤ u := hn.le
    have hlogu : Real.log u ≤ u ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hsqrt : u ^ ((1 : ℝ) / 2) = Real.sqrt u := by
      rw [Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt u ≤ u / 4 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hu0 : 0 ≤ u := le_trans (by norm_num) hu
        nlinarith [sq_sqrt hu0]
    dsimp [u] at hlogu hsqrt hsqrt_le ⊢
    rw [hsqrt] at hlogu
    nlinarith
  have hlogr_lower :
      Real.log (Real.log (n : ℝ)) / 2 + 1 < Real.log (r : ℝ) := by
    have hfour_pos : (0 : ℝ) < 4 := by norm_num
    have hquot_pos : 0 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_pos hlogn_pos hll_pos
    have hlog_mono :
        Real.log (4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤
          Real.log (r : ℝ) :=
      Real.log_le_log (mul_pos hfour_pos hquot_pos) (by
        simpa [mul_div_assoc] using hr_lower)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hquot_pos),
      Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hll_pos)] at hlog_mono
    have hlogfour : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact (Real.exp_one_lt_d9).trans_le (by norm_num)
    linarith
  have hstirling :
      (r : ℝ) * Real.log r - r ≤ Real.log (Nat.factorial r : ℝ) := by
    have hr_nat : 0 < r := by exact_mod_cast hr_pos
    have h := Stirling.le_log_factorial_stirling hr_nat.ne'
    have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr_nat)
    have hlogtwopi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    nlinarith
  have hfact_le : Nat.factorial r ≤ m := factorial_card_primeFactors_le m hm.ne'
  have hlogfact_lt : Real.log (Nat.factorial r : ℝ) < 2 * Real.log n := by
    have hcast_fact : (Nat.factorial r : ℝ) ≤ m := by exact_mod_cast hfact_le
    have hcast_m : (m : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hm_lt
    have hposfact : (0 : ℝ) < Nat.factorial r := by positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnpowR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    calc
      Real.log (Nat.factorial r : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hposfact hcast_fact
      _ < Real.log ((n : ℝ) ^ 2) := Real.strictMonoOn_log hmR hnpowR hcast_m
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hmain : 2 * Real.log (n : ℝ) < (r : ℝ) * Real.log r - r := by
    have hdiff : Real.log (Real.log (n : ℝ)) / 2 < Real.log (r : ℝ) - 1 := by
      linarith
    have := mul_lt_mul_of_pos_left hdiff hr_pos
    have hcancel :
        (r : ℝ) * (Real.log (Real.log (n : ℝ)) / 2) ≥
          2 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr_lower (le_of_lt (half_pos hll_pos))
      field_simp [hll_pos.ne'] at this ⊢
      nlinarith
    nlinarith
  linarith

lemma primeFactors_eq_of_isKPrimeProductAway {k n m : ℕ}
    (hm : IsKPrimeProductAway k n m) :
    ∃ P : Finset ℕ, P.card = k ∧ m.primeFactors = P ∧
      (∀ p ∈ P, p.Prime ∧ ¬ p ∣ n) := by
  obtain ⟨P, hPk, hP, rfl⟩ := hm
  refine ⟨P, hPk, Nat.primeFactors_prod (fun p hp ↦ (hP p hp).1), hP⟩

lemma isKPrimeProductAway_pos {k n m : ℕ} (hm : IsKPrimeProductAway k n m) :
    0 < m := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  exact Finset.prod_pos fun p hp ↦ (hP p hp).1.pos

lemma isKPrimeProductAway_coprime {k n m : ℕ} (hm : IsKPrimeProductAway k n m) :
    Nat.Coprime m n := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  exact (hP p hp).1.coprime_iff_not_dvd.mpr (hP p hp).2

lemma isKPrimeProductAway_primeFactors_card {k n m : ℕ}
    (hm : IsKPrimeProductAway k n m) : m.primeFactors.card = k := by
  obtain ⟨P, hPk, hprime, -⟩ := primeFactors_eq_of_isKPrimeProductAway hm
  rw [hprime, hPk]

/-- The integer `s_m = (m r_m - h)/n` in Martin's proof. -/
def quotientIndex (n h m : ℕ) : ℤ :=
  ((m : ℤ) * centeredInverse n h m - h) / n

lemma centeredInverse_mul_sub_dvd {n h m : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    (n : ℤ) ∣ (m : ℤ) * centeredInverse n h m - h := by
  let _ : NeZero n := ⟨hn⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, centeredInverse,
    ZMod.coe_valMinAbs]
  have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  calc
    (m : ZMod n) * ((h : ZMod n) * (m : ZMod n)⁻¹) - h =
        (h : ZMod n) * ((m : ZMod n) * (m : ZMod n)⁻¹) - h := by ring
    _ = 0 := by rw [ZMod.mul_inv_of_unit (m : ZMod n) hu, mul_one, sub_self]

lemma quotientIndex_spec {n h m : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    (n : ℤ) * quotientIndex n h m =
      (m : ℤ) * centeredInverse n h m - h := by
  rw [quotientIndex, mul_comm]
  exact Int.ediv_mul_cancel (centeredInverse_mul_sub_dvd hn hcop)

lemma centeredInverse_ne_zero {n h m : ℕ} (hn : n ≠ 0)
    (hhpos : 0 < h) (hhlt : h < n) (hcop : Nat.Coprime m n) :
    centeredInverse n h m ≠ 0 := by
  let _ : NeZero n := ⟨hn⟩
  simp only [centeredInverse, ne_eq, ZMod.valMinAbs_eq_zero]
  have hh : (h : ZMod n) ≠ 0 := by
    intro hzero
    have hdvd : n ∣ h := (ZMod.natCast_eq_zero_iff h n).mp hzero
    have := Nat.le_of_dvd hhpos hdvd
    omega
  have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  intro hz
  have hz' := congrArg (fun x : ZMod n ↦ x * (m : ZMod n)) hz
  rw [zero_mul, mul_assoc, ZMod.inv_mul_of_unit (m : ZMod n) hu, mul_one] at hz'
  exact hh hz'

lemma four_pow_lt_twenty_mul_factorial (k : ℕ) :
    4 ^ k < 20 * Nat.factorial k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> norm_num [Nat.factorial]
      · have hk4 : 4 ≤ k + 1 := by omega
        rw [pow_succ, Nat.factorial_succ]
        calc
          4 ^ k * 4 < (20 * Nat.factorial k) * 4 :=
            Nat.mul_lt_mul_of_pos_right ih (by norm_num)
          _ ≤ 20 * ((k + 1) * Nat.factorial k) := by
            nlinarith [Nat.factorial_pos k]

lemma four_pow_div_factorial_lt_twenty (k : ℕ) :
    (4 : ℝ) ^ k / Nat.factorial k < 20 := by
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)]
  exact_mod_cast four_pow_lt_twenty_mul_factorial k

/-- A fiber of Martin's integer `s_m` injects into the `k`-element subsets
of the prime divisors of `|nz+h|`. -/
lemma quotientIndex_fiber_card_le_choose
    {k n h : ℕ} (hn : n ≠ 0) (hhpos : 0 < h) (hhlt : h < n)
    (M : Finset ℕ) (hM : ∀ m ∈ M, IsKPrimeProductAway k n m) (z : ℤ) :
    ((M.filter fun m ↦ quotientIndex n h m = z).card : ℕ) ≤
      (n * z + h).natAbs.primeFactors.card.choose k := by
  let F := M.filter fun m ↦ quotientIndex n h m = z
  let q := (n * z + h).natAbs
  have hinj : Set.InjOn Nat.primeFactors F := by
    intro a ha b hb hab
    have haM : a ∈ M := (Finset.mem_filter.mp ha).1
    have hbM : b ∈ M := (Finset.mem_filter.mp hb).1
    obtain ⟨Pa, -, hPa, haeq⟩ := hM a haM
    obtain ⟨Pb, -, hPb, hbeq⟩ := hM b hbM
    have hpfa : a.primeFactors = Pa := by
      rw [haeq]
      exact Nat.primeFactors_prod fun p hp ↦ (hPa p hp).1
    have hpfb : b.primeFactors = Pb := by
      rw [hbeq]
      exact Nat.primeFactors_prod fun p hp ↦ (hPb p hp).1
    have hPP : Pa = Pb := hpfa.symm.trans (hab.trans hpfb)
    rw [haeq, hbeq, hPP]
  have hsub : F.image Nat.primeFactors ⊆ q.primeFactors.powersetCard k := by
    intro P hP
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_image.mp hP
    have hmM : m ∈ M := (Finset.mem_filter.mp hmF).1
    have hmz : quotientIndex n h m = z := (Finset.mem_filter.mp hmF).2
    have hmprop := hM m hmM
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hn hhpos hhlt hmcop
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hn hmcop
    rw [hmz] at hspec
    have heq : (n : ℤ) * z + h = (m : ℤ) * centeredInverse n h m := by
      linarith
    have hqeq : q = m * (centeredInverse n h m).natAbs := by
      dsimp [q]
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    have hqne : q ≠ 0 := by
      rw [hqeq]
      exact Nat.mul_ne_zero hmpos.ne' (Int.natAbs_ne_zero.mpr hrne)
    rw [Finset.mem_powersetCard]
    constructor
    · apply Nat.primeFactors_mono
      · rw [hqeq]
        exact dvd_mul_right m _
      · exact hqne
    · exact isKPrimeProductAway_primeFactors_card hmprop
  calc
    F.card = (F.image Nat.primeFactors).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (q.primeFactors.powersetCard k).card := Finset.card_le_card hsub
    _ = q.primeFactors.card.choose k := Finset.card_powersetCard k q.primeFactors

lemma choose_primeFactors_lt_twenty_ratio_pow
    {k n q : ℕ} (hk : 0 < k)
    (hlog : 0 < Real.log (n : ℝ))
    (hloglog : 0 < Real.log (Real.log (n : ℝ)))
    (homega : ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (m.primeFactors.card : ℝ) <
        4 * Real.log n / Real.log (Real.log n))
    (hqpos : 0 < q) (hqlt : q < n ^ 2) :
    (q.primeFactors.card.choose k : ℝ) <
      20 * (Real.log n / Real.log (Real.log n)) ^ k := by
  let L := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  have hL : 0 < L := div_pos hlog hloglog
  have hw := homega q hqpos hqlt
  have hpow : (q.primeFactors.card : ℝ) ^ k < (4 * L) ^ k := by
    apply pow_lt_pow_left₀
    · simpa [L, mul_div_assoc] using hw
    · positivity
    · exact hk.ne'
  calc
    (q.primeFactors.card.choose k : ℝ)
        ≤ (q.primeFactors.card : ℝ) ^ k / Nat.factorial k :=
      Nat.choose_le_pow_div k q.primeFactors.card
    _ < (4 * L) ^ k / Nat.factorial k :=
      div_lt_div_of_pos_right hpow (by positivity)
    _ = ((4 : ℝ) ^ k / Nat.factorial k) * L ^ k := by
      rw [mul_pow]
      ring
    _ < 20 * L ^ k :=
      mul_lt_mul_of_pos_right (four_pow_div_factorial_lt_twenty k) (pow_pos hL k)
    _ = 20 * (Real.log n / Real.log (Real.log n)) ^ k := rfl

/-- **Martin's modular-inverse dispersion lemma** (published Lemma 10).

For all sufficiently large moduli `n`, if `M` has more than `C` elements,
each below `B` and each a product of `k` distinct primes avoiding `n`, then
for every nonzero residue `h`, at least `C / 2` of their inverse residues are
farther from zero than Martin's stated threshold. -/
theorem martin_inverse_dispersion (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (B C : ℝ) (M : Finset ℕ),
      0 < B → 0 < C →
      200 * (Real.log n / Real.log (Real.log n)) ^ k < C →
      C < n → C < M.card →
      (∀ m ∈ M, (m : ℝ) < B ∧ IsKPrimeProductAway k n m) →
      ∀ h : ℕ, 0 < h → h < n →
        C / 2 ≤
          ((M.filter fun m ↦
            dispersionThreshold n k B C < inverseDistance n h m).card : ℝ) := by
  have hllTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_primeFactors_card_lt_four_log_div_loglog,
    hllTop.eventually (eventually_gt_atTop (16 : ℝ))] with n homega hnll
  intro B C M hB hCpos hC hCn hCM hM h hhpos hhlt
  have hnpos : 0 < n := lt_trans hhpos hhlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have hn2 : 2 ≤ n := by omega
    exact_mod_cast hn2
  have hll : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (by norm_num) hnll
  let L := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  let X := C / (100 * L ^ k)
  let T := dispersionThreshold n k B C
  have hL : 0 < L := div_pos hlog hll
  have hLpow : 0 < L ^ k := pow_pos hL k
  have hC' : 200 * L ^ k < C := by simpa [L] using hC
  have hX : 2 < X := by
    change 2 < C / (100 * L ^ k)
    rw [lt_div_iff₀ (mul_pos (by norm_num) hLpow)]
    nlinarith
  have hlog_lt : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) := by
    have hlog_ne_one : Real.log (n : ℝ) ≠ 1 := by
      intro heq
      rw [heq, Real.log_one] at hnll
      norm_num at hnll
    have := Real.log_lt_sub_one_of_pos hlog hlog_ne_one
    linarith
  have hLone : 1 < L := by
    change 1 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
    rw [lt_div_iff₀ hll]
    simpa using hlog_lt
  have hden : 1 < 100 * L ^ k := by
    have hpowone : 1 ≤ L ^ k := one_le_pow₀ hLone.le
    nlinarith
  have hXltC : X < C := by
    simpa [X] using (div_lt_self hCpos hden)
  have hXltn : X < (n : ℝ) := hXltC.trans hCn
  have hTeq : T = X / (2 * B) := by
    dsimp [T, X, L, dispersionThreshold]
    rw [div_pow]
    field_simp [hB.ne', hlog.ne', hll.ne']
    norm_num
  let bad := M.filter fun m ↦ inverseDistance n h m ≤ T
  let good := M.filter fun m ↦ T < inverseDistance n h m
  by_contra hgoal
  have hgoodlt : (good.card : ℝ) < C / 2 := by
    have : ¬ C / 2 ≤ (good.card : ℝ) := by
      simpa [good, T] using hgoal
    exact lt_of_not_ge this
  have hpartition : bad.card + good.card = M.card := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := M) (p := fun m ↦ inverseDistance n h m ≤ T)
    have hcomp :
        (M.filter fun m ↦ ¬ inverseDistance n h m ≤ T) = good := by
      ext m
      simp [good]
    simpa [bad, hcomp] using hp
  have hbadlarge : C / 2 < (bad.card : ℝ) := by
    have hpartR : (bad.card : ℝ) + good.card = M.card := by exact_mod_cast hpartition
    nlinarith
  have hbad_nonempty : bad.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he] at hbadlarge
    simp at hbadlarge
    linarith
  have hquotient_bound : ∀ m ∈ bad, |(quotientIndex n h m : ℝ)| < X := by
    intro m hmbad
    have hmM : m ∈ M := (Finset.mem_filter.mp hmbad).1
    have hmdist : inverseDistance n h m ≤ T := (Finset.mem_filter.mp hmbad).2
    have hmB := (hM m hmM).1
    have hmprop := (hM m hmM).2
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hnpos.ne' hhpos hhlt hmcop
    let R : ℝ := (centeredInverse n h m).natAbs
    have hRpos : 0 < R := by
      dsimp [R]
      exact_mod_cast Int.natAbs_pos.mpr hrne
    have hRle : R ≤ (n : ℝ) * T := by
      have := hmdist
      rw [inverseDistance, div_le_iff₀ hnR] at this
      simpa [R, mul_comm] using this
    have hmR : (m : ℝ) * R < (n : ℝ) * X / 2 := by
      calc
        (m : ℝ) * R < B * R := mul_lt_mul_of_pos_right hmB hRpos
        _ ≤ B * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left hRle hB.le
        _ = (n : ℝ) * X / 2 := by rw [hTeq]; field_simp [hB.ne']
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hnpos.ne' hmcop
    have hspecR :
        (n : ℝ) * (quotientIndex n h m : ℝ) =
          (m : ℝ) * (centeredInverse n h m : ℝ) - h := by
      exact_mod_cast hspec
    have habs : |(centeredInverse n h m : ℝ)| = R := by
      dsimp [R]
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hrupper : (centeredInverse n h m : ℝ) ≤ R := by
      rw [← habs]
      exact le_abs_self _
    have hrlower : -R ≤ (centeredInverse n h m : ℝ) := by
      rw [← habs]
      exact neg_abs_le _
    have hhR : (h : ℝ) < n := by exact_mod_cast hhlt
    have hsupper : (quotientIndex n h m : ℝ) < X := by
      have hmposR : (0 : ℝ) ≤ m := by positivity
      nlinarith
    have hslower : -X < (quotientIndex n h m : ℝ) := by
      have hmposR : (0 : ℝ) ≤ m := by positivity
      nlinarith
    rw [abs_lt]
    exact ⟨hslower, hsupper⟩
  let Zs := bad.image (quotientIndex n h)
  let A : ℤ := ⌊X⌋
  have hA0 : 0 ≤ A := by
    change 0 ≤ ⌊X⌋
    rw [Int.floor_nonneg]
    linarith
  have hZsubset : Zs ⊆ Finset.Icc (-A) A := by
    intro z hz
    obtain ⟨m, hmbad, rfl⟩ := Finset.mem_image.mp hz
    have hs := hquotient_bound m hmbad
    rw [abs_lt] at hs
    rw [Finset.mem_Icc]
    constructor
    · by_contra hnot
      have hzInt : (quotientIndex n h m : ℤ) ≤ -A - 1 := by omega
      have hfloorlt : X < (A : ℝ) + 1 := by simp [A]
      have hzReal : (quotientIndex n h m : ℝ) ≤ (-A - 1 : ℤ) := by exact_mod_cast hzInt
      push_cast at hzReal
      linarith
    · by_contra hnot
      have hzInt : A + 1 ≤ (quotientIndex n h m : ℤ) := by omega
      have hfloorle : (A : ℝ) ≤ X := by simpa [A] using Int.floor_le X
      have hzReal : ((A + 1 : ℤ) : ℝ) ≤ quotientIndex n h m := by exact_mod_cast hzInt
      push_cast at hzReal
      have hfloorlt : X < (A : ℝ) + 1 := by simp [A]
      linarith
  have hZcard : (Zs.card : ℝ) < (5 / 2 : ℝ) * X := by
    have hcardle := Finset.card_le_card hZsubset
    have hcardInt := Int.card_Icc_of_le (-A) A (by omega)
    have hcardReal : ((Finset.Icc (-A) A).card : ℝ) = 2 * (A : ℝ) + 1 := by
      have hcardInt' : ((Finset.Icc (-A) A).card : ℤ) = 2 * A + 1 := by
        linarith
      exact_mod_cast hcardInt'
    have hfloorle : (A : ℝ) ≤ X := by simpa [A] using Int.floor_le X
    have hZle : (Zs.card : ℝ) ≤ 2 * (A : ℝ) + 1 := by
      rw [← hcardReal]
      exact_mod_cast hcardle
    nlinarith
  have hZnonempty : Zs.Nonempty := hbad_nonempty.image _
  have hfiber : ∀ z ∈ Zs,
      (((bad.filter fun m ↦ quotientIndex n h m = z).card : ℕ) : ℝ) <
        20 * L ^ k := by
    intro z hz
    obtain ⟨m, hmbad, hmz⟩ := Finset.mem_image.mp hz
    have hmM : m ∈ M := (Finset.mem_filter.mp hmbad).1
    have hmprop := (hM m hmM).2
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hnpos.ne' hhpos hhlt hmcop
    let q := (n * z + h).natAbs
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hnpos.ne' hmcop
    rw [hmz] at hspec
    have heq : (n : ℤ) * z + h = (m : ℤ) * centeredInverse n h m := by linarith
    have hqeq : q = m * (centeredInverse n h m).natAbs := by
      dsimp [q]
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    have hqpos : 0 < q := by
      rw [hqeq]
      exact Nat.mul_pos hmpos (Int.natAbs_pos.mpr hrne)
    have hq_lt : q < n ^ 2 := by
      have hqm : (q : ℝ) = (m : ℝ) * (centeredInverse n h m).natAbs := by
        exact_mod_cast hqeq
      have hmB := (hM m hmM).1
      have hmdist : inverseDistance n h m ≤ T := (Finset.mem_filter.mp hmbad).2
      have hRle : ((centeredInverse n h m).natAbs : ℝ) ≤ (n : ℝ) * T := by
        rw [inverseDistance, div_le_iff₀ hnR] at hmdist
        simpa [mul_comm] using hmdist
      have hRpos : (0 : ℝ) < (centeredInverse n h m).natAbs := by
        exact_mod_cast Int.natAbs_pos.mpr hrne
      have hqbound : (q : ℝ) < (n : ℝ) * X / 2 := by
        rw [hqm]
        calc
          (m : ℝ) * (centeredInverse n h m).natAbs <
              B * (centeredInverse n h m).natAbs :=
            mul_lt_mul_of_pos_right hmB hRpos
          _ ≤ B * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left hRle hB.le
          _ = (n : ℝ) * X / 2 := by rw [hTeq]; field_simp [hB.ne']
      have hnpow : (n : ℝ) * X / 2 < (n : ℝ) ^ 2 := by
        nlinarith
      exact_mod_cast hqbound.trans hnpow
    have hbadM : ∀ a ∈ bad, IsKPrimeProductAway k n a := by
      intro a ha
      exact (hM a (Finset.mem_filter.mp ha).1).2
    have hcardchoose := quotientIndex_fiber_card_le_choose hnpos.ne' hhpos hhlt bad hbadM z
    have hchoose := choose_primeFactors_lt_twenty_ratio_pow hk hlog hll homega hqpos hq_lt
    have hcardchooseR :
        ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ) ≤
          (q.primeFactors.card.choose k : ℝ) := by
      exact_mod_cast hcardchoose
    exact lt_of_le_of_lt hcardchooseR (by simpa [L, q] using hchoose)
  have hdecomp :
      (bad.card : ℝ) =
        ∑ z ∈ Zs, ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (s := bad) (t := Zs) (f := quotientIndex n h) (by
        intro m hm
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_coe.mp hm, rfl⟩))
    exact_mod_cast hnat
  have hbadupp : (bad.card : ℝ) < (Zs.card : ℝ) * (20 * L ^ k) := by
    rw [hdecomp]
    calc
      ∑ z ∈ Zs, ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ)
          < ∑ _z ∈ Zs, 20 * L ^ k := by
        exact Finset.sum_lt_sum_of_nonempty hZnonempty hfiber
      _ = (Zs.card : ℝ) * (20 * L ^ k) := by simp
  have hfinal : (bad.card : ℝ) < C / 2 := by
    calc
      (bad.card : ℝ) < (Zs.card : ℝ) * (20 * L ^ k) := hbadupp
      _ < ((5 / 2 : ℝ) * X) * (20 * L ^ k) :=
        mul_lt_mul_of_pos_right hZcard (mul_pos (by norm_num) hLpow)
      _ = C / 2 := by
        dsimp [X]
        field_simp [hLpow.ne']
        ring
  linarith

end

end Erdos285.Dispersion

end

/-! ### Upstream module `ErdosProblems/Erdos285/FourierBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exponential tail estimates for Martin's modular Fourier argument

The character-product estimate produces a bound of the shape
`2^C * exp (-X / 2)`.  This file records the exact elementary inequality
turning `2 * log n < X` into domination of all `n - 1` nonzero Fourier
frequencies by the zero frequency.
-/

namespace Erdos285.FourierBound

noncomputable section

/-- Exponential loss stronger than `exp (-2 log n)` makes the sum of the
`n - 1` nonzero Fourier modes strictly smaller than the zero mode. -/
theorem exp_half_tail_dominates {n C : ℕ} {X : ℝ} (hn : 1 < n)
    (hX : 2 * Real.log n < X) :
    ((n - 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ C * Real.exp (-X / 2)) < (2 : ℝ) ^ C := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hpred : (((n - 1 : ℕ) : ℝ)) < n := by
    exact_mod_cast Nat.pred_lt (Nat.ne_zero_of_lt hn)
  have hlog : Real.log n < X / 2 := by linarith
  have hexp : (n : ℝ) * Real.exp (-X / 2) < 1 := by
    rw [← Real.exp_log hnpos, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  have hpredexp : (((n - 1 : ℕ) : ℝ)) * Real.exp (-X / 2) < 1 := by
    exact (mul_lt_mul_of_pos_right hpred (Real.exp_pos _)).trans hexp
  calc
    (((n - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ C * Real.exp (-X / 2)) =
        (2 : ℝ) ^ C *
          ((((n - 1 : ℕ) : ℝ)) * Real.exp (-X / 2)) := by ring
    _ < (2 : ℝ) ^ C * 1 :=
      mul_lt_mul_of_pos_left hpredexp (pow_pos (by norm_num) C)
    _ = (2 : ℝ) ^ C := mul_one _

/-- A pointwise character-product decay estimate with exponent `X / 2`
implies inverse subset-sum surjectivity. -/
theorem inverse_subset_sum_surjective_of_exp_decay {n : ℕ} [NeZero n]
    (hn : 1 < n) (M : Finset ℕ) (a : ZMod n) (X : ℝ)
    (hcoeff : ∀ h : ZMod n, h ≠ 0 →
      ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
        (2 : ℝ) ^ M.card * Real.exp (-X / 2))
    (hX : 2 * Real.log n < X) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply Erdos285.Modular.inverse_subset_sum_surjective_of_fourier_bound
    M a ((2 : ℝ) ^ M.card * Real.exp (-X / 2)) hcoeff
  exact exp_half_tail_dominates hn hX

/-- Algebraic core of Martin's numerical estimate.  The left side is the
quantity obtained by clearing denominators from
`2L < C * (C * LL^k / (200 B L^k))^2`. -/
theorem martin_cubic_implies_threshold {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L)
    (hcubic :
      80000 * B ^ 2 * L ^ (2 * k + 1) < C ^ 3 * LL ^ (2 * k)) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  have hden : 0 < (200 * B * L ^ k) ^ 2 := by positivity
  rw [div_pow]
  rw [show C * ((C * LL ^ k) ^ 2 / (200 * B * L ^ k) ^ 2) =
    (C * (C * LL ^ k) ^ 2) / (200 * B * L ^ k) ^ 2 by ring]
  rw [lt_div_iff₀ hden]
  calc
    2 * L * (200 * B * L ^ k) ^ 2 =
        80000 * B ^ 2 * L ^ (2 * k + 1) := by ring
    _ < C ^ 3 * LL ^ (2 * k) := hcubic
    _ = C * (C * LL ^ k) ^ 2 := by ring

/-- Martin's published cardinality lower bound, written as a cube root of
one positive expression, implies the exponent needed by the Fourier tail.
This cube-root form is algebraically equal to
`200 B^(2/3) L^((2k+1)/3) / LL^(2k/3) < C`. -/
theorem martin_cardinality_bound_implies_threshold {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL)
    (hC :
      200 * (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) ^ (1 / 3 : ℝ) < C) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  let Q : ℝ := B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  have hbase : 0 ≤ 200 * Q ^ (1 / 3 : ℝ) := by positivity
  have hcubed : (200 * Q ^ (1 / 3 : ℝ)) ^ 3 < C ^ 3 :=
    pow_lt_pow_left₀ hC hbase (by norm_num)
  have hroot : (Q ^ (1 / 3 : ℝ)) ^ 3 = Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    norm_num
  have hcubed' : 8000000 * Q < C ^ 3 := by
    rw [mul_pow, hroot] at hcubed
    norm_num at hcubed ⊢
    exact hcubed
  have hLLpow : 0 < LL ^ (2 * k) := by positivity
  have hstrong :
      8000000 * B ^ 2 * L ^ (2 * k + 1) < C ^ 3 * LL ^ (2 * k) := by
    rw [show Q = B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k) by rfl] at hcubed'
    rw [show 8000000 * (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) =
      (8000000 * B ^ 2 * L ^ (2 * k + 1)) / LL ^ (2 * k) by ring,
      div_lt_iff₀ hLLpow] at hcubed'
    exact hcubed'
  apply martin_cubic_implies_threshold hB hL
  have hleft : 0 < B ^ 2 * L ^ (2 * k + 1) := by positivity
  nlinarith

/-- The cube-root normalization used above is exactly Martin's displayed
product of fractional powers. -/
theorem martin_cube_root_eq_factor_form {B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL) :
    (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) ^ (1 / 3 : ℝ) =
      B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast]
  rw [← Real.rpow_mul hB.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hLL.le]
  congr 2 <;> norm_num <;> ring_nf

/-- The published fractional-power cardinality condition directly yields
the exponent required for the Fourier tail. -/
theorem martin_published_cardinality_bound_implies_threshold
    {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL)
    (hC :
      200 * (B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3)) < C) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  apply martin_cardinality_bound_implies_threshold hB hL hLL
  rwa [martin_cube_root_eq_factor_form hB hL hLL]

end

end Erdos285.FourierBound

end

/-! ### Upstream module `ErdosProblems/Erdos285/SubsetSum.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's sparse modular subset-sum lemma

This file supplies the analytic bridge between Martin's centered-inverse
dispersion lemma and the exact finite-Fourier counting formula in
`Erdos285.Modular`.  If at least half of the indexed inverse residues stay a
scaled distance `δ` from zero at every nonzero frequency, then the associated
character product is at most

`2 ^ |M| * exp (-δ² |M|)`.

Martin's published lower bound on `|M|` makes this decay stronger than all
`n - 1` nonzero Fourier frequencies combined.  Consequently every residue
modulo `n` is a sum of inverses of a subset of `M`.
-/

namespace Erdos285.SubsetSum

open _root_.Finset
open _root_.Filter

noncomputable section

/-- Least absolute integer representative of the character argument used in
Martin's Fourier product. -/
def characterDistance (n : ℕ) (h : ZMod n) (m : ℕ) : ℕ :=
  (-((m : ZMod n)⁻¹ * h)).valMinAbs.natAbs

/-- The same identity, stated with the centered representative used by the
unconditional dispersion theorem. -/
theorem characterDistance_eq_dispersion_centeredInverse {n : ℕ} [NeZero n]
    (h : ZMod n) (m : ℕ) :
    characterDistance n h m =
      (Erdos285.Dispersion.centeredInverse n h.val m).natAbs := by
  rw [characterDistance, Erdos285.Dispersion.centeredInverse]
  rw [show ((h.val : ℕ) : ZMod n) = h by simp]
  rw [mul_comm]
  exact ZMod.natAbs_valMinAbs_neg _

/-- Half-angle identity for a point on the complex unit circle. -/
theorem norm_one_add_exp_two_pi (x : ℝ) :
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ =
      2 * |Real.cos (Real.pi * x)| := by
  have hid :
      (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * x) =
        Complex.exp (Real.pi * x * Complex.I) *
          (Complex.exp (-(Real.pi * x) * Complex.I) +
            Complex.exp (Real.pi * x * Complex.I)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    simp [add_comm]
  rw [hid, norm_mul, Complex.norm_exp]
  have htwo :
      Complex.exp (-(Real.pi * x) * Complex.I) +
          Complex.exp (Real.pi * x * Complex.I) =
        2 * Complex.cos (Real.pi * x) := by
    rw [add_comm, ← Complex.two_cos]
  rw [htwo]
  norm_num [Complex.mul_re]
  have harg : (Real.pi : ℂ) * x = ((Real.pi * x : ℝ) : ℂ) := by norm_num
  have hcos : Complex.cos ((Real.pi : ℂ) * x) =
      (Real.cos (Real.pi * x) : ℂ) :=
    (congrArg Complex.cos harg).trans (Complex.ofReal_cos _).symm
  have hncos := congrArg (fun z : ℂ ↦ ‖z‖) hcos
  rw [Complex.norm_real, Real.norm_eq_abs] at hncos
  exact hncos

/-- A standard additive-character factor is exponentially smaller than two
in terms of its centered distance from zero. -/
theorem norm_one_add_stdAddChar_le (n : ℕ) [NeZero n] (z : ZMod n) :
    ‖1 + ZMod.stdAddChar z‖ ≤
      2 * Real.exp (-(2 * (((z.valMinAbs : ℝ) / n) ^ 2))) := by
  conv_lhs => rw [← z.coe_valMinAbs]
  rw [ZMod.stdAddChar_coe]
  have hid :
      (2 * Real.pi * Complex.I * (z.valMinAbs : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * ((z.valMinAbs : ℝ) / n) := by
    push_cast
    ring
  rw [hid]
  calc
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * ((z.valMinAbs : ℝ) / n))‖ =
        2 * |Real.cos (Real.pi * ((z.valMinAbs : ℝ) / n))| := by
      have hcast : ((((z.valMinAbs : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          (z.valMinAbs : ℂ) / (n : ℂ) := by
        push_cast
        norm_cast
      have hnorm := norm_one_add_exp_two_pi ((z.valMinAbs : ℝ) / n)
      rw [hcast] at hnorm
      exact hnorm
    _ ≤ 2 * Real.exp (-(2 * (((z.valMinAbs : ℝ) / n) ^ 2))) := by
      gcongr
      apply UnitFractions.cos_bound_abs
      have hle := z.natAbs_valMinAbs_le
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      rw [show |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) by simp]
      have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
      rw [div_le_iff₀ hn]
      calc
        (z.valMinAbs.natAbs : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hle
        _ ≤ (n : ℝ) / 2 := Nat.cast_div_le
        _ = 1 / 2 * (n : ℝ) := by ring

/-- Uniform trivial bound for a standard character factor. -/
theorem norm_one_add_stdAddChar_le_two {n : ℕ} [NeZero n] (z : ZMod n) :
    ‖1 + ZMod.stdAddChar z‖ ≤ 2 := by
  calc
    ‖1 + ZMod.stdAddChar z‖ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar z‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, AddChar.norm_apply]; norm_num

/-- Product estimate when a designated subset of factors has an additional
multiplicative saving `rho`. -/
theorem norm_prod_le_two_pow_mul {M G : Finset ℕ} (f : ℕ → ℂ) (rho : ℝ)
    (hG : G ⊆ M) (hrho : 0 ≤ rho)
    (hall : ∀ m ∈ M, ‖f m‖ ≤ 2)
    (hgood : ∀ m ∈ G, ‖f m‖ ≤ 2 * rho) :
    ‖M.prod f‖ ≤ (2 : ℝ) ^ M.card * rho ^ G.card := by
  have hsplit : G.prod f * (M \ G).prod f = M.prod f := by
    simpa [mul_comm] using (Finset.prod_sdiff (f := f) hG)
  rw [← hsplit, norm_mul]
  calc
    ‖G.prod f‖ * ‖(M \ G).prod f‖ ≤
        ((G.prod fun _ ↦ (2 : ℝ) * rho) * ((M \ G).prod fun _ ↦ (2 : ℝ))) := by
      gcongr
      · simpa only [norm_prod] using
          Finset.prod_le_prod (fun _ _ ↦ by positivity) hgood
      · simpa only [norm_prod] using
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            (fun m hm ↦ hall m (Finset.mem_sdiff.mp hm).1)
    _ = ((2 : ℝ) * rho) ^ G.card * (2 : ℝ) ^ (M \ G).card := by simp
    _ = (2 : ℝ) ^ M.card * rho ^ G.card := by
      rw [mul_pow]
      rw [show (2 : ℝ) ^ G.card * rho ^ G.card * 2 ^ (M \ G).card =
          (2 ^ G.card * 2 ^ (M \ G).card) * rho ^ G.card by ring]
      congr 1
      rw [← pow_add]
      congr 1
      have hcard := Finset.card_sdiff_add_card_eq_card hG
      omega

/-- Real-cardinality version of the product estimate.  This is the form
needed to apply `Dispersion.martin_inverse_dispersion`, whose parameter `C`
may be any real number strictly below `M.card`. -/
theorem characterProduct_le_of_real_scaled_dispersion {n : ℕ} [NeZero n]
    (M : Finset ℕ) (h : ZMod n) (delta C : ℝ) (hdelta : 0 ≤ delta)
    (hdisp : C ≤
      2 * ((M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ)) :
    ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
      (2 : ℝ) ^ M.card * Real.exp (-(delta ^ 2 * C)) := by
  let G := M.filter fun m ↦ delta ≤ (characterDistance n h m : ℝ) / n
  have hG : G ⊆ M := filter_subset _ _
  have hall : ∀ m ∈ M,
      ‖1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤ 2 := by
    intro m _
    exact norm_one_add_stdAddChar_le_two _
  have hgood : ∀ m ∈ G,
      ‖1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
        2 * Real.exp (-(2 * delta ^ 2)) := by
    intro m hm
    have hmScale : delta ≤ (characterDistance n h m : ℝ) / n :=
      (mem_filter.mp hm).2
    let z : ZMod n := -((m : ZMod n)⁻¹ * h)
    have hbase := norm_one_add_stdAddChar_le n z
    have habs : |((z.valMinAbs : ℝ) / n)| =
        (characterDistance n h m : ℝ) / n := by
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      rw [show |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) by simp]
      rfl
    have hsq : delta ^ 2 ≤ ((z.valMinAbs : ℝ) / n) ^ 2 := by
      have hxabs : delta ≤ |((z.valMinAbs : ℝ) / n)| := by
        rw [habs]
        exact hmScale
      simpa only [sq_abs] using
        (sq_le_sq₀ hdelta (abs_nonneg ((z.valMinAbs : ℝ) / n))).2 hxabs
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
  have hbase := norm_prod_le_two_pow_mul
    (M := M) (G := G)
    (fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))
    (Real.exp (-(2 * delta ^ 2))) hG (Real.exp_pos _).le hall hgood
  refine hbase.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hhalf : C ≤ 2 * (G.card : ℝ) := by
    simpa [G] using hdisp
  nlinarith [sq_nonneg delta]

/-- Sparse Fourier branch with a real lower bound `C` for twice the number
of dispersed factors. -/
theorem inverse_subset_sum_surjective_of_real_scaled_dispersion
    {n : ℕ} [NeZero n]
    (hn : 1 < n) (M : Finset ℕ) (delta C : ℝ) (hdelta : 0 ≤ delta)
    (hdisp : ∀ h : ZMod n, h ≠ 0 → C ≤
      2 * ((M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ))
    (hdecay : 2 * Real.log n < delta ^ 2 * C) :
    ∀ a : ZMod n, ∃ K ⊆ M,
      K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  intro a
  apply Erdos285.FourierBound.inverse_subset_sum_surjective_of_exp_decay
    hn M a (2 * (delta ^ 2 * C))
  · intro h hh
    have hexp : -(2 * (delta ^ 2 * C)) / 2 = -(delta ^ 2 * C) := by ring
    rw [hexp]
    exact characterProduct_le_of_real_scaled_dispersion
      M h delta C hdelta (hdisp h hh)
  · have hpos : 0 < delta ^ 2 * C :=
      lt_trans (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hn))) hdecay
    nlinarith

/-- The lower bound on `B` in Martin's subset-sum lemma makes its displayed
cardinality expression strictly larger than the cardinality threshold in
the preceding dispersion lemma. -/
theorem martin_source_factor_gt_dispersion_factor
    {B L LL : ℝ} {k : ℕ} (hk : 0 < k)
    (hL : 0 < L) (hLL : 0 < LL)
    (hBsource :
      L ^ (((k - 1 : ℕ) : ℝ) / 2) /
          LL ^ ((k : ℝ) / 2) < B) :
    (L / LL) ^ k <
      B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by
  let A := L ^ (((k - 1 : ℕ) : ℝ) / 2) / LL ^ ((k : ℝ) / 2)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hpow : A ^ (2 / 3 : ℝ) < B ^ (2 / 3 : ℝ) :=
    Real.rpow_lt_rpow hA.le hBsource (by norm_num)
  have hrest : 0 < L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
      LL ^ (((2 * k : ℕ) : ℝ) / 3) := by positivity
  have heq : (L / LL) ^ k = A ^ (2 / 3 : ℝ) *
      (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3)) := by
    dsimp [A]
    rw [← Real.rpow_natCast]
    rw [Real.div_rpow hL.le hLL.le,
      Real.div_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul hL.le, ← Real.rpow_mul hLL.le]
    rw [div_mul_div_comm]
    rw [← Real.rpow_add hL, ← Real.rpow_add hLL]
    congr 2 <;>
      push_cast [Nat.cast_sub hk] <;>
      norm_num <;> ring
  calc
    (L / LL) ^ k = A ^ (2 / 3 : ℝ) *
        (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          LL ^ (((2 * k : ℕ) : ℝ) / 3)) := heq
    _ < B ^ (2 / 3 : ℝ) *
        (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          LL ^ (((2 * k : ℕ) : ℝ) / 3)) :=
      mul_lt_mul_of_pos_right hpow hrest
    _ = B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by ring

/-- Dense Cauchy--Davenport--Chowla branch, with the same bounded output
shape as the sparse theorem. -/
theorem bounded_inverse_subset_sum_of_card {n C : ℕ} [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hdense : n ≤ M.card) (hcard : M.card ≤ C) (a : ZMod n) :
    ∃ K ⊆ M, K.card ≤ C ∧
      K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  obtain ⟨K, hKM, hsum⟩ :=
    Erdos285.Modular.inverse_subset_sum_surjective_of_card n M hcoprime hdense a
  exact ⟨K, hKM, (card_le_card hKM).trans hcard, hsum⟩

/-- **Martin's prescribed inverse subset-sum lemma** (published Lemma 11).

For every fixed positive `k` and all sufficiently large moduli `n`, a set
`M` satisfying Martin's displayed lower bounds and whose elements are
products of `k` distinct primes avoiding `n` represents every residue as a
sum of inverses of a subset.  The subset cardinality is bounded by any
given `D` bounding `M.card`.

The proof uses Chowla's dense branch when `n ≤ M.card`.  Otherwise it
instantiates `Dispersion.martin_inverse_dispersion` at a real number strictly
between Martin's cardinality bound and `M.card`, then applies the finite
Fourier product estimate above. -/
theorem eventually_bounded_inverse_subset_sum_of_martin_hypotheses
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : ℕ) (B : ℝ) (M : Finset ℕ),
      M.card ≤ D →
      0 < B →
      Real.log n ^ (((k - 1 : ℕ) : ℝ) / 2) /
          Real.log (Real.log n) ^ ((k : ℝ) / 2) < B →
      200 *
          (B ^ (2 / 3 : ℝ) *
              Real.log n ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
            Real.log (Real.log n) ^ (((2 * k : ℕ) : ℝ) / 3)) <
        M.card →
      (∀ m ∈ M, (m : ℝ) < B ∧
        Erdos285.Dispersion.IsKPrimeProductAway k n m) →
      ∀ a : ZMod n, ∃ K : Finset ℕ, K ⊆ M ∧ K.card ≤ D ∧
        K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  have hllTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Erdos285.Dispersion.martin_inverse_dispersion k hk,
    eventually_gt_atTop (1 : ℕ),
    hllTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hMartin hn hnll
  intro D B M hMD hB hBsource hcardSource hM a
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
  by_cases hdense : n ≤ M.card
  · have hcoprime : ∀ m ∈ M, Nat.Coprime m n := by
      intro m hm
      exact Erdos285.Dispersion.isKPrimeProductAway_coprime (hM m hm).2
    exact bounded_inverse_subset_sum_of_card M hcoprime hdense hMD a
  · have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast hn)
    let S : ℝ :=
      200 *
        (B ^ (2 / 3 : ℝ) *
            Real.log n ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          Real.log (Real.log n) ^ (((2 * k : ℕ) : ℝ) / 3))
    let C : ℝ := (S + M.card) / 2
    have hSM : S < (M.card : ℝ) := by
      simpa [S] using hcardSource
    have hSC : S < C := by
      dsimp [C]
      linarith
    have hCM : C < (M.card : ℝ) := by
      dsimp [C]
      linarith
    have hSpos : 0 < S := by
      dsimp [S]
      positivity
    have hCpos : 0 < C := hSpos.trans hSC
    have hfactor := martin_source_factor_gt_dispersion_factor
      hk hlog hnll hBsource
    have hdispCard :
        200 * (Real.log n / Real.log (Real.log n)) ^ k < C := by
      calc
        200 * (Real.log n / Real.log (Real.log n)) ^ k < S := by
          dsimp [S]
          exact mul_lt_mul_of_pos_left hfactor (by norm_num)
        _ < C := hSC
    have hMlt : M.card < n := Nat.lt_of_not_ge hdense
    have hCn : C < (n : ℝ) := by
      have hMltR : (M.card : ℝ) < n := by exact_mod_cast hMlt
      exact hCM.trans hMltR
    have hDispersion := hMartin B C M hB hCpos hdispCard hCn hCM hM
    let delta : ℝ := Erdos285.Dispersion.dispersionThreshold n k B C
    have hdelta : 0 ≤ delta := by
      dsimp [delta, Erdos285.Dispersion.dispersionThreshold]
      positivity
    have hdecay : 2 * Real.log n < delta ^ 2 * C := by
      have hthreshold :=
        Erdos285.FourierBound.martin_published_cardinality_bound_implies_threshold
          hB hlog hnll hSC
      simpa [delta, S, Erdos285.Dispersion.dispersionThreshold, mul_comm] using
        hthreshold
    have hscaled : ∀ h : ZMod n, h ≠ 0 → C ≤
        2 * ((M.filter fun m ↦
          delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ) := by
      intro h hh
      have hhpos : 0 < h.val := ZMod.val_pos.mpr hh
      have hfar := hDispersion h.val hhpos (ZMod.val_lt h)
      let far := M.filter fun m ↦
        Erdos285.Dispersion.dispersionThreshold n k B C <
          Erdos285.Dispersion.inverseDistance n h.val m
      let scaled := M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n
      have hsub : far ⊆ scaled := by
        intro m hm
        have hm' := mem_filter.mp hm
        apply mem_filter.mpr
        refine ⟨hm'.1, ?_⟩
        have hle := le_of_lt hm'.2
        simpa [far, scaled, delta, Erdos285.Dispersion.inverseDistance,
          characterDistance_eq_dispersion_centeredInverse] using hle
      have hcards : far.card ≤ scaled.card := card_le_card hsub
      have hfarC : C ≤ 2 * (far.card : ℝ) := by
        have hfar' : C / 2 ≤ (far.card : ℝ) := by
          simpa [far] using hfar
        linarith
      calc
        C ≤ 2 * (far.card : ℝ) := hfarC
        _ ≤ 2 * (scaled.card : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcards) (by norm_num)
        _ = 2 * ((M.filter fun m ↦
            delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ) := by
          rfl
    obtain ⟨K, hKM, hsum⟩ :=
      inverse_subset_sum_surjective_of_real_scaled_dispersion
        hn M delta C hdelta hscaled hdecay a
    exact ⟨K, hKM, (card_le_card hKM).trans hMD, hsum⟩

end

end Erdos285.SubsetSum

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open _root_.Filter _root_.Real

open _root_.Real in
/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem _root_.Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Sobolev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction SchwartzMap  BigOperators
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

/-! ### Upstream module `PrimeNumberTheoremAnd/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open FourierTransform _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction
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

/-! ### Upstream module `PrimeNumberTheoremAnd/Defs.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open _root_.Filter _root_.Topology

section
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop

-- to replace existing `isLittleO_const_id_atTop`
open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact

-- to replace existing `isLittleO_const_id_atBot`
open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact

open _root_.Asymptotics in
theorem _root_.Asymptotics.IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/SmoothExistence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

set_option lang.lemmaCmd true

open _root_.MeasureTheory _root_.Set _root_.Real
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

/-! ### Upstream module `PrimeNumberTheoremAnd/Wiener.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

set_option lang.lemmaCmd true
set_option backward.isDefEq.respectTransparency false

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open _root_.Real BigOperators _root_.ArithmeticFunction _root_.MeasureTheory _root_.Filter _root_.Set FourierTransform LSeries
  Asymptotics SchwartzMap
open _root_.Complex hiding log
open scoped _root_.Topology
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
attribute [fun_prop] Real.continuous_fourierChar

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

open _root_.Finset in
lemma _root_.Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
lemma _root_.Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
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

open _root_.Filter in
lemma _root_.Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma _root_.BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma _root_.BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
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
    _root_.Filter.tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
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
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := _root_.Filter.tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    _root_.Filter.tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := _root_.Filter.tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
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

open _root_.Asymptotics in
lemma _root_.Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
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

open _root_.Asymptotics in
lemma _root_.Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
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

open _root_.Real in
lemma _root_.Real.log_eventually_gt_atTop (a : ℝ) :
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

-- #print axioms WeakPNT

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Consequences.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

set_option lang.lemmaCmd true

open _root_.ArithmeticFunction hiding log
open _root_.Nat hiding log
open _root_.Finset
open BigOperators _root_.Filter _root_.Real _root_.Asymptotics _root_.MeasureTheory _root_.intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega _root_.Chebyshev

lemma th43_b (x : ℝ) (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ =
      θ x / log x + ∫ t in Set.Icc 2 x, θ t / (t * (Real.log t) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

open _root_.Asymptotics in
/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem _root_.Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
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

lemma prime_in_gap' (a b : ℕ) (h : a.primeCounting < b.primeCounting)
    : ∃ (p : ℕ), p.Prime ∧ (a + 1) ≤ p ∧ p < (b + 1) := by
  obtain ⟨p, hp, pp⟩ := exists_of_count_lt_count h
  exact ⟨p, pp, hp.left, hp.right⟩

lemma prime_in_gap (a b : ℝ) (ha : 0 < a)
    (h : ⌊a⌋₊.primeCounting < ⌊b⌋₊.primeCounting)
    : ∃(p : ℕ), p.Prime ∧ a < p ∧ p ≤ b := by

  have hab : ⌊a⌋₊ < ⌊b⌋₊ := Monotone.reflect_lt Nat.monotone_primeCounting h
  obtain ⟨w, h, ha, hb⟩ := prime_in_gap' ⌊a⌋₊ ⌊b⌋₊ h
  refine ⟨w, h, lt_of_floor_lt ha, ?_⟩
  have : a < b := by
    by_contra h
    cases lt_or_eq_of_le <| le_of_not_gt h with
    | inl hh => linarith [floor_le_floor <| le_of_lt hh]
    | inr hh =>
      rw [hh] at hab
      rwa [←lt_self_iff_false ⌊a⌋₊]
  by_contra h
  have : ⌊b⌋₊ < w := floor_lt (by linarith) |>.mpr (lt_of_not_ge h)
  have : ⌊b⌋₊ + 1 ≤ w := by linarith
  linarith

lemma bound_f_second_term (f : ℝ → ℝ) (hf : Tendsto f atTop (nhds 0)) (δ : ℝ) (hδ : δ > 0) :
    ∀ᶠ x : ℝ in atTop, (1 + f x) < (1 + δ) := by
  have bound_one_plus_f: ∀ y: ℝ, ∀ z: ℝ, |f y| < z → 1 + (f y) < 1 + z := by
    intro y z hf
    by_cases f_pos: 0 < f y
    · rw [abs_of_pos f_pos] at hf
      linarith
    · rw [not_lt] at f_pos
      rw [abs_of_nonpos f_pos] at hf
      linarith

  have f_small := NormedAddGroup.tendsto_nhds_zero.mp hf δ hδ
  simp only [norm_eq_abs, eventually_atTop] at f_small
  obtain ⟨p, hp⟩ := f_small

  let a := ((max 1 p) : ℝ)
  have ha: ∀ b: ℝ, a ≤ b → |f b| < δ := by
    intro b hb
    have b_ge_p: p ≤ b := by
      have a_ge_p: p ≤ a := by simp [a]
      linarith
    exact hp b b_ge_p

  rw [Filter.eventually_atTop]

  use a
  intro b hb
  exact bound_one_plus_f b δ (ha b (by linarith))

lemma bound_f_first_term {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : Tendsto f atTop (nhds 0)) (δ : ℝ) (hδ : δ > 0) :
    ∀ᶠ x: ℝ in atTop, (1 + f ((1 + ε) * x)) > (1 - δ)  := by
  have bound_one_plus_f: ∀ y: ℝ, ∀ z: ℝ, |f y| < z → 1 + (f y) > 1 - z := by
    intro y z hf
    by_cases f_pos: 0 < f y
    · rw [abs_of_pos f_pos] at hf
      linarith
    · rw [not_lt] at f_pos
      rw [abs_of_nonpos f_pos] at hf
      linarith

  have f_small := NormedAddGroup.tendsto_nhds_zero.mp hf δ hδ
  simp only [norm_eq_abs, eventually_atTop] at f_small
  obtain ⟨p, hp⟩ := f_small

  let a := ((max 1 p) : ℝ)
  have ha: ∀ b: ℝ, a ≤ b → |f b| < δ := by
    intro b hb
    have b_ge_p: p ≤ b := by
      have a_ge_p: p ≤ a := by simp [a]
      linarith
    exact hp b b_ge_p

  rw [Filter.eventually_atTop]

  use a
  intro b hb

  have a_pos: 0 < a := by
    simp [a]

  have pos_mul: ∀ x y z : ℝ, 0 < x → 0 < y → 1 < z → x ≤ y → x < y * z := by
    intro x y z _ hy hz hlt
    have y_lt: y < y * z := by
      exact (lt_mul_iff_one_lt_right hy).mpr hz
    linarith

  have mul_increase: a ≤ (1 + ε) * b := by
    simp only [a] at hb
    have a_le := pos_mul a b (1 + ε) a_pos (by linarith) (by linarith) (by linarith)
    linarith

  exact bound_one_plus_f ((1 + ε) * b) δ (ha ((1 + ε) * b) mul_increase)

lemma smaller_terms {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (hf : Tendsto f atTop (nhds 0)) (δ : ℝ)
    (hδ : δ > 0) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * ((1 + ε) * x / (Real.log ((1 + ε) * x))) <
      (1 + f ((1 + ε) * x)) * ((1 + ε) * x / (Real.log ((1 + ε) * x))) := by
  have first_term := bound_f_first_term hε f hf δ hδ
  simp only [gt_iff_lt, eventually_atTop] at first_term
  obtain ⟨p, hp⟩ := first_term
  simp only [eventually_atTop]
  let a := max p 1
  have ha: ∀ (b : ℝ), a ≤ b → 1 - δ < 1 + f ((1 + ε) * b) := by
    intro b hb
    have a_ge_p: p ≤ a := by
      simp [a]
    specialize hp b (by linarith)
    exact hp
  use a
  intro b hb
  rw [mul_lt_mul_iff_left₀]
  · exact ha b hb
  · simp only [sup_le_iff, a] at hb
    have b_ge_one: 1 ≤ b := hb.2
    have log_pos: Real.log ((1 + ε) *b) > 0 := by
      have one_pplus_pos: 1 < (1 + ε) := by linarith
      refine (Real.log_pos_iff ?_).mpr ?_
      · positivity
      · exact one_lt_mul_of_lt_of_le one_pplus_pos b_ge_one

    positivity

lemma second_smaller_terms (f : ℝ → ℝ) (hf : Tendsto f atTop (nhds 0)) (δ : ℝ) (hδ : δ > 0) :
    ∀ᶠ x : ℝ in atTop,
      (1 + δ) * (x / Real.log x) > (1 + f x) * (x / Real.log x) := by
  have first_term := bound_f_second_term f hf δ hδ

  simp only [_root_.add_lt_add_iff_left, eventually_atTop] at first_term
  obtain ⟨p, hp⟩ := first_term
  simp only [gt_iff_lt, eventually_atTop]
  let a := max p 2
  have ha: ∀ (b : ℝ), a ≤ b → 1 + δ > 1 + f ( b) := by
    intro b hb
    have a_ge_p: p <= a := by simp [a]
    specialize hp b (by linarith)
    linarith
  use a
  intro b hb
  specialize ha b hb
  have rhs_nonzero:  b / log ( b) > 0 := by
    simp only [sup_le_iff, a] at hb
    obtain ⟨_, hb2⟩ := hb
    have log_pos: Real.log (b) > 0 := by
      refine (Real.log_pos_iff ?_).mpr ?_
      · positivity
      · linarith
    positivity
  rw [mul_lt_mul_iff_left₀]
  · exact ha
  · linarith

lemma x_log_x_atTop : Filter.Tendsto (fun x => x / Real.log x) Filter.atTop Filter.atTop := by
  have inv_log_x_div := Filter.Tendsto.comp (f := fun x => Real.log x / x) (g := fun x => x⁻¹)
    (x := Filter.atTop) (y := (nhdsWithin 0 (Set.Ioi 0))) (z := Filter.atTop) ?_ ?_
  · simp_rw [Function.comp_def, inv_div] at inv_log_x_div
    exact inv_log_x_div
  · exact tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have log_div_x := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by simp)
      simp only [pow_one, one_mul, add_zero] at log_div_x
      exact log_div_x
    · simp only [Set.mem_Ioi, eventually_atTop]
      use 2
      intro x hx
      have log_pos: 0 < Real.log x := by
        refine (Real.log_pos_iff ?_).mpr ?_ <;> linarith
      positivity

lemma tendsto_by_squeeze (ε : ℝ) (hε : ε > 0) :
    Tendsto (fun (x : ℝ) => (Nat.primeCounting ⌊(1 + ε) * x⌋₊ : ℝ) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop atTop := by
  obtain ⟨c, hc, pi_x_eq⟩ := pi_alt
  rw [Asymptotics.isLittleO_iff_tendsto (by simp)] at hc
  conv =>
    arg 1
    intro x
    rw [pi_x_eq]
    rw [pi_x_eq]
  simp only [div_one] at hc

  -- (1 + δ) * (( x / (Real.log (x)))) > (1 + f ( x)) * ( x / (Real.log (x)))

  let d: ℝ := ε/(2*(2 + ε))
  have hd: 0 < d := by positivity
  have first_helper := smaller_terms hε c hc (d) hd
  have second_helper := second_smaller_terms c hc d hd

  apply Filter.tendsto_atTop_mono' (f₁ := fun x => (
      ((1 - d) * ((1 + ε) * x / log ((1 + ε) * x)))
      -
      ((1 + d) * (x / log x)))
    )
  · rw [Filter.EventuallyLE]

    simp only [eventually_atTop] at first_helper
    simp only [gt_iff_lt, eventually_atTop] at second_helper

    obtain ⟨a1, ha1⟩ := first_helper
    obtain ⟨a2, ha2⟩ := second_helper

    simp only [eventually_atTop]

    use (max a1 a2)
    intro b hb

    have lt_compare: ∀ a b c d : ℝ, a < c ∧ b > d → a - b ≤ c - d := by
      intro a b c d h_lt
      obtain ⟨a_lt, b_gt⟩ := h_lt
      linarith

    apply lt_compare
    simp only [sup_le_iff] at hb
    specialize ha1 b hb.1
    specialize ha2 b hb.2
    field_simp
    field_simp at ha1 ha2
    exact ⟨ha1, ha2⟩
  · rw [← Filter.tendsto_comp_val_Ioi_atTop (a := 1)]
    have log_split: ∀ x: Set.Ioi 1, x.val / log ((1 + ε) * x.val) =
      x.val / (log (1 + ε) + log (x.val)) := by
      intro x
      have x_ge_one: 1 < x.val := Set.mem_Ioi.mp x.property
      rw [Real.log_mul (by linarith) (by linarith)]

    have log_factor: ∀ x: Set.Ioi 1, x.val / (log (1 + ε) + log (x.val)) =
      x.val / ((1 + (log (1 + ε)/(log x.val))) * (log x.val)) := by
      intro x
      have : log (x.val) ≠ 0 := by
        have pos := Real.log_pos x.property
        linarith
      field_simp
      rw [add_comm]

    conv at log_factor =>
      intro x
      rhs
      rw [div_mul_eq_div_mul_one_div]

    conv =>
      arg 1
      intro x
      lhs
      rw [mul_div_assoc]
      rw [log_split x]

    conv =>
      arg 1
      intro x
      lhs
      rw [log_factor]

    suffices Tendsto (fun x : Set.Ioi (1 : ℝ) ↦ (1 - d) * ((1 + ε) * x) /
      ((1 + log (1 + ε) / log x) * log x) - (1 + d) * x / log x) atTop atTop by
      field_simp at this ⊢
      exact this
    conv =>
      arg 1
      intro x
      rw [sub_eq_add_neg]
      rw [← neg_div]
      rw [div_add_div]
      · skip
      tactic =>
        simp only [ne_eq, _root_.mul_eq_zero, log_eq_zero, not_or]
        have x_pos := x.property
        simp_rw [Set.Ioi, Set.mem_ofPred_eq] at x_pos
        refine ⟨?_, by linarith, by linarith, by linarith⟩
        have log_num_pos: 0 < log (1 + ε) := by
          exact Real.log_pos (by linarith)
        have log_denom_pos: 0 < log x := by
          exact Real.log_pos x.property
        positivity
      tactic =>
        have pos := Real.log_pos (x.property)
        linarith

    conv =>
      arg 1
      intro x
      equals ↑x * (log ↑x * ((1 + ε) * (1 - d)) -
          (1 + log (1 + ε) / log ↑x) * ((1 + d) * log ↑x)) /
        (log ↑x * ((1 + log (1 + ε) / log ↑x) * log ↑x)) =>
        ring

    simp only [mul_div_mul_comm]
    conv =>
      arg 1
      intro x
      rw [mul_comm]

    apply Filter.Tendsto.pos_mul_atTop (C := (1 + ε) * (1 - d) - (1 + d))
    · simp only [d, sub_pos]
      field_simp
      ring_nf
      rw [add_assoc]
      rw [add_lt_add_iff_left]
      apply lt_of_sub_pos
      ring_nf
      positivity
    · conv =>
        arg 1
        intro x
        lhs
        rhs
        equals (log x.val) * ((1 + log (1 + ε) / log ↑x) * ((1 + d))) =>
          ring

      simp_rw [← mul_sub]
      conv =>
        arg 1
        intro x
        rhs
        rw [mul_comm]

      simp only [mul_div_mul_comm]
      conv =>
        arg 1
        intro x
        lhs
        equals 1 =>
          have log_pos := Real.log_pos x.property
          field_simp

      simp only [one_mul]
      conv =>
        arg 3
        equals nhds (((1 + ε) * (1 - d) - (1 + d)) / 1) => simp

      apply Filter.Tendsto.div
      · apply Filter.Tendsto.sub
        · simp
        · conv =>
            arg 3
            equals nhds (1 * (1 + d)) => simp
          apply Filter.Tendsto.mul
          · conv =>
              arg 3
              equals nhds (1 + 0) => simp
            apply Filter.Tendsto.add
            · simp
            · apply Filter.Tendsto.div_atTop (a := log (1 + ε))
              · simp
              · simp only [tendsto_comp_val_Ioi_atTop]
                exact tendsto_log_atTop
          · simp
      · conv =>
          arg 3
          equals nhds (1 + 0) => simp
        apply Filter.Tendsto.add
        · simp
        · apply Filter.Tendsto.div_atTop (a := log (1 + ε))
          · simp
          · simp only [tendsto_comp_val_Ioi_atTop]
            exact tendsto_log_atTop
      · simp
    · let x_div_log (x: ℝ) := x / Real.log x
      conv =>
        arg 1
        equals (fun (x : Set.Ioi 1) => x_div_log x.val) => rfl

      rw [Filter.tendsto_comp_val_Ioi_atTop (a := 1)]
      exact x_log_x_atTop

theorem prime_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p < (1 + ε) * x := by
  have squeeze := tendsto_by_squeeze (ε/2) (by linarith)
  rw [Filter.tendsto_iff_forall_eventually_mem] at squeeze
  specialize squeeze (Set.Ici 1) (by exact Ici_mem_atTop 1)
  simp only [Set.mem_Ici, eventually_atTop] at squeeze
  obtain ⟨a, ha⟩ := squeeze
  rw [eventually_atTop]
  use (max a 1)
  intro b hb
  have hb' : a ≤ b ∧ 1 ≤ b := max_le_iff.mp hb
  specialize ha b hb'.1

  have val_lt : (⌊b⌋₊.primeCounting : ℝ) < ⌊(1 + ε/2) * b⌋₊.primeCounting := by linarith
  norm_cast at val_lt

  have jump := prime_in_gap b ((1 + ε/2) * b) (by linarith) val_lt
  obtain ⟨p, hp, b_lt_p, p_le⟩ := jump
  have p_lt: p < (1 + ε) * b := by
    linarith
  use p

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma12Candidates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The four-prime candidate family in Martin's Lemma 12

This file constructs the candidate multipliers used in the large-prime-power
elimination step.  For a scale `t`, the source primes lie in `(c*t,t]`, with
the prime below the prime power being eliminated removed.  Candidate
multipliers are products of four-element subsets of that prime band.

The construction is deliberately separated from the modular dispersion
argument.  Its exported facts are unconditional: exact cardinality, unique
factorisation, the product interval, coprimality to the eliminated prime
power, and a sharp description of all prime factors.  A final existence
theorem extracts a candidate family of any prescribed cardinality allowed by
the prime-number-theorem count.
-/

namespace Erdos285.Lemma12Candidates

open _root_.Filter _root_.Finset _root_.Real _root_.Asymptotics
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285.PrimePowers

/-- The nonnegative fourth root, expressed using two square roots so that its
fourth-power identity is elementary. -/
def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma fourthRoot_nonneg (x : ℝ) : 0 ≤ fourthRoot x := Real.sqrt_nonneg _

lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x := by
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

lemma fourthRoot_lt_one {x : ℝ} (hx1 : x < 1) : fourthRoot x < 1 := by
  apply (Real.sqrt_lt' (by norm_num)).2
  apply (Real.sqrt_lt' (by norm_num)).2
  simpa using hx1

lemma fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
  rw [show fourthRoot x ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 by
      simp only [fourthRoot]; ring,
    Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- Primes in the half-open real interval `(c*t,t]`. -/
def primeBand (c t : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊t⌋₊ \ Nat.primesLE ⌊c * t⌋₊

/-- The prime band with the base prime of the current prime power removed. -/
def candidatePrimes (p : ℕ) (c t : ℝ) : Finset ℕ :=
  (primeBand c t).erase p

/-- Products of four distinct primes from the candidate band. -/
def rawCandidates (p : ℕ) (c t : ℝ) : Finset ℕ :=
  ((candidatePrimes p c t).powersetCard 4).image fun S ↦ S.prod id

lemma mem_primeBand {c t : ℝ} {r : ℕ} (_hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ primeBand c t) :
    r.Prime ∧ c * t < r ∧ (r : ℝ) ≤ t := by
  rw [primeBand, Finset.mem_sdiff] at hr
  have hrUpper := Nat.mem_primesLE.mp hr.1
  have hrLower : ⌊c * t⌋₊ < r := by
    simpa [Nat.mem_primesLE, hrUpper.2] using hr.2
  refine ⟨hrUpper.2, Nat.lt_of_floor_lt hrLower, ?_⟩
  exact (Nat.cast_le.mpr hrUpper.1).trans (Nat.floor_le ht)

lemma mem_candidatePrimes {p r : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ candidatePrimes p c t) :
    r.Prime ∧ r ≠ p ∧ c * t < r ∧ (r : ℝ) ≤ t := by
  rw [candidatePrimes, Finset.mem_erase] at hr
  have hband := mem_primeBand hc ht hr.2
  exact ⟨hband.1, hr.1, hband.2.1, hband.2.2⟩

lemma candidatePrime_pos {p r : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ candidatePrimes p c t) : 0 < r :=
  (mem_candidatePrimes hc ht hr).1.pos

private lemma product_of_primes_factors_toFinset {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (S.prod id).primeFactorsList.toFinset = S := by
  have hprod : (S.sort (· ≤ ·)).prod = S.prod id := by
    calc
      (S.sort (· ≤ ·)).prod = (S.sort (· ≤ ·)).toFinset.prod id := by
        simpa using (List.prod_toFinset id (S.sort_nodup (· ≤ ·))).symm
      _ = S.prod id := by rw [Finset.sort_toFinset]
  have hprime : ∀ p ∈ S.sort (· ≤ ·), p.Prime := by
    intro p hp
    exact hS p ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hperm : List.Perm (S.sort (· ≤ ·)) (S.prod id).primeFactorsList :=
    Nat.primeFactorsList_unique hprod hprime
  exact (List.toFinset_eq_of_perm _ _ hperm).symm.trans (Finset.sort_toFinset _ _)

lemma prod_injective_on_candidatePrimeSubsets (p : ℕ) (c t : ℝ) :
    Set.InjOn (fun S : Finset ℕ ↦ S.prod id) (candidatePrimes p c t).powerset := by
  intro A hA B hB hprod
  have hAprime : ∀ r ∈ A, r.Prime := by
    intro r hr
    have hr' := Finset.mem_powerset.mp hA hr
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp hr').2).1).2
  have hBprime : ∀ r ∈ B, r.Prime := by
    intro r hr
    have hr' := Finset.mem_powerset.mp hB hr
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp hr').2).1).2
  change A.prod id = B.prod id at hprod
  calc
    A = (A.prod id).primeFactorsList.toFinset :=
      (product_of_primes_factors_toFinset hAprime).symm
    _ = (B.prod id).primeFactorsList.toFinset := by rw [hprod]
    _ = B := product_of_primes_factors_toFinset hBprime

lemma rawCandidates_card (p : ℕ) (c t : ℝ) :
    (rawCandidates p c t).card = Nat.choose (candidatePrimes p c t).card 4 := by
  rw [rawCandidates, Finset.card_image_iff.mpr]
  · exact Finset.card_powersetCard 4 (candidatePrimes p c t)
  · apply (prod_injective_on_candidatePrimeSubsets p c t).mono
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1

lemma rawCandidates_card_lower (p : ℕ) (c t : ℝ) :
    ((((candidatePrimes p c t).card + 1 - 4 : ℕ) : ℝ) ^ 4) /
        ((Nat.factorial 4 : ℕ) : ℝ) ≤
      (rawCandidates p c t).card := by
  rw [rawCandidates_card]
  exact Nat.pow_le_choose 4 (candidatePrimes p c t).card

lemma mem_rawCandidates_source {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) :
    ∃ S ⊆ candidatePrimes p c t, S.card = 4 ∧ n = S.prod id := by
  rw [rawCandidates, Finset.mem_image] at hn
  obtain ⟨S, hS, rfl⟩ := hn
  exact ⟨S, (Finset.mem_powersetCard.mp hS).1,
    (Finset.mem_powersetCard.mp hS).2, rfl⟩

lemma rawCandidate_isKPrimeProductAway {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hn : n ∈ rawCandidates p c t) :
    Erdos285.Dispersion.IsKPrimeProductAway 4 (p ^ ν) n := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  refine ⟨S, hcard, ?_, rfl⟩
  intro r hr
  have hrC := Finset.mem_erase.mp (hS hr)
  have hrPrime : r.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2
  refine ⟨hrPrime, ?_⟩
  exact hrPrime.coprime_iff_not_dvd.mp
    (Nat.Coprime.pow_right ν ((Nat.coprime_primes hrPrime hp).2 hrC.1))

lemma rawCandidate_coprime_primePow {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hn : n ∈ rawCandidates p c t) :
    Nat.Coprime n (p ^ ν) :=
  Erdos285.Dispersion.isKPrimeProductAway_coprime
    (rawCandidate_isKPrimeProductAway hp hn)

lemma rawCandidate_pos {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hn : n ∈ rawCandidates p c t) : 0 < n := by
  obtain ⟨S, hS, -, rfl⟩ := mem_rawCandidates_source hn
  exact Finset.prod_pos fun r hr ↦ candidatePrime_pos hc ht (hS hr)

lemma rawCandidate_upper {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hn : n ∈ rawCandidates p c t) :
    (n : ℝ) ≤ t ^ 4 := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  calc
    ∏ r ∈ S, (r : ℝ) ≤ ∏ _r ∈ S, t := by
      exact Finset.prod_le_prod (fun _ _ ↦ by positivity)
        (fun r hr ↦ (mem_candidatePrimes hc ht (hS hr)).2.2.2)
    _ = t ^ 4 := by simp [Finset.prod_const, hcard]

lemma rawCandidate_upper_strict {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hn : n ∈ rawCandidates p c t) :
    (n : ℝ) < t ^ 4 := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hSne
  have hEraseCard : (S.erase r).card = 3 := by
    rw [Finset.card_erase_of_mem hr, hcard]
  have hErase : (S.erase r).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsErase⟩ := hErase
  have hs : s ∈ S := Finset.mem_of_mem_erase hsErase
  have hsr : s ≠ r := (Finset.mem_erase.mp hsErase).1
  have hrle := (mem_candidatePrimes hc ht.le (hS hr)).2.2.2
  have hsle := (mem_candidatePrimes hc ht.le (hS hs)).2.2.2
  have hstrict : ∃ u ∈ S, (u : ℝ) < t := by
    by_cases hrt : (r : ℝ) < t
    · exact ⟨r, hr, hrt⟩
    · have hre : (r : ℝ) = t := le_antisymm hrle (le_of_not_gt hrt)
      have hst : (s : ℝ) < t := by
        by_contra hnst
        have hse : (s : ℝ) = t := le_antisymm hsle (le_of_not_gt hnst)
        apply hsr
        exact_mod_cast hse.trans hre.symm
      exact ⟨s, hs, hst⟩
  calc
    ∏ u ∈ S, (u : ℝ) < ∏ _u ∈ S, t := by
      apply Finset.prod_lt_prod
      · intro u hu
        exact_mod_cast (mem_candidatePrimes hc ht.le (hS hu)).1.pos
      · intro u hu
        exact (mem_candidatePrimes hc ht.le (hS hu)).2.2.2
      · exact hstrict
    _ = t ^ 4 := by simp [Finset.prod_const, hcard]

lemma rawCandidate_lower {p n : ℕ} {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hn : n ∈ rawCandidates p c t) :
    (c * t) ^ 4 < (n : ℝ) := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprod : (c * t) ^ S.card < ∏ r ∈ S, (r : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty
      (fun _ _ ↦ mul_pos hc ht)
      (fun r hr ↦ (mem_candidatePrimes hc.le ht.le (hS hr)).2.2.1) hSne
  simpa [hcard] using hprod

/-! ## Prime-number-theorem count -/

lemma primeBand_card_eq {c t : ℝ} (_hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 ≤ t) :
    ((primeBand c t).card : ℝ) =
      Nat.primeCounting ⌊t⌋₊ - Nat.primeCounting ⌊c * t⌋₊ := by
  have hct : c * t ≤ t := by nlinarith
  have hfloor : ⌊c * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hct
  have hsub : Nat.primesLE ⌊c * t⌋₊ ⊆ Nat.primesLE ⌊t⌋₊ :=
    Nat.primesLE_mono hfloor
  rw [primeBand, Finset.card_sdiff_of_subset hsub,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [Nat.cast_sub (Nat.monotone_primeCounting hfloor)]

/-- A fixed positive-width multiplicative prime band contains a positive
multiple of `t/log t` primes.  The constant is intentionally loose. -/
theorem eventually_primeBand_card_lower {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ t : ℝ in atTop,
      (1 - c) * t / (4 * Real.log t) ≤ ((primeBand c t).card : ℝ) := by
  let η : ℝ := (1 - c) / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by dsimp [η]; nlinarith
  obtain ⟨e, he, hpi⟩ := pi_alt
  have heBound := he.bound hη
  have hscale : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have heBoundScaled := hscale.eventually heBound
  filter_upwards [heBound, heBoundScaled, eventually_gt_atTop (max 2 (1 / c + 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (-Real.log c / η)]
      with t het hect ht hlogLarge
  have ht2 : 2 < t := (le_max_left (2 : ℝ) (1 / c + 1)).trans_lt ht
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hctpos : 0 < c * t := mul_pos hc htpos
  have hctone : 1 < c * t := by
    have htlarge : 1 / c + 1 < t := lt_of_le_of_lt (le_max_right 2 (1 / c + 1)) ht
    have hcInv : c * (1 / c) = 1 := by field_simp
    nlinarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogct : 0 < Real.log (c * t) := Real.log_pos hctone
  have hlogCompare : (1 - η) * Real.log t ≤ Real.log (c * t) := by
    rw [Real.log_mul hc.ne' htpos.ne']
    have := mul_le_mul_of_nonneg_left hlogLarge hη.le
    field_simp [hη.ne'] at this
    nlinarith
  have heLower : 1 - η ≤ 1 + e t := by
    have := (abs_le.mp (show |e t| ≤ η by simpa using het)).1
    linarith
  have heUpper : 1 + e (c * t) ≤ 1 + η := by
    have := (abs_le.mp (show |e (c * t)| ≤ η by simpa using hect)).2
    linarith
  have hpiLower : (1 - η) * (t / Real.log t) ≤
      Nat.primeCounting ⌊t⌋₊ := by
    rw [hpi t]
    simpa [mul_div_assoc] using
      mul_le_mul_of_nonneg_right heLower (div_nonneg ht0 hlogt.le)
  have hcoeff : 0 ≤ (1 + η) * c / (1 - η) := by positivity
  have hden : 1 - η ≠ 0 := ne_of_gt (sub_pos.mpr hη1)
  have hpiUpper : (Nat.primeCounting ⌊c * t⌋₊ : ℝ) ≤
      ((1 + η) * c / (1 - η)) * (t / Real.log t) := by
    rw [hpi (c * t)]
    apply (div_le_iff₀ hlogct).2
    calc
      (1 + e (c * t)) * (c * t) ≤ (1 + η) * (c * t) := by
        exact mul_le_mul_of_nonneg_right heUpper hctpos.le
      _ = (((1 + η) * c / (1 - η)) * (t / Real.log t)) *
          ((1 - η) * Real.log t) := by
            field_simp [hden, hlogt.ne']
      _ ≤ (((1 + η) * c / (1 - η)) * (t / Real.log t)) *
          Real.log (c * t) := by
            gcongr
  have hcoefGap : (1 - c) / 4 ≤
      (1 - η) - (1 + η) * c / (1 - η) := by
    rw [show (1 - η) - (1 + η) * c / (1 - η) =
      ((1 - η) ^ 2 - (1 + η) * c) / (1 - η) by
        field_simp [hden]
        ]
    rw [le_div_iff₀ (sub_pos.mpr hη1)]
    dsimp [η]
    nlinarith [sq_nonneg (1 - c)]
  rw [primeBand_card_eq hc.le hc1.le ht0]
  calc
    (1 - c) * t / (4 * Real.log t) = ((1 - c) / 4) * (t / Real.log t) := by ring
    _ ≤ ((1 - η) - (1 + η) * c / (1 - η)) *
        (t / Real.log t) := by gcongr
    _ = (1 - η) * (t / Real.log t) -
        ((1 + η) * c / (1 - η)) * (t / Real.log t) := by ring
    _ ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) - Nat.primeCounting ⌊c * t⌋₊ :=
      sub_le_sub hpiLower hpiUpper

lemma primeBand_card_le_candidatePrimes_card_add_one (p : ℕ) (c t : ℝ) :
    (primeBand c t).card ≤ (candidatePrimes p c t).card + 1 := by
  by_cases hp : p ∈ primeBand c t
  · rw [candidatePrimes, Finset.card_erase_of_mem hp]
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  · simp [candidatePrimes, hp]

/-! ## Extracting a prescribed candidate family -/

lemma rawCandidate_squarefree {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) : Squarefree n := by
  obtain ⟨S, hS, -, rfl⟩ := mem_rawCandidates_source hn
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro r hr s hs hrs
    have hrC := Finset.mem_erase.mp (hS hr)
    have hsC := Finset.mem_erase.mp (hS hs)
    have hrPrime : r.Prime :=
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2
    have hsPrime : s.Prime :=
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hsC.2).1).2
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hrPrime hsPrime).2 hrs)
  · intro r hr
    have hrC := Finset.mem_erase.mp (hS hr)
    exact ((Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2).squarefree

lemma rawCandidate_primeFactors_eq {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) :
    ∃ S ⊆ candidatePrimes p c t, S.card = 4 ∧
      n = S.prod id ∧ n.primeFactors = S := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  refine ⟨S, hS, hcard, rfl, ?_⟩
  exact Nat.primeFactors_prod fun r hr ↦ by
    have hrC := Finset.mem_erase.mp (hS hr)
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2

lemma rawCandidate_primeFactors_lt {p ν n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htq : t ≤ (p ^ ν : ℕ))
    (hn : n ∈ rawCandidates p c t) :
    ∀ r ∈ n.primeFactors, r < p ^ ν := by
  obtain ⟨S, hS, -, -, hfac⟩ := rawCandidate_primeFactors_eq hn
  intro r hr
  rw [hfac] at hr
  have hrData := mem_candidatePrimes hc ht (hS hr)
  have hrleR : (r : ℝ) ≤ (p ^ ν : ℕ) := hrData.2.2.2.trans htq
  have hrle : r ≤ p ^ ν := by exact_mod_cast hrleR
  have hrne : r ≠ p ^ ν := by
    intro hre
    have hqprime : (p ^ ν).Prime := by simpa [← hre] using hrData.1
    have hνone : ν = 1 := hqprime.eq_one_of_pow
    subst ν
    apply hrData.2.1
    simpa using hre
  exact lt_of_le_of_ne hrle hrne

/-- The current prime power is the largest exact prime-power part of every
displayed denominator `p^ν*n`, provided the prime band lies below it. -/
lemma largestPrimePowerPart_primePow_mul_rawCandidate
    {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hν : 0 < ν) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (htq : t ≤ (p ^ ν : ℕ)) (hn : n ∈ rawCandidates p c t) :
    largestPrimePowerPart (p ^ ν * n) = p ^ ν := by
  let q := p ^ ν
  have hqpos : 0 < q := pow_pos hp.pos ν
  have hqpp : IsPrimePow q :=
    (isPrimePow_pow_iff hν.ne').2 hp.isPrimePow
  have hcop : Nat.Coprime q n :=
    (rawCandidate_coprime_primePow hp hn).symm
  have hqmem : q ∈ primePowerParts (q * n) := by
    apply (mem_primePowerParts (mul_ne_zero hqpos.ne' (rawCandidate_pos hc ht hn).ne')).2
    refine ⟨hqpp, Nat.dvd_mul_right q n, ?_⟩
    simpa [Nat.mul_div_cancel_left n hqpos] using hcop
  apply Nat.le_antisymm
  · rw [largestPrimePowerPart_le_iff]
    intro ℓ hℓ
    have hspec := (mem_primePowerParts
      (mul_ne_zero hqpos.ne' (rawCandidate_pos hc ht hn).ne')).1 hℓ
    rcases hcop.isPrimePow_dvd_mul hspec.1 |>.1 hspec.2.1 with hdivq | hdivn
    · exact Nat.le_of_dvd hqpos hdivq
    · have hℓprime : ℓ.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨(rawCandidate_squarefree hn).squarefree_of_dvd hdivn, hspec.1⟩
      have hℓfac : ℓ ∈ n.primeFactors :=
        hℓprime.mem_primeFactors hdivn (rawCandidate_pos hc ht hn).ne'
      exact (rawCandidate_primeFactors_lt hc ht htq hn ℓ hℓfac).le
  · exact le_largestPrimePowerPart hqmem

/-- The LCM of an arbitrary subfamily is squarefree: taking an LCM does not
reintroduce the multiplicities that would occur in the product of all
candidates. -/
lemma candidateFamily_lcm_squarefree {p : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hM : M ⊆ rawCandidates p c t) :
    Squarefree (M.lcm id) := by
  have hnonzero : ∀ m ∈ M, id m ≠ 0 := by
    intro m hm
    exact (rawCandidate_pos hc ht (hM hm)).ne'
  have hL0 : M.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hnonzero
  apply Nat.squarefree_of_factorization_le_one hL0
  intro r
  rw [Finset.factorization_lcm hnonzero]
  refine Finset.sup_le_iff.mpr ?_
  intro m hm
  exact (rawCandidate_squarefree (hM hm)).natFactorization_le_one r

/-- Every prime power dividing the candidate LCM is in fact one of its source
primes, and therefore lies below the eliminated prime power once the source
band does. -/
lemma primePower_dvd_candidateFamily_lcm_lt
    {p ν ℓ : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htq : t ≤ (p ^ ν : ℕ))
    (hM : M ⊆ rawCandidates p c t)
    (hℓpp : IsPrimePow ℓ) (hℓdvd : ℓ ∣ M.lcm id) : ℓ < p ^ ν := by
  have hLsquare := candidateFamily_lcm_squarefree hc ht hM
  have hℓprime : ℓ.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hLsquare.squarefree_of_dvd hℓdvd, hℓpp⟩
  have hprod : ℓ ∣ M.prod id := hℓdvd.trans (Finset.lcm_dvd_prod M id)
  obtain ⟨m, hm, hℓm⟩ := hℓprime.prime.exists_mem_finset_dvd hprod
  have hℓfac : ℓ ∈ m.primeFactors :=
    hℓprime.mem_primeFactors hℓm (rawCandidate_pos hc ht (hM hm)).ne'
  exact rawCandidate_primeFactors_lt hc ht htq (hM hm) ℓ hℓfac

/-- Combine a pre-existing prime-power bound for an old denominator quotient
with the candidate-LCM bound.  The coprime factorization of an LCM is used
here; unlike replacing the LCM by a product, it cannot spuriously add prime
exponents shared by the two sides. -/
lemma primePower_dvd_lcm_candidateFamily_lt
    {A p ν ℓ : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hA0 : A ≠ 0) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (htq : t ≤ (p ^ ν : ℕ)) (hM : M ⊆ rawCandidates p c t)
    (hA : ∀ d : ℕ, IsPrimePow d → d ∣ A → d < p ^ ν)
    (hℓpp : IsPrimePow ℓ) (hℓdvd : ℓ ∣ Nat.lcm A (M.lcm id)) :
    ℓ < p ^ ν := by
  have hnonzero : ∀ m ∈ M, id m ≠ 0 := by
    intro m hm
    exact (rawCandidate_pos hc ht (hM hm)).ne'
  have hL0 : M.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hnonzero
  have hdecomp := Nat.factorizationLCMLeft_mul_factorizationLCMRight hA0 hL0
  have hcop := Nat.coprime_factorizationLCMLeft_factorizationLCMRight A (M.lcm id)
  have hsplit : ℓ ∣ Nat.factorizationLCMLeft A (M.lcm id) ∨
      ℓ ∣ Nat.factorizationLCMRight A (M.lcm id) := by
    apply (hcop.isPrimePow_dvd_mul hℓpp).1
    rwa [hdecomp]
  rcases hsplit with hleft | hright
  · exact hA ℓ hℓpp (hleft.trans (Nat.factorizationLCMLeft_dvd_left A (M.lcm id)))
  · exact primePower_dvd_candidateFamily_lcm_lt hc ht htq hM hℓpp
      (hright.trans (Nat.factorizationLCMRight_dvd_right A (M.lcm id)))

/-- Candidate properties at the scale used in Lemma 12.  The lower prime-band
ratio is the fourth root of `ξ`; hence products of four band primes lie in
`(ξ*x/q,x/q]`. -/
theorem rawCandidate_elimination_properties
    {ξ : ℝ} {x p ν n : ℕ}
    (hξ : 0 < ξ) (_hξ1 : ξ < 1) (hx : 0 < x) (hp : p.Prime)
    (hn : n ∈ rawCandidates p (fourthRoot ξ)
      (fourthRoot ((x : ℝ) / (p ^ ν : ℕ)))) :
    Erdos285.Dispersion.IsKPrimeProductAway 4 (p ^ ν) n ∧
      Nat.Coprime n (p ^ ν) ∧
      ξ * x < ((p ^ ν) * n : ℕ) ∧
      (((p ^ ν) * n : ℕ) : ℝ) ≤ x ∧
      Squarefree n := by
  let q : ℕ := p ^ ν
  let c : ℝ := fourthRoot ξ
  let t : ℝ := fourthRoot ((x : ℝ) / q)
  have hqpos : 0 < q := pow_pos hp.pos ν
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxq : 0 < (x : ℝ) / q := div_pos hxR hqR
  have hc : 0 < c := fourthRoot_pos hξ
  have ht : 0 < t := fourthRoot_pos hxq
  have hc4 : c ^ 4 = ξ := fourthRoot_pow_four hξ.le
  have ht4 : t ^ 4 = (x : ℝ) / q := fourthRoot_pow_four hxq.le
  have hn' : n ∈ rawCandidates p c t := by simpa [c, t, q] using hn
  have hnLower := rawCandidate_lower hc ht hn'
  have hnUpper := rawCandidate_upper hc.le ht.le hn'
  rw [mul_pow, hc4, ht4] at hnLower
  rw [ht4] at hnUpper
  have hLower : ξ * x < ((q * n : ℕ) : ℝ) := by
    push_cast
    calc
      ξ * (x : ℝ) = (q : ℝ) * (ξ * ((x : ℝ) / q)) := by
        field_simp [hqR.ne']
      _ < (q : ℝ) * n := mul_lt_mul_of_pos_left hnLower hqR
  have hUpper : (((q * n : ℕ) : ℝ)) ≤ x := by
    push_cast
    calc
      (q : ℝ) * n ≤ (q : ℝ) * ((x : ℝ) / q) :=
        mul_le_mul_of_nonneg_left hnUpper hqR.le
      _ = x := by field_simp [hqR.ne']
  refine ⟨?_, ?_, ?_, ?_, rawCandidate_squarefree hn'⟩
  · simpa [q, c, t] using rawCandidate_isKPrimeProductAway (p := p) (ν := ν) hp hn'
  · simpa [q, c, t] using rawCandidate_coprime_primePow (p := p) (ν := ν) hp hn'
  · simpa [q] using hLower
  · simpa [q] using hUpper

lemma rawCandidate_lt_eliminationScale
    {x p ν n : ℕ} {ξ : ℝ} (hx : 0 < x) (hp : p.Prime)
    (hn : n ∈ rawCandidates p (fourthRoot ξ)
      (fourthRoot ((x : ℝ) / (p ^ ν : ℕ)))) :
    (n : ℝ) < (x : ℝ) / (p ^ ν : ℕ) := by
  have hqpos : (0 : ℝ) < (p ^ ν : ℕ) := by
    exact_mod_cast pow_pos hp.pos ν
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxq : 0 < (x : ℝ) / (p ^ ν : ℕ) := div_pos hxR hqpos
  have h := rawCandidate_upper_strict (fourthRoot_nonneg ξ)
    (fourthRoot_pos hxq) hn
  rwa [fourthRoot_pow_four hxq.le] at h

end

end Erdos285.Lemma12Candidates

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma12.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Martin's large-prime-power elimination step

This file formalizes the algebraic and finite-combinatorial content of Lemma 12
in Greg Martin's *Denser Egyptian fractions*.  Its algebraic core exposes one
bounded-surjectivity interface: every residue modulo the prime power `q` is a
sum of inverses of at most `martinBlockBound x q` members of the candidate set.
The final theorems instantiate that interface from the proved dense, scaled
dispersion, and published sufficiently-large-modulus subset-sum results.

The main theorem then selects the corresponding denominator block, proves its
interval, cardinality, and largest-prime-power properties, clears denominators,
and converts the inverse congruence into strict descent of the largest exact
prime-power part of the reduced residual denominator.
-/

namespace Erdos285.Lemma12

open Erdos285.PrimePowers

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A number is a product of four pairwise distinct primes.  Martin obtains the
candidate multipliers from four separated prime intervals, which in particular
implies this predicate and injectivity of the resulting products. -/
def IsFourPrimeProduct (m : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = 4 ∧
    (∀ p ∈ P, p.Prime) ∧ m = P.prod id

lemma IsFourPrimeProduct.pos {m : ℕ} (hm : IsFourPrimeProduct m) : 0 < m := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  exact Finset.prod_pos fun p hp ↦ (hP p hp).pos

lemma IsFourPrimeProduct.ne_zero {m : ℕ} (hm : IsFourPrimeProduct m) : m ≠ 0 :=
  hm.pos.ne'

/-- The denominators corresponding to a set of auxiliary multipliers. -/
def denominatorBlock (q : ℕ) (K : Finset ℕ) : Finset ℕ :=
  K.image fun m ↦ q * m

@[simp] lemma mem_denominatorBlock {q u : ℕ} {K : Finset ℕ} :
    u ∈ denominatorBlock q K ↔ ∃ m ∈ K, q * m = u := by
  simp [denominatorBlock]

lemma card_denominatorBlock {q : ℕ} (hq : q ≠ 0) (K : Finset ℕ) :
    (denominatorBlock q K).card = K.card := by
  rw [denominatorBlock, Finset.card_image_iff]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hab

lemma rec_sum_denominatorBlock {q : ℕ} (hq : q ≠ 0) (K : Finset ℕ) :
    UnitFractions.rec_sum (denominatorBlock q K) =
      ∑ m ∈ K, (1 : ℚ) / (q * m : ℕ) := by
  rw [denominatorBlock, UnitFractions.rec_sum, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hab

/-- The common numerator of `∑ m⁻¹` over the least common multiple of all
members of `K`. -/
def commonReciprocalNumerator (K : Finset ℕ) : ℕ :=
  ∑ m ∈ K, K.lcm id / m

lemma rec_sum_eq_commonReciprocalNumerator_div_lcm
    {K : Finset ℕ} (hK0 : ∀ m ∈ K, m ≠ 0) :
    UnitFractions.rec_sum K =
      (commonReciprocalNumerator K : ℚ) / (K.lcm id : ℕ) := by
  have hlcm0 : K.lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact hK0
  rw [UnitFractions.rec_sum, commonReciprocalNumerator, Nat.cast_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmlcm : m ∣ K.lcm id := Finset.dvd_lcm hm
  have hm0 := hK0 m hm
  field_simp [hm0, hlcm0]
  exact_mod_cast (show K.lcm id = m * (K.lcm id / m) by
    rw [mul_comm, Nat.div_mul_cancel hmlcm])

/-- Martin's numerical upper bound for the selected correction block.  `rpow`
is used for the exponent `2/3`. -/
def martinBlockBound (x q : ℕ) : ℕ :=
  ⌊200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) * (Real.log x) ^ 3⌋₊

lemma martinBlockBound_cast_le {x q : ℕ} (hx : 1 ≤ x) :
    (martinBlockBound x q : ℝ) ≤
      200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) * (Real.log x) ^ 3 := by
  apply Nat.floor_le
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx)
  positivity

/-- The large-prime-power range in Lemma 12. -/
def InEliminationRange (x q : ℕ) : Prop :=
  (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q ∧
    (q : ℝ) ≤ x * (Real.log x) ^ (-22 : ℝ)

/-- The lower endpoint `x^(1/5) ≤ q` is exactly what is needed to put
the fourth-root candidate-prime scale below `q`. -/
lemma fourthRoot_div_le_of_fifthRoot_le {x q : ℕ} (hq : 0 < q)
    (h : (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q) :
    Erdos285.Lemma12Candidates.fourthRoot ((x : ℝ) / q) ≤ (q : ℝ) := by
  have hrootpow : ((x : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (x : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    norm_num
  have hxq5 : (x : ℝ) ≤ (q : ℝ) ^ (5 : ℕ) := by
    rw [← hrootpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) h 5
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxdiv : (x : ℝ) / q ≤ (q : ℝ) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hqR]
    calc
      (x : ℝ) ≤ (q : ℝ) ^ (5 : ℕ) := hxq5
      _ = (q : ℝ) ^ (4 : ℕ) * q := by ring
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hqR.le
  rw [Erdos285.Lemma12Candidates.fourthRoot_pow_four (by positivity)]
  exact hxdiv

/-- The exact inverse-subset interface supplied by Martin's Lemmas 10 and 11.
The chosen subset is indexed by distinct auxiliary multipliers, even if their
inverse residues coincide. -/
def BoundedInverseSubsetSurjective (q C : ℕ) (M : Finset ℕ) : Prop :=
  ∀ a : ZMod q, ∃ K : Finset ℕ,
    K ⊆ M ∧ K.card ≤ C ∧
      K.sum (fun m ↦ ((m : ZMod q)⁻¹)) = a

/-- The denominator used after removing the exact `q`-part from `r.den` and
combining it with the selected auxiliary denominators.  The outer LCM is
essential: multiplying would artificially increase exponents of primes shared
by the two inputs. -/
def residualAuxiliaryLcm (r : ℚ) (q : ℕ) (K : Finset ℕ) : ℕ :=
  Nat.lcm (r.den / q) (K.lcm id)

/-- The integer numerator obtained over
`q * lcm (r.den / q) (lcm K)`. -/
def clearedNumerator (r : ℚ) (q : ℕ) (K : Finset ℕ) : ℤ :=
  r.num * (residualAuxiliaryLcm r q K / (r.den / q) : ℕ) -
    ((residualAuxiliaryLcm r q K / K.lcm id) *
      commonReciprocalNumerator K : ℕ)

/-- The LCM of a selected subfamily divides the LCM of the full candidate
family. -/
lemma lcm_dvd_lcm_of_subset {K M : Finset ℕ} (hKM : K ⊆ M) :
    K.lcm id ∣ M.lcm id :=
  Finset.lcm_mono hKM

/-- A prime power dividing an LCM already divides one of its two inputs.
This is stronger than the corresponding statement for arbitrary divisors.
The factorization-LCM decomposition avoids any multiplication of repeated
prime factors. -/
lemma isPrimePow_dvd_lcm {ℓ a b : ℕ}
    (hℓ : IsPrimePow ℓ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hdiv : ℓ ∣ Nat.lcm a b) : ℓ ∣ a ∨ ℓ ∣ b := by
  have hsplit := Nat.factorizationLCMLeft_mul_factorizationLCMRight ha hb
  have hdiv' : ℓ ∣ Nat.factorizationLCMLeft a b *
      Nat.factorizationLCMRight a b := by
    rwa [hsplit]
  rw [Nat.Coprime.isPrimePow_dvd_mul
    (Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b) hℓ] at hdiv'
  exact hdiv'.imp
    (fun h ↦ h.trans (Nat.factorizationLCMLeft_dvd_left a b))
    (fun h ↦ h.trans (Nat.factorizationLCMRight_dvd_right a b))

/-- A prime power dividing the LCM of a nonzero finite family divides one of
the family members. -/
lemma isPrimePow_dvd_finsetLcm {ι : Type*}
    {s : Finset ι} {f : ι → ℕ} {ℓ : ℕ}
    (hℓ : IsPrimePow ℓ) (hf : ∀ i ∈ s, f i ≠ 0)
    (hdiv : ℓ ∣ s.lcm f) : ∃ i ∈ s, ℓ ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.lcm_empty] at hdiv
      exact (hℓ.ne_one (Nat.dvd_one.mp hdiv)).elim
  | @insert a s ha ih =>
      rw [Finset.lcm_insert] at hdiv
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self _ _)
      have hfs : ∀ i ∈ s, f i ≠ 0 :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hlcms : s.lcm f ≠ 0 := by
        rw [Finset.lcm_ne_zero_iff]
        exact hfs
      rcases isPrimePow_dvd_lcm hℓ hfa hlcms hdiv with hleft | hright
      · exact ⟨a, Finset.mem_insert_self _ _, hleft⟩
      · obtain ⟨i, hi, hidiv⟩ := ih hfs hright
        exact ⟨i, Finset.mem_insert_of_mem hi, hidiv⟩

/-- A common-denominator identity for the selected block. -/
lemma residual_eq_clearedFraction
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqden : q ∣ r.den) (hq0 : q ≠ 0)
    (hK0 : ∀ m ∈ K, m ≠ 0) :
    r - UnitFractions.rec_sum (denominatorBlock q K) =
      (clearedNumerator r q K : ℚ) /
        (q * residualAuxiliaryLcm r q K : ℕ) := by
  have hlcm0 : K.lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact hK0
  have hdeneq : q * (r.den / q) = r.den := Nat.mul_div_cancel' hqden
  have hblock : UnitFractions.rec_sum (denominatorBlock q K) =
      (commonReciprocalNumerator K : ℚ) / (q * K.lcm id : ℕ) := by
    rw [rec_sum_denominatorBlock hq0]
    calc
      (∑ m ∈ K, (1 : ℚ) / (q * m : ℕ)) =
          (1 : ℚ) / q * UnitFractions.rec_sum K := by
        rw [UnitFractions.rec_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 := hK0 m hm
        push_cast
        field_simp [hq0, hm0]
      _ = (commonReciprocalNumerator K : ℚ) / (q * K.lcm id : ℕ) := by
        rw [rec_sum_eq_commonReciprocalNumerator_div_lcm hK0]
        push_cast
        field_simp [hq0, hlcm0]
  have hdeneqQ : (r.den : ℚ) = (q : ℚ) * ((r.den / q : ℕ) : ℚ) := by
    exact_mod_cast hdeneq.symm
  have hb0 : r.den / q ≠ 0 := by
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd r.den_pos hqden)
      (Nat.pos_of_ne_zero hq0))
  have hD0 : residualAuxiliaryLcm r q K ≠ 0 := by
    exact Nat.lcm_ne_zero hb0 hlcm0
  have hbD : r.den / q ∣ residualAuxiliaryLcm r q K :=
    Nat.dvd_lcm_left _ _
  have hLD : K.lcm id ∣ residualAuxiliaryLcm r q K :=
    Nat.dvd_lcm_right _ _
  rw [hblock]
  conv_lhs =>
    lhs
    rw [← r.num_div_den]
  simp only [clearedNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  change
    (r.num : ℚ) / (r.den : ℚ) -
        (commonReciprocalNumerator K : ℚ) /
          ((q : ℚ) * (K.lcm id : ℕ)) =
      ((r.num : ℚ) *
            (residualAuxiliaryLcm r q K / (r.den / q) : ℕ) -
          (residualAuxiliaryLcm r q K / K.lcm id : ℕ) *
            (commonReciprocalNumerator K : ℕ)) /
        ((q : ℚ) * residualAuxiliaryLcm r q K)
  rw [hdeneqQ]
  field_simp [hq0, hb0, hlcm0, hD0]
  have hDbQ :
      ((residualAuxiliaryLcm r q K / (r.den / q) : ℕ) : ℚ) *
          (r.den / q : ℕ) = residualAuxiliaryLcm r q K := by
    exact_mod_cast Nat.div_mul_cancel hbD
  have hDLQ :
      ((residualAuxiliaryLcm r q K / K.lcm id : ℕ) : ℚ) *
          (K.lcm id : ℕ) = residualAuxiliaryLcm r q K := by
    exact_mod_cast Nat.div_mul_cancel hLD
  have hfirst :
      (r.num : ℚ) * (K.lcm id : ℕ) * residualAuxiliaryLcm r q K =
        (r.den / q : ℕ) * (K.lcm id : ℕ) *
          ((r.num : ℚ) *
            (residualAuxiliaryLcm r q K / (r.den / q) : ℕ)) := by
    rw [← hDbQ]
    ring
  have hsecond :
      (r.den / q : ℕ) * (commonReciprocalNumerator K : ℕ) *
          residualAuxiliaryLcm r q K =
        (r.den / q : ℕ) * (K.lcm id : ℕ) *
          ((commonReciprocalNumerator K : ℚ) *
            (residualAuxiliaryLcm r q K / K.lcm id : ℕ)) := by
    rw [← hDLQ]
    ring
  rw [sub_mul, hfirst, hsecond]
  ring

/-- In `ZMod q`, the common reciprocal numerator is the LCM of `K` times the
sum of the inverse residues. -/
lemma commonReciprocalNumerator_cast
    {q : ℕ} [NeZero q] {K : Finset ℕ}
    (hcop : ∀ m ∈ K, Nat.Coprime m q) :
    (commonReciprocalNumerator K : ZMod q) =
      ((K.lcm id : ℕ) : ZMod q) * K.sum (fun m ↦ ((m : ZMod q)⁻¹)) := by
  rw [commonReciprocalNumerator, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmlcm : m ∣ K.lcm id := Finset.dvd_lcm hm
  have hunit : IsUnit (m : ZMod q) :=
    (ZMod.isUnit_iff_coprime m q).mpr (hcop m hm)
  have hcastLcm : (m : ZMod q) * ((K.lcm id / m : ℕ) : ZMod q) =
      ((K.lcm id : ℕ) : ZMod q) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hmlcm]
  calc
    ((K.lcm id / m : ℕ) : ZMod q) =
        (m : ZMod q)⁻¹ * ((K.lcm id : ℕ) : ZMod q) := by
      calc
        ((K.lcm id / m : ℕ) : ZMod q) =
            ((m : ZMod q)⁻¹ * (m : ZMod q)) *
              ((K.lcm id / m : ℕ) : ZMod q) := by
                rw [ZMod.inv_mul_of_unit _ hunit, one_mul]
        _ = (m : ZMod q)⁻¹ *
              ((m : ZMod q) * ((K.lcm id / m : ℕ) : ZMod q)) := by ring
        _ = (m : ZMod q)⁻¹ * ((K.lcm id : ℕ) : ZMod q) := by rw [hcastLcm]
    _ = ((K.lcm id : ℕ) : ZMod q) * (m : ZMod q)⁻¹ := by ac_rfl

/-- Cast an exact natural quotient into `ZMod q` by multiplying with the
inverse of its (unit) divisor. -/
lemma natCast_div_eq_mul_inv {q a d : ℕ} [NeZero q]
    (hda : d ∣ a) (hdunit : IsUnit (d : ZMod q)) :
    ((a / d : ℕ) : ZMod q) = (a : ZMod q) * (d : ZMod q)⁻¹ := by
  have hcast : (d : ZMod q) * ((a / d : ℕ) : ZMod q) = (a : ZMod q) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hda]
  calc
    ((a / d : ℕ) : ZMod q) =
        (d : ZMod q)⁻¹ * ((d : ZMod q) * ((a / d : ℕ) : ZMod q)) := by
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hdunit, one_mul]
    _ = (d : ZMod q)⁻¹ * (a : ZMod q) := by rw [hcast]
    _ = (a : ZMod q) * (d : ZMod q)⁻¹ := by ac_rfl

/-- The inverse congruence selected by Lemma 11 makes the cleared residual
numerator divisible by `q`. -/
lemma clearedNumerator_dvd_of_inverseCongruence
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hcop : ∀ m ∈ K, Nat.Coprime m q)
    (hcong : K.sum (fun m ↦ ((m : ZMod q)⁻¹)) =
      (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹) :
    (q : ℤ) ∣ clearedNumerator r q K := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  let _ : NeZero q := ⟨hqspec.1.ne_zero⟩
  let b : ℕ := r.den / q
  let L : ℕ := K.lcm id
  let D : ℕ := residualAuxiliaryLcm r q K
  have hbunit : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime (r.den / q) q).mpr hqspec.2.2.symm
  have hLcop : Nat.Coprime L q := by
    apply Nat.Coprime.of_dvd_left
        (show K.lcm id ∣ K.prod id by
          apply Finset.lcm_dvd
          intro m hm
          exact Finset.dvd_prod_of_mem id hm)
    rw [Nat.coprime_prod_left_iff]
    exact hcop
  have hLunit : IsUnit (L : ZMod q) :=
    (ZMod.isUnit_iff_coprime L q).mpr hLcop
  have hbD : b ∣ D := Nat.dvd_lcm_left _ _
  have hLD : L ∣ D := Nat.dvd_lcm_right _ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [clearedNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  change
    (r.num : ZMod q) * ((D / b : ℕ) : ZMod q) -
      ((D / L : ℕ) : ZMod q) * (commonReciprocalNumerator K : ZMod q) = 0
  rw [natCast_div_eq_mul_inv hbD hbunit,
    natCast_div_eq_mul_inv hLD hLunit,
    commonReciprocalNumerator_cast hcop, hcong]
  calc
    (r.num : ZMod q) * ((D : ZMod q) * (b : ZMod q)⁻¹) -
          ((D : ZMod q) * (L : ZMod q)⁻¹) *
            (((L : ZMod q) *
              ((r.num : ZMod q) * (b : ZMod q)⁻¹))) =
        (D : ZMod q) * (r.num : ZMod q) * (b : ZMod q)⁻¹ *
          (1 - (L : ZMod q)⁻¹ * (L : ZMod q)) := by ring
    _ = 0 := by
      rw [ZMod.inv_mul_of_unit _ hLunit]
      ring

/-- The reduced denominator after the congruence step divides the exact LCM of
the old denominator with its `q`-part removed and the selected auxiliaries. -/
lemma residual_den_dvd_auxiliaryLcm
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hK0 : ∀ m ∈ K, m ≠ 0)
    (hcop : ∀ m ∈ K, Nat.Coprime m q)
    (hcong : K.sum (fun m ↦ ((m : ZMod q)⁻¹)) =
      (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹) :
    (r - UnitFractions.rec_sum (denominatorBlock q K)).den ∣
      residualAuxiliaryLcm r q K := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  have hcleared := residual_eq_clearedFraction hqspec.2.1 hqspec.1.ne_zero hK0
  obtain ⟨z, hz⟩ := clearedNumerator_dvd_of_inverseCongruence hqpart hcop hcong
  have hq0Z : (q : ℤ) ≠ 0 := by exact_mod_cast hqspec.1.ne_zero
  have haux0 : (residualAuxiliaryLcm r q K : ℤ) ≠ 0 := by
    have hbpos : 0 < r.den / q :=
      Nat.div_pos (Nat.le_of_dvd r.den_pos hqspec.2.1) hqspec.1.pos
    have hL0 : K.lcm id ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      exact hK0
    exact_mod_cast Nat.lcm_ne_zero hbpos.ne' hL0
  have heq : r - UnitFractions.rec_sum (denominatorBlock q K) =
      (z : ℚ) / (residualAuxiliaryLcm r q K : ℕ) := by
    rw [hcleared, hz]
    push_cast
    field_simp [hqspec.1.ne_zero]
  have hdenZ :
      ((r - UnitFractions.rec_sum (denominatorBlock q K)).den : ℤ) ∣
        (residualAuxiliaryLcm r q K : ℤ) := by
    have := Rat.den_dvd z (residualAuxiliaryLcm r q K : ℤ)
    have hrat : Rat.divInt z (residualAuxiliaryLcm r q K : ℤ) =
        r - UnitFractions.rec_sum (denominatorBlock q K) := by
      rw [Rat.divInt_eq_div]
      exact heq.symm
    rw [hrat] at this
    exact this
  exact_mod_cast hdenZ

/-- If every prime power dividing the ambient auxiliary LCM is below `q`,
then denominator divisibility gives strict largest-prime-power descent. -/
lemma largestPrimePowerPart_residual_lt
    {r : ℚ} {q : ℕ} {K M : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hKM : K ⊆ M)
    (hden : (r - UnitFractions.rec_sum (denominatorBlock q K)).den ∣
      residualAuxiliaryLcm r q K)
    (hbound : ∀ ℓ : ℕ, IsPrimePow ℓ →
      ℓ ∣ residualAuxiliaryLcm r q M → ℓ < q) :
    largestPrimePowerPart
        (r - UnitFractions.rec_sum (denominatorBlock q K)).den < q := by
  let s : ℚ := r - UnitFractions.rec_sum (denominatorBlock q K)
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  have haux : residualAuxiliaryLcm r q K ∣ residualAuxiliaryLcm r q M := by
    exact lcm_dvd_lcm dvd_rfl (lcm_dvd_lcm_of_subset hKM)
  by_cases hs : 2 ≤ s.den
  · have hmem : largestPrimePowerPart s.den ∈ primePowerParts s.den :=
      largestPrimePowerPart_mem hs
    have hspec := (mem_primePowerParts s.den_ne_zero).mp hmem
    exact hbound _ hspec.1 (hspec.2.1.trans (hden.trans haux))
  · have hsmall : s.den < 2 := Nat.lt_of_not_ge hs
    have hempty : primePowerParts s.den = ∅ := primePowerParts_empty_iff.mpr hsmall
    have hzero : largestPrimePowerPart s.den = 0 := by
      rw [largestPrimePowerPart, hempty]
      simp
    change largestPrimePowerPart s.den < q
    rw [hzero]
    exact hqspec.1.pos

/-- The finite candidate data used after the analytic prime-interval and
dispersion estimates have been discharged. -/
structure CandidateData (ξ : ℝ) (x q : ℕ) (r : ℚ) (M : Finset ℕ) : Prop where
  range : InEliminationRange x q
  q_part : q ∈ primePowerParts r.den
  four_primes : ∀ m ∈ M, IsFourPrimeProduct m
  coprime : ∀ m ∈ M, Nat.Coprime m q
  interval : ∀ m ∈ M,
    ξ * x ≤ (q * m : ℕ) ∧ (q * m : ℕ) ≤ x
  largest_part : ∀ m ∈ M, largestPrimePowerPart (q * m) = q
  auxiliary_bound : ∀ ℓ : ℕ, IsPrimePow ℓ →
    ℓ ∣ residualAuxiliaryLcm r q M → ℓ < q

/-- A four-prime-product-away witness in the dispersion module supplies the
local product predicate used by the elimination algebra. -/
lemma isFourPrimeProduct_of_isKPrimeProductAway
    {q m : ℕ} (hm : Erdos285.Dispersion.IsKPrimeProductAway 4 q m) :
    IsFourPrimeProduct m := by
  obtain ⟨P, hPcard, hP, hprod⟩ := hm
  exact ⟨P, hPcard, fun p hp ↦ (hP p hp).1, hprod⟩

/-- Build all of `CandidateData` from the actual four-prime family.  In
particular, the `auxiliary_bound` field is proved for the exact double LCM,
using the old-cofactor hypothesis and the squarefree candidate-LCM theorem. -/
theorem candidateData_of_rawCandidateFamily
    {ξ : ℝ} {x p ν : ℕ} {r : ℚ} {M : Finset ℕ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hx : 0 < x)
    (hp : p.Prime) (hν : 0 < ν)
    (hrange : InEliminationRange x (p ^ ν))
    (hqpart : p ^ ν ∈ primePowerParts r.den)
    (hM : M ⊆ Erdos285.Lemma12Candidates.rawCandidates p
      (Erdos285.Lemma12Candidates.fourthRoot ξ)
      (Erdos285.Lemma12Candidates.fourthRoot
        ((x : ℝ) / (p ^ ν : ℕ))))
    (hcofactor : ∀ ℓ : ℕ, IsPrimePow ℓ →
      ℓ ∣ r.den / (p ^ ν) → ℓ < p ^ ν) :
    CandidateData ξ x (p ^ ν) r M := by
  let c : ℝ := Erdos285.Lemma12Candidates.fourthRoot ξ
  let t : ℝ := Erdos285.Lemma12Candidates.fourthRoot
    ((x : ℝ) / (p ^ ν : ℕ))
  have hc : 0 ≤ c := Erdos285.Lemma12Candidates.fourthRoot_nonneg ξ
  have ht : 0 ≤ t := Erdos285.Lemma12Candidates.fourthRoot_nonneg _
  have htq : t ≤ ((p ^ ν : ℕ) : ℝ) := by
    exact fourthRoot_div_le_of_fifthRoot_le (pow_pos hp.pos ν) hrange.1
  refine ⟨hrange, hqpart, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact isFourPrimeProduct_of_isKPrimeProductAway (q := p ^ ν)
      (Erdos285.Lemma12Candidates.rawCandidate_isKPrimeProductAway
        (ν := ν) hp (hM hm))
  · intro m hm
    exact Erdos285.Lemma12Candidates.rawCandidate_coprime_primePow hp (hM hm)
  · intro m hm
    have hprops := Erdos285.Lemma12Candidates.rawCandidate_elimination_properties
      hξ hξ1 hx hp (hM hm)
    exact ⟨hprops.2.2.1.le, by exact_mod_cast hprops.2.2.2.1⟩
  · intro m hm
    exact Erdos285.Lemma12Candidates.largestPrimePowerPart_primePow_mul_rawCandidate
      hp hν hc ht (by simpa [t] using htq) (by simpa [c, t] using hM hm)
  · intro ℓ hℓ hℓdvd
    have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
    have hb0 : r.den / (p ^ ν) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd r.den_pos hqspec.2.1) hqspec.1.pos).ne'
    apply Erdos285.Lemma12Candidates.primePower_dvd_lcm_candidateFamily_lt
      hb0 hc ht (by simpa [t] using htq) (by simpa [c, t] using hM)
      hcofactor hℓ
    simpa [residualAuxiliaryLcm] using hℓdvd

/-- The algebraic/finite form of Martin's Lemma 12.

The analytic Lemmas 10 and 11 are used only through `hsurj`.  All remaining
conclusions of Lemma 12 are constructed here. -/
theorem largePrimePowerElimination
    {ξ : ℝ} {x q : ℕ} {r : ℚ} {M : Finset ℕ}
    (hdata : CandidateData ξ x q r M)
    (hsurj : BoundedInverseSubsetSurjective q (martinBlockBound x q) M) :
    ∃ U : Finset ℕ,
      U.card ≤ martinBlockBound x q ∧
      (∀ u ∈ U, ξ * x ≤ (u : ℝ) ∧ (u : ℝ) ≤ x) ∧
      (∀ u ∈ U, largestPrimePowerPart u = q) ∧
      Nat.Coprime (r - UnitFractions.rec_sum U).den q ∧
      largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hdata.q_part
  let _ : NeZero q := ⟨hqspec.1.ne_zero⟩
  let target : ZMod q :=
    (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹
  obtain ⟨K, hKM, hKcard, hKsum⟩ := hsurj target
  let U := denominatorBlock q K
  have hK0 : ∀ m ∈ K, m ≠ 0 := by
    intro m hm
    exact (hdata.four_primes m (hKM hm)).ne_zero
  have hKcop : ∀ m ∈ K, Nat.Coprime m q :=
    fun m hm ↦ hdata.coprime m (hKM hm)
  have hden : (r - UnitFractions.rec_sum U).den ∣
      residualAuxiliaryLcm r q K := by
    exact residual_den_dvd_auxiliaryLcm hdata.q_part hK0 hKcop hKsum
  have hKLCoprime : Nat.Coprime (K.lcm id) q := by
    apply Nat.Coprime.of_dvd_left
        (show K.lcm id ∣ K.prod id by
          apply Finset.lcm_dvd
          intro m hm
          exact Finset.dvd_prod_of_mem id hm)
    rw [Nat.coprime_prod_left_iff]
    exact hKcop
  have hauxCoprime : Nat.Coprime (residualAuxiliaryLcm r q K) q := by
    apply Nat.Coprime.of_dvd_left
        (show residualAuxiliaryLcm r q K ∣ (r.den / q) * K.lcm id by
          exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    exact Nat.Coprime.mul_left hqspec.2.2.symm hKLCoprime
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_denominatorBlock hqspec.1.ne_zero]
    exact hKcard
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_denominatorBlock.mp hu
    refine ⟨(hdata.interval m (hKM hm)).1, ?_⟩
    exact_mod_cast (hdata.interval m (hKM hm)).2
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_denominatorBlock.mp hu
    exact hdata.largest_part m (hKM hm)
  · exact Nat.Coprime.of_dvd_left hden hauxCoprime
  · exact largestPrimePowerPart_residual_lt hdata.q_part hKM hden hdata.auxiliary_bound

end

end Erdos285.Lemma12

end

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma12Numerics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Uniform numerical estimates for Martin's Lemma 12

This file contains the elementary (but rather exponent-heavy) estimates which
put the four-prime family from `Lemma12Candidates` into the hypotheses of the
dispersion/subset-sum theorem.  All estimates are uniform in the prime power
`q` in the enlarged elimination range

`x^(1/5) <= q <= x * log(x)^(-30)`.

The exponent `30` leaves enough slack to use the explicit PNT lower bound in
`Lemma12Candidates` without formalising a sharper smooth-number estimate.
-/

namespace Erdos285.Lemma12Numerics

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285.Lemma12Candidates

/-- The enlarged-log-saving range used by the Lean implementation of Lemma 12. -/
def InStrongEliminationRange (x q : ℕ) : Prop :=
  (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q ∧
    (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)

/-- The upper endpoint of the strong elimination range is equivalently a
uniform lower bound `log(x)^30 <= x/q`. -/
lemma log_pow_thirty_le_div {x q : ℕ} (hq : 0 < q)
    (hlog : 0 < Real.log (x : ℝ))
    (hupper : (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)) :
    Real.log (x : ℝ) ^ (30 : ℕ) ≤ (x : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < Real.log (x : ℝ) ^ (30 : ℕ) := pow_pos hlog _
  rw [show (-30 : ℝ) = -(30 : ℝ) by norm_num,
    Real.rpow_neg hlog.le] at hupper
  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hupper
  rw [le_div_iff₀ hqR]
  calc
    Real.log (x : ℝ) ^ (30 : ℕ) * q
        ≤ Real.log (x : ℝ) ^ (30 : ℕ) *
            ((x : ℝ) * (Real.log (x : ℝ) ^ (30 : ℕ))⁻¹) := by
          exact mul_le_mul_of_nonneg_left hupper hpow.le
    _ = (x : ℝ) := by field_simp [hpow.ne']

/-- A convenient integral-power lower bound for the candidate-prime scale. -/
lemma log_pow_seven_le_fourthRoot_div {x q : ℕ} (hq : 0 < q)
    (hlog : 1 ≤ Real.log (x : ℝ))
    (hupper : (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)) :
    Real.log (x : ℝ) ^ (7 : ℕ) ≤
      fourthRoot ((x : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxR : (0 : ℝ) < x := by
    have hlogpos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by norm_num) hlog
    have hxone : 1 < (x : ℝ) :=
      (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hlogpos
    linarith
  have hratio : 0 ≤ (x : ℝ) / q := (div_pos hxR hqR).le
  have h30 := log_pow_thirty_le_div hq (lt_of_lt_of_le (by norm_num) hlog) hupper
  have h28_30 : Real.log (x : ℝ) ^ (28 : ℕ) ≤
      Real.log (x : ℝ) ^ (30 : ℕ) := by
    exact pow_le_pow_right₀ hlog (by norm_num)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
      (fourthRoot_nonneg _)
  rw [← pow_mul, show 7 * 4 = 28 by norm_num, fourthRoot_pow_four hratio]
  exact h28_30.trans h30

/-- The candidate-prime PNT estimate can be made uniform in the single prime
which is erased from the band.  This uniformity is needed because the base
prime of `q` varies with `x`. -/
theorem eventually_candidatePrimes_card_lower_uniform {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ p : ℕ,
      (1 - c) * t / (8 * Real.log t) ≤
        ((candidatePrimes p c t).card : ℝ) := by
  have hgrowth : Tendsto (fun t : ℝ ↦ (1 - c) * t / (8 * Real.log t))
      atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop
      (show 0 < (1 - c) / 8 by positivity)
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, pow_one]
    rw [Real.exp_log ht]
    ring
  filter_upwards [eventually_primeBand_card_lower hc hc1,
    hgrowth.eventually_ge_atTop 1, eventually_gt_atTop 2]
      with t hband hgrow ht
  intro p
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  let A : ℝ := (1 - c) * t / (8 * Real.log t)
  have htwice : 2 * A = (1 - c) * t / (4 * Real.log t) := by
    dsimp [A]
    ring
  have hband2 : 2 * A ≤ ((primeBand c t).card : ℝ) := by
    rwa [htwice]
  have hcardRel : ((primeBand c t).card : ℝ) ≤
      (candidatePrimes p c t).card + 1 := by
    exact_mod_cast primeBand_card_le_candidatePrimes_card_add_one p c t
  have hA : 1 ≤ A := by simpa [A] using hgrow
  dsimp [A] at *
  linarith

/-- Uniform PNT lower bound for four-prime products. -/
theorem eventually_rawCandidates_card_lower_uniform {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ p : ℕ,
      (((1 - c) * t / (16 * Real.log t)) ^ 4) / 24 ≤
        ((rawCandidates p c t).card : ℝ) := by
  have hgrowth : Tendsto (fun t : ℝ ↦ (1 - c) * t / (8 * Real.log t))
      atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop
      (show 0 < (1 - c) / 8 by positivity)
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, pow_one]
    rw [Real.exp_log ht]
    ring
  filter_upwards [eventually_candidatePrimes_card_lower_uniform hc hc1,
    hgrowth.eventually_ge_atTop 8, eventually_gt_atTop 2]
      with t hprime hgrowth8 ht
  intro p
  let A : ℝ := (1 - c) * t / (8 * Real.log t)
  have hcard8 : 8 ≤ (candidatePrimes p c t).card := by
    exact_mod_cast hgrowth8.trans (hprime p)
  have hhalf : (1 - c) * t / (16 * Real.log t) ≤
      (((candidatePrimes p c t).card + 1 - 4 : ℕ) : ℝ) := by
    have hhalfCard : (1 - c) * t / (16 * Real.log t) ≤
        ((candidatePrimes p c t).card : ℝ) / 2 := by
      calc
        (1 - c) * t / (16 * Real.log t) = A / 2 := by dsimp [A]; ring
        _ ≤ ((candidatePrimes p c t).card : ℝ) / 2 := by gcongr; exact hprime p
    have hfour : 4 ≤ (candidatePrimes p c t).card := by omega
    calc
      (1 - c) * t / (16 * Real.log t) ≤
          ((candidatePrimes p c t).card : ℝ) / 2 := hhalfCard
      _ ≤ (((candidatePrimes p c t).card + 1 - 4 : ℕ) : ℝ) := by
        rw [show (candidatePrimes p c t).card + 1 - 4 =
          (candidatePrimes p c t).card - 3 by omega, Nat.cast_sub (by omega)]
        push_cast
        have hc8 : (8 : ℝ) ≤ (candidatePrimes p c t).card := by
          exact_mod_cast hcard8
        nlinarith
  have hbaseNonneg : 0 ≤ (1 - c) * t / (16 * Real.log t) := by
    exact (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hc1.le) (by linarith))
      (mul_nonneg (by norm_num) (Real.log_pos (by linarith)).le))
  calc
    (((1 - c) * t / (16 * Real.log t)) ^ 4) / 24 ≤
        (((((candidatePrimes p c t).card + 1 - 4 : ℕ) : ℝ) ^ 4) / 24) := by
      gcongr
    _ ≤ ((rawCandidates p c t).card : ℝ) := by
      have hraw := rawCandidates_card_lower p c t
      norm_num at hraw
      exact hraw

/-- Uniform extraction form of the preceding PNT estimate. -/
theorem eventually_exists_rawCandidates_subset_uniform {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ (p C : ℕ),
      (C : ℝ) ≤ (((1 - c) * t / (16 * Real.log t)) ^ 4) / 24 →
      ∃ M ⊆ rawCandidates p c t, M.card = C := by
  filter_upwards [eventually_rawCandidates_card_lower_uniform hc hc1]
    with t ht
  intro p C hC
  apply Finset.exists_subset_card_eq
  exact_mod_cast hC.trans (ht p)

/-- In the strong elimination range the fourth-root scale eventually lies in
the (uniform-in-the-erased-prime) PNT regime. -/
theorem eventually_rawCandidates_subset_at_elimination_scale {ξ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ (q p C : ℕ), 0 < q →
      (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ) →
      (C : ℝ) ≤
        (((1 - fourthRoot ξ) * fourthRoot ((x : ℝ) / q) /
            (16 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 →
      ∃ M ⊆ rawCandidates p (fourthRoot ξ)
          (fourthRoot ((x : ℝ) / q)), M.card = C := by
  have hc : 0 < fourthRoot ξ := fourthRoot_pos hξ
  have hc1 : fourthRoot ξ < 1 := fourthRoot_lt_one hξ1
  obtain ⟨T, hT⟩ := (eventually_atTop.1
    (eventually_exists_rawCandidates_subset_uniform hc hc1))
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogTop.eventually_ge_atTop (max T 1)] with x hlogMax
  intro q p C hq hupper hC
  have hlog : 1 ≤ Real.log (x : ℝ) := (le_max_right T 1).trans hlogMax
  have hxT : T ≤ Real.log (x : ℝ) ^ (7 : ℕ) := by
    calc
      T ≤ Real.log (x : ℝ) := (le_max_left T 1).trans hlogMax
      _ ≤ Real.log (x : ℝ) ^ (7 : ℕ) := by
        simpa using pow_le_pow_right₀ hlog (by norm_num : 1 ≤ (7 : ℕ))
  have htT : T ≤ fourthRoot ((x : ℝ) / q) :=
    hxT.trans (log_pow_seven_le_fourthRoot_div hq hlog hupper)
  exact hT _ htT p C hC

/-! ## Power bookkeeping -/

lemma log_pow_ten_le_rpow_one_third {L y : ℝ}
    (hL : 0 ≤ L) (_hy : 0 ≤ y) (h30 : L ^ (30 : ℕ) ≤ y) :
    L ^ (10 : ℕ) ≤ y ^ ((1 : ℝ) / 3) := by
  calc
    L ^ (10 : ℕ) = (L ^ (30 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      rw [← Real.rpow_mul hL]
      norm_num
    _ ≤ y ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (pow_nonneg hL 30) h30 (by norm_num)

lemma rpow_two_thirds_mul_log_pow_ten_le {L y : ℝ}
    (hL : 0 ≤ L) (hy : 0 ≤ y) (h30 : L ^ (30 : ℕ) ≤ y) :
    y ^ ((2 : ℝ) / 3) * L ^ (10 : ℕ) ≤ y := by
  rcases hy.eq_or_lt with rfl | hypos
  · simp
  calc
    y ^ ((2 : ℝ) / 3) * L ^ (10 : ℕ) ≤
        y ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) := by
      exact mul_le_mul_of_nonneg_left
        (log_pow_ten_le_rpow_one_third hL hy h30)
        (Real.rpow_nonneg hy _)
    _ = y ^ (((2 : ℝ) / 3) + (1 : ℝ) / 3) :=
      (Real.rpow_add hypos _ _).symm
    _ = y := by norm_num

lemma rpow_two_thirds_log_bound {a L y : ℝ}
    (ha : 0 ≤ a) (hL : 1 ≤ L) (hy : 0 ≤ y)
    (h30 : L ^ (30 : ℕ) ≤ y) (hconst : 4800 ≤ a ^ 4 * L ^ 3) :
    200 * y ^ ((2 : ℝ) / 3) * L ^ 3 ≤
      a ^ 4 * y / (24 * L ^ 4) := by
  have hpow7_10 : L ^ (7 : ℕ) ≤ L ^ (10 : ℕ) :=
    pow_le_pow_right₀ hL (by norm_num)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hycore := rpow_two_thirds_mul_log_pow_ten_le hL0 hy h30
  have hscaled : 4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) ≤ a ^ 4 * y := by
    calc
      4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) ≤
          (a ^ 4 * L ^ 3) * (y ^ ((2 : ℝ) / 3) * L ^ 7) := by
        exact mul_le_mul_of_nonneg_right hconst
          (mul_nonneg (Real.rpow_nonneg hy _) (pow_nonneg hL0 7))
      _ = a ^ 4 * (y ^ ((2 : ℝ) / 3) * L ^ 10) := by ring
      _ ≤ a ^ 4 * y := mul_le_mul_of_nonneg_left hycore (pow_nonneg ha 4)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hLpos 4))).2
  calc
    (200 * y ^ ((2 : ℝ) / 3) * L ^ 3) * (24 * L ^ 4) =
        4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) := by ring
    _ ≤ a ^ 4 * y := hscaled

/-- The numerical block size is eventually below the explicit PNT lower
bound for the four-prime candidate family, uniformly in `q`. -/
theorem eventually_martinBlockBound_le_candidateLower {ξ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 0 < q → InStrongEliminationRange x q →
      (Erdos285.Lemma12.martinBlockBound x q : ℝ) ≤
        (((1 - fourthRoot ξ) * fourthRoot ((x : ℝ) / q) /
            (16 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 := by
  let a : ℝ := (1 - fourthRoot ξ) / 16
  have hc1 : fourthRoot ξ < 1 := fourthRoot_lt_one hξ1
  have ha : 0 < a := by dsimp [a]; positivity
  have ha4 : 0 < a ^ (4 : ℕ) := pow_pos ha _
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogTop.eventually_ge_atTop
    (max 2 (4800 / a ^ (4 : ℕ)))] with x hlogLarge
  intro q hq hrange
  let L : ℝ := Real.log (x : ℝ)
  let y : ℝ := (x : ℝ) / q
  let t : ℝ := fourthRoot y
  have hL2 : 2 ≤ L := (le_max_left 2 (4800 / a ^ (4 : ℕ))).trans hlogLarge
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxpos : (0 : ℝ) < x := by
    have hxone : 1 < (x : ℝ) :=
      (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hLpos
    linarith
  have hxNat : 0 < x := by exact_mod_cast hxpos
  have hypos : 0 < y := div_pos hxpos hqR
  have htpos : 0 < t := fourthRoot_pos hypos
  have h30 : L ^ (30 : ℕ) ≤ y := by
    exact log_pow_thirty_le_div hq hLpos hrange.2
  have hconst0 : 4800 / a ^ (4 : ℕ) ≤ L :=
    (le_max_right 2 (4800 / a ^ (4 : ℕ))).trans hlogLarge
  have hconstLinear : 4800 ≤ a ^ (4 : ℕ) * L := by
    rw [div_le_iff₀ ha4] at hconst0
    nlinarith
  have hL_le_cube : L ≤ L ^ (3 : ℕ) := by
    simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ (3 : ℕ))
  have hconst : 4800 ≤ a ^ (4 : ℕ) * L ^ (3 : ℕ) :=
    hconstLinear.trans (mul_le_mul_of_nonneg_left hL_le_cube ha4.le)
  have hrealBound :
      200 * y ^ ((2 : ℝ) / 3) * L ^ 3 ≤
        a ^ 4 * y / (24 * L ^ 4) :=
    rpow_two_thirds_log_bound ha.le hL1 hypos.le h30 hconst
  have hqleX : (q : ℝ) ≤ x := by
    calc
      (q : ℝ) ≤ (x : ℝ) * L ^ (-30 : ℝ) := hrange.2
      _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)) hxpos.le
      _ = x := mul_one _
  have htq : t ≤ (q : ℝ) := by
    simpa [t, y] using
      (Erdos285.Lemma12.fourthRoot_div_le_of_fifthRoot_le hq hrange.1)
  have htx : t ≤ (x : ℝ) := htq.trans hqleX
  have hlogtpos : 0 < Real.log t := by
    have htlog7 : L ^ (7 : ℕ) ≤ t := by
      simpa [L, y, t] using
        (log_pow_seven_le_fourthRoot_div hq hL1 hrange.2)
    have hLlt : 1 < L := by linarith
    have hOnePow : (1 : ℝ) < L ^ (7 : ℕ) := by
      calc
        (1 : ℝ) < L := hLlt
        _ ≤ L ^ (7 : ℕ) := by
          simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ (7 : ℕ))
    have htone : 1 < t := hOnePow.trans_le htlog7
    exact Real.log_pos htone
  have hlogtle : Real.log t ≤ L := by
    exact Real.log_le_log htpos htx
  have hfrac : a * t / L ≤ a * t / Real.log t :=
    div_le_div_of_nonneg_left (mul_nonneg ha.le htpos.le) hlogtpos hlogtle
  have hpowfrac : (a * t / L) ^ (4 : ℕ) ≤
      (a * t / Real.log t) ^ (4 : ℕ) := by
    exact pow_le_pow_left₀ (by positivity) hfrac _
  have ht4 : t ^ (4 : ℕ) = y := fourthRoot_pow_four hypos.le
  calc
    (Erdos285.Lemma12.martinBlockBound x q : ℝ) ≤
        200 * y ^ ((2 : ℝ) / 3) * L ^ 3 := by
      simpa [L, y] using Erdos285.Lemma12.martinBlockBound_cast_le
        (x := x) (q := q) hxNat
    _ ≤ a ^ 4 * y / (24 * L ^ 4) := hrealBound
    _ = (a * t / L) ^ 4 / 24 := by
      have heq : (a * t / L) ^ 4 / 24 =
          a ^ 4 * y / (24 * L ^ 4) := by
        rw [div_pow, mul_pow, ht4]
        ring
      exact heq.symm
    _ ≤ (a * t / Real.log t) ^ 4 / 24 := by gcongr
    _ = (((1 - fourthRoot ξ) * t / (16 * Real.log t)) ^ 4) / 24 := by
      dsimp [a]
      congr 2
      ring
    _ = (((1 - fourthRoot ξ) * fourthRoot ((x : ℝ) / q) /
          (16 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 := by
      rfl

lemma q_cast_le_x_of_strongRange {x q : ℕ}
    (hlog : 1 ≤ Real.log (x : ℝ))
    (hrange : InStrongEliminationRange x q) : (q : ℝ) ≤ x := by
  calc
    (q : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ^ (-30 : ℝ) := hrange.2
    _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)) (by positivity)
    _ = x := mul_one _

/-- The two numerical hypotheses in Martin's prescribed subset-sum lemma,
plus the older dispersion threshold, in the concrete `k = 4` form. -/
lemma fourPrime_subsetSum_and_dispersion_thresholds
    {x q : ℕ} (hq : 0 < q) (hL2 : 2 ≤ Real.log (x : ℝ))
    (hLLq2 : 2 ≤ Real.log (Real.log (q : ℝ)))
    (hrange : InStrongEliminationRange x q) :
    let B : ℝ := (x : ℝ) / q
    Real.log q ^ ((3 : ℝ) / 2) /
          Real.log (Real.log q) ^ (2 : ℝ) < B ∧
      200 * (B ^ ((2 : ℝ) / 3) * Real.log q ^ (3 : ℝ) /
          Real.log (Real.log q) ^ ((8 : ℝ) / 3)) <
        Erdos285.Lemma12.martinBlockBound x q ∧
      200 * (Real.log q / Real.log (Real.log q)) ^ (4 : ℕ) <
        Erdos285.Lemma12.martinBlockBound x q := by
  dsimp only
  let L : ℝ := Real.log (x : ℝ)
  let lq : ℝ := Real.log (q : ℝ)
  let llq : ℝ := Real.log lq
  let y : ℝ := (x : ℝ) / q
  let A : ℝ := 200 * y ^ ((2 : ℝ) / 3) * L ^ (3 : ℕ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLLq : 2 ≤ llq := by simpa [llq, lq] using hLLq2
  have hLLqpos : 0 < llq := by linarith
  have hlqone : 1 < lq := by
    have : 0 < Real.log lq := by simpa [llq] using hLLqpos
    exact (Real.log_pos_iff (by positivity)).mp this
  have hlqpos : 0 < lq := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqleX := q_cast_le_x_of_strongRange hL1 hrange
  have hlqL : lq ≤ L := by
    simpa [lq, L] using Real.log_le_log hqR hqleX
  have hypos : 0 < y := by
    dsimp [y]
    exact div_pos (by
      have hxone : 1 < (x : ℝ) :=
        (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hLpos
      linarith) hqR
  have h30 : L ^ (30 : ℕ) ≤ y := by
    simpa [L, y] using log_pow_thirty_le_div hq hLpos hrange.2
  have hyone : 1 ≤ y := by
    calc
      (1 : ℝ) ≤ L ^ (30 : ℕ) := by
        simpa using pow_le_pow_right₀ hL1 (by norm_num : 0 ≤ (30 : ℕ))
      _ ≤ y := h30
  have hlqPow : lq ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℕ) := by
    calc
      lq ^ ((3 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hlqpos.le hlqL (by norm_num)
      _ ≤ L ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
  have hLLqPowOne : 1 ≤ llq ^ (2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hBsourceLe :
      lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) ≤ L ^ (2 : ℕ) := by
    calc
      lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) ≤
          lq ^ ((3 : ℝ) / 2) :=
        div_le_self (Real.rpow_nonneg hlqpos.le _) hLLqPowOne
      _ ≤ L ^ (2 : ℕ) := hlqPow
  have hLpowStrict : L ^ (2 : ℕ) < L ^ (30 : ℕ) :=
    pow_lt_pow_right₀ (by linarith : 1 < L) (by norm_num)
  have hBsource : lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) < y :=
    hBsourceLe.trans_lt (hLpowStrict.trans_le h30)
  have hlq3 : lq ^ (3 : ℕ) ≤ L ^ (3 : ℕ) :=
    pow_le_pow_left₀ hlqpos.le hlqL _
  have hLLq83 : 2 ≤ llq ^ ((8 : ℝ) / 3) := by
    calc
      (2 : ℝ) ≤ llq := hLLq
      _ = llq ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ llq ^ ((8 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsourceHalf :
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) ≤ A / 2 := by
    have hnum : 0 ≤ 200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ)) := by positivity
    calc
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) =
          (200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ))) /
            llq ^ ((8 : ℝ) / 3) := by ring
      _ ≤ (200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ))) / 2 :=
        div_le_div_of_nonneg_left hnum (by norm_num) hLLq83
      _ ≤ (200 * (y ^ ((2 : ℝ) / 3) * L ^ (3 : ℕ))) / 2 := by
        gcongr
      _ = A / 2 := by dsimp [A]; ring
  have hA2 : 2 ≤ A := by
    have hy23 : 1 ≤ y ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hyone (by norm_num)
    have hL3 : 1 ≤ L ^ (3 : ℕ) := by
      simpa using pow_le_pow_right₀ hL1 (by norm_num : 0 ≤ (3 : ℕ))
    dsimp [A]
    nlinarith [mul_le_mul hy23 hL3 (by norm_num : (0 : ℝ) ≤ 1)
      (Real.rpow_nonneg hypos.le _)]
  have hfloor : A <
      (Erdos285.Lemma12.martinBlockBound x q : ℝ) + 1 := by
    simpa only [A, L, y, Erdos285.Lemma12.martinBlockBound]
      using Nat.lt_floor_add_one A
  have hcardSource :
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) <
        Erdos285.Lemma12.martinBlockBound x q := by
    calc
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) ≤ A / 2 := hsourceHalf
      _ ≤ A - 1 := by linarith
      _ < Erdos285.Lemma12.martinBlockBound x q := by linarith
  have hL20 : L ^ (20 : ℕ) ≤ y ^ ((2 : ℝ) / 3) := by
    calc
      L ^ (20 : ℕ) = (L ^ (30 : ℕ)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast]
        rw [← Real.rpow_mul hLpos.le]
        norm_num
      _ ≤ y ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (pow_nonneg hLpos.le 30) h30 (by norm_num)
  have htwoL : 2 * L ≤ y ^ ((2 : ℝ) / 3) := by
    calc
      2 * L ≤ L ^ (20 : ℕ) := by
        have hLpow : L ^ (2 : ℕ) ≤ L ^ (20 : ℕ) :=
          pow_le_pow_right₀ hL1 (by norm_num)
        nlinarith [sq_nonneg (L - 1)]
      _ ≤ y ^ ((2 : ℝ) / 3) := hL20
  have hquot : 0 ≤ lq / llq ∧ lq / llq ≤ L := by
    constructor
    · positivity
    · calc
        lq / llq ≤ lq := div_le_self hlqpos.le (by linarith)
        _ ≤ L := hlqL
  have hdispLe : 200 * (lq / llq) ^ (4 : ℕ) ≤ A / 2 := by
    have hpowq : (lq / llq) ^ (4 : ℕ) ≤ L ^ (4 : ℕ) :=
      pow_le_pow_left₀ hquot.1 hquot.2 _
    calc
      200 * (lq / llq) ^ (4 : ℕ) ≤ 200 * L ^ (4 : ℕ) := by gcongr
      _ ≤ A / 2 := by
        dsimp [A]
        have hL3pos : 0 < L ^ (3 : ℕ) := pow_pos hLpos _
        calc
          200 * L ^ (4 : ℕ) = (200 * L ^ 3) * L := by ring
          _ ≤ (200 * L ^ 3) * (y ^ ((2 : ℝ) / 3) / 2) := by
            gcongr
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            simpa [mul_comm] using htwoL
          _ = 200 * y ^ ((2 : ℝ) / 3) * L ^ 3 / 2 := by ring
  have hdisp : 200 * (lq / llq) ^ (4 : ℕ) <
      Erdos285.Lemma12.martinBlockBound x q := by
    exact hdispLe.trans_lt ((show A / 2 <
      (Erdos285.Lemma12.martinBlockBound x q : ℝ) by
        calc
          A / 2 ≤ A - 1 := by linarith
          _ < _ := by linarith))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [lq, llq, y,
      show Real.log (Real.log (q : ℝ)) ^ (2 : ℝ) =
          Real.log (Real.log (q : ℝ)) ^ (2 : ℕ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]] using hBsource
  · simpa only [lq, llq, y,
      show Real.log (q : ℝ) ^ (3 : ℝ) =
          Real.log (q : ℝ) ^ (3 : ℕ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]] using hcardSource
  · simpa only [lq, llq] using hdisp

/-- Fully assembled candidate-family interface for Lemma 12.  Besides the
structural properties of the four-prime products, this theorem applies
Martin's subset-sum lemma and hence supplies a bounded inverse subset sum for
every residue modulo the varying prime power. -/
theorem eventually_exists_martin_candidate_family {ξ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ (p ν : ℕ), p.Prime → 0 < ν →
      InStrongEliminationRange x (p ^ ν) →
      ∃ M : Finset ℕ,
        M.card = Erdos285.Lemma12.martinBlockBound x (p ^ ν) ∧
        M ⊆ rawCandidates p (fourthRoot ξ)
          (fourthRoot ((x : ℝ) / (p ^ ν : ℕ))) ∧
        fourthRoot ((x : ℝ) / (p ^ ν : ℕ)) ≤ (p ^ ν : ℕ) ∧
        (∀ m ∈ M,
          (m : ℝ) < (x : ℝ) / (p ^ ν : ℕ) ∧
          Erdos285.Dispersion.IsKPrimeProductAway 4 (p ^ ν) m) ∧
        (Real.log (p ^ ν : ℕ) ^ ((3 : ℝ) / 2) /
            Real.log (Real.log (p ^ ν : ℕ)) ^ (2 : ℝ) <
              (x : ℝ) / (p ^ ν : ℕ)) ∧
        (200 * ((((x : ℝ) / (p ^ ν : ℕ)) ^ ((2 : ℝ) / 3)) *
              Real.log (p ^ ν : ℕ) ^ (3 : ℝ) /
            Real.log (Real.log (p ^ ν : ℕ)) ^ ((8 : ℝ) / 3)) <
              Erdos285.Lemma12.martinBlockBound x (p ^ ν)) ∧
        (200 * (Real.log (p ^ ν : ℕ) /
              Real.log (Real.log (p ^ ν : ℕ))) ^ (4 : ℕ) <
              Erdos285.Lemma12.martinBlockBound x (p ^ ν)) ∧
        ∀ residue : ZMod (p ^ ν), ∃ K : Finset ℕ,
          K ⊆ M ∧
          K.card ≤ Erdos285.Lemma12.martinBlockBound x (p ^ ν) ∧
          K.sum (fun m ↦ ((m : ZMod (p ^ ν))⁻¹)) = residue := by
  have hExtract :=
    eventually_rawCandidates_subset_at_elimination_scale hξ hξ1
  have hCandidateBound :=
    eventually_martinBlockBound_le_candidateLower hξ hξ1
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllTop : Tendsto
      (fun q : ℕ ↦ Real.log (Real.log (q : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Qll, hQll⟩ := eventually_atTop.1
    (hllTop.eventually_ge_atTop (2 : ℝ))
  obtain ⟨Qsubset, hQsubset⟩ := eventually_atTop.1
    (Erdos285.SubsetSum.eventually_bounded_inverse_subset_sum_of_martin_hypotheses
      4 (by omega))
  let Q : ℕ := max Qll Qsubset
  have hrootTop : Tendsto (fun x : ℕ ↦
      (x : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hExtract, hCandidateBound,
    hlogTop.eventually_ge_atTop 2,
    hrootTop.eventually_ge_atTop (Q : ℝ)]
      with x hExtractX hBoundX hlogX hrootQ
  intro p ν hp hν hrange
  let q : ℕ := p ^ ν
  have hq : 0 < q := pow_pos hp.pos ν
  have hQq : Q ≤ q := by
    exact_mod_cast (hrootQ.trans hrange.1)
  have hllq : 2 ≤ Real.log (Real.log (q : ℝ)) :=
    hQll q ((le_max_left Qll Qsubset).trans hQq)
  have hthreshold := fourPrime_subsetSum_and_dispersion_thresholds
    hq hlogX hllq hrange
  obtain ⟨M, hM, hMcard⟩ := hExtractX q p
    (Erdos285.Lemma12.martinBlockBound x q) hq hrange.2 (hBoundX q hq hrange)
  have htq : fourthRoot ((x : ℝ) / q) ≤ (q : ℝ) :=
    Erdos285.Lemma12.fourthRoot_div_le_of_fifthRoot_le hq hrange.1
  have hx : 0 < x := by
    have hlogpos : 0 < Real.log (x : ℝ) := by linarith
    have hxR : (0 : ℝ) < x := by
      have hxone : 1 < (x : ℝ) :=
        (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hlogpos
      linarith
    exact_mod_cast hxR
  have hMsource : ∀ m ∈ M,
      (m : ℝ) < (x : ℝ) / q ∧
        Erdos285.Dispersion.IsKPrimeProductAway 4 q m := by
    intro m hm
    exact ⟨rawCandidate_lt_eliminationScale hx hp (hM hm),
      rawCandidate_isKPrimeProductAway (ν := ν) hp (hM hm)⟩
  have hBpos : 0 < (x : ℝ) / q := by positivity
  have hsurj := hQsubset q
    ((le_max_right Qll Qsubset).trans hQq)
    (Erdos285.Lemma12.martinBlockBound x q)
    ((x : ℝ) / q) M (by simp [hMcard]) hBpos
    (by
      convert hthreshold.1 using 1
      all_goals norm_num [Real.rpow_natCast])
    (by
      rw [hMcard]
      convert hthreshold.2.1 using 1
      all_goals norm_num [Real.rpow_natCast])
    hMsource
  refine ⟨M, hMcard, hM, ?_, hMsource, ?_, ?_, ?_, hsurj⟩
  · simpa [q] using htq
  · simpa [q] using hthreshold.1
  · simpa [q] using hthreshold.2.1
  · simpa [q] using hthreshold.2.2

end

end Erdos285.Lemma12Numerics

end

/-! ### Upstream module `ErdosProblems/Erdos285/SmoothReservoir.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: a reservoir of products of five nearby primes

Martin's proof uses a positive-density theorem for smooth numbers only to obtain
enough unused denominators for a cardinality adjustment.  A smaller reservoir
suffices for that use.  This file constructs one from products of five distinct
primes in the interval `(9y/10,y]`.

There are asymptotically a positive constant times `y / log y` primes in this
interval.  Products of five-element subsets are distinct by unique
factorization, so the reservoir has order `(y / log y)^5`.  Every product lies
in `(y^5/2,y^5]` and every prime-power divisor is at most `y`.
-/

open _root_.Filter _root_.Finset _root_.Real _root_.Asymptotics
namespace Erdos285

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Primes in the fixed narrow interval `(9y/10,y]`. -/
def reservoirPrimes (y : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊(9 / 10 : ℝ) * y⌋₊

/-- Products of five distinct primes in `reservoirPrimes y`. -/
def smoothReservoir (y : ℝ) : Finset ℕ :=
  (reservoirPrimes y).powersetCard 5 |>.image fun S ↦ S.prod id

lemma mem_reservoirPrimes {y : ℝ} {p : ℕ} (hp : p ∈ reservoirPrimes y) :
    p.Prime ∧ (9 / 10 : ℝ) * y < p ∧ (p : ℝ) ≤ y := by
  rw [reservoirPrimes, Finset.mem_sdiff] at hp
  have hpUpper := Nat.mem_primesLE.mp hp.1
  have hpLower : ⌊(9 / 10 : ℝ) * y⌋₊ < p := by
    simpa [Nat.mem_primesLE, hpUpper.2] using hp.2
  have hy : 0 ≤ y := by
    have hfloorPos : 0 < ⌊y⌋₊ := lt_of_lt_of_le hpUpper.2.pos hpUpper.1
    exact zero_le_one.trans (Nat.floor_pos.mp hfloorPos)
  refine ⟨hpUpper.2, Nat.lt_of_floor_lt hpLower, ?_⟩
  exact (Nat.cast_le.mpr hpUpper.1).trans (Nat.floor_le hy)

private lemma product_of_primes_factors_toFinset {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (S.prod id).primeFactorsList.toFinset = S := by
  have hprod : (S.sort (· ≤ ·)).prod = S.prod id := by
    calc
      (S.sort (· ≤ ·)).prod = (S.sort (· ≤ ·)).toFinset.prod id := by
        simpa using (List.prod_toFinset id (S.sort_nodup (· ≤ ·))).symm
      _ = S.prod id := by rw [Finset.sort_toFinset]
  have hprime : ∀ p ∈ S.sort (· ≤ ·), p.Prime := by
    intro p hp
    exact hS p ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hperm : List.Perm (S.sort (· ≤ ·)) (S.prod id).primeFactorsList :=
    Nat.primeFactorsList_unique hprod hprime
  exact (List.toFinset_eq_of_perm _ _ hperm).symm.trans (Finset.sort_toFinset _ _)

lemma prod_injective_on_primeSubsets (y : ℝ) :
    Set.InjOn (fun S : Finset ℕ ↦ S.prod id) (reservoirPrimes y).powerset := by
  intro A hA B hB hprod
  have hAprime : ∀ p ∈ A, p.Prime := by
    intro p hp
    exact (mem_reservoirPrimes (Finset.mem_powerset.mp hA hp)).1
  have hBprime : ∀ p ∈ B, p.Prime := by
    intro p hp
    exact (mem_reservoirPrimes (Finset.mem_powerset.mp hB hp)).1
  change A.prod id = B.prod id at hprod
  calc
    A = (A.prod id).primeFactorsList.toFinset :=
      (product_of_primes_factors_toFinset hAprime).symm
    _ = (B.prod id).primeFactorsList.toFinset := by rw [hprod]
    _ = B := product_of_primes_factors_toFinset hBprime

lemma smoothReservoir_card (y : ℝ) :
    (smoothReservoir y).card = Nat.choose (reservoirPrimes y).card 5 := by
  rw [smoothReservoir, Finset.card_image_iff.mpr]
  · exact Finset.card_powersetCard 5 (reservoirPrimes y)
  · apply (prod_injective_on_primeSubsets y).mono
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1

lemma smoothReservoir_card_lower (y : ℝ) :
    (((reservoirPrimes y).card + 1 - 5 : ℕ) : ℝ) ^ 5 /
        ((Nat.factorial 5 : ℕ) : ℝ) ≤
      (smoothReservoir y).card := by
  rw [smoothReservoir_card]
  exact Nat.pow_le_choose 5 (reservoirPrimes y).card

/-- Select any requested number of unused cardinality-adjustment terms from the
reservoir.  All interval and smoothness properties are then inherited from the
ambient finset. -/
lemma exists_smoothReservoir_subset_card_eq {y : ℝ} {m : ℕ}
    (hm : m ≤ (smoothReservoir y).card) :
    ∃ T ⊆ smoothReservoir y, T.card = m :=
  Finset.exists_subset_card_eq hm

lemma mem_smoothReservoir_source {y : ℝ} {n : ℕ} (hn : n ∈ smoothReservoir y) :
    ∃ S ⊆ reservoirPrimes y, S.card = 5 ∧ n = S.prod id := by
  rw [smoothReservoir, Finset.mem_image] at hn
  obtain ⟨S, hS, rfl⟩ := hn
  exact ⟨S, (Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2, rfl⟩

lemma smoothReservoir_upper {y : ℝ} (_hy : 0 ≤ y) {n : ℕ}
    (hn : n ∈ smoothReservoir y) :
    (n : ℝ) ≤ y ^ 5 := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_smoothReservoir_source hn
  push_cast
  calc
    ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, y := by
      exact Finset.prod_le_prod (fun _ _ ↦ by positivity)
        (fun p hp ↦ (mem_reservoirPrimes (hS hp)).2.2)
    _ = y ^ 5 := by simp [Finset.prod_const, hcard]

lemma smoothReservoir_lower {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hn : n ∈ smoothReservoir y) :
    y ^ 5 / 2 < (n : ℝ) := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_smoothReservoir_source hn
  push_cast
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprod : ((9 / 10 : ℝ) * y) ^ S.card < ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty
      (fun _ _ ↦ mul_pos (by norm_num) hy)
      (fun p hp ↦ (mem_reservoirPrimes (hS hp)).2.1) hSne
  rw [hcard] at hprod
  calc
    y ^ 5 / 2 < ((9 / 10 : ℝ) * y) ^ 5 := by
      have hy5 : 0 < y ^ 5 := pow_pos hy _
      rw [mul_pow]
      norm_num
      nlinarith
    _ < ∏ p ∈ S, (p : ℝ) := hprod

lemma smoothReservoir_primePower_bound {y : ℝ} {n : ℕ}
    (hn : n ∈ smoothReservoir y) :
    UnitFractions.is_smooth y n := by
  obtain ⟨S, hS, -, rfl⟩ := mem_smoothReservoir_source hn
  intro q hq hqDvd
  have hprimeS : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (mem_reservoirPrimes (hS hp)).1
  have hsquarefree : Squarefree (S.prod id) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp <|
        (Nat.coprime_primes (hprimeS p hp) (hprimeS q hq)).2 hpq
    · intro p hp
      exact (hprimeS p hp).squarefree
  have hqprime : q.Prime :=
    Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hsquarefree.squarefree_of_dvd hqDvd, hq⟩
  obtain ⟨p, hpS, hqDvdP⟩ := hqprime.prime.exists_mem_finset_dvd hqDvd
  have hqp : q = p := by
    exact (Nat.dvd_prime (hprimeS p hpS)).mp hqDvdP |>.resolve_left hqprime.ne_one
  subst p
  exact (mem_reservoirPrimes (hS hpS)).2.2

/-! ## Prime-number-theorem input -/

lemma reservoirPrimes_card_eq (y : ℝ) (hy : 0 ≤ y) :
    ((reservoirPrimes y).card : ℝ) =
      Nat.primeCounting ⌊y⌋₊ - Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ := by
  have hfloor : ⌊(9 / 10 : ℝ) * y⌋₊ ≤ ⌊y⌋₊ := by
    exact Nat.floor_mono (by nlinarith)
  have hsub : Nat.primesLE ⌊(9 / 10 : ℝ) * y⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ :=
    Nat.primesLE_mono hfloor
  rw [reservoirPrimes, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  rw [Nat.cast_sub (Nat.monotone_primeCounting hfloor)]

/-- A quantitative eventual lower bound for the number of primes in `(9y/10,y]`.
The deliberately loose constant makes the statement convenient downstream. -/
theorem eventually_reservoirPrimes_card_lower :
    ∀ᶠ y : ℝ in atTop,
      y / (100 * Real.log y) ≤ ((reservoirPrimes y).card : ℝ) := by
  obtain ⟨e, he, hpi⟩ := pi_alt
  have heBound := he.bound (show (0 : ℝ) < 1 / 100 by norm_num)
  have hscale : Tendsto (fun y : ℝ ↦ (9 / 10 : ℝ) * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have heBoundScaled := hscale.eventually heBound
  filter_upwards [heBound, heBoundScaled, eventually_gt_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (-100 * Real.log (9 / 10 : ℝ))]
      with y hey hecy hy hlogLarge
  have hy0 : 0 ≤ y := by linarith
  have hyPos : 0 < y := by linarith
  have hcy0 : 0 < (9 / 10 : ℝ) * y := mul_pos (by norm_num) hyPos
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogcy : 0 < Real.log ((9 / 10 : ℝ) * y) := by
    apply Real.log_pos
    nlinarith
  have hlogCompare : (99 / 100 : ℝ) * Real.log y ≤
      Real.log ((9 / 10 : ℝ) * y) := by
    rw [Real.log_mul (by norm_num : (9 / 10 : ℝ) ≠ 0) (ne_of_gt hyPos)]
    nlinarith
  have heLower : (99 / 100 : ℝ) ≤ 1 + e y := by
    have := (abs_le.mp (show |e y| ≤ (1 / 100 : ℝ) by simpa using hey)).1
    linarith
  have heUpper : 1 + e ((9 / 10 : ℝ) * y) ≤ (101 / 100 : ℝ) := by
    have := (abs_le.mp (show |e ((9 / 10 : ℝ) * y)| ≤ (1 / 100 : ℝ) by
      simpa using hecy)).2
    linarith
  have hpiLower : (99 / 100 : ℝ) * (y / Real.log y) ≤
      Nat.primeCounting ⌊y⌋₊ := by
    rw [hpi y]
    simpa [mul_div_assoc] using
      mul_le_mul_of_nonneg_right heLower (div_nonneg hy0 hlogy.le)
  have hpiUpper : (Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ : ℝ) ≤
      (19 / 20 : ℝ) * (y / Real.log y) := by
    rw [hpi ((9 / 10 : ℝ) * y)]
    apply (div_le_iff₀ hlogcy).2
    calc
      (1 + e ((9 / 10 : ℝ) * y)) * ((9 / 10 : ℝ) * y)
          ≤ (101 / 100 : ℝ) * ((9 / 10 : ℝ) * y) := by
            exact mul_le_mul_of_nonneg_right heUpper hcy0.le
      _ ≤ (19 / 20 : ℝ) * (y / Real.log y) *
          ((99 / 100 : ℝ) * Real.log y) := by
            field_simp
            nlinarith
      _ ≤ (19 / 20 : ℝ) * (y / Real.log y) *
          Real.log ((9 / 10 : ℝ) * y) := by
            gcongr
  rw [reservoirPrimes_card_eq y hy0]
  calc
    y / (100 * Real.log y) ≤
        (99 / 100 : ℝ) * (y / Real.log y) -
          (19 / 20 : ℝ) * (y / Real.log y) := by
      field_simp
      nlinarith
    _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) -
        Nat.primeCounting ⌊(9 / 10 : ℝ) * y⌋₊ := sub_le_sub hpiLower hpiUpper

/-- The five-prime reservoir eventually has at least a fixed multiple of
`(y / log y)^5` elements. -/
theorem eventually_smoothReservoir_card_lower :
    ∀ᶠ y : ℝ in atTop,
      (y / (200 * Real.log y)) ^ 5 / 120 ≤ ((smoothReservoir y).card : ℝ) := by
  have hgrowth : Tendsto (fun y : ℝ ↦ y / (100 * Real.log y)) atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop
      (show (0 : ℝ) < 1 / 100 by norm_num)
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply, pow_one]
    rw [Real.exp_log hy]
    ring
  filter_upwards [eventually_reservoirPrimes_card_lower,
    eventually_gt_atTop 2,
    hgrowth.eventually_ge_atTop 10]
      with y hband hy hgrowth10
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hbandNonneg : 0 ≤ y / (100 * Real.log y) := by positivity
  have hcardLarge : 10 ≤ (reservoirPrimes y).card := by
    exact_mod_cast hgrowth10.trans hband
  have hhalf : y / (200 * Real.log y) ≤
      (((reservoirPrimes y).card + 1 - 5 : ℕ) : ℝ) := by
    have hhalfCard : y / (200 * Real.log y) ≤ ((reservoirPrimes y).card : ℝ) / 2 := by
      calc
        y / (200 * Real.log y) = (y / (100 * Real.log y)) / 2 := by ring
        _ ≤ ((reservoirPrimes y).card : ℝ) / 2 := by gcongr
    have hfour : 4 ≤ (reservoirPrimes y).card := hcardLarge.trans' (by omega)
    calc
      y / (200 * Real.log y) ≤ ((reservoirPrimes y).card : ℝ) / 2 := hhalfCard
      _ ≤ (((reservoirPrimes y).card + 1 - 5 : ℕ) : ℝ) := by
        rw [show (reservoirPrimes y).card + 1 - 5 =
          (reservoirPrimes y).card - 4 by omega, Nat.cast_sub hfour]
        push_cast
        have hc : (10 : ℝ) ≤ (reservoirPrimes y).card := by exact_mod_cast hcardLarge
        nlinarith
  calc
    (y / (200 * Real.log y)) ^ 5 / 120 ≤
        ((((reservoirPrimes y).card + 1 - 5 : ℕ) : ℝ) ^ 5) /
          ((Nat.factorial 5 : ℕ) : ℝ) := by
      norm_num
      gcongr
    _ ≤ ((smoothReservoir y).card : ℝ) := smoothReservoir_card_lower y

end

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition6.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: the construction in Martin's Proposition 6

This file begins the source-faithful construction, rather than treating the
large set in Proposition 6 as an unspecified input.

The initial block is

`{n : exp (-r) x < n ≤ x and every prime-power divisor of n is at most z}`.

The strict lower endpoint is arithmetically immaterial and has the useful formal
consequence that the lower smooth reservoir, whose elements are at most
`exp (-r) x`, is automatically disjoint from the main block.

The second part couples the finite-set recursion in `Approximation.lean` to the
running rational residual.  It proves the exact residual identity at every
stage and implements well-founded descent on the largest exact prime-power part
of the reduced residual denominator.  Martin's Lemma 12 supplies the one-step
existence theorem used to instantiate this recursion.
-/

namespace Erdos285

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The source's initial prime-power-smooth block -/

/--
The initial block in Proposition 6, with lower ratio `alpha`, scale `x`, and
prime-power cutoff `z`.
-/
def initialSmoothBlock (alpha : ℝ) (x : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊alpha * (x : ℝ)⌋₊ x).filter (UnitFractions.is_smooth z)

/--
The large prime-power cutoff used in this formalization.  Martin uses exponent
`22`; exponent `30` leaves enough room for the elementary five-prime reservoir:
the elimination loss becomes `O(x / log(x)^7)`, while that reservoir has size
`≫ x / log(x)^5`.
-/
def proposition6MainCutoff (x : ℕ) : ℝ :=
  (x : ℝ) / Real.log (x : ℝ) ^ 30

/-- The fifth-root scale whose five-prime products lie below `alpha*x`. -/
def proposition6ReservoirScale (alpha : ℝ) (x : ℕ) : ℝ :=
  (alpha * (x : ℝ)) ^ ((5 : ℝ)⁻¹)

lemma proposition6ReservoirScale_pow_five {alpha : ℝ} {x : ℕ}
    (halpha : 0 ≤ alpha) :
    proposition6ReservoirScale alpha x ^ 5 = alpha * (x : ℝ) := by
  exact Real.rpow_inv_natCast_pow
    (mul_nonneg halpha (Nat.cast_nonneg x)) (by norm_num : (5 : ℕ) ≠ 0)

@[simp] lemma mem_initialSmoothBlock {alpha z : ℝ} {x n : ℕ} :
    n ∈ initialSmoothBlock alpha x z ↔
      ⌊alpha * (x : ℝ)⌋₊ < n ∧ n ≤ x ∧ UnitFractions.is_smooth z n := by
  simp [initialSmoothBlock, and_assoc]

lemma initialSmoothBlock_zero_not_mem (alpha z : ℝ) (x : ℕ) :
    0 ∉ initialSmoothBlock alpha x z := by
  intro h
  have := (mem_initialSmoothBlock.mp h).1
  omega

lemma initialSmoothBlock_upper {alpha z : ℝ} {x n : ℕ}
    (hn : n ∈ initialSmoothBlock alpha x z) : n ≤ x :=
  (mem_initialSmoothBlock.mp hn).2.1

lemma initialSmoothBlock_smooth {alpha z : ℝ} {x n : ℕ}
    (hn : n ∈ initialSmoothBlock alpha x z) : UnitFractions.is_smooth z n :=
  (mem_initialSmoothBlock.mp hn).2.2

lemma initialSmoothBlock_lower {alpha z : ℝ} {x n : ℕ}
    (_halpha : 0 ≤ alpha) (hn : n ∈ initialSmoothBlock alpha x z) :
    alpha * (x : ℝ) < n := by
  exact Nat.lt_of_floor_lt (mem_initialSmoothBlock.mp hn).1

/-- The initial recursion state: every initially selected term is marked used. -/
def initialApproximationState (alpha : ℝ) (x : ℕ) (z : ℝ) :
    ApproximationState where
  selected := initialSmoothBlock alpha x z
  used := initialSmoothBlock alpha x z

/-! ## A concrete lower reservoir and its separation from the main block -/

/--
The five-prime reservoir API becomes the interval `[alpha*x/2,alpha*x]` when
`y^5 = alpha*x`.
-/
lemma smoothReservoir_in_lower_interval {alpha y : ℝ} {x n : ℕ}
    (hy : 0 < y) (hy5 : y ^ 5 = alpha * (x : ℝ))
    (hn : n ∈ smoothReservoir y) :
    alpha * (x : ℝ) / 2 < (n : ℝ) ∧ (n : ℝ) ≤ alpha * x := by
  constructor
  · rw [← hy5]
    exact smoothReservoir_lower hy hn
  · rw [← hy5]
    exact smoothReservoir_upper hy.le hn

/-- A reservoir built at any lower ratio `beta ≤ alpha` is disjoint from
the main block beginning above `alpha * x`. -/
lemma proposition6Reservoir_disjoint_initial_of_le
    {alpha beta z : ℝ} {x : ℕ} (hbeta : 0 < beta) (hba : beta ≤ alpha) :
    Disjoint (initialSmoothBlock alpha x z)
      (smoothReservoir (proposition6ReservoirScale beta x)) := by
  by_cases hx : x = 0
  · subst x
    simp [initialSmoothBlock]
  · rw [Finset.disjoint_left]
    intro n hnMain hnReservoir
    have hmainLower := initialSmoothBlock_lower
      (hbeta.le.trans hba) hnMain
    have hypos : 0 < proposition6ReservoirScale beta x :=
      Real.rpow_pos_of_pos
        (mul_pos hbeta (by exact_mod_cast Nat.pos_of_ne_zero hx)) _
    have hreservoirUpper := (smoothReservoir_in_lower_interval hypos
      (proposition6ReservoirScale_pow_five (x := x) hbeta.le) hnReservoir).2
    have hbetaAlpha : beta * (x : ℝ) ≤ alpha * x :=
      mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg x)
    linarith

/-! ## Residual-preserving recursion -/

/--
A recursion state together with the residual rational.  The balance equation is
Martin's invariant `sum(selected) + residual = r`.
-/
structure ResidualApproximationState (r : ℚ) where
  terms : ApproximationState
  residual : ℚ
  balance : UnitFractions.rec_sum terms.selected + residual = r

/-- A residual state whose selected terms have all been marked as used. -/
def ResidualApproximationState.Coherent {r : ℚ}
    (s : ResidualApproximationState r) : Prop :=
  s.terms.selected ⊆ s.terms.used

/-- The residual change opposite to the reciprocal-sum change of a stage. -/
def ApproximationStep.residualDelta (d : ApproximationStep) : ℚ :=
  UnitFractions.rec_sum d.remove - UnitFractions.rec_sum d.add

/-- Apply one valid stage while maintaining the exact rational balance. -/
def ResidualApproximationState.applyStep {r : ℚ}
    (s : ResidualApproximationState r) (d : ApproximationStep)
    (hd : d.Valid s.terms) : ResidualApproximationState r where
  terms := s.terms.applyStep d
  residual := s.residual + d.residualDelta
  balance := by
    change UnitFractions.rec_sum (s.terms.applyStep d).selected +
      (s.residual + (UnitFractions.rec_sum d.remove - UnitFractions.rec_sum d.add)) = r
    linarith [s.balance, hd.rec_sum_balance]

lemma ResidualApproximationState.Coherent.applyStep {r : ℚ}
    {s : ResidualApproximationState r} {d : ApproximationStep}
    (hd : d.Valid s.terms) :
    (s.applyStep d hd).Coherent := by
  exact hd.selected_subset_used_after

@[simp] lemma ResidualApproximationState.applyStep_residual {r : ℚ}
    (s : ResidualApproximationState r) (d : ApproximationStep)
    (hd : d.Valid s.terms) :
    (s.applyStep d hd).residual = s.residual + d.residualDelta := rfl

/-- Package any completed residual state directly as the finite Proposition 6
certificate, using the rational's canonical reduced numerator and denominator.
-/
noncomputable def approximationCertificate_of_residualState
    {r : ℚ} {x R : ℕ} (s : ResidualApproximationState r)
    (hcard : s.terms.selected.card = R)
    (hzero : 0 ∉ s.terms.selected)
    (hinterval : ∀ n ∈ s.terms.selected,
      Real.exp (-(r : ℝ)) * (x : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x)
    (hpos : 0 < s.residual)
    (hlower : (Real.log (x : ℝ))⁻¹ < (s.residual : ℝ))
    (hupper : (s.residual : ℝ) < 1)
    (hsmooth : ∀ q : ℕ, IsPrimePow q → q ∣ s.residual.den → q ^ 5 ≤ x) :
    ApproximationCertificate r x R := by
  have hnumPos : 0 < s.residual.num := Rat.num_pos.mpr hpos
  have hnumAbs : (s.residual.num.natAbs : ℤ) = s.residual.num :=
    Int.natAbs_of_nonneg hnumPos.le
  have hresidualQ :
      (s.residual.num.natAbs : ℚ) / s.residual.den = s.residual := by
    rw [← Int.cast_natCast, hnumAbs, Rat.num_div_den]
  have hresidualR :
      (s.residual.num.natAbs : ℝ) / s.residual.den = (s.residual : ℝ) := by
    have hcast := congrArg (fun u : ℚ ↦ (u : ℝ)) hresidualQ
    norm_num at hcast ⊢
    exact hcast
  refine
    { denominators := s.terms.selected
      numerator := s.residual.num.natAbs
      denominator := s.residual.den
      denominator_pos := s.residual.den_pos
      numerator_pos := Int.natAbs_pos.mpr hnumPos.ne'
      reduced := s.residual.reduced
      card_eq := hcard
      zero_not_mem := hzero
      interval := hinterval
      sum_add_residual := ?_
      residual_lower := ?_
      residual_upper := ?_
      denominator_primePower_bound := hsmooth }
  · rw [hresidualQ]
    exact s.balance
  · rw [hresidualR]
    exact hlower
  · rw [hresidualR]
    exact hupper

/-- Adding a fresh reservoir set, without removing any current term. -/
def reservoirPaddingStep (padding : Finset ℕ) : ApproximationStep where
  remove := ∅
  add := padding

lemma reservoirPaddingStep_valid {r : ℚ} {s : ResidualApproximationState r}
    (hs : s.Coherent) {padding : Finset ℕ} (hfresh : Disjoint padding s.terms.used) :
    (reservoirPaddingStep padding).Valid s.terms := by
  refine ⟨hs, ?_, hfresh⟩
  exact Finset.empty_subset _

lemma reservoirPaddingStep_selected {r : ℚ} {s : ResidualApproximationState r}
    {padding : Finset ℕ} (hfresh : Disjoint padding s.terms.used)
    (hs : s.Coherent) :
    (s.applyStep (reservoirPaddingStep padding)
      (reservoirPaddingStep_valid hs hfresh)).terms.selected =
      s.terms.selected ∪ padding := by
  simp [ResidualApproximationState.applyStep, ApproximationState.applyStep,
    reservoirPaddingStep]

lemma reservoirPaddingStep_residual {r : ℚ} {s : ResidualApproximationState r}
    {padding : Finset ℕ} (hfresh : Disjoint padding s.terms.used)
    (hs : s.Coherent) :
    (s.applyStep (reservoirPaddingStep padding)
      (reservoirPaddingStep_valid hs hfresh)).residual =
      s.residual - UnitFractions.rec_sum padding := by
  simp [ResidualApproximationState.applyStep, ApproximationStep.residualDelta,
    reservoirPaddingStep]
  ring

/--
Concrete smooth-reservoir padding.  This is the exact-cardinality step at the
end of Proposition 6; the residual is updated by subtracting the newly inserted
unit fractions, and the defining reciprocal-sum balance remains exact.
-/
theorem exists_fivePrimeReservoir_padding
    {r : ℚ} {alpha : ℝ} {x R : ℕ} {s : ResidualApproximationState r}
    (halpha : 0 < alpha) (hs : s.Coherent)
    (hcard : s.terms.selected.card ≤ R)
    (hcapacity : R - s.terms.selected.card ≤
      (smoothReservoir (proposition6ReservoirScale alpha x)).card)
    (hfresh : Disjoint s.terms.used
      (smoothReservoir (proposition6ReservoirScale alpha x))) :
    ∃ padding : Finset ℕ,
      padding ⊆ smoothReservoir (proposition6ReservoirScale alpha x) ∧
      Disjoint padding s.terms.used ∧
      ∃ hp : (reservoirPaddingStep padding).Valid s.terms,
        (s.applyStep (reservoirPaddingStep padding) hp).terms.selected.card = R ∧
        (s.applyStep (reservoirPaddingStep padding) hp).Coherent ∧
        (s.applyStep (reservoirPaddingStep padding) hp).residual =
          s.residual - UnitFractions.rec_sum padding ∧
        UnitFractions.rec_sum
            (s.applyStep (reservoirPaddingStep padding) hp).terms.selected +
          (s.applyStep (reservoirPaddingStep padding) hp).residual = r ∧
        (∀ n ∈ padding,
          alpha * (x : ℝ) / 2 < (n : ℝ) ∧
          (n : ℝ) ≤ alpha * x ∧
          UnitFractions.is_smooth (proposition6ReservoirScale alpha x) n) := by
  obtain ⟨padding, hpadding, hpaddingCard⟩ :=
    exists_smoothReservoir_subset_card_eq hcapacity
  have hpadUsed : Disjoint padding s.terms.used :=
    (hfresh.mono_right hpadding).symm
  let hp : (reservoirPaddingStep padding).Valid s.terms :=
    reservoirPaddingStep_valid hs hpadUsed
  refine ⟨padding, hpadding, hpadUsed, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reservoirPaddingStep_selected hpadUsed hs,
      Finset.card_union_of_disjoint
        (hpadUsed.mono_right hs).symm,
      hpaddingCard]
    omega
  · exact ResidualApproximationState.Coherent.applyStep hp
  · exact reservoirPaddingStep_residual hpadUsed hs
  · exact (s.applyStep (reservoirPaddingStep padding) hp).balance
  · intro n hn
    have hnReservoir := hpadding hn
    have hypos : 0 < proposition6ReservoirScale alpha x := by
      have hxpos : 0 < x := by
        by_contra hx
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos hx
        subst x
        have hscale : proposition6ReservoirScale alpha 0 = 0 := by
          simp [proposition6ReservoirScale, Real.zero_rpow (by norm_num : (5 : ℝ)⁻¹ ≠ 0)]
        rw [hscale] at hnReservoir
        obtain ⟨S, hS, hScard, -⟩ := mem_smoothReservoir_source hnReservoir
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hp⟩ := hSne
        have hpdata := mem_reservoirPrimes (hS hp)
        have hple : p ≤ 0 := by exact_mod_cast hpdata.2.2
        have hppos : 0 < p := hpdata.1.pos
        omega
      exact Real.rpow_pos_of_pos (mul_pos halpha (by exact_mod_cast hxpos)) _
    have hy5 := proposition6ReservoirScale_pow_five (x := x) halpha.le
    refine ⟨(smoothReservoir_in_lower_interval hypos hy5 hnReservoir).1,
      (smoothReservoir_in_lower_interval hypos hy5 hnReservoir).2, ?_⟩
    exact smoothReservoir_primePower_bound hnReservoir

/-! ## Removal steps and availability of lower-tagged terms -/

/-- The descent measure in Martin's recursive extraction. -/
def ResidualApproximationState.primePowerMeasure {r : ℚ}
    (s : ResidualApproximationState r) : ℕ :=
  PrimePowers.largestPrimePowerPart s.residual.den

/-- A source-faithful Lemma 12 step removes a block and adds nothing. -/
def eliminationRemovalStep (U : Finset ℕ) : ApproximationStep where
  remove := U
  add := ∅

lemma eliminationRemovalStep_valid {r : ℚ} {s : ResidualApproximationState r}
    (hs : s.Coherent) {U : Finset ℕ} (hU : U ⊆ s.terms.selected) :
    (eliminationRemovalStep U).Valid s.terms := by
  refine ⟨hs, hU, ?_⟩
  simp [eliminationRemovalStep]

lemma eliminationRemovalStep_selected {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).terms.selected = s.terms.selected \ U := by
  simp [ResidualApproximationState.applyStep, ApproximationState.applyStep,
    eliminationRemovalStep]

lemma eliminationRemovalStep_residual {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).residual =
      s.residual + UnitFractions.rec_sum U := by
  simp [ResidualApproximationState.applyStep, ApproximationStep.residualDelta,
    eliminationRemovalStep]

/--
Availability invariant for descending tag elimination.  Every member of the
original block whose exact prime-power tag is no larger than the current
residual measure is still selected.
-/
def AvailableBelow (base : Finset ℕ) {r : ℚ}
    (s : ResidualApproximationState r) : Prop :=
  ∀ n ∈ base,
    PrimePowers.largestPrimePowerPart n ≤ s.primePowerMeasure →
      n ∈ s.terms.selected

/--
Removing a block tagged by the current measure preserves all terms whose tags
are at most the strictly smaller new measure.
-/
lemma AvailableBelow.eliminationRemovalStep
    {base : Finset ℕ} {r : ℚ} {s : ResidualApproximationState r}
    (havail : AvailableBelow base s) (hs : s.Coherent)
    {U : Finset ℕ} (hU : U ⊆ s.terms.selected)
    (htag : ∀ n ∈ U,
      PrimePowers.largestPrimePowerPart n = s.primePowerMeasure)
    (hdesc :
      (s.applyStep (eliminationRemovalStep U)
        (eliminationRemovalStep_valid hs hU)).primePowerMeasure <
          s.primePowerMeasure) :
    AvailableBelow base
      (s.applyStep (eliminationRemovalStep U)
        (eliminationRemovalStep_valid hs hU)) := by
  intro n hnbase hntag
  have hnold : n ∈ s.terms.selected :=
    havail n hnbase (hntag.trans hdesc.le)
  rw [eliminationRemovalStep_selected hs hU, Finset.mem_sdiff]
  refine ⟨hnold, ?_⟩
  intro hnU
  have := htag n hnU
  omega

/-- A largest-exact-prime-power bound implies `UnitFractions.is_smooth`. -/
lemma isSmooth_of_largestPrimePowerPart_le
    {z : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hmax : (PrimePowers.largestPrimePowerPart n : ℝ) ≤ z) :
    UnitFractions.is_smooth z n := by
  intro q hqpp hqdiv
  have hqexact : ∃ exactPart : ℕ,
      exactPart ∈ PrimePowers.primePowerParts n ∧ q ∣ exactPart := by
    rcases (isPrimePow_nat_iff q).1 hqpp with ⟨p, k, hp, hk, rfl⟩
    let exactPart := p ^ n.factorization p
    have hkle : k ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).1 hqdiv
    have hfac : n.factorization p ≠ 0 :=
      Nat.ne_zero_of_lt (hk.trans_le hkle)
    refine ⟨exactPart, (PrimePowers.mem_primePowerParts hn).2 ?_, ?_⟩
    · refine ⟨hp.isPrimePow.pow hfac, ?_, ?_⟩
      · dsimp [exactPart]
        simpa using Nat.ordProj_dvd n p
      · dsimp [exactPart]
        exact ((UnitFractions.factorization_eq_iff (n := n) hp hfac).2 rfl).2
    · dsimp [exactPart]
      exact pow_dvd_pow p hkle
  obtain ⟨exactPart, hpart, hqpart⟩ := hqexact
  have hpartpos : 0 < exactPart :=
    ((PrimePowers.mem_primePowerParts hn).1 hpart).1.pos
  have hqle : (q : ℝ) ≤ exactPart := by
    exact_mod_cast Nat.le_of_dvd hpartpos hqpart
  have hpartmax : (exactPart : ℝ) ≤
      PrimePowers.largestPrimePowerPart n := by
    exact_mod_cast PrimePowers.le_largestPrimePowerPart hpart
  exact hqle.trans (hpartmax.trans hmax)

/-- Smooth displayed denominators give a smooth reduced denominator for their
finite reciprocal sum. -/
lemma recSum_den_isSmooth {y : ℝ} {A : Finset ℕ}
    (hzero : ∀ n ∈ A, n ≠ 0)
    (hsmooth : ∀ n ∈ A, UnitFractions.is_smooth y n) :
    UnitFractions.is_smooth y (UnitFractions.rec_sum A).den := by
  intro q hq hqden
  have hqlcm : q ∣ A.lcm id :=
    hqden.trans (PrimePowers.recSum_den_dvd_lcm A)
  obtain ⟨n, hn, hqn⟩ :=
    Lemma12.isPrimePow_dvd_finsetLcm hq hzero hqlcm
  exact hsmooth n hn q hq hqn

/-- Smoothness bounds the largest exact prime-power part by the natural floor
of the smoothness parameter. -/
lemma largestPrimePowerPart_le_floor_of_isSmooth
    {y : ℝ} {n : ℕ} (hsmooth : UnitFractions.is_smooth y n) :
    PrimePowers.largestPrimePowerPart n ≤ ⌊y⌋₊ := by
  by_cases hn : 2 ≤ n
  · have hmem := PrimePowers.largestPrimePowerPart_mem hn
    have hspec := (PrimePowers.mem_primePowerParts (by omega : n ≠ 0)).mp hmem
    exact Nat.le_floor (hsmooth _ hspec.1 hspec.2.1)
  · have hempty : PrimePowers.primePowerParts n = ∅ :=
      PrimePowers.primePowerParts_empty_iff.mpr (Nat.lt_of_not_ge hn)
    simp [PrimePowers.largestPrimePowerPart, hempty]

/-- Subtracting a reciprocal sum whose displayed denominators are smooth
preserves smoothness of a smooth rational denominator. -/
lemma sub_recSum_den_isSmooth {y : ℝ} (rho : ℚ) {A : Finset ℕ}
    (hrho : UnitFractions.is_smooth y rho.den)
    (hzero : ∀ n ∈ A, n ≠ 0)
    (hA : ∀ n ∈ A, UnitFractions.is_smooth y n) :
    UnitFractions.is_smooth y (rho - UnitFractions.rec_sum A).den := by
  have hsum := recSum_den_isSmooth hzero hA
  intro q hq hqden
  have hqLcm : q ∣ Nat.lcm rho.den (UnitFractions.rec_sum A).den :=
    hqden.trans (Rat.sub_den_dvd_lcm rho (UnitFractions.rec_sum A))
  rcases Lemma12.isPrimePow_dvd_lcm hq rho.den_ne_zero
      (UnitFractions.rec_sum A).den_ne_zero hqLcm with hqrho | hqsum
  · exact hrho q hq hqrho
  · exact hsum q hq hqsum

/-- Smoothness at the real fifth-root scale is exactly the integral
prime-power bound stored in an approximation certificate. -/
lemma primePower_pow_five_le_of_den_isSmooth
    {x d : ℕ}
    (hsmooth : UnitFractions.is_smooth
      ((x : ℝ) ^ ((5 : ℝ)⁻¹)) d) :
    ∀ q : ℕ, IsPrimePow q → q ∣ d → q ^ 5 ≤ x := by
  intro q hq hqd
  have hqle : (q : ℝ) ≤ (x : ℝ) ^ ((5 : ℝ)⁻¹) :=
    hsmooth q hq hqd
  have hpow : (q : ℝ) ^ 5 ≤
      ((x : ℝ) ^ ((5 : ℝ)⁻¹)) ^ 5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg q) hqle 5
  have hroot : ((x : ℝ) ^ ((5 : ℝ)⁻¹)) ^ 5 = x := by
    convert Real.rpow_inv_natCast_pow (Nat.cast_nonneg x)
      (by norm_num : (5 : ℕ) ≠ 0) using 1
    all_goals norm_num
  rw [hroot] at hpow
  exact_mod_cast hpow

/-!
## Instantiating one recursion stage with the concrete Lemma 12

The sign change is the correction to the printed Proposition 6 recursion:
Lemma 12 is applied to the negative residual.  Removing `U` from the selected
set changes the residual from `ρ` to `ρ + rec_sum U`, the negative of
`-ρ - rec_sum U` appearing in Lemma 12.
-/

theorem lemma12_eliminationRemovalStep
    {r : ℚ} {alpha xi z : ℝ} {x : ℕ}
    {s : ResidualApproximationState r} {M : Finset ℕ}
    (hs : s.Coherent)
    (havail : AvailableBelow (initialSmoothBlock alpha x z) s)
    (hdata : Lemma12.CandidateData xi x s.primePowerMeasure (-s.residual) M)
    (hsurj : Lemma12.BoundedInverseSubsetSurjective s.primePowerMeasure
      (Lemma12.martinBlockBound x s.primePowerMeasure) M)
    (hxi : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < xi * x)
    (hqz : (s.primePowerMeasure : ℝ) ≤ z) :
    ∃ U : Finset ℕ,
      U.card ≤ Lemma12.martinBlockBound x s.primePowerMeasure ∧
      U ⊆ initialSmoothBlock alpha x z ∧
      ∃ hp : (eliminationRemovalStep U).Valid s.terms,
        (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
          s.primePowerMeasure ∧
        AvailableBelow (initialSmoothBlock alpha x z)
          (s.applyStep (eliminationRemovalStep U) hp) := by
  obtain ⟨U, hUcard, hUint, hUtag, -, hdescNeg⟩ :=
    Lemma12.largePrimePowerElimination hdata hsurj
  have hqspec :=
    (PrimePowers.mem_primePowerParts (-s.residual).den_ne_zero).mp hdata.q_part
  have hqpos : 0 < s.primePowerMeasure := hqspec.1.pos
  have hUbase : U ⊆ initialSmoothBlock alpha x z := by
    intro u hu
    apply mem_initialSmoothBlock.mpr
    have huLowerR : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < u :=
      hxi.trans_le (hUint u hu).1
    have huLower : ⌊alpha * (x : ℝ)⌋₊ < u := by exact_mod_cast huLowerR
    have huUpper : u ≤ x := by exact_mod_cast (hUint u hu).2
    have hu0 : u ≠ 0 := by omega
    have huSmooth : UnitFractions.is_smooth z u := by
      apply isSmooth_of_largestPrimePowerPart_le hu0
      rw [hUtag u hu]
      exact hqz
    exact ⟨huLower, huUpper, huSmooth⟩
  have hUselected : U ⊆ s.terms.selected := by
    intro u hu
    exact havail u (hUbase hu) (by rw [hUtag u hu])
  let hp : (eliminationRemovalStep U).Valid s.terms :=
    eliminationRemovalStep_valid hs hUselected
  have hresidual :
      (s.applyStep (eliminationRemovalStep U) hp).residual =
        s.residual + UnitFractions.rec_sum U := by
    exact eliminationRemovalStep_residual hs hUselected
  have hdenEq :
      ((-s.residual) - UnitFractions.rec_sum U).den =
        (s.residual + UnitFractions.rec_sum U).den := by
    have heq : (-s.residual) - UnitFractions.rec_sum U =
        -(s.residual + UnitFractions.rec_sum U) := by ring
    rw [heq, Rat.den_neg_eq_den]
  have hdesc :
      (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
        s.primePowerMeasure := by
    rw [ResidualApproximationState.primePowerMeasure, hresidual, ← hdenEq]
    exact hdescNeg
  refine ⟨U, hUcard, hUbase, hp, hdesc, ?_⟩
  exact havail.eliminationRemovalStep hs hUselected hUtag hdesc

/-- Sum of the worst-case Lemma 12 block bounds for all tags up to `Q`. -/
def totalEliminationBudget (x Q : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (Q + 1), Lemma12.martinBlockBound x q

lemma totalEliminationBudget_mono (x : ℕ) : Monotone (totalEliminationBudget x) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.succ_le_succ hab)
  · simp

lemma largestPrimePowerPart_mem_of_pos {n : ℕ}
    (hpos : 0 < PrimePowers.largestPrimePowerPart n) :
    PrimePowers.largestPrimePowerPart n ∈ PrimePowers.primePowerParts n := by
  apply PrimePowers.largestPrimePowerPart_mem
  by_contra hn
  have hempty : PrimePowers.primePowerParts n = ∅ :=
    PrimePowers.primePowerParts_empty_iff.mpr (Nat.lt_of_not_ge hn)
  rw [PrimePowers.largestPrimePowerPart, hempty] at hpos
  simp at hpos

/-- Every prime power in the cofactor left after removing the largest exact
prime-power part is strictly smaller than that part. -/
lemma primePower_dvd_cofactor_lt_largest
    {t : ℚ} {q ℓ : ℕ}
    (hqpart : q ∈ PrimePowers.primePowerParts t.den)
    (hmax : PrimePowers.largestPrimePowerPart t.den = q)
    (hℓpp : IsPrimePow ℓ) (hℓdiv : ℓ ∣ t.den / q) : ℓ < q := by
  have hqspec := (PrimePowers.mem_primePowerParts t.den_ne_zero).mp hqpart
  have hℓden : ℓ ∣ t.den :=
    hℓdiv.trans (Nat.div_dvd_of_dvd hqspec.2.1)
  have hsmooth : UnitFractions.is_smooth (q : ℝ) t.den := by
    apply isSmooth_of_largestPrimePowerPart_le t.den_ne_zero
    rw [hmax]
  have hℓle : ℓ ≤ q := by
    exact_mod_cast hsmooth ℓ hℓpp hℓden
  have hℓne : ℓ ≠ q := by
    intro heq
    subst ℓ
    have hqone := Nat.eq_one_of_dvd_coprimes hqspec.2.2 dvd_rfl hℓdiv
    exact hqspec.1.ne_one hqone
  exact lt_of_le_of_ne hℓle hℓne

/-- The precise finite input which the four-prime construction and the
modular subset-sum theorem supply at one residual state. -/
def Lemma12StepData {r : ℚ} (xi : ℝ) (x : ℕ)
    (s : ResidualApproximationState r) : Prop :=
  ∃ M : Finset ℕ,
    Lemma12.CandidateData xi x s.primePowerMeasure (-s.residual) M ∧
      Lemma12.BoundedInverseSubsetSurjective s.primePowerMeasure
        (Lemma12.martinBlockBound x s.primePowerMeasure) M

/-- Assemble the exact Lemma 12 input from an explicit subfamily of the
four-prime candidates.  All structural, interval, largest-part, and auxiliary
LCM fields are discharged here; only the separately proved subset-sum
surjectivity remains as an argument. -/
theorem lemma12StepData_of_rawCandidateFamily
    {r : ℚ} {xi : ℝ} {x p ν : ℕ}
    {s : ResidualApproximationState r} {M : Finset ℕ}
    (hxi : 0 < xi) (hxi1 : xi < 1) (hx : 0 < x)
    (hp : p.Prime) (hν : 0 < ν)
    (hqeq : s.primePowerMeasure = p ^ ν)
    (hrange : Lemma12.InEliminationRange x s.primePowerMeasure)
    (hM : M ⊆ Lemma12Candidates.rawCandidates p
      (Lemma12Candidates.fourthRoot xi)
      (Lemma12Candidates.fourthRoot ((x : ℝ) / (p ^ ν : ℕ))))
    (hsurj : Lemma12.BoundedInverseSubsetSurjective s.primePowerMeasure
      (Lemma12.martinBlockBound x s.primePowerMeasure) M) :
    Lemma12StepData xi x s := by
  have hqpos : 0 < s.primePowerMeasure := by
    rw [hqeq]
    exact pow_pos hp.pos ν
  have hqpartResidual : s.primePowerMeasure ∈
      PrimePowers.primePowerParts s.residual.den :=
    largestPrimePowerPart_mem_of_pos hqpos
  have hqpart : p ^ ν ∈ PrimePowers.primePowerParts (-s.residual).den := by
    rw [Rat.den_neg_eq_den, ← hqeq]
    exact hqpartResidual
  have hcofactor : ∀ ℓ : ℕ, IsPrimePow ℓ →
      ℓ ∣ (-s.residual).den / (p ^ ν) → ℓ < p ^ ν := by
    intro ℓ hℓpp hℓdiv
    apply primePower_dvd_cofactor_lt_largest hqpart
    · simpa [ResidualApproximationState.primePowerMeasure,
        Rat.den_neg_eq_den] using hqeq
    · exact hℓpp
    · exact hℓdiv
  unfold Lemma12StepData
  rw [hqeq]
  refine ⟨M, ?_, ?_⟩
  · apply Lemma12.candidateData_of_rawCandidateFamily
      hxi hxi1 hx hp hν
    · simpa [hqeq] using hrange
    · exact hqpart
    · exact hM
    · exact hcofactor
  · simpa [hqeq] using hsurj

/-- The strong `log⁻³⁰` range used by the uniform candidate construction is
contained in Martin's `log⁻²²` elimination range once `log x ≥ 1`. -/
lemma inEliminationRange_of_strongRange
    {x q : ℕ} (hlog : 1 ≤ Real.log (x : ℝ))
    (hrange : Lemma12Numerics.InStrongEliminationRange x q) :
    Lemma12.InEliminationRange x q := by
  refine ⟨hrange.1, hrange.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg x)
  exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)

/-- Uniform, unconditional Lemma 12 input at every residual state in the
strong elimination range.  The four-prime family, its exact cardinality, and
the bounded inverse-subset surjectivity are all supplied by
`Lemma12Numerics`; no state-local number-theoretic theorem remains as a
parameter. -/
theorem eventually_lemma12StepData_threeFourths :
    ∀ᶠ x : ℕ in atTop, ∀ {r : ℚ} (s : ResidualApproximationState r),
      Lemma12Numerics.InStrongEliminationRange x s.primePowerMeasure →
      Lemma12StepData ((3 : ℝ) / 4) x s := by
  have hfamilies :=
    Lemma12Numerics.eventually_exists_martin_candidate_family
      (show (0 : ℝ) < 3 / 4 by norm_num)
      (show (3 : ℝ) / 4 < 1 by norm_num)
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hfamilies, hlogTop.eventually_ge_atTop 1]
      with x hfamily hlog
  intro r s hrange
  have hx : 0 < x := by
    have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
    have hxone : 1 < (x : ℝ) :=
      (Real.log_pos_iff (Nat.cast_nonneg x)).mp hlogpos
    exact_mod_cast (zero_lt_one.trans hxone)
  have hqpos : 0 < s.primePowerMeasure := by
    have hrootpos : 0 < (x : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hx) _
    have hqreal : (0 : ℝ) < s.primePowerMeasure :=
      hrootpos.trans_le hrange.1
    exact_mod_cast hqreal
  have hqpart : s.primePowerMeasure ∈
      PrimePowers.primePowerParts s.residual.den :=
    largestPrimePowerPart_mem_of_pos hqpos
  have hqpp : IsPrimePow s.primePowerMeasure :=
    ((PrimePowers.mem_primePowerParts s.residual.den_ne_zero).mp hqpart).1
  rcases (isPrimePow_nat_iff s.primePowerMeasure).1 hqpp with
    ⟨p, ν, hp, hν, hqeq⟩
  obtain ⟨M, -, hM, -, -, -, -, -, hsurj⟩ :=
    hfamily p ν hp hν (by simpa [hqeq] using hrange)
  have hsurj' : Lemma12.BoundedInverseSubsetSurjective s.primePowerMeasure
      (Lemma12.martinBlockBound x s.primePowerMeasure) M := by
    rw [← hqeq]
    exact hsurj
  apply lemma12StepData_of_rawCandidateFamily
      (s := s) (M := M) (p := p) (ν := ν)
  · norm_num
  · norm_num
  · exact hx
  · exact hp
  · exact hν
  · exact hqeq.symm
  · exact inEliminationRange_of_strongRange hlog hrange
  · simpa [hqeq] using hM
  · exact hsurj'

/--
The complete output of the descending removal recursion, including the union of
all removed blocks and the explicit sum of their individual Lemma 12 bounds.
-/
structure RemovalDescentOutcome
    (base : Finset ℕ) (x y : ℕ) {r : ℚ}
    (start : ResidualApproximationState r) where
  final : ResidualApproximationState r
  removed : Finset ℕ
  coherent : final.Coherent
  available : AvailableBelow base final
  measure_le : final.primePowerMeasure ≤ y
  removed_subset_base : removed ⊆ base
  removed_subset_selected : removed ⊆ start.terms.selected
  selected_eq : final.terms.selected = start.terms.selected \ removed
  used_eq : final.terms.used = start.terms.used
  residual_eq : final.residual = start.residual + UnitFractions.rec_sum removed
  card_le : removed.card ≤ totalEliminationBudget x start.primePowerMeasure

lemma RemovalDescentOutcome.final_card_eq
    {base : Finset ℕ} {x y : ℕ} {r : ℚ}
    {start : ResidualApproximationState r}
    (out : RemovalDescentOutcome base x y start) :
    out.final.terms.selected.card =
      start.terms.selected.card - out.removed.card := by
  rw [out.selected_eq, Finset.card_sdiff_of_subset out.removed_subset_selected]

/-- A removal-only step leaves the ever-used set unchanged. -/
lemma eliminationRemovalStep_used {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).terms.used = s.terms.used := by
  simp [ResidualApproximationState.applyStep, ApproximationState.applyStep,
    eliminationRemovalStep]

/--
Well-founded descending recursion with exact removal-set bookkeeping.  The
one-step premise is precisely what `lemma12_eliminationRemovalStep` proves from
concrete candidate data and bounded inverse-subset surjectivity.
-/
noncomputable def exists_removalDescentOutcome
    (base : Finset ℕ) (x y measureBound : ℕ) {r : ℚ}
    (start : ResidualApproximationState r) (hcoh : start.Coherent)
    (havail : AvailableBelow base start)
    (hbound : start.primePowerMeasure ≤ measureBound)
    (hstep : ∀ s : ResidualApproximationState r, s.Coherent →
      AvailableBelow base s → s.primePowerMeasure ≤ measureBound →
      y < s.primePowerMeasure →
      ∃ U : Finset ℕ,
        U.card ≤ Lemma12.martinBlockBound x s.primePowerMeasure ∧
        U ⊆ base ∧
        ∃ hp : (eliminationRemovalStep U).Valid s.terms,
          (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
            s.primePowerMeasure ∧
          AvailableBelow base (s.applyStep (eliminationRemovalStep U) hp)) :
    RemovalDescentOutcome base x y start := by
  induction hmeasure : start.primePowerMeasure using Nat.strongRecOn generalizing start with
  | ind q ih =>
      by_cases hdone : start.primePowerMeasure ≤ y
      · exact
          { final := start
            removed := ∅
            coherent := hcoh
            available := havail
            measure_le := hdone
            removed_subset_base := by simp
            removed_subset_selected := by simp
            selected_eq := by simp
            used_eq := rfl
            residual_eq := by simp
            card_le := by simp }
      · have habove : y < start.primePowerMeasure := Nat.lt_of_not_ge hdone
        let hstage := hstep start hcoh havail hbound habove
        let U : Finset ℕ := Classical.choose hstage
        have hUfacts := Classical.choose_spec hstage
        have hUcard : U.card ≤
            Lemma12.martinBlockBound x start.primePowerMeasure := hUfacts.1
        have hUbase : U ⊆ base := hUfacts.2.1
        let hp : (eliminationRemovalStep U).Valid start.terms :=
          Classical.choose hUfacts.2.2
        have hpFacts := Classical.choose_spec hUfacts.2.2
        have hdesc :
            (start.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
              start.primePowerMeasure := hpFacts.1
        have hnextAvail : AvailableBelow base
            (start.applyStep (eliminationRemovalStep U) hp) := hpFacts.2
        have hUselected : U ⊆ start.terms.selected := hp.2.1
        let next := start.applyStep (eliminationRemovalStep U) hp
        have hnextCoh : next.Coherent :=
          ResidualApproximationState.Coherent.applyStep hp
        have hnextSelected : next.terms.selected = start.terms.selected \ U := by
          simp [next, ResidualApproximationState.applyStep,
            ApproximationState.applyStep, eliminationRemovalStep]
        have hnextMeasure : next.primePowerMeasure < q := by
          rw [← hmeasure]
          exact hdesc
        have hnextBound : next.primePowerMeasure ≤ measureBound :=
          hdesc.le.trans hbound
        have tail :=
          ih next.primePowerMeasure hnextMeasure next hnextCoh hnextAvail hnextBound rfl
        let removed := U ∪ tail.removed
        have hdisjoint : Disjoint U tail.removed := by
          rw [Finset.disjoint_left]
          intro n hnU hnTail
          have hnNext : n ∈ next.terms.selected := tail.removed_subset_selected hnTail
          have hnDiff : n ∈ start.terms.selected \ U := by
            rwa [hnextSelected] at hnNext
          exact (Finset.mem_sdiff.mp hnDiff).2 hnU
        refine
          { final := tail.final
            removed := removed
            coherent := tail.coherent
            available := tail.available
            measure_le := tail.measure_le
            removed_subset_base := ?_
            removed_subset_selected := ?_
            selected_eq := ?_
            used_eq := ?_
            residual_eq := ?_
            card_le := ?_ }
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnTail
          · exact hUbase hnU
          · exact tail.removed_subset_base hnTail
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnTail
          · exact hUselected hnU
          · have hnNext := tail.removed_subset_selected hnTail
            have hnDiff : n ∈ start.terms.selected \ U := by
              rwa [hnextSelected] at hnNext
            exact (Finset.mem_sdiff.mp hnDiff).1
        · rw [tail.selected_eq]
          ext n
          simp only [hnextSelected, Finset.mem_sdiff]
          simp [removed]
          tauto
        · rw [tail.used_eq]
          exact eliminationRemovalStep_used hcoh hUselected
        · rw [tail.residual_eq]
          have hnextResidual : next.residual =
              start.residual + UnitFractions.rec_sum U := by
            simpa [next] using eliminationRemovalStep_residual hcoh hUselected
          rw [hnextResidual, UnitFractions.rec_sum_disjoint hdisjoint]
          ring
        · rw [Finset.card_union_of_disjoint hdisjoint]
          have htailBudget :
              totalEliminationBudget x next.primePowerMeasure ≤
                ∑ i ∈ Finset.range start.primePowerMeasure,
                  Lemma12.martinBlockBound x i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono hdesc
            · simp
          calc
            U.card + tail.removed.card ≤
                Lemma12.martinBlockBound x start.primePowerMeasure +
                  totalEliminationBudget x next.primePowerMeasure :=
              Nat.add_le_add hUcard tail.card_le
            _ ≤ Lemma12.martinBlockBound x start.primePowerMeasure +
                ∑ i ∈ Finset.range start.primePowerMeasure,
                  Lemma12.martinBlockBound x i := Nat.add_le_add_left htailBudget _
            _ = totalEliminationBudget x start.primePowerMeasure := by
              rw [totalEliminationBudget, Finset.sum_range_succ]
              omega

/--
Run the removal recursion using the actual finite conclusion of Martin's
Lemma 12, rather than an abstract one-step eliminator.  The only input left in
this theorem is `Lemma12StepData`, the exact interface proved by the explicit
four-prime candidate and subset-sum construction.
-/
noncomputable def lemma12RemovalDescent
    (alpha xi z : ℝ) (base : Finset ℕ) (x y measureBound : ℕ)
    {r : ℚ} (start : ResidualApproximationState r)
    (hbase : base = initialSmoothBlock alpha x z)
    (hcoh : start.Coherent) (havail : AvailableBelow base start)
    (hbound : start.primePowerMeasure ≤ measureBound)
    (hboundZ : (measureBound : ℝ) ≤ z)
    (hxi : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < xi * x)
    (hdata : ∀ s : ResidualApproximationState r, s.Coherent →
      AvailableBelow base s → s.primePowerMeasure ≤ measureBound →
      y < s.primePowerMeasure → Lemma12StepData xi x s) :
    RemovalDescentOutcome base x y start :=
  exists_removalDescentOutcome base x y measureBound start hcoh havail hbound
    (fun s hs ha hsBound hy ↦ by
      have hqz : (s.primePowerMeasure : ℝ) ≤ z := by
        have hcast : (s.primePowerMeasure : ℝ) ≤ measureBound := by
          exact_mod_cast hsBound
        exact hcast.trans hboundZ
      obtain ⟨M, hMdata, hMsurj⟩ := hdata s hs ha hsBound hy
      subst base
      exact lemma12_eliminationRemovalStep hs ha hMdata hMsurj hxi hqz)

/-! ## Exact padding and certificate assembly -/

/-- The rational residual left by the explicit initial smooth block. -/
def initialResidual (r : ℚ) (alpha : ℝ) (x : ℕ) (z : ℝ) : ℚ :=
  r - UnitFractions.rec_sum (initialSmoothBlock alpha x z)

/-- Initial block and initial residual bundled with their exact balance. -/
def initialResidualApproximationState
    (r : ℚ) (alpha : ℝ) (x : ℕ) (z : ℝ) :
    ResidualApproximationState r where
  terms := initialApproximationState alpha x z
  residual := initialResidual r alpha x z
  balance := by
    simp [initialResidual, initialApproximationState]

/-- The initial residual inherits the smoothness bound of both the target
rational and every denominator in the initial block. -/
lemma initialResidual_den_isSmooth
    {r : ℚ} {alpha z : ℝ} {x : ℕ}
    (hr : UnitFractions.is_smooth z r.den) :
    UnitFractions.is_smooth z (initialResidual r alpha x z).den := by
  rw [initialResidual]
  apply sub_recSum_den_isSmooth r hr
  · intro n hn hn0
    subst n
    exact initialSmoothBlock_zero_not_mem alpha z x hn
  · intro n hn
    exact initialSmoothBlock_smooth hn

/-- Consequently the starting descent measure is at most the natural smooth
cutoff. -/
lemma initialResidualApproximationState_measure_le_floor
    {r : ℚ} {alpha z : ℝ} {x : ℕ} (hr : UnitFractions.is_smooth z r.den) :
    (initialResidualApproximationState r alpha x z).primePowerMeasure ≤ ⌊z⌋₊ := by
  apply largestPrimePowerPart_le_floor_of_isSmooth
  exact initialResidual_den_isSmooth hr

/--
Turn a completed Lemma 12 removal descent into a Proposition 6 certificate.
All loss estimates are explicit in the hypotheses: the removal union is
bounded by `totalEliminationBudget`, and the same quantity controls both the
reservoir capacity and the reciprocal-sum margins.  No analytic or
number-theoretic conclusion is assumed inside the bookkeeping proof.
-/
theorem exists_approximationCertificate_of_removalDescent
    {r : ℚ} {alpha beta z : ℝ} {x y R : ℕ}
    (halpha : 0 < alpha) (halphaOne : alpha ≤ 1)
    (hbeta : 0 < beta) (hbetaAlpha : beta ≤ alpha)
    (hExpLe : Real.exp (-(r : ℝ)) ≤ beta) (hx : 0 < x)
    (out : RemovalDescentOutcome (initialSmoothBlock alpha x z) x y
      (initialResidualApproximationState r alpha x z))
    (hmainCard : (initialSmoothBlock alpha x z).card ≤ R)
    (hcapacity :
      R - (initialSmoothBlock alpha x z).card +
          totalEliminationBudget x
            (initialResidualApproximationState r alpha x z).primePowerMeasure ≤
        (smoothReservoir (proposition6ReservoirScale beta x)).card)
    (hyRoot : (y : ℝ) ≤ (x : ℝ) ^ ((5 : ℝ)⁻¹))
    (hlowerPositive :
      0 < (Real.log (x : ℝ))⁻¹)
    (hlowerXMargin :
      (Real.log (x : ℝ))⁻¹ +
          ((R - (initialSmoothBlock alpha x z).card +
              totalEliminationBudget x
                (initialResidualApproximationState r alpha x z).primePowerMeasure : ℕ) : ℝ) /
            (beta * x / 2) <
        (initialResidual r alpha x z : ℝ))
    (hupperMargin :
      (initialResidual r alpha x z : ℝ) +
          (totalEliminationBudget x
              (initialResidualApproximationState r alpha x z).primePowerMeasure : ℝ) /
            (alpha * x) < 1) :
    Nonempty (ApproximationCertificate r x R) := by
  let start := initialResidualApproximationState r alpha x z
  let reservoir := smoothReservoir (proposition6ReservoirScale beta x)
  have hfinalCardEq : out.final.terms.selected.card =
      (initialSmoothBlock alpha x z).card - out.removed.card := by
    simpa [start, initialResidualApproximationState, initialApproximationState] using
      out.final_card_eq
  have hfinalCard : out.final.terms.selected.card ≤ R := by
    rw [hfinalCardEq]
    omega
  have hneed : R - out.final.terms.selected.card ≤ reservoir.card := by
    have houtBudget := out.card_le
    have hneedBound : R - out.final.terms.selected.card ≤
        R - (initialSmoothBlock alpha x z).card +
          totalEliminationBudget x
            (initialResidualApproximationState r alpha x z).primePowerMeasure := by
      rw [hfinalCardEq]
      omega
    exact hneedBound.trans (by simpa [reservoir] using hcapacity)
  have hfresh : Disjoint out.final.terms.used reservoir := by
    rw [out.used_eq]
    change Disjoint (initialSmoothBlock alpha x z) reservoir
    simpa [reservoir] using proposition6Reservoir_disjoint_initial_of_le
      (x := x) (z := z) hbeta hbetaAlpha
  obtain ⟨padding, hpadding, hpaddingUsed, hp, hcard, hcoherent,
      hresidual, hbalance, hpaddingProps⟩ :=
    exists_fivePrimeReservoir_padding hbeta out.coherent hfinalCard hneed hfresh
  let completed := out.final.applyStep (reservoirPaddingStep padding) hp
  have hpaddingCard : padding.card = R - out.final.terms.selected.card := by
    have hselected := reservoirPaddingStep_selected hpaddingUsed out.coherent
    have hdis : Disjoint out.final.terms.selected padding :=
      hpaddingUsed.mono_right out.coherent |>.symm
    have hcardUnion : (out.final.terms.selected ∪ padding).card =
        out.final.terms.selected.card + padding.card :=
      Finset.card_union_of_disjoint hdis
    have hcompletedCard : completed.terms.selected.card = R := by
      simpa [completed] using hcard
    rw [hselected, hcardUnion] at hcompletedCard
    omega
  have hpaddingCardBound : padding.card ≤
      R - (initialSmoothBlock alpha x z).card +
        totalEliminationBudget x
          (initialResidualApproximationState r alpha x z).primePowerMeasure := by
    rw [hpaddingCard, hfinalCardEq]
    have houtBudget := out.card_le
    omega
  have halphaX : 0 < alpha * (x : ℝ) :=
    mul_pos halpha (by exact_mod_cast hx)
  have hbetaX : 0 < beta * (x : ℝ) :=
    mul_pos hbeta (by exact_mod_cast hx)
  have hremovedSum : ((UnitFractions.rec_sum out.removed : ℚ) : ℝ) ≤
      (out.removed.card : ℝ) / (alpha * x) := by
    apply UnitFractions.rec_sum_le_card_div halphaX
    intro n hn
    exact (initialSmoothBlock_lower halpha.le (out.removed_subset_base hn)).le
  have hpaddingSum : ((UnitFractions.rec_sum padding : ℚ) : ℝ) ≤
      (padding.card : ℝ) / (beta * x / 2) := by
    apply UnitFractions.rec_sum_le_card_div (div_pos hbetaX (by norm_num))
    intro n hn
    exact (hpaddingProps n hn).1.le
  have hremovedNonneg :
      0 ≤ ((UnitFractions.rec_sum out.removed : ℚ) : ℝ) := by
    exact_mod_cast UnitFractions.rec_sum_nonneg
  have hpaddingNonneg :
      0 ≤ ((UnitFractions.rec_sum padding : ℚ) : ℝ) := by
    exact_mod_cast UnitFractions.rec_sum_nonneg
  have hremovedBudget : ((UnitFractions.rec_sum out.removed : ℚ) : ℝ) ≤
      (totalEliminationBudget x
          (initialResidualApproximationState r alpha x z).primePowerMeasure : ℝ) /
        (alpha * x) := by
    refine hremovedSum.trans ?_
    apply div_le_div_of_nonneg_right _ halphaX.le
    exact_mod_cast out.card_le
  have hpaddingBudget : ((UnitFractions.rec_sum padding : ℚ) : ℝ) ≤
      ((R - (initialSmoothBlock alpha x z).card +
          totalEliminationBudget x
            (initialResidualApproximationState r alpha x z).primePowerMeasure : ℕ) : ℝ) /
        (beta * x / 2) := by
    refine hpaddingSum.trans ?_
    apply div_le_div_of_nonneg_right _ (div_nonneg hbetaX.le (by norm_num))
    exact_mod_cast hpaddingCardBound
  have hcompletedResidualQ : completed.residual =
      initialResidual r alpha x z + UnitFractions.rec_sum out.removed -
        UnitFractions.rec_sum padding := by
    rw [show completed.residual = out.final.residual -
        UnitFractions.rec_sum padding by simpa [completed] using hresidual,
      out.residual_eq]
    rfl
  have hcompletedResidualR : (completed.residual : ℝ) =
      (initialResidual r alpha x z : ℝ) +
        (UnitFractions.rec_sum out.removed : ℝ) -
        (UnitFractions.rec_sum padding : ℝ) := by
    have hcast := congrArg (fun u : ℚ ↦ (u : ℝ)) hcompletedResidualQ
    norm_num at hcast ⊢
    exact hcast
  have hlowerX : (Real.log (x : ℝ))⁻¹ < (completed.residual : ℝ) := by
    rw [hcompletedResidualR]
    nlinarith
  have hupper : (completed.residual : ℝ) < 1 := by
    rw [hcompletedResidualR]
    nlinarith
  have hpositiveR : (0 : ℝ) < (completed.residual : ℝ) :=
    hlowerPositive.trans hlowerX
  have hpositiveQ : (0 : ℚ) < completed.residual := by
    exact_mod_cast hpositiveR
  have hfinalSmooth : UnitFractions.is_smooth
      ((x : ℝ) ^ ((5 : ℝ)⁻¹)) out.final.residual.den := by
    apply isSmooth_of_largestPrimePowerPart_le out.final.residual.den_ne_zero
    exact (by exact_mod_cast out.measure_le :
      (out.final.primePowerMeasure : ℝ) ≤ y) |>.trans hyRoot
  have hreservoirScaleLeRoot : proposition6ReservoirScale beta x ≤
      (x : ℝ) ^ ((5 : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow
    · exact mul_nonneg hbeta.le (Nat.cast_nonneg x)
    · exact mul_le_of_le_one_left (Nat.cast_nonneg x)
        (hbetaAlpha.trans halphaOne)
    · norm_num
  have hpaddingSmooth : ∀ n ∈ padding,
      UnitFractions.is_smooth ((x : ℝ) ^ ((5 : ℝ)⁻¹)) n := by
    intro n hn q hq hqn
    exact (smoothReservoir_primePower_bound (hpadding hn) q hq hqn).trans
      hreservoirScaleLeRoot
  have hpaddingZero : ∀ n ∈ padding, n ≠ 0 := by
    intro n hn hn0
    subst n
    have hzeroLower := (hpaddingProps 0 hn).1
    norm_num at hzeroLower
    nlinarith
  have hcompletedSmooth : UnitFractions.is_smooth
      ((x : ℝ) ^ ((5 : ℝ)⁻¹)) completed.residual.den := by
    rw [show completed.residual = out.final.residual -
        UnitFractions.rec_sum padding by simpa [completed] using hresidual]
    exact sub_recSum_den_isSmooth out.final.residual hfinalSmooth
      hpaddingZero hpaddingSmooth
  have hprimePowerBound :=
    primePower_pow_five_le_of_den_isSmooth hcompletedSmooth
  have hcompletedZero : 0 ∉ completed.terms.selected := by
    intro hzero
    have hselected := reservoirPaddingStep_selected hpaddingUsed out.coherent
    rw [show completed.terms.selected = out.final.terms.selected ∪ padding by
      simpa [completed] using hselected, Finset.mem_union] at hzero
    rcases hzero with hzero | hzero
    · have hfinalSubset : out.final.terms.selected ⊆ initialSmoothBlock alpha x z := by
        rw [out.selected_eq]
        exact Finset.sdiff_subset.trans (by
          change (initialSmoothBlock alpha x z) ⊆ initialSmoothBlock alpha x z
          exact Finset.Subset.rfl)
      exact initialSmoothBlock_zero_not_mem alpha z x (hfinalSubset hzero)
    · exact hpaddingZero 0 hzero rfl
  have hcompletedInterval : ∀ n ∈ completed.terms.selected,
      Real.exp (-(r : ℝ)) * (x : ℝ) / 2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ x := by
    intro n hn
    have hselected := reservoirPaddingStep_selected hpaddingUsed out.coherent
    rw [show completed.terms.selected = out.final.terms.selected ∪ padding by
      simpa [completed] using hselected, Finset.mem_union] at hn
    rcases hn with hn | hn
    · have hnBase : n ∈ initialSmoothBlock alpha x z := by
        rw [out.selected_eq] at hn
        exact Finset.sdiff_subset hn
      constructor
      · calc
          Real.exp (-(r : ℝ)) * (x : ℝ) / 2 ≤ alpha * (x : ℝ) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hExpLe.trans hbetaAlpha)
                (Nat.cast_nonneg x)) (by norm_num)
          _ ≤ alpha * (x : ℝ) :=
            div_le_self (mul_nonneg halpha.le (Nat.cast_nonneg x)) (by norm_num)
          _ ≤ (n : ℝ) := (initialSmoothBlock_lower halpha.le hnBase).le
      · exact_mod_cast initialSmoothBlock_upper hnBase
    · have hpdata := hpaddingProps n hn
      constructor
      · exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hExpLe (Nat.cast_nonneg x)) (by norm_num)).trans
            hpdata.1.le
      · have hleBetaAlpha : beta * (x : ℝ) ≤ alpha * x :=
          mul_le_mul_of_nonneg_right hbetaAlpha (Nat.cast_nonneg x)
        have hleAlpha : alpha * (x : ℝ) ≤ x :=
          mul_le_of_le_one_left (Nat.cast_nonneg x) halphaOne
        exact hpdata.2.1.trans (hleBetaAlpha.trans hleAlpha)
  exact ⟨approximationCertificate_of_residualState completed
    (by simpa [completed] using hcard) hcompletedZero hcompletedInterval
    hpositiveQ hlowerX hupper hprimePowerBound⟩

/-! ## Concrete initialization -/

end

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition6Asymptotic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: analytic estimates for Martin's Proposition 6

This file proves the analytic and counting assertions for the explicit initial
block used in `Proposition6.lean`.  The main cutoff is `x / log(x)^30`.  The
integers discarded from a terminal interval are covered by large exact
prime-power divisors, so the prime-power Mertens estimate in `RoughCounts`
shows that both their relative cardinality and their reciprocal mass vanish.

The final section gives a concrete summable deletion budget and compares it
with the elementary five-prime reservoir from `SmoothReservoir.lean`.
-/

namespace Erdos285

open _root_.Filter _root_.Finset _root_.Real _root_.Asymptotics
open scoped BigOperators _root_.Topology

noncomputable section

attribute [local instance] Classical.propDecidable

open PrimePowers RoughCounts

/-- The natural-valued version of the main cutoff. -/
def mainCutoffNat (x : ℕ) : ℕ :=
  logPowerCutoff 30 x

lemma mainCutoffNat_eq (x : ℕ) :
    mainCutoffNat x = ⌊proposition6MainCutoff x⌋₊ := by
  rfl

/-! ## Smoothness and exact prime-power parts -/

/-- Smoothness can be tested on the largest exact prime-power part. -/
lemma isSmooth_iff_largestPrimePowerPart_le_floor {z : ℝ} {n : ℕ}
    (hz : 0 ≤ z) (hn : n ≠ 0) :
    UnitFractions.is_smooth z n ↔ largestPrimePowerPart n ≤ ⌊z⌋₊ := by
  constructor
  · intro hs
    by_cases hn2 : 2 ≤ n
    · have hmem := largestPrimePowerPart_mem hn2
      have hspec := (mem_primePowerParts hn).mp hmem
      exact Nat.le_floor (hs _ hspec.1 hspec.2.1)
    · have hempty : primePowerParts n = ∅ :=
        primePowerParts_empty_iff.mpr (Nat.lt_of_not_ge hn2)
      simp [largestPrimePowerPart, hempty]
  · intro hmax q hqpp hqdiv
    have hqexact : ∃ r : ℕ, r ∈ primePowerParts n ∧ q ∣ r := by
      rcases (isPrimePow_nat_iff q).1 hqpp with ⟨p, k, hp, hk, rfl⟩
      let r := p ^ n.factorization p
      have hk' : k ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn).1 hqdiv
      have hfac : n.factorization p ≠ 0 := Nat.ne_zero_of_lt (lt_of_lt_of_le hk hk')
      have hrd : r ∣ n := by
        dsimp [r]
        simpa using Nat.ordProj_dvd n p
      have hcop : Nat.Coprime r (n / r) := by
        dsimp [r]
        exact ((UnitFractions.factorization_eq_iff (n := n) hp hfac).2 rfl).2
      refine ⟨r, (mem_primePowerParts hn).2
        ⟨hp.isPrimePow.pow hfac, hrd, hcop⟩, ?_⟩
      dsimp [r]
      exact pow_dvd_pow p hk'
    obtain ⟨r, hrmem, hqr⟩ := hqexact
    have hrpos : 0 < r := ((mem_primePowerParts hn).1 hrmem).1.pos
    have hqle : q ≤ ⌊z⌋₊ :=
      (Nat.le_of_dvd hrpos hqr).trans
        ((le_largestPrimePowerPart hrmem).trans hmax)
    exact (Nat.cast_le.2 hqle).trans (Nat.floor_le hz)

/-! ## Cardinality of the initial block -/

lemma proposition6MainCutoff_nonneg (x : ℕ) :
    0 ≤ proposition6MainCutoff x := by
  unfold proposition6MainCutoff
  positivity

lemma mainCutoffNat_spec :
    (∀ᶠ x : ℕ in atTop, mainCutoffNat x ≤ x) ∧
      Tendsto mainCutoffNat atTop atTop ∧
      Tendsto
        (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
          Real.log (Real.log (mainCutoffNat x : ℝ)))
        atTop (𝓝 0) := by
  change
    (∀ᶠ x : ℕ in atTop, logPowerCutoff 30 x ≤ x) ∧
      Tendsto (logPowerCutoff 30) atTop atTop ∧
      Tendsto
        (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) -
          Real.log (Real.log (logPowerCutoff 30 x : ℝ)))
        atTop (𝓝 0)
  exact logPowerCutoff_spec 30

/-! ## Reciprocal mass of the initial block -/

lemma reciprocalMass_Ioc_eq_harmonic_sub {a b : ℕ} (hab : a ≤ b) :
    reciprocalMass (Ioc a b) =
      ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) := by
  have hsub : Icc 1 a ⊆ Icc 1 b := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hab⟩
  have hsdiff : Icc 1 b \ Icc 1 a = Ioc a b := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  change (∑ n ∈ Ioc a b, (n : ℝ)⁻¹) = _
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← hsdiff, ← Finset.sum_sdiff hsub]
  ring

lemma reciprocalMass_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    reciprocalMass A ≤ reciprocalMass B := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun n _ _ ↦
    inv_nonneg.mpr (Nat.cast_nonneg n)

lemma reciprocalMass_sdiff {A B : Finset ℕ} (hBA : B ⊆ A) :
    reciprocalMass (A \ B) = reciprocalMass A - reciprocalMass B := by
  unfold reciprocalMass
  rw [← Finset.sum_sdiff hBA]
  ring

lemma ratCast_recSum_eq_reciprocalMass (A : Finset ℕ) :
    ((UnitFractions.rec_sum A : ℚ) : ℝ) = reciprocalMass A := by
  simp [UnitFractions.rec_sum, reciprocalMass, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]

/-! ## A fixed nearby endpoint `alpha` -/

/-- The terminal interval with arbitrary fixed lower ratio. -/
def fullInitialIntervalAt (alpha : ℝ) (x : ℕ) : Finset ℕ :=
  Ioc ⌊alpha * (x : ℝ)⌋₊ x

/-- The source-faithful smooth block with arbitrary fixed lower ratio. -/
def initialBlockAt (alpha : ℝ) (x : ℕ) : Finset ℕ :=
  initialSmoothBlock alpha x (proposition6MainCutoff x)

def initialRoughPartAt (alpha : ℝ) (x : ℕ) : Finset ℕ :=
  roughNumbersIn (⌊alpha * (x : ℝ)⌋₊ + 1) x (mainCutoffNat x)

lemma initialBlockAt_eq_sdiff (alpha : ℝ) (x : ℕ) :
    initialBlockAt alpha x =
      fullInitialIntervalAt alpha x \ initialRoughPartAt alpha x := by
  ext n
  simp only [initialBlockAt, initialSmoothBlock, fullInitialIntervalAt,
    initialRoughPartAt, Finset.mem_filter, Finset.mem_Ioc,
    Finset.mem_sdiff, mem_roughNumbersIn]
  have hcut := proposition6MainCutoff_nonneg x
  by_cases hn : n = 0
  · subst n
    simp
  · rw [isSmooth_iff_largestPrimePowerPart_le_floor hcut hn]
    rw [mainCutoffNat_eq]
    omega

lemma initialRoughPartAt_subset_full (alpha : ℝ) (x : ℕ) :
    initialRoughPartAt alpha x ⊆ fullInitialIntervalAt alpha x := by
  intro n hn
  rw [initialRoughPartAt, mem_roughNumbersIn] at hn
  simp only [fullInitialIntervalAt, Finset.mem_Ioc]
  omega

lemma floorEndpoint_tendsto_atTop {alpha : ℝ} (halpha : 0 < alpha) :
    Tendsto (fun x : ℕ ↦ ⌊alpha * (x : ℝ)⌋₊) atTop atTop := by
  exact tendsto_nat_floor_mul_atTop alpha halpha

lemma fullInitialIntervalAt_reciprocalMass_tendsto (alpha : ℝ)
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) :
    Tendsto (fun x : ℕ ↦ reciprocalMass (fullInitialIntervalAt alpha x))
      atTop (𝓝 (-Real.log alpha)) := by
  let a : ℕ → ℕ := fun x ↦ ⌊alpha * (x : ℝ)⌋₊
  have haTop : Tendsto a atTop atTop := floorEndpoint_tendsto_atTop halpha0
  have herrorX := Real.tendsto_harmonic_sub_log
  have herrorA := Real.tendsto_harmonic_sub_log.comp haTop
  have herror : Tendsto
      (fun x : ℕ ↦
        (((harmonic x : ℚ) : ℝ) - Real.log (x : ℝ)) -
        (((harmonic (a x) : ℚ) : ℝ) - Real.log (a x : ℝ)))
      atTop (𝓝 0) := by
    simpa [a] using herrorX.sub herrorA
  have hratio : Tendsto
      (fun x : ℕ ↦ (a x : ℝ) / (x : ℝ)) atTop (𝓝 alpha) := by
    change Tendsto
      ((fun t : ℝ ↦ ((⌊alpha * t⌋₊ : ℕ) : ℝ) / t) ∘
        (fun x : ℕ ↦ (x : ℝ))) atTop (𝓝 alpha)
    exact (tendsto_nat_floor_mul_div_atTop halpha0.le).comp
      tendsto_natCast_atTop_atTop
  have hlogratio : Tendsto
      (Real.log ∘ (fun x : ℕ ↦ (a x : ℝ) / (x : ℝ)))
      atTop (𝓝 (Real.log alpha)) :=
    (Real.continuousAt_log halpha0.ne').tendsto.comp hratio
  have hlogdiff : Tendsto
      (fun x : ℕ ↦ Real.log (x : ℝ) - Real.log (a x : ℝ))
      atTop (𝓝 (-Real.log alpha)) := by
    have hn := hlogratio.neg
    apply hn.congr'
    filter_upwards [eventually_ge_atTop 1,
      haTop.eventually (eventually_ge_atTop 1)] with x hx hax
    change -Real.log ((a x : ℝ) / (x : ℝ)) = _
    rw [Real.log_div (by positivity) (by positivity)]
    ring
  have htotal := herror.add hlogdiff
  have htotal' : Tendsto
      (fun x : ℕ ↦ ((harmonic x : ℚ) : ℝ) -
        ((harmonic (a x) : ℚ) : ℝ)) atTop (𝓝 (-Real.log alpha)) := by
    convert htotal using 1
    · funext x
      ring
    · simp
  apply htotal'.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hale : a x ≤ x := by
    dsimp [a]
    have hreal : ((⌊alpha * (x : ℝ)⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) :=
      (Nat.floor_le (mul_nonneg halpha0.le (Nat.cast_nonneg x))).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg x) halpha1)
    exact_mod_cast hreal
  symm
  simpa only [a, fullInitialIntervalAt] using
    reciprocalMass_Ioc_eq_harmonic_sub hale

lemma initialRoughPartAt_subset_proportionalRough
    (alpha : ℝ) (x : ℕ) :
    initialRoughPartAt alpha x ⊆
      roughNumbersIn (proportionalLeftEndpoint alpha x) x
        (logPowerCutoff 30 x) := by
  intro n hn
  rw [initialRoughPartAt, mem_roughNumbersIn] at hn
  rw [mem_roughNumbersIn]
  refine ⟨?_, hn.2.1, by simpa [mainCutoffNat] using hn.2.2⟩
  have hceil : proportionalLeftEndpoint alpha x ≤
      ⌊alpha * (x : ℝ)⌋₊ + 1 := by
    simpa [proportionalLeftEndpoint] using
      Nat.ceil_le_floor_add_one (alpha * (x : ℝ))
  exact hceil.trans hn.1

lemma initialRoughPartAt_reciprocalMass_tendsto_zero
    (alpha : ℝ) (halpha : 0 < alpha) :
    Tendsto (fun x : ℕ ↦ reciprocalMass (initialRoughPartAt alpha x))
      atTop (𝓝 0) := by
  have hupper :=
    roughNumbersIn_logPowerCutoff_reciprocalMass_tendsto_zero 30 halpha
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun x ↦ reciprocalMass_nonneg _
  · exact Filter.Eventually.of_forall fun x ↦
      reciprocalMass_mono (initialRoughPartAt_subset_proportionalRough alpha x)
  · exact hupper

/-- Fixed-alpha reciprocal-sum form of the first half of Proposition 6. -/
theorem initialBlockAt_reciprocalMass_tendsto (alpha : ℝ)
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) :
    Tendsto (fun x : ℕ ↦ reciprocalMass (initialBlockAt alpha x))
      atTop (𝓝 (-Real.log alpha)) := by
  have hlim := (fullInitialIntervalAt_reciprocalMass_tendsto alpha halpha0 halpha1).sub
    (initialRoughPartAt_reciprocalMass_tendsto_zero alpha halpha0)
  have hlim' : Tendsto
      (fun x : ℕ ↦ reciprocalMass (fullInitialIntervalAt alpha x) -
        reciprocalMass (initialRoughPartAt alpha x))
      atTop (𝓝 (-Real.log alpha)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards with x
  rw [initialBlockAt_eq_sdiff alpha x,
    reciprocalMass_sdiff (initialRoughPartAt_subset_full alpha x)]

theorem initialBlockAt_recSum_tendsto (alpha : ℝ)
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) :
    Tendsto
      (fun x : ℕ ↦ ((UnitFractions.rec_sum (initialBlockAt alpha x) : ℚ) : ℝ))
      atTop (𝓝 (-Real.log alpha)) := by
  simpa only [ratCast_recSum_eq_reciprocalMass] using
    initialBlockAt_reciprocalMass_tendsto alpha halpha0 halpha1

/-! ## The accumulated Lemma 12 deletion budget -/

lemma sum_Icc_rpow_neg_two_thirds_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(2 : ℝ) / 3)) ≤
      3 * (Q : ℝ) ^ ((1 : ℝ) / 3) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(2 : ℝ) / 3)
  have hanti : AntitoneOn f (Set.Icc 1 (1 + ((Q - 1 : ℕ) : ℝ))) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num :
      (-(2 : ℝ) / 3) ≤ 0)).mono
    intro t ht
    exact ht.1.trans_lt' zero_lt_one
  have hsum := hanti.sum_le_integral
  have htop : (1 : ℝ) + (Q - 1 : ℕ) = Q := by
    exact_mod_cast (show 1 + (Q - 1) = Q by omega)
  have htail : (∑ q ∈ Icc 2 Q, f q) ≤ ∫ t in (1 : ℝ)..Q, f t := by
    rw [← htop]
    calc
      (∑ q ∈ Icc 2 Q, f q) =
          ∑ i ∈ Ico 0 (Q - 1), f (i + 2 : ℕ) := by
        symm
        rw [Finset.sum_Ico_add' (fun q : ℕ ↦ f q) 0 (Q - 1) 2]
        apply Finset.sum_congr
        · ext q
          simp
          omega
        · intro q hq
          rfl
      _ =
          ∑ i ∈ Ico 0 (Q - 1), f (i + 2 : ℕ) := by
        rfl
      _ = ∑ i ∈ Ico 0 (Q - 1), f (1 + (i + 1 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        push_cast
        ring
      _ = ∑ i ∈ range (Q - 1), f (1 + (i + 1 : ℕ)) := by
        rw [Finset.range_eq_Ico]
      _ ≤ ∫ t in (1 : ℝ)..1 + (Q - 1 : ℕ), f t := hsum
  have hint : (∫ t in (1 : ℝ)..Q, f t) =
      3 * ((Q : ℝ) ^ ((1 : ℝ) / 3) - 1) := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3))]
    norm_num [Real.one_rpow]
    ring
  have hone : f 1 = 1 := by simp [f]
  have hdecomp : Icc 1 Q = insert 1 (Icc 2 Q) := by
    ext q
    simp
    omega
  rw [hdecomp, Finset.sum_insert (by simp)]
  have honeRaw : ((1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by norm_num
  rw [honeRaw]
  calc
    1 + ∑ q ∈ Icc 2 Q, f q
        ≤ 1 + ∫ t in (1 : ℝ)..Q, f t := by
          simpa [add_comm] using add_le_add_left htail 1
    _ = 3 * (Q : ℝ) ^ ((1 : ℝ) / 3) - 2 := by rw [hint]; ring
    _ ≤ 3 * (Q : ℝ) ^ ((1 : ℝ) / 3) := by linarith

lemma deletion_rpow_identity {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    x ^ ((2 : ℝ) / 3) * (x / L ^ 30) ^ ((1 : ℝ) / 3) * L ^ 3 =
      x / L ^ 7 := by
  rw [Real.div_rpow hx.le (pow_nonneg hL.le 30)]
  have hxpow : x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  have hLpow : (L ^ 30) ^ ((1 : ℝ) / 3) = L ^ 10 := by
    rw [← Real.rpow_natCast L 30, ← Real.rpow_mul hL.le]
    norm_num
  rw [hLpow]
  field_simp
  nlinarith

lemma div_rpow_two_thirds {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (x / q) ^ ((2 : ℝ) / 3) =
      x ^ ((2 : ℝ) / 3) * q ^ (-(2 : ℝ) / 3) := by
  rw [Real.div_rpow hx hq.le]
  have he : (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) := by ring
  rw [he, Real.rpow_neg hq.le]
  ring

/-- A convenient explicit `x/log(x)^7` budget. -/
def proposition6DeletionBudget (x : ℕ) : ℕ :=
  ⌈1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7⌉₊

/-! ## Capacity of the five-prime reservoir for the deletion budget -/

lemma proposition6ReservoirScale_tendsto_atTop (alpha : ℝ) (halpha : 0 < alpha) :
    Tendsto (fun x : ℕ ↦ proposition6ReservoirScale alpha x) atTop atTop := by
  have hbase : Tendsto (fun x : ℕ ↦ alpha * (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop halpha
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (5 : ℝ)⁻¹)).comp hbase

lemma reservoirScale_log_le_log (alpha : ℝ) (halpha0 : 0 < alpha)
    (halpha1 : alpha ≤ 1) {x : ℕ} (hx : 1 < x) :
    Real.log (proposition6ReservoirScale alpha x) ≤ Real.log (x : ℝ) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have haxpos : 0 < alpha * (x : ℝ) := mul_pos halpha0 hxpos
  rw [proposition6ReservoirScale, Real.log_rpow haxpos,
    Real.log_mul halpha0.ne' hxpos.ne']
  have hloga : Real.log alpha ≤ 0 := Real.log_nonpos halpha0.le halpha1
  have hlogx : 0 ≤ Real.log (x : ℝ) := (Real.log_pos (by exact_mod_cast hx)).le
  norm_num
  linarith

/-- The elementary five-prime reservoir is more than large enough for twice
the complete Lemma 12 deletion budget. -/
theorem eventually_two_budget_le_smoothReservoir (alpha : ℝ)
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) :
    ∀ᶠ x : ℕ in atTop,
      2 * proposition6DeletionBudget x ≤
        (smoothReservoir (proposition6ReservoirScale alpha x)).card := by
  let C : ℝ := 120 * 200 ^ 5
  have hC : 0 < C := by dsimp [C]; positivity
  have hyTop := proposition6ReservoirScale_tendsto_atTop alpha halpha0
  have hreservoir := hyTop.eventually eventually_smoothReservoir_card_lower
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    tendsto_log_coe_at_top
  have hscaled : Tendsto
      (fun x : ℕ ↦ alpha * (x : ℝ) / Real.log (x : ℝ) ^ 5)
      atTop atTop := by
    have ht :=
      (UnitFractions.tendsto_mul_add_div_pow_log_at_top alpha 0 5 halpha0).comp
        tendsto_natCast_atTop_atTop
    apply ht.congr'
    exact Filter.Eventually.of_forall fun x ↦ by simp
  filter_upwards [hreservoir, eventually_ge_atTop 3,
    hlogTop.eventually (eventually_ge_atTop (max 1 (4000 * C / alpha))),
    hscaled.eventually (eventually_ge_atTop (4 * C)),
    hyTop.eventually (eventually_gt_atTop 1)]
      with x hreservoir hx hlogLarge hscaledLarge hy1
  let y := proposition6ReservoirScale alpha x
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hypos : 0 < y := by
    exact Real.rpow_pos_of_pos (mul_pos halpha0 hxpos) _
  have hlogy : 0 < Real.log y := by
    exact Real.log_pos hy1
  have hlogyx : Real.log y ≤ Real.log (x : ℝ) :=
    reservoirScale_log_le_log alpha halpha0 halpha1 (by omega)
  have hy5 : y ^ 5 = alpha * (x : ℝ) :=
    proposition6ReservoirScale_pow_five halpha0.le
  have hreservoirEq : (y / (200 * Real.log y)) ^ 5 / 120 =
      alpha * (x : ℝ) / (C * Real.log y ^ 5) := by
    dsimp [C]
    rw [div_pow, hy5]
    ring
  have hdenlog : C * Real.log y ^ 5 ≤ C * Real.log (x : ℝ) ^ 5 := by
    gcongr
  have hlower : alpha * (x : ℝ) /
      (C * Real.log (x : ℝ) ^ 5) ≤
      ((smoothReservoir y).card : ℝ) := by
    calc
      alpha * (x : ℝ) / (C * Real.log (x : ℝ) ^ 5) ≤
          alpha * (x : ℝ) / (C * Real.log y ^ 5) := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg halpha0.le hxpos.le)
              (mul_pos hC (pow_pos hlogy _)) hdenlog
      _ = (y / (200 * Real.log y)) ^ 5 / 120 := hreservoirEq.symm
      _ ≤ ((smoothReservoir y).card : ℝ) := hreservoir
  have hlogsq : 4000 * C ≤ alpha * Real.log (x : ℝ) ^ 2 := by
    have h1 : 1 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hlogLarge
    have hthreshold : 4000 * C / alpha ≤ Real.log (x : ℝ) :=
      (le_max_right _ _).trans hlogLarge
    have := mul_le_mul_of_nonneg_left hthreshold halpha0.le
    field_simp at this
    nlinarith
  have hmain : 2 * (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7) ≤
      alpha * (x : ℝ) / (2 * C * Real.log (x : ℝ) ^ 5) := by
    have hcore : 2000 * (2 * C * Real.log (x : ℝ) ^ 5) ≤
        alpha * Real.log (x : ℝ) ^ 7 := by
      calc
        2000 * (2 * C * Real.log (x : ℝ) ^ 5) =
            (4000 * C) * Real.log (x : ℝ) ^ 5 := by ring
        _ ≤ (alpha * Real.log (x : ℝ) ^ 2) *
            Real.log (x : ℝ) ^ 5 := by gcongr
        _ = alpha * Real.log (x : ℝ) ^ 7 := by ring
    rw [show 2 * (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7) =
      2000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 by ring]
    apply (div_le_div_iff₀ (pow_pos hlogx 7)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hC) (pow_pos hlogx 5))).2
    have := mul_le_mul_of_nonneg_left hcore hxpos.le
    ring_nf at this ⊢
    exact this
  have htwo : (2 : ℝ) ≤
      alpha * (x : ℝ) / (2 * C * Real.log (x : ℝ) ^ 5) := by
    have hcross : 4 * C * Real.log (x : ℝ) ^ 5 ≤ alpha * (x : ℝ) := by
      exact (le_div_iff₀ (pow_pos hlogx 5)).1 hscaledLarge
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hC) (pow_pos hlogx 5))).2
    nlinarith
  have hbudgetCast : (proposition6DeletionBudget x : ℝ) <
      1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have htarget : (2 * proposition6DeletionBudget x : ℕ) ≤
      (smoothReservoir y).card := by
    have hcast : ((2 * proposition6DeletionBudget x : ℕ) : ℝ) ≤
        ((smoothReservoir y).card : ℝ) := by
      calc
      ((2 * proposition6DeletionBudget x : ℕ) : ℝ) ≤
          2 * (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1) := by
            push_cast
            exact (mul_lt_mul_of_pos_left hbudgetCast (by norm_num)).le
      _ ≤ alpha * (x : ℝ) / (C * Real.log (x : ℝ) ^ 5) := by
        calc
          2 * (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1) =
              2 * (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7) + 2 := by ring
          _ ≤ alpha * (x : ℝ) / (2 * C * Real.log (x : ℝ) ^ 5) +
              alpha * (x : ℝ) / (2 * C * Real.log (x : ℝ) ^ 5) :=
                add_le_add hmain htwo
          _ = alpha * (x : ℝ) / (C * Real.log (x : ℝ) ^ 5) := by ring
      _ ≤ ((smoothReservoir y).card : ℝ) := hlower
    exact_mod_cast hcast
  exact htarget

/-! ## Residual margins -/

def proposition6BudgetRatio (alpha : ℝ) (x : ℕ) : ℝ :=
  (proposition6DeletionBudget x : ℝ) / (alpha * (x : ℝ))

lemma proposition6BudgetRatio_tendsto_zero (alpha : ℝ) (halpha : 0 < alpha) :
    Tendsto (proposition6BudgetRatio alpha) atTop (𝓝 0) := by
  have hlogPowTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ) ^ 7) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp tendsto_log_coe_at_top
  have hlogInv : Tendsto (fun x : ℕ ↦ (Real.log (x : ℝ) ^ 7)⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlogPowTop
  have hxInv : Tendsto (fun x : ℕ ↦ ((x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto
      (fun x : ℕ ↦ (1000 / alpha) * (Real.log (x : ℝ) ^ 7)⁻¹ +
        alpha⁻¹ * ((x : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (hlogInv.const_mul (1000 / alpha)).add (hxInv.const_mul alpha⁻¹)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg halpha.le (Nat.cast_nonneg x))
  · filter_upwards [eventually_ge_atTop 3] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hlogpos : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hceil : (proposition6DeletionBudget x : ℝ) ≤
        1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    dsimp [proposition6BudgetRatio]
    calc
      (proposition6DeletionBudget x : ℝ) / (alpha * (x : ℝ)) ≤
          (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1) /
            (alpha * (x : ℝ)) := by
              exact div_le_div_of_nonneg_right hceil (mul_nonneg halpha.le hxpos.le)
      _ = (1000 / alpha) * (Real.log (x : ℝ) ^ 7)⁻¹ +
          alpha⁻¹ * ((x : ℝ))⁻¹ := by field_simp
  · exact hupper

end

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/UpperAssembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: Martin's upper-bound assembly

This file contains only the high-level bookkeeping in Proposition 4 of
Greg Martin's *Denser Egyptian fractions*.  The two difficult arithmetic
inputs are represented by explicit finite sets:

* `large` is the set supplied by the approximate-representation result
  (Proposition 6 in Martin's paper), and
* `correction` is the small-denominator set supplied by the exact-correction
  result (Proposition 7).

The theorem `propositionFour_upperAssembly` proves, rather than assumes, that
their union is disjoint, has the requested cardinality, has the exact
reciprocal sum, avoids zero, and has all denominators at most the chosen
cutoff.  `propositionFour_upperAssembly_eventually` is the filter-level form
used by an asymptotic proof.  The final two lemmas turn the quantitative
choice of the cutoff into convergence of its ratio to the number of terms.
-/

namespace Erdos285

/-- The upper bound `2 y⁴` for the denominators in Proposition 7. -/
def correctionCutoff (y : ℕ) : ℕ :=
  2 * y ^ 4

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition4.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Martin's Proposition 4 for Erdős Problem 285

This file fixes the asymptotic parameters in the final upper-bound assembly.
The arithmetic constructions are supplied by Propositions 6 and 7 in the
companion files; the lemmas here prove that their correction has negligible
cardinality, that the two denominator ranges are separated, and that the
integer rounding does not change the limiting constant.
-/

namespace Erdos285.Proposition4

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-- The integer fifth-root scale used for the exact correction. -/
def fifthRootFloor (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊

@[simp] lemma fifthRootFloor_eq_approximationCorrectionScale (x : ℕ) :
    fifthRootFloor x = approximationCorrectionScale x := rfl

/-- The lower endpoint `e⁻¹ x / 2` of Martin's large-denominator block. -/
def largeLowerCutoff (x : ℕ) : ℕ :=
  ⌊Real.exp (-1) * (x : ℝ) / 2⌋₊

/-- A fixed threshold after which `2 y⁴` lies below `e⁻¹ y⁵/2`. -/
def separationThreshold : ℕ :=
  max 2 ⌈6 * Real.exp 1⌉₊

lemma fifthRootFloor_cast_le (x : ℕ) :
    (fifthRootFloor x : ℝ) ≤ (x : ℝ) ^ ((5 : ℝ)⁻¹) := by
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _)

lemma fifthRootFloor_pow_five_le (x : ℕ) :
    fifthRootFloor x ^ 5 ≤ x := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (fifthRootFloor x))
    (fifthRootFloor_cast_le x) 5
  have hp : ((x : ℝ) ^ ((5 : ℝ)⁻¹) : ℝ) ^ 5 = x := by
    convert Real.rpow_inv_natCast_pow (Nat.cast_nonneg x)
      (by norm_num : (5 : ℕ) ≠ 0) using 1
    all_goals norm_num
  rw [hp] at h
  exact_mod_cast h

lemma le_fifthRootFloor_of_pow_five_le {q x : ℕ} (hqx : q ^ 5 ≤ x) :
    q ≤ fifthRootFloor x := by
  rw [fifthRootFloor, Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg x) _)]
  apply le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0)
    (Real.rpow_nonneg (Nat.cast_nonneg x) _)
  have hqxR : (q : ℝ) ^ 5 ≤ (x : ℝ) := by exact_mod_cast hqx
  calc
    (q : ℝ) ^ 5 ≤ (x : ℝ) := hqxR
    _ = ((x : ℝ) ^ ((5 : ℝ)⁻¹)) ^ 5 := by
      symm
      convert Real.rpow_inv_natCast_pow (Nat.cast_nonneg x)
        (by norm_num : (5 : ℕ) ≠ 0) using 1
      all_goals norm_num

lemma approximationCertificate_residual_den_eq
    {r : ℚ} {x R : ℕ} (C : ApproximationCertificate r x R) :
    C.residual.den = C.denominator := by
  have hb : (0 : ℤ) < C.denominator := by exact_mod_cast C.denominator_pos
  have hcoprime : Nat.Coprime
      ((C.numerator : ℤ).natAbs) ((C.denominator : ℤ).natAbs) := by
    simpa using C.reduced
  have hden := Rat.den_div_eq_of_coprime hb hcoprime
  change (((C.numerator : ℚ) / C.denominator).den : ℤ) =
    (C.denominator : ℤ) at hden
  exact_mod_cast hden

lemma approximationCertificate_residual_largestPart_le
    {r : ℚ} {x R : ℕ} (C : ApproximationCertificate r x R) :
    PrimePowers.largestPrimePowerPart C.residual.den ≤ fifthRootFloor x := by
  rw [approximationCertificate_residual_den_eq C,
    PrimePowers.largestPrimePowerPart_le_iff]
  intro q hq
  have hqdata := (PrimePowers.mem_primePowerParts C.denominator_pos.ne').mp hq
  exact le_fifthRootFloor_of_pow_five_le
    (C.denominator_primePower_bound q hqdata.1 hqdata.2.1)

lemma approximationCertificate_residual_lt_one
    {r : ℚ} {x R : ℕ} (C : ApproximationCertificate r x R) :
    C.residual < 1 := by
  have hcast : (C.residual : ℝ) =
      (C.numerator : ℝ) / C.denominator := by
    simp [ApproximationCertificate.residual]
  have hu := C.residual_upper
  rw [← hcast] at hu
  exact_mod_cast hu

/-! ## Fifth-root asymptotics for an arbitrary asymptotically optimal cutoff -/

lemma natCast_cutoff_tendsto_atTop
    {x : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hx : Tendsto (fun t : ℕ ↦ (x t : ℝ) / (t : ℝ)) atTop (nhds C)) :
    Tendsto (fun t : ℕ ↦ (x t : ℝ)) atTop atTop := by
  have hprod : Tendsto
      (fun t : ℕ ↦ (t : ℝ) * ((x t : ℝ) / (t : ℝ)))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_pos hC hx
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
  have htR : (t : ℝ) ≠ 0 := by positivity
  field_simp

lemma fifthRootFloor_tendsto_atTop
    {x : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hx : Tendsto (fun t : ℕ ↦ (x t : ℝ) / (t : ℝ)) atTop (nhds C)) :
    Tendsto (fun t ↦ fifthRootFloor (x t)) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (5 : ℝ)⁻¹)).comp
  exact natCast_cutoff_tendsto_atTop hC hx

/-! ## Separation of the main and correction denominator ranges -/

lemma correctionCutoff_le_of_two_le {x y : ℕ} (hy : 2 ≤ y)
    (hy5 : y ^ 5 ≤ x) : correctionCutoff y ≤ x := by
  apply le_trans ?_ hy5
  rw [correctionCutoff]
  calc
    2 * y ^ 4 ≤ y * y ^ 4 := Nat.mul_le_mul_right (y ^ 4) hy
    _ = y ^ 5 := by ring

lemma correctionCutoff_lt_largeLowerCutoff {x y : ℕ}
    (hy : separationThreshold ≤ y) (hy5 : y ^ 5 ≤ x) :
    correctionCutoff y < largeLowerCutoff x := by
  have hy2 : 2 ≤ y := (le_max_left 2 ⌈6 * Real.exp 1⌉₊).trans hy
  have hyceil : ⌈6 * Real.exp 1⌉₊ ≤ y :=
    (le_max_right 2 ⌈6 * Real.exp 1⌉₊).trans hy
  have hscale : 6 * Real.exp 1 ≤ (y : ℝ) :=
    (Nat.le_ceil (6 * Real.exp 1)).trans (by exact_mod_cast hyceil)
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hmul : (6 : ℝ) ≤ Real.exp (-1) * y := by
    have := mul_le_mul_of_nonneg_left hscale (Real.exp_pos (-1)).le
    have heq : Real.exp (-1) * (6 * Real.exp 1) = (6 : ℝ) := by
      calc
        Real.exp (-1) * (6 * Real.exp 1) = 6 * (Real.exp (-1) * Real.exp 1) := by ring
        _ = 6 := by rw [hexp]; ring
    rw [heq] at this
    exact this
  have hy4pos : (1 : ℝ) ≤ (y : ℝ) ^ 4 := by
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hy1 4]
  have hcore : 3 * (y : ℝ) ^ 4 ≤
      Real.exp (-1) * (y : ℝ) ^ 5 / 2 := by
    have hmul' := mul_le_mul_of_nonneg_left hmul
      (show 0 ≤ (y : ℝ) ^ 4 / 2 by positivity)
    calc
      3 * (y : ℝ) ^ 4 = ((y : ℝ) ^ 4 / 2) * 6 := by ring
      _ ≤ ((y : ℝ) ^ 4 / 2) * (Real.exp (-1) * y) := hmul'
      _ = Real.exp (-1) * (y : ℝ) ^ 5 / 2 := by ring
  have hy5R : (y : ℝ) ^ 5 ≤ (x : ℝ) := by exact_mod_cast hy5
  have hreal : ((correctionCutoff y + 1 : ℕ) : ℝ) ≤
      Real.exp (-1) * (x : ℝ) / 2 := by
    rw [correctionCutoff]
    push_cast
    calc
      2 * (y : ℝ) ^ 4 + 1 ≤ 3 * (y : ℝ) ^ 4 := by linarith
      _ ≤ Real.exp (-1) * (y : ℝ) ^ 5 / 2 := hcore
      _ ≤ Real.exp (-1) * (x : ℝ) / 2 := by
        gcongr
  have hfloor : correctionCutoff y + 1 ≤ largeLowerCutoff x := by
    rw [largeLowerCutoff, Nat.le_floor_iff (by positivity)]
    exact hreal
  omega

/-- Flooring the fifth root costs less than one.  A deliberately coarse sixth
power absorbs that rounding once the root is at least `32`. -/
lemma cutoff_lt_sixth_power_fifthRoot {x : ℕ} (hy : 32 ≤ fifthRootFloor x) :
    x < fifthRootFloor x ^ 6 := by
  let y := fifthRootFloor x
  have hroot : (x : ℝ) ^ ((5 : ℝ)⁻¹) < (y + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [y, fifthRootFloor]
    exact Nat.lt_floor_add_one ((x : ℝ) ^ ((5 : ℝ)⁻¹))
  have hpowR := pow_lt_pow_left₀ hroot
    (Real.rpow_nonneg (Nat.cast_nonneg x) _) (by norm_num : (5 : ℕ) ≠ 0)
  have hrootPow : ((x : ℝ) ^ ((5 : ℝ)⁻¹)) ^ 5 = (x : ℝ) := by
    convert Real.rpow_inv_natCast_pow (Nat.cast_nonneg x)
      (by norm_num : (5 : ℕ) ≠ 0) using 1
    all_goals norm_num
  rw [hrootPow] at hpowR
  have hxSuccPow : x < (y + 1) ^ 5 := by exact_mod_cast hpowR
  have hsucc : y + 1 ≤ 2 * y := by dsimp [y] at hy ⊢; omega
  have hsuccPow : (y + 1) ^ 5 ≤ (2 * y) ^ 5 :=
    pow_le_pow_left₀ (Nat.zero_le _) hsucc 5
  have h32 : 32 * y ^ 5 ≤ y * y ^ 5 :=
    Nat.mul_le_mul_right (y ^ 5) (by simpa [y] using hy)
  calc
    x < (y + 1) ^ 5 := hxSuccPow
    _ ≤ (2 * y) ^ 5 := hsuccPow
    _ = 32 * y ^ 5 := by ring
    _ ≤ y * y ^ 5 := h32
    _ = y ^ 6 := by ring

lemma log_cutoff_lt_six_mul_log_fifthRoot {x : ℕ}
    (hy : 32 ≤ fifthRootFloor x) :
    Real.log (x : ℝ) < 6 * Real.log (fifthRootFloor x : ℝ) := by
  have hxy := cutoff_lt_sixth_power_fifthRoot hy
  have hxpos : (0 : ℝ) < x := by
    have hy5 := fifthRootFloor_pow_five_le x
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < fifthRootFloor x ^ 5) hy5)
  have hypowpos : (0 : ℝ) < fifthRootFloor x ^ 6 := by positivity
  have hlog := Real.strictMonoOn_log hxpos hypowpos (by exact_mod_cast hxy)
  simpa [Real.log_pow] using hlog

lemma one_sixth_mul_inv_log_fifthRoot_lt_inv_log_cutoff {x : ℕ}
    (hy : 32 ≤ fifthRootFloor x) :
    (1 / 6 : ℝ) * (Real.log (fifthRootFloor x : ℝ))⁻¹ <
      (Real.log (x : ℝ))⁻¹ := by
  have hyone : (1 : ℝ) < fifthRootFloor x := by exact_mod_cast (show 1 < fifthRootFloor x by omega)
  have hylog : 0 < Real.log (fifthRootFloor x : ℝ) := Real.log_pos hyone
  have hxone : (1 : ℝ) < x := by
    have hy5 := fifthRootFloor_pow_five_le x
    have : 1 < fifthRootFloor x ^ 5 :=
      one_lt_pow₀ (show 1 < fifthRootFloor x by omega) (by norm_num)
    exact_mod_cast this.trans_le hy5
  have hxlog : 0 < Real.log (x : ℝ) := Real.log_pos hxone
  have hlog := log_cutoff_lt_six_mul_log_fifthRoot hy
  have hinv := one_div_lt_one_div_of_lt hxlog hlog
  calc
    (1 / 6 : ℝ) * (Real.log (fifthRootFloor x : ℝ))⁻¹ =
        1 / (6 * Real.log (fifthRootFloor x : ℝ)) := by field_simp
    _ < 1 / Real.log (x : ℝ) := hinv
    _ = (Real.log (x : ℝ))⁻¹ := one_div _

lemma eventually_cutoffs_separated
    {x : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hx : Tendsto (fun t : ℕ ↦ (x t : ℝ) / (t : ℝ)) atTop (nhds C)) :
    ∀ᶠ t in atTop,
      correctionCutoff (fifthRootFloor (x t)) < largeLowerCutoff (x t) := by
  have hyTop := fifthRootFloor_tendsto_atTop hC hx
  filter_upwards [hyTop.eventually_ge_atTop separationThreshold] with t ht
  exact correctionCutoff_lt_largeLowerCutoff ht
    (fifthRootFloor_pow_five_le (x t))

lemma eventually_correctionCutoff_le
    {x : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hx : Tendsto (fun t : ℕ ↦ (x t : ℝ) / (t : ℝ)) atTop (nhds C)) :
    ∀ᶠ t in atTop, correctionCutoff (fifthRootFloor (x t)) ≤ x t := by
  have hyTop := fifthRootFloor_tendsto_atTop hC hx
  filter_upwards [hyTop.eventually_ge_atTop 2] with t ht
  exact correctionCutoff_le_of_two_le ht (fifthRootFloor_pow_five_le (x t))

/-! ## The concrete moving parameters -/

lemma identity_cutoff_ratio_tendsto :
    Tendsto (fun x : ℕ ↦ (x : ℝ) / (x : ℝ)) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  field_simp

/-! ## Conversion of Propositions 6 and 7 into the assembly input -/

end

end Erdos285.Proposition4

end

/-! ### Upstream module `ErdosProblems/Erdos285/MovingBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Moving-parameter estimates for Martin's Proposition 6

The final construction takes the lower endpoint
`exp (-1) + 1 / sqrt (log x)`, rather than a fixed endpoint.  Consequently
the initial residual tends to zero and the fixed-parameter margin theorem in
`Proposition6Asymptotic` does not apply directly.  This file proves the
quantitative moving estimates used by the final Proposition 6 invocation.
-/

namespace Erdos285

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The elimination budget -/

/-- The actual recursion budget, summed over every possible measure up to the
main cutoff, is eventually covered by the explicit deletion budget. -/
theorem eventually_totalEliminationBudget_mainCutoff_le :
    ∀ᶠ x : ℕ in atTop,
      totalEliminationBudget x (mainCutoffNat x) ≤ proposition6DeletionBudget x := by
  have hQtop : Tendsto mainCutoffNat atTop atTop := mainCutoffNat_spec.2.1
  have hlogtop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    tendsto_log_coe_at_top
  filter_upwards [eventually_ge_atTop 3,
    hQtop.eventually (eventually_ge_atTop 1),
    hlogtop.eventually (eventually_ge_atTop 1)] with x hx hQ hlog
  have hx1 : 1 ≤ x := by omega
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hlog0 : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hQcut : (mainCutoffNat x : ℝ) ≤
      (x : ℝ) / Real.log (x : ℝ) ^ 30 := by
    rw [← show proposition6MainCutoff x =
      (x : ℝ) / Real.log (x : ℝ) ^ 30 by rfl, mainCutoffNat_eq]
    exact Nat.floor_le (proposition6MainCutoff_nonneg x)
  have hsum : (totalEliminationBudget x (mainCutoffNat x) : ℝ) ≤
      600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
    rw [totalEliminationBudget, Nat.cast_sum]
    calc
      ∑ q ∈ range (mainCutoffNat x + 1),
          (Erdos285.Lemma12.martinBlockBound x q : ℝ) ≤
          ∑ q ∈ range (mainCutoffNat x + 1),
            200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) *
              Real.log (x : ℝ) ^ 3 := by
        apply Finset.sum_le_sum
        intro q hq
        exact Erdos285.Lemma12.martinBlockBound_cast_le hx1
      _ = ∑ q ∈ Icc 1 (mainCutoffNat x),
            200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) *
              Real.log (x : ℝ) ^ 3 := by
        rw [show range (mainCutoffNat x + 1) = insert 0 (Icc 1 (mainCutoffNat x)) by
          ext q
          simp
          omega]
        simp
      _ = 200 * (x : ℝ) ^ ((2 : ℝ) / 3) *
            Real.log (x : ℝ) ^ 3 *
              (∑ q ∈ Icc 1 (mainCutoffNat x),
                (q : ℝ) ^ (-(2 : ℝ) / 3)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        have hqpos : (0 : ℝ) < q := by
          have : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one this)
        rw [div_rpow_two_thirds hx0 hqpos]
        ring
      _ ≤ 200 * (x : ℝ) ^ ((2 : ℝ) / 3) *
            Real.log (x : ℝ) ^ 3 *
              (3 * (mainCutoffNat x : ℝ) ^ ((1 : ℝ) / 3)) := by
        gcongr
        exact sum_Icc_rpow_neg_two_thirds_le _ hQ
      _ ≤ 200 * (x : ℝ) ^ ((2 : ℝ) / 3) *
            Real.log (x : ℝ) ^ 3 *
              (3 * ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^
                ((1 : ℝ) / 3)) := by
        gcongr
      _ = 600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
        calc
          200 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) ^ 3 *
                (3 * ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^
                  ((1 : ℝ) / 3)) =
              600 * ((x : ℝ) ^ ((2 : ℝ) / 3) *
                ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^ ((1 : ℝ) / 3) *
                Real.log (x : ℝ) ^ 3) := by ring
          _ = 600 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) := by
            rw [deletion_rpow_identity (by positivity) hlog0]
          _ = 600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by ring
  have htarget : (totalEliminationBudget x (mainCutoffNat x) : ℝ) ≤
      1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
    calc
      (totalEliminationBudget x (mainCutoffNat x) : ℝ) ≤
          600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := hsum
      _ ≤ 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
        have hr : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ 7 := by positivity
        calc
          600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 =
              600 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) := by ring
          _ ≤ 1000 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) :=
            mul_le_mul_of_nonneg_right (by norm_num) hr
          _ = 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by ring
  have hceil : 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 ≤
      (proposition6DeletionBudget x : ℝ) := Nat.le_ceil _
  exact_mod_cast htarget.trans hceil

/-! ## Moving terminal intervals -/

/-! ## Quantitative positive lower margin -/

/-! ## The moving errors are smaller than the positive margin -/

/-! ## Final bundled form -/

end

end Erdos285

end

/-! ### Upstream module `ErdosProblems/Erdos285/LastCrossing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: exact-cardinality scale selection

This file isolates the ``last scale below the requested cardinality'' argument.
No monotonicity of the source count is assumed.  The only local input is an
upper bound for a positive one-step jump.  This is useful for converting a
density theorem for a finite source block into an exact-cardinality theorem.

The final section also records the slowly varying surplus parameter used in
the alternative variable-endpoint implementation of Proposition 4.
-/

namespace Erdos285.LastCrossing

noncomputable section

/-! ## The last admissible scale -/

/-! ## Asymptotic inversion -/

/-! A canonical cap when no explicit quantitative cap is convenient. -/

/-! ## A slowly varying surplus parameter -/

/-! ## One-step control for the logarithmic smoothness cutoff -/

/-- The real scale before rounding in `mainCutoffNat`. -/
def mainCutoffScale (x : ℕ) : ℝ :=
  (x : ℝ) / Real.log (x : ℝ) ^ 30

@[simp] lemma mainCutoffNat_eq_floor_scale (x : ℕ) :
    mainCutoffNat x = ⌊mainCutoffScale x⌋₊ := rfl

end

end Erdos285.LastCrossing

end

/-! ### Upstream module `ErdosProblems/Erdos285/ScoreCrossing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: the concrete last-crossing score

This file instantiates the nonmonotone inversion theorem from
`LastCrossing.lean` with the moving smooth block and exact-correction score
defined in `Proposition4.lean`.
-/

namespace Erdos285.ScoreCrossing

noncomputable section

/-! ## Motion of the lower endpoint -/

/-! ## One-step change of the smooth block -/

/-! ## The concrete score jump -/

/-! ## The unconditional selected scale -/

end

end Erdos285.ScoreCrossing

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition6Final.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős 285: unconditional final form of Martin's Proposition 6

This module joins the three independently verified parts of the construction:

* `ScoreCrossing` chooses the last scale whose full smooth-block score fits the
  requested number of terms and bounds its exact deficit by one deletion
  budget;
* `Proposition6` performs the concrete Lemma 12 descent and the exact finite
  padding/cardinality bookkeeping;
* `MovingBounds` proves the residual, deletion-budget, and five-prime-reservoir
  estimates at the moving lower endpoint.

The theorem below has no Martin-content hypotheses: it supplies the eventual
stream of finite approximation certificates used directly by Proposition 4.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos305/SmoothInterval.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exact representations of smooth rational targets

This file exposes the target-generic content of the already formalized
Erdős--285 approximation-and-correction construction.  The fixed lower
endpoint `149 / 200` leaves a uniform positive residual for every target in
`[1/3,1)`.  Martin's prime-power descent makes that residual fifth-root
smooth, and Proposition 7 represents it exactly below the ambient cutoff.
-/

open _root_.Filter _root_.Finset _root_.Real
namespace SmoothInterval

noncomputable section

private def alpha : ℝ := 149 / 200

private lemma alpha_pos : 0 < alpha := by
  norm_num [alpha]

private lemma alpha_le_one : alpha ≤ 1 := by
  norm_num [alpha]

private lemma alpha_lt_three_fourths : alpha < (3 : ℝ) / 4 := by
  norm_num [alpha]

private lemma exp_neg_third_lt_alpha :
    Real.exp (-((1 : ℝ) / 3)) < alpha := by
  have he : (27 : ℝ) / 20 < Real.exp ((1 : ℝ) / 3) := by
    have h := Real.exp_bound (x := (1 : ℝ) / 3) (n := 3)
      (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, abs_sub_le_iff] at h ⊢
    linarith
  rw [Real.exp_neg, div_eq_mul_inv]
  have hi := one_div_lt_one_div_of_lt
    (by norm_num : (0 : ℝ) < 27 / 20) he
  norm_num [alpha] at hi ⊢
  exact hi.trans (by norm_num)

private lemma quarter_lt_neg_log_alpha :
    (1 / 4 : ℝ) < -Real.log alpha := by
  rw [lt_neg, Real.log_lt_iff_lt_exp alpha_pos]
  have h := Real.add_one_lt_exp (x := -(1 : ℝ) / 4) (by norm_num)
  norm_num [alpha] at h ⊢
  linarith

private lemma neg_log_alpha_lt_three_tenths :
    -Real.log alpha < (3 / 10 : ℝ) := by
  rw [neg_lt, Real.lt_log_iff_exp_lt alpha_pos]
  have he : (1349 : ℝ) / 1000 < Real.exp ((3 : ℝ) / 10) := by
    have h := Real.exp_bound (x := (3 : ℝ) / 10) (n := 4)
      (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, abs_sub_le_iff] at h ⊢
    linarith
  rw [Real.exp_neg, div_eq_mul_inv]
  have hi := one_div_lt_one_div_of_lt
    (by norm_num : (0 : ℝ) < 1349 / 1000) he
  norm_num [alpha] at hi ⊢
  exact hi.trans (by norm_num)

/-- The concrete Lemma 12 removal descent is uniform in the target rational,
provided the target denominator is smooth at the main cutoff. -/
theorem eventually_concreteRemovalDescent :
    ∀ᶠ x : ℕ in atTop, ∀ (r : ℚ) (a : ℝ),
      UnitFractions.is_smooth (Erdos285.proposition6MainCutoff x) r.den →
      0 ≤ a → a < (3 : ℝ) / 4 →
      Nonempty (Erdos285.RemovalDescentOutcome
        (Erdos285.initialSmoothBlock a x (Erdos285.proposition6MainCutoff x)) x
        (Erdos285.approximationCorrectionScale x)
        (Erdos285.initialResidualApproximationState r a x
          (Erdos285.proposition6MainCutoff x))) := by
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Erdos285.eventually_lemma12StepData_threeFourths,
    eventually_ge_atTop 1, hlogTop.eventually_ge_atTop 1]
      with x hstepData hx hlog
  intro r a hr ha haXi
  let z := Erdos285.proposition6MainCutoff x
  let y := Erdos285.approximationCorrectionScale x
  let Q := ⌊z⌋₊
  let start := Erdos285.initialResidualApproximationState r a x z
  have hz : 0 ≤ z := by
    dsimp [z, Erdos285.proposition6MainCutoff]
    positivity
  have hbound : start.primePowerMeasure ≤ Q := by
    exact Erdos285.initialResidualApproximationState_measure_le_floor hr
  have hQz : (Q : ℝ) ≤ z := Nat.floor_le hz
  have hxi : (⌊a * (x : ℝ)⌋₊ : ℝ) < ((3 : ℝ) / 4) * x := by
    have hfloor : (⌊a * (x : ℝ)⌋₊ : ℝ) ≤ a * x :=
      Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg x))
    have hxR : (0 : ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
    exact hfloor.trans_lt (mul_lt_mul_of_pos_right haXi hxR)
  have hdata : ∀ s : Erdos285.ResidualApproximationState r, s.Coherent →
      Erdos285.AvailableBelow (Erdos285.initialSmoothBlock a x z) s →
      s.primePowerMeasure ≤ Q → y < s.primePowerMeasure →
      Erdos285.Lemma12StepData ((3 : ℝ) / 4) x s := by
    intro s _ _ hsQ hys
    apply hstepData s
    constructor
    · have hrootLt : (x : ℝ) ^ ((5 : ℝ)⁻¹) <
          ((⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 : ℕ) : ℝ) := by
        simpa using Nat.lt_floor_add_one ((x : ℝ) ^ ((5 : ℝ)⁻¹))
      have hsucc : ⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 ≤
          s.primePowerMeasure := by
        change y + 1 ≤ s.primePowerMeasure
        omega
      have hsuccR : ((⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 : ℕ) : ℝ) ≤
          (s.primePowerMeasure : ℝ) := by exact_mod_cast hsucc
      simpa only [show ((5 : ℝ)⁻¹) = (1 : ℝ) / 5 by norm_num] using
        hrootLt.le.trans hsuccR
    · have hqQ : (s.primePowerMeasure : ℝ) ≤ Q := by exact_mod_cast hsQ
      calc
        (s.primePowerMeasure : ℝ) ≤ z := hqQ.trans hQz
        _ = (x : ℝ) * Real.log x ^ (-30 : ℝ) := by
          dsimp [z, Erdos285.proposition6MainCutoff]
          rw [show (-30 : ℝ) = -(30 : ℝ) by norm_num,
            Real.rpow_neg (zero_lt_one.trans_le hlog).le,
            show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          ring
  exact ⟨Erdos285.lemma12RemovalDescent a ((3 : ℝ) / 4) z
    (Erdos285.initialSmoothBlock a x z) x y Q start rfl
    (by exact Finset.Subset.rfl)
    (by intro n hn _; exact hn) hbound hQz hxi hdata⟩

/-- Uniform approximation certificates for every smooth target in
`[1/3,1)`.  The requested cardinality is the cardinality of the full initial
block; the five-prime reservoir replaces every term removed by the descent. -/
theorem eventually_approximationCertificate :
    ∀ᶠ x : ℕ in atTop, ∀ r : ℚ,
      (1 / 3 : ℝ) ≤ (r : ℝ) → (r : ℝ) < 1 →
      UnitFractions.is_smooth (Erdos285.proposition6MainCutoff x) r.den →
      Nonempty (Erdos285.ApproximationCertificate r x
        (Erdos285.initialBlockAt alpha x).card) := by
  have hrec := Erdos285.initialBlockAt_recSum_tendsto alpha alpha_pos alpha_le_one
  have hrecBounds : ∀ᶠ x : ℕ in atTop,
      (1 / 4 : ℝ) <
          (UnitFractions.rec_sum (Erdos285.initialBlockAt alpha x) : ℝ) ∧
        (UnitFractions.rec_sum (Erdos285.initialBlockAt alpha x) : ℝ) < 3 / 10 :=
    hrec.eventually (Ioo_mem_nhds quarter_lt_neg_log_alpha
      neg_log_alpha_lt_three_tenths)
  have hratio := (Erdos285.proposition6BudgetRatio_tendsto_zero alpha alpha_pos).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv := hlogTop.inv_tendsto_atTop.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))
  filter_upwards [eventually_concreteRemovalDescent,
    Erdos285.eventually_totalEliminationBudget_mainCutoff_le,
    Erdos285.eventually_two_budget_le_smoothReservoir alpha alpha_pos alpha_le_one,
    hrecBounds, hratio, hinv, eventually_ge_atTop 3]
      with x hdescent hbudget hreservoir hrecB hratioB hinvB hx
  intro r hrLower hrUpper hrsmooth
  have hxpos : 0 < x := by omega
  have hlogpos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hinvpos : 0 < (Real.log (x : ℝ))⁻¹ := inv_pos.mpr hlogpos
  have hExpLe : Real.exp (-(r : ℝ)) ≤ alpha := by
    have hneg : -(r : ℝ) ≤ -((1 : ℝ) / 3) := neg_le_neg hrLower
    exact (Real.exp_le_exp.mpr hneg).trans exp_neg_third_lt_alpha.le
  obtain ⟨out⟩ := hdescent r alpha hrsmooth alpha_pos.le alpha_lt_three_fourths
  have hmeasure :
      (Erdos285.initialResidualApproximationState r alpha x
        (Erdos285.proposition6MainCutoff x)).primePowerMeasure ≤
          Erdos285.mainCutoffNat x := by
    rw [Erdos285.mainCutoffNat_eq]
    exact Erdos285.initialResidualApproximationState_measure_le_floor hrsmooth
  have hbudget' : Erdos285.totalEliminationBudget x
      (Erdos285.initialResidualApproximationState r alpha x
        (Erdos285.proposition6MainCutoff x)).primePowerMeasure ≤
          Erdos285.proposition6DeletionBudget x :=
    (Erdos285.totalEliminationBudget_mono x hmeasure).trans hbudget
  have hcapacity :
      (Erdos285.initialBlockAt alpha x).card -
            (Erdos285.initialBlockAt alpha x).card +
          Erdos285.totalEliminationBudget x
            (Erdos285.initialResidualApproximationState r alpha x
              (Erdos285.proposition6MainCutoff x)).primePowerMeasure ≤
        (Erdos285.smoothReservoir
          (Erdos285.proposition6ReservoirScale alpha x)).card := by
    simp only [Nat.sub_self, zero_add]
    exact hbudget'.trans ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans hreservoir)
  have hyRoot :
      (Erdos285.approximationCorrectionScale x : ℝ) ≤
        (x : ℝ) ^ ((5 : ℝ)⁻¹) := by
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _)
  have hresLower : (1 / 30 : ℝ) <
      (Erdos285.initialResidual r alpha x
        (Erdos285.proposition6MainCutoff x) : ℝ) := by
    rw [Erdos285.initialResidual]
    push_cast
    change (1 / 30 : ℝ) < (r : ℝ) -
      (UnitFractions.rec_sum (Erdos285.initialBlockAt alpha x) : ℝ)
    linarith [hrecB.2]
  have hresUpper :
      (Erdos285.initialResidual r alpha x
        (Erdos285.proposition6MainCutoff x) : ℝ) < 3 / 4 := by
    rw [Erdos285.initialResidual]
    push_cast
    change (r : ℝ) -
      (UnitFractions.rec_sum (Erdos285.initialBlockAt alpha x) : ℝ) < 3 / 4
    linarith [hrecB.1]
  have halphaX : 0 < alpha * (x : ℝ) :=
    mul_pos alpha_pos (by exact_mod_cast hxpos)
  have hbudgetRatio :
      (Erdos285.proposition6DeletionBudget x : ℝ) / (alpha * x) < 1 / 100 := by
    simpa [Erdos285.proposition6BudgetRatio] using hratioB
  have hbudgetR :
      (Erdos285.totalEliminationBudget x
        (Erdos285.initialResidualApproximationState r alpha x
          (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℝ) ≤
        Erdos285.proposition6DeletionBudget x := by
    exact_mod_cast hbudget'
  have hlowerNeeded :
      (Real.log (x : ℝ))⁻¹ +
          (((Erdos285.initialBlockAt alpha x).card -
              (Erdos285.initialBlockAt alpha x).card +
              Erdos285.totalEliminationBudget x
                (Erdos285.initialResidualApproximationState r alpha x
                  (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℕ) : ℝ) /
            (alpha * x / 2) <
        (Erdos285.initialResidual r alpha x
          (Erdos285.proposition6MainCutoff x) : ℝ) := by
    simp only [Nat.sub_self, zero_add]
    have hquot :
        (Erdos285.totalEliminationBudget x
          (Erdos285.initialResidualApproximationState r alpha x
            (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℝ) /
            (alpha * x / 2) ≤
          2 * ((Erdos285.proposition6DeletionBudget x : ℝ) / (alpha * x)) := by
      calc
        _ ≤ (Erdos285.proposition6DeletionBudget x : ℝ) / (alpha * x / 2) :=
          div_le_div_of_nonneg_right hbudgetR (by positivity)
        _ = 2 * ((Erdos285.proposition6DeletionBudget x : ℝ) / (alpha * x)) := by
          field_simp [halphaX.ne']
    have hquotSmall :
        (Erdos285.totalEliminationBudget x
          (Erdos285.initialResidualApproximationState r alpha x
            (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℝ) /
            (alpha * x / 2) < 1 / 50 := by
      exact hquot.trans_lt (by nlinarith [hbudgetRatio])
    calc
      _ < (1 / 100 : ℝ) + 1 / 50 := add_lt_add hinvB hquotSmall
      _ < 1 / 30 := by norm_num
      _ < _ := hresLower
  have hupperNeeded :
      (Erdos285.initialResidual r alpha x
          (Erdos285.proposition6MainCutoff x) : ℝ) +
          (Erdos285.totalEliminationBudget x
            (Erdos285.initialResidualApproximationState r alpha x
              (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℝ) /
            (alpha * x) < 1 := by
    have hquot := div_le_div_of_nonneg_right hbudgetR halphaX.le
    have hquotSmall :
        (Erdos285.totalEliminationBudget x
          (Erdos285.initialResidualApproximationState r alpha x
            (Erdos285.proposition6MainCutoff x)).primePowerMeasure : ℝ) /
            (alpha * x) < 1 / 100 := hquot.trans_lt hbudgetRatio
    nlinarith [hresUpper]
  simpa only [Erdos285.initialBlockAt] using
    (Erdos285.exists_approximationCertificate_of_removalDescent
      alpha_pos alpha_le_one alpha_pos le_rfl hExpLe hxpos out le_rfl hcapacity
      hyRoot hinvpos hlowerNeeded hupperNeeded)

private lemma approximationCertificate_residual_lower_one_sixth
    {r : ℚ} {x R : ℕ} (C : Erdos285.ApproximationCertificate r x R)
    (hy : 32 ≤ Erdos285.Proposition4.fifthRootFloor x) :
    (1 / 6 : ℝ) *
        (Real.log (Erdos285.Proposition4.fifthRootFloor x : ℝ))⁻¹ <
      (C.residual : ℝ) := by
  have hcast : (C.residual : ℝ) =
      (C.numerator : ℝ) / (C.denominator : ℝ) := by
    simp [Erdos285.ApproximationCertificate.residual]
  rw [hcast]
  exact (Erdos285.Proposition4.one_sixth_mul_inv_log_fifthRoot_lt_inv_log_cutoff
    hy).trans C.residual_lower

/-- Every target in `[1/3,1)` whose denominator is smooth at
`N / log(N)^30` has an exact distinct-unit-fraction representation with all
denominators at most `N`. -/
theorem eventually_smooth_target_representation :
    ∀ᶠ x : ℕ in atTop, ∀ r : ℚ,
      (1 / 3 : ℝ) ≤ (r : ℝ) → (r : ℝ) < 1 →
      UnitFractions.is_smooth (Erdos285.proposition6MainCutoff x) r.den →
      ∃ E : Finset ℕ,
        UnitFractions.rec_sum E = r ∧ 0 ∉ E ∧ ∀ n ∈ E, n ≤ x := by
  have hyTop : Tendsto Erdos285.Proposition4.fifthRootFloor atTop atTop :=
    Erdos285.Proposition4.fifthRootFloor_tendsto_atTop
      (C := (1 : ℝ)) (by norm_num)
      Erdos285.Proposition4.identity_cutoff_ratio_tendsto
  have hprop7 := hyTop.eventually
    (Erdos285.Proposition7.eventually_proposition7
      (c := (1 / 6 : ℝ)) (by norm_num))
  filter_upwards [eventually_approximationCertificate, hprop7,
    hyTop.eventually (eventually_ge_atTop 32),
    Erdos285.Proposition4.eventually_cutoffs_separated
      (C := (1 : ℝ)) (by norm_num)
      Erdos285.Proposition4.identity_cutoff_ratio_tendsto,
    Erdos285.Proposition4.eventually_correctionCutoff_le
      (C := (1 : ℝ)) (by norm_num)
      Erdos285.Proposition4.identity_cutoff_ratio_tendsto]
      with x hcert hprop hy hsep hcorrLe
  intro r hrLower hrUpper hrsmooth
  obtain ⟨C⟩ := hcert r hrLower hrUpper hrsmooth
  have hry : Erdos285.PrimePowers.largestPrimePowerPart C.residual.den ≤
      Erdos285.Proposition4.fifthRootFloor x :=
    Erdos285.Proposition4.approximationCertificate_residual_largestPart_le C
  have hrLow : (1 / 6 : ℝ) /
      Real.log (Erdos285.Proposition4.fifthRootFloor x : ℝ) <
        (C.residual : ℝ) := by
    simpa [div_eq_mul_inv] using
      approximationCertificate_residual_lower_one_sixth C hy
  have hrUp : (C.residual : ℝ) < 1 := by
    exact_mod_cast Erdos285.Proposition4.approximationCertificate_residual_lt_one C
  obtain ⟨correction, _, hcorrSum, hcorrZero, hcorrUpper⟩ :=
    hprop C.residual hry hrLow hrUp
  have hlargeLower : ∀ n ∈ C.denominators,
      Erdos285.Proposition4.largeLowerCutoff x ≤ n := by
    intro n hn
    have hfloor :
        (Erdos285.Proposition4.largeLowerCutoff x : ℝ) ≤
          Real.exp (-1) * (x : ℝ) / 2 := by
      exact Nat.floor_le (by positivity)
    have hexp : Real.exp (-1) ≤ Real.exp (-(r : ℝ)) := by
      exact Real.exp_le_exp.mpr (neg_le_neg hrUpper.le)
    have hscale : Real.exp (-1) * (x : ℝ) / 2 ≤
        Real.exp (-(r : ℝ)) * (x : ℝ) / 2 := by
      gcongr
    exact_mod_cast hfloor.trans (hscale.trans (C.interval n hn).1)
  have hcorrCutoff : ∀ n ∈ correction,
      n ≤ Erdos285.correctionCutoff
        (Erdos285.Proposition4.fifthRootFloor x) := by
    intro n hn
    simpa only [Erdos285.correctionCutoff] using hcorrUpper n hn
  have hdisjoint : Disjoint C.denominators correction := by
    rw [Finset.disjoint_left]
    intro n hnC hnCorr
    exact (not_lt_of_ge (hlargeLower n hnC))
      ((hcorrCutoff n hnCorr).trans_lt hsep)
  refine ⟨C.denominators ∪ correction, ?_, ?_, ?_⟩
  · rw [UnitFractions.rec_sum_disjoint hdisjoint, hcorrSum]
    simpa [Erdos285.ApproximationCertificate.residual] using C.sum_add_residual
  · simp only [Finset.mem_union, not_or]
    exact ⟨C.zero_not_mem, hcorrZero⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with hnC | hnCorr
    · exact_mod_cast (C.interval n hnC).2
    · exact (hcorrCutoff n hnCorr).trans hcorrLe

end

end SmoothInterval

end

/-! ### Upstream module `ErdosProblems/Erdos305/Scale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The polylogarithmic scale for Erdős 305

The ambient denominator scale is
`log b * exp (sqrt (log (log b)))`.  Eventually this is exactly
`(log b) ^ (1 + delta b)`, where `delta b = 1 / sqrt (log (log b))`.
The subexponential extra factor is large enough to absorb the fixed
`log(N)^30` loss in the smooth cutoff.
-/

open _root_.Filter _root_.Real
open scoped _root_.Topology

namespace Scale

noncomputable section

def u (b : ℕ) : ℝ := Real.log (Real.log (b : ℝ))

def delta (b : ℕ) : ℝ := (Real.sqrt (u b))⁻¹

def realScale (b : ℕ) : ℝ :=
  Real.log (b : ℝ) * Real.exp (Real.sqrt (u b))

def cutoff (b : ℕ) : ℕ := ⌈realScale b⌉₊

lemma u_tendsto_atTop : Tendsto u atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma sqrt_u_tendsto_atTop :
    Tendsto (fun b : ℕ ↦ Real.sqrt (u b)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp u_tendsto_atTop

lemma delta_tendsto_zero : Tendsto delta atTop (𝓝 0) := by
  exact sqrt_u_tendsto_atTop.inv_tendsto_atTop

lemma realScale_tendsto_atTop : Tendsto realScale atTop atTop := by
  have hlog : Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun b : ℕ ↦ Real.exp (Real.sqrt (u b))) atTop atTop :=
    Real.tendsto_exp_atTop.comp sqrt_u_tendsto_atTop
  exact hlog.atTop_mul_atTop₀ hexp

lemma cutoff_tendsto_atTop : Tendsto cutoff atTop atTop :=
  tendsto_nat_ceil_atTop.comp realScale_tendsto_atTop

lemma eventually_realScale_eq_rpow :
    ∀ᶠ b : ℕ in atTop,
      realScale b = Real.log (b : ℝ) ^ (1 + delta b) := by
  filter_upwards [u_tendsto_atTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with b hu hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hsqrt : 0 < Real.sqrt (u b) := Real.sqrt_pos.2 hu
  have hsquare : Real.sqrt (u b) * Real.sqrt (u b) = u b := by
    nlinarith [Real.sq_sqrt hu.le]
  rw [realScale, Real.rpow_def_of_pos hlogb, delta]
  have harg : u b * (1 + (Real.sqrt (u b))⁻¹) =
      u b + Real.sqrt (u b) := by
    field_simp [hsqrt.ne']
    nlinarith
  rw [show Real.log (Real.log (b : ℝ)) = u b by rfl, harg,
    Real.exp_add]
  have heu : Real.exp (u b) = Real.log (b : ℝ) := by
    rw [u, Real.exp_log hlogb]
  rw [heu]

lemma eventually_cutoff_le_two_realScale :
    ∀ᶠ b : ℕ in atTop, (cutoff b : ℝ) ≤ 2 * realScale b := by
  filter_upwards [realScale_tendsto_atTop.eventually (eventually_ge_atTop 1)]
      with b hs
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ realScale b by positivity)
  dsimp [cutoff]
  linarith

lemma eventually_log_cutoff_le_three_u :
    ∀ᶠ b : ℕ in atTop,
      Real.log (cutoff b : ℝ) ≤ 3 * u b := by
  filter_upwards [eventually_cutoff_le_two_realScale,
    u_tendsto_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with b hcut hu hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hsqrt0 : 0 ≤ Real.sqrt (u b) := Real.sqrt_nonneg _
  have hsqrtLe : Real.sqrt (u b) ≤ u b := by
    nlinarith [Real.sq_sqrt (show 0 ≤ u b by linarith), Real.sqrt_nonneg (u b)]
  have hscalePos : 0 < realScale b := by
    exact mul_pos hlogb (Real.exp_pos _)
  have hcutPos : 0 < (cutoff b : ℝ) := by
    exact hscalePos.trans_le (by
      dsimp [cutoff]
      exact Nat.le_ceil (realScale b))
  have htwoScalePos : 0 < 2 * realScale b := mul_pos zero_lt_two hscalePos
  have hlogMono := Real.log_le_log hcutPos hcut
  calc
    Real.log (cutoff b : ℝ) ≤ Real.log (2 * realScale b) := hlogMono
    _ = Real.log 2 + u b + Real.sqrt (u b) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hscalePos.ne', realScale,
        Real.log_mul hlogb.ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [u]
      ring
    _ ≤ 3 * u b := by
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith

/-- The main smoothness cutoff at `cutoff b` dominates any fixed multiple of
`log b`. -/
lemma eventually_mul_log_le_mainCutoff (A : ℝ) (_hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop,
      A * Real.log (b : ℝ) ≤
        Erdos285.proposition6MainCutoff (cutoff b) := by
  have hdom : Tendsto
      (fun b : ℕ ↦ Real.exp (Real.sqrt (u b)) /
        Real.sqrt (u b) ^ (60 : ℕ)) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 60).comp sqrt_u_tendsto_atTop
  filter_upwards [eventually_log_cutoff_le_three_u,
    u_tendsto_atTop.eventually (eventually_ge_atTop 1),
    hdom.eventually (eventually_ge_atTop (A * 3 ^ (30 : ℕ))),
    eventually_gt_atTop 1] with b hlogCut hu hdomB hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hu0 : 0 ≤ u b := by linarith
  have hv : 0 < Real.sqrt (u b) := Real.sqrt_pos.2 (by linarith)
  have hcutCast : realScale b ≤ (cutoff b : ℝ) := by
    dsimp [cutoff]
    exact Nat.le_ceil _
  have hcutPos : 0 < (cutoff b : ℝ) :=
    (mul_pos hlogb (Real.exp_pos _)).trans_le hcutCast
  have hlogCutPos : 0 < Real.log (cutoff b : ℝ) := by
    have hscaleOne : 1 < realScale b := by
      have hexpOne : 1 < Real.exp (Real.sqrt (u b)) :=
        Real.one_lt_exp_iff.mpr hv
      have hlogbOne : 1 ≤ Real.log (b : ℝ) := by
        have hub : u b ≥ 1 := hu
        rw [u] at hub
        have := Real.exp_le_exp.mpr hub
        rw [Real.exp_log hlogb] at this
        linarith [Real.exp_one_gt_d9]
      exact lt_of_lt_of_le hexpOne
        (le_mul_of_one_le_left (Real.exp_pos _).le hlogbOne)
    exact Real.log_pos (hscaleOne.trans_le hcutCast)
  have hpowLog : Real.log (cutoff b : ℝ) ^ (30 : ℕ) ≤
      (3 * u b) ^ (30 : ℕ) := by
    gcongr
  have hsquare : Real.sqrt (u b) ^ 2 = u b := Real.sq_sqrt hu0
  have hratio : A ≤ Real.exp (Real.sqrt (u b)) / (3 * u b) ^ (30 : ℕ) := by
    have hpowRewrite : (3 * u b) ^ (30 : ℕ) =
        3 ^ (30 : ℕ) * Real.sqrt (u b) ^ (60 : ℕ) := by
      rw [mul_pow]
      have : u b ^ (30 : ℕ) = Real.sqrt (u b) ^ (60 : ℕ) := by
        calc
          u b ^ (30 : ℕ) = (Real.sqrt (u b) ^ 2) ^ (30 : ℕ) := by rw [hsquare]
          _ = Real.sqrt (u b) ^ (60 : ℕ) := by ring
      rw [this]
    rw [hpowRewrite]
    have hthree : 0 < (3 : ℝ) ^ (30 : ℕ) := by positivity
    have hvpow : 0 < Real.sqrt (u b) ^ (60 : ℕ) := pow_pos hv _
    calc
      A ≤ (Real.exp (Real.sqrt (u b)) / Real.sqrt (u b) ^ (60 : ℕ)) /
          3 ^ (30 : ℕ) := by
        exact (le_div_iff₀ hthree).2 (by simpa [mul_comm] using hdomB)
      _ = Real.exp (Real.sqrt (u b)) /
          (3 ^ (30 : ℕ) * Real.sqrt (u b) ^ (60 : ℕ)) := by
        field_simp
  rw [Erdos285.proposition6MainCutoff]
  have hden : 0 < Real.log (cutoff b : ℝ) ^ (30 : ℕ) := pow_pos hlogCutPos _
  have hden' : 0 < (3 * u b) ^ (30 : ℕ) := by positivity
  calc
    A * Real.log (b : ℝ) ≤
        Real.log (b : ℝ) *
          (Real.exp (Real.sqrt (u b)) / (3 * u b) ^ (30 : ℕ)) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hratio hlogb.le
    _ = realScale b / (3 * u b) ^ (30 : ℕ) := by
      rw [realScale]
      ring
    _ ≤ (cutoff b : ℝ) / (3 * u b) ^ (30 : ℕ) := by
      exact div_le_div_of_nonneg_right hcutCast hden'.le
    _ ≤ (cutoff b : ℝ) / Real.log (cutoff b : ℝ) ^ (30 : ℕ) := by
      exact div_le_div_of_nonneg_left hcutPos.le hden hpowLog

lemma eventually_mul_log_le_mainCutoffNat (A : ℝ) (hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop,
      A * Real.log (b : ℝ) ≤
        (Erdos285.mainCutoffNat (cutoff b) : ℝ) := by
  filter_upwards [eventually_mul_log_le_mainCutoff (2 * A) (mul_pos zero_lt_two hA),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 / A))] with b hcut hlog
  have hAlog : 1 ≤ A * Real.log (b : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog hA.le
    simpa [hA.ne'] using this
  have hfloor := Nat.lt_floor_add_one
    (Erdos285.proposition6MainCutoff (cutoff b))
  rw [← Erdos285.mainCutoffNat_eq] at hfloor
  have hfloor' : Erdos285.proposition6MainCutoff (cutoff b) - 1 <
      (Erdos285.mainCutoffNat (cutoff b) : ℝ) := by linarith
  linarith

lemma mainCutoffNat_cutoff_tendsto_atTop :
    Tendsto (fun b : ℕ ↦ Erdos285.mainCutoffNat (cutoff b)) atTop atTop := by
  have hlog : Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlower := eventually_mul_log_le_mainCutoffNat 1 (by norm_num)
  have hlog1 : Tendsto (fun b : ℕ ↦ (1 : ℝ) * Real.log (b : ℝ)) atTop atTop := by
    simpa using hlog
  have hreal : Tendsto
      (fun b : ℕ ↦ (Erdos285.mainCutoffNat (cutoff b) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlower hlog1
  exact tendsto_natCast_atTop_iff.mp hreal

/-- The smooth modulus `lcm(1,...,mainCutoffNat (cutoff b))` eventually
dominates `6b`. -/
lemma eventually_six_mul_lt_initialLcm :
    ∀ᶠ b : ℕ in atTop,
      6 * b < Erdos285.PrimePowers.initialLcm
        (Erdos285.mainCutoffNat (cutoff b)) := by
  let c : ℝ := Real.log 2 / 2
  have hc : c < Real.log 2 := by
    dsimp [c]
    exact half_lt_self (Real.log_pos one_lt_two)
  have hpsi := (tendsto_natCast_atTop_atTop.comp
    mainCutoffNat_cutoff_tendsto_atTop).eventually
      (chebyshev_lower_explicit hc)
  have hS := eventually_mul_log_le_mainCutoffNat
    (4 / Real.log 2) (div_pos (by norm_num) (Real.log_pos one_lt_two))
  filter_upwards [hpsi, hS, eventually_ge_atTop 7] with b hpsiB hSB hb
  let S := Erdos285.mainCutoffNat (cutoff b)
  let Q := Erdos285.PrimePowers.initialLcm S
  have hlogb : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hQpos : (0 : ℝ) < Q := by
    exact_mod_cast (Nat.pos_of_ne_zero (by simp [Q, Erdos285.PrimePowers.initialLcm]))
  have hlogQ : Real.log (Q : ℝ) = chebyshev_second (S : ℝ) := by
    change Real.log (Nat.lcmUpto S : ℝ) = Chebyshev.psi (S : ℝ)
    exact (Chebyshev.psi_eq_log_lcmUpto S).symm
  have htwoLog : 2 * Real.log (b : ℝ) ≤ Real.log (Q : ℝ) := by
    rw [hlogQ]
    have hcS : 2 * Real.log (b : ℝ) ≤ c * (S : ℝ) := by
      dsimp [c]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      calc
        2 * Real.log (b : ℝ) =
            (Real.log 2 / 2) * ((4 / Real.log 2) * Real.log (b : ℝ)) := by
          field_simp [hlog2.ne']
          ring
        _ ≤ (Real.log 2 / 2) * (S : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by simpa [S] using hSB)
            (div_nonneg (Real.log_nonneg one_le_two) zero_le_two)
    exact hcS.trans hpsiB
  have hsq : (b : ℝ) ^ 2 ≤ Q := by
    have hexp := Real.exp_le_exp.mpr htwoLog
    rw [Real.exp_log hQpos] at hexp
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [show 2 * Real.log (b : ℝ) =
      Real.log (b : ℝ) + Real.log (b : ℝ) by ring,
      Real.exp_add, Real.exp_log hbpos] at hexp
    simpa [pow_two] using hexp
  have hsix : (6 * b : ℕ) < b ^ 2 := by
    nlinarith
  exact lt_of_lt_of_le hsix (by exact_mod_cast hsq)

/-- The ambient scale is `b^o(1)`; this elementary square bound is used to
make the small-numerator prime interval uniformly long. -/
lemma eventually_mul_cutoff_sq_lt (A : ℝ) (hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop, A * (cutoff b : ℝ) ^ 2 < b := by
  have ht : Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom := (Real.tendsto_exp_div_pow_atTop 4).comp ht
  filter_upwards [eventually_cutoff_le_two_realScale,
    u_tendsto_atTop.eventually (eventually_ge_atTop 1),
    hdom.eventually (eventually_gt_atTop (4 * A)),
    eventually_gt_atTop 1] with b hcut hu hdomB hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hsqrtLe : Real.sqrt (u b) ≤ u b := by
    nlinarith [Real.sq_sqrt (show 0 ≤ u b by linarith), Real.sqrt_nonneg (u b)]
  have hexpLe : Real.exp (Real.sqrt (u b)) ≤ Real.log (b : ℝ) := by
    have := Real.exp_le_exp.mpr hsqrtLe
    rw [u, Real.exp_log hlogb] at this
    exact this
  have hscaleLe : realScale b ≤ Real.log (b : ℝ) ^ 2 := by
    rw [realScale, pow_two]
    exact mul_le_mul_of_nonneg_left hexpLe hlogb.le
  have hcutLe : (cutoff b : ℝ) ≤ 2 * Real.log (b : ℝ) ^ 2 :=
    hcut.trans (mul_le_mul_of_nonneg_left hscaleLe zero_le_two)
  have hcutSq : (cutoff b : ℝ) ^ 2 ≤ 4 * Real.log (b : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((cutoff b : ℝ) - 2 * Real.log (b : ℝ) ^ 2)]
  have hmain : 4 * A * Real.log (b : ℝ) ^ 4 < (b : ℝ) := by
    have hmainExp : 4 * A * Real.log (b : ℝ) ^ 4 <
        Real.exp (Real.log (b : ℝ)) :=
      (lt_div_iff₀ (pow_pos hlogb 4)).1 (by
      simpa [mul_assoc] using hdomB)
    rwa [Real.exp_log (by positivity)] at hmainExp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcutSq hA.le) (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain)

end

end Scale

end

/-! ### Upstream module `ErdosProblems/Erdos305/Assembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Final two-block assembly for Erdős 305
-/

open _root_.Filter _root_.Real
namespace Assembly

noncomputable section

def dilate (c : ℕ) (E : Finset ℕ) : Finset ℕ :=
  E.image fun n ↦ c * n

lemma rec_sum_dilate {c : ℕ} (hc : 0 < c) (E : Finset ℕ) :
    UnitFractions.rec_sum (dilate c E) = UnitFractions.rec_sum E / c := by
  simp only [UnitFractions.rec_sum]
  rw [dilate, Finset.sum_image]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    field_simp
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left (by omega) hxy

lemma zero_not_mem_dilate {c : ℕ} (hc : 0 < c) {E : Finset ℕ}
    (hE : 0 ∉ E) : 0 ∉ dilate c E := by
  simp [dilate, hc.ne', hE]

lemma mem_dilate_bound {c N : ℕ} {E : Finset ℕ}
    (hE : ∀ n ∈ E, n ≤ N) {m : ℕ} (hm : m ∈ dilate c E) :
    m ≤ c * N := by
  rw [dilate, Finset.mem_image] at hm
  obtain ⟨n, hn, rfl⟩ := hm
  exact Nat.mul_le_mul_left c (hE n hn)

private lemma disjoint_dilate_of_prime
    {b p N : ℕ} {E F : Finset ℕ}
    (hp : Nat.Prime p) (hpb : ¬p ∣ b) (hNp : N < p)
    (hE0 : 0 ∉ E) (hE : ∀ n ∈ E, n ≤ N) :
    Disjoint (dilate b E) (dilate p F) := by
  rw [Finset.disjoint_left]
  intro m hmE hmF
  rw [dilate, Finset.mem_image] at hmE hmF
  obtain ⟨n, hnE, rfl⟩ := hmE
  obtain ⟨k, _, hkn⟩ := hmF
  have hpDvd : p ∣ b * n := ⟨k, by simpa [Nat.mul_comm] using hkn.symm⟩
  have hpn : p ∣ n := (hp.dvd_mul.mp hpDvd).resolve_left hpb
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by
    intro hn
    subst n
    exact hE0 hnE)
  have hpLeN := Nat.le_of_dvd hnpos hpn
  have hnN := hE n hnE
  omega

private lemma disjoint_dilate_of_separation
    {b y N : ℕ} {E F : Finset ℕ}
    (hb : y * N < b) (hE0 : 0 ∉ E) (hF : ∀ n ∈ F, n ≤ N) :
    Disjoint (dilate b E) (dilate y F) := by
  rw [Finset.disjoint_left]
  intro m hmE hmF
  rw [dilate, Finset.mem_image] at hmE hmF
  obtain ⟨n, hnE, rfl⟩ := hmE
  obtain ⟨k, hkF, hkn⟩ := hmF
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by
    intro hn
    subst n
    exact hE0 hnE)
  have hleft : b ≤ b * n := by nlinarith
  have hright : y * k ≤ y * N := Nat.mul_le_mul_left y (hF k hkF)
  omega

private lemma smooth_div_initialLcm {S s : ℕ}
    (_hS : 1 ≤ S) :
    UnitFractions.is_smooth (S : ℝ)
      (((s : ℚ) / Erdos285.PrimePowers.initialLcm S).den) := by
  let Q := Erdos285.PrimePowers.initialLcm S
  have hQ0 : Q ≠ 0 := by simp [Q, Erdos285.PrimePowers.initialLcm]
  have hdenZ : ((((s : ℚ) / Q).den : ℕ) : ℤ) ∣ (Q : ℤ) := by
    simpa [Rat.natCast_div_eq_divInt] using Rat.den_dvd (s : ℤ) (Q : ℤ)
  have hden : (((s : ℚ) / Q).den : ℕ) ∣ Q := by
    exact_mod_cast hdenZ
  intro q hqpp hqden
  have hqQ : q ∣ Q := hqden.trans hden
  exact_mod_cast Erdos285.Lemma16.isPrimePow_le_of_dvd_initialLcm hqpp hqQ

private lemma representation_of_le_one
    {N : ℕ}
    (hN : 1 ≤ N)
    (hrep : ∀ r : ℚ, (1 / 3 : ℝ) ≤ (r : ℝ) → (r : ℝ) < 1 →
      UnitFractions.is_smooth (Erdos285.proposition6MainCutoff N) r.den →
      ∃ E : Finset ℕ,
        UnitFractions.rec_sum E = r ∧ 0 ∉ E ∧ ∀ n ∈ E, n ≤ N)
    (r : ℚ) (hrLower : (1 / 3 : ℝ) ≤ (r : ℝ))
    (hrUpper : (r : ℝ) ≤ 1)
    (hrsmooth : UnitFractions.is_smooth
      (Erdos285.proposition6MainCutoff N) r.den) :
    ∃ E : Finset ℕ,
      UnitFractions.rec_sum E = r ∧ 0 ∉ E ∧ ∀ n ∈ E, n ≤ N := by
  rcases hrUpper.eq_or_lt with hr | hr
  · have hrQ : r = 1 := by exact_mod_cast hr
    subst r
    refine ⟨{1}, by simp [UnitFractions.rec_sum], by simp, ?_⟩
    intro n hn
    simp only [Finset.mem_singleton] at hn
    subst n
    exact hN
  · exact hrep r hrLower hr hrsmooth

private lemma exists_prime_not_dvd_in_third
    {Z z : ℝ} {b : ℕ}
    (hZ : ∀ t : ℝ, Z ≤ t →
      ∃ p : ℕ, Nat.Prime p ∧ t < p ∧ p < (1 + (1 / 4 : ℝ)) * t)
    (hb : 0 < b) (hzpos : 0 < z) (hzZ : Z ≤ z / 3)
    (hzsq : 6 * (b : ℝ) < z ^ 2) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬p ∣ b ∧ z / 3 < p ∧ (p : ℝ) < z := by
  obtain ⟨p₁, hp₁, hp₁lo, hp₁hi⟩ := hZ (z / 3) hzZ
  obtain ⟨p₂, hp₂, hp₂lo, hp₂hi⟩ := hZ (z / 2) (by linarith)
  norm_num at hp₁hi hp₂hi
  have hp₁half : (p₁ : ℝ) < z / 2 := by linarith
  have hp₁z : (p₁ : ℝ) < z := by linarith
  have hp₂z : (p₂ : ℝ) < z := by linarith
  have hpne : p₁ ≠ p₂ := by
    intro h
    subst p₂
    linarith
  by_cases hp₁b : p₁ ∣ b
  · by_cases hp₂b : p₂ ∣ b
    · have hprodDvd : p₁ * p₂ ∣ b :=
        hp₁.dvd_mul_of_dvd_ne hpne hp₂ hp₁b hp₂b
      have hprodLe : p₁ * p₂ ≤ b := Nat.le_of_dvd hb hprodDvd
      have hprodLeR : (p₁ : ℝ) * p₂ ≤ b := by exact_mod_cast hprodLe
      have hp₁lo' : z / 3 < (p₁ : ℝ) := hp₁lo
      have hp₂lo' : z / 2 < (p₂ : ℝ) := hp₂lo
      have hp₁pos : 0 < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
      have hp₂pos : 0 < (p₂ : ℝ) := by exact_mod_cast hp₂.pos
      nlinarith [mul_pos (sub_pos.mpr hp₁lo') (sub_pos.mpr hp₂lo')]
    · exact ⟨p₂, hp₂, hp₂b, by linarith, hp₂z⟩
  · exact ⟨p₁, hp₁, hp₁b, hp₁lo, hp₁z⟩

/-- Uniform finite-set form of the Liu--Sawhney/Yokota construction. -/
theorem eventually_uniform_expansion :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, 1 ≤ a → a < b →
      ∃ E : Finset ℕ,
        UnitFractions.rec_sum E = (a : ℚ) / b ∧
        0 ∉ E ∧
        ∀ n ∈ E, n ≤ 4 * b * Scale.cutoff b := by
  have hrep := Scale.cutoff_tendsto_atTop.eventually
    SmoothInterval.eventually_smooth_target_representation
  have hprime := prime_between (ε := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hprime
  let Aconst : ℝ := max 25 (6 * max Z 1)
  have hAconst : 0 < Aconst := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  filter_upwards [hrep, Scale.eventually_six_mul_lt_initialLcm,
    Scale.eventually_mul_cutoff_sq_lt Aconst hAconst,
    Scale.cutoff_tendsto_atTop.eventually (eventually_ge_atTop 1),
    Scale.mainCutoffNat_cutoff_tendsto_atTop.eventually (eventually_ge_atTop 1)]
      with b hrepB hQlarge hbScale hNpos hSpos
  intro a ha hab
  let N := Scale.cutoff b
  let S := Erdos285.mainCutoffNat N
  let Q := Erdos285.PrimePowers.initialLcm S
  let u := a * Q - Q / 2
  let x := u / b
  let s := a * Q - x * b
  have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one ha |>.trans hab
  have hQ : 6 * b < Q := by simpa [Q, S, N] using hQlarge
  have hQpos : 0 < Q := lt_trans (Nat.mul_pos (by norm_num) hbpos) hQ
  have hhalfQ : Q / 2 ≤ a * Q := by
    exact (Nat.div_le_self Q 2).trans (Nat.le_mul_of_pos_left Q ha)
  have huEq : u = a * Q - Q / 2 := rfl
  have hxMulLe : x * b ≤ u := by
    exact Nat.div_mul_le_self u b
  have huLt : u < x * b + b := by
    simpa [Nat.mul_comm] using Nat.lt_div_mul_add (a := u) (b := b) hbpos
  have hQhalfGtB : b < Q / 2 := by omega
  have hupos : 0 < u := by
    rw [huEq, Nat.sub_pos_iff_lt]
    exact (Nat.div_lt_self hQpos (by norm_num)).trans_le
      (Nat.le_mul_of_pos_left Q ha)
  have hbLeU : b ≤ u := by
    rw [huEq]
    apply Nat.le_sub_of_add_le
    have hbHalfLeQ : b + Q / 2 ≤ Q := by omega
    exact hbHalfLeQ.trans (Nat.le_mul_of_pos_left Q ha)
  have hxpos : 0 < x := (Nat.le_div_iff_mul_le hbpos).2 (by simpa using hbLeU)
  have hxQ : x < Q := by
    have hxb : x * b < Q * b := by
      calc
        x * b ≤ u := hxMulLe
        _ ≤ a * Q := Nat.sub_le _ _
        _ < b * Q := Nat.mul_lt_mul_of_pos_right hab hQpos
        _ = Q * b := Nat.mul_comm _ _
    exact (Nat.mul_lt_mul_right hbpos).mp (by simpa [Nat.mul_comm] using hxb)
  have hsEq : s + x * b = a * Q := by
    dsimp [s]
    omega
  have hsLowerNat : Q / 2 ≤ s := by
    rw [huEq] at hxMulLe
    omega
  have hsUpperNat : 3 * s < 2 * Q := by
    rw [huEq] at huLt
    omega
  have hSsmooth : UnitFractions.is_smooth
      (Erdos285.proposition6MainCutoff N) (((s : ℚ) / Q).den) := by
    have hsmoothNat := smooth_div_initialLcm (S := S) (s := s) hSpos
    intro q hq hqd
    exact (hsmoothNat q hq hqd).trans (Nat.floor_le
      (Erdos285.proposition6MainCutoff_nonneg N))
  have hr1Lower : (1 / 3 : ℝ) ≤ (((s : ℚ) / Q : ℚ) : ℝ) := by
    push_cast
    rw [le_div_iff₀ (by exact_mod_cast hQpos)]
    have hsThird : (Q : ℝ) ≤ 3 * (s : ℝ) := by
      exact_mod_cast (by omega : Q ≤ 3 * s)
    linarith
  have hr1Upper : ((((s : ℚ) / Q : ℚ) : ℝ)) < 1 := by
    push_cast
    rw [div_lt_one (by exact_mod_cast hQpos)]
    exact_mod_cast (by omega : s < Q)
  obtain ⟨EA, hEAsum, hEA0, hEAbound⟩ :=
    hrepB ((s : ℚ) / Q) hr1Lower hr1Upper hSsmooth
  have hbScaleN : Aconst * (N : ℝ) ^ 2 < b := by
    simpa [N] using hbScale
  have hxbLtAQ : x * b < a * Q := by
    calc
      x * b ≤ u := hxMulLe
      _ < a * Q := by
        rw [huEq, Nat.sub_lt_iff_lt_add hhalfQ]
        omega
  have hQlt3xb : Q < 3 * (x * b) := by
    have hQleAQ : Q ≤ a * Q := Nat.le_mul_of_pos_left Q ha
    omega
  obtain ⟨y, hypos, hyLower, hyUpper, hyB,
      hyDisj : (Nat.Prime y ∧ ¬y ∣ b ∧ N < y) ∨ y * N < b⟩ :
      ∃ y : ℕ, 0 < y ∧ Q ≤ 3 * (y * x) ∧ y * x ≤ Q ∧ y ≤ 3 * b ∧
        ((Nat.Prime y ∧ ¬y ∣ b ∧ N < y) ∨ y * N < b) := by
    by_cases haSmall : a ≤ 2 * N
    · let z : ℝ := (Q : ℝ) / x
      have hxposR : (0 : ℝ) < x := by exact_mod_cast hxpos
      have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have hzpos : 0 < z := div_pos hQposR hxposR
      have hbaLtZ : (b : ℝ) / a < z := by
        dsimp [z]
        rw [div_lt_div_iff₀ (by exact_mod_cast ha) hxposR]
        exact_mod_cast (by simpa [Nat.mul_comm] using hxbLtAQ)
      let M : ℝ := max Z 1
      have hM : 1 ≤ M := le_max_right _ _
      have hNposR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      have haSmallR : (a : ℝ) ≤ 2 * N := by exact_mod_cast haSmall
      have haPosR : (0 : ℝ) < a := by exact_mod_cast ha
      have hA25 : (25 : ℝ) ≤ Aconst := le_max_left _ _
      have hAM : 6 * M ≤ Aconst := by
        dsimp [M, Aconst]
        exact le_max_right _ _
      have hb25 : 25 * (N : ℝ) ^ 2 < b :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA25 (sq_nonneg (N : ℝ))) hbScaleN
      have hb6M : 6 * M * (N : ℝ) ^ 2 < b :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAM (sq_nonneg (N : ℝ))) hbScaleN
      have h3Ma : 3 * M * (a : ℝ) < b := by
        have hmulA : 0 ≤ 3 * M * (2 * N - a) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr haSmallR)
        have hmulN : 0 ≤ 6 * M * N * (N - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hNposR)
        nlinarith only [hmulA, hmulN, hb6M]
      have h3Na : 3 * (N : ℝ) * (a : ℝ) < b := by
        have hmulA : 0 ≤ (3 : ℝ) * (N : ℝ) * (2 * (N : ℝ) - (a : ℝ)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr haSmallR)
        nlinarith only [hmulA, hb25, sq_nonneg (N : ℝ)]
      have h6a : 6 * (a : ℝ) ^ 2 < b := by
        have hsq : 0 ≤ (2 * (N : ℝ) - (a : ℝ)) *
            (2 * (N : ℝ) + (a : ℝ)) :=
          mul_nonneg (sub_nonneg.mpr haSmallR) (by positivity)
        nlinarith only [hsq, hb25]
      have h3Mba : 3 * M < (b : ℝ) / a :=
        (lt_div_iff₀ haPosR).2 (by simpa [mul_assoc] using h3Ma)
      have h3Nba : 3 * (N : ℝ) < (b : ℝ) / a :=
        (lt_div_iff₀ haPosR).2 (by simpa [mul_assoc] using h3Na)
      have hzZ : Z ≤ z / 3 := by
        have hZM : Z ≤ M := by exact le_max_left _ _
        linarith
      have hz3N : 3 * (N : ℝ) < z := h3Nba.trans hbaLtZ
      have hsqBA : 6 * (b : ℝ) < ((b : ℝ) / a) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (sq_pos_of_pos haPosR)]
        nlinarith
      have hzsq : 6 * (b : ℝ) < z ^ 2 := by
        have hbaPos : 0 < (b : ℝ) / a := div_pos (by exact_mod_cast hbpos) haPosR
        nlinarith [mul_pos (sub_pos.mpr hbaLtZ) (add_pos_of_pos_of_nonneg hbaPos hzpos.le)]
      obtain ⟨p, hp, hpb, hplo, hpz⟩ :=
        exists_prime_not_dvd_in_third hZ hbpos hzpos hzZ hzsq
      have hNp : N < p := by
        exact_mod_cast (show (N : ℝ) < p by linarith)
      have hzMul : z * (x : ℝ) = Q := by
        dsimp [z]
        field_simp
      have hQlowerR : (Q : ℝ) < 3 * ((p : ℝ) * x) := by
        nlinarith [mul_pos (sub_pos.mpr hplo) hxposR]
      have hpUpperR : (p : ℝ) * x < Q := by
        nlinarith [mul_pos (sub_pos.mpr hpz) hxposR]
      have hQlower : Q ≤ 3 * (p * x) := by exact_mod_cast hQlowerR.le
      have hpUpper : p * x ≤ Q := by exact_mod_cast hpUpperR.le
      have hpB : p ≤ 3 * b := by
        have : p * x < 3 * b * x := by
          calc
            p * x < Q := by exact_mod_cast hpUpperR
            _ < 3 * (x * b) := hQlt3xb
            _ = 3 * b * x := by ring
        exact (Nat.mul_lt_mul_right hxpos).mp (by simpa [Nat.mul_comm] using this) |>.le
      exact ⟨p, hp.pos, hQlower, hpUpper, hpB, Or.inl ⟨hp, hpb, hNp⟩⟩
    · have haLarge : 2 * N < a := lt_of_not_ge haSmall
      let y := Q / x
      have hypos : 0 < y :=
        (Nat.le_div_iff_mul_le hxpos).2 (by simpa using hxQ.le)
      have hyUpper : y * x ≤ Q := Nat.div_mul_le_self Q x
      have hQlt : Q < y * x + x := by
        simpa [y, Nat.mul_comm] using Nat.lt_div_mul_add (a := Q) (b := x) hxpos
      have hxLe : x ≤ y * x := by
        simpa using Nat.mul_le_mul_right x (show 1 ≤ y by omega)
      have hyLower : Q ≤ 3 * (y * x) := by omega
      have hyB : y ≤ 3 * b := by
        have : y * x < 3 * b * x := by
          calc
            y * x ≤ Q := hyUpper
            _ < 3 * (x * b) := hQlt3xb
            _ = 3 * b * x := by ring
        exact (Nat.mul_lt_mul_right hxpos).mp (by simpa [Nat.mul_comm] using this) |>.le
      have haDecomp : a * Q = (a - 1) * Q + Q := by
        calc
          a * Q = ((a - 1) + 1) * Q := by rw [Nat.sub_add_cancel ha]
          _ = (a - 1) * Q + Q := by ring
      have hAmulLt : (a - 1) * Q < x * b := by
        rw [huEq, haDecomp] at huLt
        omega
      have hySep : y * N < b := by
        have hyNx : (y * N) * x < b * x := by
          calc
            (y * N) * x = N * (y * x) := by ring
            _ ≤ N * Q := Nat.mul_le_mul_left N hyUpper
            _ ≤ (a - 1) * Q := Nat.mul_le_mul_right Q (by omega)
            _ < x * b := hAmulLt
            _ = b * x := Nat.mul_comm _ _
        exact (Nat.mul_lt_mul_right hxpos).mp hyNx
      exact ⟨y, hypos, hyLower, hyUpper, hyB, Or.inr hySep⟩
  have hYsmooth : UnitFractions.is_smooth
      (Erdos285.proposition6MainCutoff N) ((((y * x : ℕ) : ℚ) / Q).den) := by
    have hsmoothNat := smooth_div_initialLcm (S := S) (s := y * x) hSpos
    intro q hq hqd
    exact (hsmoothNat q hq hqd).trans (Nat.floor_le
      (Erdos285.proposition6MainCutoff_nonneg N))
  have hr2Lower : (1 / 3 : ℝ) ≤ (((((y * x : ℕ) : ℚ) / Q : ℚ) : ℝ)) := by
    push_cast
    rw [le_div_iff₀ (by exact_mod_cast hQpos)]
    have hLowerR : (Q : ℝ) ≤ 3 * ((y * x : ℕ) : ℝ) := by exact_mod_cast hyLower
    push_cast at hLowerR
    calc
      (1 / 3 : ℝ) * Q ≤ (1 / 3 : ℝ) * (3 * ((y : ℝ) * x)) :=
        mul_le_mul_of_nonneg_left hLowerR (by norm_num)
      _ = (y : ℝ) * x := by ring
  have hr2Upper : (((((y * x : ℕ) : ℚ) / Q : ℚ) : ℝ)) ≤ 1 := by
    push_cast
    rw [div_le_one (by exact_mod_cast hQpos)]
    exact_mod_cast hyUpper
  obtain ⟨EB, hEBsum, hEB0, hEBbound⟩ :=
    representation_of_le_one hNpos hrepB (((y * x : ℕ) : ℚ) / Q)
      hr2Lower hr2Upper hYsmooth
  have hdisj : Disjoint (dilate b EA) (dilate y EB) := by
    rcases hyDisj with ⟨hp, hpb, hNp⟩ | hySep
    · exact disjoint_dilate_of_prime hp hpb hNp hEA0 hEAbound
    · exact disjoint_dilate_of_separation hySep hEA0 hEBbound
  refine ⟨dilate b EA ∪ dilate y EB, ?_, ?_, ?_⟩
  · rw [UnitFractions.rec_sum_disjoint hdisj, rec_sum_dilate hbpos,
      rec_sum_dilate hypos, hEAsum, hEBsum]
    push_cast
    field_simp
    exact_mod_cast (by simpa [Nat.mul_comm] using hsEq)
  · simp only [Finset.mem_union, not_or]
    exact ⟨zero_not_mem_dilate hbpos hEA0, zero_not_mem_dilate hypos hEB0⟩
  · intro n hn
    simp only [Finset.mem_union] at hn
    rcases hn with hn | hn
    · have hn' := mem_dilate_bound hEAbound hn
      exact hn'.trans (Nat.mul_le_mul_right N (by omega : b ≤ 4 * b))
    · have hn' := mem_dilate_bound hEBbound hn
      have hy4b : y ≤ 4 * b := hyB.trans (by omega)
      exact hn'.trans (Nat.mul_le_mul_right N hy4b)

end

end Assembly

end

/-! ### Upstream module `ErdosProblems/Erdos305.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 305.
https://www.erdosproblems.com/forum/thread/305

Informal authors:
- Michael N. Bleicher
- Paul Erdős
- Hisashi Yokota
- Yang P. Liu
- Mehtaab Sawhney

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos305.md
-/
/-
This file formalizes the affirmative resolution of Erdős Problem 305.

Informal authors:
- Michael N. Bleicher and Paul Erdős
- Hisashi Yokota
- Yang P. Liu and Mehtaab Sawhney

Formalization:
- OpenAI Codex

Primary references:
- https://combinatorica.hu/~p_erdos/1976-10.pdf
- https://doi.org/10.1016/0022-314X(88)90017-0
- https://arxiv.org/abs/2404.07113
-/

open _root_.Filter _root_.Real
open scoped BigOperators _root_.Topology

noncomputable section

/-- `a / b` has an Egyptian-fraction expansion by distinct positive
denominators, every one of which is at most `B`.  A `Finset` is equivalent
to the increasing-sequence formulation after sorting. -/
def HasBoundedExpansion (a b B : ℕ) : Prop :=
  ∃ E : Finset ℕ,
    0 ∉ E ∧
    (∀ n ∈ E, n ≤ B) ∧
    UnitFractions.rec_sum E = (a : ℚ) / b

/-- The least possible largest denominator in an Egyptian-fraction
expansion of `a / b`. -/
def D (a b : ℕ) : ℕ :=
  sInf {B : ℕ | HasBoundedExpansion a b B}

/-- The worst least denominator bound among the proper fractions with
denominator `b`. -/
def Dmax (b : ℕ) : ℕ :=
  (Finset.Ico 1 b).sup fun a ↦ D a b

/-- A displayed bounded expansion bounds the least possible largest
denominator. -/
lemma D_le_of_hasBoundedExpansion {a b B : ℕ}
    (h : HasBoundedExpansion a b B) : D a b ≤ B := by
  exact Nat.sInf_le h

/-- A uniform pointwise bound for all proper numerators bounds `Dmax`. -/
lemma Dmax_le {b B : ℕ}
    (h : ∀ a, 1 ≤ a → a < b → D a b ≤ B) : Dmax b ≤ B := by
  rw [Dmax]
  apply Finset.sup_le
  intro a ha
  simp only [Finset.mem_Ico] at ha
  exact h a ha.1 ha.2

/-! ## The already-formalized square-bound baseline

The unpadded form of the prime-power elimination developed for Erdős
Problem 285 gives the exact `S ^ 2` denominator bound for an `S`-smooth
rational.  This is the classical square loss that the Yokota and
Liu--Sawhney interval lemmas sharpen. -/

/-! ## Resolution of Problem 305 -/

/-- Erdős Problem 305 has an affirmative answer: uniformly over every
proper numerator `a`, the least possible largest denominator is at most
`b * (log b) ^ (1 + o(1))`, up to an absolute constant. -/
theorem erdos_305 :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ b : ℕ in atTop,
          (Dmax b : ℝ) ≤ C * b * (log b) ^ (1 + δ b) := by
  refine ⟨Scale.delta, Scale.delta_tendsto_zero, 8, by norm_num, ?_⟩
  filter_upwards [Assembly.eventually_uniform_expansion,
    Scale.eventually_cutoff_le_two_realScale,
    Scale.eventually_realScale_eq_rpow]
      with b hExpansion hcutoff hscale
  have hDmax : Dmax b ≤ 4 * b * Scale.cutoff b := by
    apply Dmax_le
    intro a ha hab
    obtain ⟨E, hsum, hE0, hEbound⟩ := hExpansion a ha hab
    exact D_le_of_hasBoundedExpansion ⟨E, hE0, hEbound, hsum⟩
  have hDmaxR : (Dmax b : ℝ) ≤ 4 * b * Scale.cutoff b := by
    exact_mod_cast hDmax
  calc
    (Dmax b : ℝ) ≤ 4 * b * Scale.cutoff b := hDmaxR
    _ ≤ 4 * b * (2 * Scale.realScale b) :=
      mul_le_mul_of_nonneg_left hcutoff (by positivity)
    _ = 8 * b * Scale.realScale b := by ring
    _ = 8 * b * Real.log (b : ℝ) ^ (1 + Scale.delta b) := by rw [hscale]

end

end

#print axioms erdos_305
-- 'Erdos305.erdos_305' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos305
