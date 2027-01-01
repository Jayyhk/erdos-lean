import Mathlib

namespace Erdos1214

/-
# Erdős Problem 1214

Let $x,y\geq 1$ be integers such that, for all $n\geq 1$, the set of primes dividing $x^{n}-1$ is
equal to set of primes dividing $y^n-1$. Must $x=y$?

Yes, as Corrales-Rodrigáñez and Schoof proved. `erdos_1214` shows that if $x, y \geq 1$ and, for
every $n \geq 1$, $x^n - 1$ and $y^n - 1$ have the same prime divisors, then $x = y$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1214.lean`), with Codex and
GPT-5.6 Sol as formal authors; the 15 modules forming its import closure, 14 of them from the
library `CebotarevDensity`, are flattened here in dependency order, with the upstream trust-base
print line and trailing `alias` removed. Proofs in one upstream module that
does not compile at plby's pinned Lean and Mathlib versions were repaired, changing tactic steps
only. No mathematical content is changed.

Declarations that `erdos_1214` does not depend on have been removed.
-/
/-! ### Upstream module `CebotarevDensity/ForMathlib/LogOneDivSubOne.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Limit lemmas for `log (1 / (s - 1))` near `s = 1`

Purely analytic limit facts about the function `s ↦ log (1 / (s - 1))` on a
right neighbourhood of `1`, together with the divergent-denominator squeeze
that drives them.

## Main results

* `tendsto_log_one_div_sub_one_atTop` — `log (1 / (s - 1))` diverges to `+∞`
  as `s ↓ 1`.
* `tendsto_ratio_one_of_div_atTop_pm_bounded` — a generic squeeze: if `g → +∞`
  and `f` agrees with `g` up to a two-sided additive bounded error, then
  `f s / g s → 1`.
* `tendsto_ratio_one_of_log_pm_bounded` — the `g = log (1 / (s - 1))`, `s ↓ 1`
  specialisation of the squeeze.

None of these mention number fields or Dirichlet density; they live in the
root namespace as candidates for upstreaming to mathlib.

## Implementation notes

The squeeze is stated in the elementary `∃ C, ∀ᶠ _ ≤ _` form rather than via
`Asymptotics.IsEquivalent`; it builds directly on
`tendsto_bdd_div_atTop_nhds_zero`. The same fact can be assembled from the
`IsEquivalent` API (`isLittleO_one_left_iff`, `IsLittleO.isEquivalent`,
`isEquivalent_iff_tendsto_one`); the elementary route keeps the hypotheses in
the shape Dirichlet-density callers already produce.
-/

noncomputable section

open _root_.Filter _root_.Topology

/-- `log(1/(s-1)) → +∞` as `s ↓ 1` — the divergence driving the density
asymptotics. -/
theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

/-- Generic squeeze over an arbitrary divergent denominator: if `g → +∞`
along a filter `l` and `f` agrees with `g` up to a two-sided additive
bounded error (eventually along `l`), then `f s / g s → 1`. The additive
bounded term washes out because the denominator blows up; no property of
the denominator beyond divergence is used. -/
theorem tendsto_ratio_one_of_div_atTop_pm_bounded
    {l : Filter ℝ} {g f : ℝ → ℝ} (hg : Tendsto g l atTop)
    (h_le : ∃ C : ℝ, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C : ℝ, ∀ᶠ s in l, g s - C ≤ f s) :
    Tendsto (fun s : ℝ ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower
  have h0 : Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  refine (add_zero (1 : ℝ) ▸ h0.const_add 1).congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with s h
  rw [add_div_eq_mul_add_div _ _ h.ne', one_mul, add_sub_cancel]

/-- Generic squeeze: if `f(s) = log(1/(s-1)) + bounded` on a right
neighbourhood of `1`, then `f(s) / log(1/(s-1)) → 1` as `s ↓ 1`. The
analytic content is just that `log(1/(s-1)) → ∞`, so the additive
bounded term washes out under division. The log-free statement is
`tendsto_ratio_one_of_div_atTop_pm_bounded`. -/
theorem tendsto_ratio_one_of_log_pm_bounded (f : ℝ → ℝ)
    (h_le : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), f s ≤ Real.log (1 / (s - 1)) + C)
    (h_lower : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) - C ≤ f s) :
    Tendsto (fun s : ℝ ↦ f s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) :=
  tendsto_ratio_one_of_div_atTop_pm_bounded tendsto_log_one_div_sub_one_atTop h_le h_lower

end
end

/-! ### Upstream module `CebotarevDensity/NumberFieldEulerProduct.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Generic number-field Euler-product infrastructure

The analytic number-field machinery for `ζ_K(s) = Σ_𝔞 N𝔞^{-s} = ∏_𝔭
(1 - N𝔭^{-s})^{-1}` and the per-prime-power decomposition used by
the Chebotarev cyclotomic and abelian cases.

Originally developed in `flt-regular-bernoulli`; portable to this
project unchanged (depends only on mathlib).
-/

noncomputable section

open NumberField
open scoped _root_.Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma idealNormMultiplicity_one : idealNormMultiplicity L 1 = 1 := by
  unfold idealNormMultiplicity
  have : Unique {I : NonzeroIdeal L // Ideal.absNorm I.1 = 1} :=
    { default := ⟨⟨⊤, by simp⟩, Ideal.absNorm_top⟩
      uniq := fun ⟨⟨I, hI⟩, hnorm⟩ ↦
        Subtype.ext (Subtype.ext (Ideal.absNorm_eq_one_iff.mp hnorm)) }
  exact Nat.card_unique

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

/-- The partial sums of the ideal-norm multiplicity counting function grow like `O(n)`: the number
of nonzero ideals of `𝓞 L` with norm `≤ n` is `∑_{k ≤ n} idealNormMultiplicity L k`, and
`NumberField.Ideal.tendsto_norm_le_div_atTop₀` says this count is asymptotic to `c · n`. -/
lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

/-! ### Sub-lemmas for `dedekindZeta_eq_tprod_primeIdeal`: the finite Euler-factor identity

The proof multiplies finitely many geometric series, one per prime `𝔭 ∈ S`, accumulating the
exponent of each `𝔭` into a vector `e : ↥S → ℕ`. The next two private lemmas implement the
inductive step: `insertPiEquiv` re-indexes exponent vectors over `insert a s` as a pair
`(e a, e|_s)`, and `prodInsertAttach` splits the corresponding product accordingly. -/

/-- Re-index exponent vectors on `insert a s` as `(value at a, restriction to s)`. -/
private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

/-- `∏_{i ∈ insert a s} g i ^ e i` splits off the factor at `a`, the rest re-indexed via
`insertPiEquiv`. -/
private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

/-! Sharifi, *Algebraic Number Theory*, Prop. 7.1.9 (p. 139), applied to ideals:

> "Let `S` be a finite set of prime numbers and `I_S` be the semigroup they generate. Then
> `∏_{p ∈ S} (1 − p^{-s})^{-1} = Σ_{n ∈ I_S} n^{-s}`."

For ideals, `I_S` is the multiplicative semigroup generated by the primes `𝔭 ∈ S`, i.e. the
ideals `∏_𝔭 𝔭^{e 𝔭}` indexed by exponent vectors `e : S →₀ ℕ`. The product of the geometric
Euler factors equals the sum over these exponent vectors; `absNorm_prod_pow_of_primeIdeal`
identifies the summand with the ideal norm `N(∏_𝔭 𝔭^{e 𝔭})^{-s}`.
-/

/-- Combinatorial heart of the finite Euler-factor identity: for `‖g i‖ < 1`,
`∏ i ∈ s, (1 - g i)⁻¹` is the norm-summable `tsum` over exponent vectors of `∏ i, g i ^ e i`. -/
private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

/-- `∏ i ∈ S, (m i : ℂ) ^ z = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z`. -/
private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

/-- For `1 < Re s`, the ratio `N𝔭^{-s}` of a nonzero prime ideal has norm `< 1` (since `N𝔭 ≥ 2`). -/
lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

/-- The norm of `∏_𝔭 𝔭^{e 𝔭}` factors as `∏_𝔭 (N𝔭)^{e 𝔭}`. -/
theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

/-- `∏_𝔭 N𝔭^{-(e 𝔭)·s} = (N(∏_𝔭 𝔭^{e 𝔭}))^{-s}`. -/
theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

/-! ### Sub-lemmas for `dedekindZeta_eq_tprod_primeIdeal`: the `S ↑ ⊤` limit (Sharifi 7.1.12)

Following Sharifi 7.1.12 (p. 140), the prime-ideal Euler product is the limit, over an
increasing finite set `S` of prime ideals, of the finite Euler products
`∏_{𝔭 ∈ S} (1 - N𝔭^{-s})^{-1}`. By `prod_eulerFactor_eq_tsum_exponentVector` and
`prod_absNorm_cpow_eq_absNorm_prod_pow_cpow`, the finite product is the Dirichlet partial sum
`∑_𝔞 N𝔞^{-s}` over the ideals `𝔞 = ∏_𝔭 𝔭^{e 𝔭}` divisible only by primes in `S`. The exponent
map `e ↦ ∏_𝔭 𝔭^{e 𝔭}` is injective with range exactly those `S`-factored ideals
(`UniqueFactorizationMonoid.factorization` of ideals); as `S ↑ ⊤` every nonzero ideal is
eventually captured, so the partial sums tend to `∑_𝔞 N𝔞^{-s} = ζ_K(s)`. -/

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

/-- For `1 < Re s`, `∑_𝔞 N𝔞^{-s}` over nonzero ideals of `𝓞 L` has sum `ζ_K(s)`. -/
theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in the factorization of `𝔭 ^ n` is `n` if `𝔮 = 𝔭`, else `0`. -/
private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in `∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` is `∑_{𝔭 ∈ S} factorization (𝔭^{e 𝔭}) 𝔮`. -/
private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in `∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` is `e 𝔮` if `𝔮 ∈ S`, else `0`. -/
private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in
/-- The normalized prime factors of `𝔞` as a `Finset` of nonzero prime ideals. -/
private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in
/-- Every normalized prime factor `p` of `𝔞` is realised by an element of `primeFactorsOf 𝔞`. -/
private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

/-! ### Weighted prime-ideal Euler product

A completely-multiplicative weight `w : Ideal (𝓞 L) → ℂ` with `‖w 𝔞‖ ≤ 1` twists the
prime-ideal Euler product into the weighted Dirichlet series
`Σ_𝔞 w(𝔞) N𝔞^{-s} = ∏_𝔭 (1 - w(𝔭) N𝔭^{-s})^{-1}`. With `w = 1` this is
`dedekindZeta_eq_tprod_primeIdeal`; the χ-twist `w = galoisCharacterOnIdeal K L χ` powers the
abelian Euler product (Sharifi 7.1.18). The proof mirrors the `w = 1` case verbatim, carrying
the multiplicative weight through the finite-`S` partial product and the `S ↑ ⊤` limit. -/

omit [NumberField L] in
/-- A completely-multiplicative weight `w` is multiplicative on prime-power products:
`w(∏_𝔭 𝔭^{e 𝔭}) = ∏_𝔭 w(𝔭)^{e 𝔭}`. The exponent is indexed over the subtype `S` to match
`prod_absNorm_cpow_eq_absNorm_prod_pow_cpow`. -/
private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

/-- The weighted finite Euler-factor identity: for the ratio `g 𝔭 = w(𝔭) N𝔭^{-s}`, the finite
product `∏_{𝔭 ∈ S} (1 - g 𝔭)⁻¹` is the Dirichlet partial sum `∑_𝔞 w(𝔞) N𝔞^{-s}` over the
`S`-factored ideals `𝔞 = ∏_𝔭 𝔭^{e 𝔭}`. -/
private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in
/-- **Weighted prime-ideal Euler product**: for a completely-multiplicative weight `w` with
`‖w 𝔞‖ ≤ 1` and `1 < Re s`,
`∑_𝔞 w(𝔞) N𝔞^{-s} = ∏_𝔭 (1 - w(𝔭) N𝔭^{-s})^{-1}` over the nonzero prime ideals. This is the
`w`-twisted analogue of `dedekindZeta_eq_tprod_primeIdeal` (Sharifi 7.1.18). -/
theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in
/-- **Prime-ideal Euler product** (Sharifi, *Algebraic Number Theory*, Theorem 7.1.12,
p. 140): for `1 < Re s`, `ζ_K(s) = ∏_𝔭 (1 - N𝔭^{-s})^{-1}` over the nonzero prime ideals. -/
theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

/-- For real `s > 1`, `ζ_K(s)` is a positive real (Sharifi Def 7.1.11, p. 140). -/
theorem dedekindZeta_re_pos_of_one_lt (s : ℝ) (hs : 1 < s) :
    0 < (NumberField.dedekindZeta L (s : ℂ)).re := by
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  set g : ℕ → ℝ := fun n ↦ (idealNormMultiplicity L n : ℝ) * (n : ℝ) ^ (-s) with hg
  have key : ∀ n : ℕ,
      (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) = ((g n : ℝ) : ℂ) := by
    intro n
    have hcast : ((n : ℝ) ^ (-s) : ℝ) = ((n : ℂ) ^ (-(s : ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]
      norm_cast
    rw [hg]
    push_cast [hcast]
    ring
  have hsumC : Summable
      fun n : ℕ ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) :=
    (summable_idealNormMultiplicity_mul_cpow_neg L hs').of_norm
  have hsumR : Summable g := Complex.summable_ofReal.mp (by simpa only [key] using hsumC)
  have hre : (NumberField.dedekindZeta L (s : ℂ)).re = ∑' n : ℕ, g n := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs']
    simp_rw [key]
    rw [Complex.re_tsum (by simpa only [key] using hsumC)]
    simp
  rw [hre]
  refine hsumR.tsum_pos (fun n ↦ ?_) 1 ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [hg]
    simp [idealNormMultiplicity_one]

end NumberFieldEulerProduct

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/Density.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Dirichlet density of a set of prime ideals

For a number field `K`, the Dirichlet density of a set `S` of prime ideals of `𝓞 K` is, when it
exists,

  δ(S) = lim_{s → 1⁺} ( Σ_{𝔭 ∈ S} N𝔭^{-s} ) / ( Σ_𝔭 N𝔭^{-s} ),

with both sums running over nonzero prime ideals. The denominator is asymptotic to
`log (s - 1)^{-1}` as `s ↓ 1` (Sharifi, *Algebraic Number Theory*, §7.1.12; `docs/algnum.pdf`).

## Main definitions

* `Chebotarev.primeIdealZetaSum` — the partial Dirichlet series `Σ_{𝔭 ∈ S} N𝔭^{-s}`.
* `Chebotarev.HasDirichletDensity` — `S` has Dirichlet density `δ`.
* `Chebotarev.HasUpperDirichletDensity`, `Chebotarev.HasLowerDirichletDensity` — `limsup` /
  `liminf` variants used in the Chebotarev sandwich argument (Sharifi 7.2.2 Step 2).

## References

* Sharifi, *Algebraic Number Theory*, §7.1.13 (`docs/algnum.pdf`).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem* (`docs/cheb.pdf`).
-/

noncomputable section

open _root_.Filter NumberField _root_.Topology _root_.Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

/-- Partial Dirichlet series `Σ_{𝔭 ∈ S} N𝔭^{-s}` over nonzero prime ideals `𝔭` of `𝓞 K`
lying in the set `S`. -/
def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

/-- Equation lemma unfolding `primeIdealZetaSum` to its defining `tsum`. -/
theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

/-- The Dirichlet density of a set `S` of prime ideals of `𝓞 K` is `δ` when the ratio of partial
sums tends to `δ` as `s ↓ 1`.

Sharifi 7.1.13: `δ(S) = lim_{s → 1⁺} (Σ_{𝔭 ∈ S} N𝔭^{-s}) / (Σ_𝔭 N𝔭^{-s})`. -/
def HasDirichletDensity (S : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto
    (fun s : ℝ ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) (𝓝 δ)

/-- Lower Dirichlet density (`liminf` of the ratio). See `HasUpperDirichletDensity` for the
convention note: this matches Sharifi's `δ_inf` notation despite Sharifi's labelling inversion. -/
def HasLowerDirichletDensity (S : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  liminf
    (fun s : ℝ ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) = δ

/-- The Dirichlet density of the empty set is `0`. -/
theorem hasDirichletDensity_empty :
    HasDirichletDensity (∅ : Set (Ideal (𝓞 K))) 0 := by
  have : IsEmpty {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (∅ : Set (Ideal (𝓞 K))) ∧
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := ⟨(·.2.1)⟩
  simpa only [HasDirichletDensity, primeIdealZetaSum_def, tsum_empty, zero_div]
    using tendsto_const_nhds

/-- Over the nonzero ideals of `𝓞 K`, the series `Σ_I N(I)^{-s}` is summable for `1 < s`. -/
private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by simp

/-- Over the nonzero prime ideals of `𝓞 K` lying in any set `S`, the series `Σ_𝔭 N𝔭^{-s}` is
summable for `1 < s`. -/
theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective
    (i := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)).congr fun _ ↦ rfl

/-- The partial Dirichlet series is nonnegative. -/
private theorem primeIdealZetaSum_nonneg (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    0 ≤ primeIdealZetaSum S s :=
  tsum_nonneg fun _ ↦ by positivity

/-- The partial Dirichlet series over `S` is bounded above by the one over all primes, for
`1 < s`. -/
private theorem primeIdealZetaSum_le_univ {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum S s ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  refine (summable_prime_absNorm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, mem_univ _, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs)

/-- The partial Dirichlet series over `S ⊆ T` is bounded above by the one over `T`, for
`1 < s`. -/
theorem primeIdealZetaSum_le_of_subset {T : Set (Ideal (𝓞 K))} (hST : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum S s ≤ primeIdealZetaSum T s := by
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  refine (summable_prime_absNorm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, hST 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summable_prime_absNorm_rpow T hs)

/-- For disjoint `S` and `T`, the partial Dirichlet series over `S ∪ T` splits as the sum of those
over `S` and `T`, for `1 < s`. -/
theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

/-- The partial Dirichlet series over the empty set is `0`. -/
theorem primeIdealZetaSum_empty (s : ℝ) : primeIdealZetaSum (∅ : Set (Ideal (𝓞 K))) s = 0 := by
  have : IsEmpty {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (∅ : Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    ⟨(·.2.1)⟩
  rw [primeIdealZetaSum_def, tsum_empty]

/-- The partial Dirichlet series over a `Finset`-indexed pairwise-disjoint family `⋃ i ∈ t, g i`
splits as the finite sum `∑ i ∈ t, primeIdealZetaSum (g i)`, for `1 < s`. -/
theorem primeIdealZetaSum_biUnion_of_pairwiseDisjoint {ι : Type*} (t : Finset ι)
    (g : ι → Set (Ideal (𝓞 K))) (hg : (t : Set ι).PairwiseDisjoint g) {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum (⋃ i ∈ t, g i) s = ∑ i ∈ t, primeIdealZetaSum (g i) s := by
  classical
  induction t using Finset.induction with
  | empty => simp [primeIdealZetaSum_empty]
  | insert a t ha ih =>
      have hdisj : Disjoint (g a) (⋃ i ∈ t, g i) :=
        disjoint_iUnion₂_right.2 fun i hi ↦
          hg (t.mem_insert_self a) (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
      rw [Finset.set_biUnion_insert, primeIdealZetaSum_union_of_disjoint hdisj hs,
        Finset.sum_insert ha, ih (hg.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

/-- If `S` contains every nonzero prime ideal of `𝓞 K`, then its partial Dirichlet series agrees
with the one over `univ`. -/
theorem primeIdealZetaSum_eq_univ_of_forall_prime_mem
    (hS : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ S) (s : ℝ) :
    primeIdealZetaSum S s = primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  let e : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (univ : Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    Equiv.subtypeEquivRight fun 𝔭 ↦
      ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hS 𝔭 h.2.1 h.2.2, h.2⟩⟩
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← e.tsum_eq (fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

/-- The density ratio `Σ_S / Σ_univ` is bounded below (it is everywhere nonnegative). -/
private theorem isBoundedUnder_ge_primeIdealZetaSum_ratio (S : Set (Ideal (𝓞 K))) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (1 : ℝ))
      (fun s ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s) :=
  isBoundedUnder_of ⟨0, fun s ↦ div_nonneg (primeIdealZetaSum_nonneg S s)
    (primeIdealZetaSum_nonneg univ s)⟩

/-- The density ratio `Σ_S / Σ_univ` is eventually at most `1` as `s ↓ 1`, since `Σ_S ≤ Σ_univ`
and the denominator is nonnegative. -/
private theorem eventually_primeIdealZetaSum_ratio_le_one (S : Set (Ideal (𝓞 K))) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin] with s hs using
    div_le_one_of_le₀ (primeIdealZetaSum_le_univ hs) (primeIdealZetaSum_nonneg univ s)

/-- The lower Dirichlet density extracted from `HasDirichletDensity`. -/
theorem HasDirichletDensity.hasLower (h : HasDirichletDensity S δ) :
    HasLowerDirichletDensity S δ :=
  h.liminf_eq

/-- The Dirichlet density of a disjoint union is the sum of the densities. -/
theorem HasDirichletDensity.union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T)
    {ε : ℝ} (hS : HasDirichletDensity S δ) (hT : HasDirichletDensity T ε) :
    HasDirichletDensity (S ∪ T) (δ + ε) := by
  rw [HasDirichletDensity] at hS hT ⊢
  refine (hS.add hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeIdealZetaSum_union_of_disjoint hDisj hs, add_div]

/-- Monotonicity of the lower density under inclusion. -/
theorem HasLowerDirichletDensity.mono {T : Set (Ideal (𝓞 K))} (hST : S ⊆ T) {ε : ℝ}
    (hS : HasLowerDirichletDensity S δ) (hT : HasLowerDirichletDensity T ε) :
    δ ≤ ε := by
  rw [HasLowerDirichletDensity] at hS hT
  rw [← hS, ← hT]
  refine liminf_le_liminf ?_ (isBoundedUnder_ge_primeIdealZetaSum_ratio S)
    (isCoboundedUnder_ge_of_eventually_le (x := 1) _
      (eventually_primeIdealZetaSum_ratio_le_one T))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_of_subset hST hs)
    (primeIdealZetaSum_nonneg univ s)

/-! ### Sub-lemmas for `primeIdealZetaSum_univ_tendsto_log`

Following Sharifi 7.1.12 proof (p. 140, *Algebraic Number Theory*). The source's argument decomposes
into:

(i) Euler-product identity `ζ_K = ∏(1 - N𝔭^{-s})^{-1}` on `Re s > 1` (Sharifi 7.1.12 statement).
(ii) `log ζ_K(s) ~ Σ_𝔭 N𝔭^{-s}` as the principal term, with the higher-power tail `Σ_{k≥2,𝔭}
    N𝔭^{-ks}/k` bounded on `Re s > 1/2` (Sharifi 7.1.12 proof: "log ζ_K(s) ~ Σ_𝔭 N𝔭^{-s}").
(iii) `log ζ_K(s) ~ log(1/(s-1))` from the simple pole of `ζ_K` at `s=1` (mathlib:
    `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`).
-/

variable (K)

/-- Over the nonzero prime ideals of `𝓞 K` (the 2-part subtype, no ambient set), the series
`Σ_𝔭 N𝔭^{-s}` is summable for `1 < s`. -/
private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨(⟨mem_univ _, ·⟩), And.right⟩).injective).congr fun _ ↦ rfl

/-- A nonzero prime ideal of `𝓞 K` has absolute norm at least `2`. -/
private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  mod_cast (Nat.two_le_iff _).2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩

/-- For a nonzero prime `𝔭` and `1 < s`, the Euler factor `N𝔭^{-s}` is strictly less than `1`. -/
private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_absNorm_of_prime K hp hne]) (by linarith)

/-- Per-prime termwise bound for the higher-power tail. For `1 < s` and a nonzero prime `𝔭`, the
geometric term `N𝔭^{-2s}/(1 - N𝔭^{-s})` is dominated by `2·N𝔭^{-2}`. -/
private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul hinv_le hexp (by positivity) (by positivity)

/-- Sharifi 7.1.12 proof (p. 140), bounded tail step. The geometric higher-power tail `Σ_𝔭
N𝔭^{-2s}/(1 - N𝔭^{-s}) = Σ_{𝔭, k≥2} N𝔭^{-ks}` is bounded on a right neighbourhood of `s = 1` (in
fact on `Re s > 1/2`). It dominates the weighted Euler-product log-tail `Σ_{𝔭, k≥2} N𝔭^{-ks}/k`, so
bounding it suffices for the source's "`log ζ_K(s) ~ Σ_𝔭 N𝔭^{-s}`". -/
theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  exact ((Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound
    hsummable_rhs).trans_eq tsum_mul_left

/-- The partial Dirichlet sum over `univ`, re-indexed over the bare nonzero-prime subtype. -/
private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, And.right⟩).tsum_eq _]
  rfl

/-- For a nonzero prime `𝔭` and `1 < s`, the Euler-factor denominator `1 - N𝔭^{-s}` is positive. -/
private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) :=
  sub_pos.mpr (absNorm_rpow_neg_lt_one K hp hne hs)

/-- For `0 ≤ x < 1`, `0 ≤ -log(1 - x) - x ≤ x²/(1 - x)`. -/
private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith); linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one,
    abs_of_nonneg hx0] at key
  linarith [(abs_le.mp key).1]

/-- For `1 < s`, the factor logs `-log(1 - N𝔭^{-s})` are summable over nonzero primes. -/
private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) :=
  ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun _ ↦ rfl

/-- For real `s > 1`, `log ζ_K(s) = Σ_𝔭 -log(1 - N𝔭^{-s})` (Sharifi 7.1.12, p. 140). -/
private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) :=
    (summable_neg_log_one_sub_absNorm_rpow K hs).congr fun 𝔭 ↦ by rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

/-- The remainder `Σ_𝔭 (-log(1 - N𝔭^{-s}) - N𝔭^{-s})` is bounded near `s = 1` (Sharifi 7.1.12). -/
private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h :=
    Summable.of_nonneg_of_le
      (fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le)
      (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  exact (hsummf.tsum_le_tsum hfle hsummh).trans hs_tail

/-- Euler-product-log identity: `log ζ_K(s) = Σ_𝔭 N𝔭^{-s} + O(1)` as `s ↓ 1`
(Sharifi 7.1.12, p. 140). -/
theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

/-- Sharifi 7.1.12 proof (p. 140), simple-pole identity: `log ζ_K(s) = log(1/(s-1)) + O(1)` as
`s ↓ 1`, from the simple pole of `ζ_K` at `s=1` (mathlib's
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`). -/
theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

/-- Sharifi 7.1.12 proof (p. 140), lower bound: `log(1/(s-1)) - C ≤ Σ_𝔭 N𝔭^{-s}`. -/
theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

/-- Sharifi 7.1.12 proof (p. 140), upper bound: `Σ_𝔭 N𝔭^{-s} ≤ log(1/(s-1)) + C'`. -/
theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

/-- **Sharifi 7.1.12**, *Algebraic Number Theory*, p. 140.

The denominator `Σ_𝔭 N𝔭^{-s}` is asymptotic to `log(1/(s-1))` as `s ↓ 1`. This is the analytic
ingredient that makes the Dirichlet-density definition robust under the L-function comparisons in
the Chebotarev proof. -/
theorem primeIdealZetaSum_univ_tendsto_log :
    Tendsto
      (fun s : ℝ ↦ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) :=
  tendsto_ratio_one_of_log_pm_bounded _
    (primeIdealZetaSum_le_log_plus_bounded K)
    (log_minus_bounded_le_primeIdealZetaSum K)

/-- The full prime-ideal zeta sum diverges to `+∞` as `s ↓ 1` (it is asymptotic to
`log(1/(s-1)) → ∞`). -/
theorem primeIdealZetaSum_univ_tendsto_atTop :
    Tendsto (primeIdealZetaSum (univ : Set (Ideal (𝓞 K)))) (𝓝[>] 1) atTop := by
  have hL := tendsto_log_one_div_sub_one_atTop
  have hhalf : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / (s - 1))) (𝓝[>] 1) atTop :=
    hL.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hhalf
  filter_upwards [(primeIdealZetaSum_univ_tendsto_log K).eventually
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), hL.eventually_gt_atTop 0] with s hs hpos
  exact ((lt_div_iff₀ hpos).mp hs).le

/-- For a finite set `S`, the partial sum `Σ_{𝔭 ∈ S} N𝔭^{-s}` is bounded above by the
number of qualifying primes: there are finitely many terms and each `N𝔭^{-s} ≤ 1`
for `s > 0` (since `N𝔭 ≥ 1`). -/
theorem primeIdealZetaSum_le_card_of_finite (hS : S.Finite)
    {s : ℝ} (hs : 0 < s) :
    primeIdealZetaSum S s ≤
      Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := by
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    (hS.subset fun _ hx ↦ hx.1).to_subtype
  have : Fintype {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := Fintype.ofFinite _
  rw [primeIdealZetaSum_def, tsum_fintype, Nat.card_eq_fintype_card]
  calc ∑ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
      ≤ ∑ _𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (1 : ℝ) := by
        refine Finset.sum_le_sum fun 𝔭 _ ↦ Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.2.2.2)
    _ = (Fintype.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} : ℝ) := by simp

/-- **Squeeze to zero density from a constant numerator bound.** If the partial sum `Σ_{𝔭 ∈ U} N𝔭⁻ˢ`
is bounded above by a fixed constant `C` for all `s` near `1` (from the right), then the density
ratio `Σ_U / Σ_univ → 0`, since the denominator `→ ∞`. This is the common engine behind
`hasDirichletDensity_of_finite` (where `C = |U|`) and the degree-`≥ 2` / ramified tail bound in the
Chebotarev fixed-field reduction. -/
theorem tendsto_primeIdealZetaSum_div_univ_zero_of_le_const (U : Set (Ideal (𝓞 K))) (C : ℝ)
    (hbd : ∀ᶠ s in 𝓝[>] (1 : ℝ), primeIdealZetaSum U s ≤ C) :
    Tendsto (fun s : ℝ ↦ primeIdealZetaSum U s
      / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s) (𝓝[>] 1) (𝓝 0) := by
  have hUniv := primeIdealZetaSum_univ_tendsto_atTop K
  have hUnivPos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s :=
    hUniv.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ 0)
    (h := fun s ↦ C / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    tendsto_const_nhds (tendsto_const_nhds.div_atTop hUniv) ?_ ?_
  · filter_upwards [hUnivPos] with s hpos
    exact div_nonneg (primeIdealZetaSum_nonneg U s) hpos.le
  · filter_upwards [hUnivPos, hbd] with s hpos hle
    exact div_le_div_of_nonneg_right hle hpos.le

/-- **Density of a finite set of primes is `0`** (Sharifi 7.1.13). The numerator `Σ_{𝔭 ∈ S} N𝔭^{-s}`
is bounded (finitely many terms, each `≤ 1`) while the denominator `Σ_𝔭 N𝔭^{-s} → ∞`, so the ratio
`→ 0`. -/
theorem hasDirichletDensity_of_finite (hS : S.Finite) :
    HasDirichletDensity S 0 :=
  tendsto_primeIdealZetaSum_div_univ_zero_of_le_const K S _
    (eventually_nhdsWithin_of_forall fun _ hs ↦
      primeIdealZetaSum_le_card_of_finite K hS (zero_lt_one.trans hs))

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/Frobenius.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/

/-!
# Frobenius element of a Galois extension of number fields

For a Galois extension `L/K` of number fields and a prime `𝔓` of `𝓞 L` that
is unramified over its image `𝔭 = 𝔓 ∩ 𝓞 K`, the Frobenius automorphism
`Frob 𝔓 ∈ Gal(L/K)` is the unique element of the decomposition group whose
action on `𝓞 L / 𝔓` is the `N𝔭`-th power. As `𝔓` ranges over the primes of
`𝓞 L` above a fixed `𝔭`, the Frobenius elements form a single conjugacy
class in `Gal(L/K)`. This conjugacy class is the *Frobenius substitution* of
`𝔭` and is the object whose distribution Chebotarev describes.

The mathlib counterpart `ValuationSubring.decompositionSubgroup`
(`Mathlib.RingTheory.Valuation.RamificationGroup`) is defined for valuation
subrings of `L`, not for prime ideals of `𝓞 L`; we restate using ideals,
exploiting the `Pointwise` action `Ideal.pointwiseDistribMulAction`.

## Main definitions and results

* `Chebotarev.UnramifiedIn` states that `𝔭` is unramified in `L`.
* `Chebotarev.frobeniusClass` is the conjugacy class of
  Frobenius elements above a prime `𝔭` of `K`.
* `Chebotarev.finite_badPrimes` proves finiteness of the primes whose norm is not coprime to a
  fixed natural number.

The Frobenius automorphism itself is mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓`,
characterised among elements of `Gal(L/K)` by `IsArithFrobAt (𝓞 K) · 𝔓`; this
file does not wrap it.

## References

* Sharifi, *Algebraic Number Theory*, §2.6 (decomposition groups) and §7.2
  (`docs/algnum.pdf`).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, §3 (the
  Frobenius substitution) (`docs/cheb.pdf`).
-/

noncomputable section

open NumberField
open scoped Pointwise

namespace Chebotarev

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- A prime of `𝓞 K` is unramified in `L` if it is nonzero and every maximal prime above it
is unramified over `𝓞 K`. -/
@[nolint unusedArguments]
def UnramifiedIn [IsGalois K L] (𝔭 : Ideal (𝓞 K)) : Prop :=
  𝔭 ≠ ⊥ ∧
    ∀ (𝔓 : Ideal (𝓞 L)) (_ : 𝔓.IsMaximal),
      𝔓.LiesOver 𝔭 → Algebra.IsUnramifiedAt (𝓞 K) 𝔓

/-- A prime of `𝓞 L` with ramification index `1` over its image in `𝓞 K` is nonzero. -/
theorem ne_bot_of_ramificationIdx_eq_one
    {𝔓 : Ideal (𝓞 L)}
    (hunr : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1) : 𝔓 ≠ ⊥ := by
  rintro rfl
  simp only [Ideal.under_bot, Ideal.ramificationIdx'_bot, zero_ne_one] at hunr

/-- An unramified prime is nonzero. -/
theorem UnramifiedIn.ne_bot [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) : 𝔭 ≠ ⊥ :=
  hunr.1

/-- A nonzero prime `𝔭` of `𝓞 K` has at least one prime `𝔓` of `𝓞 L` lying
over it, and any such `𝔓` is nonzero. -/
theorem exists_prime_liesOver
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hnz : 𝔭 ≠ ⊥) :
    ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥ := by
  obtain ⟨𝔓, hp, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) 𝔭 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  have : 𝔓.LiesOver 𝔭 := ⟨hcomap.symm⟩
  exact ⟨𝔓, hp, ⟨hcomap.symm⟩, Ideal.ne_bot_of_liesOver_of_ne_bot hnz 𝔓⟩

variable [NumberField K] [NumberField L]

/-- For a prime `𝔓` of `𝓞 L` lying over an unramified prime `𝔭` of `𝓞 K`,
the ramification index `e(𝔓 ∣ 𝔭)` equals `1`. -/
theorem UnramifiedIn.ramificationIdx_eq_one [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP : 𝔓.LiesOver 𝔭) : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1 := by
  have := hP
  have h𝔓 : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) h𝔓
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 := hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal h𝔓) hP
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- The residue ring at a prime above an unramified prime is finite. -/
theorem UnramifiedIn.finite_quotient [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP : 𝔓.LiesOver 𝔭) : Finite (𝓞 L ⧸ 𝔓) :=
  Ideal.finiteQuotientOfFreeOfNeBot 𝔓
    (ne_bot_of_ramificationIdx_eq_one K L (UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hP))

/-- The inertia group at a prime of ramification index one is trivial. -/
theorem inertiaGroup_trivial_of_unramified [IsGalois K L]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunr : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1) :
    Ideal.inertia Gal(L/K) 𝔓 = ⊥ := by
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hunr
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    let : Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
    let : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  haveI : Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ hpbot
  have hcard :
      Nat.card (Ideal.inertia Gal(L/K) 𝔓) =
        Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) (𝔓.under (𝓞 K)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 Gal(L/K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  rw [Subgroup.eq_bot_iff_card, hcard, hunr]

/-- The Galois group acts faithfully on `𝓞 L`. -/
private instance faithfulSMul_galois [IsGalois K L] : FaithfulSMul Gal(L/K) (𝓞 L) :=
  IsGaloisGroup.faithful (𝓞 K)

/-- Any arithmetic Frobenius element at an unramified prime equals the canonical one. -/
theorem eq_arithFrobAt_of_isArithFrobAt [IsGalois K L]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [Finite (𝓞 L ⧸ 𝔓)]
    [Algebra.IsUnramifiedAt (𝓞 K) 𝔓]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    σ = arithFrobAt (𝓞 K) Gal(L/K) 𝔓 :=
  MulSemiringAction.toAlgHom_injective (𝓞 K) (𝓞 L) <|
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) 𝔓.primeCompl_le_nonZeroDivisors

/-- Arithmetic Frobenius elements at primes above the same unramified prime are conjugate. -/
@[nolint unusedArguments]
theorem isConj_of_isArithFrobAt [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (σ σ' : Gal(L/K)) (𝔓 𝔓' : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓'.IsPrime]
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) (hσ' : IsArithFrobAt (𝓞 K) σ' 𝔓')
    (hP : 𝔓.LiesOver 𝔭) (hP' : 𝔓'.LiesOver 𝔭) :
    IsConj σ σ' := by
  have := hP
  have := hP'
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  have : Finite (𝓞 L ⧸ 𝔓') := UnramifiedIn.finite_quotient K L hunr 𝔓' hP'
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) hP
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓' :=
    hunr.2 𝔓'
      (‹𝔓'.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓')) hP'
  rw [eq_arithFrobAt_of_isArithFrobAt K L 𝔓 σ hσ,
    eq_arithFrobAt_of_isArithFrobAt K L 𝔓' σ' hσ']
  exact isConj_arithFrobAt (𝓞 K) Gal(L/K) 𝔓 𝔓' (hP.over.symm.trans hP'.over)

/-- The arithmetic Frobenius elements above an unramified prime define one conjugacy class. -/
theorem exists_frobeniusClass [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭) :
    ∃ C : ConjClasses Gal(L/K),
      ∀ (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
        (_ : IsArithFrobAt (𝓞 K) σ 𝔓) (_ : 𝔓.LiesOver 𝔭),
        C = ConjClasses.mk σ := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := hp₀
  have : Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo₀
  refine ⟨ConjClasses.mk (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀), fun σ 𝔓 _ hσ hP ↦ ?_⟩
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr <|
    isConj_of_isArithFrobAt K L 𝔭 hunr (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) σ 𝔓₀ 𝔓
      (hσ := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) (hσ' := hσ)
      (hP := hlo₀) (hP' := hP)

/-- The Frobenius conjugacy class of a prime, with the trivial class as a default value. -/
def frobeniusClass [IsGalois K L] (𝔭 : Ideal (𝓞 K)) : ConjClasses Gal(L/K) :=
  open Classical in
  if h : 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 then
    have := h.1
    (exists_frobeniusClass K L 𝔭 h.2).choose
  else
    ConjClasses.mk 1

/-- `frobeniusClass K L 𝔭` is the conjugacy class of any arithmetic Frobenius `σ`
(`IsArithFrobAt (𝓞 K) σ 𝔓`) at any prime `𝔓` of `𝓞 L` above `𝔭`. -/
theorem frobeniusClass_eq_mk_of_isArithFrobAt [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hσ : IsArithFrobAt (𝓞 K) σ 𝔓)
    (hP : 𝔓.LiesOver 𝔭) :
    frobeniusClass K L 𝔭 = ConjClasses.mk σ := by
  rw [frobeniusClass, dif_pos ⟨‹𝔭.IsPrime›, hunr⟩]
  exact (exists_frobeniusClass K L 𝔭 hunr).choose_spec σ 𝔓 hσ hP

/-- The order of an arithmetic Frobenius at an unramified prime is its residue degree. -/
theorem orderOf_eq_finrank_of_isArithFrobAt
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1)
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    orderOf σ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L h
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    Ideal.ramificationIdx_eq_one_iff.mp
      ((Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot).symm.trans h)
  rw [eq_arithFrobAt_of_isArithFrobAt K L 𝔓 σ hσ]
  let : Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot (𝔓.under (𝓞 K)) hpbot
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    IsGalois.to_isSeparable
  have : Algebra.IsAlgebraic (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    Algebra.IsAlgebraic.of_finite _ _
  let : Fintype (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Fintype.ofFinite _
  set g₀ : MulAction.stabilizer Gal(L/K) 𝔓 :=
    ⟨arithFrobAt (𝓞 K) Gal(L/K) 𝔓,
      IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) 𝔓⟩ with hg₀
  have hres :
      Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀ =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hg₀, Ideal.Quotient.stabilizerHom_apply,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    exact (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).mk_apply b
  have hinj :
      Function.Injective (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K)) := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    show (Ideal.inertia Gal(L/K) 𝔓).subgroupOf (MulAction.stabilizer Gal(L/K) 𝔓) = ⊥
    rw [inertiaGroup_trivial_of_unramified K L 𝔓 h, Subgroup.bot_subgroupOf]
  calc
    orderOf (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) = orderOf g₀ := by
      rw [hg₀, Subgroup.orderOf_mk]
    _ = orderOf (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀) :=
        (orderOf_injective _ hinj g₀).symm
    _ = orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓)) := by rw [hres]
    _ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _

/-- The number of primes above `𝔭` times their residue degree equals `|Gal(L/K)|`. -/
@[nolint unusedArguments]
theorem card_primesAbove_mul_finrank_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (𝔓₀ : Ideal (𝓞 L)) [𝔓₀.IsPrime] (hlo : 𝔓₀.LiesOver 𝔭) :
    Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * Module.finrank (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) =
      Nat.card Gal(L/K) := by
  have hpbot : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have he : Ideal.ramificationIdx' (𝔓₀.under (𝓞 K)) 𝔓₀ = 1 :=
    UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓₀ hlo
  have hP0bot : 𝔓₀ ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L he
  have hunder : 𝔓₀.under (𝓞 K) = 𝔭 := hlo.over.symm
  have hp_under_bot : 𝔓₀.under (𝓞 K) ≠ ⊥ := hunder ▸ hpbot
  have : 𝔓₀.IsMaximal := ‹𝔓₀.IsPrime›.isMaximal hP0bot
  have : (𝔓₀.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓₀.under (𝓞 K)).IsPrime).isMaximal hp_under_bot
  have : Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) := by
    let : Field (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) := Ideal.Quotient.field _
    let : Field (𝓞 L ⧸ 𝔓₀) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  haveI : Finite (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hp_under_bot
  have H :=
    Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
      (G := Gal(L/K)) (𝔓₀.under (𝓞 K)) 𝔓₀
  rw [inertiaGroup_trivial_of_unramified K L 𝔓₀ he, Subgroup.card_bot, mul_one,
      ← Ideal.inertiaDeg'_eq_inertiaDeg (𝔓₀.under (𝓞 K)) 𝔓₀,
      Ideal.inertiaDeg'_algebraMap (𝔓₀.under (𝓞 K)) 𝔓₀] at H
  have hset : (𝔓₀.under (𝓞 K)).primesOver (𝓞 L)
      = {𝔓 : Ideal (𝓞 L) | 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := by
    ext 𝔓
    refine ⟨fun ⟨hp, hlo'⟩ ↦ ?_, fun ⟨hp, hlo', _⟩ ↦ ?_⟩
    · have := hlo'
      exact ⟨hp, hunder ▸ hlo', Ideal.ne_bot_of_liesOver_of_ne_bot hp_under_bot 𝔓⟩
    · exact ⟨hp, hunder ▸ hlo'⟩
  rwa [hset, ← Nat.card_coe_set_eq] at H

/-- The residue degree at an unramified prime with Frobenius class `[σ]` equals `orderOf σ`. -/
theorem finrank_residue_eq_orderOf
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hCfrob : frobeniusClass K L 𝔭 = C)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hlo : 𝔓.LiesOver 𝔭) :
    Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) = orderOf σ := by
  have hra := UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hlo
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hlo
  obtain ⟨c, hc⟩ : IsConj (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) σ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj,
      ← frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr _ 𝔓
        (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) hlo, hCfrob, hσ]
  rw [← hc.orderOf_eq, orderOf_eq_finrank_of_isArithFrobAt K L _ 𝔓 hra
    (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)]

/-- The number of primes above `𝔭` times the order of its Frobenius equals `|Gal(L/K)|`. -/
theorem card_primesAbove_mul_orderOf_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (_hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (_hCfrob : frobeniusClass K L 𝔭 = C) :
    Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * orderOf σ =
      Nat.card Gal(L/K) := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  rw [← finrank_residue_eq_orderOf K L σ C _hσ 𝔭 hunr _hCfrob 𝔓₀ hlo₀]
  exact card_primesAbove_mul_finrank_eq K L 𝔭 hunr 𝔓₀ hlo₀

/-- Only finitely many nonzero primes of `K` ramify in `L`. -/
theorem finite_ramifiedIn [IsGalois K L] :
    {𝔭 : Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}.Finite := by
  let : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have : IsScalarTower (𝓞 K) (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.isScalarTower_liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have hbot : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := by
    rw [Ideal.zero_eq_bot]
    exact differentIdeal_ne_bot
  apply Set.Finite.subset
    ((Ideal.finite_factors hbot).image (fun v ↦ (v.asIdeal).under (𝓞 K)))
  rintro 𝔭 ⟨-, h𝔭bot, hnunr⟩
  simp only [UnramifiedIn, not_and, not_forall] at hnunr
  obtain ⟨𝔓, h𝔓max, h𝔓lo, h𝔓nu⟩ := hnunr h𝔭bot
  have := h𝔓max.isPrime
  have := h𝔓lo
  have h𝔓bot : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭bot 𝔓
  have hdvd : 𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    by_contra h
    exact h𝔓nu (not_dvd_differentIdeal_iff.mp h)
  exact ⟨⟨𝔓, h𝔓max.isPrime, h𝔓bot⟩, hdvd, h𝔓lo.over.symm⟩

section BadPrimesFinite

variable (m : ℕ)

omit [NumberField K] in
/-- A prime ideal containing `(n : 𝓞 K)` for `1 < n` contains a prime factor of `n`. -/
theorem exists_prime_dvd_natCast_mem
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (n : ℕ) (hn1 : 1 < n) (hmem : (n : 𝓞 K) ∈ 𝔭) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (r : 𝓞 K) ∈ 𝔭 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨r, hr, k, rfl⟩ := Nat.exists_prime_and_dvd (by lia : n ≠ 1)
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by
      subst k
      simp only [mul_zero, Nat.not_lt_zero] at hn1
    have hcast : ((r * k : ℕ) : 𝓞 K) = (r : 𝓞 K) * (k : 𝓞 K) := by
      push_cast
      ring
    rw [hcast] at hmem
    rcases ‹𝔭.IsPrime›.mem_or_mem hmem with hrm | hkm
    · exact ⟨r, hr, ⟨k, rfl⟩, hrm⟩
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.cast_one] at hkm
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hkm isUnit_one) ‹𝔭.IsPrime›.ne_top
      · have hklt : k < r * k := (Nat.lt_mul_iff_one_lt_left hkpos).mpr hr.one_lt
        obtain ⟨s, hs, hsdvd, hsm⟩ := ih k hklt (by lia) hkm
        exact ⟨s, hs, hsdvd.trans ⟨r, by ring⟩, hsm⟩

/-- A nonzero prime whose norm is not coprime to `m` contains a prime factor of `m`. -/
theorem exists_primeFactor_natCast_mem_of_not_coprime
    [NeZero m] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hncop : ¬ (Ideal.absNorm 𝔭).Coprime m) :
    ∃ p ∈ m.primeFactors, (p : 𝓞 K) ∈ 𝔭 := by
  have hN0 : Ideal.absNorm 𝔭 ≠ 0 :=
    fun h ↦ h𝔭 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN1' : Ideal.absNorm 𝔭 ≠ 1 :=
    fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  obtain ⟨r, hr, hrdvd, hrm⟩ :=
    exists_prime_dvd_natCast_mem K 𝔭 _ (by lia) (Ideal.absNorm_mem 𝔭)
  have hNdvd : Ideal.absNorm 𝔭 ∣ r ^ Module.finrank ℤ (𝓞 K) := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hrm)
    rw [Ideal.absNorm_span_singleton,
      show ((r : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) by
        push_cast
        rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hd
  obtain ⟨p, hp, hpdvd⟩ :=
    Nat.exists_prime_and_dvd (hncop : Nat.gcd (Ideal.absNorm 𝔭) m ≠ 1)
  have hpr : p ∣ r ^ Module.finrank ℤ (𝓞 K) :=
    (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans hNdvd
  have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right _ _), NeZero.ne m⟩,
    hpeqr ▸ hrm⟩

/-- The nonzero primes containing a fixed nonzero integer cast form a finite set. -/
theorem finite_primes_natCast_mem (p : ℕ) (hp : p ≠ 0) :
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔭}.Finite := by
  classical
  have hspan : (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    simp only [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  have hfin := Ideal.finite_factors (R := 𝓞 K) hspan
  apply Set.Finite.ofFinset (hfin.toFinset.image (·.asIdeal))
  intro 𝔭
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact
      ⟨v.isPrime, v.ne_bot, (Ideal.dvd_iff_le.mp hv) (Ideal.mem_span_singleton_self _)⟩
  · rintro ⟨hprime, hne, hmem⟩
    exact
      ⟨⟨𝔭, hprime, hne⟩,
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem), rfl⟩

/-- The nonzero primes whose norm is not coprime to `m` form a finite set. -/
theorem finite_badPrimes [NeZero m] :
    {𝔭 : Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (Ideal.absNorm 𝔭).Coprime m}.Finite := by
  classical
  refine Set.Finite.subset
    (Set.Finite.biUnion (s := (↑m.primeFactors : Set ℕ)) (Set.toFinite _) fun p _ ↦
      finite_primes_natCast_mem K p ?_)
    ?_
  · exact Nat.pos_of_mem_primeFactors (by assumption) |>.ne'
  · rintro 𝔭 ⟨hprime, hne, hncop⟩
    have := hprime
    obtain ⟨p, hp, hpmem⟩ := exists_primeFactor_natCast_mem_of_not_coprime K m 𝔭 hne hncop
    exact Set.mem_biUnion hp ⟨hprime, hne, hpmem⟩

end BadPrimesFinite

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/CyclotomicNormResidue.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The cyclotomic Frobenius as a norm residue, and Frobenii generate

Two arithmetic inputs of the Frobenius-fibre equidistribution (Gap B / L2). This file is placed
*below* `ZetaProduct.lean` in the import order so that `ZetaProduct.lean` can consume
`cyclotomic_frobenius_acts_as_norm_power` (defined here) without an import cycle.

* `autToPow_frobeniusClass_out`: for `L = K(μ_m)` and a prime `𝔭` of `K` unramified in `L`
  with `N𝔭` coprime to `m`, the image of the Frobenius under the (faithful) cyclotomic
  character `Gal(L/K) →* (ℤ/m)ˣ` (`IsPrimitiveRoot.autToPow`) is the norm residue
  `N𝔭 mod m`. This is the multiplicative-dictionary form of the element-level fact
  `Frob_𝔭(ζ) = ζ^{N𝔭}` (Sharifi Prop. 7.1.15-adjacent; the element-level statement is
  `cyclotomic_frobenius_acts_as_norm_power`).

* `subgroup_eq_top_of_forall_frobenius_mem`: **Frobenii generate the Galois group** — a
  subgroup of `Gal(L/K)` containing the Frobenius representative of every unramified prime
  is the whole group. CFT-free proof via the project's zeta asymptotics: the fixed field `F`
  of such a subgroup has every unramified prime of `K` split completely; comparing
  `Σ_𝔭 N𝔭^{-s} ~ log (1/(s-1))` for `K` and for `F` (`primeIdealZetaSum_univ_tendsto_log`,
  both fields) against the `[F:K]`-fold multiplicity of split primes forces `[F:K] = 1`.
  (Used to realize every residue in the image of the cyclotomic character as a product of
  prime norm residues — the input `hS` of the κ-uniformity transfer.)
-/

noncomputable section

namespace Chebotarev

open NumberField

/-- Sharifi 7.2.1 step (i) — cyclotomic Frobenius formula (p. 142).
Verbatim source quote: "we have φ_𝔭(ζ_m) = ζ_m^{N𝔭} for a primitive mth root of
unity ζ_m". The coprimality `hcop : (N𝔭).Coprime m` is Sharifi's implicit
hypothesis made explicit — it is genuinely necessary: if `μ_m ⊆ K` then `L = K`,
`φ_𝔭 = id`, and *every* prime is unramified, yet the formula would force
`N𝔭 ≡ 1 (mod m)`. For a nontrivial extension it is the statement that an
unramified prime does not divide `m`; mathlib currently provides that only over
`ℚ` (`IsCyclotomicExtension.Rat.*`), so over a general base `K` the caller
supplies the coprimality.

(Relocated here from `Cyclotomic.lean` so that `ZetaProduct.lean` — which `Cyclotomic.lean`
imports — can consume it without an import cycle.) -/
theorem cyclotomic_frobenius_acts_as_norm_power
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (𝔭 : Ideal (𝓞 K))
    [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hP : 𝔓.LiesOver 𝔭) :
    haveI : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
    ∀ ζ : L, ζ ∈ primitiveRoots m L →
      arithFrobAt (𝓞 K) Gal(L/K) 𝔓 ζ = ζ ^ Ideal.absNorm 𝔭 := by
  haveI : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  intro ζ hζmem
  set φ := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hζ : IsPrimitiveRoot ζ m := (mem_primitiveRoots (NeZero.pos m)).mp hζmem
  set z : 𝓞 L := hζ.toInteger
  have hzc : (algebraMap (𝓞 L) L) z = ζ := rfl
  have hzpow : z ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  set q := Ideal.absNorm 𝔭
  have h𝔭ne : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have hcopP : (Ideal.absNorm 𝔓).Coprime m := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓 𝔭 ‹𝔭.IsPrime› h𝔭ne]
    exact Nat.Coprime.pow_left _ hcop
  have hN1 : Ideal.absNorm 𝔓 ≠ 1 := fun h ↦ ‹𝔓.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hmnotmem : (m : 𝓞 L) ∉ 𝔓 := by
    intro hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    rw [Ideal.absNorm_span_singleton, show ((m : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) (m : ℤ) by
        push_cast; rfl, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hN1 ((hcopP.pow_right _).eq_one_of_dvd hd)
  have hqcard : q = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) := by
    change Ideal.absNorm 𝔭 = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))
    rw [show 𝔭 = 𝔓.under (𝓞 K) from Ideal.LiesOver.over (p := 𝔭) (P := 𝔓),
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have key := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).apply_of_pow_eq_one hzpow hmnotmem
  rw [← hqcard] at key
  have hmap := congrArg (algebraMap (𝓞 L) L) key
  rwa [map_pow,
    show (algebraMap (𝓞 L) L) ((MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) φ) z) = φ ζ from rfl,
    hzc] at hmap

/-- Powers of a primitive `n`-th root of unity agree iff the exponents are congruent mod `n`
(the easy direction: equal powers force congruent exponents). -/
private theorem pow_natModEq_of_pow_eq {S : Type*} [CommRing S] [IsDomain S] {μ : S} {n : ℕ}
    [NeZero n] (hμ : IsPrimitiveRoot μ n) {a b : ℕ} (h : μ ^ a = μ ^ b) : a ≡ b [MOD n] :=
  hμ.eq_orderOf ▸ (hμ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp h

set_option backward.isDefEq.respectTransparency false in
/-- **The cyclotomic Frobenius is the norm residue** (multiplicative form). For `L = K(μ_m)`,
a primitive `m`-th root `ζ` of unity in `L`, and a prime `𝔭` of `K` unramified in `L` with
`N𝔭` coprime to `m`, the cyclotomic character `IsPrimitiveRoot.autToPow` sends the Frobenius
representative `(frobeniusClass K L 𝔭).out` to the unit `N𝔭 mod m`. -/
theorem autToPow_frobeniusClass_out
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    hζ.autToPow K ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) =
      ZMod.unitOfCoprime (Ideal.absNorm 𝔭) hcop := by
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, _⟩ := exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  haveI := h𝔓prime
  haveI := h𝔓lo
  haveI : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set φ : L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass : frobeniusClass K L 𝔭 = ConjClasses.mk φ :=
    frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr φ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj : IsConj ((frobeniusClass K L 𝔭).out) φ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hclass, ConjClasses.mk, Quotient.out_eq]
  rw [isConj_iff_eq.mp ((hζ.autToPow K).map_isConj hconj)]
  have hact : φ ζ = ζ ^ Ideal.absNorm 𝔭 :=
    cyclotomic_frobenius_acts_as_norm_power K L m 𝔭 hunr hcop 𝔓 h𝔓lo ζ
      ((mem_primitiveRoots (NeZero.pos m)).mpr hζ)
  have hspec := hζ.autToPow_spec K φ
  rw [hact] at hspec
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val ((hζ.autToPow K φ : (ZMod m)ˣ) : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_natModEq_of_pow_eq hζ hspec)

/-! ### Sub-lemmas for `finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime`

The deep splitting/comparison content of the fixed-field reduction, established CFT-free. Step (A)
(splitting) factors through a *downward Frobenius restriction* lemma
(`isArithFrobAt_restrictNormal`,
the mirror of the upward `arithFrobAt_restrictScalars_eq` in `Main.lean`, replicated here because
`Main.lean` is below this file in the import order); step (B) (comparison) regroups the `F`-prime
zeta sum along the fibration `𝔮 ↦ 𝔮 ∩ 𝓞 K`; step (C) (limit) divides by `log(1/(s-1))` and passes
to the limit. -/

open scoped Pointwise in
/-- **Action intertwining for the normal restriction.** For an intermediate field `F` Galois over
`K`, the embedding `𝓞 F → 𝓞 L` intertwines the action of `σ : Gal(L/K)` with that of its normal
restriction `σ ↾ F : Gal(F/K)`: `σ • algebraMap (𝓞 F) (𝓞 L) y = algebraMap (𝓞 F) (𝓞 L) (σ↾F • y)`.
Checked after the (injective) embedding `𝓞 L → L`, via `AlgEquiv.restrictNormal_commutes`. -/
private theorem smul_algebraMap_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F]
    (σ : L ≃ₐ[K] L) (y : 𝓞 F) :
    haveI : IsScalarTower K F L := F.isScalarTower_mid'
    σ • (algebraMap (𝓞 F) (𝓞 L) y) = algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y) := by
  haveI : IsScalarTower K F L := F.isScalarTower_mid'
  have hbridgeL : ∀ (g : L ≃ₐ[K] L) (x : 𝓞 L), ((g • x : 𝓞 L) : L) = g • (x : L) := fun g x ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := L ≃ₐ[K] L) (R := 𝓞 L) (S := L) g x 1).symm
  have hbridgeF : ∀ (g : F ≃ₐ[K] F) (z : 𝓞 F), ((g • z : 𝓞 F) : F) = g • ((z : F)) := fun g z ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := F ≃ₐ[K] F) (R := 𝓞 F) (S := F) g z 1).symm
  have hcoe : ∀ z : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 L) z : 𝓞 L) : L) = algebraMap F L (z : F) :=
    fun z ↦ by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
        RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) F L]
  rw [RingOfIntegers.ext_iff]
  change ((σ • algebraMap (𝓞 F) (𝓞 L) y : 𝓞 L) : L)
      = ((algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y) : 𝓞 L) : L)
  rw [hbridgeL, hcoe y, hcoe ((σ.restrictNormal F) • y), hbridgeF, AlgEquiv.smul_def,
    AlgEquiv.smul_def, AlgEquiv.restrictNormal_commutes]

/-- **Downward Frobenius restriction** (mirror of `Main.lean`'s upward
`arithFrobAt_restrictScalars_eq`). If `σ : Gal(L/K)` is an arithmetic Frobenius at a prime `𝔓` of
`𝓞 L`, then its normal restriction `σ ↾ F : Gal(F/K)` is an arithmetic Frobenius at `𝔮 = 𝔓 ∩ 𝓞 F`.
The defining congruence `σ x ≡ x^{N𝔭} (mod 𝔓)` descends along `𝓞 F → 𝓞 L` to `𝓞 F`, using the
action intertwining (`smul_algebraMap_eq`) and `(𝔓 ∩ 𝓞 F) ∩ 𝓞 K = 𝔓 ∩ 𝓞 K` (`Ideal.under_under`). -/
private theorem isArithFrobAt_restrictNormal
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F] (σ : L ≃ₐ[K] L)
    (𝔓 : Ideal (𝓞 L)) (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    haveI : IsScalarTower K F L := F.isScalarTower_mid'
    IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) := by
  haveI : IsScalarTower K F L := F.isScalarTower_mid'
  intro y
  rw [Ideal.under_under 𝔓, Ideal.under, Ideal.mem_comap, map_sub, map_pow,
    show (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) (σ.restrictNormal F)) y
        = (σ.restrictNormal F) • y from rfl, ← smul_algebraMap_eq K L F σ y]
  exact hσ (algebraMap (𝓞 F) (𝓞 L) y)

/-- A prime of `𝓞 K` unramified in `L` is unramified in any intermediate field `F` Galois over `K`:
for a prime `𝔮` of `𝓞 F` over `𝔭`, pick `𝔓` of `𝓞 L` over `𝔮`; unramifiedness of `𝔓` over `𝓞 K`
descends to `𝔮` via `Algebra.IsUnramifiedAt.of_liesOver`. -/
private theorem unramifiedIn_intermediateField
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F]
    (𝔭 : Ideal (𝓞 K)) (hunr : UnramifiedIn K L 𝔭) :
    UnramifiedIn K (↥F) 𝔭 := by
  haveI : IsScalarTower K F L := F.isScalarTower_mid'
  haveI : IsScalarTower (𝓞 K) (𝓞 F) (𝓞 L) := inferInstance
  refine ⟨hunr.1, fun 𝔮 h𝔮max h𝔮lo ↦ ?_⟩
  haveI := h𝔮lo
  haveI := h𝔮max.isPrime
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, -⟩ := exists_prime_liesOver (↥F) L 𝔮
    (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔮)
  haveI := h𝔓prime
  haveI := h𝔓lo
  haveI : 𝔓.LiesOver 𝔭 := ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓, h𝔓lo.over.symm, h𝔮lo.over.symm]⟩
  haveI : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (h𝔓prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) 𝔮 𝔓

set_option backward.isDefEq.respectTransparency false in
/-- **Step (A): a Frobenius-trivial prime splits completely.** For `F = fixedField H` with `H`
abelian (hence normal) and a nonzero prime `𝔭` of `𝓞 K` unramified in `L` whose Frobenius
representative lies in `H`, the `F`-Frobenius class of `𝔭` is trivial: `frobeniusClass K F 𝔭 = [1]`.

In the abelian group `Gal(L/K)`, conjugate elements are equal, so a genuine Frobenius
`σ = arithFrobAt 𝔓` (`𝔓 ∣ 𝔭`) equals `(frobeniusClass 𝔭).out ∈ H = fixingSubgroup F`; its normal
restriction to `F` is the identity (`IntermediateField.restrictNormalHom_ker`), and by the
downward restriction `isArithFrobAt_restrictNormal` it is the `F`-Frobenius at `𝔮 = 𝔓 ∩ 𝓞 F`. -/
private theorem frobeniusClass_fixedField_eq_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    frobeniusClass K (↥(IntermediateField.fixedField H)) 𝔭 = ConjClasses.mk 1 := by
  set F := IntermediateField.fixedField H with hF
  haveI : IsScalarTower K F L := F.isScalarTower_mid'
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  obtain ⟨𝔓, h𝔓p, h𝔓lo, -⟩ := exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  haveI := h𝔓p
  haveI := h𝔓lo
  haveI : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set σ : L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass : frobeniusClass K L 𝔭 = ConjClasses.mk σ :=
    frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr σ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj : IsConj σ ((frobeniusClass K L 𝔭).out) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, hclass.symm, ConjClasses.mk, Quotient.out_eq]
  have hσeq : σ = (frobeniusClass K L 𝔭).out := by
    obtain ⟨c, hc⟩ := hconj
    rw [SemiconjBy, mul_comm' (c : Gal(L/K)) σ] at hc
    exact mul_right_cancel hc
  have hσfix : σ ∈ F.fixingSubgroup := by
    rw [hF, IntermediateField.fixingSubgroup_fixedField]
    exact hσeq ▸ hmem
  have hrestr : σ.restrictNormal F = 1 :=
    MonoidHom.mem_ker.mp <| (IntermediateField.restrictNormalHom_ker F).ge hσfix
  have h𝔮lo : (𝔓.under (𝓞 F)).LiesOver 𝔭 :=
    ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓]; exact h𝔓lo.over⟩
  haveI := h𝔮lo
  have hfrobF : IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) :=
    isArithFrobAt_restrictNormal K L F σ 𝔓 (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)
  rw [frobeniusClass_eq_mk_of_isArithFrobAt K (↥F) 𝔭 (unramifiedIn_intermediateField K L F 𝔭 hunr)
    (σ.restrictNormal F) (𝔓.under (𝓞 F)) hfrobF h𝔮lo, hrestr]

/-- **Step (A), residue degree.** For `F = fixedField H` with the hypotheses of
`frobeniusClass_fixedField_eq_one`, every prime `𝔮` of `𝓞 F` above `𝔭` has residue degree one:
`[κ(𝔮) : κ(𝔭)] = 1`. Indeed the `F`-Frobenius class of `𝔭` is trivial
(`frobeniusClass_fixedField_eq_one`), so the residue degree equals `ord (1 : Gal(F/K)) = 1` by
`finrank_residue_eq_orderOf`. Shared by the count and norm forms below. -/
private theorem finrank_residue_fixedField_eq_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Module.finrank (𝓞 K ⧸ 𝔮.under (𝓞 K)) (𝓞 ↥(IntermediateField.fixedField H) ⧸ 𝔮) = 1 := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  have hunrF : UnramifiedIn K (↥F) 𝔭 := unramifiedIn_intermediateField K L F 𝔭 hunr
  have hfc : frobeniusClass K (↥F) 𝔭 = ConjClasses.mk (1 : Gal(↥F/K)) :=
    frobeniusClass_fixedField_eq_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  haveI := h𝔮p
  haveI := h𝔮lo
  rw [finrank_residue_eq_orderOf K (↥F) (1 : Gal(↥F/K)) (ConjClasses.mk 1) rfl 𝔭 hunrF hfc 𝔮
    h𝔮lo, orderOf_one]

/-- **Step (A), count form.** For `F = fixedField H` with the hypotheses of
`frobeniusClass_fixedField_eq_one`, there are exactly `[F : K]` primes of `𝓞 F` above `𝔭`. Follows
from `card_primesAbove_mul_finrank_eq` (`Frobenius.lean`) with residue degree
`1` (`finrank_residue_fixedField_eq_one`). -/
private theorem card_primesOver_fixedField_eq_finrank
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    Nat.card {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
        𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} =
      Module.finrank K ↥(IntermediateField.fixedField H) := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  have hunrF : UnramifiedIn K (↥F) 𝔭 := unramifiedIn_intermediateField K L F 𝔭 hunr
  have hresdeg := finrank_residue_fixedField_eq_one K L H 𝔭 hunr hmem
  obtain ⟨𝔮₀, h𝔮₀p, h𝔮₀lo, -⟩ := exists_prime_liesOver K (↥F) 𝔭 (UnramifiedIn.ne_bot K L hunr)
  haveI := h𝔮₀p
  haveI := h𝔮₀lo
  have hcard := card_primesAbove_mul_finrank_eq K (↥F) 𝔭 hunrF 𝔮₀ h𝔮₀lo
  rw [hresdeg 𝔮₀ h𝔮₀p h𝔮₀lo, mul_one] at hcard
  rw [hcard, IsGalois.card_aut_eq_finrank K (↥F)]

/-- **Step (A), norm form.** For `F = fixedField H` with the hypotheses of
`frobeniusClass_fixedField_eq_one`, every prime `𝔮` of `𝓞 F` above `𝔭` has `N𝔮 = N𝔭`. Follows from
the inertia degree `f(𝔮 ∣ 𝔭) = 1` (`finrank_residue_fixedField_eq_one`) via
`Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver`. -/
private theorem absNorm_eq_of_liesOver_fixedField
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  have hresdeg := finrank_residue_fixedField_eq_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  haveI := h𝔮p
  haveI := h𝔮lo
  have hinert : (𝔮.under (𝓞 K)).inertiaDeg' 𝔮 = 1 := by
    rw [Ideal.inertiaDeg'_algebraMap]
    exact hresdeg 𝔮 h𝔮p h𝔮lo
  have hunder : 𝔮.under (𝓞 K) = 𝔭 := h𝔮lo.over.symm
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔮 (𝔮.under (𝓞 K)) inferInstance
    (hunder ▸ UnramifiedIn.ne_bot K L hunr), hinert, pow_one, hunder]

/-! ### Coprime-restricted Frobenii generation

The κ-uniformity transfer in `ZetaProduct.lean` realizes only the residues that are *coprime-norm
ideal Frobenius* values, so it needs `subgroup_eq_top_of_forall_frobenius_mem` with the Frobenius
hypothesis restricted to primes of **coprime norm** (`(N𝔭).Coprime m`). The proof is the same
fixed-field zeta comparison, but the `K`-side prime sum runs only over coprime-norm unramified
primes; the excluded primes (unramified but with `¬(N𝔭).Coprime m`) form a **finite** set (they
all divide the fixed ideal `(m)`), so the comparison ratio still tends to `1`. The finiteness
chain (`finite_badPrimes` etc., hoisted to `Frobenius.lean`) and the restricted log-asymptotic
feed `finrank_mul_unramified_coprime_le_univ`. -/

section CoprimeRestrictedComparison

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (m : ℕ) [NeZero m]

/-- The coprime-norm-unramified prime sum is asymptotic to `log(1/(s-1))`: it differs from the
universal prime sum (`primeIdealZetaSum_univ_tendsto_log`) by the finitely many excluded
primes — ramified (`finite_ramifiedIn`) or with norm not coprime to `m` (`finite_badPrimes`) —
whose bounded contribution is negligible against `log → ∞`. -/
private theorem primeIdealZetaSum_unramified_coprime_div_log_tendsto_one :
    Filter.Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
          / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  set Uc : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set D : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m)}
  have hdisj : Disjoint Uc D :=
    Set.disjoint_left.mpr fun 𝔭 hc hd ↦ hd.2.2 ⟨hc.2.1, hc.2.2⟩
  have hcover : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ Uc ∪ D := fun 𝔭 hp hne ↦ by
    by_cases h : UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m
    · exact Or.inl ⟨hp, h.1, h.2⟩
    · exact Or.inr ⟨hp, hne, h⟩
  have hDfin : D.Finite := by
    refine ((finite_ramifiedIn K L).union (finite_badPrimes K m)).subset ?_
    rintro 𝔭 ⟨hp, hne, hnot⟩
    by_cases hunr : UnramifiedIn K L 𝔭
    · exact Or.inr ⟨hp, hne, fun hcop ↦ hnot ⟨hunr, hcop⟩⟩
    · exact Or.inl ⟨hp, hne, hunr⟩
  obtain ⟨CD, hCD⟩ : ∃ CD : ℝ, ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), primeIdealZetaSum D s ≤ CD := by
    refine ⟨Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ D ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeIdealZetaSum_le_card_of_finite K hDfin (by linarith)
  have hDzero : Filter.Tendsto (fun s : ℝ ↦ primeIdealZetaSum D s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CD))
    filter_upwards [hCD, hL.eventually_gt_atTop 0] with s hub hLpos
    have hDnn : 0 ≤ primeIdealZetaSum D s := by
      rw [primeIdealZetaSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hDnn hLpos.le)]
    gcongr
  have hcomb : Filter.Tendsto (fun s : ℝ ↦
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeIdealZetaSum D s / Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa using (primeIdealZetaSum_univ_tendsto_log K).sub hDzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd : primeIdealZetaSum Uc s + primeIdealZetaSum D s =
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := by
    rw [← primeIdealZetaSum_union_of_disjoint hdisj hs,
      primeIdealZetaSum_eq_univ_of_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]

omit [IsGalois K L] [NeZero m] in
/-- The nonzero primes of `𝓞 F` lying over a fixed maximal prime `𝔭` of `𝓞 K` form a finite type,
for `F` an intermediate field Galois over `K`: they inject into the finite `𝔭.primesOver (𝓞 F)`. -/
private theorem finite_primesLiesOver_ne_bot (F : IntermediateField K L) [IsGalois K F]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] :
    haveI : NumberField F := NumberField.of_intermediateField F
    Finite {𝔮 : Ideal (𝓞 ↥F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} := by
  haveI : NumberField F := NumberField.of_intermediateField F
  haveI : Finite (𝔭.primesOver (𝓞 ↥F)) :=
    (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 ↥F)).to_subtype
  refine Finite.of_injective (β := 𝔭.primesOver (𝓞 ↥F)) (fun y ↦ ⟨y.1, y.2.1, y.2.2.1⟩)
    fun a b hab ↦ Subtype.ext ?_
  exact congrArg (Subtype.val : 𝔭.primesOver (𝓞 ↥F) → _) hab

omit [NeZero m] in
/-- The `F`-prime zeta sum over primes whose contraction to `𝓞 K` is coprime-norm-unramified
regroups, along `𝔮 ↦ 𝔮 ∩ 𝓞 K`, into `[F:K] · Σ_{coprime unram 𝔭} N𝔭^{-s}`, given the per-prime
count (`= [F:K]`) and norm-equality data `hsplit` for the fibres. -/
private theorem primeIdealZetaSum_under_eq_finrank_mul [IsMulCommutative Gal(L/K)]
    (H : Subgroup Gal(L/K))
    (hsplit : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
          𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥(IntermediateField.fixedField H)
        ∧ ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
            Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭)
    {s : ℝ} (hs : 1 < s) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) := NumberField.of_intermediateField _
    primeIdealZetaSum {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) | 𝔮.IsPrime ∧
        UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m} s
      = (Module.finrank K ↥(IntermediateField.fixedField H) : ℝ) * primeIdealZetaSum
          {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  set U : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set V : Set (Ideal (𝓞 F)) :=
    {𝔮 | 𝔮.IsPrime ∧ UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m}
  set IU := {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ U ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set IV := {𝔮 : Ideal (𝓞 F) // 𝔮 ∈ V ∧ 𝔮.IsPrime ∧ 𝔮 ≠ ⊥}
  have hφ_mem : ∀ 𝔮 : IV, (𝔮.1.under (𝓞 K)) ∈ U ∧ (𝔮.1.under (𝓞 K)).IsPrime
      ∧ (𝔮.1.under (𝓞 K)) ≠ ⊥ := fun 𝔮 ↦ by
    haveI := 𝔮.2.2.1
    exact ⟨⟨inferInstance, 𝔮.2.1.2.1, 𝔮.2.1.2.2⟩, inferInstance,
      Ideal.IsIntegral.comap_ne_bot (𝓞 K) 𝔮.2.2.2⟩
  set φ : IV → IU := fun 𝔮 ↦ ⟨𝔮.1.under (𝓞 K), hφ_mem 𝔮⟩
  set e := Equiv.sigmaFiberEquiv φ
  have hsummSig : Summable (fun p : Σ 𝔭 : IU, {𝔮 : IV // φ 𝔮 = 𝔭} ↦
      (Ideal.absNorm (e p).1 : ℝ) ^ (-s)) :=
    (e.summable_iff (f := fun 𝔮 : IV ↦ (Ideal.absNorm 𝔮.1 : ℝ) ^ (-s))).mpr
      (summable_prime_absNorm_rpow V hs)
  rw [primeIdealZetaSum_def, ← e.tsum_eq (fun 𝔮 : IV ↦ (Ideal.absNorm (𝔮.1) : ℝ) ^ (-s)),
    hsummSig.tsum_sigma, primeIdealZetaSum_def, ← tsum_mul_left]
  refine tsum_congr (fun 𝔭 ↦ ?_)
  haveI := 𝔭.2.2.1
  have hfibeq : {𝔮 : IV // φ 𝔮 = 𝔭} ≃
      {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.2.1, ⟨(Subtype.ext_iff.mp x.2).symm⟩, x.1.2.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, ⟨y.2.1, by
          haveI := y.2.1
          haveI := y.2.2.1
          exact (y.2.2.1.over ▸ 𝔭.2.1.2 : UnramifiedIn K L (y.1.under (𝓞 K)) ∧
            (Ideal.absNorm (y.1.under (𝓞 K))).Coprime m)⟩, y.2.1, y.2.2.2⟩,
        Subtype.ext (haveI := y.2.2.1; y.2.2.1.over.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconst : ∀ x : {𝔮 : IV // φ 𝔮 = 𝔭}, (Ideal.absNorm (e ⟨𝔭, x⟩).1 : ℝ) ^ (-s)
      = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun x ↦ by
    change (Ideal.absNorm x.1.1 : ℝ) ^ (-s) = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
    rw [(hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).2 x.1.1 x.1.2.2.1 ⟨(Subtype.ext_iff.mp x.2).symm⟩]
  haveI : 𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
  haveI : Finite {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    finite_primesLiesOver_ne_bot K L F 𝔭.1
  haveI : Finite {𝔮 : IV // φ 𝔮 = 𝔭} := Finite.of_equiv _ hfibeq.symm
  rw [tsum_congr hconst, tsum_const, Nat.card_congr hfibeq,
    (hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).1, nsmul_eq_mul, mul_comm]

omit [NeZero m] in
/-- **Coprime-restricted fibred zeta comparison.** The coprime-restricted analog of
`finrank_mul_unramified_le_univ`: with the Frobenius-membership hypothesis required only on
**coprime-norm** unramified primes, `[F:K] · Σ_{coprime unram 𝔭} N𝔭^{-s} ≤ Σ_{𝔮 of F} N𝔮^{-s}`.
The `F`-prime sum restricted to primes over a coprime-norm-unramified base regroups (along
`𝔮 ↦ 𝔮 ∩ 𝓞 K`) into `[F:K] · Σ_{coprime unram 𝔭} N𝔭^{-s}`
(`primeIdealZetaSum_under_eq_finrank_mul`) and is `≤` the full `F`-prime sum. -/
private theorem finrank_mul_unramified_coprime_le_univ
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H)
    {s : ℝ} (hs : 1 < s) :
    (Module.finrank K ↥(IntermediateField.fixedField H) : ℝ) *
        primeIdealZetaSum
          {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
      ≤ primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField H)))) s := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  have hsplit : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥F
        ∧ ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 → Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 :=
    fun 𝔭 h𝔭p h𝔭unr h𝔭cop ↦
      ⟨card_primesOver_fixedField_eq_finrank K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop),
        absNorm_eq_of_liesOver_fixedField K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop)⟩
  rw [← primeIdealZetaSum_under_eq_finrank_mul K L m H hsplit hs]
  exact primeIdealZetaSum_le_of_subset (Set.subset_univ _) hs

/-- **Coprime-restricted bound on the fixed-field degree.** The coprime-norm analog of
`finrank_fixedField_le_one_of_forall_frobenius_mem`: with the Frobenius hypothesis required only
on coprime-norm unramified primes, `[F:K] ≤ 1`. Same proof, dividing the coprime-restricted
comparison by `log(1/(s-1))` and passing to the limit; the coprime-restricted `K`-side ratio
tends to `1` by `primeIdealZetaSum_unramified_coprime_div_log_tendsto_one`. -/
private theorem finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    Module.finrank K (IntermediateField.fixedField H) ≤ 1 := by
  set F := IntermediateField.fixedField H
  haveI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  haveI : NumberField F := NumberField.of_intermediateField F
  set d : ℕ := Module.finrank K ↥F
  rw [← Nat.cast_le (α := ℝ), Nat.cast_one]
  set A : ℝ → ℝ := fun s ↦ primeIdealZetaSum
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
  set B : ℝ → ℝ := fun s ↦
    primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 ↥F))) s
  have hAtend : Filter.Tendsto (fun s ↦ A s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeIdealZetaSum_unramified_coprime_div_log_tendsto_one K L m
  have hBtend : Filter.Tendsto (fun s ↦ B s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeIdealZetaSum_univ_tendsto_log (↥F)
  have hLpos : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), 0 < Real.log (1 / (s - 1)) :=
    tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop 0
  have hev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      (d : ℝ) * (A s / Real.log (1 / (s - 1))) ≤ B s / Real.log (1 / (s - 1)) := by
    filter_upwards [hLpos, self_mem_nhdsWithin] with s hLs hs1
    simp only [Set.mem_Ioi] at hs1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (finrank_mul_unramified_coprime_le_univ K L m H hH hs1) hLs.le
  have hlim := le_of_tendsto_of_tendsto (hAtend.const_mul (d : ℝ)) hBtend hev
  simpa using hlim

/-- **Frobenii of coprime-norm primes generate the Galois group** (abelian case). A subgroup of
`Gal(L/K)` containing the Frobenius representative of every nonzero prime of `K` that is
unramified in `L` **and has norm coprime to `m`** is all of `Gal(L/K)`.

This is the coprime-restricted analog of `subgroup_eq_top_of_forall_frobenius_mem`, used by the
κ-uniformity realization in `ZetaProduct.lean`: it realizes only the residues that arise from
coprime-norm ideal Frobenius values, so it can only assert the Frobenius hypothesis there. The
proof is identical modulo restricting the fixed-field zeta comparison to coprime-norm primes (the
excluded unramified primes with non-coprime norm form a finite set, leaving the comparison ratio
unchanged): reduce `H = ⊤` to `[F:K] ≤ 1` and apply
`finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime`. -/
theorem subgroup_eq_top_of_forall_frobenius_mem_of_coprime
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    H = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top]
  have hfk : Module.finrank K (IntermediateField.fixedField H) = 1 :=
    le_antisymm (finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime K L m H hH)
      Module.finrank_pos
  have htower := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [hfk, one_mul] at htower
  rw [IsGalois.card_aut_eq_finrank K L, ← htower, IntermediateField.finrank_fixedField_eq_card H]

end CoprimeRestrictedComparison

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/ForMathlib/CharacterOrthogonality.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Character orthogonality for finite abelian groups

The two orthogonality relations for the characters `G →* Rˣ` of a finite commutative group `G`,
valued in a field `R` with enough roots of unity, in the form needed for finite-abelian Fourier
inversion:

* `sum_char_apply_eq_zero_of_ne_one` — **column orthogonality**: for `g ≠ 1`, the sum
  `∑ χ : G →* Rˣ, χ g` over all characters vanishes.
* `sum_char_self_eq_zero_of_ne_one` — **row orthogonality**: for a nontrivial character
  `χ`, the sum `∑ g : G, χ g` over the group vanishes.

Both rest on the same translation trick: a separating datum scales the sum by a root of unity
distinct from `1`, forcing the sum to be `0`. The column version draws its separating character
from `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` (requiring
`HasEnoughRootsOfUnity R (Monoid.exponent G)`); the row version separates by an element directly.

From column orthogonality we package the standard **Fourier-inversion** consequence:

* `card_mul_eq_sum_of_sum_char_mul_eq_zero` — a function `f : G → R` whose nontrivial character
  moments `∑ s, χ s · f s` all vanish equals its average, `(#(G →* Rˣ)) · f u = ∑ s, f s`.
* `eq_of_sum_char_mul_eq_zero` — the same hypothesis forces `f` to be constant on `G` (over a
  field of characteristic zero, so the dual cardinality is invertible).

The complex case `R = ℂ` recovers the original statements (`ℂ` is algebraically closed, hence
`HasEnoughRootsOfUnity ℂ _`). None of these lemmas mention number fields or Dirichlet density;
they are kept in the root namespace as candidates for upstreaming to mathlib.
-/

noncomputable section

private theorem sum_eq_zero_of_mulLeft_mul_const_aux {H : Type*} [Group H] [Fintype H] {M₀ : Type*}
    [Semiring M₀] [IsRightCancelMulZero M₀] (f : H → M₀) (h₀ : H) {c : M₀} (hc : c ≠ 1)
    (hf : ∀ h, f (h₀ * h) = c * f h) : ∑ h : H, f h = 0 := by
  refine eq_zero_of_mul_eq_self_left hc ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective (h₀ * ·) (Group.mulLeft_bijective h₀) _ _ fun h ↦ (hf h).symm

/-- **Character-column orthogonality** for a finite commutative group `G`: for `g ≠ 1`, the sum
of `χ g` over all characters `χ : G →* Rˣ`, valued in a field `R` with enough roots of unity,
vanishes. -/
theorem sum_char_apply_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Finite G] {R : Type*} [Field R]
    [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] {g : G} (hg : g ≠ 1) :
    ∑ χ : G →* Rˣ, ((χ g : Rˣ) : R) = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R hg
  exact sum_eq_zero_of_mulLeft_mul_const_aux _ χ₀ (fun h ↦ hχ₀ (Units.ext h))
    fun χ ↦ by rw [MonoidHom.mul_apply, Units.val_mul]

/-- **Character-row orthogonality** for a finite commutative group `G`: for a nontrivial character
`χ : G →* Rˣ`, the sum of `χ g` over all `g : G` vanishes. -/
theorem sum_char_self_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G] {R : Type*} [Field R]
    {χ : G →* Rˣ} (hχ : χ ≠ 1) : ∑ g : G, ((χ g : Rˣ) : R) = 0 := by
  obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.mp hχ
  rw [MonoidHom.one_apply] at hg₀
  exact sum_eq_zero_of_mulLeft_mul_const_aux _ g₀ (fun h ↦ hg₀ (Units.ext h))
    fun g ↦ by rw [map_mul, Units.val_mul]

/-- **Finite-abelian Fourier inversion.** If every nontrivial character moment of `f : G → R`
vanishes — `∑ s, χ s · f s = 0` for each `χ ≠ 1` — then `f` is recovered from its average: for
every `u`, `(#(G →* Rˣ)) · f u = ∑ s, f s`. The proof expands the right side by column
orthogonality (`sum_char_apply_eq_zero_of_ne_one`) and collapses the character sum to its
principal term using the hypothesis. -/
theorem card_mul_eq_sum_of_sum_char_mul_eq_zero {G : Type*} [CommGroup G] [Fintype G] {R : Type*}
    [Field R] [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] (f : G → R)
    (hf : ∀ χ : G →* Rˣ, χ ≠ 1 → ∑ s : G, ((χ s : Rˣ) : R) * f s = 0) (u : G) :
    (Fintype.card (G →* Rˣ) : R) * f u = ∑ s : G, f s := by
  classical
  have horth : ∀ s : G, (∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R))
      = if s = u then (Fintype.card (G →* Rˣ) : R) else 0 := by
    intro s
    by_cases hs : s = u
    · subst hs; simp
    · rw [if_neg hs]
      exact sum_char_apply_eq_zero_of_ne_one fun h ↦ hs (inv_mul_eq_one.mp h).symm
  calc (Fintype.card (G →* Rˣ) : R) * f u
      = ∑ s : G, (if s = u then (Fintype.card (G →* Rˣ) : R) else 0) * f s := by
        simp
    _ = ∑ s : G, (∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R)) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [horth s]
    _ = ∑ s : G, ∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_mul]
    _ = ∑ χ : G →* Rˣ, ∑ s : G, ((χ (u⁻¹ * s) : Rˣ) : R) * f s := Finset.sum_comm
    _ = ∑ χ : G →* Rˣ, ((χ u⁻¹ : Rˣ) : R) * ∑ s : G, ((χ s : Rˣ) : R) * f s := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, Units.val_mul, mul_assoc]
    _ = ∑ s : G, f s := by
        rw [Finset.sum_eq_single_of_mem (1 : G →* Rˣ) (Finset.mem_univ _)
          fun χ _ hχ ↦ by rw [hf χ hχ, mul_zero]]
        simp

/-- **Vanishing nontrivial Fourier coefficients force a constant.** If every nontrivial character
moment of `f : G → R` vanishes (`∑ s, χ s · f s = 0` for `χ ≠ 1`), then `f` takes the same value at
every pair of points. Immediate from `card_mul_eq_sum_of_sum_char_mul_eq_zero` (both values equal
the common average) after cancelling the nonzero dual cardinality (invertible since `R` has
characteristic zero). -/
theorem eq_of_sum_char_mul_eq_zero {G : Type*} [CommGroup G] [Fintype G] {R : Type*} [Field R]
    [CharZero R] [HasEnoughRootsOfUnity R (Monoid.exponent G)]
    (f : G → R) (hf : ∀ χ : G →* Rˣ, χ ≠ 1 → ∑ s : G, ((χ s : Rˣ) : R) * f s = 0) (u u' : G) :
    f u = f u' := by
  have : Fintype (G →* Rˣ) := Fintype.ofFinite _
  have hcard0 : (Fintype.card (G →* Rˣ) : R) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard0
    ((card_mul_eq_sum_of_sum_char_mul_eq_zero f hf u).trans
      (card_mul_eq_sum_of_sum_char_mul_eq_zero f hf u').symm)

end
end

/-! ### Upstream module `CebotarevDensity/ForMathlib/LatticePointCount.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Effective lattice-point count with a Lipschitz-boundary error term

The effective (with explicit `O(tᵈ⁻¹)` rate) strengthening of
`tendsto_card_div_pow_atTop_volume`: for a bounded measurable region whose boundary is
covered by finitely many Lipschitz images of the unit cube, the number of points of the
scaled integer lattice inside the region equals the volume times `nᵈ` up to `O(nᵈ⁻¹)`.

This is the single deepest analytic input to the class-field-theory-free formalisation of
Chebotarev's density theorem: it upgrades the leading-term ideal count to an effective count
with a power-saving error, hence the analytic continuation of the abelian `L`-functions past
`Re s = 1`. It is stated here for a future mathlib contribution.

## Strategy

Following the boundary-cell argument of Lang, GTM 110 Ch. VI §3 Theorem 3 (p. 129) and
Widmer / Gun–Ramaré–Sivaraman: the number of points of the scaled lattice `n⁻¹·ℤ^ι` in `s`
differs from `vol(s)·nᵈ` by at most the number of grid cells of the `n⁻¹ℤ^ι` grid that meet
the frontier `∂s` (`abs_card_inter_sub_volume_mul_pow_le`); that count is `O(nᵈ⁻¹)` because
`∂s` is a finite union of Lipschitz images of the unit cube `[0,1]ᵈ⁻¹`
(`ncard_index_image_frontier_le`, via the single-chart bound `ncard_index_image_chart_le`).

## Main results

* `Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le`: the terminal export.
* `Chebotarev.abs_card_inter_sub_volume_mul_pow_le`,
  `Chebotarev.ncard_index_image_le_of_diam_le`,
  `Chebotarev.setFinite_index_image_of_isBounded`: building blocks reused by the unit-grid
  ideal-congruence count.

## References

* Serge Lang, *Algebraic Number Theory*, 2nd ed., GTM 110, Springer 1994, Ch. V §2 and
  Ch. VI §3 (Theorem 3), p. 129 (the boundary-cell estimate).
* S. Gun, O. Ramaré, J. Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243
  (2023) 13–37, §3.3 (Lipschitz class of the boundary) and §3.5 (counting points), after
  K. Debaene.
-/

open _root_.Submodule Pointwise _root_.MeasureTheory _root_.Set BoxIntegral.unitPartition

namespace Chebotarev

section Sublemmas

variable {ι : Type*} [Fintype ι]

private lemma ceil_natCast_mul_le_ceil_natCast_mul_add (n : ℕ) {a b r : ℝ} (h : a ≤ b + r) :
    (⌈(n : ℝ) * a⌉ : ℤ) ≤ ⌈(n : ℝ) * b⌉ + ⌈(n : ℝ) * r⌉ :=
  calc (⌈(n : ℝ) * a⌉ : ℤ)
      ≤ ⌈(n : ℝ) * b + (n : ℝ) * r⌉ :=
        Int.ceil_le_ceil (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ ⌈(n : ℝ) * b⌉ + ⌈(n : ℝ) * r⌉ := Int.ceil_add_le _ _

/-- The `index n`-image of a bounded set is finite: only finitely many cells of the `n⁻¹ℤ^ι`
grid meet a bounded set. -/
theorem setFinite_index_image_of_isBounded (n : ℕ) {T : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded T) : (index n '' T).Finite := by
  classical
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ι → ℝ)
  set F : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ : ι ↦ Finset.Icc (⌈-((n : ℝ) * R)⌉ - 1) (⌈(n : ℝ) * R⌉ - 1) with hF
  refine Set.Finite.subset (Finset.finite_toSet F) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, index_apply]
  intro i
  have hxi : |x i| ≤ R := by
    have hd : dist (x i) ((0 : ι → ℝ) i) ≤ dist x 0 := dist_le_pi_dist x 0 i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at hd
    exact hd.trans (by simpa [Real.dist_eq] using hR hx)
  rcases abs_le.mp hxi with ⟨hlo, hhi⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1,
    sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1⟩

/-- **Bounded-diameter cell incidence.** A set `T ⊆ ι → ℝ` of diameter `≤ r` meets at most
`(2⌈n·r⌉₊ + 1)ᵈ` cells of the `n⁻¹ℤ^ι` grid, i.e. its `index n`-image has at most that many
points. (Here `ι → ℝ` carries the sup metric, so a cube of side `1/n` has diameter `1/n`.) -/
theorem ncard_index_image_le_of_diam_le (n : ℕ) [NeZero n] {T : Set (ι → ℝ)} {r : ℝ}
    (hr : 0 ≤ r) (hdiam : Metric.diam T ≤ r) (hbdd : Bornology.IsBounded T) :
    (index n '' T).ncard ≤ (2 * ⌈(n : ℝ) * r⌉₊ + 1) ^ Fintype.card ι := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [image_empty, ncard_empty, zero_le]
  set K : ℕ := ⌈(n : ℝ) * r⌉₊ with hK
  set c : ι → ℤ := index n x₀ with hc
  set F : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (c i - K) (c i + K) with hF
  have hsub : index n '' T ⊆ ↑F := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hdx : |x i - x₀ i| ≤ r := by
      have h1 : dist (x i) (x₀ i) ≤ dist x x₀ := dist_le_pi_dist x x₀ i
      rw [Real.dist_eq] at h1
      exact h1.trans ((Metric.dist_le_diam_of_mem hbdd hx hx₀).trans hdiam)
    rcases abs_le.mp hdx with ⟨hlo, hhi⟩
    have hKeq : (K : ℤ) = ⌈(n : ℝ) * r⌉ := hK ▸ Int.natCast_ceil_eq_ceil (by positivity)
    have hub :=
      ceil_natCast_mul_le_ceil_natCast_mul_add n (a := x i) (b := x₀ i) (r := r) (by linarith)
    have hlb :=
      ceil_natCast_mul_le_ceil_natCast_mul_add n (a := x₀ i) (b := x i) (r := r) (by linarith)
    simp only [index_apply, hc]
    constructor <;> lia
  refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, hF, Fintype.card_piFinset]
  have hcard : ∀ i, (Finset.Icc (c i - K) (c i + K)).card = 2 * K + 1 := by
    intro i
    rw [Int.card_Icc]
    lia
  rw [Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_const, Finset.card_univ]

omit [Fintype ι] in
private lemma index_mem_image_frontier_of_box_meet_not_subset {n : ℕ} [NeZero n]
    {s : Set (ι → ℝ)} {ν : ι → ℤ} (hmeet : ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty)
    (hnsub : ¬ (box n ν : Set (ι → ℝ)) ⊆ s) : ν ∈ index n '' frontier s := by
  have hconn : IsPreconnected (box n ν : Set (ι → ℝ)) := by
    rw [BoxIntegral.Box.coe_eq_pi]
    exact (convex_pi fun _ _ ↦ convex_Ioc _ _).isPreconnected
  obtain ⟨xc, hxcb, hxcs⟩ : ((box n ν : Set (ι → ℝ)) ∩ sᶜ).Nonempty := by
    rw [Set.not_subset] at hnsub
    exact hnsub.imp fun _ ⟨hx, hxs⟩ ↦ ⟨hx, hxs⟩
  by_contra hcon
  have hcon' : (box n ν : Set (ι → ℝ)) ∩ frontier s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxb, hxf⟩
    exact hcon ⟨x, hxf, mem_box_iff_index.mp hxb⟩
  have hsplit : (box n ν : Set (ι → ℝ)) ⊆ interior s ∪ (closure s)ᶜ := by
    intro x hx
    by_contra hxc
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hxc
    exact (Set.eq_empty_iff_forall_notMem.mp hcon' x) ⟨hx, hxc.2, hxc.1⟩
  rcases hconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsplit
    with hsub | hsub
  · exact hxcs (interior_subset (hsub hxcb))
  · obtain ⟨x, hxb, hxs⟩ := hmeet
    exact (hsub hxb) (subset_closure hxs)

private lemma measureReal_biUnion_box (n : ℕ) [NeZero n] (t : Finset (ι → ℤ)) :
    volume.real (⋃ ν ∈ t, (box n ν : Set (ι → ℝ))) = t.card / (n : ℝ) ^ Fintype.card ι := by
  have hvol_box : ∀ ν : ι → ℤ,
      volume.real (box n ν : Set (ι → ℝ)) = 1 / (n : ℝ) ^ Fintype.card ι := by
    intro ν
    rw [measureReal_def, volume_box]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [measureReal_biUnion_finset (fun ν _ ν' _ h ↦ disjoint.mp h)
    (fun ν _ ↦ (box n ν).measurableSet_coe) (fun ν _ ↦ (box n ν).isBounded.measure_lt_top.ne)]
  simp_rw [hvol_box]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Count ↔ volume bridge.** The number of points of `n⁻¹ℤ^ι` in a bounded measurable `s`
differs from `vol(s)·nᵈ` by at most the number of grid cells meeting `∂s`. This is the
effective form of the sandwich behind `tendsto_card_div_pow_atTop_volume`. -/
theorem abs_card_inter_sub_volume_mul_pow_le {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s) {n : ℕ} (hn : 1 ≤ n) :
    |(Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) : ℝ)
        - volume.real s * (n : ℝ) ^ Fintype.card ι|
      ≤ (index n '' frontier s).ncard := by
  classical
  have hne : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne.out
  have hvs : volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  set Inside : Set (ι → ℤ) := {ν | (box n ν : Set (ι → ℝ)) ⊆ s}
  set Meet : Set (ι → ℤ) := {ν | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}
  set Bd : Set (ι → ℤ) := index n '' frontier s
  have hInsideFin : Inside.Finite := setFinite_index n hmeas.nullMeasurableSet hvs
  have hBdFin : Bd.Finite :=
    setFinite_index_image_of_isBounded n (hbdd.closure.subset frontier_subset_closure)
  have hMeetSub : Meet ⊆ index n '' s := by
    rintro ν ⟨x, hxb, hxs⟩
    exact ⟨x, hxs, mem_box_iff_index.mp hxb⟩
  have hMeetFin : Meet.Finite :=
    (setFinite_index_image_of_isBounded n hbdd).subset hMeetSub
  set Tag : Set (ι → ℤ) := {ν | tag n ν ∈ s} with hTag
  have himg : index n '' (s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag := by
    ext ν
    simp only [hTag, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hxs, hxL⟩, rfl⟩
      rwa [tag_index_eq_self_of_mem_smul_span n hxL]
    · intro hν
      exact ⟨tag n ν, ⟨hν, tag_mem_smul_span n ν⟩, index_tag n ν⟩
  have hNeq : Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag.ncard := by
    rw [Nat.card_coe_set_eq, ← himg]
    refine (Set.InjOn.ncard_image ?_).symm
    intro x hx y hy h
    exact eq_of_mem_smul_span_of_index_eq_index n hx.2 hy.2 h
  have hIT : Inside ⊆ Tag := fun ν hν ↦ hν (tag_mem n ν)
  have hTM : Tag ⊆ Meet := fun ν hν ↦ ⟨tag n ν, tag_mem n ν, hν⟩
  have hMIB : Meet ⊆ Inside ∪ Bd := by
    intro ν hν
    by_cases hsub : (box n ν : Set (ι → ℝ)) ⊆ s
    · exact Or.inl hsub
    · exact Or.inr (index_mem_image_frontier_of_box_meet_not_subset hν hsub)
  have hcard_IT : Inside.ncard ≤ Tag.ncard :=
    Set.ncard_le_ncard hIT (hMeetFin.subset hTM)
  have hcard_TM : Tag.ncard ≤ Meet.ncard := Set.ncard_le_ncard hTM hMeetFin
  have hcard_MIB : Meet.ncard ≤ Inside.ncard + Bd.ncard :=
    (Set.ncard_le_ncard hMIB (hInsideFin.union hBdFin)).trans (Set.ncard_union_le _ _)
  set V : ℝ := volume.real s * (n : ℝ) ^ Fintype.card ι with hV
  have hnpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := by positivity
  have hcardI : (hInsideFin.toFinset).card = Inside.ncard :=
    (Set.ncard_eq_toFinset_card _ hInsideFin).symm
  have hcardM : (hMeetFin.toFinset).card = Meet.ncard :=
    (Set.ncard_eq_toFinset_card _ hMeetFin).symm
  have hvol_lower : (Inside.ncard : ℝ) ≤ V := by
    have hsub : (⋃ ν ∈ hInsideFin.toFinset, (box n ν : Set (ι → ℝ))) ⊆ s :=
      Set.iUnion₂_subset fun ν hν ↦ hInsideFin.mem_toFinset.mp hν
    have hle := measureReal_mono hsub hvs
    rw [measureReal_biUnion_box n hInsideFin.toFinset, hcardI, div_le_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hvol_upper : V ≤ (Meet.ncard : ℝ) := by
    have hsub : s ⊆ ⋃ ν ∈ hMeetFin.toFinset, (box n ν : Set (ι → ℝ)) := by
      intro x hxs
      refine Set.mem_iUnion₂.mpr ⟨index n x, hMeetFin.mem_toFinset.mpr ?_,
        mem_box_iff_index.mpr rfl⟩
      exact ⟨x, mem_box_iff_index.mpr rfl, hxs⟩
    have hfinU : volume (⋃ ν ∈ hMeetFin.toFinset, (box n ν : Set (ι → ℝ))) ≠ ⊤ :=
      (measure_biUnion_finset_le _ _).trans_lt (by
        simp only [volume_box]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by finiteness) |>.ne
    have hle := measureReal_mono hsub hfinU
    rw [measureReal_biUnion_box n hMeetFin.toFinset, hcardM, le_div_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hITr : (Inside.ncard : ℝ) ≤ (Tag.ncard : ℝ) := by exact_mod_cast hcard_IT
  have hMIBr : (Meet.ncard : ℝ) ≤ (Inside.ncard : ℝ) + (Bd.ncard : ℝ) := by
    exact_mod_cast hcard_MIB
  have hTMr : (Tag.ncard : ℝ) ≤ (Meet.ncard : ℝ) := by exact_mod_cast hcard_TM
  rw [hNeq, abs_le]
  exact ⟨by linarith, by linarith⟩

end Sublemmas

end Chebotarev

end

/-! ### Upstream module `CebotarevDensity/ForMathlib/NormLeOneLipschitz.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Lipschitz parametrization of the frontier of `normLeOne K`

Mathlib proves that the frontier of the norm-`≤ 1` part of the fundamental cone has measure
zero (`volume_frontier_normLeOne`). For the *effective* lattice-point count
(`Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le`) one needs the stronger,
quantitative regularity: the frontier of the `realSpace` image
`normAtAllPlaces '' (normLeOne K)` is covered by **finitely many Lipschitz images of the unit
cube** `[0,1]^{r-1}`, `r = #InfinitePlace K`. This is the Lipschitz-boundary input of
Gun–Ramaré–Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243 (2023), §3.3
(after Debaene); it feeds the boundary-cell estimate of Widmer / Lang (GTM 110, Ch. V §2).

## Main definitions

* `Chebotarev.clampUnit`: the coordinatewise retraction of `ι → ℝ` onto the unit cube `Icc 0 1`.
* `Chebotarev.faceMapZero`, `Chebotarev.faceMapSide`: cube parametrizations of the `w₀`-face and
  side faces of the box boundary, transported through `expMapBasis`.
* `Chebotarev.frontierCoverFamily`: the finite family covering the `realSpace` frontier.
* `Chebotarev.liftToMixed`: the lift of a `realSpace`-valued cover map to a `mixedSpace`-valued
  one along the fibres of `normAtAllPlaces`.

## Main results

* `Chebotarev.normLeOne_frontier_lipschitz_cover`: the frontier of `normAtAllPlaces '' normLeOne K`
  in `realSpace K` is covered by finitely many `M`-Lipschitz images of `[0,1]^{r-1}`.
* `Chebotarev.normLeOne_frontier_lipschitz_cover_mixedSpace`: the corresponding cover of
  `frontier (normLeOne K)` in `mixedSpace K`, of dimension `d-1 = finrank ℚ K - 1`.
* `Chebotarev.normLeOne_frontier_lipschitz_cover_index`: the cover transported to the standard
  Euclidean coordinate space `index K → ℝ`, the exact `hlip` hypothesis of the lattice-point count.

## Implementation notes

The proof rests entirely on mathlib's parametrization
`normAtAllPlaces '' (normLeOne K) = expMapBasis '' (paramSet K)` where
`paramSet K = Iic 0 × [0,1)^{r-1}` (in the `completeBasis` coordinates), in three layers.

The `realSpace` cover:
1. `expMapBasis` is an open injective map (`OpenPartialHomeomorph` with source `univ`), so
   `frontier (expMapBasis '' paramSet K) ⊆ expMapBasis '' (∂ paramSet K) ∪ {0}`, the `{0}`
   accounting for the closure points escaping to norm `0` as the `w₀`-coordinate `→ -∞`
   (`frontier_image_paramSet_subset`).
2. The box boundary `∂ paramSet K` consists of the face `{x w₀ = 0}` and the side faces
   `{x i = a}`, `a ∈ {0,1}`, `i ≠ w₀`.
3. On the `w₀`-face, `expMapBasis` itself restricted to the compact cube parametrizes the
   image (`faceMapZero`). On a side face the `w₀`-direction is unbounded, but
   `expMapBasis x = exp (x w₀) • expMapBasis (x [w₀ => 0])` (`expMapBasis_apply''`), so the
   substitution `t = exp (x w₀) ∈ (0,1]` linearizes it: the face image is parametrized by the
   compact cube via `faceMapSide`, with `t` taking the cube slot freed by pinning `x i = a`.
4. All parametrizations are restrictions of globally `C¹` maps to the compact convex cube,
   hence Lipschitz there (`ContDiff.locallyLipschitz` +
   `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`); composing with the `1`-Lipschitz
   cube clamp `clampUnit` makes them globally Lipschitz without changing the cube image.

The lift to `mixedSpace K` parametrizes the fibres of `normAtAllPlaces`: a fibre over a
nonnegative `y : realSpace K` is fixed by the signs of the real coordinates (a finite choice
folded into the index) and the phases of the complex coordinates (the extra `r₂` cube
coordinates, via the polar form `z = ‖z‖ · exp((2π θ − π) i)`, `θ ∈ [0,1]`). This turns the
`r − 1` cube coordinates into `(r − 1) + r₂ = d − 1` coordinates, `d = finrank ℚ K`.

Finally the cover is transported to the standard coordinate space `index K → ℝ` (sup metric,
lattice `ℤ^ι`) via the continuous linear chart `(stdBasis K).equivFunL`, inflating the Lipschitz
constants by `‖·‖₊` and relabelling the cube dimension along
`Fintype.card (index K) - 1 = finrank ℚ K - 1`.

## References

* Gun, Ramaré, Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243 (2023), §3.3.
* Lang, *Algebraic Number Theory*, GTM 110, Ch. V §2 (Widmer's boundary-cell estimate).
-/

noncomputable section

namespace Chebotarev

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem Set

open scoped _root_.NNReal

/-- The coordinatewise retraction of `ι → ℝ` onto the unit cube `Set.Icc 0 1`, given by
`Set.projIcc` in each coordinate. -/
def clampUnit (ι : Type*) (c : ι → ℝ) : ι → ℝ := fun i ↦ (Set.projIcc 0 1 zero_le_one (c i) : ℝ)

theorem clampUnit_mem_Icc (ι : Type*) (c : ι → ℝ) : clampUnit ι c ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.1,
    fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.2⟩

theorem clampUnit_eq_self {ι : Type*} {c : ι → ℝ} (hc : c ∈ Icc (0 : ι → ℝ) 1) :
    clampUnit ι c = c :=
  funext fun i ↦ congrArg _ (Set.projIcc_of_mem _ ⟨hc.1 i, hc.2 i⟩)

/-- A map into a finite pi type is `1`-Lipschitz once each output coordinate's `edist` is
bounded by the input `edist`. The pi-codomain companion of `LipschitzWith.eval`. -/
private theorem lipschitzWith_one_of_edist_apply_le {α κ : Type*} {β : κ → Type*}
    [PseudoEMetricSpace α] [∀ j, PseudoEMetricSpace (β j)] [Fintype κ] {F : α → ∀ j, β j}
    (h : ∀ c d j, edist (F c j) (F d j) ≤ edist c d) : LipschitzWith 1 F :=
  LipschitzWith.of_edist_le fun c d ↦ by
    rw [edist_pi_def]
    exact Finset.sup_le fun j _ ↦ h c d j

theorem lipschitzWith_clampUnit (ι : Type*) [Fintype ι] : LipschitzWith 1 (clampUnit ι) :=
  lipschitzWith_one_of_edist_apply_le fun c d i ↦ (Subtype.edist_eq _ _).symm.trans_le <|
    (((LipschitzWith.projIcc zero_le_one).edist_le_mul (c i) (d i)).trans_eq
      (one_mul _)).trans (edist_le_pi_edist c d i)

/-- A globally `C¹` map into `κ → ℝ`, pre-composed with the cube clamp, is globally Lipschitz;
its image of the unit cube is unchanged. The Lipschitz constant comes from compactness of the
cube (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`). -/
theorem exists_lipschitzWith_comp_clampUnit {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → κ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ M : ℝ≥0, LipschitzWith M (f ∘ clampUnit ι) := by
  have hl := hf.locallyLipschitz.locallyLipschitzOn (s := Icc (0 : ι → ℝ) 1)
  obtain ⟨M, hM⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨M, fun c d ↦ (hM (clampUnit_mem_Icc ι c) (clampUnit_mem_Icc ι d)).trans ?_⟩
  gcongr
  simpa using (lipschitzWith_clampUnit ι).edist_le_mul c d

variable (K : Type*) [Field K] [NumberField K]

theorem contDiff_expMapBasis {n : WithTop ℕ∞} : ContDiff ℝ n (⇑(expMapBasis (K := K))) := by
  classical
  rw [show ⇑(expMapBasis (K := K)) = fun x : realSpace K ↦
      Real.exp (x w₀) • fun w : InfinitePlace K ↦
        ∏ i : {w // w ≠ w₀}, w (fundSystem K (equivFinRank.symm i)) ^ x i from
    funext expMapBasis_apply']
  fun_prop (disch := exact fun x ↦ (InfinitePlace.pos_iff.mpr (by simp)).ne')

open scoped Classical in
/-- Parametrization of the `expMapBasis`-image of the `w₀`-face `{x | x w₀ = 0}` of
`paramSet K`: plug `0` in the `w₀`-slot and the cube coordinates in the remaining slots. -/
def faceMapZero (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  expMapBasis fun w ↦ if hw : w = w₀ then 0 else c ⟨w, hw⟩

open scoped Classical in
/-- Parametrization of the `expMapBasis`-image of a side face `{x | x i = a}` (`i ≠ w₀`,
`a ∈ {0,1}`) of `paramSet K`. The `w₀`-direction of the face is the unbounded `Iic 0`; the
substitution `t = exp (x w₀) ∈ (0,1]` (`expMapBasis_apply''`) turns it into the cube coordinate
`c i` — the slot freed by pinning `x i = a`:
`faceMapSide i a c = (c i) • expMapBasis (x [w₀ => 0, i => a, w => c w])`. -/
def faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ)
    (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  c i • expMapBasis fun w ↦ if hw : w = w₀ then 0 else if (⟨w, hw⟩ : {w // w ≠ w₀}) = i then a
    else c ⟨w, hw⟩

open scoped Classical in
theorem contDiff_faceMapZero : ContDiff ℝ 1 (faceMapZero K) := by
  refine (contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_)
  by_cases hw : w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simpa only [dif_neg hw] using contDiff_apply ℝ ℝ _

open scoped Classical in
theorem contDiff_faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ) :
    ContDiff ℝ 1 (faceMapSide K i a) := by
  refine (contDiff_apply ℝ ℝ i).smul ((contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_))
  by_cases hw : w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simp only [dif_neg hw]
    by_cases hi : (⟨w, hw⟩ : {w // w ≠ w₀}) = i
    · simpa only [if_pos hi] using contDiff_const
    · simpa only [if_neg hi] using contDiff_apply ℝ ℝ _

/-- **Abstract topological core.** For an open injective map `f` and a set `s`, if the closure of
`f '' s` is contained in `f '' closure s` together with one extra point `p`, then the frontier of
`f '' s` is contained in the image of the boundary `closure s \ interior s` together with `p`:
`frontier (f '' s) = closure (f '' s) \ interior (f '' s)` shrinks under `closure (f '' s) ⊆
f '' closure s ∪ {p}` (numerator) and `f '' interior s ⊆ interior (f '' s)`
(`IsOpenMap.image_interior_subset`, denominator), then `f '' closure s \ f '' interior s =
f '' (closure s \ interior s)` by injectivity (`Set.image_sdiff`).

The number-field instance `frontier_image_paramSet_subset` is the special case
`f = expMapBasis`, `s = paramSet K`, `p = 0`, the `{0}` accounting for the closure points
escaping to norm `0` as the `w₀`-coordinate `→ -∞`. -/
theorem frontier_image_subset_of_closure_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (hfi : Function.Injective f) {s : Set X}
    {p : Y} (hcl : closure (f '' s) ⊆ f '' closure s ∪ {p}) :
    frontier (f '' s) ⊆ f '' (closure s \ interior s) ∪ {p} := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib, ← Set.image_sdiff hfi]
  exact Set.union_subset_union_right _ Set.sdiff_subset

/-- **Topological reduction.** Since `expMapBasis` is open and injective with source `univ`,
the frontier of `expMapBasis '' paramSet K` is contained in the image of the box boundary
`closure (paramSet K) \ interior (paramSet K)`, together with `{0}` (the escape to norm `0`):
`closure (expMapBasis '' paramSet K) ⊆ compactSet K = expMapBasis '' closure (paramSet K) ∪ {0}`.
The abstract content is `frontier_image_subset_of_closure_subset`. -/
theorem frontier_image_paramSet_subset :
    frontier (expMapBasis '' paramSet K) ⊆
      expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ∪ {0} :=
  frontier_image_subset_of_closure_subset
    (fun _ hU ↦ expMapBasis.isOpen_image_of_subset_source hU (by simp [expMapBasis_source]))
    (injective_expMapBasis K)
    (compactSet_eq_union K ▸ (isCompact_compactSet K).isClosed.closure_subset_iff.mpr
      ((Set.image_mono subset_closure).trans (expMapBasis_closure_subset_compactSet K)))

open scoped Classical in
private theorem expMapBasis_mem_iUnion_faceMapSide
    {y : realSpace K} {w : InfinitePlace K} (hwe : w ≠ w₀) (hw₀ : y w₀ ≤ 0)
    (hIcc : ∀ v : InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0 : ℝ) 1) (ha : y w = 0 ∨ y w = 1) :
    (expMapBasis y : realSpace K) ∈
      ⋃ i : {w : InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1} : Set ℝ),
        faceMapSide K i a '' Icc 0 1 := by
  set i : {w : InfinitePlace K // w ≠ w₀} := ⟨w, hwe⟩ with hi
  set c : {w : InfinitePlace K // w ≠ w₀} → ℝ :=
    fun j ↦ if j = i then Real.exp (y w₀) else y j.1 with hc
  have hcmem : c ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> simp only [hc] <;> split_ifs
    · exact Real.exp_nonneg _
    · exact (hIcc j.1 j.2).1
    · exact Real.exp_le_one_iff.mpr hw₀
    · exact (hIcc j.1 j.2).2
  have hkey : faceMapSide K i (y w) c = expMapBasis y := by
    have hci : c i = Real.exp (y w₀) := by simp [hc]
    have hfun : (fun w' ↦ if hw' : w' = w₀ then (0 : ℝ) else
        if (⟨w', hw'⟩ : {w // w ≠ w₀}) = i then y w else c ⟨w', hw'⟩) =
        fun w' ↦ if w' = w₀ then 0 else y w' := by
      funext w'
      by_cases hw'₀ : w' = w₀
      · simp only [dif_pos hw'₀, if_pos hw'₀]
      · simp only [dif_neg hw'₀, if_neg hw'₀]
        by_cases hw'w : (⟨w', hw'₀⟩ : {w // w ≠ w₀}) = i
        · obtain rfl : w' = w := by rw [hi, Subtype.mk_eq_mk] at hw'w; exact hw'w
          simp only [if_pos hw'w]
        · simp only [hc, if_neg hw'w]
    rw [faceMapSide, expMapBasis_apply'' y, hci, hfun]
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨y w, ?_, ⟨c, hcmem, hkey⟩⟩⟩
  rcases ha with h | h <;> simp [h]

/-- **Face covering.** Every point of the image of the box boundary, together with `0`, lies in
a face-parametrization image of the unit cube: a boundary point has `x w₀ = 0` (the `w₀`-face,
covered by `faceMapZero`) or `x i ∈ {0,1}` for some `i ≠ w₀` (a side face, covered by
`faceMapSide i a` via `t = exp (x w₀)`); `0` itself is the `t = 0` slice of any side face, or
the value of the (degenerate, `r = 1`) zero map handled in the final assembly. -/
theorem image_boundary_subset_faces :
    expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ⊆
      faceMapZero K '' Icc 0 1 ∪
        ⋃ i : {w : InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1} : Set ℝ),
          faceMapSide K i a '' Icc 0 1 := by
  classical
  rintro _ ⟨y, ⟨hyc, hyni⟩, rfl⟩
  rw [closure_paramSet, Set.mem_univ_pi] at hyc
  rw [interior_paramSet, Set.mem_univ_pi] at hyni
  push Not at hyni
  obtain ⟨w, hw⟩ := hyni
  have hw₀ : y w₀ ≤ 0 := by simpa using hyc w₀
  have hIcc : ∀ v : InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0 : ℝ) 1 := fun v hv ↦ by
    simpa [hv] using hyc v
  by_cases hwe : w = w₀
  · rw [if_pos hwe, Set.mem_Iio, not_lt, hwe] at hw
    have hy0 : y w₀ = 0 := le_antisymm hw₀ hw
    refine Or.inl ⟨fun i ↦ y i.1, ⟨fun i ↦ (hIcc i.1 i.2).1, fun i ↦ (hIcc i.1 i.2).2⟩, ?_⟩
    rw [faceMapZero]
    congr 1
    funext v
    by_cases hv : v = w₀
    · rw [dif_pos hv, hv, hy0]
    · simp only [dif_neg hv]
  · rw [if_neg hwe] at hw
    have h1 := hIcc w hwe
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hw
    refine Or.inr (expMapBasis_mem_iUnion_faceMapSide K hwe hw₀ hIcc ?_)
    rcases hw with h | h
    · exact Or.inl (le_antisymm h h1.1)
    · exact Or.inr (le_antisymm h1.2 h)

/-- Relabel cube coordinates `Fin (#InfinitePlace K - 1) → ℝ` by the non-distinguished places
`{w ≠ w₀}` via `equivFinRank`. -/
def cubeRelabel (c : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) :
    {w : InfinitePlace K // w ≠ w₀} → ℝ :=
  fun j ↦ c (equivFinRank.symm j)

open scoped Classical in
theorem lipschitzWith_cubeRelabel : LipschitzWith 1 (cubeRelabel K) :=
  lipschitzWith_one_of_edist_apply_le (F := cubeRelabel K)
    fun c d j ↦ edist_le_pi_edist c d (equivFinRank.symm j)

theorem cubeRelabel_mem_Icc {c : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ}
    (hc : c ∈ Icc (0 : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1) :
    cubeRelabel K c ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 :=
  ⟨fun _ ↦ hc.1 _, fun _ ↦ hc.2 _⟩

theorem exists_cubeRelabel_eq {c' : {w : InfinitePlace K // w ≠ w₀} → ℝ}
    (hc' : c' ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1) :
    ∃ c ∈ Icc (0 : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1, cubeRelabel K c = c' :=
  ⟨fun j ↦ c' (equivFinRank j), ⟨fun j ↦ hc'.1 _, fun j ↦ hc'.2 _⟩,
    funext fun j ↦ by simp [cubeRelabel]⟩

/-- The finite family covering the frontier: the zero map (index `inl ()`), the `w₀`-face map
(`inr (inl ())`), and the side-face maps `faceMapSide i a` for `i ≠ w₀`, `a ∈ {0,1}`
(`inr (inr (i, b))`, `a = if b then 1 else 0`), each post-clamped to the unit cube and relabelled
through `cubeRelabel`. -/
def frontierCoverFamily :
    (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) →
      (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K :=
  Sum.elim (fun _ _ ↦ 0)
    (Sum.elim (fun _ ↦ faceMapZero K ∘ clampUnit _ ∘ cubeRelabel K)
      fun p ↦ faceMapSide K p.1 (if p.2 then 1 else 0) ∘ clampUnit _ ∘ cubeRelabel K)

/-- Every member of `frontierCoverFamily` is `M`-Lipschitz for a common constant `M`: each face
map is `C¹` on the compact cube hence Lipschitz there (`exists_lipschitzWith_comp_clampUnit`), and
pre-composing with the `1`-Lipschitz `cubeRelabel` preserves the constant; take `M` to be the
supremum over the finitely many faces. -/
theorem exists_lipschitzWith_frontierCoverFamily :
    ∃ M : ℝ≥0, ∀ s, LipschitzWith M (frontierCoverFamily K s) := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_lipschitzWith_comp_clampUnit (contDiff_faceMapZero K)
  choose Ms hMs using fun p : {w : InfinitePlace K // w ≠ w₀} × Bool ↦
    exists_lipschitzWith_comp_clampUnit (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0))
  refine ⟨M₀ ⊔ Finset.univ.sup Ms, fun s ↦ ?_⟩
  rcases s with _ | _ | p
  · exact (LipschitzWith.const _).weaken zero_le
  · exact (hM₀.comp (lipschitzWith_cubeRelabel K)).weaken (by rw [mul_one]; exact le_sup_left)
  · exact ((hMs p).comp (lipschitzWith_cubeRelabel K)).weaken
      (by rw [mul_one]; exact le_sup_of_le_right (Finset.le_sup (Finset.mem_univ p)))

/-- The frontier of `normAtAllPlaces '' normLeOne K` is covered by the cube images of
`frontierCoverFamily`. The chain is: frontier → box-boundary image `∪ {0}`
(`frontier_image_paramSet_subset`) → the face images (`image_boundary_subset_faces`), then each
face image is the corresponding family member after undoing the relabelling
(`exists_cubeRelabel_eq`) and the clamp (`clampUnit_eq_self`), with `{0}` the value of the zero
map. -/
theorem frontier_subset_frontierCoverFamily :
    frontier (normAtAllPlaces '' normLeOne K) ⊆
      ⋃ s, frontierCoverFamily K s '' Icc 0 1 := by
  classical
  rw [normAtAllPlaces_normLeOne_eq_image]
  refine (frontier_image_paramSet_subset K).trans
    (Set.union_subset ((image_boundary_subset_faces K).trans (Set.union_subset ?_ ?_)) ?_)
  · rintro x ⟨c', hc', rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_cubeRelabel_eq K hc'
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), c, hc, ?_⟩
    change faceMapZero K (clampUnit _ (cubeRelabel K c)) = faceMapZero K (cubeRelabel K c)
    rw [clampUnit_eq_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, a, ha, c', hc', rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := exists_cubeRelabel_eq K hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then (1 : ℝ) else 0) = a := by
      rcases ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (i, b)), c, hc, ?_⟩
    change faceMapSide K i (if b then (1 : ℝ) else 0) (clampUnit _ (cubeRelabel K c)) = _
    rw [clampUnit_eq_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_iUnion.mpr ⟨Sum.inl (), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩

/-- The product distance estimate `dist (a u) (b v) ≤ ‖a‖ · dist u v + ‖v‖ · dist a b` in a
normed field, splitting `a u − b v = a (u − v) + (a − b) v`. -/
theorem dist_mul_le_norm_mul_dist {α : Type*} [NormedField α] (a b u v : α) :
    dist (a * u) (b * v) ≤ ‖a‖ * dist u v + ‖v‖ * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show a * u - b * v = a * (u - v) + (a - b) * v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖a - b‖ ‖v‖]

/-- The unit-circle exponential `t ↦ exp(t i)` is globally `1`-Lipschitz: it is `circleMap 0 1`,
which is `|R| = 1`-Lipschitz by `lipschitzWith_circleMap`. -/
theorem lipschitzWith_exp_ofReal_mul_I :
    LipschitzWith 1 (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [show (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) = circleMap 0 1 from
    funext fun t ↦ by simp [circleMap]]
  simpa using lipschitzWith_circleMap 0 1

/-- The phase reparametrization `θ ↦ exp((2π θ − π) i)` is `2π`-Lipschitz: it is the
unit-circle exponential (`1`-Lipschitz) composed with the `2π`-Lipschitz affine map
`θ ↦ 2π θ − π`. -/
theorem lipschitzWith_phase :
    LipschitzWith (2 * Real.pi).toNNReal
      (fun t : ℝ ↦
        Complex.exp ((2 * (Real.pi : ℂ) * (t : ℂ) - (Real.pi : ℂ)) * Complex.I)) := by
  have haff : LipschitzWith (2 * Real.pi).toNNReal (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show 2 * Real.pi * x - Real.pi - (2 * Real.pi * y - Real.pi) = 2 * Real.pi * (x - y) by
        ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcomp : (fun t : ℝ ↦
        Complex.exp ((2 * (Real.pi : ℂ) * (t : ℂ) - (Real.pi : ℂ)) * Complex.I))
      = (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        ∘ (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    funext t
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  rw [hcomp, ← one_mul (2 * Real.pi).toNNReal]
  exact lipschitzWith_exp_ofReal_mul_I.comp haff

/-- The per-place phase-modulus distance bound: with `uθ = exp((2π θ − π) i)`,
`dist (a uθc) (b uθd) ≤ ‖a‖ · (2π · dist θc θd) + dist a b`, using `‖uθd‖ = 1` and the
`2π`-Lipschitz phase. -/
theorem dist_mul_exp_phase_le (a b θc θd : ℝ) :
    dist ((a : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) * (θc : ℂ) - (Real.pi : ℂ)) * Complex.I))
        ((b : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) * Complex.I))
      ≤ ‖(a : ℂ)‖ * (2 * Real.pi * dist θc θd) + dist (a : ℂ) (b : ℂ) := by
  set ud := Complex.exp ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) * Complex.I) with hud
  refine (dist_mul_le_norm_mul_dist _ _ _ _).trans ?_
  have hav : ‖ud‖ = 1 := by
    rw [hud, Complex.norm_exp, show ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) *
      Complex.I).re = 0 by simp, Real.exp_zero]
  have hphase : dist (Complex.exp ((2 * (Real.pi : ℂ) * (θc : ℂ) - (Real.pi : ℂ)) * Complex.I)) ud
      ≤ 2 * Real.pi * dist θc θd := by
    have h := lipschitzWith_phase.dist_le_mul θc θd
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  rw [hav, one_mul]
  gcongr

/-- Polar parametrization of a complex coordinate by a phase in the unit interval: every
`z : ℂ` equals `‖z‖ · exp((2π θ − π) i)` for some `θ ∈ [0,1]` (`θ = (arg z + π)/(2π)`, lying in
`(0,1]` since `arg z ∈ (−π, π]`). -/
theorem exists_phase_mem_Icc_mul_exp (z : ℂ) :
    ∃ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
      (‖z‖ : ℂ) * Complex.exp ((2 * Real.pi * θ - Real.pi) * Complex.I) = z := by
  refine ⟨(z.arg + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity)
  · rw [div_le_one (by positivity)]
    linarith [Complex.arg_le_pi z]
  · have hreal : (2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi : ℝ) = z.arg := by
      field_simp
      ring
    rw [show ((2 : ℂ) * (Real.pi : ℂ) * (((z.arg + Real.pi) / (2 * Real.pi) : ℝ) : ℂ)
          - (Real.pi : ℂ))
        = ((2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi : ℝ) : ℂ) by
          push_cast; ring, hreal]
    exact Complex.norm_mul_exp_arg_mul_I z

open scoped Classical in
/-- The lift splits the `d − 1` cube coordinates into the `r − 1 = #InfinitePlace K − 1`
"modulus" coordinates (fed to a `realSpace`-valued cover map) and the `r₂` "phase" coordinates
(one per complex place). The cardinalities match: `(d − 1) = (r − 1) + r₂` follows from
`r₁ + 2 r₂ = d` (`card_add_two_mul_card_eq_rank`) and `r = r₁ + r₂`
(`card_eq_nrRealPlaces_add_nrComplexPlaces`), with `r ≥ 1` (`Fintype.card_pos`). -/
noncomputable def mixedCubeEquiv : Fin (Module.finrank ℚ K - 1)
    ≃ Fin (Fintype.card (InfinitePlace K) - 1) ⊕ {w : InfinitePlace K // IsComplex w} := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
    card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h2 : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  have h3 : nrComplexPlaces K = Fintype.card {w : InfinitePlace K // IsComplex w} := rfl
  lia

/-- Lift a `realSpace`-valued cover map `ψ` to a `mixedSpace`-valued map, using the first
`r − 1` cube coordinates as the modulus input to `ψ` and the last `r₂` coordinates as the phases
of the complex places, with the real places carrying the sign pattern `ε`.

At a real place `w` the coordinate is `± (ψ ·) w`; at a complex place `w` it is
`(ψ ·) w · exp((2π θ_w − π) i)`. By construction `normAtAllPlaces (liftToMixed ψ ε c) = ψ (…)`
whenever the modulus values `(ψ ·) w` are nonnegative. -/
noncomputable def liftToMixed (ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K)
    (ε : {w : InfinitePlace K // IsReal w} → Bool)
    (c : Fin (Module.finrank ℚ K - 1) → ℝ) : mixedSpace K :=
  (fun w : {w : InfinitePlace K // IsReal w} ↦
      (if ε w then (1 : ℝ) else -1) * ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1,
    fun w : {w : InfinitePlace K // IsComplex w} ↦
      (ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1 : ℂ) *
        Complex.exp ((2 * Real.pi * c ((mixedCubeEquiv K).symm (Sum.inr w)) - Real.pi) *
          Complex.I))

open scoped Classical in
/-- If the cover map `ψ` is `M₀`-Lipschitz and uniformly bounded by `B` on the cube image, then
its lift `liftToMixed K ψ ε` is globally Lipschitz. The real coordinates are isometric copies of
`ψ`-coordinates (`M₀`); a complex coordinate `(ψ ·) w · exp((2π θ − π) i)` is bounded by the
product estimate `dist (a u) (b v) ≤ ‖a‖ · dist u v + ‖v‖ · dist a b`, contributing
`B · 2π` from the phase (`lipschitzWith_exp_ofReal_mul_I`) and `M₀` from the modulus. -/
theorem lipschitzWith_liftToMixed {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {M₀ : ℝ≥0} {B : ℝ} (hψ : LipschitzWith M₀ ψ) (hB : ∀ c, ‖ψ c‖ ≤ B)
    (ε : {w : InfinitePlace K // IsReal w} → Bool) :
    LipschitzWith (M₀ + (B * (2 * Real.pi)).toNNReal) (liftToMixed K ψ ε) := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  set N : ℝ≥0 := M₀ + (B * (2 * Real.pi)).toNNReal with hN
  refine LipschitzWith.of_dist_le_mul fun c d ↦ ?_
  set yc : realSpace K := ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) with hyc
  set yd : realSpace K := ψ (fun i ↦ d ((mixedCubeEquiv K).symm (Sum.inl i))) with hyd
  have hmod : dist yc yd ≤ M₀ * dist c d := by
    rw [hyc, hyd]
    refine (hψ.dist_le_mul _ _).trans ?_
    gcongr
    exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist c d _
  have hmodc : ∀ w : InfinitePlace K, dist (yc w) (yd w) ≤ M₀ * dist c d :=
    fun w ↦ (dist_le_pi_dist yc yd w).trans hmod
  have hyB : ∀ w : InfinitePlace K, ‖(yc w : ℂ)‖ ≤ B := fun w ↦ by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm yc w).trans (hB _)
  rw [liftToMixed, liftToMixed, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
    ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
  · have hsign : dist ((if ε w then (1 : ℝ) else -1) * yc w.1)
        ((if ε w then (1 : ℝ) else -1) * yd w.1) = dist (yc w.1) (yd w.1) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      split_ifs <;> simp
    rw [hsign]
    refine (hmodc w.1).trans ?_
    gcongr
    rw [hN]
    exact_mod_cast le_self_add
  · refine (dist_mul_exp_phase_le (yc w.1) (yd w.1) _ _).trans ?_
    have hmodcw : dist (yc w.1 : ℂ) (yd w.1 : ℂ) ≤ M₀ * dist c d := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      exact hmodc w.1
    calc ‖(yc w.1 : ℂ)‖ * (2 * Real.pi * dist (c ((mixedCubeEquiv K).symm (Sum.inr w)))
            (d ((mixedCubeEquiv K).symm (Sum.inr w)))) + dist (yc w.1 : ℂ) (yd w.1 : ℂ)
        ≤ B * (2 * Real.pi * dist c d) + M₀ * dist c d := by
          gcongr
          · exact hyB w.1
          · exact dist_le_pi_dist c d _
      _ = (↑M₀ + ↑(B * (2 * Real.pi)).toNNReal) * dist c d := by
          rw [Real.coe_toNNReal _ (by positivity)]
          ring
      _ = ↑N * dist c d := by rw [hN, NNReal.coe_add]

/-- Every member of `frontierCoverFamily` is **globally bounded** by a single constant `B`:
each face map is continuous and is only ever evaluated on the compact cube (the clamp
`clampUnit` lands in `Icc 0 1`), so its range is bounded; take the supremum over the finitely
many faces. This is the boundedness hypothesis feeding `lipschitzWith_liftToMixed`. -/
theorem exists_bound_frontierCoverFamily :
    ∃ B : ℝ, ∀ s c, ‖frontierCoverFamily K s c‖ ≤ B := by
  classical
  have hbd : ∀ (g : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → realSpace K),
      Continuous g → ∃ B : ℝ, ∀ c, ‖g (clampUnit _ (cubeRelabel K c))‖ ≤ B := by
    intro g hg
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hg).isBounded.subset_closedBall 0
    refine ⟨B, fun c ↦ ?_⟩
    have := hB (mem_image_of_mem g (clampUnit_mem_Icc _ (cubeRelabel K c)))
    rwa [Metric.mem_closedBall, _root_.dist_zero_right] at this
  obtain ⟨B₀, hB₀⟩ := hbd _ (contDiff_faceMapZero K).continuous
  choose Bs hBs using fun p : {w : InfinitePlace K // w ≠ w₀} × Bool ↦
    hbd _ (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0)).continuous
  refine ⟨↑(B₀.toNNReal ⊔ Finset.univ.sup fun p ↦ (Bs p).toNNReal), fun s c ↦ ?_⟩
  rcases s with _ | _ | p
  · simp only [frontierCoverFamily, Sum.elim_inl, norm_zero]
    positivity
  · refine (hB₀ c).trans <| (Real.le_coe_toNNReal B₀).trans ?_
    exact_mod_cast le_sup_left
  · refine (hBs p c).trans <| (Real.le_coe_toNNReal (Bs p)).trans ?_
    exact_mod_cast le_sup_of_le_right (Finset.le_sup (f := fun q ↦ (Bs q).toNNReal)
      (Finset.mem_univ p))

/-- **Fibre covering.** If a point `y` of the `realSpace` frontier cover is `normAtAllPlaces x`,
then `x` lies in the cube image of `liftToMixed K ψ ε` for the sign pattern `ε` reading off the
signs of the real coordinates of `x`: the modulus coordinates `(ψ ·) w = normAtPlace w x` are the
absolute values / norms of the coordinates of `x`, and the phases come from the polar form of the
complex coordinates (`exists_phase_mem_Icc_mul_exp`). -/
theorem mem_iUnion_image_liftToMixed_of_eq
    {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {c' : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ} (hc' : c' ∈ Icc (0 : _) 1)
    {x : mixedSpace K} (hx : normAtAllPlaces x = ψ c') :
    x ∈ ⋃ ε : {w : InfinitePlace K // IsReal w} → Bool, liftToMixed K ψ ε '' Icc 0 1 := by
  choose θ hθmem hθeq using fun w : {w : InfinitePlace K // IsComplex w} ↦
    exists_phase_mem_Icc_mul_exp (x.2 w)
  set ε : {w : InfinitePlace K // IsReal w} → Bool := fun w ↦ decide (0 ≤ x.1 w) with hε
  set c : Fin (Module.finrank ℚ K - 1) → ℝ :=
    fun k ↦ Sum.elim c' θ (mixedCubeEquiv K k) with hc
  have hproj : (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) = c' := by
    funext i
    simp [hc]
  have hck : ∀ k, c k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    change Sum.elim c' θ (mixedCubeEquiv K k) ∈ Icc (0 : ℝ) 1
    rcases mixedCubeEquiv K k with i | w
    · exact ⟨hc'.1 i, hc'.2 i⟩
    · exact hθmem w
  refine Set.mem_iUnion.mpr ⟨ε, c, ⟨fun k ↦ (hck k).1, fun k ↦ (hck k).2⟩, ?_⟩
  rw [liftToMixed, hproj]
  have hcph : ∀ w : {w : InfinitePlace K // IsComplex w},
      c ((mixedCubeEquiv K).symm (Sum.inr w)) = θ w := fun w ↦ by rw [hc]; simp
  have hmodreal : ∀ w : {w : InfinitePlace K // IsReal w}, ψ c' w.1 = |x.1 w| := fun w ↦ by
    rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, ← Real.norm_eq_abs]
  have hmodcplx : ∀ w : {w : InfinitePlace K // IsComplex w}, ψ c' w.1 = ‖x.2 w‖ :=
    fun w ↦ by rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp only [hε, hmodreal w]
    by_cases hpos : 0 ≤ x.1 w
    · rw [decide_eq_true hpos, if_pos rfl, one_mul, abs_of_nonneg hpos]
    · rw [decide_eq_false hpos, if_neg (by simp), abs_of_neg (not_le.mp hpos)]
      ring
  · simp only [hcph w, hmodcplx w]
    exact hθeq w

/-- The frontier of `normLeOne K` in `mixedSpace K` is contained in the `normAtAllPlaces`-preimage
of the frontier of its `realSpace` image: `normLeOne K` is the preimage of its image
(`normLeOne_eq_preimage_image`), and `normAtAllPlaces` is continuous, so
`frontier (f ⁻¹' s) ⊆ f ⁻¹' (frontier s)` (`Continuous.frontier_preimage_subset`). -/
theorem frontier_normLeOne_subset_preimage :
    frontier (normLeOne K) ⊆
      normAtAllPlaces ⁻¹' frontier (normAtAllPlaces '' normLeOne K) := by
  conv_lhs => rw [normLeOne_eq_preimage_image K]
  exact (continuous_normAtAllPlaces K).frontier_preimage_subset _

open scoped Classical in
private theorem frontier_normLeOne_subset_iUnion_image_liftToMixed_aux :
    frontier (normLeOne K) ⊆
      ⋃ p : (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) ×
        ({w : InfinitePlace K // IsReal w} → Bool),
        liftToMixed K (frontierCoverFamily K p.1) p.2 '' Icc 0 1 := by
  refine (frontier_normLeOne_subset_preimage K).trans ?_
  refine (Set.preimage_mono (frontier_subset_frontierCoverFamily K)).trans ?_
  rw [Set.preimage_iUnion]
  refine Set.iUnion_subset fun s ↦ ?_
  rintro x ⟨c', hc', hxeq⟩
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp
    (mem_iUnion_image_liftToMixed_of_eq (ψ := frontierCoverFamily K s) (c' := c')
      (hc' := hc') (x := x) (hx := hxeq.symm))
  exact Set.mem_iUnion.mpr ⟨(s, ε), hε⟩

open scoped Classical in
/-- **The Lipschitz cover of the frontier of `normLeOne K` in `mixedSpace K`.** Lifting the
`realSpace` frontier cover (`normLeOne_frontier_lipschitz_cover`) along the fibres of
`normAtAllPlaces`: the real-place signs are folded into a finite index together with the existing
faces, and the complex-place phases supply the extra `r₂` cube coordinates, giving
`(r − 1) + r₂ = d − 1` coordinates (`d = finrank ℚ K`). This is the `mixedSpace`-level boundary
regularity needed for the lattice-point count in the mixed embedding. -/
theorem normLeOne_frontier_lipschitz_cover_mixedSpace :
    ∃ (m : ℕ) (M : ℝ≥0)
      (φ : Fin m → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (normLeOne K) ⊆ ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨M₀, hM₀⟩ := exists_lipschitzWith_frontierCoverFamily K
  obtain ⟨B, hB⟩ := exists_bound_frontierCoverFamily K
  set S := (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) ×
    ({w : InfinitePlace K // IsReal w} → Bool)
  set Φ : S → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K :=
    fun p ↦ liftToMixed K (frontierCoverFamily K p.1) p.2
  set e := Fintype.equivFin S
  refine ⟨_, M₀ + (B * (2 * Real.pi)).toNNReal, fun j ↦ Φ (e.symm j),
    fun j ↦ lipschitzWith_liftToMixed (hψ := hM₀ _) (hB := hB _) (ε := _), ?_⟩
  rw [e.symm.surjective.iUnion_comp fun p ↦ Φ p '' Icc 0 1]
  exact frontier_normLeOne_subset_iUnion_image_liftToMixed_aux K

open scoped Classical in
/-- **The Lipschitz frontier cover of `normLeOne K`, transported to `index K → ℝ`.** The frontier
of the `stdBasis`-coordinate image `Φ '' normLeOne K` (with `Φ = (stdBasis K).equivFunL`) is
covered by finitely many Lipschitz images of the unit cube `[0,1]^{#(index K) − 1}`. This is the
exact `hlip` regularity hypothesis of `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` with
`ι = index K`, obtained from `normLeOne_frontier_lipschitz_cover_mixedSpace` by post-composing the
charts with the continuous-linear `Φ` (Lipschitz, frontier-preserving as a homeomorphism) and
relabelling the cube dimension via `Fintype.card (index K) − 1 = finrank ℚ K − 1`. -/
theorem normLeOne_frontier_lipschitz_cover_index :
    ∃ (m : ℕ) (M : ℝ≥0)
      (φ : Fin m → (Fin (Fintype.card (index K) - 1) → ℝ) → (index K → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆
          ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨m, M, φ, hφ, hcov⟩ := normLeOne_frontier_lipschitz_cover_mixedSpace K
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set g : Fin (Fintype.card (index K) - 1) ≃ Fin (Module.finrank ℚ K - 1) := finCongr (by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank])
  refine ⟨m, ‖(Φ : mixedSpace K →L[ℝ] (index K → ℝ))‖₊ * (M * 1),
    fun j c ↦ Φ (φ j (fun a ↦ c (g.symm a))),
    fun j ↦ Φ.lipschitz.comp ((hφ j).comp
      (IsometryEquiv.piCongrLeft' (Y := fun _ ↦ ℝ) g).isometry.lipschitz), ?_⟩
  rw [← Φ.coe_toHomeomorph, ← Φ.toHomeomorph.image_frontier]
  refine (Set.image_mono hcov).trans ?_
  rw [Set.image_iUnion]
  refine Set.iUnion_subset fun j ↦ ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, ⟨fun a ↦ c (g a), ⟨fun a ↦ hc.1 _, fun a ↦ hc.2 _⟩, by
    simp⟩⟩

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/ForMathlib/IdealCongruenceCount.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Effective counting of ideals by class and norm residue

The effective (`O(N^{1-1/d})`-error) refinement of mathlib's ideal-counting asymptotics
(`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`), additionally split by the residue of
the ideal norm modulo a fixed modulus `c`. This is the arithmetic engine of the
Frobenius-fibre equidistribution (Gap B / L2): for `L = K(μ_m)` the Frobenius of an ideal is cut
out by its norm residue, so the fibre count reduces to the counts provided here.

Sources: Gun–Ramaré–Sivaraman, *Counting ideals in ray classes*, JNT 243 (2023) (Thm 1, §3),
specialised; Lang, *Algebraic Number Theory* GTM 110, Ch. VI §3 Thm 3 (the classical
fundamental-domain count); Widmer (Trans. AMS 362 (2010)) for the lattice-point input, already
formalised as `exists_card_inter_smul_lattice_sub_volume_mul_pow_le` (L1) with the Lipschitz
frontier input `normLeOne_frontier_lipschitz_cover` (Gap A).

## Architecture

* `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` — the workhorse: for a full lattice
  `Λ = T '' ℤ^ι` (`T` a linear automorphism), a bounded measurable region `D` with
  Lipschitz-covered frontier, and **any coset translate `ξ` and real dilation `t ≥ 1`**:
  `#((ξ + Λ) ∩ t • D) = vol D / covol Λ · t^d + O(t^{d-1})`, the constant uniform in `ξ`
  (it depends only on the frontier-cover data, as in L1). Proof: linear transport of L1
  (`T⁻¹` carries `Λ` to `ℤ^ι`, scales the volume by `|det T|⁻¹` and composes the Lipschitz
  cover), a translation reduction (translate the region; the cover data is
  translation-invariant), and the floor sandwich `⌊t⌋ • D ⊆ t • D ⊆ ⌈t⌉ • D` to pass from the
  natural dilations of L1 to real `t`.

* sign-orthant refinement: on the region cut out by a fixed sign pattern of the real
  coordinates, the **algebraic** norm of a lattice point has constant sign, so the condition
  `|Norm x| ≡ b (mod c)` becomes `Norm x ≡ ±b`, which is constant on cosets of `c • Λ`
  (`Norm (x + c y) ≡ Norm x (mod c)`). The orthant-cut regions keep Lipschitz-covered
  frontiers (`frontier (A ∩ orthant) ⊆ frontier A ∪ (closure A ∩ coordinate hyperplanes)`,
  and bounded hyperplane pieces are Lipschitz images of the cube).

* `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le` — the per-residue effective ideal
  count: `#{I : N(I) ≤ N, N(I) ≡ a (mod c)} = κ_a N + O(N^{1-1/d})`. Proof: split by ideal
  class; per class, mathlib's principalization dictionary (the `tendsto_norm_le_and_mk_eq_*`
  reduction: ideals of class `C` and norm `≤ s` ↔ cone points of the ideal lattice of a
  representative `J` of norm `≤ s·N(J)`, up to torsion); refine by the norm-residue condition,
  which on the lattice side is a union of cosets of `(c·N(J)) • Λ_J` per sign-orthant; count
  each coset by the workhorse with the Gap-A frontier cover.

* `tendsto_sum_char_mul_cardNormLeResidue_div_of_realized` — the κ-transfer in Fourier form:
  over a subgroup `S ≤ (ℤ/c)ˣ` all of whose residues are *realized* as ideal norms, the leading
  density `κ_a` is constant in `a ∈ S` (Lang VI §3 Thm 3, via the per-class densities), so for
  every nontrivial character `χ : S →* ℂˣ` the twisted average `∑_{s ∈ S} χ(s)·#{N(I) ≤ N,
  N(I) ≡ s}/N` tends to `0` (row orthogonality). This is the `g`-independence of the
  Frobenius-fibre density over the image subgroup of ideal norms.

* `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform` — the uniform refinement of the
  per-residue count: given the Fourier-decay hypothesis produced by the previous theorem, a
  **single** leading constant `κ` and error constant `C'` serve for every `a ∈ S` simultaneously,
  `#{N(I) ≤ N, N(I) ≡ a} = κ N + O(N^{1-1/d})` uniformly over the realized subgroup.
-/

noncomputable section

namespace Chebotarev

open NumberField _root_.Set _root_.Submodule

open scoped _root_.NNReal nonZeroDivisors Pointwise

section RealScale

open _root_.MeasureTheory BoxIntegral BoxIntegral.unitPartition

variable {ι : Type*} [Fintype ι]

/-- The image of `ι → ℤ` inside `ι → ℝ`, abbreviated as in `LatticePointCount`. -/
local notation "Λ" => span ℤ (Set.range (Pi.basisFun ℝ ι))

private theorem isBounded_image_smul_add {δ : Type*} [Fintype δ] {M : ℝ≥0}
    {φ : (δ → ℝ) → (ι → ℝ)} (hφ : LipschitzWith M φ) (c : ℝ) (v : ι → ℝ)
    {A : Set (δ → ℝ)} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((fun y ↦ v + c • φ y) '' A) := by
  have hb : Bornology.IsBounded (φ '' A) := hφ.isBounded_image hA
  have heq : (fun y ↦ v + c • φ y) '' A = v +ᵥ (c • (φ '' A)) := by
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨c • φ y, ⟨φ y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [heq]
  exact (hb.smul₀ c).vadd v

private theorem diam_ceil_fibre_le {d : ℕ} (N : ℕ) (hN0 : (0 : ℝ) < N) (w : Fin d → ℤ) :
    Metric.diam (Set.Icc (0 : Fin d → ℝ) 1 ∩ (fun y k ↦ ⌈(N : ℝ) * y k⌉) ⁻¹' {w}) ≤ 1 / N := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy y' hy' ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro k
  have hyv : (⌈(N : ℝ) * y k⌉ : ℤ) = w k := congrFun hy.2 k
  have hyv' : (⌈(N : ℝ) * y' k⌉ : ℤ) = w k := congrFun hy'.2 k
  have hce : ⌈(N : ℝ) * y k⌉ = ⌈(N : ℝ) * y' k⌉ := hyv.trans hyv'.symm
  have h1 : (⌈(N : ℝ) * y k⌉ : ℝ) - 1 < (N : ℝ) * y k ∧ (N : ℝ) * y k ≤ ⌈(N : ℝ) * y k⌉ :=
    Int.ceil_eq_iff.mp rfl
  have h2 : (⌈(N : ℝ) * y' k⌉ : ℝ) - 1 < (N : ℝ) * y' k ∧ (N : ℝ) * y' k ≤ ⌈(N : ℝ) * y' k⌉ :=
    Int.ceil_eq_iff.mp rfl
  rw [hce] at h1
  have habs : |(N : ℝ) * y k - (N : ℝ) * y' k| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [Real.dist_eq, show y k - y' k = ((N : ℝ) * y k - (N : ℝ) * y' k) / N by
      field_simp, abs_div, abs_of_pos hN0]
  rw [div_le_div_iff_of_pos_right hN0]
  exact habs

/-- **Real-scale scaled-translated chart count.** For an `M`-Lipschitz map `φ` and a real scale
`c ≥ 1`, the number of unit grid cells (`index 1`) meeting the scaled-and-translated chart image
`{v + c • φ y : y ∈ [0,1]ᵈ⁻¹}` is at most `(2⌈M⌉₊ + 1)ᵈ · (⌈c⌉₊ + 1)ᵈ⁻¹ = O(cᵈ⁻¹)`. This is the
chart core of `LatticePointCount`'s `ncard_index_image_chart_le` adapted to count the *unit* grid
against the *region scaled by `c`*: subdivide `[0,1]ᵈ⁻¹` into the `(⌈c⌉₊+1)ᵈ⁻¹` fibres of
`y ↦ ⌈⌈c⌉₊ yₖ⌉`; each fibre has diameter `≤ 1/⌈c⌉₊`, so the `(v + c • φ ·)`-image has diameter
`≤ c·M/⌈c⌉₊ ≤ M` (as `c ≤ ⌈c⌉₊`), hence meets `≤ (2⌈M⌉₊+1)ᵈ` unit cells. -/
private theorem ncard_index1_image_smul_chart_le {M : ℝ≥0}
    {φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ : LipschitzWith M φ)
    {c : ℝ} (hc : 1 ≤ c) (v : ι → ℝ) :
    (index 1 '' ((fun y ↦ v + c • φ y) '' Set.Icc 0 1)).ncard
      ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
  classical
  set N : ℕ := ⌈c⌉₊ with hN
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr hcpos
  have hNne : NeZero N := ⟨Nat.one_le_iff_ne_zero.mp hN1⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNne.out
  have hcN : c ≤ (N : ℝ) := Nat.le_ceil c
  set ψ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun y ↦ v + c • φ y with hψ
  have hψbdd : ∀ A : Set (Fin (Fintype.card ι - 1) → ℝ), Bornology.IsBounded A →
      Bornology.IsBounded (ψ '' A) := fun A hA ↦ isBounded_image_smul_add hφ c v hA
  set q : (Fin (Fintype.card ι - 1) → ℝ) → (Fin (Fintype.card ι - 1) → ℤ) :=
    fun y k ↦ ⌈(N : ℝ) * y k⌉ with hq
  set T : Finset (Fin (Fintype.card ι - 1) → ℤ) :=
    Finset.Icc (0 : Fin (Fintype.card ι - 1) → ℤ) (fun _ ↦ (N : ℤ)) with hT
  have hdiam : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      Metric.diam (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}) ≤ 1 / N :=
    fun w ↦ diam_ceil_fibre_le N hN0 w
  have hcover : index 1 '' (ψ '' Set.Icc 0 1) ⊆
      ⋃ w ∈ T, index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w})) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyT : q y ∈ T := by
      rw [hT, Finset.mem_Icc]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simp only [hq, Pi.zero_apply]
        rw [Int.le_ceil_iff]
        have h0 : (0 : ℝ) ≤ (N : ℝ) * y k := mul_nonneg hN0.le (hy.1 k)
        push_cast
        linarith
      · simp only [hq]
        rw [Int.ceil_le]
        have hyk : y k ≤ 1 := (hy.2 k)
        push_cast
        nlinarith [hN0]
    exact Set.mem_biUnion hyT ⟨ψ y, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
  have hpiece : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).ncard
        ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι := by
    intro w
    set S : Set (Fin (Fintype.card ι - 1) → ℝ) :=
      Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w} with hS
    have hSbdd : Bornology.IsBounded S :=
      (Metric.isBounded_Icc 0 1).subset Set.inter_subset_left
    have hbddφ : Bornology.IsBounded (ψ '' S) := hψbdd S hSbdd
    have hdimg : Metric.diam (ψ '' S) ≤ (M : ℝ) := by
      refine Metric.diam_le_of_forall_dist_le M.coe_nonneg ?_
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      have hdd : dist (ψ y) (ψ y') = |c| * dist (φ y) (φ y') := by
        simp only [hψ, dist_add_left, dist_smul₀, Real.norm_eq_abs]
      have hφd : dist (φ y) (φ y') ≤ (M : ℝ) * (1 / N) := by
        refine (hφ.dist_le_mul y y').trans ?_
        refine mul_le_mul_of_nonneg_left ?_ M.coe_nonneg
        exact (Metric.dist_le_diam_of_mem hSbdd hy hy').trans (hdiam w)
      rw [hdd, abs_of_pos hcpos]
      have hfin : c * ((M : ℝ) * (1 / N)) ≤ (M : ℝ) := by
        rw [mul_one_div, mul_div_assoc', div_le_iff₀ hN0]
        nlinarith [hcN, M.coe_nonneg]
      exact le_trans (mul_le_mul_of_nonneg_left hφd hcpos.le) hfin
    refine (ncard_index_image_le_of_diam_le 1 M.coe_nonneg ?_ hbddφ).trans ?_
    · simpa using hdimg
    · simp
  have hfin : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).Finite :=
    fun w ↦ setFinite_index_image_of_isBounded 1
      (hψbdd _ ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left))
  refine (Set.ncard_le_ncard hcover (T.finite_toSet.biUnion fun w _ ↦ hfin w)).trans ?_
  refine (Finset.set_ncard_biUnion_le T _).trans ?_
  refine (Finset.sum_le_sum fun w _ ↦ hpiece w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardT : T.card = (N + 1) ^ (Fintype.card ι - 1) := by
    rw [hT, Pi.card_Icc]
    simp only [Pi.zero_apply]
    have hk : ∀ k : Fin (Fintype.card ι - 1),
        (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by
      intro k
      rw [Int.card_Icc]
      simp
    rw [Finset.prod_congr rfl fun k _ ↦ hk k, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hcardT, Nat.cast_id]

/-- **Translate-uniform, real-scale lattice-point count (explicit constant).** For a bounded
measurable `s` whose frontier is covered by `m` images of `M`-Lipschitz maps, *any* coset
translate `w` of the standard lattice, and *any* real dilation `c ≥ 1`, the number of points of
`c⁻¹ • (w +ᵥ ℤ^ι)` in `s` differs from `vol(s)·cᵈ` by at most
`(m·(2⌈M⌉₊+1)ᵈ·3ᵈ⁻¹)·cᵈ⁻¹`. The constant depends only on the cover data and the dimension —
crucially **not** on `w`, `c`, or `vol s` — so it survives the translation reduction in the main
proof, where the translate `w/c` varies. The proof reduces, via a scaling bijection (`x ↦ c•x`)
and a translation bijection (`x ↦ x - w`), to the unit-grid count of `LatticePointCount`'s
`abs_card_inter_sub_volume_mul_pow_le` applied to the region `R = -w +ᵥ c•s`, whose boundary
cells are counted by `ncard_index1_image_smul_chart_le`. -/
private theorem abs_cardR_translate_sub_volume_le {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s) {m : ℕ} {M : ℝ≥0}
    {φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ : ∀ j, LipschitzWith M (φ j))
    (hcov : frontier s ⊆ ⋃ j, φ j '' Set.Icc 0 1) (w : ι → ℝ) {c : ℝ} (hc : 1 ≤ c) :
    |(Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ (Λ : Set (ι → ℝ)))) : ℝ) - volume.real s * c ^ Fintype.card ι|
      ≤ (m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1) : ℕ)
          * c ^ (Fintype.card ι - 1) := by
  classical
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have hc0 : c ≠ 0 := hcpos.ne'
  set R : Set (ι → ℝ) := (-w) +ᵥ (c • s) with hR
  have hcount : Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ (Λ : Set (ι → ℝ)))) = Nat.card ↑(R ∩ Λ) := by
    have hbij1 : ↑(s ∩ c⁻¹ • (w +ᵥ (Λ : Set (ι → ℝ)))) ≃ ↑(c • s ∩ (w +ᵥ (Λ : Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight hc0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hc0,
          ← Set.mem_inv_smul_set_iff₀ hc0])
    rw [Nat.card_congr hbij1]
    have heq : (-w) +ᵥ ((c • s) ∩ (w +ᵥ (Λ : Set (ι → ℝ)))) = R ∩ Λ := by
      rw [Set.vadd_set_inter, hR]
      congr 1
      rw [vadd_vadd]
      simp
    rw [← heq]
    exact (Nat.card_image_of_injective (fun a b h ↦ by simpa using h) _).symm
  rw [hcount]
  have hRbdd : Bornology.IsBounded R := (hbdd.smul₀ c).vadd (-w)
  have hRmeas : MeasurableSet R := (hmeas.const_smul_of_ne_zero hc0).const_vadd (-w)
  have hbridge := abs_card_inter_sub_volume_mul_pow_le hRbdd hRmeas (n := 1) le_rfl
  rw [Nat.cast_one, inv_one, one_smul, one_pow, mul_one] at hbridge
  have hvolR : volume.real R = c ^ Fintype.card ι * volume.real s := by
    rw [hR, Measure.real, measure_vadd, ← Measure.real,
      show volume.real (c • s) = |c| ^ (Fintype.card ι) * volume.real s by
        rw [Measure.real, Measure.real, MeasureTheory.Measure.addHaar_smul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_pow, Module.finrank_pi],
      abs_of_pos hcpos]
  rw [hvolR] at hbridge
  have hchart_eq : ∀ j, (-w) +ᵥ (c • (φ j '' Set.Icc 0 1))
      = (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    intro j
    ext z
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨u, ⟨v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [vadd_eq_add]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c • φ j y, ⟨φ j y, ⟨y, hy, rfl⟩, rfl⟩, by simp [vadd_eq_add]⟩
  have hfrontR : frontier R ⊆ ⋃ j, (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    have hcfr : c • frontier s = frontier (c • s) := by
      have := (Homeomorph.smulOfNeZero c hc0).image_frontier s
      simpa using this
    have hfr : frontier R = (-w) +ᵥ (c • frontier s) := by
      have h1 : frontier R = (Homeomorph.addLeft (-w)) '' frontier (c • s) :=
        ((Homeomorph.addLeft (-w)).image_frontier (c • s)).symm
      rw [h1, ← hcfr]
      rfl
    rw [hfr]
    refine (Set.vadd_set_mono (Set.smul_set_mono hcov)).trans ?_
    rw [Set.smul_set_iUnion, Set.vadd_set_iUnion]
    exact Set.iUnion_mono fun j ↦ (hchart_eq j).le
  have hbdcell : (index 1 '' frontier R).ncard ≤
      (m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι) * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
    have hfin : ∀ j : Fin m, (index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1)).Finite :=
      fun j ↦ setFinite_index_image_of_isBounded 1
        (isBounded_image_smul_add (hφ j) c (-w) (Metric.isBounded_Icc 0 1))
    have hsub : index 1 '' frontier R ⊆
        ⋃ j, index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1) := by
      rw [← Set.image_iUnion]
      exact Set.image_mono hfrontR
    refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hfin)).trans ?_
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ncard_index1_image_smul_chart_le (hφ j) hc (-w)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rfl
  rw [mul_comm (c ^ Fintype.card ι) (volume.real s)] at hbridge
  refine hbridge.trans ((Nat.cast_le.mpr hbdcell).trans ?_)
  push_cast
  have hpow : ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1) ≤
      3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : (⌈c⌉₊ : ℝ) < c + 1 := Nat.ceil_lt_add_one hcpos.le
    nlinarith [hc]
  calc (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1)
      ≤ (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι
          * (3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1)) := by
        gcongr
    _ = (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1)
          * c ^ (Fintype.card ι - 1) := by ring

end RealScale

/-- **Effective coset lattice-point count** (Widmer / GRS Theorem 3 as used; the
translate-and-transport closure of L1). For a full lattice `T '' ℤ^ι` (`T` a linear
automorphism of `ι → ℝ`) and a bounded measurable region `D` whose frontier is covered by
finitely many Lipschitz images of the unit cube, the number of points of **any** coset
`ξ + T '' ℤ^ι` in the real dilation `t • D` is `vol D / |det T| · t ^ d + O(t ^ (d-1))`,
with the implied constant **uniform in the translate `ξ`** (it depends only on the cover
data and `T`, as the L1 constant depends only on the cover data). -/
theorem exists_card_coset_inter_smul_sub_volume_mul_rpow_le
    {ι : Type*} [Fintype ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (D : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded D) (hmeas : MeasurableSet D)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ C : ℝ, ∀ ξ : ι → ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ∩ t • D) : ℝ)
          - MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|
            * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1 : ℕ) := by
  classical
  obtain ⟨m, M, φ, hφ, hcov⟩ := hlip
  set D' : Set (ι → ℝ) := T.symm '' D with hD'
  set Ts : (ι → ℝ) →L[ℝ] (ι → ℝ) := (T.symm.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] (ι → ℝ))
    with hTs
  have hTslip : LipschitzWith ‖Ts‖₊ (T.symm : (ι → ℝ) → (ι → ℝ)) := by
    simpa [hTs] using Ts.lipschitz
  have hD'bdd : Bornology.IsBounded D' := hTslip.isBounded_image hbdd
  have hD'meas : MeasurableSet D' :=
    (T.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr hmeas
  set M' : ℝ≥0 := ‖Ts‖₊ * M
  set φ' : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun j ↦ T.symm ∘ φ j with hφ'
  have hφ'lip : ∀ j, LipschitzWith M' (φ' j) := fun j ↦ hTslip.comp (hφ j)
  have hcov' : frontier D' ⊆ ⋃ j, φ' j '' Set.Icc 0 1 := by
    have hfr : frontier D' = T.symm '' frontier D := by
      have h := (T.symm.toContinuousLinearEquiv.toHomeomorph).image_frontier D
      simpa [hD'] using h.symm
    rw [hfr]
    refine (Set.image_mono hcov).trans ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_mono fun j ↦ ?_
    rw [Set.image_image]
    exact le_rfl
  have hvolD' : MeasureTheory.volume.real D' =
      MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
    have hcoe : (⇑T.symm : (ι → ℝ) → (ι → ℝ)) = ⇑(T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := rfl
    rw [hD', MeasureTheory.Measure.real, MeasureTheory.Measure.real, hcoe,
      MeasureTheory.Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hdet : LinearMap.det (T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
        (LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))⁻¹ := by
      rw [← LinearEquiv.coe_det, ← LinearEquiv.coe_det, LinearEquiv.det_symm]
      simp [Units.val_inv_eq_inv_val]
    rw [hdet, abs_inv, div_eq_mul_inv]
    ring
  refine ⟨(m * (2 * ⌈(M' : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1) : ℕ), ?_⟩
  intro ξ t ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hcount : Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))))
        ∩ t • D)
      = Nat.card ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) := by
    have hinj : Function.Injective (T.symm : (ι → ℝ) → (ι → ℝ)) := T.symm.injective
    rw [← Nat.card_image_of_injective hinj, Set.image_inter hinj]
    have h1 : T.symm '' (ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))))
        = (T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) := by
      rw [← Set.image_vadd, ← Set.image_vadd, Set.image_image, Set.image_image]
      exact Set.image_congr' (fun z ↦ by simp [vadd_eq_add, map_add])
    have h2 : T.symm '' (t • D) = t • D' := by rw [hD', image_smul_set]
    rw [h1, h2, Set.inter_comm]
    have hbij : ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ≃
        ↑(t • D' ∩ ((T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight ht0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ ht0,
          ← Set.mem_inv_smul_set_iff₀ ht0])
    rw [Nat.card_congr hbij]
  rw [hcount, ← hvolD']
  exact abs_cardR_translate_sub_volume_le hD'bdd hD'meas hφ'lip hcov' (T.symm ξ) ht

/-- **Norm is coset-constant modulo `M`.** For `x y : 𝓞 K` and `M : ℕ`, the algebraic norm
satisfies `Algebra.norm ℤ (x + M·y) ≡ Algebra.norm ℤ x (mod M)`. Proof: the norm is the
determinant of the left-multiplication matrix in a fixed `ℤ`-basis; reducing the matrix entries
mod `M` kills the `M·(leftMulMatrix y)` summand (the determinant commutes with the reduction ring
hom), so the two determinants agree in `ZMod M`. -/
private theorem natCast_algebraNorm_add_nsmul_mul {K : Type*} [Field K] [NumberField K]
    (M : ℕ) (x y : 𝓞 K) :
    ((Algebra.norm ℤ (x + (M : 𝓞 K) * y) : ℤ) : ZMod M) = ((Algebra.norm ℤ x : ℤ) : ZMod M) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, Int.cast_det, Int.cast_det]
  congr 1
  rw [show (M : 𝓞 K) * y = M • y from (nsmul_eq_mul _ _).symm, map_add, map_nsmul]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Int.cast_add]
  rw [show (((M • (Algebra.leftMulMatrix b) y i j) : ℤ) : ZMod M) = 0 by
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul], add_zero]

open Classical NumberField.InfinitePlace in
/-- **Signed product formula for the rational norm.** For `y : K`,
`Algebra.norm ℚ y = (∏_{w real} σ_w y) · (∏_{w complex} ‖σ_w y‖²)`, where `σ_w` is the embedding
attached to the place `w` (real-valued for a real place). The complex factor is nonnegative, so
the **sign** of the norm is the product of the signs of the real embeddings — the input to the
sign-orthant decomposition. Proof: group `Algebra.norm_eq_prod_embeddings` over the fibres of
`InfinitePlace.mk`; a real place contributes its single real embedding, a complex place its
conjugate pair `σ · conj σ = ‖σ‖²`. -/
private theorem norm_eq_prod_real_emb_mul_prod_complex {K : Type*} [Field K] [NumberField K]
    (y : K) :
    ((Algebra.norm ℚ y : ℝ)) =
      (∏ w : {w : InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y) *
        (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2) := by
  classical
  have hcc : ((Algebra.norm ℚ y : ℝ) : ℂ) =
      ((∏ w : {w : InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y : ℝ) : ℂ) *
        ((∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2 : ℝ) : ℂ) := by
    have hperplace : ∀ w : InfinitePlace K,
        ∏ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ ↦ mk ψ = w), ψ y =
          if hw : IsReal w then ((embedding_of_isReal hw y : ℝ) : ℂ)
          else (‖(embedding w) y‖ ^ 2 : ℝ) := by
      intro w
      have hfilter : Finset.univ.filter (fun ψ : K →+* ℂ ↦ mk ψ = w)
          = {embedding w, ComplexEmbedding.conjugate (embedding w)} := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate,
          star_involutive.eq_iff]
      rw [hfilter]
      by_cases hw : IsReal w
      · rw [dif_pos hw, ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw),
          Finset.insert_eq_self.mpr (Finset.mem_singleton_self _), Finset.prod_singleton,
          embedding_of_isReal_apply hw]
      · rw [dif_neg hw, Finset.prod_pair]
        · rw [ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
          norm_cast
          rw [Complex.normSq_eq_norm_sq]
        · rw [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]; exact hw
    have hemb : (algebraMap ℚ ℂ) (Algebra.norm ℚ y) = ∏ ψ : K →+* ℂ, ψ y := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ y]
      exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun ψ : K →+* ℂ ↦ ψ y)
        (fun σ : K →ₐ[ℚ] ℂ ↦ σ y) (fun ψ ↦ by simp [RingHom.equivRatAlgHom_apply])).symm
    rw [show ((Algebra.norm ℚ y : ℝ) : ℂ) = (algebraMap ℚ ℂ) (Algebra.norm ℚ y) by
        rw [eq_ratCast (algebraMap ℚ ℂ), Complex.ofReal_ratCast], hemb,
      ← Finset.prod_fiberwise (g := fun ψ : K →+* ℂ ↦ mk ψ) (f := fun ψ ↦ ψ y) Finset.univ]
    simp_rw [hperplace]
    rw [prod_eq_prod_mul_prod]
    congr 1
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_pos w.2]), Complex.ofReal_prod]
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_neg (not_isReal_iff_isComplex.mpr w.2)]),
        Complex.ofReal_prod]
  exact_mod_cast hcc

/-- **Sign of a product of reals from a sign pattern.** If `f w < 0` exactly for `w ∈ s` and
`f w > 0` otherwise, then `∏ w, f w = (-1)^{#s} · ∏ w, |f w|`. -/
private theorem prod_eq_neg_one_pow_card_mul_prod_abs {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι)
    (f : ι → R) (hpos : ∀ w ∉ s, 0 < f w) (hneg : ∀ w ∈ s, f w < 0) :
    (∏ w, f w) = (-1) ^ (s.card) * (∏ w, |f w|) := by
  classical
  rw [← Finset.prod_mul_prod_compl s f, ← Finset.prod_mul_prod_compl s (fun w ↦ |f w|),
    show ((-1 : R)) ^ s.card = ∏ w ∈ s, (-1 : R) by rw [Finset.prod_const],
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl (fun w hw ↦ by rw [neg_one_mul, abs_of_neg (hneg w hw), neg_neg])
  · exact Finset.prod_congr rfl (fun w hw ↦ (abs_of_pos (hpos w (Finset.mem_compl.mp hw))).symm)

open Classical NumberField.InfinitePlace NumberField.mixedEmbedding in
/-- **Sign of the integer norm on a sign-orthant.** If the real coordinates of
`mixedEmbedding K y` are negative exactly on `s` (and positive off `s`), then
`(Algebra.norm ℤ y).natAbs = (-1)^{#s} · Algebra.norm ℤ y` in `ℤ`. This makes the *absolute*
norm residue equal to a coset-constant (signed) residue on each orthant. -/
private theorem natAbs_norm_eq_neg_one_pow_mul_norm {K : Type*} [Field K] [NumberField K]
    (y : 𝓞 K) (s : Finset {w : InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (mixedEmbedding K (y : K)).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (mixedEmbedding K (y : K)).1 w) :
    ((Algebra.norm ℤ y).natAbs : ℤ) = (-1) ^ (s.card) * (Algebra.norm ℤ y : ℤ) := by
  classical
  have hcoe : ((Algebra.norm ℤ y : ℤ) : ℝ) = Algebra.norm ℚ (y : K) := by
    rw [← Algebra.coe_norm_int]; push_cast; ring
  have hcpx : 0 ≤
      (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y : K)‖ ^ 2) :=
    Finset.prod_nonneg (fun w _ ↦ sq_nonneg _)
  have hmix : ∀ w : {w : InfinitePlace K // IsReal w},
      embedding_of_isReal w.2 (y : K) = (mixedEmbedding K (y : K)).1 w := fun w ↦ by
    rw [mixedEmbedding_apply_isReal]
  have hneg' : ∀ w ∈ s, embedding_of_isReal w.2 (y : K) < 0 := fun w hw ↦ by
    rw [hmix]; exact hneg w hw
  have hpos' : ∀ w ∉ s, 0 < embedding_of_isReal w.2 (y : K) := fun w hw ↦ by
    rw [hmix]; exact hpos w hw
  have hsign := prod_eq_neg_one_pow_card_mul_prod_abs s
    (fun w : {w : InfinitePlace K // IsReal w} ↦ embedding_of_isReal w.2 (y : K)) hpos' hneg'
  have hnf := norm_eq_prod_real_emb_mul_prod_complex (K := K) (y : K)
  have habs : |((Algebra.norm ℚ (y : K) : ℝ))|
      = (∏ w : {w : InfinitePlace K // IsReal w}, |embedding_of_isReal w.2 (y : K)|) *
        (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y : K)‖ ^ 2) := by
    rw [hnf, abs_mul, abs_of_nonneg hcpx, Finset.abs_prod]
  have hkeyR : ((Algebra.norm ℚ (y : K) : ℝ))
      = (-1) ^ (s.card) * |((Algebra.norm ℚ (y : K) : ℝ))| := by
    rw [habs]
    conv_lhs => rw [hnf, hsign]
    ring
  have hZ' : (Algebra.norm ℤ y : ℤ) = (-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs : ℤ) := by
    have hZ : ((Algebra.norm ℤ y : ℤ) : ℝ)
        = ((-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs : ℤ) : ℤ) := by
      push_cast
      rw [hcoe]
      exact hkeyR
    exact_mod_cast hZ
  conv_rhs => rw [hZ']
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

open Ideal in
/-- **Class split of the residue count.** The number of nonzero integral ideals of norm `≤ N`
with norm residue `a (mod c)` is the sum over the (finite) class group of the per-class counts.
The class group is a `Fintype`; finiteness of each fibre follows from
`Ideal.finite_setOf_absNorm_le₀`. -/
private theorem card_norm_le_residue_eq_sum_class {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (a : ZMod c) (N : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a}
    = ∑ C : ClassGroup (𝓞 K),
        Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := by
  classical
  have hbase : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} :=
    Ideal.finite_setOf_absNorm_le₀ N
  have hfin : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} :=
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hfinC : ∀ C : ClassGroup (𝓞 K), Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := fun C ↦
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hF : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} := Fintype.ofFinite _
  have hFC : ∀ C, Fintype {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} :=
    fun C ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Finset.sum_congr rfl (fun C _ ↦ Nat.card_eq_fintype_card (α := {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C})),
    ← Fintype.card_sigma]
  refine Fintype.card_congr ((Equiv.sigmaFiberEquiv (fun I :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
      ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} ↦ ClassGroup.mk0 I.1)).symm.trans ?_)
  refine Equiv.sigmaCongrRight (fun C ↦ ?_)
  exact {
    toFun := fun I ↦ ⟨I.1.1, I.1.2, I.2⟩
    invFun := fun I ↦ ⟨⟨I.1, I.2.1⟩, I.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- **Modular cancellation.** `m ≡ a (mod c)` iff `m·NJ ≡ a·NJ (mod c·NJ)` (for `NJ > 0`).
This transports the norm residue through the principalization map `I ↦ J · I`, under which the
norm is multiplied by `N(J)`. -/
private theorem natCast_eq_iff_mul_natCast_eq (cc NJ m a : ℕ) (hNJ : 0 < NJ) :
    ((m : ZMod cc) = (a : ZMod cc)) ↔
      (((m * NJ : ℕ) : ZMod (cc * NJ)) = ((a * NJ : ℕ) : ZMod (cc * NJ))) := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.ModEq,
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.eq_of_mul_eq_mul_right hNJ h⟩

open Ideal _root_.Submodule in
/-- **Principalization correspondence (per ideal).** Under `I ↦ J · I` (`Equiv.dvd J`, with
`ClassGroup.mk0 J = C⁻¹`), the predicate "`I` has norm `≤ N`, residue `a (mod c)`, and class `C`"
corresponds to "`J · I` is principal, has norm `≤ N·N(J)`, and residue `a·N(J) (mod c·N(J))`":
`mk0 I = C ↔ IsPrincipal (J·I)` (since `mk0 (J·I) = C⁻¹·mk0 I`), the norm scales by `N(J)`, and
the residue transports by `natCast_eq_iff_mul_natCast_eq`. -/
private theorem principalize_iff {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c]
    (a : ZMod c) (N : ℕ) (C : ClassGroup (𝓞 K)) (J I : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K))) :
    ((Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C) ↔
      (IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∧
        Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≤
          N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))))) := by
  classical
  have hnorm : absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
      = absNorm (I : Ideal (𝓞 K)) * absNorm (J : Ideal (𝓞 K)) := by
    simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, _root_.map_mul]; ring
  have hprin : IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ↔
      ClassGroup.mk0 I = C := by
    have hmem : (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
      SetLike.coe_mem _
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have hmk : ClassGroup.mk0 (⟨(((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)), hmem⟩ :
        (Ideal (𝓞 K))⁰) = ClassGroup.mk0 ((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) := by congr 1
    rw [hmk, Equiv.dvd_apply, map_mul, hJ, inv_mul_eq_one, eq_comm]
  rw [hprin, hnorm]
  have hres : (((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ↔
      (((Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
          ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
        ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
          ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))) := by
    rw [show ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a ↔
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = ((a.val : ℕ) : ZMod c) by
      rw [ZMod.natCast_val, ZMod.cast_id]]
    exact natCast_eq_iff_mul_natCast_eq c (absNorm (J : Ideal (𝓞 K)))
      (absNorm (I : Ideal (𝓞 K))) a.val hNJ
  have hnle : (absNorm (I : Ideal (𝓞 K)) * absNorm (J : Ideal (𝓞 K)) ≤
      N * absNorm (J : Ideal (𝓞 K))) ↔ (absNorm (I : Ideal (𝓞 K)) ≤ N) :=
    Nat.mul_le_mul_right_iff hNJ
  rw [hnle, ← hres]
  tauto

open Ideal _root_.Submodule in
/-- **Principalization (`Nat.card` level).** With `ClassGroup.mk0 J = C⁻¹`, the count of class-`C`
ideals of norm `≤ N` and residue `a (mod c)` equals the count of `J`-divisible principal ideals
of norm `≤ N·N(J)` and residue `a·N(J) (mod c·N(J))`. The bijection is `I ↦ J · I`
(`Equiv.dvd J`); the predicate correspondence is `principalize_iff`. -/
private theorem card_principalize {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c]
    (a : ZMod c) (N : ℕ) (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K))) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C}
    = Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
        (IsPrincipal (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))))} := by
  classical
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  exact Nat.card_congr
    (((Equiv.dvd J).subtypeEquiv (fun I ↦ principalize_iff c a N C J I hJ hNJ)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _))

/-- **`ℤ`-span transport along an `ℝ`-linear equivalence.** For an `ℝ`-linear equivalence `f` and a
set `S`, the image of the `ℤ`-span of `S` is the `ℤ`-span of the image (as sets). -/
private theorem map_span_int_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ₗ[ℝ] F) (S : Set E) :
    f '' (span ℤ S : Set E) = (span ℤ (f '' S) : Set F) := by
  simpa using congrArg SetLike.coe (Submodule.map_span (f.restrictScalars ℤ).toLinearMap S)

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Homogeneity of the norm-bounded cone region.** For `t ≥ 1`, the slice of the fundamental
cone of mixed norm `≤ t ^ d` (`d = [K:ℚ]`) is the real dilation `t • normLeOne K`: scaling by `t`
preserves the cone (`smul_mem_iff_mem`) and multiplies the norm by `t ^ d`
(`mixedEmbedding.norm_smul`, `|t| = t`). -/
private theorem cone_normLe_eq_smul_normLeOne {K : Type*} [Field K] [NumberField K] {t : ℝ}
    (ht : 1 ≤ t) :
    {x : mixedSpace K | x ∈ fundamentalCone K ∧
        mixedEmbedding.norm x ≤ t ^ (Module.finrank ℚ K)} = t • normLeOne K := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have htne : t ≠ 0 := ht0.ne'
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_smul_set, normLeOne, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hcone, hnorm⟩
    refine ⟨t⁻¹ • x, ⟨(smul_mem_iff_mem (inv_ne_zero htne)).mpr hcone, ?_⟩, ?_⟩
    · rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht0), inv_pow,
        inv_mul_le_one₀ (by positivity)]
      exact hnorm
    · rw [smul_smul, mul_inv_cancel₀ htne, one_smul]
  · rintro ⟨y, ⟨hcone, hnorm⟩, rfl⟩
    refine ⟨(smul_mem_iff_mem htne).mpr hcone, ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos ht0]
    calc t ^ (Module.finrank ℚ K) * mixedEmbedding.norm y
        ≤ t ^ (Module.finrank ℚ K) * 1 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = t ^ (Module.finrank ℚ K) := mul_one _

open NumberField.mixedEmbedding in
/-- **The ideal lattice is a full lattice in the standard chart.** Transporting
`idealLattice K (mk0 K J)` along the chart `Φ = (stdBasis K).equivFunL : mixedSpace K ≃ index K → ℝ`
turns it into `T '' ℤ^(index K)` for an explicit `ℝ`-linear automorphism `T`: take the basis `c`
formed by `Φ` applied to the `ℝ`-basis `fractionalIdealLatticeBasis` (reindexed to `index K`, whose
cardinality matches by `fractionalIdeal_rank`/`finrank`), and let `T` send the standard basis to
`c` (`Basis.equiv`). Then `T '' ℤ^ι = span ℤ (range c) = Φ '' (span ℤ idealLatticeBasis)`
(`map_span_int_linearEquiv`, `span_idealLatticeBasis`). -/
private theorem exists_latticeEquiv_image_idealLattice {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) :
    ∃ T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ),
      T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set I := FractionalIdeal.mk0 K J
  have e : Module.Free.ChooseBasisIndex ℤ I ≃ index K := by
    apply Fintype.equivOfCardEq
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank,
      RingOfIntegers.rank, ← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
      mixedEmbedding.finrank]
  set c : Module.Basis (index K) ℝ (index K → ℝ) :=
    ((mixedEmbedding.fractionalIdealLatticeBasis K I).map Φ.toLinearEquiv).reindex e with hc
  refine ⟨(Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)), ?_⟩
  have hcrange : Set.range c
      = Φ '' (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I)) := by
    rw [hc, Module.Basis.range_reindex, ← Set.range_comp]; rfl
  rw [map_span_int_linearEquiv]
  have hrange : ((Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)))
      '' (Set.range (Pi.basisFun ℝ (index K))) = Set.range c := by
    rw [← Set.range_comp]
    congr 1; ext i
    simp only [Function.comp_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
  rw [hrange, hcrange, ← mixedEmbedding.span_idealLatticeBasis K I]
  exact (map_span_int_linearEquiv Φ.toLinearEquiv _).symm

/-- **Bounded coordinate-hyperplane pieces are Lipschitz cube-coverable.** For a coordinate `j` and
radius `R ≥ 0`, the slab `{x : x j = 0, ∀ i, |x i| ≤ R}` of the hyperplane `{x j = 0}` in `ι → ℝ`
is contained in a single Lipschitz image of the unit cube `[0,1]^(card ι - 1)` (constant `2R`):
parametrise the `card ι - 1` free coordinates affinely by `c ↦ 2R·c - R` (a bijection
`Fin (card ι - 1) ≃ {i // i ≠ j}` supplies the indices) and set coordinate `j` to `0`. This is the
boundary contribution of an orthant cut, feeding the workhorse's frontier-cover hypothesis. -/
private theorem exists_lipschitz_cube_cover_hyperplane_slab {ι : Type*} [Fintype ι]
    (j : ι) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M : ℝ≥0) (φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      LipschitzWith M φ ∧
        {x : ι → ℝ | x j = 0 ∧ ∀ i, |x i| ≤ R} ⊆ φ '' Set.Icc 0 1 := by
  classical
  have hcard : Fintype.card {i : ι // i ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  set σ : Fin (Fintype.card ι - 1) ≃ {i : ι // i ≠ j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  set φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun c i ↦ if h : i = j then 0 else (2 * R) * c (σ.symm ⟨i, h⟩) - R with hφ
  refine ⟨(2 * R).toNNReal, φ, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun c c' ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    by_cases hij : i = j
    · simp only [hφ, dif_pos hij, _root_.dist_self]; positivity
    · simp only [hφ, dif_neg hij]
      have hreorg : (2 * R) * c (σ.symm ⟨i, hij⟩) - R - ((2 * R) * c' (σ.symm ⟨i, hij⟩) - R)
          = (2 * R) * (c (σ.symm ⟨i, hij⟩) - c' (σ.symm ⟨i, hij⟩)) := by ring
      rw [Real.dist_eq, hreorg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R),
        Real.coe_toNNReal _ (by positivity)]
      gcongr
      rw [← Real.dist_eq]
      exact dist_le_pi_dist c c' (σ.symm ⟨i, hij⟩)
  · rintro x ⟨hxj, hxbd⟩
    rcases eq_or_lt_of_le hR with hR0 | hR0
    · have hx0 : x = 0 := by
        ext i; have := hxbd i; rw [← hR0] at this; exact abs_nonpos_iff.mp this
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      ext i; simp only [hφ]
      by_cases hij : i = j
      · rw [dif_pos hij, hx0]; rfl
      · rw [dif_neg hij, hx0]; simp [← hR0]
    · refine ⟨fun k ↦ (x (σ k) + R) / (2 * R), ⟨?_, ?_⟩, ?_⟩
      · intro k; simp only [Pi.zero_apply]
        rw [le_div_iff₀ (by positivity)]; have := (abs_le.mp (hxbd (σ k))).1; linarith
      · intro k; simp only [Pi.one_apply]
        rw [div_le_one (by positivity)]; have := (abs_le.mp (hxbd (σ k))).2; linarith
      · ext i
        by_cases hij : i = j
        · rw [hφ]; simp only; rw [dif_pos hij, hij]; exact hxj.symm
        · rw [hφ]; simp only [dif_neg hij, Equiv.apply_symm_apply]; field_simp; ring

/-- **Union of two Lipschitz cube covers.** If `A` and `B` are each covered by finitely many
`Lipschitz`-images of `[0,1]^(card ι - 1)`, so is `A ∪ B` (concatenate the families, take the max
constant). -/
private theorem exists_lipschitz_cover_union {ι : Type*} [Fintype ι] (A B : Set (ι → ℝ))
    (h1 : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (h2 : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ B ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (A ∪ B : Set (ι → ℝ)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  obtain ⟨m1, M1, φ1, hL1, hc1⟩ := h1
  obtain ⟨m2, M2, φ2, hL2, hc2⟩ := h2
  refine ⟨m1 + m2, max M1 M2, fun j ↦ Sum.elim φ1 φ2 (finSumFinEquiv.symm j), ?_, ?_⟩
  · intro j
    simp only
    rcases h : finSumFinEquiv.symm j with k | k
    · rw [Sum.elim_inl]; exact (hL1 k).weaken (le_max_left _ _)
    · rw [Sum.elim_inr]; exact (hL2 k).weaken (le_max_right _ _)
  · refine Set.union_subset ?_ ?_
    · refine hc1.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inl k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, subset_refl]
    · refine hc2.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inr k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, subset_refl]

/-- **Finite union of Lipschitz cube covers.** A `Fintype`-indexed union of sets, each Lipschitz
cube-covered, is itself Lipschitz cube-covered (concatenate over `Σ g, Fin (mf g)`, take the
`Finset.sup` of the constants). -/
private theorem exists_lipschitz_cover_iUnion {ι : Type*} [Fintype ι] {γ : Type*} [Finite γ]
    (A : γ → Set (ι → ℝ))
    (h : ∀ g, ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A g ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (⋃ g, A g) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  choose mf Mf φf hLf hcf using h
  set e := Fintype.equivFin (Σ g, Fin (mf g))
  set Ψ : (Σ g, Fin (mf g)) → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun p ↦ φf p.1 p.2 with hΨ
  refine ⟨Fintype.card (Σ g, Fin (mf g)), Finset.univ.sup Mf, fun j ↦ Ψ (e.symm j), ?_, ?_⟩
  · intro j
    exact (hLf (e.symm j).1 (e.symm j).2).weaken (Finset.le_sup (Finset.mem_univ _))
  · refine Set.iUnion_subset fun g ↦ (hcf g).trans (Set.iUnion_subset fun k ↦ ?_)
    refine Set.subset_iUnion_of_subset (e ⟨g, k⟩) ?_
    simp only [hΨ, Equiv.symm_apply_apply, subset_refl]

/-- **Frontier of a closed sign-orthant cut.** The closed orthant in `ι → ℝ` cutting the coordinates
`g k` (`k ∈ s` forces `≤ 0`, `k ∉ s` forces `≥ 0`) has frontier inside the union of the coordinate
hyperplanes `{y (g k) = 0}`. Proof: the orthant is closed, its strict version is open and contained
in it, so a boundary point lies in the orthant but not its interior, forcing some `y (g k) = 0`. -/
private theorem frontier_signOrthant_subset {ι κ : Type*} [Finite κ] (g : κ → ι) (s : Finset κ) :
    frontier ({y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
      ⊆ ⋃ k : κ, {y : ι → ℝ | y (g k) = 0} := by
  set O : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} with hO
  set Os : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) < 0) ∧ (∀ k ∉ s, 0 < y (g k))} with hOs
  have hOclosed : IsClosed O := by
    simp only [hO, Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply (g k)) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply (g k)))
  have hOsopen : IsOpen Os := by
    simp only [hOs, Set.setOf_and, Set.setOf_forall]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_apply (g k)) continuous_const).inter
      (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_apply (g k)))
  have hsub : Os ⊆ O := fun y hy ↦ ⟨fun k hk ↦ (hy.1 k hk).le, fun k hk ↦ (hy.2 k hk).le⟩
  intro y hy
  have hyO : y ∈ O := hOclosed.closure_eq ▸ frontier_subset_closure hy
  have hyni : y ∉ interior O := by
    rw [frontier_eq_closure_inter_closure] at hy
    rw [interior_eq_compl_closure_compl]; exact fun hh ↦ hh hy.2
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hcon
  exact hyni (mem_interior.mpr ⟨Os, hsub, hOsopen,
    ⟨fun k hk ↦ lt_of_le_of_ne (hyO.1 k hk) (hcon k),
     fun k hk ↦ lt_of_le_of_ne (hyO.2 k hk) (Ne.symm (hcon k))⟩⟩)

/-- **Lipschitz frontier cover of an orthant-cut region.** If `D₀` is bounded with a Lipschitz cube
cover of its frontier, then `D₀ ∩ orthant` (orthant cutting the coordinates `g k`) also has a
Lipschitz cube-covered frontier: `frontier (D₀ ∩ O) ⊆ frontier D₀ ∪ (closure D₀ ∩ frontier O)`
(`frontier_inter_subset`), the orthant boundary lands in finitely many coordinate hyperplanes
(`frontier_signOrthant_subset`), and each bounded hyperplane slice is cube-covered
(`exists_lipschitz_cube_cover_hyperplane_slab`); combine via the cover combinators. -/
private theorem exists_frontier_cover_inter_orthant {ι : Type*} [Fintype ι] {κ : Type*} [Finite κ]
    (g : κ → ι) (s : Finset κ) (D₀ : Set (ι → ℝ)) (hbdd : Bornology.IsBounded D₀)
    (hcov : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
          ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  obtain ⟨R, hR0, hRbd⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ closure D₀, ∀ i, |x i| ≤ R := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd.closure
    refine ⟨max R 0, le_max_right _ _, fun x hx i ↦ ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ max R 0 := le_max_of_le_left (hR x hx)
  set O : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hsub : frontier (D₀ ∩ O)
      ⊆ frontier D₀ ∪ ⋃ k : κ, {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R} := by
    refine (frontier_inter_subset D₀ O).trans (Set.union_subset ?_ ?_)
    · exact Set.inter_subset_left.trans Set.subset_union_left
    · refine fun x hx ↦ Or.inr ?_
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (frontier_signOrthant_subset g s hx.2)
      exact Set.mem_iUnion.mpr ⟨k, hxk, hRbd x hx.1⟩
  obtain ⟨m, M, φ, hL, hc⟩ := exists_lipschitz_cover_union (frontier D₀)
    (⋃ k : κ, {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R}) hcov
    (exists_lipschitz_cover_iUnion (fun k ↦ {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R})
      (fun k ↦ by
        obtain ⟨M, φ, hL, hc⟩ := exists_lipschitz_cube_cover_hyperplane_slab (g k) hR0
        exact ⟨1, M, fun _ ↦ φ, fun _ ↦ hL, hc.trans (Set.subset_iUnion_of_subset 0 subset_rfl)⟩))
  exact ⟨m, M, φ, hL, hsub.trans hc⟩

/-- **Membership in the standard integer lattice ⟺ integer coordinates.** A point of `ι → ℝ` lies in
`span ℤ (range (Pi.basisFun ℝ ι))` iff every coordinate is an integer. -/
private theorem mem_span_int_basisFun_iff {ι : Type*} [Finite ι] (v : ι → ℝ) :
    v ∈ span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ ∀ i, ∃ n : ℤ, v i = (n : ℝ) := by
  have : Fintype ι := Fintype.ofFinite ι
  simp only [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ v, Pi.basisFun_repr,
    Set.mem_range, eq_intCast, eq_comm]

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
open Classical in
/-- **Residue-decorated torsion bridge.** Mathlib's `card_isPrincipal_dvd_norm_le` refined by a
norm-residue condition: the number of `J`-divisible principal ideals of norm `≤ s` whose norm is
`≡ b (mod m)`, times the torsion order, equals the number of cone points `a ∈ idealSet K J` of
norm `≤ s` whose integer norm `intNorm (idealSetEquiv K J a)` is `≡ b (mod m)`. The residue is a
function of the norm value, so it rides along the per-norm fibre equivalence `idealSetEquivNorm`
(fibres where `(i : ZMod m) ≠ b` are empty on both sides). -/
private theorem card_isPrincipal_dvd_norm_le_residue {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (m b : ℕ) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} * torsionOrder K =
        Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} := by
  obtain hs | hs := le_or_gt 0 s
  · rw [torsionOrder, ← Nat.card_prod]
    refine Nat.card_congr <| @Equiv.ofFiberEquiv _ (γ := Finset.Iic ⌊s⌋₊) _
      (fun I ↦ ⟨Ideal.absNorm I.1.val.1, Finset.mem_Iic.mpr (Nat.le_floor I.1.prop.2.2.1)⟩)
      (fun a ↦ ⟨intNorm (idealSetEquiv K J a.1).1, Finset.mem_Iic.mpr
        (Nat.le_floor (by rw [intNorm_idealSetEquiv_apply]; exact a.prop.1))⟩) fun ⟨i, hi⟩ ↦ ?_
    simp_rw [Subtype.mk.injEq]
    have hile : (i : ℝ) ≤ s := (Nat.le_floor_iff hs).mp (Finset.mem_Iic.mp hi)
    by_cases hib : (i : ZMod m) = (b : ZMod m)
    · calc _ ≃ {I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} //
                Ideal.absNorm I.1.1 = i} × torsion K := Equiv.prodSubtypeFstEquivSubtypeProd
          _ ≃ {I : (Ideal (𝓞 K))⁰ // ((J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))) ∧
                Ideal.absNorm I.1 = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeSubtypeEquivSubtypeInter
                (p := fun I : (Ideal (𝓞 K))⁰ ↦ (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                  (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                  ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))
                (q := fun I ↦ Ideal.absNorm (I : Ideal (𝓞 K)) = i)
          _ ≃ {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeEquivRight fun I ↦ by
                constructor
                · rintro ⟨⟨h1, h2, _, _⟩, h5⟩; exact ⟨h1, h2, h5⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h2, by rw [h3]; exact hile, by rw [h3]; exact hib⟩, h3⟩
          _ ≃ {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = i} :=
                (idealSetEquivNorm K J i).symm
          _ ≃ {a : idealSet K J // intNorm (idealSetEquiv K J a).1 = i} := by
                simp_rw [← intNorm_idealSetEquiv_apply, Nat.cast_inj]; rfl
          _ ≃ _ := (Equiv.subtypeSubtypeEquivSubtype (p := fun a : idealSet K J ↦
                mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
                  ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
                (q := fun a ↦ intNorm (idealSetEquiv K J a).1 = i) fun {a} h ↦ by
                rw [← intNorm_idealSetEquiv_apply, h]
                exact ⟨by exact_mod_cast hile, by rw [h] at *; exact hib⟩).symm
    · have : IsEmpty {a : {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} //
          intNorm (idealSetEquiv K J a.1).1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.2.2)⟩
      have : IsEmpty {a : ({I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
          (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} × torsion K) //
          Ideal.absNorm a.1.1.1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.1.2.2.2.2)⟩
      exact Equiv.equivOfIsEmpty _ _
  · have : IsEmpty {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} :=
      ⟨fun I ↦ absurd I.2.2.2.1 (not_le.mpr (lt_of_lt_of_le hs (Nat.cast_nonneg _)))⟩
    have : IsEmpty {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
        ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} :=
      ⟨fun a ↦ absurd a.2.1 (not_le.mpr (lt_of_lt_of_le hs (mixedEmbedding.norm_nonneg _)))⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, zero_mul]

/-! ### The per-(orthant, coset) workhorse wrapper -/

/-- **Per-cell effective count with explicit constant.** Specialisation of the workhorse
`exists_card_coset_inter_smul_sub_volume_mul_rpow_le` to the `m`-sublattice `m • (T '' ℤ^ι)`
(realised as `T' '' ℤ^ι` with `T' = (m • ·) ∘ T`) and the orthant-cut region `D₀ ∩ orthant`, with
the leading constant stated as the explicit term `vol(Ds)/|det ((m·)∘T)|`. -/
private theorem exists_card_cell_sub_mul_rpow_le_explicit {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ℕ) (hm : (m : ℝ) ≠ 0) (D₀ : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded D₀) (hmeas : MeasurableSet D₀)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    {κ : Type*} [Finite κ] (g : κ → ι) (s : Finset κ) :
    ∃ C : ℝ, ∀ ξ : ι → ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ∩
            t • (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})) : ℝ)
          - (MeasureTheory.volume.real
              (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T
                : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|)
              * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1 : ℕ) := by
  classical
  haveI : Fintype κ := Fintype.ofFinite κ
  set T' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T
  set Ds : Set (ι → ℝ) :=
    D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hDsbdd : Bornology.IsBounded Ds := hbdd.subset Set.inter_subset_left
  have hOclosed : IsClosed {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} := by
    classical
    rw [setOf_and]
    refine IsClosed.inter ?_ ?_
    · have h : {y : ι → ℝ | ∀ k ∈ s, y (g k) ≤ 0} = ⋂ k ∈ s, {y : ι → ℝ | y (g k) ≤ 0} := by
        ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le (continuous_apply (g k)) continuous_const)
    · have h : {y : ι → ℝ | ∀ k ∉ s, 0 ≤ y (g k)}
          = ⋂ k ∈ (sᶜ : Finset κ), {y : ι → ℝ | 0 ≤ y (g k)} := by ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le continuous_const (continuous_apply (g k)))
  have hDsmeas : MeasurableSet Ds := hmeas.inter hOclosed.measurableSet
  exact exists_card_coset_inter_smul_sub_volume_mul_rpow_le T' Ds hDsbdd hDsmeas
    (exists_frontier_cover_inter_orthant g s D₀ hbdd hlip)

/-! ### The coset class and constancy of the residue on cells -/

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- The integer coordinates of a lattice point in the chart `T`. Since
`Φ x ∈ Φ '' idealLattice = T '' ℤ^ι`, the vector `T.symm (Φ x)` has integer entries
(`mem_span_int_basisFun_iff`). -/
private theorem exists_int_coord_of_mem {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    {x : mixedSpace K} (hx : x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (i : index K) :
    ∃ n : ℤ, (T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i = (n : ℝ) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have hmem : Φ x ∈ T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K)))) := by
    rw [hT]; exact ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hveq⟩ := hmem
  have hsymm : T.symm (Φ x) = v := by rw [← hveq, LinearEquiv.symm_apply_apply]
  rw [hsymm]
  exact (mem_span_int_basisFun_iff v).mp hv i

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Coset class collapses to a lattice translation.** If two lattice points have the same
reduced integer coordinates mod `m` (in the chart `T`), then their difference lies in the
`m`-sublattice `(m : ℝ) • idealLattice`. -/
private theorem sub_mem_nsmul_of_coord_eq {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    {x₁ x₂ : mixedSpace K}
    (hx₁ : x₁ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hx₂ : x₂ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hcos : ∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₁)) i) : ZMod m)) =
      ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₂)) i) : ZMod m))) :
    x₁ - x₂ ∈
      (m : ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n₁ hn₁ using exists_int_coord_of_mem J T hT hx₁
  choose n₂ hn₂ using exists_int_coord_of_mem J T hT hx₂
  rw [← hΦ] at hn₁ hn₂
  have hround : ∀ (x : mixedSpace K) (n : index K → ℤ),
      (∀ i, (T.symm (Φ x)) i = (n i : ℝ)) →
        ∀ i, round ((T.symm (Φ x)) i) = n i := fun x n h i ↦ by
    rw [h i, round_intCast]
  have hdvd : ∀ i, (m : ℤ) ∣ (n₁ i - n₂ i) := fun i ↦ by
    have h := hcos i
    rw [hround x₁ n₁ hn₁ i, hround x₂ n₂ hn₂ i] at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h
  choose p hp using hdvd
  have hdiff : T.symm (Φ x₁) - T.symm (Φ x₂) = (m : ℝ) • (fun i ↦ (p i : ℝ)) := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, hn₁ i, hn₂ i, smul_eq_mul]
    have hZ : (n₁ i - n₂ i : ℤ) = (m : ℤ) * p i := hp i
    have : (n₁ i : ℝ) - (n₂ i : ℝ) = (m : ℝ) * (p i : ℝ) := by exact_mod_cast hZ
    linarith
  have hpmem : (fun i ↦ (p i : ℝ)) ∈ span ℤ (Set.range (Pi.basisFun ℝ (index K))) :=
    (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩)
  have hTp : T (fun i ↦ (p i : ℝ)) ∈ Φ '' (mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) := by
    rw [← hT]; exact ⟨_, hpmem, rfl⟩
  obtain ⟨z, hzmem, hzeq⟩ := hTp
  refine ⟨z, hzmem, ?_⟩
  have hkey : Φ (x₁ - x₂) = Φ ((m : ℝ) • z) := by
    rw [map_sub, map_smul]
    have h1 : Φ x₁ - Φ x₂ = T (T.symm (Φ x₁) - T.symm (Φ x₂)) := by
      rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h1, hdiff, map_smul, hzeq]
  exact (Φ.injective hkey).symm

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Signed norm class is coset-constant.** If the mixed embeddings of two algebraic integers
`x, y` differ by a vector of the `m`-sublattice, then `x = y + m·w` for some `w : 𝓞 K`
(`mixedEmbedding` injective), so the algebraic norm is constant mod `m`
(`natCast_algebraNorm_add_nsmul_mul`). -/
private theorem norm_zmod_eq_of_emb_sub_mem {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (J : (Ideal (𝓞 K))⁰) (x y : 𝓞 K)
    (hsub : mixedEmbedding K (x : K) - mixedEmbedding K (y : K) ∈
      (m : ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) :
    ((Algebra.norm ℤ x : ℤ) : ZMod m) = ((Algebra.norm ℤ y : ℤ) : ZMod m) := by
  obtain ⟨v, hv, hveq⟩ := hsub
  simp only at hveq
  rw [SetLike.mem_coe, mem_idealLattice] at hv
  obtain ⟨yK, hyK, hyeq⟩ := hv
  simp only [FractionalIdeal.coe_mk0] at hyK
  obtain ⟨w, _, hweq⟩ := hyK
  rw [Algebra.linearMap_apply] at hweq
  have hkey : mixedEmbedding K ((x - y : 𝓞 K) : K)
      = mixedEmbedding K (((m : 𝓞 K) * w : 𝓞 K) : K) := by
    push_cast
    rw [map_sub, ← hveq, ← hyeq, ← hweq, Nat.cast_smul_eq_nsmul, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul]
  have hxy : x - y = (m : 𝓞 K) * w :=
    RingOfIntegers.coe_injective (K := K) ((mixedEmbedding_injective K) hkey)
  have hx : x = y + (m : 𝓞 K) * w := by linear_combination hxy
  rw [hx]
  exact natCast_algebraNorm_add_nsmul_mul m y w

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem mixedEmbedding_preimageOfMemIntegerSet_idealSetMap {K : Type*} [Field K]
    [NumberField K] (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    mixedEmbedding K ((preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : K) =
      (a : mixedSpace K) := by
  rw [mixedEmbedding_preimageOfMemIntegerSet, idealSetMap_apply]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
/-- **Residue ⟺ signed residue on an orthant.** On the orthant where the real coordinates of `a`
are negative exactly on `s`, the absolute norm residue `intNorm a ≡ b (mod m)` becomes the signed
residue `(-1)^{#s} · Norm gen_a ≡ b (mod m)` (`natAbs_norm_eq_neg_one_pow_mul_norm`). -/
private theorem residue_iff_signed_on_orthant {K : Type*} [Field K] [NumberField K]
    (m b : ℕ) (J : (Ideal (𝓞 K))⁰) (a : idealSet K J)
    (s : Finset {w : InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (a : mixedSpace K).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (a : mixedSpace K).1 w) :
    ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
      (((-1) ^ s.card * (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : ℤ) :
        ℤ) : ZMod m) = (b : ZMod m) := by
  set gen : 𝓞 K := (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K)
  have hema : mixedEmbedding K (gen : K) = (a : mixedSpace K) :=
    mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a
  have hsign := natAbs_norm_eq_neg_one_pow_mul_norm gen s
    (fun w hw ↦ by rw [hema]; exact hneg w hw) (fun w hw ↦ by rw [hema]; exact hpos w hw)
  have hRes : intNorm (idealSetEquiv K J a).val = (Algebra.norm ℤ gen).natAbs := rfl
  have hcast : ((intNorm (idealSetEquiv K J a).val : ℕ) : ZMod m) =
      (((-1) ^ s.card * (Algebra.norm ℤ gen : ℤ) : ℤ) : ZMod m) := by
    rw [hRes, ← hsign, Int.cast_natCast]
  rw [hcast]

/-! ### The geometric per-cell bijection -/

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Coset membership ⟺ coset class.** For a lattice point `x`, the chart image `Φ x` lies in the
coset `T(k') + (m·T)(ℤ^ι)` (`k'` the canonical lift of `k`) iff the reduced integer coordinates
of `x` are `k` mod `m`. -/
private theorem mem_coset_iff_cos_eq {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (k : index K → ZMod m) {x : mixedSpace K}
    (hx : x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈
        ((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ↔
      (∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i) : ZMod m)) = k i) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n hn using exists_int_coord_of_mem J T hT hx
  rw [← hΦ] at hn
  have hround : ∀ i, round ((T.symm (Φ x)) i) = n i := fun i ↦ by rw [hn i, round_intCast]
  simp only [hround, Set.mem_vadd_set, Set.mem_image, SetLike.mem_coe]
  have hgoal : (∀ i, ((n i : ZMod m)) = k i) ↔ (∀ i, (m : ℤ) ∣ (n i - (k i).val)) := by
    refine forall_congr' fun i ↦ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [hgoal]
  have hkey : ∀ p : index K → ℤ,
      (T ((fun i ↦ ((k i).val : ℝ)) + (m : ℝ) • (fun i ↦ (p i : ℝ))) = Φ x) ↔
        (∀ i, n i = (k i).val + (m : ℤ) * p i) := fun p ↦ by
    rw [← (LinearEquiv.eq_symm_apply T)]
    constructor
    · intro heq i
      have hc := congrFun heq i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i] at hc
      have : (n i : ℝ) = ((k i).val + (m : ℤ) * p i : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i]
      have := h i; push_cast [this]; ring
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hweq⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add] at hweq
    rw [mem_span_int_basisFun_iff] at hv
    choose p hp using hv
    have hpp : v = (fun i ↦ (p i : ℝ)) := funext hp
    rw [hpp] at hweq
    exact fun i ↦ ⟨p i, by rw [(hkey p).mp hweq i]; ring⟩
  · intro h
    choose p hp using h
    refine ⟨(LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T (fun i ↦ (p i : ℝ)),
      ⟨_, (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩), rfl⟩, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add]
    exact (hkey p).mpr fun i ↦ by have := hp i; lia

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
private theorem realComponent_ne_zero_of_mem_fundamentalCone {K : Type*} [Field K] [NumberField K]
    {x : mixedSpace K} (hx : x ∈ fundamentalCone K) (w : {w : InfinitePlace K // IsReal w}) :
    x.1 w ≠ 0 := fun h ↦ by
  have hp := fundamentalCone.normAtPlace_pos_of_mem hx w.1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2] at hp
  simp [h] at hp

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone-cell membership ⟺ norm bound and sign pattern.** For a cone point `x ∈ idealSet K J`
and `t ≥ 1`, the chart image `Φ x` lies in the dilated orthant cell
`t • (Φ '' normLeOne K ∩ orthant_s)` iff `mixedEmbedding.norm x ≤ t^d` and the negative real
coordinates of `x` are exactly `s`. Shared region-membership step of `card_fibre_eq_card_cell`
and `exists_card_fibre_dvd_eq_card_cell`. -/
private theorem mem_smul_cell_iff_norm_le_and_filter_eq {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : Finset {w : InfinitePlace K // IsReal w}) {t : ℝ} (ht : 1 ≤ t)
    {x : mixedSpace K} (hx : x ∈ idealSet K J) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL ''
        (normLeOne K) ∩ {y : index K → ℝ |
          (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))}) ↔
      (mixedEmbedding.norm x ≤ t ^ Module.finrank ℚ K ∧
        Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K
  have hΦreal : ∀ (x : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}),
      Φ x (Sum.inl w) = x.1 w := fun x w ↦ by
    rw [hΦ, Module.Basis.equivFunL_apply, mixedEmbedding.stdBasis_apply_isReal]
  have hcone : {x : mixedSpace K | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d}
      = t • normLeOne K := cone_normLe_eq_smul_normLeOne ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have htinv : (0 : ℝ) < t⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos ht)
  have himg : Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  have hnz : ∀ x ∈ t • normLeOne K, ∀ w : {w : InfinitePlace K // IsReal w}, x.1 w ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩ w
    exact realComponent_ne_zero_of_mem_fundamentalCone (smul_mem_of_mem hz.1 ht0) w
  rw [Set.smul_set_inter₀ ht0, Set.mem_inter_iff, ← himg]
  constructor
  · rintro ⟨hmem, horth⟩
    rw [Set.mem_image] at hmem
    obtain ⟨z, hz, hzeq⟩ := hmem
    have hxcone : x ∈ t • normLeOne K := by rwa [Φ.injective hzeq] at hz
    have hnorm : x ∈ {x | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d} := by
      rw [hcone]; exact hxcone
    refine ⟨hnorm.2, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0] at horth
    obtain ⟨hneg, hpos⟩ := horth
    refine ⟨fun hlt ↦ ?_, fun hw ↦ ?_⟩
    · by_contra hws
      have h2 := hpos w hws
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      nlinarith [h2, htinv, hlt]
    · have h2 := hneg w hw
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      rcases lt_or_gt_of_ne (hnz x hxcone w) with h | h
      · exact h
      · nlinarith [h2, htinv, h]
  · rintro ⟨hnorm, horth⟩
    have hxcone : x ∈ t • normLeOne K := by rw [← hcone]; exact ⟨hx.1, hnorm⟩
    refine ⟨⟨x, hxcone, rfl⟩, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hlt : x.1 w < 0 := by
        have : w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := horth ▸ hw
        simpa using this
      nlinarith [hlt, htinv]
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hxw : ¬ x.1 w < 0 := fun hlt ↦ hw (by
        have : w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := by simpa using hlt
        rwa [horth] at this)
      nlinarith [not_lt.mp hxw, htinv]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Classical in
/-- **Cone-membership backward step** shared by `card_fibre_eq_card_cell` and
`exists_card_fibre_dvd_eq_card_cell`. If the chart `Φ z = y` of an `I`-lattice point `z` lies in the
dilated cell `t • (Φ '' normLeOne K ∩ Os)`, then `z` is a cone point of `idealSet K I`: it lies in
`t • normLeOne K`, hence (homogeneity of the cone) in the fundamental cone. -/
private theorem mem_idealSet_of_chart_mem_smul_cell {K : Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) {t : ℝ} (ht0 : t ≠ 0) {Os : Set (index K → ℝ)}
    {y : index K → ℝ} {z : mixedSpace K}
    (hzlat : z ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K I))
    (hzeq : (mixedEmbedding.stdBasis K).equivFunL z = y)
    (hregion : y ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) :
    z ∈ idealSet K I := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have himg : Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  obtain ⟨hmem, _⟩ := (by rwa [Set.smul_set_inter₀ ht0, Set.mem_inter_iff] at hregion :
    y ∈ t • (Φ '' normLeOne K) ∧ y ∈ t • Os)
  rw [← himg, Set.mem_image] at hmem
  obtain ⟨z', hz', hz'eq⟩ := hmem
  have hzn : z ∈ t • normLeOne K := by
    rw [show z = z' from Φ.injective (by rw [hz'eq, hzeq])]; exact hz'
  exact ⟨(by obtain ⟨z'', hz'', rfl⟩ := hzn; exact smul_mem_of_mem hz''.1 ht0), hzlat⟩

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone points in a cell ⟷ lattice points in the dilated orthant cell.** Transport by the chart
`Φ` identifies the cone points of `idealSet K J` of norm `≤ t^d` in sign-orthant `s` and `m`-coset
`k` with the points of the coset `ξ_k + m·(T '' ℤ^ι)` inside the dilation `t • (D₀ ∩ orthant_s)`
(`D₀ = Φ '' normLeOne K`). Uses the cone-region homogeneity `cone_normLe_eq_smul_normLeOne`,
`Φ`-linearity, and `stdBasis_apply_isReal` (the real coordinates of `Φ x` are the real coordinates
of `x`). -/
private theorem card_fibre_eq_card_cell {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m)
    {t : ℝ} (ht : 1 ≤ t) :
    Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a : mixedSpace K))) i) : ZMod m)) = k}
    = Nat.card ↑(((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set d := Module.finrank ℚ K
  set f : {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} → (index K → ℝ) :=
    fun a ↦ Φ (a.1 : mixedSpace K) with hf
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Φ.injective h))
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  set Os : Set (index K → ℝ) :=
    {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  have hreg : ∀ x : mixedSpace K, x ∈ idealSet K J →
      (Φ x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os) ↔
        (mixedEmbedding.norm x ≤ t ^ d ∧
          Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s)) :=
    fun x hx ↦ mem_smul_cell_iff_norm_le_and_filter_eq J s ht hx
  have hsub : ((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
      (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
        (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))))
      ⊆ (Φ '' (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)) := by
    rw [← hT]
    rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add]
    rw [← map_add]
    refine ⟨_, ?_, rfl⟩
    refine add_mem ((mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨(k i).val, rfl⟩)) ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hv _
  have hset : Set.range f =
      (((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) := by
    ext y
    simp only [hf, Set.mem_range, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hP, rfl⟩
      refine ⟨(mem_coset_iff_cos_eq m hm J T hT k ha.2).mpr (fun i ↦ congrFun hP.2.2 i), ?_⟩
      exact hreg a ha |>.mpr ⟨hP.1, hP.2.1⟩
    · rintro ⟨hcoset, hregion⟩
      obtain ⟨z, hzlat, hzeq⟩ := hsub hcoset
      have hzcone : z ∈ idealSet K J :=
        mem_idealSet_of_chart_mem_smul_cell J ht0 hzlat hzeq hregion
      refine ⟨z, hzcone, ⟨?_, ?_, ?_⟩, hzeq⟩
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).1
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).2
      · funext i
        exact (mem_coset_iff_cos_eq m hm J T hT k hzcone.2).mp (by rw [hzeq]; exact hcoset) i
  rw [← Nat.card_range_of_injective hfinj, hset]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Residue is constant on an (orthant, coset) cell** (the constancy step of
`exists_card_residue_fibre_sub_mul_rpow_le`, extracted): two cone points of `idealSet K J` sharing
sign-orthant `s` and `m`-coset `k` carry the same norm residue. -/
private theorem residue_fibre_const_aux {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m)
    (a a' : idealSet K J)
    (horth : Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
      (a : mixedSpace K).1 w < 0) = s)
    (hcos : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a : mixedSpace K))) i) : ZMod m)) = k)
    (horth' : Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
      (a' : mixedSpace K).1 w < 0) = s)
    (hcos' : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a' : mixedSpace K))) i) : ZMod m)) = k) :
    (((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
      ((intNorm (idealSetEquiv K J a').val : ZMod m) = (b : ZMod m))) := by
  classical
  have hsign : ∀ c : idealSet K J,
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (c : mixedSpace K).1 w < 0) = s →
      (((intNorm (idealSetEquiv K J c).val : ZMod m) = (b : ZMod m)) ↔
        (((-1) ^ s.card *
          (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J c) : 𝓞 K) : ℤ) : ℤ) :
          ZMod m) = (b : ZMod m)) := by
    intro c hc
    refine residue_iff_signed_on_orthant m b J c s (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have : w ∈ Finset.univ.filter (fun w ↦ (c : mixedSpace K).1 w < 0) := hc ▸ hw
      simpa using this
    · have hcw : (c : mixedSpace K).1 w ≠ 0 :=
        realComponent_ne_zero_of_mem_fundamentalCone c.2.1 w
      have hge : ¬ (c : mixedSpace K).1 w < 0 := fun hlt ↦ hw (by
        have : w ∈ Finset.univ.filter (fun w ↦ (c : mixedSpace K).1 w < 0) := by simpa using hlt
        rwa [hc] at this)
      exact lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hcw)
  rw [hsign a horth, hsign a' horth']
  have hnormeq : ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : ℤ) :
        ZMod m) =
      ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a') : 𝓞 K) : ℤ) : ZMod m) := by
    refine norm_zmod_eq_of_emb_sub_mem m J _ _ ?_
    rw [mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a,
      mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a']
    exact sub_mem_nsmul_of_coord_eq m J T hT a.2.2 a'.2.2 (fun i ↦ by
      rw [congrFun hcos i, congrFun hcos' i])
  push_cast
  rw [hnormeq]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **(STAGE A, fibre level) Per-(orthant, coset) effective residue count with explicit constant.**
Identical to `exists_card_residue_fibre_sub_mul_rpow_le` but with the leading constant explicit:
`if the cell carries residue b then vol((Φ''normLeOne)∩orthant)/|det ((m·)∘T)| else 0`. -/
private theorem exists_card_residue_fibre_sub_mul_rpow_le_explicit {K : Type*} [Field K]
    [NumberField K] (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {a : idealSet K J //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = k} : ℝ)
          - (if (∃ a : idealSet K J,
              (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
                (a : mixedSpace K).1 w < 0) = s) ∧
              ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
                (a : mixedSpace K))) i) : ZMod m)) = k) ∧
              ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
            then MeasureTheory.volume.real
              ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
                {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
                : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
            else 0) * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1 : ℕ) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  have hcard : Fintype.card (index K) = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
  have hconst : ∀ a a' : idealSet K J,
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ (a : mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k →
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ (a' : mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a' : mixedSpace K))) i) : ZMod m)) = k →
      (((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
        ((intNorm (idealSetEquiv K J a').val : ZMod m) = (b : ZMod m))) :=
    fun a a' h1 h2 h3 h4 ↦ residue_fibre_const_aux m b J T hT s k a a' h1 h2 h3 h4
  by_cases hQ : ∃ a : idealSet K J,
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))
  · obtain ⟨a₀, horth₀, hcos₀, hres₀⟩ := hQ
    obtain ⟨cellC, hcell⟩ := exists_card_cell_sub_mul_rpow_le_explicit T m hm
      (Φ '' (normLeOne K)) (Φ.lipschitz.isBounded_image (isBounded_normLeOne K))
      ((Φ.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr (measurableSet_normLeOne K))
      hcov (Sum.inl : {w : InfinitePlace K // IsReal w} → index K) s
    refine ⟨cellC, fun t ht ↦ ?_⟩
    rw [if_pos ⟨a₀, horth₀, hcos₀, hres₀⟩]
    have hfibre : Nat.card {a : idealSet K J //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k}
        = Nat.card {a : idealSet K J //
          mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      constructor
      · rintro ⟨⟨hn, _⟩, ho, hc⟩; exact ⟨hn, ho, hc⟩
      · rintro ⟨hn, ho, hc⟩
        exact ⟨⟨hn, (hconst a a₀ ho hc horth₀ hcos₀).mpr hres₀⟩, ho, hc⟩
    rw [hfibre, card_fibre_eq_card_cell m hm J T hT s k ht]
    have hpow1 : t ^ Module.finrank ℚ K = t ^ Fintype.card (index K) := by rw [hcard]
    have hpow2 : t ^ (Module.finrank ℚ K - 1 : ℕ) = t ^ (Fintype.card (index K) - 1 : ℕ) := by
      rw [hcard]
    rw [hpow1, hpow2]
    exact hcell (T (fun i ↦ ((k i).val : ℝ))) t ht
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [if_neg hQ]
    have hempty : IsEmpty {a : idealSet K J //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} :=
      ⟨fun a ↦ hQ ⟨a.1, a.2.2.1, a.2.2.2, a.2.1.2⟩⟩
    simp [Nat.card_of_isEmpty]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Per-(orthant, coset) effective residue count.** For a fixed sign-orthant `s` and `m`-coset
`k`, the number of cone points of `idealSet K J` of norm `≤ t^d` in orthant `s`, coset `k`, **and**
carrying the residue `b` is `L·t^d + O(t^{d-1})`. The implicit-constant form of
`exists_card_residue_fibre_sub_mul_rpow_le_explicit`. -/
private theorem exists_card_residue_fibre_sub_mul_rpow_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m) :
    ∃ L C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {a : idealSet K J //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = k} : ℝ) - L * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1 : ℕ) := by
  obtain ⟨C, hC⟩ := exists_card_residue_fibre_sub_mul_rpow_le_explicit m hm b J T hT hcov s k
  exact ⟨if (∃ a : idealSet K J,
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
        (a : mixedSpace K))) i) : ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
    then MeasureTheory.volume.real
      ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
        {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
      / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
        : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
    else 0, C, hC⟩

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
/-- **Finiteness of bounded-norm cone points.** The cone points of `idealSet K J` of norm `≤ s`
form a finite set: they inject (via `integerSetEquiv ∘ idealSetMap`) into the product of the
finite set of integral ideals of norm `≤ ⌊s⌋` (`Ideal.finite_setOf_absNorm_le₀`) with the finite
torsion group. -/
private theorem finite_idealSet_norm_le {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : ℝ) :
    Finite {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  classical
  have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ⌊s⌋₊} :=
    (Ideal.finite_setOf_absNorm_le₀ ⌊s⌋₊).to_subtype
  refine Finite.of_injective (β := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ⌊s⌋₊} ×
      torsion K) (fun a ↦ ⟨⟨(integerSetEquiv K (idealSetMap K J a.1)).1.1, ?_⟩,
    (integerSetEquiv K (idealSetMap K J a.1)).2⟩) ?_
  · have hnorm : Ideal.absNorm ((integerSetEquiv K (idealSetMap K J a.1)).1.1 : Ideal (𝓞 K))
        = intNorm (idealSetMap K J a.1) := by
      rw [integerSetEquiv_apply_fst, intNorm, absNorm_span_singleton]
    rw [hnorm]
    refine Nat.le_floor ?_
    rw [intNorm_coe, idealSetMap_apply]
    exact a.2
  · intro a a' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have : integerSetEquiv K (idealSetMap K J a.1) = integerSetEquiv K (idealSetMap K J a'.1) :=
      Prod.ext (Subtype.ext h.1) h.2
    have h2 : idealSetMap K J a.1 = idealSetMap K J a'.1 := (integerSetEquiv K).injective this
    exact Subtype.ext (Subtype.ext (by
      have := congrArg (Subtype.val) h2; simpa [idealSetMap_apply] using this))

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone-point residue count partitions over `(orthant, coset)` cells** (the partition step
feeding the geometric cone-count estimates, for a general ideal `I₀` and chart `Tc`). -/
private theorem card_idealSet_residue_eq_sum_cell {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S : ℝ) :
    Nat.card {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))}
      = ∑ p : Finset {w : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
          (index K → ZMod m),
        Nat.card {a : idealSet K I₀ //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : NumberField.InfinitePlace K //
            NumberField.InfinitePlace.IsReal w} ↦ (a : mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = p.2} := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  let cls : {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))} →
      Finset {w : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
        (index K → ZMod m) :=
    fun a ↦ (Finset.univ.filter (fun w ↦ (a.1 : mixedSpace K).1 w < 0),
      fun i ↦ (round ((Tc.symm (Φ (a.1 : mixedSpace K))) i) : ZMod m))
  have hfinbase : Finite {a : idealSet K I₀ //
      mixedEmbedding.norm (a : mixedSpace K) ≤ S} :=
    finite_idealSet_norm_le I₀ _
  have : ∀ p : Finset {w : NumberField.InfinitePlace K //
      NumberField.InfinitePlace.IsReal w} × (index K → ZMod m),
      Finite {a : idealSet K I₀ //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
          ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : NumberField.InfinitePlace K //
          NumberField.InfinitePlace.IsReal w} ↦ (a : mixedSpace K).1 w < 0) = p.1) ∧
        (fun i ↦ (round ((Tc.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = p.2} := fun p ↦
    Finite.of_injective (fun a ↦ (⟨a.1, a.2.1.1⟩ : {a : idealSet K I₀ //
      mixedEmbedding.norm (a : mixedSpace K) ≤ S}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  rw [← Nat.card_sigma]
  refine Nat.card_congr ((Equiv.sigmaFiberEquiv cls).symm.trans (Equiv.sigmaCongrRight fun p ↦
    ?_))
  exact {
    toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, by
        have := a.2; simp only [cls, Prod.ext_iff] at this; exact ⟨this.1, this.2⟩⟩⟩
    invFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, by simp only [cls, Prod.ext_iff]; exact ⟨a.2.2.1, a.2.2.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Summed cell estimate → global cone-count estimate** (the summing step feeding the geometric
cone-count estimates). Given per-cell effective estimates at dilation `tN = S^{1/d}`, the global
cone-residue count obeys `|count(S) - (∑ L)·S| ≤ (∑ C)·S^{1-1/d}`. -/
private theorem card_residue_sum_bound_aux {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S : ℝ) (hS : 1 ≤ S)
    (Lc Cc : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) → ℝ)
    (hcell : ∀ (p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m)) (tN : ℝ),
      1 ≤ tN →
      |(Nat.card {a : idealSet K I₀ //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ tN ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = p.2} : ℝ) - Lc p * tN ^ Module.finrank ℚ K|
        ≤ Cc p * tN ^ (Module.finrank ℚ K - 1 : ℕ)) :
    |(Nat.card {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))} : ℝ)
        - (∑ p, Lc p) * S|
      ≤ (∑ p, Cc p) * S ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  set tN : ℝ := S ^ ((d : ℝ)⁻¹) with htN
  have hs0 : (0 : ℝ) < S := lt_of_lt_of_le one_pos hS
  have htN1 : 1 ≤ tN := Real.one_le_rpow hS (by positivity)
  have htNd : tN ^ d = S := by
    rw [htN, ← Real.rpow_natCast (S ^ ((d : ℝ)⁻¹)) d, ← Real.rpow_mul hs0.le,
      inv_mul_cancel₀ hdne, Real.rpow_one]
  have htNd1 : tN ^ (d - 1 : ℕ) = S ^ (1 - (d : ℝ)⁻¹) := by
    have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hdpos]; simp
    rw [htN, ← Real.rpow_natCast (S ^ ((d : ℝ)⁻¹)) (d - 1), ← Real.rpow_mul hs0.le, hdcast]
    congr 1
    rw [inv_mul_eq_div, sub_div, div_self hdne, one_div]
  rw [card_idealSet_residue_eq_sum_cell m b I₀ Tc S, Nat.cast_sum]
  have hlead : (∑ p, Lc p) * S = ∑ p, Lc p * tN ^ d := by rw [← Finset.sum_mul, htNd]
  rw [hlead, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ p, Cc p) * S ^ (1 - (d : ℝ)⁻¹) = ∑ p, Cc p * tN ^ (d - 1 : ℕ) := by
    simp_rw [htNd1, Finset.sum_mul]
  rw [hbound]
  refine Finset.sum_le_sum (fun p _ ↦ ?_)
  rw [← htNd]
  exact hcell p tN htN1

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
/-- **Effective count of cone points of `idealSet K J` with a norm residue** (the Widmer / GRS
geometric core). For a fixed nonzero ideal `J`, a modulus `m` and a residue `b`, the number of
cone points `a ∈ idealSet K J` of `mixedEmbedding.norm ≤ N·N(J)` whose integer norm
`intNorm (idealSetEquiv K J a)` is `≡ b (mod m)` is `κ·N + O(N^{1-1/d})`, `d = [K:ℚ]`.

This is the substantive analytic input. Proof (Gun–Ramaré–Sivaraman, *Counting ideals in ray
classes*, JNT 243 (2023), §3, after Widmer, Trans. AMS 362 (2010)): transport the count to the
standard coordinate space `index K → ℝ` along the chart `Φ = (stdBasis K).equivFunL`
(`map_span_int_linearEquiv` carries `idealLattice K J` to a full lattice `Λ_J = T '' ℤ^ι`); the
norm-region `fundamentalCone ∩ {norm ≤ N·N(J)}` is the real dilation `t • normLeOne K` at
`t = (N·N(J))^{1/d}` (norm-homogeneity `mixedEmbedding.norm_smul` + cone `smul`-stability
`smul_mem_iff_mem`), so the count is the number of points of `Λ_J ∩ (t • Φ '' normLeOne K)`
carrying the residue. Partition by the sign pattern `s` of the real coordinates (the orthant
decomposition `plusPart`/`negAt`); on each orthant `natAbs_norm_eq_neg_one_pow_mul_norm` turns the
absolute residue `|Norm| ≡ b` into the signed residue `Norm ≡ ±b`, which is constant on cosets of
`m • Λ_J` (`natCast_algebraNorm_add_nsmul_mul`). Count each qualifying (orthant, coset) by the
workhorse `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` (the frontier cover from
`normLeOne_frontier_lipschitz_cover_index` together with the bounded coordinate-hyperplane pieces
cut by the orthant), and sum the finitely many estimates: the leading terms give `κ·N` (with
`t^d = N·N(J)`) and the error terms `O(t^{d-1}) = O((N·N(J))^{1-1/d}) = O(N^{1-1/d})`
(`Real.rpow` algebra, `N(J) ≥ 1`). -/
private theorem exists_card_idealSet_residue_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
            ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} : ℝ) - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set NJ := Ideal.absNorm (J : Ideal (𝓞 K)) with hNJdef
  have hNJ : 0 < NJ := absNorm_pos_of_nonZeroDivisors J
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨T, hT⟩ := exists_latticeEquiv_image_idealLattice J
  obtain ⟨mc, M, φ, hφ, hcovraw⟩ := normLeOne_frontier_lipschitz_cover_index K
  have hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
      (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier (Φ '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := ⟨mc, M, φ, hφ, hcovraw⟩
  choose L C hLC using fun p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    exists_card_residue_fibre_sub_mul_rpow_le m hm b J T hT hcov p.1 p.2
  refine ⟨(∑ p, L p) * NJ, (∑ p, |C p|) * (NJ : ℝ) ^ (1 - (d : ℝ)⁻¹), fun N hN ↦ ?_⟩
  have hNN1 : 1 ≤ ((N * NJ : ℕ) : ℝ) := by
    rw [Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp hN) hNJ.ne')
  have hbase := card_residue_sum_bound_aux m b J T ((N * NJ : ℕ) : ℝ) hNN1 L (fun p ↦ |C p|)
    (fun p tN htN ↦ (hLC p tN htN).trans (by gcongr; exact le_abs_self _))
  rw [show (∑ p, L p) * NJ * (N : ℝ) = (∑ p, L p) * ((N * NJ : ℕ) : ℝ) by push_cast; ring]
  refine hbase.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg NJ),
    mul_comm ((N : ℝ) ^ _) ((NJ : ℝ) ^ _), ← mul_assoc]

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
/-- **Effective count of `J`-divisible principal ideals with a norm residue** (the geometric core
of the per-class count). For a fixed nonzero ideal `J` and a residue `b (mod m)`, the number of
`J`-divisible principal ideals of norm `≤ N·N(J)` with norm residue `b (mod m)` is
`κ·N + O(N^{1-1/d})`.

Reduction to the cone-point count `exists_card_idealSet_residue_le`: the residue-decorated torsion
bridge `card_isPrincipal_dvd_norm_le_residue` (at `s = N·N(J)`) equates the ideal count times
`torsionOrder K` with the cone-point count carrying the same residue; dividing the effective
cone-point estimate by the (nonzero) torsion order gives the bound, with `κ` and `C'` scaled by
`1/torsionOrder K`. -/
private theorem exists_card_dvd_principal_residue_eq_sub_mul_rpow_le
    {K : Type*} [Field K] [NumberField K] (m : ℕ) [NeZero m] (b : ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
            (IsPrincipal (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨κ, C', hcore⟩ := exists_card_idealSet_residue_le m b J
  have htors : (0 : ℝ) < torsionOrder K :=
    mod_cast (torsionOrder K).pos_of_ne_zero (torsionOrder_ne_zero K)
  refine ⟨κ / torsionOrder K, C' / torsionOrder K, fun N hN ↦ ?_⟩
  set cnt : ℝ := (Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
    (IsPrincipal (I : Ideal (𝓞 K)) ∧
    Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
    ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))} : ℝ) with hcnt
  set cone : ℝ := (Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
    ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ∧
    ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} : ℝ) with hcone
  have hcount : cnt * torsionOrder K = cone := by
    rw [hcnt, hcone, ← Nat.cast_mul]
    congr 1
    rw [← card_isPrincipal_dvd_norm_le_residue J m b
      ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp only [Nat.cast_le])
  have he : |cnt - κ / torsionOrder K * N| = |cone - κ * N| / torsionOrder K := by
    rw [eq_div_iff htors.ne', ← hcount,
      show cnt * torsionOrder K - κ * N
        = torsionOrder K * (cnt - κ / torsionOrder K * N) by field_simp,
      abs_mul, abs_of_pos htors, mul_comm]
  rw [he, div_le_iff₀ htors]
  calc |cone - κ * N| ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := hcore N hN
    _ = C' / torsionOrder K * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) * torsionOrder K := by
        field_simp

open Ideal in
/-- **Per-class effective residue count.** For a fixed ideal class `C`, the number of nonzero
integral ideals of norm `≤ N`, norm residue `a (mod c)`, **and class `C`** equals
`κ_C · N + O(N^{1-1/d})`. Summed over the finite class group by
`card_norm_le_residue_eq_sum_class`, this is the full effective count
`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le`. Proof: principalize to `J`-divisible
principal ideals (`card_principalize`, with `ClassGroup.mk0 J = C⁻¹`), then invoke the geometric
core `exists_card_dvd_principal_residue_eq_sub_mul_rpow_le` at modulus `c·N(J)` and residue
`a·N(J)`. -/
private theorem exists_card_norm_le_residue_class_eq_sub_mul_rpow_le
    {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c] (a : ZMod c) (C : ClassGroup (𝓞 K)) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors J
  haveI : NeZero (c * Ideal.absNorm (J : Ideal (𝓞 K))) :=
    ⟨Nat.mul_ne_zero (NeZero.ne c) hNJ.ne'⟩
  obtain ⟨κ, C', hκ⟩ := exists_card_dvd_principal_residue_eq_sub_mul_rpow_le
    (c * Ideal.absNorm (J : Ideal (𝓞 K))) (a.val * Ideal.absNorm (J : Ideal (𝓞 K))) J
  refine ⟨κ, C', fun N hN ↦ ?_⟩
  rw [card_principalize c a N C J hJ hNJ]
  exact hκ N hN

/-- **The leading constant is the limit of `count / N`.** An effective estimate
`|f N - κ·N| ≤ C'·N^{1-1/d}` (with `d ≥ 1`) pins `κ` as the limit of `f N / N`: the relative
error is `|f N / N - κ| ≤ |C'|·N^{-1/d} → 0`. In particular two leading constants for the same
counting function `f` must coincide (`Filter.Tendsto.unique`). This makes the per-residue
density of `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le` a well-defined invariant of the
residue, independent of the `∃`-witness. -/
private theorem tendsto_div_atTop_of_sub_mul_rpow_le {f : ℕ → ℝ} {κ C' : ℝ} {d : ℕ}
    (hd : 0 < d) (hbound : ∀ N : ℕ, 1 ≤ N → |f N - κ * N| ≤ C' * (N : ℝ) ^ (1 - (d : ℝ)⁻¹)) :
    Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ)) Filter.atTop (nhds κ) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hzero : Filter.Tendsto (fun N : ℕ ↦ |C'| * (N : ℝ) ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hdpos
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul |C'|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [Real.norm_eq_abs, div_sub' hNne, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos,
    mul_comm (N : ℝ) κ]
  refine (hbound N hN).trans ?_
  have hsplit : (N : ℝ) ^ (1 - (d : ℝ)⁻¹) = (N : ℝ) ^ (-(d : ℝ)⁻¹) * (N : ℝ) := by
    rw [show (1 : ℝ) - (d : ℝ)⁻¹ = -(d : ℝ)⁻¹ + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit, ← mul_assoc]
  gcongr
  exact le_abs_self C'

/-- **Effective ideal count by norm residue.** For a number field `K` and a modulus `c`, the
number of nonzero integral ideals of norm `≤ N` with norm residue `a (mod c)` is
`κ_a · N + O(N^{1-1/d})`, `d = [K:ℚ]`. Proof: split by ideal class (finitely many)
(`card_norm_le_residue_eq_sum_class`); sum the per-class effective counts
(`exists_card_norm_le_residue_class_eq_sub_mul_rpow_le`) and bound the total error by the
triangle inequality over the (finite) class group. -/
theorem exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le
    (K : Type*) [Field K] [NumberField K] (c : ℕ) [NeZero c] (a : ZMod c) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose κf C'f hκf using fun C : ClassGroup (𝓞 K) ↦
    exists_card_norm_le_residue_class_eq_sub_mul_rpow_le (K := K) c a C
  refine ⟨∑ C : ClassGroup (𝓞 K), κf C, ∑ C : ClassGroup (𝓞 K), |C'f C|, fun N hN ↦ ?_⟩
  rw [card_norm_le_residue_eq_sum_class c a N, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  exact (hκf C N hN).trans (by gcongr; exact le_abs_self _)

/-- **Norm-residue count, abbreviation.** `cardNormLeResidue K c a N` is the number of nonzero
integral ideals of `𝓞 K` of norm `≤ N` whose norm is `≡ a (mod c)`. The leading constant of its
effective estimate (`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le`) is, by
`tendsto_div_atTop_of_sub_mul_rpow_le`, the limit of `cardNormLeResidue K c a N / N`. -/
private def cardNormLeResidue (K : Type*) [Field K] [NumberField K] (c : ℕ) (a : ZMod c)
    (N : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
    ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a}

/-- The density `lim cardNormLeResidue K c a N / N` exists and equals the leading constant of
`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le`. -/
private theorem exists_tendsto_cardNormLeResidue_div (K : Type*) [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (a : ZMod c) :
    ∃ κ : ℝ, Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c a N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ) := by
  obtain ⟨κ, C', hκ⟩ := exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le K c a
  exact ⟨κ, tendsto_div_atTop_of_sub_mul_rpow_le Module.finrank_pos hκ⟩

open scoped Classical in
/-- **κ-uniformity over the realized-residue subgroup.** Under Fourier-decay `hF` (all nontrivial
`S`-character twists of the residue counts have vanishing density), the residue-count densities
`κ, κ'` of any `a, a' ∈ S` coincide. Proof: `hF` says every nontrivial Fourier coefficient of
`s ↦ κ_s` on `S` vanishes, so `eq_of_sum_char_mul_eq_zero` (finite-abelian Fourier inversion)
makes `κ_·` constant on `S`. -/
private theorem cardNormLeResidue_density_eq_of_mem_subgroup {K : Type*} [Field K] [NumberField K]
    {c : ℕ} [NeZero c] {S : Subgroup (ZMod c)ˣ}
    (hF : ∀ χ : S →* ℂˣ, χ ≠ 1 →
      Filter.Tendsto (fun N : ℕ ↦ (∑ s : S, ((χ s : ℂˣ) : ℂ) *
          (cardNormLeResidue K c ((s : (ZMod c)ˣ) : ZMod c) N : ℂ)) / (N : ℂ))
        Filter.atTop (nhds 0))
    {a a' : (ZMod c)ˣ} (ha : a ∈ S) (ha' : a' ∈ S) {κ κ' : ℝ}
    (hκ : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c (a : ZMod c) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ))
    (hκ' : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c (a' : ZMod c) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  choose κf hκf using fun s : S ↦
    exists_tendsto_cardNormLeResidue_div K c ((s : (ZMod c)ˣ) : ZMod c)
  have hκa : κ = κf ⟨a, ha⟩ := tendsto_nhds_unique hκ (hκf ⟨a, ha⟩)
  have hκa' : κ' = κf ⟨a', ha'⟩ := tendsto_nhds_unique hκ' (hκf ⟨a', ha'⟩)
  have hhat : ∀ χ : S →* ℂˣ, χ ≠ 1 →
      ∑ s : S, ((χ s : ℂˣ) : ℂ) * (κf s : ℂ) = 0 := by
    intro χ hχ
    refine tendsto_nhds_unique ?_ (hF χ hχ)
    have hsum := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) ↦
      ((Complex.continuous_ofReal.tendsto (κf s)).comp (hκf s)).const_mul ((χ s : ℂˣ) : ℂ)
    refine hsum.congr fun N ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hfc : (κf ⟨a, ha⟩ : ℂ) = (κf ⟨a', ha'⟩ : ℂ) :=
    eq_of_sum_char_mul_eq_zero (fun s ↦ (κf s : ℂ)) hhat ⟨a, ha⟩ ⟨a', ha'⟩
  rw [hκa, hκa']
  exact_mod_cast hfc

open scoped Classical in
/-- **Norm-residue density transfer.** Under Fourier-decay `hF` (every nontrivial `S`-character
twist of the residue counts has vanishing density), the effective estimate
`|#{N(I) ≤ N, N(I) ≡ a} − κ·N| ≤ C'·N^{1-1/d}` holds with a single pair `(κ, C')` for all `a ∈ S`
simultaneously. The per-residue leading constants are the limits of `count / N`
(`tendsto_div_atTop_of_sub_mul_rpow_le`), hence constant on `S`
(`cardNormLeResidue_density_eq_of_mem_subgroup`); `κ` is that common value and `C'` the sum of the
per-residue error constants over `ZMod c`. -/
theorem exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform
    (K : Type*) [Field K] [NumberField K] (c : ℕ) [NeZero c] (S : Subgroup (ZMod c)ˣ)
    (hF : ∀ χ : S →* ℂˣ, χ ≠ 1 →
      Filter.Tendsto (fun N : ℕ ↦ (∑ s : S, ((χ s : ℂˣ) : ℂ) *
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = ((s : (ZMod c)ˣ) : ZMod c)} : ℂ))
          / (N : ℂ))
        Filter.atTop (nhds 0)) :
    ∃ κ C' : ℝ, ∀ a ∈ S, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = (a : ZMod c)} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose κf C'f hκf using exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le K c
  choose κlim hκlim using exists_tendsto_cardNormLeResidue_div K c
  have hκfeq : ∀ a : ZMod c, κf a = κlim a := fun a ↦
    tendsto_nhds_unique
      (tendsto_div_atTop_of_sub_mul_rpow_le Module.finrank_pos (hκf a)) (hκlim a)
  refine ⟨κlim ((1 : (ZMod c)ˣ) : ZMod c), ∑ b : ZMod c, |C'f b|, fun a ha N hN ↦ ?_⟩
  have hconst : κlim ((a : (ZMod c)ˣ) : ZMod c) = κlim ((1 : (ZMod c)ˣ) : ZMod c) :=
    cardNormLeResidue_density_eq_of_mem_subgroup hF ha (one_mem S)
      (hκlim ((a : (ZMod c)ˣ) : ZMod c)) (hκlim ((1 : (ZMod c)ˣ) : ZMod c))
  rw [← hconst, ← hκfeq ((a : (ZMod c)ˣ) : ZMod c)]
  refine (hκf ((a : (ZMod c)ˣ) : ZMod c) N hN).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun b ↦ |C'f b|) (fun b _ ↦ abs_nonneg _) (Finset.mem_univ _))

/-! ### Realizer-driven Fourier decay (the `hF` producer) -/

/-! ### Per-class densities and the realizer transfer (Lang VI §3 Thm 3)

The honest proof of κ-constancy over the realized subgroup `S` (Lang, *Algebraic Number Theory*
GTM 110, Ch. VI §3, Thm 3) is *not* the lossy multiply-by-`𝔟`-and-sandwich argument (which only
gives `κ_a ≤ N(𝔟)·κ_{a·t}`). It goes through the **per-class** densities. We isolate the single
irreducible geometric fact — the per-class realizer transfer — and assemble the global statement
around it cleanly:

* `cardNormLeResidueClass` / `exists_tendsto_cardNormLeResidueClass_div` — the per-class count and
  its density `κ_{C,y} = lim #{N(I) ≤ N, N(I) ≡ y, [I] = C}/N`.
* `tendsto_cardNormLeResidue_div_eq_sum_class` — the density splits over the class group,
  `κ_y = ∑_C κ_{C,y}` (from `card_norm_le_residue_eq_sum_class`).
* `cardNormLeResidueClass_density_transfer` — **the geometric heart**: for a realizer `𝔟` of a
  unit `u = N(𝔟) mod c`, the per-class density transfers as `κ_{C,x} = κ_{C·[𝔟], x·u}`. Proof:
  the norm-multiplying bijection `I ↦ 𝔟·I` gives the exact identity
  `#{[I]=C, N(I)≡x, N(I)≤M} = #{[J]=C·[𝔟], N(J)≡x·u, 𝔟∣J, N(J)≤M·N(𝔟)}` (Route A); the
  `𝔟`-divisible class-`C·[𝔟]` density is `1/N(𝔟)` of the full class-`C·[𝔟]` density at the same
  residue (Route B, the limit form of the effective kernel
  `cardNormLeResidueClassDvd_sub_mul_rpow_le`), so the `N(𝔟)`-factors cancel.
* `cardNormLeResidue_density_const_of_realized` — the global statement: sum the transfer over the
  class group and reindex by `Equiv.mulRight [𝔟]`.
-/

open Ideal in
/-- **Per-class norm-residue count.** The number of nonzero integral ideals of `𝓞 K` of norm `≤ N`,
norm residue `y (mod c)`, and ideal class `C`. -/
private def cardNormLeResidueClass {K : Type*} [Field K] [NumberField K] (c : ℕ) (y : ZMod c)
    (C : ClassGroup (𝓞 K)) (N : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
    ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = y) ∧ ClassGroup.mk0 I = C}

/-- The per-class density `κ_{C,y} = lim #{N(I) ≤ N, N(I) ≡ y, [I] = C}/N` exists, as the leading
constant of the per-class effective estimate `exists_card_norm_le_residue_class_eq_sub_mul_rpow_le`
(via `tendsto_div_atTop_of_sub_mul_rpow_le`). -/
private theorem exists_tendsto_cardNormLeResidueClass_div {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (y : ZMod c) (C : ClassGroup (𝓞 K)) :
    ∃ κ : ℝ, Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c y C N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ) := by
  obtain ⟨κ, C', hκ⟩ := exists_card_norm_le_residue_class_eq_sub_mul_rpow_le (K := K) c y C
  exact ⟨κ, tendsto_div_atTop_of_sub_mul_rpow_le Module.finrank_pos hκ⟩

open Ideal in
/-- **The norm-residue density splits over the class group.** `κ_y = ∑_C κ_{C,y}`: the count
`cardNormLeResidue` is the finite sum of the per-class counts (`card_norm_le_residue_eq_sum_class`),
so its density (where it exists) is the sum of the per-class densities. -/
private theorem tendsto_cardNormLeResidue_div_eq_sum_class {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (y : ZMod c) {κ : ℝ}
    (hκ : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c y N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ))
    (κf : ClassGroup (𝓞 K) → ℝ)
    (hκf : ∀ C, Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c y C N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κf C))) :
    κ = ∑ C : ClassGroup (𝓞 K), κf C := by
  refine tendsto_nhds_unique hκ ?_
  have hsum := tendsto_finsetSum Finset.univ fun C (_ : C ∈ Finset.univ) ↦ hκf C
  refine hsum.congr fun N ↦ ?_
  rw [cardNormLeResidue, card_norm_le_residue_eq_sum_class c y N, Nat.cast_sum, Finset.sum_div]
  rfl

open Ideal in
/-- **`𝔟`-divisible per-class norm-residue count.** The number of nonzero integral ideals of
`𝓞 K` divisible by `𝔟`, of norm `≤ N`, norm residue `y (mod c)`, and ideal class `D`. -/
private def cardNormLeResidueClassDvd {K : Type*} [Field K] [NumberField K] (c : ℕ)
    (𝔟 : (Ideal (𝓞 K))⁰) (y : ZMod c) (D : ClassGroup (𝓞 K)) (N : ℕ) : ℕ :=
  Nat.card {J : (Ideal (𝓞 K))⁰ // (𝔟 : Ideal (𝓞 K)) ∣ (J : Ideal (𝓞 K)) ∧
    ((Ideal.absNorm (J : Ideal (𝓞 K)) ≤ N ∧
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ZMod c)) = y) ∧ ClassGroup.mk0 J = D)}

open Ideal in
/-- **Route A (the norm-multiplying bijection, exact).** Multiplication by `𝔟` is a bijection from
class-`C` ideals of norm `≤ N` and residue `x` onto the `𝔟`-divisible class-`C·[𝔟]` ideals of norm
`≤ N·N(𝔟)` and residue `x·N(𝔟)`. (`N(𝔟) (mod c)` is a unit so the residue condition transports both
ways; the norm scales by `N(𝔟)`, the class by `[𝔟]`, and `𝔟 ∣ 𝔟·I` is automatic.) -/
private theorem cardNormLeResidueClass_eq_dvd {K : Type*} [Field K] [NumberField K] (c : ℕ)
    [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (x : ZMod c) (C : ClassGroup (𝓞 K)) (N : ℕ) :
    cardNormLeResidueClass c x C N =
      cardNormLeResidueClassDvd c 𝔟 (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c))
        (C * ClassGroup.mk0 𝔟) (N * Ideal.absNorm (𝔟 : Ideal (𝓞 K))) := by
  classical
  have hNb : 0 < Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors 𝔟
  rw [cardNormLeResidueClass, cardNormLeResidueClassDvd]
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr
    (((Equiv.dvd 𝔟).subtypeEquiv (fun I ↦ ?_)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun J : (Ideal (𝓞 K))⁰ ↦ 𝔟 ∣ J) _))
  have hnorm : absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
      = absNorm (𝔟 : Ideal (𝓞 K)) * absNorm (I : Ideal (𝓞 K)) := by
    simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, _root_.map_mul]
  have hcls : ClassGroup.mk0 ((Equiv.dvd 𝔟) I) = ClassGroup.mk0 I * ClassGroup.mk0 𝔟 := by
    rw [Equiv.dvd_apply, map_mul, mul_comm]
  have hle : (absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≤
      N * absNorm (𝔟 : Ideal (𝓞 K))) ↔ (absNorm (I : Ideal (𝓞 K)) ≤ N) := by
    rw [hnorm, mul_comm (absNorm (𝔟 : Ideal (𝓞 K))) (absNorm (I : Ideal (𝓞 K))),
      Nat.mul_le_mul_right_iff hNb]
  have hres : (((absNorm (I : Ideal (𝓞 K)) : ZMod c)) = x) ↔
      (((absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ZMod c)) =
        x * (absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) := by
    rw [hnorm, Nat.cast_mul, mul_comm ((absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c))
      ((absNorm (I : Ideal (𝓞 K)) : ZMod c)), hu.mul_left_inj]
  have hcl : (ClassGroup.mk0 I = C) ↔
      (ClassGroup.mk0 ((Equiv.dvd 𝔟) I) = C * ClassGroup.mk0 𝔟) := by
    rw [hcls, mul_left_inj]
  rw [← hle, ← hres, ← hcl]

/-- **Multiples below a bound collapse to the floor.** For `0 < m` and `m ∣ a`, the bound `a ≤ N`
is equivalent to `a ≤ m·⌊N/m⌋` (the largest multiple of `m` not exceeding `N`). -/
private theorem Nat.le_iff_le_mul_div_of_dvd {a m : ℕ} (hm : 0 < m) (hd : m ∣ a) (N : ℕ) :
    a ≤ N ↔ a ≤ m * (N / m) := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨fun h ↦ ?_, fun h ↦ le_trans h (Nat.mul_div_le N m)⟩
  exact Nat.mul_le_mul_left m ((Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm] at h))

open Ideal in
/-- **Norm-window collapse for `𝔟`-divisible counts.** Every `𝔟`-divisible ideal has norm a
multiple of `N(𝔟)`, so the bound `N(J') ≤ N` is the same as `N(J') ≤ N(𝔟)·⌊N/N(𝔟)⌋`. Hence
the `𝔟`-divisible class-`D` residue count at bound `N` agrees with the one at the largest
multiple of `N(𝔟)` below `N`. -/
private theorem cardNormLeResidueClassDvd_floor_collapse {K : Type*} [Field K]
    [NumberField K] (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰) (y : ZMod c)
    (D : ClassGroup (𝓞 K)) (N : ℕ) :
    cardNormLeResidueClassDvd c 𝔟 y D N = cardNormLeResidueClassDvd c 𝔟 y D
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) * (N / Ideal.absNorm (𝔟 : Ideal (𝓞 K)))) := by
  classical
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  rw [cardNormLeResidueClassDvd, cardNormLeResidueClassDvd]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun J ↦ and_congr_right fun hb ↦
    and_congr_left fun _ ↦ and_congr_left fun _ ↦
      Nat.le_iff_le_mul_div_of_dvd hNB (map_dvd Ideal.absNorm hb) N)

open Ideal in
/-- **Ideal-coprimality to `(n)` implies norm-coprimality to `n`.** If an integral ideal `J` is
coprime (as ideals) to `span {(n : 𝓞 K)}`, then `gcd(N(J), n) = 1`: any prime `p ∣ gcd(N(J), n)`
has, by `exists_isMaximal_dvd_of_dvd_absNorm'`, a maximal divisor `P ∣ J` lying over `(p)`; then
`(n : 𝓞 K) ∈ P` (as `p ∣ n`), so `J ⊔ span{n} ≤ P ≠ ⊤`, contradicting coprimality. -/
private theorem absNorm_coprime_of_isCoprime_span {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (n : ℕ)
    (hcop : IsCoprime (J : Ideal (𝓞 K)) (Ideal.span {(n : 𝓞 K)})) :
    (Ideal.absNorm (J : Ideal (𝓞 K))).Coprime n := by
  by_contra hnc
  obtain ⟨p, hp, hpJ, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  obtain ⟨P, hPmax, hPunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (J : Ideal (𝓞 K)) hpJ
  have hJP : (J : Ideal (𝓞 K)) ≤ P := Ideal.le_of_dvd hPdvd
  have hpP : (p : 𝓞 K) ∈ P := by
    have hpZ : (p : ℤ) ∈ Ideal.under ℤ P := by
      rw [hPunder]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at hpZ
    simpa using hpZ
  have hnP : (n : 𝓞 K) ∈ P := by
    obtain ⟨k, hk⟩ := hpn
    rw [hk]
    push_cast
    exact Ideal.mul_mem_right _ _ hpP
  have hspanP : Ideal.span {(n : 𝓞 K)} ≤ P := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hnP
  have hsupP : (J : Ideal (𝓞 K)) ⊔ Ideal.span {(n : 𝓞 K)} ≤ P := sup_le hJP hspanP
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop, top_le_iff] at hsupP
  exact hPmax.ne_top hsupP

/-! ### Geometry-of-numbers core for the `𝔟`-divisible density (Lang VI §3 / GRS Thm 1)

The single irreducible geometric fact (`cardNormLeResidueClassDvd_div_density`) is the covolume /
CRT equidistribution: principalizing the class-`D` count at a coprime representative `J` of `D⁻¹`
sends the full count to the `J`-lattice cone-point count and the `𝔟`-divisible count to the
*sublattice* `Λ_{𝔟J} ⊆ Λ_J` cone-point count (index `N(𝔟)`, `gcd(N(𝔟), c·N(J)) = 1`). The leading
constants then differ by exactly `N(𝔟)` (the covolume ratio), the qualifying `m`-cosets being
matched by the norm-residue-preserving bijection `Λ_{𝔟J}/m·Λ_{𝔟J} ≅ Λ_J/m·Λ_J`. The lemmas below
assemble this. -/

open _root_.Submodule in
/-- The `ℤ`-span of `T` applied to the standard integer lattice, rewritten as the span of the
mapped basis (so the `IsZLattice`/covolume API of `instIsZLatticeRealSpan` applies). -/
private theorem span_image_basisFun_eq {ι : Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (span ℤ (⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι)))) : Submodule ℤ (ι → ℝ))
      = span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) := by
  have h1 : (⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ))
      = ↑(span ℤ (⇑T '' Set.range (Pi.basisFun ℝ ι)) : Submodule ℤ (ι → ℝ)) :=
    map_span_int_linearEquiv T (Set.range (Pi.basisFun ℝ ι))
  rw [h1, span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
  congr 1
  rw [Module.Basis.coe_map, Set.range_comp]

open _root_.Submodule in
/-- **Covolume of the image lattice is `|det T|`.** For a linear automorphism `T` of `ι → ℝ`, the
covolume of `T '' ℤ^ι` (computed for the standard volume) is `|det T|`: take the `ℤ`-basis
`(Pi.basisFun ℝ ι).map T`, whose change-of-basis matrix is the transpose of the standard matrix of
`T`, and apply `ZLattice.covolume_eq_det`. -/
private theorem covolume_image_basisFun_eq_abs_det {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ZLattice.covolume (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) : Submodule ℤ (ι → ℝ))
      = |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
  classical
  have hli : LinearIndependent ℤ ⇑((Pi.basisFun ℝ ι).map T) :=
    ((Pi.basisFun ℝ ι).map T).linearIndependent.restrict_scalars (by
      simpa using (algebraMap ℤ ℝ).injective_int)
  set b : Module.Basis ι ℤ (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) : Submodule ℤ (ι → ℝ)) :=
    Module.Basis.span hli with hbdef
  rw [ZLattice.covolume_eq_det _ b, show ((↑) ∘ b) = ⇑((Pi.basisFun ℝ ι).map T) from
      funext fun i ↦ by rw [Function.comp_apply, hbdef, Module.Basis.coe_span_apply],
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
    ← Matrix.det_transpose (LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
      (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))]
  congr 1

open Ideal NumberField in
/-- **The relative index of `𝔟J` in `J` (as additive subgroups of `𝓞 K`) is `N(𝔟)`.** From
`relIndex·index = index` (`AddSubgroup.relIndex_mul_index`) with `index = absNorm` (the additive
index of an ideal is its absolute norm, `cardQuot`) and `N(𝔟J) = N(𝔟)·N(J)`. -/
private theorem relIndex_mul_ideal_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    ((𝔟 * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).toAddSubgroup.relIndex
        ((J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).toAddSubgroup
      = Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := by
  classical
  have hle : ((𝔟 * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).toAddSubgroup
      ≤ ((J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).toAddSubgroup := by
    rw [Submodule.toAddSubgroup_le]
    push_cast
    exact Ideal.mul_le_right
  have key := AddSubgroup.relIndex_mul_index hle
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index] at key
  have hNbJ : Ideal.absNorm ((𝔟 * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
      = Ideal.absNorm (𝔟 : Ideal (𝓞 K)) * Ideal.absNorm (J : Ideal (𝓞 K)) := by
    rw [Submonoid.coe_mul, map_mul]
  rw [hNbJ] at key
  exact Nat.eq_of_mul_eq_mul_right (Ideal.absNorm_pos_of_nonZeroDivisors J) key

open Ideal NumberField in
/-- **Cone-point inclusion for a divisor multiple.** Since `(𝔟J : Ideal) ⊆ (J : Ideal)`, the ideal
lattice `Λ_{𝔟J}` is contained in `Λ_J`, hence `idealSet K (𝔟J) ⊆ idealSet K J`. -/
private theorem idealLattice_mul_le {K : Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K (𝔟 * J))
      ≤ NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) := by
  intro x hx
  rw [NumberField.mixedEmbedding.mem_idealLattice] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, ?_, rfl⟩
  have hsub : (FractionalIdeal.mk0 K (𝔟 * J) : FractionalIdeal (𝓞 K)⁰ K)
      ≤ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) := by
    simp only [FractionalIdeal.coe_mk0]
    rw [FractionalIdeal.coeIdeal_le_coeIdeal]
    exact Ideal.mul_le_right
  exact hsub hy

open Ideal NumberField in
/-- **The ideal lattice as an additive subgroup is the image of the ideal under
`mixedEmbedding ∘ algebraMap`.** For an integral ideal `J`, `Λ_J = mixedEmbedding '' (J : Set 𝓞K)`
additively. -/
private theorem idealLattice_toAddSubgroup_eq {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) :
    (NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).toAddSubgroup
      = ((J : Ideal (𝓞 K)).toAddSubgroup).map
          (((NumberField.mixedEmbedding K).toAddMonoidHom).comp
            (algebraMap (𝓞 K) K).toAddMonoidHom) := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, NumberField.mixedEmbedding.mem_idealLattice,
    AddSubgroup.mem_map, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [FractionalIdeal.coe_mk0] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨algebraMap (𝓞 K) K z, ?_, rfl⟩
    simp only [FractionalIdeal.coe_mk0]
    exact ⟨z, hz, rfl⟩

open Ideal NumberField in
/-- **The relative index of the sublattice `Λ_{𝔟J} ⊆ Λ_J` is `N(𝔟)`.** Transport the ideal index
`relIndex(𝔟J, J) = N(𝔟)` (`relIndex_mul_ideal_eq_absNorm`) along the injective additive map
`mixedEmbedding ∘ algebraMap` (`relIndex_map_map_of_injective`). -/
private theorem relIndex_idealLattice_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    (NumberField.mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K (𝔟 * J))).toAddSubgroup.relIndex
        (NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).toAddSubgroup
      = Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := by
  have hinj : Function.Injective
      (((NumberField.mixedEmbedding K).toAddMonoidHom).comp
        (algebraMap (𝓞 K) K).toAddMonoidHom) := by
    rw [AddMonoidHom.coe_comp]
    exact (NumberField.mixedEmbedding_injective K).comp (IsFractionRing.injective (𝓞 K) K)
  rw [idealLattice_toAddSubgroup_eq, idealLattice_toAddSubgroup_eq,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_mul_ideal_eq_absNorm]

open Ideal NumberField NumberField.mixedEmbedding _root_.Submodule in
/-- The chart lattice `L' = T' '' ℤ^ι` (`= Φ '' Λ_{𝔟J}`) equals `Λ_{𝔟J}.map Φ` as a submodule of
`index K → ℝ`. -/
private theorem chart_lattice_eq_map {K : Type*} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T)) : Submodule ℤ (index K → ℝ))
      = (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).map
          (((mixedEmbedding.stdBasis K).equivFunL :
            mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap := by
  rw [← span_image_basisFun_eq, hT]
  have : ((mixedEmbedding.stdBasis K).equivFunL ''
        ((mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) : Set (mixedSpace K))
        : Set (index K → ℝ))
      = ↑((mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).map
          (((mixedEmbedding.stdBasis K).equivFunL :
            mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap) := by
    rw [Submodule.map_coe]
    rfl
  rw [this, span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

open Ideal NumberField NumberField.mixedEmbedding _root_.Submodule in
/-- The chart sublattice `L' = T' '' ℤ^ι ⊆ L = T '' ℤ^ι` (image of `Λ_{𝔟J} ⊆ Λ_J`). -/
private theorem chart_sublattice_le {K : Type*} [Field K] [NumberField K] (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T')) : Submodule ℤ (index K → ℝ))
      ≤ span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T)) := by
  rw [chart_lattice_eq_map J T hT, chart_lattice_eq_map (𝔟 * J) T' hT']
  exact Submodule.map_mono (idealLattice_mul_le J 𝔟)

open Ideal NumberField NumberField.mixedEmbedding _root_.Submodule in
/-- The relative index of the chart sublattice `T' '' ℤ^ι ⊆ T '' ℤ^ι` is `N(𝔟)` (transport of
`relIndex_idealLattice_eq_absNorm` along the chart `Φ`). -/
private theorem relIndex_chart_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))).toAddSubgroup.relIndex
        (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))).toAddSubgroup
      = Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := by
  have hΦinj : Function.Injective
      (((mixedEmbedding.stdBasis K).equivFunL :
        mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap :=
    ((mixedEmbedding.stdBasis K).equivFunL : mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).injective
  rw [chart_lattice_eq_map J T hT, chart_lattice_eq_map (𝔟 * J) T' hT',
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hΦinj]
  exact relIndex_idealLattice_eq_absNorm J 𝔟

open Ideal NumberField NumberField.mixedEmbedding in
/-- **The covolume / `|det|` scaling of the sublattice chart.** If `T` and `T'` are the lattice
charts of `Λ_J` and `Λ_{𝔟J}` respectively (`exists_latticeEquiv_image_idealLattice`), then
`|det T'| = N(𝔟)·|det T|`: pushing `Λ_{𝔟J} ⊆ Λ_J` through the chart `Φ`,
`covol(T' '' ℤ^ι) / covol(T '' ℤ^ι) = relIndex(Λ_{𝔟J}, Λ_J) = N(𝔟)`
(`covolume_div_covolume_eq_relIndex`, `relIndex_idealLattice_eq_absNorm`,
`covolume_image_basisFun_eq_abs_det`). -/
private theorem abs_det_latticeEquiv_mul {K : Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ))) :
    |LinearMap.det (T' : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ)
        * |LinearMap.det (T : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| := by
  classical
  set L : Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))
  set L' : Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
  have hcov := ZLattice.covolume_div_covolume_eq_relIndex L' L
    (chart_sublattice_le J 𝔟 T T' hT hT')
  rw [relIndex_chart_eq_absNorm J 𝔟 T T' hT hT',
    covolume_image_basisFun_eq_abs_det, covolume_image_basisFun_eq_abs_det] at hcov
  have hdetJ : (0 : ℝ) < |LinearMap.det (T : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' T).ne_zero
  field_simp at hcov
  linarith [hcov]

open _root_.Submodule Pointwise in
/-- **CRT single-coset fact.** For lattices `L' ⊆ L` in `ι → ℝ` whose relative index is coprime to
`m`, and any `m`-coset `ξ +ᵥ m·L` of `L` with `ξ ∈ L`, the points of the coset lying in the
sublattice `L'` form a *single* `m·L'`-coset `ξ' +ᵥ m·L'`. Proof: multiplication by `m` is bijective
on the finite quotient `L/L'` (`Nat.Coprime.nsmul_right_bijective`), giving both `ξ ∈ L' + m·L`
(surjectivity, the representative `ξ'`) and `(a ∈ L ∧ m·a ∈ L') → a ∈ L'` (injectivity, the
single-coset collapse). -/
private theorem crt_single_coset {ι : Type*} [Finite ι] (L L' : Submodule ℤ (ι → ℝ))
    (hle : L' ≤ L)
    [Finite (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)]
    (m : ℕ)
    (hcop : (Nat.card (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)).Coprime m)
    {ξ : ι → ℝ} (hξ : ξ ∈ L) :
    ∃ ξ' : ι → ℝ, ξ' ∈ L' ∧
      {a : ι → ℝ | a ∈ L' ∧ a ∈ ξ +ᵥ ((m : ℝ) • (L : Set (ι → ℝ)))}
        = (ξ' +ᵥ ((m : ℝ) • (L' : Set (ι → ℝ)))) := by
  have hmsmul : ∀ (M : Submodule ℤ (ι → ℝ)), ((m : ℝ) • (M : Set (ι → ℝ)))
      = {z | ∃ x ∈ M, z = m • x} := by
    intro M
    ext z
    simp only [Set.mem_smul_set, SetLike.mem_coe, Set.mem_setOf_eq]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, Nat.cast_smul_eq_nsmul]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [h, Nat.cast_smul_eq_nsmul]⟩⟩
  have hbij := hcop.nsmul_right_bijective
    (G := L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
  have hsurj : ∃ a' ∈ L'.toAddSubgroup, ∃ a ∈ L.toAddSubgroup, ξ = a' + m • a := by
    obtain ⟨q, hq⟩ := hbij.2 (QuotientAddGroup.mk (⟨ξ, hξ⟩ : L.toAddSubgroup))
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only at hq
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    exact ⟨(-(m • (a : ι → ℝ)) + ξ), by simpa using hq, (a : ι → ℝ), a.2, by abel⟩
  obtain ⟨ξ', hξ'L', a₀, ha₀L, hξeq⟩ := hsurj
  refine ⟨ξ', hξ'L', ?_⟩
  have hinj2 : ∀ a : ι → ℝ, a ∈ L → m • a ∈ L' → a ∈ L' := by
    intro a ha hma
    have hzero : m • (QuotientAddGroup.mk (⟨a, ha⟩ : L.toAddSubgroup)
        : L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
        = (0 : L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      simpa using hma
    have hq0 : (QuotientAddGroup.mk (⟨a, ha⟩ : L.toAddSubgroup)
        : L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) = 0 :=
      hbij.1 (by simp only [hzero, smul_zero])
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq0
    simpa using hq0
  ext a
  simp only [Set.mem_setOf_eq, hmsmul, Set.mem_vadd_set, Set.mem_setOf_eq, vadd_eq_add]
  constructor
  · rintro ⟨haL', w, ⟨x, hxL, rfl⟩, hweq⟩
    rw [hξeq] at hweq
    have hmem : m • (a₀ + x) = a - ξ' := by
      rw [smul_add, ← hweq]
      abel
    refine ⟨a - ξ', ⟨a₀ + x, ?_, ?_⟩, by abel⟩
    · exact hinj2 _ (L.add_mem ha₀L hxL) (by rw [hmem]; exact L'.sub_mem haL' hξ'L')
    · rw [hmem]
  · rintro ⟨w, ⟨y, hyL', rfl⟩, rfl⟩
    refine ⟨L'.add_mem hξ'L' (L'.nsmul_mem hyL' m), m • (y - a₀),
      ⟨y - a₀, L.sub_mem (hle hyL') ha₀L, rfl⟩, ?_⟩
    rw [hξeq, smul_sub]
    abel

open Ideal in
/-- **(L1) Coprime class representative.** Every ideal class `D` has an integral representative `J`
whose absolute norm is coprime to a prescribed positive integer `n`. (Standard avoidance: from any
representative `J₀` of `D`, multiply by a principal ideal supported away from the prime factors of
`n·N(J₀)` to clear the common factors; the class is unchanged and the resulting norm is coprime to
`n`.) This is the representative used to align the two cone-point lattices in the covolume / CRT
density transfer so that `gcd(N(𝔟), c·N(J)) = 1`. -/
private theorem exists_mk0_eq_absNorm_coprime {K : Type*} [Field K] [NumberField K]
    (D : ClassGroup (𝓞 K)) (n : ℕ) (hn : 0 < n) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = D ∧
      (Ideal.absNorm (J : Ideal (𝓞 K))).Coprime n := by
  classical
  rcases eq_or_ne n 1 with rfl | hn1
  · obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective D
    exact ⟨J, hJ, Nat.coprime_one_right _⟩
  have hn2 : 2 ≤ n := by lia
  obtain ⟨J₀, hJ₀⟩ := ClassGroup.mk0_surjective D⁻¹
  have hJ₀ne : (J₀ : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J₀
  set 𝔫 : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)} with h𝔫
  have hnZ : (n : 𝓞 K) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := 𝓞 K)).mpr hn.ne'
  have h𝔫ne : 𝔫 ≠ ⊥ := by
    rwa [h𝔫, Ne, Ideal.span_singleton_eq_bot]
  have h𝔫top : 𝔫 ≠ ⊤ := by
    rw [Ne, ← Ideal.absNorm_eq_one_iff, h𝔫, Ideal.absNorm_span_natCast]
    have : 2 ≤ n ^ Module.finrank ℤ (𝓞 K) :=
      le_trans hn2 (Nat.le_self_pow Module.finrank_pos.ne' n)
    lia
  have hle : 𝔫 * (J₀ : Ideal (𝓞 K)) ≤ (J₀ : Ideal (𝓞 K)) := Ideal.mul_le_right
  have hIne : 𝔫 * (J₀ : Ideal (𝓞 K)) ≠ 0 := mul_ne_zero h𝔫ne hJ₀ne
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hIne
  have hane : a ≠ 0 := by
    intro hbot
    rw [hbot, Ideal.span_singleton_zero, sup_bot_eq] at ha
    apply h𝔫top
    have : (J₀ : Ideal (𝓞 K)) * 𝔫 = (J₀ : Ideal (𝓞 K)) * ⊤ := by
      rwa [Ideal.mul_top, mul_comm]
    exact mul_left_cancel₀ hJ₀ne this
  have haJ₀ : Ideal.span {a} ≤ (J₀ : Ideal (𝓞 K)) := le_sup_right.trans (le_of_eq ha)
  obtain ⟨J₁, hJ₁⟩ : (J₀ : Ideal (𝓞 K)) ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr haJ₀
  have hJ₁ne : J₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ₁
    exact hane hJ₁
  have hcop : 𝔫 ⊔ J₁ = ⊤ := by
    have hkey : (J₀ : Ideal (𝓞 K)) * (𝔫 ⊔ J₁) = (J₀ : Ideal (𝓞 K)) * ⊤ := by
      calc (J₀ : Ideal (𝓞 K)) * (𝔫 ⊔ J₁)
          = (J₀ : Ideal (𝓞 K)) * 𝔫 ⊔ (J₀ : Ideal (𝓞 K)) * J₁ := Ideal.mul_sup _ _ _
        _ = 𝔫 * (J₀ : Ideal (𝓞 K)) ⊔ Ideal.span {a} := by rw [mul_comm (J₀ : Ideal (𝓞 K)) 𝔫, hJ₁]
        _ = (J₀ : Ideal (𝓞 K)) := ha
        _ = (J₀ : Ideal (𝓞 K)) * ⊤ := (Ideal.mul_top _).symm
    exact mul_left_cancel₀ hJ₀ne hkey
  have hJ₁mem : J₁ ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJ₁ne
  have hsaZ : Ideal.span {a} ≠ 0 := by
    rwa [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
  set J₁' : (Ideal (𝓞 K))⁰ := ⟨J₁, hJ₁mem⟩ with hJ₁'
  refine ⟨J₁', ?_, ?_⟩
  · have hsa_mem : Ideal.span {a} ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hsaZ
    have hprinc : ClassGroup.mk0 (⟨Ideal.span {a}, hsa_mem⟩ : (Ideal (𝓞 K))⁰) = 1 :=
      (ClassGroup.mk0_eq_one_iff hsa_mem).mpr ⟨a, rfl⟩
    have hfact : (⟨Ideal.span {a}, hsa_mem⟩ : (Ideal (𝓞 K))⁰) = J₀ * J₁' :=
      Subtype.ext (by simp only [Submonoid.coe_mul, hJ₁', hJ₁])
    rw [hfact, map_mul, hJ₀] at hprinc
    have hinv := mul_eq_one_iff_eq_inv.mp hprinc
    rw [← inv_inv (ClassGroup.mk0 J₁'), ← hinv, inv_inv]
  · have hcopI : IsCoprime (J₁ : Ideal (𝓞 K)) 𝔫 := by
      rwa [Ideal.isCoprime_iff_sup_eq, sup_comm]
    exact absNorm_coprime_of_isCoprime_span J₁' n (by
      simpa only [hJ₁'] using hcopI)

private theorem image_range_basisFun_eq {ι : Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (⇑T '' Set.range (Pi.basisFun ℝ ι)) = Set.range ((Pi.basisFun ℝ ι).map T) := by
  rw [Module.Basis.coe_map, Set.range_comp]

open _root_.Submodule Pointwise in
/-- The `m`-sublattice of the chart lattice, in workhorse form: the image of `ℤ^ι` under
`(m·) ∘ T` equals `m · (T '' ℤ^ι)`. -/
private theorem smul_chart_lattice_eq {ι : Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m : ℕ) (hm : (m : ℝ) ≠ 0) :
    (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T) ''
      (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))
      = ((m : ℝ) • (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) : Set (ι → ℝ))) := by
  have hLeq : (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) : Set (ι → ℝ))
      = ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
    rw [map_span_int_linearEquiv, image_range_basisFun_eq]
  ext z
  simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, Set.mem_image,
    Set.mem_smul_set, SetLike.mem_coe, hLeq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨T v, ⟨v, hv, rfl⟩, by rw [map_smul]⟩
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by rw [map_smul]⟩

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Submodule Pointwise Classical in
/-- **Sublattice cell count.** Partition the `𝔟J`-cone points by the *`J`*-lattice chart `T`
(legitimate since `idealSet K (𝔟J) ⊆ idealSet K J`, `idealLattice_mul_le`): for `gcd(N(𝔟), m) = 1`,
the `𝔟J`-cone points of norm `≤ t^d`, sign-orthant `s`, `J`-coset `k`, biject (via `Φ`) with a
single `m·Λ_{𝔟J}`-coset `ξ' +ᵥ m·(T' '' ℤ^ι)` inside `t·(D₀ ∩ orthant_s)`. This is
`card_fibre_eq_card_cell` for `T` intersected with sublattice membership, by `crt_single_coset`. -/
private theorem exists_card_fibre_dvd_eq_card_cell {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟 : Ideal (𝓞 K))).Coprime m)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : T' '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ)))
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ ξ' : index K → ℝ, Nat.card {a : idealSet K (𝔟 * J) //
        mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a : mixedSpace K))) i) : ZMod m)) = k}
      = Nat.card ↑((ξ' +ᵥ ((m : ℝ) • (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
          : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  set Os : Set (index K → ℝ) :=
    {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  set L : Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))
    with hLdef
  set L' : Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
    with hL'def
  have hrel : L'.toAddSubgroup.relIndex L.toAddSubgroup = Ideal.absNorm (𝔟 : Ideal (𝓞 K)) :=
    relIndex_chart_eq_absNorm J 𝔟 T T' hT hT'
  have hNB : 0 < Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors 𝔟
  haveI hfin : Finite (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) := by
    rw [← AddSubgroup.index_ne_zero_iff_finite]
    rw [show (L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup).index
        = L'.toAddSubgroup.relIndex L.toAddSubgroup from rfl, hrel]
    exact hNB.ne'
  have hcopC : (Nat.card (L.toAddSubgroup ⧸
      L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)).Coprime m := by
    rw [show Nat.card (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
        = L'.toAddSubgroup.relIndex L.toAddSubgroup from rfl, hrel]
    exact hcop
  have hLL' : L' ≤ L := chart_sublattice_le J 𝔟 T T' hT hT'
  have hξkL : (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) ∈ L := by
    have hv : (fun i ↦ ((k i).val : ℝ)) ∈ span ℤ (Set.range (Pi.basisFun ℝ (index K))) := by
      rw [mem_span_int_basisFun_iff]
      exact fun i ↦ ⟨((k i).val : ℤ), by push_cast; rfl⟩
    have hmem : (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ)
        ∈ ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K)))) := ⟨_, hv, rfl⟩
    rw [map_span_int_linearEquiv] at hmem
    rw [hLdef]
    rwa [image_range_basisFun_eq] at hmem
  obtain ⟨ξ', hξ'L', hcoset⟩ := crt_single_coset L L' hLL' m hcopC hξkL
  refine ⟨ξ', ?_⟩
  have hΦΛ' : ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ)) = ↑L' := by
    rw [hL'def, ← hT', map_span_int_linearEquiv, image_range_basisFun_eq]
  have hincl : idealSet K (𝔟 * J) ⊆ idealSet K J := by
    intro x hx
    exact ⟨hx.1, idealLattice_mul_le J 𝔟 hx.2⟩
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hreg : ∀ x : mixedSpace K, x ∈ idealSet K J →
      (Φ x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os) ↔
        (mixedEmbedding.norm x ≤ t ^ d ∧
          Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s)) :=
    fun x hx ↦ mem_smul_cell_iff_norm_le_and_filter_eq J s ht hx
  set f : {a : idealSet K (𝔟 * J) //
      mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} → (index K → ℝ) :=
    fun a ↦ Φ (a.1 : mixedSpace K) with hf
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Φ.injective h))
  have hset : Set.range f =
      ((ξ' +ᵥ ((m : ℝ) • (L' : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) := by
    ext y
    simp only [hf, Set.mem_range, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hP, rfl⟩
      have haJ : a ∈ idealSet K J := hincl ha
      have haL' : Φ a ∈ L' := by
        have hmm : Φ a ∈ ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ)) := ⟨a, ha.2, rfl⟩
        rwa [hΦΛ'] at hmm
      have hcosetmem : Φ a ∈ (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))) :=
        (mem_coset_iff_cos_eq m hm J T hT k haJ.2).mpr (fun i ↦ congrFun hP.2.2 i)
      have hΦacoset : Φ a ∈ ξ' +ᵥ ((m : ℝ) • (L' : Set (index K → ℝ))) := by
        have hmemL : Φ a ∈ {b | b ∈ L' ∧ b ∈ (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
            ((m : ℝ) • (L : Set (index K → ℝ)))} := by
          refine ⟨haL', ?_⟩
          rw [hLdef, ← smul_chart_lattice_eq T m hm]
          exact hcosetmem
        rwa [hcoset] at hmemL
      exact ⟨hΦacoset, (hreg a haJ).mpr ⟨hP.1, hP.2.1⟩⟩
    · rintro ⟨hcosetmem, hregion⟩
      have hyL' : y ∈ L' := by rw [hcoset.symm] at hcosetmem; exact hcosetmem.1
      have hyΛ' : y ∈ ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ)) := by rw [hΦΛ']; exact hyL'
      obtain ⟨z, hzlat, hzeq⟩ := hyΛ'
      have hzcone : z ∈ idealSet K (𝔟 * J) :=
        mem_idealSet_of_chart_mem_smul_cell (𝔟 * J) ht0 hzlat hzeq hregion
      have hzJ : z ∈ idealSet K J := hincl hzcone
      have hcosetz : Φ z ∈ (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))) := by
        have hymem : y ∈ {a | a ∈ L' ∧ a ∈ (T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
            ((m : ℝ) • (L : Set (index K → ℝ)))} := by rw [hcoset]; exact hcosetmem
        rw [smul_chart_lattice_eq T m hm, ← hLdef, show (Φ z : index K → ℝ) = y from hzeq]
        exact hymem.2
      refine ⟨z, hzcone, ⟨?_, ?_, ?_⟩, hzeq⟩
      · exact ((hreg z hzJ).mp (by rw [hzeq]; exact hregion)).1
      · exact ((hreg z hzJ).mp (by rw [hzeq]; exact hregion)).2
      · funext i
        exact (mem_coset_iff_cos_eq m hm J T hT k hzJ.2).mp hcosetz i
  rw [← Nat.card_range_of_injective hfinj, hset]

/-! ### Final assembly of (L2): the dvd-density is `κfull/N(𝔟)`

The four stages below assemble the geometry-of-numbers kernel
`cardNormLeResidueClassDvd_div_density` from the cell chain and the `𝔟J`-sublattice cruxes.
* **A** (`exists_card_cell_sub_mul_rpow_le_explicit`): the per-cell workhorse estimate with its
  leading constant `vol(Ds)/|det ((m·)∘T)|` made explicit (the existential of
  `exists_card_cell_sub_mul_rpow_le` re-bound to the term its proof constructs).
* **B** (`exists_card_idealSet_residue_real_le_dvd`): the summed `𝔟J`-cone-point residue count
  with leading constant `κ_J/N(𝔟)`, `κ_J` the `J`-cone-point constant assembled from the per-cell
  constants of `exists_card_residue_fibre_sub_mul_rpow_le_explicit`. Per `(orthant, J-coset)` cell,
  case on whether the `J`-cell carries the residue `b`: if so the `𝔟J`-residue filter is vacuous
  (constancy on the `J`-coset), so the count is the gateway full cell count
  `vol(Ds)/|det ((m·)∘T')|·t^d`; if not, every `𝔟J`-point is a `J`-point of the wrong residue, so
  the count is `0`. The det ratio `|det ((m·)∘T')| = N(𝔟)·|det ((m·)∘T)|` makes the per-cell ratio
  exactly `N(𝔟)`.
* **C** (`card_principalize_dvd`, principalization): the `𝔟J`-cone count is the
  `𝔟`-and-`J`-divisible principal count (coprime `J,𝔟` ⟹ `J ∣ I ∧ 𝔟 ∣ I ⟺ 𝔟J ∣ I`), which through
  `card_principalize` is
  `cardNormLeResidueClassDvd`.
* **D**: `tendsto_div_atTop_of_sub_mul_rpow_le` + `tendsto_nhds_unique` against `hκfull`. -/

open Ideal NumberField NumberField.mixedEmbedding _root_.Submodule Pointwise in
/-- The chart-`det` ratio `|det ((m·)∘T')| = N(𝔟)·|det ((m·)∘T)|`, from `abs_det_latticeEquiv_mul`
(the `|det (m·)|` factor cancels). -/
private theorem abs_det_smulTrans_mul {K : Type*} [Field K] [NumberField K]
    (m : ℝ) (hm : m ≠ 0) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ))) :
    |LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) m hm).trans T'
        : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ)))|
      = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ)
        * |LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) m hm).trans T
            : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ)))| := by
  have hdet := abs_det_latticeEquiv_mul J 𝔟 T T' hT hT'
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp,
    abs_mul, abs_mul, hdet]
  ring

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Submodule Pointwise Classical in
/-- **(STAGE B, fibre level) Per-(orthant, coset) effective `𝔟J`-residue count.** The same cell
`(s, k)` of `idealSet K (𝔟J)`, filtered by residue `b`, has leading constant `L_J/N(𝔟)` where `L_J`
is the explicit `J`-cell constant of `exists_card_residue_fibre_sub_mul_rpow_le_explicit`. Case on
whether the `J`-cell carries residue `b`: if so the `𝔟J`-residue filter is vacuous (constancy on the
`J`-coset, `residue_fibre_const_aux` via `idealLattice_mul_le`), so the count is the gateway full
cell count `exists_card_fibre_dvd_eq_card_cell` `≈ vol(Ds)/|det ((m·)∘T')|·t^d`, and the det ratio
`abs_det_smulTrans_mul` gives `vol/|det ((m·)∘T')| = (vol/|det ((m·)∘T)|)/N(𝔟)`; if not, every
`𝔟J`-point is a `J`-point of the wrong residue, so the count is `0 = 0/N(𝔟)`. -/
private theorem exists_card_fibre_dvd_residue_sub_mul_rpow_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟 : Ideal (𝓞 K))).Coprime m)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hT' : T' '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))) : Set (index K → ℝ)))
    (hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {a : idealSet K (𝔟 * J) //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K (𝔟 * J) a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = k} : ℝ)
          - ((if (∃ a : idealSet K J,
              (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
                (a : mixedSpace K).1 w < 0) = s) ∧
              ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
                (a : mixedSpace K))) i) : ZMod m)) = k) ∧
              ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
            then MeasureTheory.volume.real
              ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
                {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
                : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
            else 0) / (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ)) * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1 : ℕ) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  set Os : Set (index K → ℝ) :=
    {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hcard : Fintype.card (index K) = d := by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
  obtain ⟨cellC', hcell'⟩ := exists_card_cell_sub_mul_rpow_le_explicit T' m hm
    (Φ '' (normLeOne K)) (Φ.lipschitz.isBounded_image (isBounded_normLeOne K))
    ((Φ.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr (measurableSet_normLeOne K))
    hcov (Sum.inl : {w : InfinitePlace K // IsReal w} → index K) s
  have hdetratio : MeasureTheory.volume.real (Φ '' (normLeOne K) ∩ Os)
        / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T'
          : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      = MeasureTheory.volume.real (Φ '' (normLeOne K) ∩ Os)
          / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
            : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| / NB := by
    rw [abs_det_smulTrans_mul m hm J 𝔟 T T' hT hT', ← hNBdef, div_div, mul_comm (NB : ℝ), ← div_div]
  refine ⟨|cellC'|, fun t ht ↦ ?_⟩
  by_cases hQ : ∃ a : idealSet K J,
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))
  · obtain ⟨a₀, horth₀, hcos₀, hres₀⟩ := hQ
    rw [if_pos ⟨a₀, horth₀, hcos₀, hres₀⟩]
    have hdrop : Nat.card {a : idealSet K (𝔟 * J) //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
          ((intNorm (idealSetEquiv K (𝔟 * J) a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k}
        = Nat.card {a : idealSet K (𝔟 * J) //
          mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      constructor
      · rintro ⟨⟨hn, _⟩, ho, hc⟩; exact ⟨hn, ho, hc⟩
      · rintro ⟨hn, ho, hc⟩
        refine ⟨⟨hn, ?_⟩, ho, hc⟩
        have haJ : (a : mixedSpace K) ∈ idealSet K J :=
          ⟨a.2.1, idealLattice_mul_le J 𝔟 a.2.2⟩
        have hkey := residue_fibre_const_aux m b J T hT s k ⟨(a : mixedSpace K), haJ⟩ a₀ ho hc
          horth₀ hcos₀
        exact hkey.mpr hres₀
    obtain ⟨ξ', hξ'⟩ := exists_card_fibre_dvd_eq_card_cell m hm J 𝔟 hcop T T' hT hT' s k ht
    rw [hdrop, hξ']
    have hcell'' := hcell' ξ' t ht
    rw [smul_chart_lattice_eq T' m hm, ← hOs, hdetratio, hcard] at hcell''
    exact hcell''.trans (by gcongr; exact le_abs_self _)
  · rw [if_neg hQ, zero_div, zero_mul, sub_zero]
    have : IsEmpty {a : idealSet K (𝔟 * J) //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
          ((intNorm (idealSetEquiv K (𝔟 * J) a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} := by
      refine ⟨fun a ↦ hQ ⟨⟨(a.1 : mixedSpace K), a.1.2.1, idealLattice_mul_le J 𝔟 a.1.2.2⟩,
        a.2.2.1, a.2.2.2, ?_⟩⟩
      exact a.2.1.2
    rw [Nat.card_of_isEmpty, Nat.cast_zero, abs_zero]
    positivity

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **(STAGE B, summed) The `J`- and `𝔟J`-cone residue counts share a leading constant up to
`N(𝔟)`.** For `gcd(N(𝔟), m) = 1`, there is a common `κ = ∑_cells L_J` with both the `J`-cone count
`≈ κ·S` and the `𝔟J`-cone count `≈ (κ/N(𝔟))·S` (same `O(S^{1-1/d})` rate). The two per-cell
estimates (`exists_card_residue_fibre_sub_mul_rpow_le_explicit`,
`exists_card_fibre_dvd_residue_sub_mul_rpow_le`) carry the explicit per-cell constants `L_J(p)` and
`L_J(p)/N(𝔟)`; summing over the `(orthant, coset)` partition
(`card_idealSet_residue_eq_sum_cell`) at `tN = S^{1/d}` gives the result. -/
private theorem exists_card_idealSet_residue_real_le_dvd {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟 : Ideal (𝓞 K))).Coprime m) :
    ∃ κ C' : ℝ,
      (∀ S : ℝ, 1 ≤ S →
        |(Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} : ℝ) - κ * S|
          ≤ C' * S ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) ∧
      (∀ S : ℝ, 1 ≤ S →
        |(Nat.card {a : idealSet K (𝔟 * J) // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K (𝔟 * J) a).val : ZMod m) = (b : ZMod m))} : ℝ)
            - (κ / (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ)) * S|
          ≤ C' * S ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) := by
  classical
  set d := Module.finrank ℚ K with hd
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  obtain ⟨T, hT⟩ := exists_latticeEquiv_image_idealLattice J
  obtain ⟨T', hT'⟩ := exists_latticeEquiv_image_idealLattice (𝔟 * J)
  obtain ⟨mc, M, φ, hφ, hcovraw⟩ := normLeOne_frontier_lipschitz_cover_index K
  have hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
      (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 :=
    ⟨mc, M, φ, hφ, hcovraw⟩
  choose CJ hCJ using fun p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    exists_card_residue_fibre_sub_mul_rpow_le_explicit m hm b J T hT hcov p.1 p.2
  choose CB hCB using fun p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    exists_card_fibre_dvd_residue_sub_mul_rpow_le m hm b J 𝔟 hcop T T' hT hT' hcov p.1 p.2
  set L : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) → ℝ :=
    fun p ↦ if (∃ a : idealSet K J,
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = p.1) ∧
        ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a : mixedSpace K))) i) : ZMod m)) = p.2) ∧
        ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
      then MeasureTheory.volume.real ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y : index K → ℝ | (∀ w ∈ p.1, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ p.1, 0 ≤ y (Sum.inl w))})
        / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
          : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      else 0 with hL
  refine ⟨∑ p, L p, ∑ p, (|CJ p| + |CB p|), ?_, ?_⟩
  · intro S hS
    refine card_residue_sum_bound_aux m b J T S hS L (fun p ↦ |CJ p| + |CB p|)
      (fun p tN htN ↦ ?_)
    refine le_trans (hCJ p tN htN) ?_
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro S hS
    rw [show (∑ p, L p) / (NB : ℝ) = ∑ p, (L p / (NB : ℝ)) by rw [Finset.sum_div]]
    refine card_residue_sum_bound_aux m b (𝔟 * J) T S hS (fun p ↦ L p / (NB : ℝ))
      (fun p ↦ |CJ p| + |CB p|) (fun p tN htN ↦ ?_)
    refine le_trans (hCB p tN htN) ?_
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

open Ideal _root_.Submodule in
/-- **(STAGE C) Principalization of the `𝔟`-divisible count.** With `ClassGroup.mk0 J = D⁻¹`, the
`𝔟`-divisible class-`D` count at `N` equals the count of `𝔟J`-divisible principal ideals of norm
`≤ N·N(J)` and residue `y·N(J) (mod c·N(J))`. The bijection is `I ↦ J·I` (`Equiv.dvd J`,
`principalize_iff`); the divisibility `𝔟 ∣ I ↔ 𝔟J ∣ J·I` is pure cancellation
(`mul_dvd_mul_iff_left`). -/
private theorem card_principalize_dvd {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c]
    (𝔟 : (Ideal (𝓞 K))⁰) (y : ZMod c) (N : ℕ) (D : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = D⁻¹) (hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K))) :
    cardNormLeResidueClassDvd c 𝔟 y D N
    = Nat.card {I : (Ideal (𝓞 K))⁰ // (𝔟 * J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
        (IsPrincipal (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
          ((y.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))))} := by
  classical
  rw [cardNormLeResidueClassDvd]
  have hdvd : ∀ I : (Ideal (𝓞 K))⁰, ((𝔟 * J : Ideal (𝓞 K)) ∣ (J * I : Ideal (𝓞 K)))
      ↔ ((𝔟 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))) := by
    intro I
    rw [mul_comm (𝔟 : Ideal (𝓞 K)) (J : Ideal (𝓞 K)),
      mul_dvd_mul_iff_left (nonZeroDivisors.coe_ne_zero J)]
  refine Nat.card_congr
    (((Equiv.dvd J).subtypeEquiv (fun I ↦ ?_)).trans
      (Equiv.subtypeSubtypeEquivSubtype (p := fun a : (Ideal (𝓞 K))⁰ ↦ J ∣ a)
        (q := fun I' : (Ideal (𝓞 K))⁰ ↦ (𝔟 * J : Ideal (𝓞 K)) ∣ (I' : Ideal (𝓞 K)) ∧
          IsPrincipal (I' : Ideal (𝓞 K)) ∧
          Ideal.absNorm (I' : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
          ((Ideal.absNorm (I' : Ideal (𝓞 K)) : ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
            ((y.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
              ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))))
        (fun {a} hq ↦ by
          rw [nonZeroDivisors_dvd_iff_dvd_coe]
          exact dvd_trans (Dvd.intro_left _ rfl) hq.1)))
  simp only [Equiv.dvd_apply, Submonoid.coe_mul]
  rw [show ((𝔟 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
      ((Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = y) ∧ ClassGroup.mk0 I = D))
      ↔ (((Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = y) ∧ ClassGroup.mk0 I = D) ∧
        (𝔟 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))) by tauto,
    principalize_iff c y N D J I hJ hNJ]
  rw [show ((𝔟 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))) ↔
      ((𝔟 * J : Ideal (𝓞 K)) ∣ ((J : Ideal (𝓞 K)) * (I : Ideal (𝓞 K)))) from (hdvd I).symm]
  tauto

open Ideal NumberField NumberField.Units in
/-- **From a cone estimate + torsion bridge to the count density.** If an integer count `cnt N`
satisfies `cnt N · w = coneR(N·NJ)` (`w = torsionOrder K`, the bridge) and the real cone count obeys
`|coneR S - κ₀·S| ≤ C'·S^{1-1/d}`, then `cnt N / N → κ₀·NJ/w`. -/
private theorem tendsto_count_div_of_cone_bridge {K : Type*} [Field K] [NumberField K]
    (NJ : ℕ) (hNJ : 0 < NJ) (κ₀ C' : ℝ) (cnt : ℕ → ℕ) (coneR : ℝ → ℝ)
    (hbridge : ∀ N : ℕ, (cnt N : ℝ) * (torsionOrder K : ℝ) = coneR ((N * NJ : ℕ) : ℝ))
    (hcone : ∀ S : ℝ, 1 ≤ S → |coneR S - κ₀ * S| ≤ C' * S ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) :
    Filter.Tendsto (fun N : ℕ ↦ (cnt N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ₀ * (NJ : ℝ) / (torsionOrder K : ℝ))) := by
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  have htors : (0 : ℝ) < torsionOrder K := by
    exact_mod_cast (torsionOrder K).pos_of_ne_zero (torsionOrder_ne_zero K)
  refine tendsto_div_atTop_of_sub_mul_rpow_le (C' := |C'| * (NJ : ℝ) / (torsionOrder K : ℝ))
    (d := d) hdpos (fun N hN ↦ ?_)
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNJN : (1 : ℝ) ≤ ((N * NJ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact one_le_mul_of_one_le_of_one_le hNR (by exact_mod_cast hNJ)
  have hkey := hcone ((N * NJ : ℕ) : ℝ) hNJN
  rw [← hbridge N, Nat.cast_mul] at hkey
  rw [show (cnt N : ℝ) - κ₀ * (NJ : ℝ) / (torsionOrder K : ℝ) * N
      = ((cnt N : ℝ) * (torsionOrder K : ℝ) - κ₀ * ((N : ℝ) * (NJ : ℝ))) / (torsionOrder K : ℝ) by
    field_simp]
  rw [abs_div, abs_of_pos htors, div_le_iff₀ htors]
  refine hkey.trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have hNJpow : (NJ : ℝ) ^ (1 - (d : ℝ)⁻¹) ≤ (NJ : ℝ) :=
    calc (NJ : ℝ) ^ (1 - (d : ℝ)⁻¹) ≤ (NJ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNJ)
            (by simp only [tsub_le_iff_right, le_add_iff_nonneg_right]; positivity)
      _ = (NJ : ℝ) := Real.rpow_one _
  have hgoalRHS : |C'| * (NJ : ℝ) / (torsionOrder K : ℝ) * (N : ℝ) ^ (1 - (d : ℝ)⁻¹) *
      (torsionOrder K : ℝ) = |C'| * ((N : ℝ) ^ (1 - (d : ℝ)⁻¹) * (NJ : ℝ)) := by
    field_simp
  rw [hgoalRHS]
  rw [mul_comm ((N : ℝ) ^ (1 - (d : ℝ)⁻¹)) ((NJ : ℝ) ^ (1 - (d : ℝ)⁻¹)),
    mul_comm ((N : ℝ) ^ (1 - (d : ℝ)⁻¹)) (NJ : ℝ), ← mul_assoc, ← mul_assoc]
  gcongr
  exact le_abs_self _

open Ideal NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone in
/-- The cone-count bridge with a natural-number norm bound: the
`card_isPrincipal_dvd_norm_le_residue` torsion bridge specialised to the bound `N(I) ≤ (M : ℝ)`
coming from a `ℕ`-bound `M`. -/
private theorem card_isPrincipal_dvd_norm_le_residue_natBound {K : Type*} [Field K] [NumberField K]
    (I₀ : (Ideal (𝓞 K))⁰) (m b M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (I₀ : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} * torsionOrder K =
      Nat.card {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ (M : ℝ) ∧
        ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))} := by
  rw [← card_isPrincipal_dvd_norm_le_residue I₀ m b (M : ℝ)]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by rw [Nat.cast_le])

open Ideal NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone in
/-- **The dvd-density is the full density divided by `N(𝔟)` (Lang VI §3 Thm 3; GRS Thm 1).**
For a realizer `𝔟` with `N(𝔟) (mod c)` a unit, the `𝔟`-divisible class-`D` norm-residue count has
density `κfull/N(𝔟)`, where `κfull` is the full class-`D` residue-`y` density. Proved the geometric
(covolume / CRT-equidistribution) way: principalize both counts at a coprime representative `J` of
`D⁻¹` and read off the index-`N(𝔟)` sublattice scaling from the shared cone estimate
`exists_card_idealSet_residue_real_le_dvd`. -/
private theorem cardNormLeResidueClassDvd_div_density {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (y : ZMod c) (D : ClassGroup (𝓞 K)) {κfull : ℝ}
    (hκfull : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κfull)) :
    Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κfull / (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ))) := by
  classical
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  obtain ⟨J, hJ, hJcop⟩ := exists_mk0_eq_absNorm_coprime D⁻¹ NB hNB
  set NJ : ℕ := Ideal.absNorm (J : Ideal (𝓞 K)) with hNJdef
  have hNJ : 0 < NJ := absNorm_pos_of_nonZeroDivisors J
  have hNBc : NB.Coprime c := by rw [hNBdef, ZMod.isUnit_iff_coprime] at hu; exact hu
  have hcop : NB.Coprime (c * NJ) := Nat.Coprime.mul_right hNBc (hNJdef ▸ hJcop.symm)
  haveI : NeZero (c * NJ) := ⟨Nat.mul_ne_zero (NeZero.ne c) hNJ.ne'⟩
  have hm : ((c * NJ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (c * NJ))
  obtain ⟨κ, C', hJcone, h𝔟Jcone⟩ :=
    exists_card_idealSet_residue_real_le_dvd (c * NJ) hm (y.val * NJ) J 𝔟 hcop
  set coneJ : ℝ → ℝ := fun S ↦ (Nat.card {a : idealSet K J //
    mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod (c * NJ))
        = ((y.val * NJ : ℕ) : ZMod (c * NJ)))} : ℝ)
    with hconeJ
  set cone𝔟J : ℝ → ℝ := fun S ↦ (Nat.card {a : idealSet K (𝔟 * J) //
    mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K (𝔟 * J) a).val : ZMod (c * NJ))
        = ((y.val * NJ : ℕ) : ZMod (c * NJ)))} : ℝ) with hcone𝔟J
  have hbridgeJ : ∀ N : ℕ, (cardNormLeResidueClass c y D N : ℝ) * (torsionOrder K : ℝ)
      = coneJ ((N * NJ : ℕ) : ℝ) := fun N ↦ by
    rw [hconeJ, ← Nat.cast_mul, cardNormLeResidueClass, card_principalize c y N D J hJ hNJ,
      card_isPrincipal_dvd_norm_le_residue_natBound J (c * NJ) (y.val * NJ) (N * NJ)]
  have hbridge𝔟J : ∀ N : ℕ,
      (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) * (torsionOrder K : ℝ)
      = cone𝔟J ((N * NJ : ℕ) : ℝ) := fun N ↦ by
    rw [hcone𝔟J, ← Nat.cast_mul, card_principalize_dvd c 𝔟 y N D J hJ hNJ, ← Submonoid.coe_mul,
      card_isPrincipal_dvd_norm_le_residue_natBound (𝔟 * J) (c * NJ) (y.val * NJ) (N * NJ)]
  have hJdens : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ * (NJ : ℝ) / (torsionOrder K : ℝ))) :=
    tendsto_count_div_of_cone_bridge NJ hNJ κ C' (cardNormLeResidueClass c y D) coneJ hbridgeJ
      (fun S hS ↦ by rw [hconeJ]; exact hJcone S hS)
  have hκfull_eq : κfull = κ * (NJ : ℝ) / (torsionOrder K : ℝ) :=
    tendsto_nhds_unique hκfull hJdens
  have h𝔟Jdens : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ / (NB : ℝ) * (NJ : ℝ) / (torsionOrder K : ℝ))) :=
    tendsto_count_div_of_cone_bridge NJ hNJ (κ / (NB : ℝ)) C' (cardNormLeResidueClassDvd c 𝔟 y D)
      cone𝔟J hbridge𝔟J (fun S hS ↦ by rw [hcone𝔟J]; exact h𝔟Jcone S hS)
  rw [show κfull / (NB : ℝ) = κ / (NB : ℝ) * (NJ : ℝ) / (torsionOrder K : ℝ) by
    rw [hκfull_eq]; ring]
  exact h𝔟Jdens

open Ideal in
/-- **Route-A count identity, floor form.** With `xC·N(𝔟) = y` and `CC·[𝔟] = D`, the `𝔟`-divisible
class-`D` residue-`y` count at bound `N` equals the class-`CC` residue-`xC` count at bound
`⌊N/N(𝔟)⌋` (combine `cardNormLeResidueClassDvd_floor_collapse` with
`cardNormLeResidueClass_eq_dvd`). -/
private theorem cardNormLeResidueClassDvd_eq_div {K : Type*} [Field K] [NumberField K] (c : ℕ)
    [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰) (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    {xC y : ZMod c} {CC D : ClassGroup (𝓞 K)}
    (hxmul : xC * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c) = y)
    (hCmul : CC * ClassGroup.mk0 𝔟 = D) (N : ℕ) :
    cardNormLeResidueClassDvd c 𝔟 y D N
      = cardNormLeResidueClass c xC CC (N / Ideal.absNorm (𝔟 : Ideal (𝓞 K))) := by
  rw [cardNormLeResidueClassDvd_floor_collapse c 𝔟 y D N,
    cardNormLeResidueClass_eq_dvd c 𝔟 hu xC CC (N / Ideal.absNorm (𝔟 : Ideal (𝓞 K))),
    hxmul, hCmul, mul_comm]

open Ideal in
/-- **Route A as a density (elementary, exact).** The `𝔟`-divisible class-`D` residue-`y` count has
density `κ_{CC,xC}/N(𝔟)`, where `CC = D·[𝔟]⁻¹`, `xC = y·u⁻¹` (`u = N(𝔟) mod c` the unit), and
`κ_{CC,xC}` is the full class-`CC` residue-`xC` density. Via the norm-multiplying bijection
`cardNormLeResidueClass_eq_dvd` and the floor collapse
`cardNormLeResidueClassDvd_floor_collapse`. -/
private theorem cardNormLeResidueClassDvd_div_density_routeA {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (y : ZMod c) (D : ClassGroup (𝓞 K)) {κCC : ℝ}
    (hκCC : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c
        (y * (↑hu.unit⁻¹ : ZMod c)) (D * (ClassGroup.mk0 𝔟)⁻¹) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κCC)) :
    Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κCC / (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ))) := by
  classical
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u : ZMod c) = (NB : ZMod c) := hu.unit_spec
  set xC : ZMod c := y * (↑u⁻¹ : ZMod c) with hxC
  set CC : ClassGroup (𝓞 K) := D * (ClassGroup.mk0 𝔟)⁻¹ with hCC
  have hxmul : xC * (NB : ZMod c) = y := by
    rw [hxC, ← hu_spec, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hCmul : CC * ClassGroup.mk0 𝔟 = D := by rw [hCC, inv_mul_cancel_right]
  have hcount : ∀ N : ℕ, cardNormLeResidueClassDvd c 𝔟 y D N
      = cardNormLeResidueClass c xC CC (N / NB) :=
    fun N ↦ cardNormLeResidueClassDvd_eq_div c 𝔟 hu hxmul hCmul N
  refine Filter.Tendsto.congr (fun N ↦ by rw [hcount N]) ?_
  have hgN : Filter.Tendsto (fun N : ℕ ↦ (N / NB : ℕ)) Filter.atTop Filter.atTop :=
    Nat.tendsto_div_const_atTop hNB.ne'
  have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N / NB : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (NB : ℝ))) := by
    have hsub : Filter.Tendsto (fun N : ℕ ↦ ((N % NB : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity)
        (Filter.Eventually.of_forall fun N ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (NB : ℝ))
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · simp [hN0]
      · have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        rw [div_le_div_iff_of_pos_right hNposR]
        exact_mod_cast (Nat.mod_lt N hNB).le
    have hkey : ∀ N : ℕ, 1 ≤ N → ((N / NB : ℕ) : ℝ) / (N : ℝ)
        = (1 - ((N % NB : ℕ) : ℝ) / (N : ℝ)) / (NB : ℝ) := by
      intro N hN
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hdm : ((N / NB : ℕ) : ℝ) * (NB : ℝ) + ((N % NB : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.div_add_mod' N NB
      field_simp
      nlinarith [hdm]
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 - ((N % NB : ℕ) : ℝ) / (N : ℝ)) / (NB : ℝ))
        Filter.atTop (nhds ((1 - 0) / (NB : ℝ))) :=
      (tendsto_const_nhds.sub hsub).div_const (NB : ℝ)
    refine (hlim.congr' ?_).mono_right (by rw [sub_zero])
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN using (hkey N hN).symm
  have hcomp : Filter.Tendsto
      (fun N : ℕ ↦ (cardNormLeResidueClass c xC CC (N / NB) : ℝ) / ((N / NB : ℕ) : ℝ))
      Filter.atTop (nhds κCC) := hκCC.comp hgN
  have hprod := hcomp.mul hratio
  rw [show κCC * (1 / (NB : ℝ)) = κCC / (NB : ℝ) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (NB + 1)] with N hN
  have hgpos : 0 < N / NB := Nat.div_pos (le_trans (by lia) hN) hNB
  have hgR : ((N / NB : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  field_simp

open Ideal in
/-- **The geometry-of-numbers density transfer (Lang, *Algebraic Number Theory* GTM 110, Ch. VI §3,
Thm 3; Gun–Ramaré–Sivaraman, JNT 243 (2023), Thm 1).** The per-class norm-residue *density* is
invariant under multiplying the class by `[𝔟]` and the residue by `N(𝔟)` (for `N(𝔟)` a unit mod
`c`): `lim #{[I]=C, N(I)≤M, N(I)≡x}/M = lim #{[I]=C·[𝔟], N(I)≤M, N(I)≡x·N(𝔟)}/M`. Proved by pinning
the common `𝔟`-divisible density two ways — geometrically (`cardNormLeResidueClassDvd_div_density`,
the covolume / CRT-equidistribution route) and via the Route-A bijection
(`cardNormLeResidueClassDvd_div_density_routeA`) — whose `N(𝔟)` factors cancel. -/
private theorem tendsto_cardNormLeResidueClass_div_transfer {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (x : ZMod c) (C : ClassGroup (𝓞 K)) {κ : ℝ}
    (hκ : Filter.Tendsto (fun M : ℕ ↦ (cardNormLeResidueClass c x C M : ℝ) / (M : ℝ))
      Filter.atTop (nhds κ)) :
    Filter.Tendsto (fun M : ℕ ↦ (cardNormLeResidueClass c
        (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) (C * ClassGroup.mk0 𝔟) M : ℝ) / (M : ℝ))
      Filter.atTop (nhds κ) := by
  classical
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set y : ZMod c := x * (NB : ZMod c) with hy
  set D : ClassGroup (𝓞 K) := C * ClassGroup.mk0 𝔟 with hD
  obtain ⟨κ', hκ'⟩ := exists_tendsto_cardNormLeResidueClass_div (K := K) c y D
  suffices heq : κ' = κ by rwa [heq] at hκ'
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u : ZMod c) = (NB : ZMod c) := hu.unit_spec
  have hxC : y * (↑u⁻¹ : ZMod c) = x := by
    rw [hy, ← hu_spec, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hCC : D * (ClassGroup.mk0 𝔟)⁻¹ = C := by rw [hD, mul_inv_cancel_right]
  have hL2 : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ' / (NB : ℝ))) :=
    cardNormLeResidueClassDvd_div_density c 𝔟 hu y D hκ'
  have hL3 : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ / (NB : ℝ))) := by
    refine cardNormLeResidueClassDvd_div_density_routeA c 𝔟 hu y D (κCC := κ) ?_
    rwa [hxC, hCC]
  have hdiv : κ' / (NB : ℝ) = κ / (NB : ℝ) := tendsto_nhds_unique hL2 hL3
  exact (div_left_inj' hNB0).mp hdiv

/-- Floor-division transfer of an `O(N^{1-1/d})` effective bound: if `f` satisfies
`|f M - κ·M| ≤ C₀·M^{1-1/d}` for `M ≥ 1` and `f 0 = 0`, then `N ↦ f (N / NB)` satisfies the same
shape with leading constant `κ/NB`. The new error constant is `|C₀| + |κ|`. -/
private theorem exists_sub_mul_rpow_le_of_div {f : ℕ → ℝ} {κ C₀ : ℝ} {d NB : ℕ}
    (hdpos : 0 < d) (hNB : 0 < NB) (hf0 : f 0 = 0)
    (hbound : ∀ M : ℕ, 1 ≤ M → |f M - κ * M| ≤ C₀ * (M : ℝ) ^ (1 - (d : ℝ)⁻¹)) :
    ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |f (N / NB) - κ / (NB : ℝ) * N| ≤ C' * (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := by
  have hexp : (0 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by exact_mod_cast hdpos)]; exact_mod_cast hdpos
    linarith
  refine ⟨|C₀| + |κ|, fun N hN ↦ ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1exp : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := Real.one_le_rpow hNR hexp
  set M : ℕ := N / NB with hMdef
  rw [show f M - κ / (NB : ℝ) * N = (f M - κ * M) + (κ * M - κ / (NB : ℝ) * N) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  gcongr ?_ + ?_
  · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0, hf0, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
    · calc |f M - κ * M| ≤ C₀ * (M : ℝ) ^ (1 - (d : ℝ)⁻¹) := hbound M hMpos
        _ ≤ |C₀| * (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := by
            refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self N NB) hexp
  · have hMlt : (N : ℝ) / (NB : ℝ) - (M : ℝ) < 1 := by
      have hlt : N < (M + 1) * NB := by
        have hmod : N = NB * M + N % NB := by rw [hMdef]; exact (Nat.div_add_mod N NB).symm
        nlinarith [hmod, Nat.mod_lt N hNB]
      have hltR : (N : ℝ) < ((M : ℝ) + 1) * NB := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      nlinarith [hltR]
    have hMle : (M : ℝ) ≤ (N : ℝ) / (NB : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self N NB
    have hnn : (0 : ℝ) ≤ (N : ℝ) / NB - M := by linarith
    have heq : |κ * (M : ℝ) - κ / (NB : ℝ) * N| = |κ| * ((N : ℝ) / NB - M) := by
      rw [show κ * (M : ℝ) - κ / (NB : ℝ) * N = -(κ * ((N : ℝ) / NB - M)) by field_simp; ring,
        abs_neg, abs_mul, abs_of_nonneg hnn]
    rw [heq]
    calc |κ| * ((N : ℝ) / NB - M) ≤ |κ| * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ |κ| * (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hN1exp (abs_nonneg _)

open Ideal in
/-- **Effective form of the `𝔟`-divisible count (Lang, *Algebraic Number Theory* GTM 110, Ch. VI
§3, Thm 3; Gun–Ramaré–Sivaraman, JNT 243 (2023), Thm 1).** For a realizer `𝔟` with `N(𝔟) (mod c)` a
unit, the `𝔟`-divisible class-`D` norm-residue count obeys the effective estimate with leading
constant `κfull/N(𝔟)`, where `κfull` is the full class-`D` residue-`y` density (hypothesis
`hκfull`): `|#{𝔟 ∣ J, [J]=D, N(J) ≤ N, N(J) ≡ y} − (κfull/N(𝔟))·N| ≤ C·N^{1−1/d}`. The Route-A
count identity (`cardNormLeResidueClass_eq_dvd`, `cardNormLeResidueClassDvd_floor_collapse`) reduces
to the per-class estimate `exists_card_norm_le_residue_class_eq_sub_mul_rpow_le`, with the leading
constant pinned by `tendsto_cardNormLeResidueClass_div_transfer`. -/
private theorem cardNormLeResidueClassDvd_sub_mul_rpow_le {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (y : ZMod c) (D : ClassGroup (𝓞 K)) {κfull : ℝ}
    (hκfull : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κfull)) :
    ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) -
          (κfull / (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ)) * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u : ZMod c) = (NB : ZMod c) := hu.unit_spec
  set xC : ZMod c := y * (↑u⁻¹ : ZMod c) with hxC
  set CC : ClassGroup (𝓞 K) := D * (ClassGroup.mk0 𝔟)⁻¹ with hCC
  have hxmul : xC * (NB : ZMod c) = y := by
    rw [hxC, ← hu_spec, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hCmul : CC * ClassGroup.mk0 𝔟 = D := by
    rw [hCC, inv_mul_cancel_right]
  obtain ⟨κC, C₀, hbound⟩ :=
    exists_card_norm_le_residue_class_eq_sub_mul_rpow_le (K := K) c xC CC
  have hκC : Filter.Tendsto (fun M : ℕ ↦ (cardNormLeResidueClass c xC CC M : ℝ) / (M : ℝ))
      Filter.atTop (nhds κC) :=
    tendsto_div_atTop_of_sub_mul_rpow_le (C' := C₀) (d := d) hdpos
      (fun N hN ↦ by simpa only [cardNormLeResidueClass] using hbound N hN)
  have hκCfull : κC = κfull := by
    refine tendsto_nhds_unique ?_ hκfull
    have := tendsto_cardNormLeResidueClass_div_transfer c 𝔟 hu xC CC hκC
    rw [hxmul, hCmul] at this
    exact this
  subst hκCfull
  refine (exists_sub_mul_rpow_le_of_div hdpos hNB
    (f := fun M ↦ (cardNormLeResidueClass c xC CC M : ℝ)) ?_
    (fun M hM ↦ by simpa only [cardNormLeResidueClass] using hbound M hM)).imp
    fun C' hC' N hN ↦ by
      rw [cardNormLeResidueClassDvd_eq_div c 𝔟 hu hxmul hCmul N]; exact hC' N hN
  simp only [cardNormLeResidueClass, Nat.cast_eq_zero, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨I, hI, _⟩ ↦ nonZeroDivisors.coe_ne_zero I
    (absNorm_eq_zero_iff.mp (Nat.le_zero.mp hI.1))⟩

open Ideal in
/-- **Per-class realizer transfer (the geometric heart, Lang VI §3 Thm 3).** For a fixed nonzero
ideal `𝔟` whose norm residue `N(𝔟) (mod c)` is a unit, the per-class norm-residue density
transfers along multiplication by `[𝔟]`:
`κ_{C,x} = κ_{C·[𝔟], x·N(𝔟)}` (both densities limits of `count/N`).
 Combine the norm-multiplying
bijection `cardNormLeResidueClass_eq_dvd` (Route A) with the limit form of the effective kernel
`cardNormLeResidueClassDvd_sub_mul_rpow_le` (Route B); the `N(𝔟)` factors cancel. -/
private theorem cardNormLeResidueClass_density_transfer {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (x : ZMod c) (C : ClassGroup (𝓞 K)) {κ κ' : ℝ}
    (hκ : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c x C N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ))
    (hκ' : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClass c
        (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) (C * ClassGroup.mk0 𝔟) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  set NB : ℕ := Ideal.absNorm (𝔟 : Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set y : ZMod c := x * (NB : ZMod c) with hy
  set D : ClassGroup (𝓞 K) := C * ClassGroup.mk0 𝔟 with hD
  have hκd : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (κ' / (NB : ℝ))) :=
    (cardNormLeResidueClassDvd_sub_mul_rpow_le c 𝔟 hu y D hκ').elim fun _ hC' ↦
      tendsto_div_atTop_of_sub_mul_rpow_le Module.finrank_pos hC'
  have hAlim : Filter.Tendsto
      (fun M : ℕ ↦ (cardNormLeResidueClass c x C M : ℝ) / (M : ℝ))
      Filter.atTop (nhds ((NB : ℝ) * (κ' / (NB : ℝ)))) := by
    have hcomp : Filter.Tendsto (fun M : ℕ ↦ M * NB) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_right M hNB) Filter.tendsto_id
    have hd2 : Filter.Tendsto
        (fun M : ℕ ↦ (cardNormLeResidueClassDvd c 𝔟 y D (M * NB) : ℝ) / ((M * NB : ℕ) : ℝ))
        Filter.atTop (nhds (κ' / (NB : ℝ))) := hκd.comp hcomp
    refine (hd2.const_mul (NB : ℝ)).congr fun M ↦ ?_
    rw [cardNormLeResidueClass_eq_dvd c 𝔟 hu x C M, ← hy, ← hD]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · simp [hM0]
    · have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      rw [Nat.cast_mul]
      field_simp
      ring
  rw [tendsto_nhds_unique hκ hAlim, mul_div_cancel₀ _ hNB0]

open Ideal in
/-- **Global realizer transfer.** Summing the per-class transfer over the class group (reindexing
by `Equiv.mulRight [𝔟]`): for a realizer `𝔟` with `N(𝔟) (mod c)` a unit, `κ_x = κ_{x·N(𝔟)}`, the
densities of `cardNormLeResidue` at residues `x` and `x·N(𝔟)`. -/
private theorem cardNormLeResidue_density_transfer {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)))
    (x : ZMod c) {κ κ' : ℝ}
    (hκ : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c x N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ))
    (hκ' : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c
        (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  choose κf hκf using fun C ↦ exists_tendsto_cardNormLeResidueClass_div (K := K) c x C
  choose κf' hκf' using fun C ↦
    exists_tendsto_cardNormLeResidueClass_div (K := K) c
      (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) C
  have hsplit : κ = ∑ C : ClassGroup (𝓞 K), κf C :=
    tendsto_cardNormLeResidue_div_eq_sum_class c x hκ κf hκf
  have hsplit' : κ' = ∑ C : ClassGroup (𝓞 K), κf' C :=
    tendsto_cardNormLeResidue_div_eq_sum_class c
      (x * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) hκ' κf' hκf'
  have htrans : ∀ C : ClassGroup (𝓞 K), κf C = κf' (C * ClassGroup.mk0 𝔟) := fun C ↦
    cardNormLeResidueClass_density_transfer c 𝔟 hu x C (hκf C) (hκf' (C * ClassGroup.mk0 𝔟))
  rw [hsplit, hsplit', Finset.sum_congr rfl fun C _ ↦ htrans C]
  exact Equiv.sum_comp (Equiv.mulRight (ClassGroup.mk0 𝔟)) κf'

open scoped Classical in
/-- **κ-constancy over the realized-residue subgroup (Lang VI §3 Thm 3; GRS Thm 1).** If `a, a'`
lie in a subgroup `S ≤ (ℤ/c)ˣ` *all of whose elements are realized as ideal-norm residues* (`hS`),
then the per-residue ideal densities of `a` and `a'` coincide: `κ = κ'`. Both densities transfer
from the residue-`1` density via `cardNormLeResidue_density_transfer` along the realizers of `a`
and `a'`. -/
private theorem cardNormLeResidue_density_const_of_realized
    {K : Type*} [Field K] [NumberField K] {c : ℕ} [NeZero c] {S : Subgroup (ZMod c)ˣ}
    (hS : ∀ a ∈ S, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) = (a : ZMod c))
    {a a' : (ZMod c)ˣ} (ha : a ∈ S) (ha' : a' ∈ S) {κ κ' : ℝ}
    (hκ : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c (a : ZMod c) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ))
    (hκ' : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c (a' : ZMod c) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  obtain ⟨𝔟, h𝔟⟩ := hS a ha
  obtain ⟨𝔟', h𝔟'⟩ := hS a' ha'
  have hu : IsUnit ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) := h𝔟 ▸ a.isUnit
  have hu' : IsUnit ((Ideal.absNorm (𝔟' : Ideal (𝓞 K)) : ZMod c)) := h𝔟' ▸ a'.isUnit
  obtain ⟨κ₁, hκ₁⟩ := exists_tendsto_cardNormLeResidue_div K c (1 : ZMod c)
  have hone_eq : (1 : ZMod c) * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c) := by
    rw [one_mul, h𝔟]
  have hone_eq' : (1 : ZMod c) * (Ideal.absNorm (𝔟' : Ideal (𝓞 K)) : ZMod c) = (a' : ZMod c) := by
    rw [one_mul, h𝔟']
  have hκ_a : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c
      ((1 : ZMod c) * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ) := by rwa [hone_eq]
  have hκ_a' : Filter.Tendsto (fun N : ℕ ↦ (cardNormLeResidue K c
      ((1 : ZMod c) * (Ideal.absNorm (𝔟' : Ideal (𝓞 K)) : ZMod c)) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds κ') := by rwa [hone_eq']
  have h1 : κ₁ = κ := cardNormLeResidue_density_transfer c 𝔟 hu (1 : ZMod c) hκ₁ hκ_a
  have h2 : κ₁ = κ' := cardNormLeResidue_density_transfer c 𝔟' hu' (1 : ZMod c) hκ₁ hκ_a'
  rw [← h1, h2]

open scoped Classical in
/-- **Fourier decay from realized residues (the `hF` producer).** Let `S ≤ (ℤ/c)ˣ` be a subgroup
all of whose elements are realized as ideal-norm residues (`hS`). Then for every **nontrivial**
character `χ` of `S`, the `χ`-twisted norm-residue count average over `S` tends to `0`:

`(∑_{s ∈ S} χ(s)·#{N(I) ≤ N, N(I) ≡ s}) / N → 0`.

This is exactly the Fourier-decay hypothesis `hF` consumed by
`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform` (and by
`cardNormLeResidue_density_eq_of_mem_subgroup`): when the consumer's `S` is the full image
subgroup of ideal-norm residues, `hS` holds tautologically, so this theorem discharges its `hF`
and hands back the `κ`-uniform effective ideal count. (The avoidance of the `ℚ(i)`-trap is built
in: realization, hence decay, is asserted only over the **image subgroup** `S`, never over all of
`(ℤ/c)ˣ`.) -/
theorem tendsto_sum_char_mul_cardNormLeResidue_div_of_realized
    (K : Type*) [Field K] [NumberField K] (c : ℕ) [NeZero c] (S : Subgroup (ZMod c)ˣ)
    (hS : ∀ a ∈ S, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod c)) = (a : ZMod c))
    (χ : S →* ℂˣ) (hχ : χ ≠ 1) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ s : S, ((χ s : ℂˣ) : ℂ) *
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = ((s : (ZMod c)ˣ) : ZMod c)} : ℂ))
        / (N : ℂ))
      Filter.atTop (nhds 0) := by
  classical
  choose κf hκf using fun s : S ↦
    exists_tendsto_cardNormLeResidue_div K c ((s : (ZMod c)ˣ) : ZMod c)
  have hconst : ∀ s : S, κf s = κf 1 := fun s ↦
    cardNormLeResidue_density_const_of_realized hS s.2 (one_mem S) (hκf s) (hκf 1)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (∑ s : S, ((χ s : ℂˣ) : ℂ) *
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = ((s : (ZMod c)ˣ) : ZMod c)} : ℂ))
        / (N : ℂ))
      Filter.atTop (nhds (∑ s : S, ((χ s : ℂˣ) : ℂ) * (κf s : ℂ))) := by
    have hsum := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) ↦
      ((Complex.continuous_ofReal.tendsto (κf s)).comp (hκf s)).const_mul ((χ s : ℂˣ) : ℂ)
    refine hsum.congr fun N ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, cardNormLeResidue]
    push_cast
    ring
  have hval : (∑ s : S, ((χ s : ℂˣ) : ℂ) * (κf s : ℂ)) = 0 := by
    have hrw : (∑ s : S, ((χ s : ℂˣ) : ℂ) * (κf s : ℂ))
        = (∑ s : S, ((χ s : ℂˣ) : ℂ)) * (κf 1 : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hconst s]
    rw [hrw, sum_char_self_eq_zero_of_ne_one hχ, zero_mul]
  rwa [hval] at hlim

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/ZetaProduct.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Zeta factorisation for an abelian extension

For an abelian Galois extension `L/K` of number fields, the Dedekind zeta
function `ζ_L(s)` factors as a product of Artin L-functions over the
characters of `Gal(L/K)`:

  ζ_L(s) = ∏_{χ : Gal(L/K) → ℂ^×} L(χ, s)   on Re s > 1.

The character `χ` is extended to a character on nonzero ideals of `𝓞 K` by
`χ(𝔭) = χ(σ_𝔭)` for `𝔭` unramified in `L`, and `0` otherwise. The
nontrivial-`χ` L-function is holomorphic and nonvanishing on `Re s ≥ 1`
(Sharifi §7.1.19); the trivial-character L-function is `ζ_K(s)`.

This factorisation is the analytic engine of the Chebotarev proof for the
cyclotomic case.

This file does **not** introduce a top-level `artinLSeries` definition —
the L-functions enter the argument only via existence statements packaged
as the theorems below, with the Euler-product / Dirichlet-series content
of each `L(χ, ·)` being an internal detail of the proof of
`dedekindZeta_eq_prod_artinLSeries`. The user can read the proof to see
how each `L(χ, ·)` is constructed.

## Main results

* `Chebotarev.exists_artinLSeries_eulerProduct_abelian` — the Euler product
  `L(χ,s) = ∏_𝔭 (1 - χ(𝔭) N𝔭⁻ˢ)⁻¹ = Σ_𝔞 χ(𝔞) N𝔞⁻ˢ` of an abelian character
  (Sharifi 7.1.18), with `χ(𝔞)` the multiplicative `galoisCharacterOnIdeal`.
* `Chebotarev.dedekindZeta_local_factor_eq_product_artin_local` — the local
  factorisation of `ζ_L` into Artin local factors at an unramified prime
  (Sharifi 7.1.16).
* `Chebotarev.artinLSeries_one_ne_zero` — non-vanishing `L(χ,1) ≠ 0` for
  nontrivial `χ`, via the pole-order argument (Sharifi 7.1.19 step 2), modulo
  the geometry-of-numbers analytic extension `artinLSeries_analytic_extension`.

## References

* Sharifi, *Algebraic Number Theory*, §7.1.15–7.1.19 (`docs/algnum.pdf`).
* The analogous factorisation for the prime cyclotomic field `ℚ(μ_p)/ℚ`
  is available in `flt-regular-bernoulli`'s
  `BernoulliRegular.ZetaFactorisation.EulerProduct`; this module
  generalises it to an arbitrary abelian extension `L/K`.
-/

noncomputable section

open NumberField

namespace Chebotarev

/-- A character of `Gal(L/K)` valued in `ℂ^×`. -/
abbrev galoisCharacter
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Type _ := Gal(L/K) →* ℂˣ

open Classical in
/-- The multiplicative extension of a Galois character `χ` to the nonzero ideals of `𝓞 K`
(Sharifi Notation 7.1.17): on a prime `𝔭` it is `χ(Frob 𝔭)` if `𝔭` is unramified in `L` and `0`
otherwise, extended completely multiplicatively via the prime factorisation. The L-function
coefficient `χ(𝔞)`. -/
noncomputable def galoisCharacterOnIdeal (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) : ℂ :=
  ∏ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset,
    (if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0)
      ^ (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭

open Classical in
/-- `galoisCharacterOnIdeal` written as the product over the prime factors **with
multiplicity** — i.e. a `Multiset.map`-product over `normalizedFactors 𝔞` — rather than the
`toFinset`+`count` form of the definition. This form makes the multiplicativity proof immediate
(`Multiset.map_add` + `Multiset.prod_add`). -/
private theorem galoisCharacterOnIdeal_eq_map_prod
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterOnIdeal K L χ 𝔞 =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0)).prod := by
  rw [galoisCharacterOnIdeal, Finset.prod_multiset_map_count]

open Classical in
/-- On a nonzero prime `𝔭`, the ideal character `χ(𝔭)` is `χ(Frob 𝔭)` when `𝔭` is unramified in
`L` and `0` otherwise (Sharifi Notation 7.1.17). The hypothesis `𝔭 ≠ ⊥` is needed: at the zero
ideal the product is the empty product `1`, whereas the right-hand side is `0` (the zero ideal
is never unramified). -/
theorem galoisCharacterOnIdeal_apply_prime
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    galoisCharacterOnIdeal K L χ 𝔭 =
      if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The ideal character is completely multiplicative: `χ(𝔞 * 𝔟) = χ(𝔞) · χ(𝔟)` for nonzero
ideals `𝔞`, `𝔟` (Sharifi Notation 7.1.17). -/
theorem galoisCharacterOnIdeal_mul
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {𝔞 𝔟 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) :
    galoisCharacterOnIdeal K L χ (𝔞 * 𝔟) =
      galoisCharacterOnIdeal K L χ 𝔞 * galoisCharacterOnIdeal K L χ 𝔟 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, galoisCharacterOnIdeal_eq_map_prod,
    galoisCharacterOnIdeal_eq_map_prod, UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟,
    Multiset.map_add, Multiset.prod_add]

/-- The ideal character of the unit ideal `⊤` is `1` (empty product). -/
@[simp] theorem galoisCharacterOnIdeal_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) :
    galoisCharacterOnIdeal K L χ ⊤ = 1 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, ← Ideal.one_eq_top,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]

/-! ### Sub-lemmas for `exists_dedekindZeta_factorisation`

Decomposed per Sharifi 7.1.16 (factorisation), 7.1.18 (abelian Euler
product), and 7.1.19 (analytic extension + non-vanishing). Each
sub-lemma is supported by a verbatim source quote in
`.mathlib-quality/chebotarev-decomposition.md`.

(i) Euler product for an abelian character (Sharifi 7.1.18, p. 141):
    `L(χ,s) = ∏_𝔭(1 - χ(𝔭) N𝔭^{-s})^{-1} = Σ_𝔞 χ(𝔞) N𝔞^{-s}` for `Re s > 1`.

(ii) Local Euler-factor decomposition at an unramified `𝔭`:
    `∏_{𝔓|𝔭}(1 - N𝔓^{-s})^{-1} = ∏_χ(1 - χ(σ_𝔭) N𝔭^{-s})^{-1}`. Standard
    identity from finite cyclic group theory applied to the residue
    Galois group.

(iii) Multiplicative assembly: combining (i) and (ii) over all unramified
    `𝔭` yields `ζ_L = ∏_χ L(χ, ·)` (Sharifi 7.1.16 in the abelian case).

(iv) Analytic extension via geometry of numbers (Sharifi 7.1.19 step 1,
    p. 142): `Σ_{N𝔞≤N} χ(𝔞) = O(N^{1-d^{-1}})` where `d = [K:ℚ]`. This
    gives convergence of `L(χ,·)` on `Z(1-d^{-1})` via Lemma 7.1.5.

(v) Non-vanishing `L(χ,1) ≠ 0` for nontrivial `χ` (Sharifi 7.1.19 step 2,
    p. 142): the bounded-function + vanishing-order contradiction
    argument.
-/

/-- The value of a Galois character on the representative of a conjugacy class has norm `1`:
it is a root of unity, since `Gal(L/K)` is finite. -/
private theorem norm_galoisCharacter_out
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (c : ConjClasses Gal(L/K)) :
    ‖(χ c.out : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one

open Classical in
/-- The ideal character has norm `≤ 1`: each prime-factor contribution is either `0` (ramified)
or a norm-`1` root of unity (unramified), so the product over factors has norm `≤ 1`. -/
private theorem norm_galoisCharacterOnIdeal_le_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    ‖galoisCharacterOnIdeal K L χ 𝔞‖ ≤ 1 := by
  rw [galoisCharacterOnIdeal, norm_prod]
  refine Finset.prod_le_one (fun i _ ↦ norm_nonneg _) (fun 𝔭 _ ↦ ?_)
  rw [norm_pow]
  by_cases h : UnramifiedIn K L 𝔭
  · rw [if_pos h, norm_galoisCharacter_out, one_pow]
  · rw [if_neg h, norm_zero]
    exact zero_pow_le_one _

/-- Sharifi 7.1.18 (p. 141): Euler product for an abelian Galois
character `χ : Gal(L/K) → ℂ^×`. For `Re s > 1` the Euler product over unramified primes
equals the Dirichlet series `Σ_𝔞 χ(𝔞) N𝔞^{-s}`, where `χ(𝔞) = galoisCharacterOnIdeal K L χ 𝔞`
is the completely-multiplicative ideal character.

The proof instantiates the generic weighted prime-ideal Euler product
`weighted_eulerProduct_eq_tsum` with the weight `w = galoisCharacterOnIdeal K L χ`
(completely multiplicative with `‖w‖ ≤ 1`). The product on the left ranges over *unramified*
primes, whereas the weighted Euler product ranges over *all* nonzero primes; the two agree
because `w(𝔭) = 0` at a ramified prime, so its local factor `(1 - 0)⁻¹ = 1` drops out of the
product. At an unramified prime `w(𝔭) = χ(Frob 𝔭)` by `galoisCharacterOnIdeal_apply_prime`. -/
theorem exists_artinLSeries_eulerProduct_abelian
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L) :
    ∀ s : ℂ, 1 < s.re →
      (∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  intro s hs
  set w : Ideal (𝓞 K) → ℂ := galoisCharacterOnIdeal K L χ with hw
  rw [← weighted_eulerProduct_eq_tsum K (s := s) hs w (galoisCharacterOnIdeal_one K L χ)
    (fun {𝔞 𝔟} h𝔞 h𝔟 ↦ galoisCharacterOnIdeal_mul K L χ h𝔞 h𝔟)
    (norm_galoisCharacterOnIdeal_le_one K L χ)]
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} →
      {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := fun 𝔭 ↦ ⟨𝔭.1, 𝔭.2.1, 𝔭.2.2.ne_bot⟩ with hg
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℂ :=
    fun 𝔭 ↦ (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ with hf
  have hg_inj : Function.Injective g := fun _ _ hab ↦
    Subtype.ext (congrArg (fun x : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ x.1) hab)
  have hsupp : Function.mulSupport f ⊆ Set.range g := by
    intro 𝔭 hmem
    simp only [Function.mem_mulSupport, hf] at hmem
    haveI := 𝔭.2.1
    have hunr : UnramifiedIn K L 𝔭.1 := by
      by_contra hnr
      apply hmem
      rw [hw, galoisCharacterOnIdeal_apply_prime K L χ 𝔭.1 𝔭.2.2, if_neg hnr, zero_mul, sub_zero,
        inv_one]
    exact ⟨⟨𝔭.1, 𝔭.2.1, hunr⟩, rfl⟩
  rw [← hg_inj.tprod_eq hsupp]
  refine tprod_congr fun 𝔭 ↦ ?_
  simp only [hf, hg, hw]
  haveI := 𝔭.2.1
  rw [galoisCharacterOnIdeal_apply_prime K L χ 𝔭.1 𝔭.2.2.ne_bot, if_pos 𝔭.2.2]

/-! ### Sub-lemmas for `dedekindZeta_local_factor_eq_product_artin_local`

The local-factor identity (Sharifi 7.1.16, p. 141) reduces to a finite-group computation. Both
sides are finite products that evaluate to `(1 - Y ^ f)⁻ᵍ` where `Y = N𝔭^{-s}`, `f = orderOf σ`
is the residue degree and `g = |G| / f` is the number of primes above `𝔭`:

* the left side has `g` factors (`card_primesAbove_mul_orderOf_eq`), each equal to `(1 - Y^f)⁻¹`
  because `N𝔓 = N𝔭^f` (`absNorm_eq_pow_inertiaDeg_of_liesOver`, `inertiaDeg' = f`);
* the right side is `∏_{χ : G →* ℂˣ} (1 - χ(σ) Y)⁻¹`, and the evaluation map `χ ↦ χ(σ)`
  surjects `Ĝ` onto the `f`-th roots of unity with uniform fibres of size `g`, so
  `∏_χ (1 - χ(σ) Y) = (∏_{ζ ∈ μ_f} (1 - ζ Y))^g = (1 - Y^f)^g`.
-/

/-- `∏_{ζ ∈ μ_f} (1 - ζ Y) = 1 - Y ^ f` over `ℂ`: the `x = 1` case of the roots-of-unity
factorisation `x^f - y^f = ∏_{ζ ∈ μ_f} (x - ζ y)`
(`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`). -/
private theorem prod_one_sub_nthRoots (f : ℕ) (hf : 0 < f) (Y : ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ζ * Y) = 1 - Y ^ f := by
  rw [← (Complex.isPrimitiveRoot_exp f hf.ne').pow_sub_pow_eq_prod_sub_mul 1 Y hf, one_pow]

/-- The evaluation homomorphism `Ĝ → ℂˣ`, `χ ↦ χ σ`, for a finite commutative group `G`.
Realised as `(monoidHomMonoidHomEquiv G ℂ).symm σ` (the double-dual identification). -/
private noncomputable def charEval {G : Type*} [CommGroup G] [Finite G] (σ : G) :
    (G →* ℂˣ) →* ℂˣ := (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm σ

private theorem charEval_apply {G : Type*} [CommGroup G] [Finite G] (σ : G) (φ : G →* ℂˣ) :
    charEval σ φ = φ σ := by rw [charEval, CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply]

/-- The kernel of `χ ↦ χ σ` consists of the characters trivial on `⟨σ⟩`, so it has order
`|G ⧸ ⟨σ⟩| = |G| / orderOf σ` (`CommGroup.card_domRestrictHom_ker` + Lagrange + `Nat.card_zpowers`). -/
private theorem charEval_ker_card {G : Type*} [CommGroup G] [Finite G] (σ : G) :
    Nat.card (charEval σ).ker = Nat.card G / orderOf σ := by
  have h1 : (charEval σ).ker = (MonoidHom.domRestrictHom (Subgroup.zpowers σ) ℂˣ).ker := by
    ext φ
    simp only [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
      MonoidHom.domRestrict_eq_one_iff]
    refine ⟨fun hφ y hy ↦ ?_, fun hφ ↦ ?_⟩
    · rw [charEval_apply] at hφ
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [map_zpow, hφ, one_zpow]
    · rw [charEval_apply]
      exact hφ σ (Subgroup.mem_zpowers σ)
  rw [h1, CommGroup.card_domRestrictHom_ker]
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have key : Nat.card G = Nat.card (G ⧸ Subgroup.zpowers σ) * orderOf σ := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers σ), Nat.card_zpowers]
  rw [key, Nat.mul_div_cancel _ hpos]

open _root_.Finset in
/-- **Character-product identity** (the group-theoretic heart of Sharifi 7.1.16). For a finite
commutative group `G`, an element `σ`, and `Y : ℂ`,
`∏_{χ : G →* ℂˣ} (1 - χ(σ) Y) = (1 - Y ^ orderOf σ) ^ (|G| / orderOf σ)`.
The map `χ ↦ χ(σ)` surjects `Ĝ` onto the `f`-th roots of unity `μ_f` (`f = orderOf σ`) with
uniform fibres of size `g = |G| / f` (`MonoidHom.card_fiber_eq_of_mem_range`, `charEval_ker_card`),
so the product factors over `μ_f` and collapses by `prod_one_sub_nthRoots`. -/
private theorem prod_galoisCharacter_one_sub {G : Type*} [CommGroup G] [Finite G]
    [Fintype (G →* ℂˣ)] (σ : G) (Y : ℂ) :
    ∏ χ : G →* ℂˣ, (1 - ((χ σ : ℂˣ) : ℂ) * Y)
      = (1 - Y ^ orderOf σ) ^ (Nat.card G / orderOf σ) := by
  classical
  set f := orderOf σ with hf
  have hfpos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  set evC : (G →* ℂˣ) →* ℂ := (Units.coeHom ℂ).comp (charEval σ) with hevC
  have hevC_apply : ∀ χ : G →* ℂˣ, evC χ = ((χ σ : ℂˣ) : ℂ) := fun χ ↦ by
    rw [hevC, MonoidHom.comp_apply, Units.coeHom_apply, charEval_apply]
  have hfib1 : #{χ : G →* ℂˣ | evC χ = 1} = Nat.card (charEval σ).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun χ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker, hevC_apply]
    rw [Units.val_eq_one, ← charEval_apply σ χ]
  have huniform : ∀ c ∈ Set.range evC, #{χ : G →* ℂˣ | evC χ = c} = Nat.card (charEval σ).ker := by
    intro c hc
    rw [MonoidHom.card_fiber_eq_of_mem_range evC hc (⟨1, map_one _⟩ : (1 : ℂ) ∈ Set.range evC),
      hfib1]
  set t : Finset ℂ := Polynomial.nthRootsFinset f (1 : ℂ) with ht
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (G →* ℂˣ)), evC χ ∈ t := by
    intro χ _
    rw [ht, Polynomial.mem_nthRootsFinset hfpos, hevC_apply,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hsub : Finset.univ.image evC ⊆ t := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact hmaps χ (Finset.mem_univ χ)
  have hcardG : Nat.card G = (Finset.univ.image evC).card * Nat.card (charEval σ).ker := by
    have hsum := Finset.card_eq_sum_card_image evC (Finset.univ : Finset (G →* ℂˣ))
    rw [show (Finset.univ : Finset (G →* ℂˣ)).card = Nat.card (G →* ℂˣ) by
      rw [Nat.card_eq_fintype_card, Finset.card_univ],
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hsum
    rw [hsum, Finset.sum_congr rfl (fun c hc ↦ huniform c ?_), Finset.sum_const, smul_eq_mul]
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact Set.mem_range_self χ
  have himgcard : (Finset.univ.image evC).card = f := by
    have hdvd : f ∣ Nat.card G := orderOf_dvd_natCard σ
    have hkereq : Nat.card (charEval σ).ker = Nat.card G / f := charEval_ker_card σ
    rw [hkereq] at hcardG
    exact Nat.eq_of_mul_eq_mul_right (hkereq ▸ Nat.card_pos)
      (by rw [← hcardG, Nat.mul_div_cancel' hdvd])
  have himg : Finset.univ.image evC = t :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [himgcard, ht, (Complex.isPrimitiveRoot_exp f hfpos.ne').card_nthRootsFinset])
  have hfiber := Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (G →* ℂˣ)))
    (t := t) (g := evC) (f := fun c : ℂ ↦ 1 - c * Y) hmaps
  have hLHS : ∏ χ : G →* ℂˣ, (1 - ((χ σ : ℂˣ) : ℂ) * Y)
      = ∏ χ : G →* ℂˣ, (1 - evC χ * Y) :=
    Finset.prod_congr rfl fun χ _ ↦ by rw [hevC_apply]
  rw [hLHS, ← hfiber]
  have hinner : ∀ c ∈ t, (∏ _χ ∈ {χ ∈ (Finset.univ : Finset (G →* ℂˣ)) | evC χ = c},
      (1 - c * Y)) = (1 - c * Y) ^ Nat.card (charEval σ).ker := by
    intro c hc
    have hrange : c ∈ Set.range evC := by
      rw [← himg, Finset.mem_image] at hc
      obtain ⟨χ, _, rfl⟩ := hc
      exact Set.mem_range_self χ
    rw [Finset.prod_const, huniform c hrange]
  rw [Finset.prod_congr rfl hinner, charEval_ker_card σ, Finset.prod_pow, ht,
    prod_one_sub_nthRoots f hfpos Y]

/-- For an unramified prime `𝔭` and a prime `𝔓` of `𝓞 L` above it with residue degree `f`,
`N𝔓 = N𝔭 ^ f`, hence `(N𝔓)^{-s} = ((N𝔭)^{-s})^f`. -/
private theorem cpow_neg_absNorm_eq_pow {a b : ℕ} (f : ℕ) (s : ℂ)
    (h : b = a ^ f) : ((b : ℂ)) ^ (-s) = ((a : ℂ) ^ (-s)) ^ f := by
  rw [h, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Sharifi 7.1.16 (p. 141) local step: the local Euler factor at an
unramified prime `𝔭` of `K` factors as a product over characters.
Source quote (paraphrased identity): the local factor
`∏_{𝔓|𝔭}(1-N𝔓^{-s})^{-1}` equals `∏_χ(1-χ(σ_𝔭) N𝔭^{-s})^{-1}`. -/
theorem dedekindZeta_local_factor_eq_product_artin_local
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (s : ℂ) (_hs : 1 < s.re) :
    ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹
      = ∏' χ : galoisCharacter K L,
        (1 - (χ (frobeniusClass K L 𝔭).out : ℂ) * (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹ := by
  classical
  open scoped IsMulCommutative in
  letI : CommGroup Gal(L/K) := inferInstance
  set σ : Gal(L/K) := (frobeniusClass K L 𝔭).out
  set Y : ℂ := (Ideal.absNorm 𝔭 : ℂ) ^ (-s) with hY
  set f : ℕ := orderOf σ with hf
  haveI : Fintype Gal(L/K) := Fintype.ofFinite _
  haveI : Fintype (Gal(L/K) →* ℂˣ) := Fintype.ofFinite _
  have hfpos : 0 < f := hf ▸ orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hcount : Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
      = Nat.card Gal(L/K) / f := by
    have hmul := card_primesAbove_mul_orderOf_eq K L σ (frobeniusClass K L 𝔭)
      (Quotient.out_eq _) 𝔭 _hunr rfl
    rw [← hf] at hmul
    exact (Nat.div_eq_of_eq_mul_left hfpos hmul.symm).symm
  have hRHS : (∏' χ : galoisCharacter K L,
        (1 - ((χ σ : ℂˣ) : ℂ) * Y)⁻¹)
      = ((1 - Y ^ f) ^ (Nat.card Gal(L/K) / f))⁻¹ := by
    rw [tprod_fintype, Finset.prod_inv_distrib, prod_galoisCharacter_one_sub σ Y, hf]
  have hpbot : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L _hunr
  haveI : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal hpbot
  haveI : Finite (𝔭.primesOver (𝓞 L)) := (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 L)).to_subtype
  haveI : Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} :=
    Finite.of_injective
      (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} ↦
        (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : 𝔭.primesOver (𝓞 L)))
      fun _ _ hab ↦ Subtype.ext (by simpa using hab)
  haveI : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := Fintype.ofFinite _
  have hterm : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
      (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ = (1 - Y ^ f)⁻¹ := by
    intro 𝔓
    haveI := 𝔓.2.1
    haveI hlo : 𝔓.1.LiesOver 𝔭 := 𝔓.2.2.1
    have hdeg : (𝔓.1.under (𝓞 K)).inertiaDeg' 𝔓.1 = f := by
      rw [Ideal.inertiaDeg'_algebraMap, hf]
      exact finrank_residue_eq_orderOf K L σ (frobeniusClass K L 𝔭) (Quotient.out_eq _)
        𝔭 _hunr rfl 𝔓.1 hlo
    haveI : 𝔓.1.LiesOver (𝔓.1.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)
    have hpubot : 𝔓.1.under (𝓞 K) ≠ ⊥ := hlo.over ▸ hpbot
    haveI : (𝔓.1.under (𝓞 K)).IsPrime := hlo.over ▸ ‹𝔭.IsPrime›
    have hnorm : Ideal.absNorm 𝔓.1 = Ideal.absNorm 𝔭 ^ f := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓.1 (𝔓.1.under (𝓞 K)) inferInstance hpubot,
        hdeg, ← hlo.over]
    rw [cpow_neg_absNorm_eq_pow f s hnorm, hY]
  rw [tprod_congr hterm, tprod_fintype, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcount, hRHS, Nat.card_eq_fintype_card, inv_pow]

/-! ### Sub-lemmas for `exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow` (leaf G)

The geometry-of-numbers bridge (Sharifi 7.1.19 step 1, p. 142).

For `L = K(μ_m)` cyclotomic, `galoisCharacterOnIdeal K L χ 𝔞 = χ(Frob_𝔞)` on
unramified-supported `𝔞` — i.e. on `𝔞` satisfying `U 𝔞 := ∀ 𝔭 ∈ normalizedFactors 𝔞,
UnramifiedIn K L 𝔭` — where `Frob_𝔞 ∈ Gal(L/K)` is the completely-multiplicative ideal Frobenius
(abelian, so a genuine group element, not just a conjugacy class). `U 𝔞` is the exact support
condition `χ(𝔞) ≠ 0`: a single ramified factor zeroes the product. Hence the value-fibre
`{𝔞 : χ(𝔞) = ζ}` (for `ζ ≠ 0`) equals the unramified-supported Frobenius-value-fibre
`{𝔞 : U 𝔞 ∧ χ(Frob_𝔞) = ζ}`, which in turn is a finite union of unramified-supported
Frobenius-fibres `{𝔞 : U 𝔞 ∧ Frob_𝔞 = g}` over `g` in the coset `χ⁻¹(ζ) ⊆ G`. The decomposition:

* `frobeniusIdeal` — the `G`-valued completely-multiplicative ideal Frobenius: the `Multiset.map`-
  product of `(frobeniusClass K L 𝔭).out` over the prime factors, like `galoisCharacterOnIdeal`.
* Helper 1 (`galoisCharacterOnIdeal_eq_char_frobeniusIdeal`) and Helper 1a
  (`card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre`) — the cyclotomic identity
  `χ(𝔞) = χ(Frob_𝔞)` on unramified-supported `𝔞` (Sharifi p. 142) and the value-fibre =
  unramified-supported Frobenius-value-fibre set equality.
* L2 (`exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le`) — unramified-supported Frobenius-fibre
  equidistribution `∃ κ, ∀ g, |#{𝔞 ≠ ⊥ : N𝔞 ≤ N, U 𝔞, Frob_𝔞 = g} − κ·N| ≤ C·N^{1−1/d}` with `κ`
  independent of `g`. An unramified-supported `𝔞` splits as (bad part)·(good part), where the bad
  primes (unramified but with `N𝔭` not coprime to `m`) range over a finite set and the good part
  (coprime norm) is counted by the effective lattice-point count L1 on the ideal lattice intersected
  with each congruence sublattice (`exists_card_inter_smul_lattice_sub_volume_mul_pow_le`, fed the
  Lipschitz-frontier cover `normLeOne_frontier_lipschitz_cover`); summing over the bad-part set
  keeps `κ` independent of `g`.

Leaf G follows from Helper 1a and L2 (set equality plus coset counting). -/

open Classical in
/-- The `Gal(L/K)`-valued completely-multiplicative **ideal Frobenius**: on a prime `𝔭` it is the
chosen representative `(frobeniusClass K L 𝔭).out` of the Frobenius conjugacy class (a genuine
group element since `Gal(L/K)` is abelian, so the class is a singleton), extended completely
multiplicatively over the prime factorisation. Companion of `galoisCharacterOnIdeal`: the
character value is `χ` applied to this element (Helper 1). The `Multiset.prod` over the (unordered)
prime factors needs commutativity, supplied by `IsMulCommutative Gal(L/K)`. -/
noncomputable def frobeniusIdeal (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (𝔞 : Ideal (𝓞 K)) : Gal(L/K) :=
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
    (fun 𝔭 ↦ (frobeniusClass K L 𝔭).out)).prod

open Classical in
/-- `frobeniusIdeal` of a prime is the chosen Frobenius representative. -/
@[simp] theorem frobeniusIdeal_apply_prime
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    frobeniusIdeal K L 𝔭 = (frobeniusClass K L 𝔭).out := by
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- `frobeniusIdeal` is completely multiplicative on nonzero ideals. -/
theorem frobeniusIdeal_mul
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] {𝔞 𝔟 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) :
    frobeniusIdeal K L (𝔞 * 𝔟) = frobeniusIdeal K L 𝔞 * frobeniusIdeal K L 𝔟 := by
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, frobeniusIdeal, frobeniusIdeal,
    UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟, Multiset.map_add, Multiset.prod_add]

/-- `frobeniusIdeal` of the unit ideal is `1` (empty product). -/
@[simp] theorem frobeniusIdeal_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] :
    frobeniusIdeal K L ⊤ = 1 := by
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.map_zero, Multiset.prod_zero]

open Classical in
/-- **Helper 1 (cyclotomic identity `χ(𝔞) = χ(Frob_𝔞)` on unramified-supported `𝔞`).** For
`L = K(μ_m)` cyclotomic and `𝔞` all of whose prime factors are unramified in `L`, the multiplicative
ideal character `χ(𝔞)` equals `χ` of the ideal Frobenius `Frob_𝔞 = frobeniusIdeal K L 𝔞`.
The support hypothesis `hU : ∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭` is the exact condition
under which `galoisCharacterOnIdeal K L χ 𝔞 ≠ 0` (a single ramified factor zeroes the product). -/
theorem galoisCharacterOnIdeal_eq_char_frobeniusIdeal
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) {𝔞 : Ideal (𝓞 K)}
    (hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) :
    galoisCharacterOnIdeal K L χ 𝔞 = (χ (frobeniusIdeal K L 𝔞) : ℂ) := by
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  have hfrob : (χ (frobeniusIdeal K L 𝔞) : ℂ) =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ (χ (frobeniusClass K L 𝔭).out : ℂ))).prod := by
    rw [frobeniusIdeal, map_multiset_prod, ← Units.coeHom_apply, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    rfl
  rw [galoisCharacterOnIdeal_eq_map_prod, hfrob]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 ↦ ?_)
  rw [if_pos (hU 𝔭 h𝔭)]

open Classical in
/-- If the ideal character `χ(𝔞)` is nonzero then every prime factor of `𝔞` is unramified in `L`
(a single ramified factor zeroes the completely-multiplicative product). -/
private theorem unramifiedIn_of_mem_normalizedFactors_of_galoisCharacterOnIdeal_ne_zero
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {𝔞 𝔭 : Ideal (𝓞 K)} (h : galoisCharacterOnIdeal K L χ 𝔞 ≠ 0)
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞) : UnramifiedIn K L 𝔭 := by
  by_contra hnr
  refine h ?_
  rw [galoisCharacterOnIdeal_eq_map_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hnr⟩)

open Classical in
/-- **Helper 1a (cardinality form) — value-fibre = unramified-supported Frobenius-value-fibre.** For
`ζ ≠ 0`, the value-fibre `{𝔞 : χ(𝔞) = ζ}` and the unramified-supported Frobenius-value-fibre
`{𝔞 : U 𝔞 ∧ χ(Frob_𝔞) = ζ}`, where `U 𝔞 := ∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭`, are the
same set, hence have equal `Nat.card`. `U 𝔞` is the exact support condition
`galoisCharacterOnIdeal χ 𝔞 ≠ 0`: a single ramified factor zeroes the product, so the value-fibre
(for `ζ ≠ 0`) contains only `𝔞` with every factor unramified, on which `χ(𝔞) = χ(Frob_𝔞)` by
Helper 1. Keeping the `U` field on the Frobenius side is what makes this an exact equality (the
unconditional `frobeniusIdeal` ignores ramified factors, enlarging the fibre by a `Θ(N)` set). -/
theorem card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (ζ : ℂ) (hζ : ζ ≠ 0) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ}
        = Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun 𝔞 ↦ and_congr_right fun h𝔞 ↦
    and_congr_right fun _hN ↦ ?_)
  constructor
  · intro hval
    have hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭 :=
      fun 𝔭 ↦ unramifiedIn_of_mem_normalizedFactors_of_galoisCharacterOnIdeal_ne_zero K L χ
        (hval ▸ hζ)
    exact ⟨hU, by rwa [← galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU]⟩
  · rintro ⟨hU, hfrob⟩
    rw [galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU]
    exact hfrob

/-- The image of a character `χ` of a finite abelian group is exactly `μ_{orderOf χ}`, so every
`ζ` with `ζ ^ orderOf χ = 1` lies in the image of `χ`. -/
theorem charFibre_mem_range {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (ζ : ℂˣ)
    (hζ : ζ ^ orderOf χ = 1) :
    ∃ g : G, χ g = ζ := by
  classical
  haveI : NeZero (orderOf χ) := ⟨(orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'⟩
  haveI : Finite (MonoidHom.range χ) :=
    Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hpow : ∀ g : G, (χ g) ^ orderOf χ = 1 := fun g ↦ by
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
  have hsub : MonoidHom.range χ ≤ rootsOfUnity (orderOf χ) ℂ := by
    rintro x ⟨g, rfl⟩
    exact (mem_rootsOfUnity (orderOf χ) (χ g)).mpr (hpow g)
  have hpowexp : ∀ g : G, (χ g) ^ Monoid.exponent (MonoidHom.range χ) = 1 := fun g ↦ by
    have hmem : χ g ∈ MonoidHom.range χ := ⟨g, rfl⟩
    simpa using congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨χ g, hmem⟩ : MonoidHom.range χ))
  have hoe : orderOf χ = Monoid.exponent (MonoidHom.range χ) := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      exact MonoidHom.ext fun g ↦ by simpa [MonoidHom.pow_apply] using hpowexp g
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨x, g, rfl⟩
      exact Subtype.ext (by simpa [Subgroup.coe_pow] using hpow g)
  have heq : MonoidHom.range χ = rootsOfUnity (orderOf χ) ℂ :=
    Subgroup.eq_of_le_of_card_ge hsub (by
      rw [Complex.card_rootsOfUnity, hoe,
        IsCyclic.exponent_eq_card (α := MonoidHom.range χ)])
  exact χ.mem_range.mp (heq ▸ (mem_rootsOfUnity (orderOf χ) ζ).mpr hζ)

/-- **Helper 1b.** For a character `χ : G →* ℂˣ` of a finite abelian group and any `ζ` with
`ζ ^ orderOf χ = 1`, the fibre `{g : χ g = ζ}` is a coset of `ker χ`, so
`Nat.card {g : χ g = ζ} = Nat.card (MonoidHom.ker χ)`, independent of `ζ`. This `ζ`-independence is
what makes leaf G's leading constant `C = |ker χ| · κ` independent of `ζ`. -/
theorem card_charFibre_eq_card_ker {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (ζ : ℂˣ)
    (hζ : ζ ^ orderOf χ = 1) :
    Nat.card {g : G // χ g = ζ} = Nat.card (MonoidHom.ker χ) := by
  obtain ⟨g₀, hg₀⟩ := charFibre_mem_range χ ζ hζ
  refine Nat.card_congr ((Equiv.subtypeEquivProp ?_).trans (χ.fiberEquivKer g₀))
  ext g
  simp [Set.mem_preimage, hg₀]

/-! ### Sub-lemmas for `exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le` (L2: the
unramified-supported Frobenius-fibre equidistribution)

The assembly route: (1) a prime with norm coprime to `m` is unramified in `L = K(μ_m)`
(different-ideal criterion + `minpoly ∣ X^m − 1`); (2) on coprime-norm ideals the cyclotomic
character sends `frobeniusIdeal` to the norm residue (multiplicative extension of
`autToPow_frobeniusClass_out`), and `autToPow` is injective, so the Frobenius fibre IS a
norm-residue class; (3) the per-residue count with one constant across the realized subgroup
is `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform`; (4) an unramified-supported
ideal splits uniquely as (bad part)·(good part), where the bad primes — unramified but with
norm sharing a factor with `m` — divide `(m)` and are finitely many; the count regroups as a
sum over bad parts of shifted good counts; (5) with `hm : m % 4 ≠ 2`, either `d ≥ 2` (the
bad-part Euler tail converges) or the bad set is empty (`d = 1`), so the per-bad-part errors
sum to `O(N^{1−1/d})`. -/

/-- A nonzero prime of `𝓞 K` whose norm is coprime to `m` is unramified in `L = K(μ_m)`:
a ramified prime would divide the different ideal, which divides
`(aeval ζ (minpoly 𝓞K ζ).derivative)` by the conductor formula; since `minpoly ∣ X^m − 1`,
that derivative value divides `m·ζ^{m−1}`, so `m ∈ 𝔓`, hence `(m) ≤ 𝔭` and
`N𝔭 ∣ N((m)) = m^d`, contradicting coprimality. -/
private theorem unramifiedIn_of_coprime_absNorm
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    UnramifiedIn K L 𝔭 := by
  classical
  refine ⟨h𝔭, fun 𝔓 h𝔓max h𝔓lo ↦ ?_⟩
  haveI := h𝔓lo
  haveI : 𝔓.IsPrime := h𝔓max.isPrime
  rw [← not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
  intro hdvd
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L
    (Set.mem_singleton m) (NeZero.ne m)
  set ζ𝓞 : 𝓞 L := hζ.toInteger with hζ𝓞
  have hpow : ζ𝓞 ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hdvd_pol : minpoly (𝓞 K) ζ𝓞 ∣ Polynomial.X ^ m - 1 := by
    refine minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral ζ𝓞) ?_
    simp [hpow]
  obtain ⟨g, hg⟩ := hdvd_pol
  have hkey : (m : 𝓞 L) * ζ𝓞 ^ (m - 1)
      = Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))
        * Polynomial.aeval ζ𝓞 g := by
    have hder := congrArg (Polynomial.aeval ζ𝓞 ∘ Polynomial.derivative) hg
    simp only [Function.comp_apply, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, map_sub, map_mul, map_add,
      map_pow, Polynomial.aeval_X, minpoly.aeval, zero_mul, add_zero,
      sub_zero, Polynomial.aeval_C] at hder
    simpa using hder
  have hadj : Algebra.adjoin K {algebraMap (𝓞 L) L ζ𝓞} = ⊤ := by
    have : algebraMap (𝓞 L) L ζ𝓞 = ζ := hζ.coe_toInteger
    rw [this]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hdiff_dvd : differentIdeal (𝓞 K) (𝓞 L)
      ∣ Ideal.span {Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))} :=
    ⟨conductor (𝓞 K) ζ𝓞, by
      rw [← conductor_mul_differentIdeal (𝓞 K) K L ζ𝓞 hadj]; ring⟩
  have hmem : (m : 𝓞 L) * ζ𝓞 ^ (m - 1) ∈ 𝔓 := by
    rw [hkey]
    exact Ideal.mul_mem_right _ _
      ((Ideal.dvd_iff_le.mp (dvd_trans hdvd hdiff_dvd)) (Ideal.mem_span_singleton_self _))
  have hm𝔓 : ((m : ℕ) : 𝓞 L) ∈ 𝔓 := by
    rcases ‹𝔓.IsPrime›.mem_or_mem hmem with h | h
    · exact h
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h
        ((IsUnit.of_pow_eq_one hpow (NeZero.ne m)).pow _)) ‹𝔓.IsPrime›.ne_top
  have hm𝔭 : ((m : ℕ) : 𝓞 K) ∈ 𝔭 := by
    have hmap : algebraMap (𝓞 K) (𝓞 L) ((m : ℕ) : 𝓞 K) ∈ 𝔓 := by
      rwa [map_natCast]
    rw [h𝔓lo.over]
    exact Ideal.mem_comap.mpr hmap
  have hdvd_norm : Ideal.absNorm 𝔭 ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    have hle : Ideal.span {((m : ℕ) : 𝓞 K)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).mpr hm𝔭
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [Ideal.absNorm_span_singleton, show ((m : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) by
        push_cast; rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact absurd (Ideal.absNorm_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hcop.pow_right _) dvd_rfl hdvd_norm))
    ‹𝔭.IsPrime›.ne_top

/-- The cyclotomic character sends `frobeniusIdeal` of a coprime-norm ideal to its norm
residue: multiplicative extension of the per-prime `autToPow_frobeniusClass_out` over the
normalized factors. -/
private theorem autToPow_frobeniusIdeal
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (𝔠 : Ideal (𝓞 K)) (h𝔠 : 𝔠 ≠ ⊥)
    (hcop : (Ideal.absNorm 𝔠).Coprime m) :
    hζ.autToPow K (frobeniusIdeal K L 𝔠) = ZMod.unitOfCoprime (Ideal.absNorm 𝔠) hcop := by
  classical
  revert h𝔠 hcop
  induction 𝔠 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h𝔠 _ ↦ absurd rfl h𝔠
  | h₂ u hu =>
      intro _ hcop
      obtain rfl : u = ⊤ := Ideal.isUnit_iff.mp hu
      rw [frobeniusIdeal_one, map_one]
      exact Units.ext (by simp [ZMod.coe_unitOfCoprime])
  | h₃ a p ha hp ih =>
      intro hpa hcop
      have hp' : p ≠ ⊥ := hp.ne_zero
      have ha' : a ≠ ⊥ := ha
      haveI : p.IsPrime := Ideal.isPrime_of_prime hp
      have hsplit : Ideal.absNorm (p * a) = Ideal.absNorm p * Ideal.absNorm a :=
        map_mul Ideal.absNorm p a
      have hcp : (Ideal.absNorm p).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) (hsplit ▸ hcop)
      have hca : (Ideal.absNorm a).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) (hsplit ▸ hcop)
      rw [frobeniusIdeal_mul K L hp' ha', map_mul,
        frobeniusIdeal_apply_prime K L p hp',
        autToPow_frobeniusClass_out K L m hζ p
          (unramifiedIn_of_coprime_absNorm K L m p hp' hcp) hcp,
        ih ha' hca]
      exact Units.ext (by push_cast [ZMod.coe_unitOfCoprime, hsplit]; ring)

open nonZeroDivisors in
/-- The good-fibre count is a norm-residue count: for `h : Gal(L/K)`, the ideals with norm
`≤ X`, norm coprime to `m`, and `frobeniusIdeal = h` are exactly the ideals with norm `≤ X`
and norm residue `(hζ.autToPow K h : ZMod m)` — coprimality and the unramified support come
for free from the residue being a unit, and the Frobenius condition is the residue condition
by injectivity of the cyclotomic character. -/
private theorem card_good_fibre_eq_card_residue
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (h : Gal(L/K)) (X : ℕ) :
    Nat.card {𝔠 : Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ X ∧
        (Ideal.absNorm 𝔠).Coprime m ∧ frobeniusIdeal K L 𝔠 = h}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m))
          = ((hζ.autToPow K h : (ZMod m)ˣ) : ZMod m)} := by
  classical
  refine Nat.card_congr
    { toFun := fun 𝔠 ↦ ⟨⟨𝔠.1, mem_nonZeroDivisors_of_ne_zero 𝔠.2.1⟩, 𝔠.2.2.1, by
        obtain ⟨𝔠, h0, hX, hcp, hfr⟩ := 𝔠
        subst hfr
        rw [autToPow_frobeniusIdeal K L m hζ 𝔠 h0 hcp, ZMod.coe_unitOfCoprime]⟩
      invFun := fun I ↦ ⟨(I.1 : Ideal (𝓞 K)), ?_⟩
      left_inv := fun 𝔠 ↦ Subtype.ext rfl
      right_inv := fun I ↦ Subtype.ext (Subtype.ext rfl) }
  have h0 : (I.1 : Ideal (𝓞 K)) ≠ ⊥ := by
    simpa using nonZeroDivisors.coe_ne_zero I.1
  have hcp : (Ideal.absNorm (I.1 : Ideal (𝓞 K))).Coprime m := by
    refine (ZMod.isUnit_iff_coprime _ m).mp ?_
    rw [I.2.2]
    exact (hζ.autToPow K h).isUnit
  have hfr : frobeniusIdeal K L (I.1 : Ideal (𝓞 K)) = h := by
    refine hζ.autToPow_injective (K := K) ?_
    rw [autToPow_frobeniusIdeal K L m hζ _ h0 hcp]
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, I.2.2])
  exact ⟨h0, I.2.1, hcp, hfr⟩

/-- The **bad part** of an ideal at level `m`: the product of its normalized prime factors
whose norm is not coprime to `m`. For an unramified-supported ideal these are the finitely
many factors lying over divisors of `m` that are unramified despite `𝔭 ∣ (m)`. -/
private noncomputable def badPart (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (𝔞 : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ ¬(Ideal.absNorm 𝔭).Coprime m).prod

/-- The **good part**: the product of the factors with norm coprime to `m`. -/
private noncomputable def goodPart (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (𝔞 : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ (Ideal.absNorm 𝔭).Coprime m).prod

section BadGoodSplit

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

private theorem prod_filter_normalizedFactors_ne_bot (𝔞 : Ideal (𝓞 K))
    (p : Ideal (𝓞 K) → Prop) [DecidablePred p] :
    ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter p).prod ≠ ⊥ :=
  Multiset.prod_ne_zero fun h0 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor _
    (Multiset.mem_of_mem_filter h0)).ne_zero rfl

private theorem goodPart_mul_badPart (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    goodPart K m 𝔞 * badPart K m 𝔞 = 𝔞 := by
  rw [goodPart, badPart, ← Multiset.prod_add, Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self h𝔞

private theorem badPart_ne_bot (𝔞 : Ideal (𝓞 K)) : badPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _

private theorem goodPart_ne_bot (𝔞 : Ideal (𝓞 K)) : goodPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _

private theorem absNorm_goodPart_coprime (𝔞 : Ideal (𝓞 K)) :
    (Ideal.absNorm (goodPart K m 𝔞)).Coprime m := by
  rw [goodPart, map_multiset_prod]
  refine Multiset.prod_induction (fun n : ℕ ↦ n.Coprime m) _
    (fun a b ha hb ↦ Nat.Coprime.mul_left ha hb) (Nat.coprime_one_left m) fun n hn ↦ ?_
  obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hn
  exact (Multiset.mem_filter.mp h𝔭).2

private theorem mem_factors_badPart {𝔞 : Ideal (𝓞 K)} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors (badPart K m 𝔞)) :
    𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 ∧ ¬(Ideal.absNorm 𝔭).Coprime m := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun 𝔮 h𝔮 ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor _
      (Multiset.mem_of_mem_filter h𝔮))] at h𝔭
  exact ⟨Multiset.mem_of_mem_filter h𝔭, (Multiset.mem_filter.mp h𝔭).2⟩

/-- Every prime factor of a coprime-norm ideal has coprime norm (a factor's norm divides the
ideal's norm). -/
private theorem coprime_absNorm_of_mem_factors_of_coprime {𝔠 : Ideal (𝓞 K)}
    (hcop : (Ideal.absNorm 𝔠).Coprime m) {𝔮 : Ideal (𝓞 K)}
    (h𝔮 : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠) :
    (Ideal.absNorm 𝔮).Coprime m :=
  Nat.Coprime.coprime_dvd_left
    (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮))) hcop

/-- **Good part of a coprime·bad product.** If every factor of `𝔠` has coprime norm and every
factor of `𝔟` does not, then the good part of `𝔠 * 𝔟` is `𝔠` (the coprime side of the
factor-filter split). -/
private theorem goodPart_mul_eq {𝔠 𝔟 : Ideal (𝓞 K)} (h𝔠 : 𝔠 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    goodPart K m (𝔠 * 𝔟) = 𝔠 := by
  classical
  rw [goodPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_self.mpr hc, Multiset.filter_eq_nil.mpr hb, add_zero]
  exact Ideal.prod_normalizedFactors_eq_self h𝔠

/-- **Bad part of a coprime·bad product.** Symmetrically, the bad part of `𝔠 * 𝔟` is `𝔟`. -/
private theorem badPart_mul_eq {𝔠 𝔟 : Ideal (𝓞 K)} (h𝔠 : 𝔠 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    badPart K m (𝔠 * 𝔟) = 𝔟 := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun 𝔭 h𝔭 ↦ not_not.mpr (hc 𝔭 h𝔭)),
    Multiset.filter_eq_self.mpr hb, zero_add]
  exact Ideal.prod_normalizedFactors_eq_self h𝔟

end BadGoodSplit

section FibrePartition

open UniqueFactorizationMonoid in
/-- **Per-bad-part fibre bijection (Sharifi 7.2.2 geometry-of-numbers step C).** Fix a nonzero,
"bad-supported" ideal `𝔟` (every factor unramified with norm *not* coprime to `m`) and a target
Frobenius `g`. The unramified-supported ideals `𝔞` of norm `≤ N` with `Frob 𝔞 = g` whose bad part
is exactly `𝔟` are in bijection with the *coprime-norm* ideals `𝔠` of norm `≤ ⌊N / N𝔟⌋` with
`Frob 𝔠 = g · (Frob 𝔟)⁻¹`, via `𝔞 ↦ goodPart 𝔞` (inverse `𝔠 ↦ 𝔠 * 𝔟`). The norm bound transfers
through `N(goodPart 𝔞) · N𝔟 = N𝔞` (`Nat.le_div_iff_mul_le`), the Frobenius condition through
multiplicativity and group cancellation, and the bad/good split through `goodPart_mul_eq` /
`badPart_mul_eq`. -/
private theorem card_fibre_eq_card_good_fibre
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (g : Gal(L/K)) (N : ℕ) {𝔟 : Ideal (𝓞 K)} (h𝔟 : 𝔟 ≠ ⊥)
    (hbU : ∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭)
    (hbn : ∀ 𝔭 ∈ normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟}
        = Nat.card {𝔠 : Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ N / Ideal.absNorm 𝔟 ∧
            (Ideal.absNorm 𝔠).Coprime m ∧ frobeniusIdeal K L 𝔠 = g * (frobeniusIdeal K L 𝔟)⁻¹} := by
  classical
  have hNb : 0 < Ideal.absNorm 𝔟 :=
    Nat.pos_of_ne_zero fun h ↦ h𝔟 (Ideal.absNorm_eq_zero_iff.mp h)
  refine Nat.card_congr
    { toFun := fun 𝔞 ↦ ⟨goodPart K m 𝔞.1, goodPart_ne_bot K m 𝔞.1, ?_, ?_, ?_⟩
      invFun := fun 𝔠 ↦ ⟨𝔠.1 * 𝔟, ?_, ?_, ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨𝔞, h0, hN, _, _, hbad⟩ := 𝔞
    have hgood : goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine (Nat.le_div_iff_mul_le hNb).mpr ?_
    rw [← map_mul Ideal.absNorm, hgood]
    exact hN
  · exact absNorm_goodPart_coprime K m 𝔞.1
  · obtain ⟨𝔞, h0, _, _, hfr, hbad⟩ := 𝔞
    have hgood : goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine eq_mul_inv_of_mul_eq ?_
    rw [← frobeniusIdeal_mul K L (goodPart_ne_bot K m 𝔞) h𝔟, hgood, hfr]
  · exact mul_ne_zero 𝔠.2.1 h𝔟
  · obtain ⟨𝔠, h0, hN, _, _⟩ := 𝔠
    rw [map_mul Ideal.absNorm]
    exact (Nat.le_div_iff_mul_le hNb).mp hN
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    intro 𝔭 h𝔭
    rw [normalizedFactors_mul h0 h𝔟, Multiset.mem_add] at h𝔭
    rcases h𝔭 with h𝔭 | h𝔭
    · haveI : 𝔭.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor _ h𝔭)
      exact unramifiedIn_of_coprime_absNorm K L m 𝔭
        (prime_of_normalized_factor _ h𝔭).ne_zero
        (coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭)
    · exact hbU 𝔭 h𝔭
  · obtain ⟨𝔠, h0, _, _, hfr⟩ := 𝔠
    rw [frobeniusIdeal_mul K L h0 h𝔟, hfr, inv_mul_cancel_right]
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    exact badPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭) hbn
  · rintro ⟨𝔞, h0, _, _, _, hbad⟩
    apply Subtype.ext
    simp only
    rw [← hbad, goodPart_mul_badPart K m 𝔞 h0]
  · rintro ⟨𝔠, h0, _, hcop, _⟩
    apply Subtype.ext
    simp only
    exact goodPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭) hbn

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]

open UniqueFactorizationMonoid in
/-- The "bad-supported" ideals of norm `≤ N`: nonzero, with every prime factor unramified in `L`
and of norm not coprime to `m`. -/
private def IsBadPart (N : ℕ) (𝔟 : Ideal (𝓞 K)) : Prop :=
  𝔟 ≠ ⊥ ∧ (∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭 ∧ ¬(Ideal.absNorm 𝔭).Coprime m) ∧
    Ideal.absNorm 𝔟 ≤ N

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in
/-- The bad-supported ideals of norm `≤ N` form a finite set: they are a subset of the (finitely
many) ideals of norm `≤ N`. -/
private theorem finite_isBadPart (N : ℕ) : {𝔟 : Ideal (𝓞 K) | IsBadPart K L m N 𝔟}.Finite :=
  (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N).subset fun _ h𝔟 ↦ h𝔟.2.2

open UniqueFactorizationMonoid in
/-- The L2 fibre subtype at `g` is finite (subset of all ideals of norm `≤ N`). -/
private instance finite_L2 (g : Gal(L/K)) (N : ℕ) :
    Finite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
      (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} := by
  haveI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ N} :=
    (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N).to_subtype
  exact Finite.of_injective (β := {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ N})
    (fun 𝔞 ↦ ⟨𝔞.1, 𝔞.2.2.1⟩)
    (fun _ _ hab ↦ Subtype.ext (by simpa using hab))

omit [FiniteDimensional K L] [NeZero m] [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
/-- **The partition (Sharifi 7.2.2 step B).** The L2 fibre count at `g` is the sum over the finite
bad-part set of the per-bad-part fibre counts. The fibration is `𝔞 ↦ badPart 𝔞`
(`Equiv.sigmaFiberEquiv` + `Nat.card_sigma`); membership `badPart 𝔞 ∈ B_N` uses
`badPart_ne_bot`/`mem_factors_badPart` and `N(badPart) ∣ N𝔞`. -/
private theorem card_L2_eq_sum_fibres (g : Gal(L/K)) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobeniusIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟} := by
  classical
  set L2 := {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
    (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
  have hbadmem : ∀ 𝔞 : L2, IsBadPart K L m N (badPart K m 𝔞.1) := by
    rintro ⟨𝔞, h0, hN, hU, _⟩
    refine ⟨badPart_ne_bot K m 𝔞, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
    · exact ⟨hU 𝔭 (mem_factors_badPart K m h𝔭).1, (mem_factors_badPart K m h𝔭).2⟩
    · have hdvd : badPart K m 𝔞 ∣ 𝔞 := by
        rw [badPart]
        conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
        exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (fun h ↦ h0 (Ideal.absNorm_eq_zero_iff.mp h)))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))) hN
  set F : L2 → (finite_isBadPart K L m N).toFinset :=
    fun 𝔞 ↦ ⟨badPart K m 𝔞.1, (finite_isBadPart K L m N).mem_toFinset.mpr (hbadmem 𝔞)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv F).symm, Nat.card_sigma,
    ← Finset.sum_coe_sort (finite_isBadPart K L m N).toFinset]
  refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2,
        Subtype.ext_iff.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩,
        Subtype.ext y.2.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

open UniqueFactorizationMonoid nonZeroDivisors in
/-- **The L2 count as a sum of norm-residue counts.** Chaining the partition
(`card_L2_eq_sum_fibres`), the per-bad-part bijection (`card_fibre_eq_card_good_fibre`), and the
good-fibre↔residue dictionary (`card_good_fibre_eq_card_residue`): the L2 fibre count at `g` is the
sum over the finite bad-part set of the norm-residue counts of modulus `m` at residue
`autToPow (g · Frob(𝔟)⁻¹)`, each up to norm `⌊N / N𝔟⌋`. -/
private theorem card_L2_eq_sum_residue {ζ : L} (hζ : IsPrimitiveRoot ζ m) (g : Gal(L/K)) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          Nat.card {I : (Ideal (𝓞 K))⁰ //
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
              ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m))
                = ((hζ.autToPow K (g * (frobeniusIdeal K L 𝔟)⁻¹) : (ZMod m)ˣ) : ZMod m)} := by
  rw [card_L2_eq_sum_fibres K L m g N]
  refine Finset.sum_congr rfl fun 𝔟 h𝔟 ↦ ?_
  rw [Set.Finite.mem_toFinset] at h𝔟
  obtain ⟨h0, hbfac, _⟩ := h𝔟
  rw [card_fibre_eq_card_good_fibre K L m g N h0 (fun 𝔭 h ↦ (hbfac 𝔭 h).1)
      (fun 𝔭 h ↦ (hbfac 𝔭 h).2),
    card_good_fibre_eq_card_residue K L m hζ (g * (frobeniusIdeal K L 𝔟)⁻¹) (N / Ideal.absNorm 𝔟)]

end FibrePartition

section L2Assembly

/-! ### The κ-uniformity input: realizing the cyclotomic-character image as norm residues

To apply the ICC κ-uniform count (`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform`) we
must produce its Fourier-decay hypothesis `hF`, which the ICC producer
`tendsto_sum_char_mul_cardNormLeResidue_div_of_realized` derives from the **realizer hypothesis**
`hS`: every element of the residue subgroup `S` is the norm residue `(N𝔟 mod m)` of some nonzero
ideal `𝔟`. We take `S = range (autToPow)` (the image of the cyclotomic character) and prove `hS` via
the coprime-restricted Frobenii-generation theorem
`subgroup_eq_top_of_forall_frobenius_mem_of_coprime`
(CNR): the set `R` of realized residues is a subgroup, and its `autToPow`-preimage contains the
Frobenius of every coprime-norm unramified prime (`autToPow_frobeniusClass_out`), hence is `⊤`, so
every `autToPow`-value is realized. -/

open nonZeroDivisors in
/-- The **realized-residue subgroup** `R ≤ (ℤ/m)ˣ`: the residues `a` that are the norm residue
`(N𝔟 mod m)` of some nonzero ideal `𝔟` of `𝓞 K`. A genuine subgroup: `1` is realized by `⊤`
(`N⊤ = 1`), products by ideal products (`absNorm_mul`), and inverses by the finite-order power
`𝔟^{ord a − 1}` (so `N(𝔟^{ord a − 1}) ↦ a^{ord a − 1} = a⁻¹`). -/
private noncomputable def realizedResidues (K : Type*) [Field K] [NumberField K] (m : ℕ)
    [NeZero m] : Subgroup (ZMod m)ˣ where
  carrier := {a : (ZMod m)ˣ | ∃ 𝔟 : (Ideal (𝓞 K))⁰,
    ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m)}
  one_mem' := ⟨1, by
    rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Units.val_one]⟩
  mul_mem' := by
    rintro a b ⟨𝔟₁, h₁⟩ ⟨𝔟₂, h₂⟩
    exact ⟨𝔟₁ * 𝔟₂, by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, h₁, h₂, Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨𝔟, h⟩
    refine ⟨𝔟 ^ (orderOf a - 1), ?_⟩
    have hpow : ((𝔟 ^ (orderOf a - 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
        = (𝔟 : Ideal (𝓞 K)) ^ (orderOf a - 1) := by push_cast; ring
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
    rw [hpow, map_pow, Nat.cast_pow, h, hinv, Units.val_pow_eq_pow_val]

open nonZeroDivisors in
/-- **Every cyclotomic-character value is a realized norm residue.** The image
`range (hζ.autToPow K)` is contained in the realized-residue subgroup `realizedResidues K m`:
applying the coprime-restricted Frobenii-generation
`subgroup_eq_top_of_forall_frobenius_mem_of_coprime`
to `H = comap (autToPow) R` (which contains every coprime-norm unramified prime's Frobenius, since
`autToPow_frobeniusClass_out` realizes it as `N𝔭 mod m` with the prime `𝔭` itself as the realizer)
forces `H = ⊤`, i.e. every `autToPow`-value lies in `R`. -/
private theorem autToPow_range_le_realizedResidues
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    (hζ.autToPow K).range ≤ realizedResidues K m := by
  set R := realizedResidues K m with hR
  set H := Subgroup.comap (hζ.autToPow K) R with hH
  have hHtop : H = ⊤ := by
    refine subgroup_eq_top_of_forall_frobenius_mem_of_coprime K L m H
      (fun 𝔭 h𝔭p h𝔭ne h𝔭unr h𝔭cop ↦ ?_)
    haveI := h𝔭p
    rw [hH, Subgroup.mem_comap, autToPow_frobeniusClass_out K L m hζ 𝔭 h𝔭unr h𝔭cop]
    exact ⟨⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭ne⟩, by rw [ZMod.coe_unitOfCoprime]⟩
  intro a ha
  obtain ⟨g, rfl⟩ := ha
  have : g ∈ H := hHtop ▸ Subgroup.mem_top g
  rwa [hH, Subgroup.mem_comap] at this

open nonZeroDivisors in
/-- The **realizer hypothesis** `hS` for `S = range (hζ.autToPow K)`, in the exact shape consumed by
the ICC producer `tendsto_sum_char_mul_cardNormLeResidue_div_of_realized`: every residue in the
cyclotomic-character image is the norm residue of some nonzero ideal. -/
private theorem realizes_autToPow_range
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ∀ a ∈ (hζ.autToPow K).range, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m) :=
  fun _ ha ↦ autToPow_range_le_realizedResidues K L m hζ ha

/-! ### The bad-part Euler tail bound

The L2 error assembly sums per-bad-part residue counts over the finite bad-part set. The error
control reduces to bounding `∑_{𝔟 ∈ badFinset N} (N𝔟)^e` for a negative real exponent `e`, uniformly
in `N`. Since every bad-supported `𝔟` factors as `∏_{𝔭 ∈ P} 𝔭^{e_𝔭}` over the **fixed finite**
bad-prime set `P` (`finite_badPrimes`), the sum injects into the exponent vectors
`P → {0,…,⌊log₂ N⌋}`
and the product-of-sums expansion (`Finset.prod_sum`) bounds it by the convergent geometric Euler
product `∏_{𝔭 ∈ P} (1 − (N𝔭)^e)⁻¹` (each factor `< 1` since `N𝔭 ≥ 2` and `e < 0`). -/

/-- `a ^ (count a s)` divides `s.prod`: the `count a s` copies of `a` form a sub-multiset of `s`. -/
private theorem pow_count_dvd_prod {α : Type*} [CommMonoid α] [DecidableEq α] (a : α)
    (s : Multiset α) : a ^ s.count a ∣ s.prod :=
  (Multiset.prod_replicate (s.count a) a) ▸
    Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)

/-- A nonzero ideal `𝔠` whose normalized factors all lie in a finite set `P` factors as
`𝔠 = ∏_{𝔭 ∈ P} 𝔭 ^ count 𝔭`, the count being its multiplicity in `normalizedFactors 𝔠`. -/
private theorem prod_pow_count_normalizedFactors_eq (K : Type*) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) {𝔠 : Ideal (𝓞 K)} (h0 : 𝔠 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, 𝔭 ∈ P) :
    𝔠 = ∏ 𝔭 ∈ P, 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔠).count 𝔭 := by
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
  rw [Finset.prod_multiset_count]
  refine Finset.prod_subset (fun 𝔭 h ↦ hP 𝔭 (Multiset.mem_toFinset.mp h)) ?_
  intro 𝔭 _ hnotin
  rw [Multiset.count_eq_zero.mpr (fun h ↦ hnotin (Multiset.mem_toFinset.mpr h)), pow_zero]

/-- The multiplicity of a nonzero prime `𝔭` in a nonzero ideal `𝔟` of norm `≤ N` is at most
`Nat.log 2 N`: `𝔭 ^ count ∣ 𝔟` forces `2 ^ count ≤ N𝔭 ^ count ≤ N𝔟 ≤ N`. -/
private theorem count_normalizedFactors_le_log {K : Type*} [Field K] [NumberField K]
    {𝔭 𝔟 : Ideal (𝓞 K)} (h𝔭p : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) (hb0 : 𝔟 ≠ ⊥) {N : ℕ}
    (hbN : Ideal.absNorm 𝔟 ≤ N) :
    (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ≤ Nat.log 2 N := by
  have hk : 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ∣ 𝔟 := by
    have hd := pow_count_dvd_prod 𝔭 (UniqueFactorizationMonoid.normalizedFactors 𝔟)
    rwa [Ideal.prod_normalizedFactors_eq_self hb0] at hd
  have hN𝔭2 : 2 ≤ Ideal.absNorm 𝔭 := by
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭p.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭0 (Ideal.absNorm_eq_zero_iff.mp h)
    omega
  have hb0' : Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hdvd : Ideal.absNorm 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭
      ∣ Ideal.absNorm 𝔟 := by
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hk); rwa [map_pow] at this
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hN𝔭2 _)
    (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0') hdvd) hbN))

/-- The real `e`-power of the norm of a nonzero ideal `𝔟` supported on `P` distributes over the
prime factorization: `(N𝔟)^e = ∏_{𝔭 ∈ P} ((N𝔭)^e) ^ count 𝔭` (product over `P.attach`). -/
private theorem absNorm_rpow_eq_prod_attach_count (K : Type*) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) {𝔟 : Ideal (𝓞 K)} (h0 : 𝔟 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) (e : ℝ) :
    (Ideal.absNorm 𝔟 : ℝ) ^ e = ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1 : ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭.1 := by
  have hNprod : Ideal.absNorm 𝔟 =
      ∏ 𝔭 ∈ P, (Ideal.absNorm 𝔭) ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 := by
    conv_lhs => rw [prod_pow_count_normalizedFactors_eq K P h0 hP, map_prod]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [map_pow]
  rw [Finset.prod_attach P
    (fun 𝔭 ↦ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭), hNprod]
  push_cast
  rw [← Real.finsetProd_rpow P _ (fun 𝔭 _ ↦ by positivity) e]
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭 : ℝ)) _,
    ← Real.rpow_natCast (((Ideal.absNorm 𝔭 : ℝ)) ^ e) _,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]

/-- **The bad-part Euler bound** (negative-exponent geometry-of-numbers tail). For a finite set `P`
of nonzero primes and a finite set `BF` of ideals each nonzero, supported on `P`
(`∀ 𝔭 ∈ normalizedFactors 𝔟, 𝔭 ∈ P`), and of norm `≤ N`, if every `(N𝔭)^e < 1` (`𝔭 ∈ P`), then
`∑_{𝔟 ∈ BF} (N𝔟)^e ≤ ∏_{𝔭 ∈ P} (1 − (N𝔭)^e)⁻¹`. Proof: each `𝔟 = ∏_{𝔭 ∈ P} 𝔭^{count 𝔭}`
(`Ideal.prod_normalizedFactors_eq_self` + `Finset.prod_multiset_count`), so `(N𝔟)^e =
∏_{𝔭} ((N𝔭)^e)^{count 𝔭}`; the count map `𝔟 ↦ (count 𝔭)_{𝔭 ∈ P}` is injective into the bounded
exponent vectors (`count 𝔭 ≤ ⌊log₂ N⌋` since `𝔭^{count} ∣ 𝔟` and `N𝔭 ≥ 2`), and `Finset.prod_sum`
turns `∏_𝔭 ∑_{k ≤ ⌊log₂ N⌋} ((N𝔭)^e)^k` into a sum over those vectors dominating the `BF`-sum; the
geometric partial sum is `≤ (1 − (N𝔭)^e)⁻¹` (`geom_sum_mul`). -/
private theorem sum_rpow_le_euler_prod (K : Type*) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) (hPprime : ∀ 𝔭 ∈ P, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥)
    (N : ℕ) (BF : Finset (Ideal (𝓞 K)))
    (hBF : ∀ 𝔟 ∈ BF, 𝔟 ≠ ⊥ ∧
      (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) ∧ Ideal.absNorm 𝔟 ≤ N)
    (e : ℝ) (hxlt : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
  classical
  set Kn := Nat.log 2 N with hKn
  have hx0 : ∀ 𝔭 ∈ P, (0 : ℝ) ≤ ((Ideal.absNorm 𝔭 : ℝ)) ^ e :=
    fun 𝔭 _ ↦ Real.rpow_nonneg (by positivity) e
  set cnt : Ideal (𝓞 K) → ((𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) :=
    fun 𝔟 𝔭 _ ↦ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 with hcnt
  set F : ((𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) → ℝ :=
    fun g ↦ ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1 : ℝ)) ^ e) ^ (g 𝔭.1 𝔭.2) with hF
  have hterm : ∀ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e = F (cnt 𝔟) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 h𝔟
    simpa only [hF, hcnt] using absNorm_rpow_eq_prod_attach_count K P hb0 hbP e
  have hmaps : ∀ 𝔟 ∈ BF, cnt 𝔟 ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, hbN⟩ := hBF 𝔟 h𝔟
    rw [Finset.mem_pi]; intro 𝔭 h𝔭
    rw [hcnt]; simp only; rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨h𝔭p, h𝔭0⟩ := hPprime 𝔭 h𝔭
    exact count_normalizedFactors_le_log h𝔭p h𝔭0 hb0 hbN
  have hinj : Set.InjOn cnt BF := by
    intro 𝔞 ha 𝔟 hb hcnteq
    obtain ⟨ha0, haP, _⟩ := hBF 𝔞 ha
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 hb
    have hcc : ∀ 𝔭 ∈ P, (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭
        = (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 :=
      fun 𝔭 h𝔭 ↦ congrFun (congrFun hcnteq 𝔭) h𝔭
    rw [prod_pow_count_normalizedFactors_eq K P ha0 haP,
      prod_pow_count_normalizedFactors_eq K P hb0 hbP]
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hcc 𝔭 h𝔭]
  calc ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      = ∑ 𝔟 ∈ BF, F (cnt 𝔟) := Finset.sum_congr rfl hterm
    _ = ∑ g ∈ BF.image cnt, F g := (Finset.sum_image (fun a ha b hb ↦ hinj ha hb)).symm
    _ ≤ ∑ g ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)), F g := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ ↦
          Finset.prod_nonneg fun 𝔭 _ ↦ pow_nonneg (hx0 𝔭.1 𝔭.2) _)
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨𝔟, h𝔟, rfl⟩ := hg
        exact hmaps 𝔟 h𝔟
    _ = ∏ 𝔭 ∈ P, ∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k := by
        rw [Finset.prod_sum P (fun _ ↦ Finset.range (Kn + 1))
          (fun 𝔭 k ↦ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)]
    _ ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
        refine Finset.prod_le_prod
          (fun 𝔭 h𝔭 ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (hx0 𝔭 h𝔭) k) (fun 𝔭 h𝔭 ↦ ?_)
        have h1x : 0 < 1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e := by have := hxlt 𝔭 h𝔭; linarith
        have hkey := geom_sum_mul (((Ideal.absNorm 𝔭 : ℝ)) ^ e) (Kn + 1)
        have hxK : (0 : ℝ) ≤ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ (Kn + 1) := pow_nonneg (hx0 𝔭 h𝔭) _
        have hmul : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)
            = 1 - (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ (Kn + 1) := by nlinarith [hkey]
        have hle : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e) ≤ 1 := by rw [hmul]; linarith
        rw [← le_div_iff₀ h1x] at hle; rwa [one_div] at hle

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
/-- The finite **bad-part set** `badFinset N = {𝔟 : IsBadPart}` grows with the norm bound `N`. -/
private theorem badFinset_subset_of_le {N M : ℕ} (hNM : N ≤ M) :
    (finite_isBadPart K L m N).toFinset ⊆ (finite_isBadPart K L m M).toFinset := by
  intro 𝔟 h
  rw [Set.Finite.mem_toFinset] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.trans hNM⟩

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
/-- The bad-part Euler bound specialised to `BF = badFinset N`, `P = badPrimes`: for a negative
exponent `e` (more precisely `(N𝔭)^e < 1` on the finite bad-prime set), the bad-part norm sum is
bounded by the geometric Euler product over the bad primes, **uniformly in `N`**. -/
private theorem sum_rpow_badFinset_le (N : ℕ) (e : ℝ)
    (hxlt : ∀ 𝔭 ∈ (finite_badPrimes K m).toFinset, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ (finite_badPrimes K m).toFinset, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
  refine sum_rpow_le_euler_prod K (finite_badPrimes K m).toFinset (fun 𝔭 h𝔭 ↦ ?_) N _
    (fun 𝔟 h𝔟 ↦ ?_) e hxlt
  · rw [Set.Finite.mem_toFinset] at h𝔭; exact ⟨h𝔭.1, h𝔭.2.1⟩
  · rw [Set.Finite.mem_toFinset] at h𝔟
    refine ⟨h𝔟.1, fun 𝔭 h𝔭 ↦ ?_, h𝔟.2.2⟩
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    rw [Set.Finite.mem_toFinset]
    exact ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero, (h𝔟.2.1 𝔭 h𝔭).2⟩

open nonZeroDivisors in
/-- **(C) The `g`-uniform per-residue ideal count.** Combining the ICC κ-uniform count
(`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform`) at the subgroup `S = range autToPow`
with its Fourier-decay hypothesis `hF` discharged by the ICC producer
(`tendsto_sum_char_mul_cardNormLeResidue_div_of_realized`) fed the realizer hypothesis
(`realizes_autToPow_range`): there is one pair `(κ₀, C₀)` so that for every residue
`a ∈ range autToPow` and every `N ≥ 1`, the count of nonzero ideals with `N(I) ≤ N` and
`N(I) ≡ a (mod m)` is `κ₀·N + O(N^{1−1/d})`. The residues `autToPow (g·Frob𝔟⁻¹)` arising in the L2
sum all lie in this range, so the same `(κ₀, C₀)` governs every good-fibre count. -/
private theorem exists_kappa_uniform {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ∃ κ₀ C₀ : ℝ, ∀ a ∈ (hζ.autToPow K).range, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m)} : ℝ)
          - κ₀ * N|
        ≤ C₀ * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
  exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform K m (hζ.autToPow K).range
    (fun χ hχ ↦ tendsto_sum_char_mul_cardNormLeResidue_div_of_realized K m (hζ.autToPow K).range
      (realizes_autToPow_range K L m hζ) χ hχ)

/-- **Per-bad-part floor→real-division error transfer** (real-arithmetic kernel of the L2 error
assembly). Given the `g`-uniform residue-count estimate `heff` for the integer window `⌊N/Nb⌋`
(`Nb := N𝔟 ∈ [1, N]`), the error against the *real* target `κ₀·(N/Nb)` is controlled by the
real-power tail `C₀·N^α·Nb^{e₂}` plus the floor slack `|κ₀|`, where `α = -e₂`. The two extra
pieces are: the floor-rounding slack `N/Nb − ⌊N/Nb⌋ ∈ [0, 1]` (triangle inequality), and the
window-power bound `⌊N/Nb⌋^α ≤ (N/Nb)^α = N^α·Nb^{e₂}`. -/
private theorem abs_sub_kappa_mul_div_le {N Nb : ℕ} {RCb κ₀ C₀ α e₂ : ℝ} (hNb : 0 < Nb)
    (hαnn : 0 ≤ α) (hαe₂ : α = -e₂) (hC₀nn : 0 ≤ C₀)
    (heff : |RCb - κ₀ * ((N / Nb : ℕ) : ℝ)| ≤ C₀ * ((N / Nb : ℕ) : ℝ) ^ α) :
    |RCb - κ₀ * ((N : ℝ) / (Nb : ℝ))| ≤ C₀ * (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ + |κ₀| := by
  have hbposR : (0 : ℝ) < (Nb : ℝ) := by exact_mod_cast hNb
  have hWle : ((N / Nb : ℕ) : ℝ) ≤ (N : ℝ) / (Nb : ℝ) := by
    rw [le_div_iff₀ hbposR]; exact_mod_cast Nat.div_mul_le_self N Nb
  have hWslack : (N : ℝ) / (Nb : ℝ) - ((N / Nb : ℕ) : ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hbposR]
    have hlt : N < (N / Nb + 1) * Nb := by
      have hm := Nat.mod_lt N hNb; have hdm := Nat.div_add_mod N Nb
      rw [add_mul, one_mul, mul_comm]; omega
    have : (N : ℝ) < ((N / Nb : ℕ) + 1) * (Nb : ℝ) := by exact_mod_cast hlt
    nlinarith [this]
  have hpow_le : ((N / Nb : ℕ) : ℝ) ^ α ≤ (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ := by
    have heq : (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ = ((N : ℝ) / (Nb : ℝ)) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg N) hbposR.le, div_eq_mul_inv]
      congr 1
      rw [hαe₂, Real.rpow_neg hbposR.le, inv_inv]
    rw [heq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hWle hαnn
  calc |RCb - κ₀ * ((N : ℝ) / (Nb : ℝ))|
      ≤ |RCb - κ₀ * ((N / Nb : ℕ) : ℝ)|
        + |κ₀ * ((N / Nb : ℕ) : ℝ) - κ₀ * ((N : ℝ) / (Nb : ℝ))| := by
        simpa using abs_add_le (RCb - κ₀ * ((N / Nb : ℕ) : ℝ))
          (κ₀ * ((N / Nb : ℕ) : ℝ) - κ₀ * ((N : ℝ) / (Nb : ℝ)))
    _ ≤ C₀ * ((N / Nb : ℕ) : ℝ) ^ α + |κ₀| * 1 := by
        gcongr
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> [linarith [hWle]; linarith [hWslack]]
    _ ≤ C₀ * ((N : ℝ) ^ α * (Nb : ℝ) ^ e₂) + |κ₀| := by rw [mul_one]; gcongr
    _ = C₀ * (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ + |κ₀| := by ring

/-- **The bad-part inverse-norm tail bound.** With `e₂ = 1/d − 1 < 0`, the bad-part partial sum
`T_N = ∑_{𝔟 ∈ badFinset N} (N𝔟)⁻¹` converges to `T = ⨆_N T_N` with tail
`T − T_N ≤ N^{−1/d}·E₂`, where `E₂` bounds the `e₂`-Euler sum (`hEuler`). On the difference set
`badFinset M ∖ badFinset N` (`N ≤ M`) each `N𝔟 > N`, so `(N𝔟)⁻¹ = (N𝔟)^{e₂}·(N𝔟)^{−1/d} ≤
N^{−1/d}·(N𝔟)^{e₂}`; summing and using `hEuler` gives `T_M − T_N ≤ N^{−1/d}·E₂` for all `M`. -/
private theorem ciSup_sum_inv_absNorm_sub_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {d : ℕ} {e₂ E₂ : ℝ} (he₂ : e₂ = (d : ℝ)⁻¹ - 1)
    (hE₂nn : 0 ≤ E₂)
    (hEuler : ∀ M : ℕ, ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset,
        ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂)
    (N : ℕ) (hN1 : 1 ≤ N) :
    (⨆ M : ℕ, ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹)
        - ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹
      ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ := by
  set Tfun : ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹ with hTfun
  have hTmono : Monotone Tfun := fun N M hNM ↦
    Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_of_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  have hNrpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [sub_le_iff_le_add]
  refine ciSup_le fun M ↦ ?_
  rcases le_or_gt N M with hNM | hMN
  · have hsub : (finite_isBadPart K L m N).toFinset ⊆ (finite_isBadPart K L m M).toFinset :=
      badFinset_subset_of_le K L m hNM
    have hdiff : Tfun M - Tfun N
        = ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset \ (finite_isBadPart K L m N).toFinset,
            ((Ideal.absNorm 𝔟 : ℝ))⁻¹ := by
      simp only [hTfun]
      rw [sub_eq_iff_eq_add', ← Finset.sum_sdiff hsub, add_comm]
    have hperb : ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset \ (finite_isBadPart K L m N).toFinset,
          ((Ideal.absNorm 𝔟 : ℝ))⁻¹
        ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) *
          ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun 𝔟 h𝔟 ↦ ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun 𝔟 _ _ ↦ mul_nonneg hNrpow_nn (Real.rpow_nonneg (by positivity) _)))
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨hin, hnotin⟩ := h𝔟
      have hb0 : Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hin.1 (Ideal.absNorm_eq_zero_iff.mp h)
      have hNb : N < Ideal.absNorm 𝔟 := by
        by_contra h; push Not at h; exact hnotin ⟨hin.1, hin.2.1, h⟩
      have hbposR : (0 : ℝ) < (Ideal.absNorm 𝔟 : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hb0
      have hNbR : (N : ℝ) ≤ (Ideal.absNorm 𝔟 : ℝ) := by exact_mod_cast hNb.le
      have hsplit : (Ideal.absNorm 𝔟 : ℝ)⁻¹
          = (Ideal.absNorm 𝔟 : ℝ) ^ e₂ * (Ideal.absNorm 𝔟 : ℝ) ^ (-(d : ℝ)⁻¹) := by
        rw [← Real.rpow_add hbposR, he₂,
          (by ring : ((d : ℝ)⁻¹ - 1) + (-(d : ℝ)⁻¹) = -1), Real.rpow_neg_one]
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN1) hNbR (neg_nonpos.mpr (by positivity)))
        (le_of_lt (Real.rpow_pos_of_pos hbposR _))
    have : Tfun M - Tfun N ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ :=
      hdiff ▸ le_trans hperb (mul_le_mul_of_nonneg_left (hEuler M) hNrpow_nn)
    linarith
  · have : Tfun M ≤ Tfun N := hTmono hMN.le
    nlinarith [mul_nonneg hNrpow_nn hE₂nn]

/-- **The bad-part finset cardinality bound** `|badFinset N| ≤ N^α·E₂` (with `α = -e₂`). Each
`𝔟 ∈ badFinset N` has `N𝔟 ≤ N`, so `1 = (N𝔟)^α·(N𝔟)^{e₂} ≤ N^α·(N𝔟)^{e₂}`; summing the constant
`1` over the finset and bounding by the `e₂`-Euler sum `E₂` (`hsumE₂`) gives the result. -/
private theorem card_finite_isBadPart_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {α e₂ E₂ : ℝ} (hαnn : 0 ≤ α) (hαe₂ : α = -e₂)
    (N : ℕ) (hNα_nn : 0 ≤ (N : ℝ) ^ α)
    (hsumE₂ : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂) :
    (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) ≤ (N : ℝ) ^ α * E₂ := by
  calc (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ)
      = ∑ _𝔟 ∈ (finite_isBadPart K L m N).toFinset, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by
        refine Finset.sum_le_sum fun 𝔟 h𝔟 ↦ ?_
        rw [Set.Finite.mem_toFinset] at h𝔟
        have hbpos : 0 < Ideal.absNorm 𝔟 :=
          Nat.pos_of_ne_zero fun h ↦ h𝔟.1 (Ideal.absNorm_eq_zero_iff.mp h)
        have hbposR : (0 : ℝ) < (Ideal.absNorm 𝔟 : ℝ) := by exact_mod_cast hbpos
        have hbNR : (Ideal.absNorm 𝔟 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h𝔟.2.2
        have h1eq : (1 : ℝ) = (Ideal.absNorm 𝔟 : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by
          rw [← Real.rpow_add hbposR, hαe₂, neg_add_cancel, Real.rpow_zero]
        rw [h1eq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbposR.le hbNR hαnn)
          (Real.rpow_pos_of_pos hbposR _).le
    _ = (N : ℝ) ^ α * ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ α * E₂ := mul_le_mul_of_nonneg_left hsumE₂ hNα_nn

/-! ### The final error assembly

With the `g`-uniform per-residue constants `(κ₀, C₀)` (`exists_kappa_uniform`) and the uniform
bad-part Euler bounds (`sum_rpow_badFinset_le`), the L2 fibre count
`count_g(N) = ∑_{𝔟 ∈ badFinset N} RC(autToPow(g·Frob𝔟⁻¹), ⌊N/N𝔟⌋)` (`card_L2_eq_sum_residue`) is
estimated by a triangle inequality into three pieces, each `O(N^{1−1/d})`:
* the per-bad-part effective errors `∑_𝔟 |RC − κ₀·⌊N/N𝔟⌋|`, bounded via `(κ₀, C₀)`;
* the floor-rounding slack `κ₀·∑_𝔟 (⌊N/N𝔟⌋ − N/N𝔟)`, each term in `[−1,0]`;
* the bad-part tail `κ₀·N·(T − T_N)`, where `T = ⨆_N ∑_{𝔟 ∈ badFinset N} (N𝔟)⁻¹` and the tail
  `T − T_N ≤ N^{−1/d}·E₂` is read off the Euler bound at exponent `1/d − 1` on the difference set.
The leading constant is `κ = κ₀·T`, `g`-independent. This needs `d ≥ 2` so that `1/d − 1 < 0` and
the Euler products converge; the `d = 1` (`K = ℚ`) case has an **empty** bad-prime set
(`badFinset N = {⊤}`) and is handled separately. -/

open UniqueFactorizationMonoid nonZeroDivisors in
/-- **The L2 fibre bound, `d ≥ 2` branch.** The bad-part Euler tail converges. -/
private theorem card_fibre_bound_two_le {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d : ℕ := Module.finrank ℚ K
  set α : ℝ := 1 - (d : ℝ)⁻¹ with hα
  set e₂ : ℝ := (d : ℝ)⁻¹ - 1 with he₂
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by lia)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he₂neg : e₂ < 0 := by
    have hle : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by gcongr
    rw [he₂]; linarith [hle, (by norm_num : (2 : ℝ)⁻¹ < 1)]
  have hαnn : 0 ≤ α := by rw [hα]; linarith [he₂neg, he₂]
  have hαe₂ : α = -e₂ := by rw [hα, he₂]; ring
  set P : Finset (Ideal (𝓞 K)) := (finite_badPrimes K m).toFinset with hP
  have hN𝔭2 : ∀ 𝔭 ∈ P, (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
    intro 𝔭 h𝔭
    rw [hP, Set.Finite.mem_toFinset] at h𝔭
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast (show 2 ≤ Ideal.absNorm 𝔭 by lia)
  have hxlt : ∀ e : ℝ, e < 0 → ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1 := by
    intro e he 𝔭 h𝔭
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hN𝔭2 𝔭 h𝔭]) he
  have hxlt1 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ (-1 : ℝ) < 1 := hxlt _ (by norm_num)
  have hxlt2 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e₂ < 1 := hxlt _ he₂neg
  set E₁ : ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ (-1 : ℝ))⁻¹
  set E₂ : ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e₂)⁻¹ with hE₂
  obtain ⟨κ₀, C₀, hunif⟩ := exists_kappa_uniform K L m hζ
  set Tfun : ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹ with hTfun
  have hTfun_eq : ∀ N, Tfun N
      = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ (-1 : ℝ) := by
    intro N
    rw [hTfun]; refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hTbdd : ∀ N, Tfun N ≤ E₁ := fun N ↦ by
    rw [hTfun_eq N]; exact sum_rpow_badFinset_le K L m N (-1) hxlt1
  have hTmono : Monotone Tfun := by
    intro N M hNM
    exact Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_of_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  set T : ℝ := ⨆ N, Tfun N
  have hTbddAbove : BddAbove (Set.range Tfun) := ⟨E₁, fun y ⟨N, hN⟩ ↦ hN ▸ hTbdd N⟩
  have hTfun_le_T : ∀ N, Tfun N ≤ T := fun N ↦ le_ciSup hTbddAbove N
  have hE₂nn : 0 ≤ E₂ := by
    rw [hE₂]; refine Finset.prod_nonneg fun 𝔭 h𝔭 ↦ ?_
    have := hxlt2 𝔭 h𝔭; positivity
  have htail : ∀ N : ℕ, 1 ≤ N → T - Tfun N ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ := fun N hN1 ↦
    ciSup_sum_inv_absNorm_sub_le K L m he₂ hE₂nn
      (fun M ↦ sum_rpow_badFinset_le K L m M e₂ hxlt2) N hN1
  refine ⟨κ₀ * T, (C₀ + 2 * |κ₀|) * E₂, fun g N hN1 ↦ ?_⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNα_nn : (0 : ℝ) ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [card_L2_eq_sum_residue K L m hζ g N, Nat.cast_sum]
  set a : Ideal (𝓞 K) → (ZMod m)ˣ :=
    fun 𝔟 ↦ hζ.autToPow K (g * (frobeniusIdeal K L 𝔟)⁻¹)
  set RC : Ideal (𝓞 K) → ℝ := fun 𝔟 ↦
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
      ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m)) = ((a 𝔟 : (ZMod m)ˣ) : ZMod m)} : ℝ)
  change |(∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N : ℝ)| ≤ _
  have hamem : ∀ 𝔟, a 𝔟 ∈ (hζ.autToPow K).range := fun 𝔟 ↦ ⟨_, rfl⟩
  have hC₀nn : 0 ≤ C₀ := by
    have h := hunif 1 (one_mem _) 1 (le_refl 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hbadmem : ∀ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
      𝔟 ≠ ⊥ ∧ Ideal.absNorm 𝔟 ≤ N := fun 𝔟 h𝔟 ↦ by
    rw [Set.Finite.mem_toFinset] at h𝔟; exact ⟨h𝔟.1, h𝔟.2.2⟩
  have hperbad : ∀ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
      |RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))|
        ≤ C₀ * (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ + |κ₀| := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbN⟩ := hbadmem 𝔟 h𝔟
    have hbpos : 0 < Ideal.absNorm 𝔟 :=
      Nat.pos_of_ne_zero fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact abs_sub_kappa_mul_div_le hbpos hαnn hαe₂ hC₀nn
      (hunif (a 𝔟) (hamem 𝔟) _ ((Nat.one_le_div_iff hbpos).mpr hbN))
  have hsum_div : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)
      = (N : ℝ) * Tfun N := by
    rw [hTfun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [div_eq_mul_inv]
  have hsumE₂ : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂ :=
    sum_rpow_badFinset_le K L m N e₂ hxlt2
  have hcard_le : (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) ≤ (N : ℝ) ^ α * E₂ :=
    card_finite_isBadPart_le K L m hαnn hαe₂ N hNα_nn hsumE₂
  have hA : |∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
        (RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)))|
      ≤ (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          |RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))|
        ≤ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
            (C₀ * (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ + |κ₀|) :=
          Finset.sum_le_sum hperbad
      _ = C₀ * (N : ℝ) ^ α * (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
            (Ideal.absNorm 𝔟 : ℝ) ^ e₂)
          + |κ₀| * (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ C₀ * (N : ℝ) ^ α * E₂ + |κ₀| * ((N : ℝ) ^ α * E₂) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hsumE₂ (mul_nonneg hC₀nn hNα_nn))
            (mul_le_mul_of_nonneg_left hcard_le (abs_nonneg _))
      _ = (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) := by ring
  have hB : |κ₀ * ((∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
        (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)) - T * (N : ℝ))|
      ≤ |κ₀| * ((N : ℝ) ^ α * E₂) := by
    rw [hsum_div, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hTrw : (N : ℝ) * Tfun N - T * (N : ℝ) = -((N : ℝ) * (T - Tfun N)) := by ring
    rw [hTrw, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (sub_nonneg.mpr (hTfun_le_T N)))]
    refine le_trans (mul_le_mul_of_nonneg_left (htail N hN1) (Nat.cast_nonneg N)) ?_
    rw [← mul_assoc, hα]
    have hNmul : (N : ℝ) * (N : ℝ) ^ (-(d : ℝ)⁻¹) = (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := by
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNposR, sub_eq_add_neg]
    rw [hNmul]
  have hdecomp : (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N : ℝ)
      = (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))))
        + κ₀ * ((∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)) - T * (N : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hdecomp]
  refine le_trans (abs_add_le _ _) ?_
  have hgoal : (C₀ + 2 * |κ₀|) * E₂ * (N : ℝ) ^ α
      = (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) + |κ₀| * ((N : ℝ) ^ α * E₂) := by ring
  rw [hgoal]
  exact add_le_add hA hB

/-! ### Sub-lemmas for `coprime_absNorm_of_unramified_of_finrank_eq_one` (the `d = 1` branch)

The `d = 1` ramification fact is discharged **K-internally** (no `K ≃ ℚ` transport) via the
different ideal: a rational prime `p ∣ m` (with `m % 4 ≠ 2`) extracted from a non-coprime norm
gives a primitive `p^v`-th root `ζ'` in `𝓞 L`; the Eisenstein identity
`(p) = (ζ' − 1)^{φ(p^v)}` (with `φ(p^v) ≥ 2`) forces `𝔓² ∣ (𝔭)·𝓞 L` for any `𝔓` over `𝔭`,
hence `𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L)`
(`pow_sub_one_dvd_differentIdeal`), contradicting unramifiedness. -/

open _root_.Polynomial _root_.Finset in
/-- **Cyclotomic Eisenstein identity (element level, base-free).** For a primitive `p^(k+1)`-th root
of unity `ζ'` in a domain `A`, the prime `p` is associated to `(ζ' − 1)^{φ(p^{k+1})}` where
`φ(p^{k+1}) = p^k (p − 1)`: evaluating `cyclotomic (p^(k+1)) = ∏_{μ primitive} (X − μ)` at `1` gives
`p = ∏ (1 − μ)`, and each factor `1 − μ` is associated to `ζ' − 1`
(`IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime`). -/
private theorem associated_natCast_sub_one_pow {A : Type*} [CommRing A] [IsDomain A] {p k : ℕ}
    [hp : Fact p.Prime] {ζ' : A} (hζ' : IsPrimitiveRoot ζ' (p ^ (k + 1))) :
    Associated (p : A) ((ζ' - 1) ^ (p ^ k * (p - 1))) := by
  have hcard : (primitiveRoots (p ^ (k + 1)) A).card = p ^ k * (p - 1) := by
    rw [hζ'.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out]
  have heval : (p : A) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ) := by
    have h1 := eval_one_cyclotomic_prime_pow (R := A) k (p := p)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ'] at h1
    simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
    rw [← h1]
  rw [heval]
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have hassoc : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) A, Associated (1 - μ) (ζ' - 1) := by
    intro μ hμ
    have hμp : IsPrimitiveRoot μ (p ^ (k + 1)) := isPrimitiveRoot_of_mem_primitiveRoots hμ
    obtain ⟨j, _, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hμp.pow_eq_one
    have hjc : j.Coprime (p ^ (k + 1)) := (hζ'.pow_iff_coprime hpos j).mp hμp
    rw [show (1 : A) - ζ' ^ j = -(ζ' ^ j - 1) by ring]
    exact (hζ'.associated_sub_one_pow_sub_one_of_coprime hjc).neg_right.symm
  calc Associated (∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ))
        (∏ _μ ∈ primitiveRoots (p ^ (k + 1)) A, (ζ' - 1)) := Associated.prod _ _ _ hassoc
    _ = (ζ' - 1) ^ (p ^ k * (p - 1)) := by rw [Finset.prod_const, hcard]

/-- **Totient lower bound** `2 ≤ p^k (p − 1)` away from the degenerate case `(p, k) = (2, 0)`. -/
private theorem two_le_pow_mul_pred {p k : ℕ} (hp : p.Prime) (hbad : ¬ (p = 2 ∧ k = 0)) :
    2 ≤ p ^ k * (p - 1) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ hbad ⟨rfl, h⟩
    calc 2 = 2 ^ 1 * (2 - 1) := by norm_num
      _ ≤ 2 ^ k * (2 - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
  · have hp3 : 3 ≤ p := hp.two_le.lt_of_ne (Ne.symm hp2)
    calc 2 ≤ 1 * (p - 1) := by lia
      _ ≤ p ^ k * (p - 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)

/-- The degenerate cyclotomic case `2 ∥ m` (i.e. `m.factorization 2 = 1`) is exactly `m ≡ 2 mod 4`,
ruled out by `hm`. -/
private theorem factorization_two_ne_one_of_mod_four {m : ℕ} (hm0 : m ≠ 0) (hm : m % 4 ≠ 2) :
    m.factorization 2 ≠ 1 := by
  intro hf
  have h2dvd : 2 ∣ m := by
    have h : (2 : ℕ) ^ 1 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mpr (by lia)
    simpa using h
  have h4ndvd : ¬ 4 ∣ m := fun h4 ↦
    absurd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp
      (by rwa [show (4 : ℕ) = 2 ^ 2 by norm_num] at h4)) (by lia)
  exact hm (by omega)

/-- **At `[K : ℚ] = 1`, a rational prime in a prime `𝔭` spans `𝔭`.** Since `N((p)) = p^{[K:ℚ]} = p`
and `𝔭 ∣ (p)` with `N𝔭 > 1`, the cofactor has norm `1`, so `(p) = 𝔭`. -/
private theorem span_singleton_natCast_eq_of_finrank_eq_one
    (hd1 : Module.finrank ℚ K = 1) (p : ℕ) (hp : p.Prime) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hmem : (p : 𝓞 K) ∈ 𝔭) : Ideal.span {(p : 𝓞 K)} = 𝔭 := by
  have hrank : Module.finrank ℤ (𝓞 K) = 1 := by rw [NumberField.RingOfIntegers.rank, hd1]
  have hNspan : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p := by
    rw [Ideal.absNorm_span_singleton,
      show ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by push_cast; rfl,
      Algebra.norm_algebraMap, hrank, Int.natAbs_pow, Int.natAbs_natCast, pow_one]
  have hle : Ideal.span {(p : 𝓞 K)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have hNmul : Ideal.absNorm 𝔭 * Ideal.absNorm C = p := by rw [← map_mul, ← hC, hNspan]
  have hN𝔭1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hN𝔭eq : Ideal.absNorm 𝔭 = p :=
    (Nat.Prime.eq_one_or_self_of_dvd hp _ ⟨_, hNmul.symm⟩).resolve_left hN𝔭1
  have hNC1 : Ideal.absNorm C = 1 := by
    rw [hN𝔭eq] at hNmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [mul_one])
  rw [hC, Ideal.absNorm_eq_one_iff.mp hNC1, Ideal.mul_top]

omit [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] in
/-- **Bad primes are empty when `[K : ℚ] = 1`** (i.e. `K = ℚ`, the `d = 1` case). If `K` has degree
`1` over `ℚ`, then no nonzero prime `𝔭` of `𝓞 K` that is unramified in `L = K(μ_m)` can have norm
sharing a factor with `m`: a prime `𝔭` with `¬(N𝔭).Coprime m` lies over a rational prime `p ∣ m`,
and `p ∣ m` (with `m % 4 ≠ 2`) **ramifies** in the cyclotomic field `L = K(μ_m)`, contradicting
unramifiedness.

The ramification is proved **K-internally** (no `K ≃ ℚ` transport): extract the rational prime
`p ∣ m` with `(p : 𝓞 K) ∈ 𝔭` (`exists_primeFactor_natCast_mem_of_not_coprime`); set
`v = m.factorization p = k + 1 ≥ 1`, with `(p, v) ≠ (2, 1)` from `hm`
(`factorization_two_ne_one_of_mod_four`). A primitive `p^v`-th root `ζ'` lives in `𝓞 L`, and the
element-level Eisenstein identity `(p) = (ζ' − 1)^{φ(p^v)}` (`associated_natCast_sub_one_pow`) with
`φ(p^v) = p^k (p − 1) ≥ 2` (`two_le_pow_mul_pred`) gives `𝔓^{φ(p^v)} ∣ (𝔭)·𝓞 L`
(using `(p) = 𝔭` at `d = 1`, `span_singleton_natCast_eq_of_finrank_eq_one`), so `𝔓² ∣ (𝔭)·𝓞 L` and
`𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L)` (`pow_sub_one_dvd_differentIdeal`) — contradicting `UnramifiedIn`
via `not_dvd_differentIdeal_iff`. -/
private theorem coprime_absNorm_of_unramified_of_finrank_eq_one
    (hd1 : Module.finrank ℚ K = 1) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hunr : UnramifiedIn K L 𝔭) (hm : m % 4 ≠ 2) : (Ideal.absNorm 𝔭).Coprime m := by
  classical
  by_contra hncop
  obtain ⟨p, hpm, hpmem𝔭⟩ := exists_primeFactor_natCast_mem_of_not_coprime K m 𝔭 h𝔭 hncop
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpm).1
  haveI : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hpm).2.2
  set v := m.factorization p with hv
  have hv1 : 1 ≤ v := by rw [hv]; exact hp.factorization_pos_of_dvd hm0 hpdvd
  obtain ⟨k, hk⟩ : ∃ k, v = k + 1 := ⟨v - 1, by lia⟩
  have hbad : ¬ (p = 2 ∧ k = 0) := by
    rintro ⟨rfl, rfl⟩
    exact factorization_two_ne_one_of_mod_four hm0 hm (by rw [← hv, hk])
  have hpvdvd : p ^ v ∣ m := by rw [hv]; exact Nat.ordProj_dvd m p
  obtain ⟨ζm, hζm⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  set q := m / p ^ v with hq
  have hqdvd : q ∣ m := Nat.div_dvd_of_dvd hpvdvd
  have hq0 : q ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨pow_ne_zero _ hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpvdvd⟩
  set ζ' : 𝓞 L := hζm.toInteger ^ q
  have hmq : m / q = p ^ (k + 1) := by rw [hq, Nat.div_div_self hpvdvd hm0, ← hk]
  have hζ' : IsPrimitiveRoot ζ' (p ^ (k + 1)) := by
    have h := hζm.toInteger_isPrimitiveRoot.pow_of_dvd hq0 hqdvd
    rwa [hmq] at h
  have hassoc : Associated (p : 𝓞 L) ((ζ' - 1) ^ (p ^ k * (p - 1))) :=
    associated_natCast_sub_one_pow hζ'
  have hφ2 : 2 ≤ p ^ k * (p - 1) := two_le_pow_mul_pred hp hbad
  have hspan𝔭 : Ideal.span {(p : 𝓞 K)} = 𝔭 :=
    span_singleton_natCast_eq_of_finrank_eq_one K hd1 p hp 𝔭 hpmem𝔭
  haveI : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  obtain ⟨𝔓, h𝔓max, h𝔓lo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 K) (S := 𝓞 L) 𝔭
  haveI : 𝔓.IsPrime := h𝔓max.isPrime
  haveI := h𝔓lo
  have hnotdvd : ¬ 𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
    exact hunr.2 𝔓 h𝔓max h𝔓lo
  apply hnotdvd
  have hdvd2 : 𝔓 ^ 2 ∣ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
    have hmapeq : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
      rw [← hspan𝔭, Ideal.map_span, Set.image_singleton, map_natCast]
    have hspanL : Ideal.span {(p : 𝓞 L)} = (Ideal.span {ζ' - 1}) ^ (p ^ k * (p - 1)) := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
    have hpmem𝔓 : (p : 𝓞 L) ∈ 𝔓 := by
      have h1 : algebraMap (𝓞 K) (𝓞 L) (p : 𝓞 K) ∈ 𝔓 := by
        rw [h𝔓lo.over] at hpmem𝔭; exact hpmem𝔭
      rwa [map_natCast] at h1
    have hsub𝔓 : ζ' - 1 ∈ 𝔓 := by
      have hpow : (ζ' - 1) ^ (p ^ k * (p - 1)) ∈ 𝔓 := by
        obtain ⟨u, hu⟩ := hassoc
        rw [← hu]; exact Ideal.mul_mem_right _ _ hpmem𝔓
      exact ‹𝔓.IsPrime›.mem_of_pow_mem _ hpow
    have hdvd1 : 𝔓 ∣ Ideal.span {ζ' - 1} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hsub𝔓)
    rw [hmapeq, hspanL]
    exact dvd_trans (pow_dvd_pow 𝔓 hφ2) (pow_dvd_pow_of_dvd hdvd1 _)
  simpa using pow_sub_one_dvd_differentIdeal (𝓞 K) 𝔓 2 h𝔭 hdvd2

open UniqueFactorizationMonoid in
/-- **The L2 fibre bound, `d = 1` branch.** When `[K : ℚ] = 1` the bad-prime set is empty, so the
bad-part set is the single ideal `⊤` (`badFinset N = {⊤}`) and the L2 count is one good-fibre count
`RC(autToPow g, N)`, bounded directly by the `g`-uniform estimate (`exists_kappa_uniform`) with
`κ = κ₀`, `C' = C₀`. -/
private theorem card_fibre_bound_eq_one {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    (hd1 : Module.finrank ℚ K = 1) (hm : m % 4 ≠ 2) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨κ₀, C₀, hunif⟩ := exists_kappa_uniform K L m hζ
  refine ⟨κ₀, C₀, fun g N hN1 ↦ ?_⟩
  have hbadtop : (finite_isBadPart K L m N).toFinset = {⊤} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun 𝔟 h𝔟 ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨by rw [Ne, ← Ideal.one_eq_top]; exact one_ne_zero, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
      · rw [← Ideal.one_eq_top, normalizedFactors_one] at h𝔭
        exact absurd h𝔭 (Multiset.notMem_zero _)
      · rw [Ideal.absNorm_top]; exact hN1
    · rw [Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨h0, hfac, _⟩ := h𝔟
      by_contra htop
      have hfac0 : normalizedFactors 𝔟 ≠ 0 := by
        intro h
        have : 𝔟 = 1 := by
          have hp := Ideal.prod_normalizedFactors_eq_self h0
          rw [h, Multiset.prod_zero] at hp; exact hp.symm
        rw [Ideal.one_eq_top] at this; exact htop this
      obtain ⟨𝔭, h𝔭⟩ := Multiset.exists_mem_of_ne_zero hfac0
      have hprime := prime_of_normalized_factor 𝔭 h𝔭
      haveI : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime
      exact (hfac 𝔭 h𝔭).2 (coprime_absNorm_of_unramified_of_finrank_eq_one K L m hd1 𝔭
        hprime.ne_zero (hfac 𝔭 h𝔭).1 hm)
  rw [card_L2_eq_sum_residue K L m hζ g N, hbadtop, Finset.sum_singleton,
    frobeniusIdeal_one, inv_one, mul_one, Ideal.absNorm_top, Nat.div_one]
  exact hunif (hζ.autToPow K g) ⟨g, rfl⟩ N hN1

end L2Assembly

/-- **L2 — unramified-supported Frobenius-fibre equidistribution.** For
`L = K(μ_m)` cyclotomic, the number of nonzero ideals `𝔞` with `N𝔞 ≤ N`, **every prime factor of
`𝔞` unramified in `L`** (`U 𝔞`) and `Frob_𝔞 = g` is `κ·N + O(N^{1−1/d})` with the leading constant
`κ` **independent of `g`** (`d = finrank ℚ K`).

`U 𝔞` is the exact support condition (`galoisCharacterOnIdeal χ 𝔞 ≠ 0`). The geometry-of-numbers
argument splits an unramified-supported `𝔞` multiplicatively into its **"bad-prime" part** — the
product of factors that are unramified but have `N𝔭` *not* coprime to `m` (so `𝔭 ∣ m`; these are
the finitely many primes lying over the `p ∣ m` for which `K_𝔭` already contains `μ_{p^{v_p(m)}}`,
hence unramified despite ramifying naively over `ℚ`), whose ideal Frobenius is **not** the
norm-power — times a **"good" part** with `N𝔭` coprime to `m`, on which
`cyclotomic_frobenius_acts_as_norm_power` gives `Frob_𝔭 = (Frob_p)^{f_𝔭}` cut out by `N𝔭 mod m`.

The bad-prime part ranges over a **fixed finite set** of ideals (products of the finitely many
bad primes, `finite_badPrimes`); the partition `card_L2_eq_sum_residue` rewrites the L2 count as a
sum over the finite bad-part set `badFinset N` of **good-fibre norm-residue counts** at the residue
`autToPow (g · Frob𝔟⁻¹) ∈ range autToPow`, each over the window `⌊N/N𝔟⌋`. The κ-uniform
per-residue count `exists_kappa_uniform` (one `(κ₀, C₀)` for every residue in `range autToPow`, the
`g`-independence input) comes from the ICC count `exists_card_norm_le_norm_residue_..._uniform` fed
its Fourier-decay hypothesis by the ICC producer + the realizer hypothesis `realizes_autToPow_range`
(every cyclotomic-character value is an ideal-norm residue, via the coprime-restricted
Frobenii-generation `subgroup_eq_top_of_forall_frobenius_mem_of_coprime`). A triangle inequality
sums the per-bad-part errors and the bad-part Euler tail (`sum_rpow_le_euler_prod`, convergent for
`d ≥ 2`) into the effective `O(N^{1−1/d})` rate with `κ = κ₀·∑_{𝔟 bad}(N𝔟)⁻¹` `g`-independent; the
`d = 1` (`K = ℚ`) case has an empty bad set, so the count is one good-fibre residue count.

The `d = 1` "bad primes are empty" fact `coprime_absNorm_of_unramified_of_finrank_eq_one` is
discharged K-internally via the cyclotomic Eisenstein identity (no `K ≃ ℚ` transport); the whole
assembly is `sorry`-free. -/
theorem exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with hlt | hge
  · have hd1 : Module.finrank ℚ K = 1 := le_antisymm (by lia) Module.finrank_pos
    exact card_fibre_bound_eq_one K L m hζ hd1 hm
  · exact card_fibre_bound_two_le K L m hζ hge

/-- The unramified-supported Frobenius-value-fibre `{U 𝔞 ∧ χ(Frob_𝔞) = ζ}` partitions over the
character fibre `S_ζ = {g : χ g = ζ}` into the per-`g` unramified-supported Frobenius fibres
`{U 𝔞 ∧ Frob_𝔞 = g}` (drop the value `g = Frob_𝔞`). -/
private theorem card_unramifiedSupported_frobeniusValueFibre_eq_sum
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (ζ : ℂ) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ}
        = ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ}, Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobeniusIdeal K L 𝔞 = g.1} := by
  classical
  haveI hfinN : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N).to_subtype
  haveI hfin : ∀ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
      Finite {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g.1} := fun g ↦
    Finite.of_injective
      (fun a ↦ (⟨a.1, a.2.2.1⟩ : {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
      (fun _ _ hab ↦ by ext1; simpa using hab)
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a ↦ (⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, by rw [a.2.2.2.2.2]; exact a.1.2⟩ :
      {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ})) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨g₁, hg₁⟩, ⟨𝔞, ha1, ha2, haU, ha3⟩⟩ ⟨⟨g₂, hg₂⟩, ⟨𝔟, hb1, hb2, hbU, hb3⟩⟩ hab
    have h𝔞𝔟 : 𝔞 = 𝔟 := congrArg Subtype.val hab
    subst h𝔞𝔟
    have hg : g₁ = g₂ := ha3.symm.trans hb3
    subst hg
    rfl
  · rintro ⟨𝔞, h1, h2, hU, h3⟩
    exact ⟨⟨⟨frobeniusIdeal K L 𝔞, h3⟩, ⟨𝔞, h1, h2, hU, rfl⟩⟩, rfl⟩

/-- **Geometry of numbers (Sharifi 7.1.19, p. 142).** For a nontrivial
character `χ` of order `n = orderOf χ`, the number of nonzero ideals `𝔞 ⊆ 𝓞 K` with `N𝔞 ≤ N`
and `χ(𝔞) = ζ` is `C·N + O(N^{1-1/d})` (`d = [K:ℚ]`), with the **leading constant `C` independent
of `ζ`**. Verbatim (p. 142):
> "The geometry of numbers can be used to show that the number of ideals `𝔞` of `𝒪_K` with
> `N𝔞 ≤ N` for `N ≥ 1` and `χ(𝔞) = ζ` is `CN + O(N^{1−d⁻¹})`, where `C` is a constant
> independent of `ζ`."

**Restated at cyclotomic generality** (expert review 2026-06-05): the general-abelian value-fibre
count needs class field theory, but for `L = K(μ_m)` it is CFT-free. The reduction is now an
**exact set equality** (not a thin-error bridge): for `ζ ≠ 0` the value-fibre `{χ(𝔞) = ζ}` equals
the **unramified-supported** Frobenius-value-fibre `{U 𝔞 ∧ χ(Frob_𝔞) = ζ}`, where
`U 𝔞 := ∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭`
(`card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre`, Helper 1a) — `U` is the exact
support condition `χ(𝔞) ≠ 0`, since `χ(𝔞) = 0` whenever a factor is ramified while the junk-class
`Frob_𝔞` ignores ramified factors. Partitioning that fibre over `S_ζ = {g : χ g = ζ}`
(`|S_ζ| = |ker χ|`, `card_charFibre_eq_card_ker`) and applying the **unramified-supported**
Frobenius-fibre equidistribution (`exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le`, L2) per `g`,
with leading density `κ` independent of `g`, gives `C = |ker χ|·κ` and `C' = |ker χ|·C₂`, both
independent of `ζ`. The
class-independent leading term is mathlib's `tendsto_norm_le_and_mk_eq_div_atTop`; the new content —
the project's deepest analytic input — is the effective `O(N^{1-1/d})` boundary rate, supplied
by `Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le` (the effective
Lipschitz-boundary lattice-point count in `ForMathlib/LatticePointCount.lean`, a standalone
mathlib-PR) fed by the Lipschitz-frontier input `normLeOne_frontier_lipschitz_cover`. -/
theorem exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ C C' : ℝ, ∀ ζ : ℂ, ζ ^ orderOf χ = 1 → ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ} : ℝ)
          - C * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨κ, C₂, hL2⟩ := exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le K L m hm
  set κ₀ : ℕ := Nat.card (MonoidHom.ker χ) with hκ₀
  refine ⟨(κ₀ : ℝ) * κ, (κ₀ : ℝ) * C₂, fun ζ hζ N hN ↦ ?_⟩
  set P : ℝ := (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) with hP
  have hord : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
  have hζ0 : ζ ≠ 0 := by
    intro h; subst h
    rw [zero_pow hord.ne'] at hζ
    exact zero_ne_one hζ
  set ζu : ℂˣ := Units.mk0 ζ hζ0
  have hζuval : (ζu : ℂ) = ζ := rfl
  have hζun : ζu ^ orderOf χ = 1 := by
    apply Units.ext; push_cast; rw [hζuval]; exact hζ
  set B : ℝ := (Nat.card {𝔞 : Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
        (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
          (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ} : ℝ) with hB
  have hAB : (Nat.card {𝔞 : Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ} : ℝ) = B := by
    rw [hB]
    exact congrArg _
      (card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre K L m χ ζ hζ0 N)
  rw [hAB]
  have hpart : B = ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
      (Nat.card {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g.1} : ℝ) := by
    rw [hB, card_unramifiedSupported_frobeniusValueFibre_eq_sum K L m χ ζ N, Nat.cast_sum]
  have hSκ₀ : Nat.card {g : Gal(L/K) // (χ g : ℂ) = ζ} = κ₀ := by
    rw [hκ₀]
    have heq : {g : Gal(L/K) // (χ g : ℂ) = ζ} = {g : Gal(L/K) // χ g = ζu} := by
      congr 1; ext g
      rw [← hζuval]
      exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
    rw [heq]
    letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
    exact card_charFibre_eq_card_ker χ ζu hζun
  have hcardℝ : (Fintype.card {g : Gal(L/K) // (χ g : ℂ) = ζ} : ℝ) = (κ₀ : ℝ) := by
    rw [← Nat.card_eq_fintype_card, hSκ₀]
  rw [hpart]
  calc
    |∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
          (Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g.1} : ℝ)
          - (κ₀ : ℝ) * κ * N|
        = |∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
            ((Nat.card {𝔞 : Ideal (𝓞 K) //
              𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
                (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                  frobeniusIdeal K L 𝔞 = g.1} : ℝ) - κ * N)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]
          ring_nf
    _ ≤ ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
          |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g.1} : ℝ) - κ * N| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : {g : Gal(L/K) // (χ g : ℂ) = ζ}, C₂ * P :=
          Finset.sum_le_sum fun g _ ↦ hL2 g.1 N hN
    _ = (κ₀ : ℝ) * C₂ * P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]; ring

private theorem sum_nthRootsFinset_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) :
    ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v = 0 := by
  classical
  have hn0 : n ≠ 0 := by lia
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hmem : ∀ {z : R}, z ∈ Polynomial.nthRootsFinset n (1 : R) ↔ z ^ n = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn0) 1
  have himg : (Polynomial.nthRootsFinset n (1 : R)).image (ζ * ·) =
      Polynomial.nthRootsFinset n 1 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (Finset.card_image_of_injective _ (mul_right_injective₀ hζ0)).ge
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hmem.mpr (by rw [mul_pow, hζ.pow_eq_one, one_mul, hmem.mp hv])
  have hshift : ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v =
      ζ * ∑ v ∈ Polynomial.nthRootsFinset n 1, v := by
    nth_rewrite 1 [← himg]
    rw [Finset.sum_image fun a _ b _ h ↦ mul_right_injective₀ hζ0 h, Finset.mul_sum]
  rcases mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hshift, sub_self] :
      (ζ - 1) * ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v = 0) with h | h
  · exact absurd (sub_eq_zero.mp h) (hζ.ne_one hn)
  · exact h

private theorem galoisCharacterOnIdeal_mem_insert_zero_nthRootsFinset
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterOnIdeal K L χ 𝔞 ∈
      insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1) := by
  classical
  by_cases hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭
  · refine Finset.mem_insert_of_mem
      (Polynomial.mem_nthRootsFinset (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)) 1 |>.mpr ?_)
    rw [galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU,
      ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  · push Not at hU
    obtain ⟨𝔭, h𝔭, hram⟩ := hU
    rw [galoisCharacterOnIdeal_eq_map_prod,
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hram⟩)]
    exact Finset.mem_insert_self _ _

private theorem sum_galoisCharacterOnIdeal_eq_sum_card_sub_mul
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (hord2 : 1 < orderOf χ) (C₀ : ℝ)
    (N : ℕ) [Fintype {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}] :
    ∑ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1
      = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1,
          (((Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
              - C₀ * N : ℝ) : ℂ) * v := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z : ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by lia)⟩
  have h0R : (0 : ℂ) ∉ Polynomial.nthRootsFinset (orderOf χ) 1 := fun h ↦ by
    rw [Polynomial.mem_nthRootsFinset (by lia) 1, zero_pow (by lia)] at h
    exact zero_ne_one h
  calc ∑ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1
      = ∑ v ∈ insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          ∑ 𝔞 ∈ (Finset.univ : Finset {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N})
            with galoisCharacterOnIdeal K L χ 𝔞.1 = v, v :=
        (Finset.sum_fiberwise_of_maps_to'
          (fun 𝔞 _ ↦ galoisCharacterOnIdeal_mem_insert_zero_nthRootsFinset K L m χ 𝔞.1)
          fun z : ℂ ↦ z).symm
    _ = ∑ v ∈ insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          (Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℂ) * v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine congrArg (· * v) (congrArg (Nat.cast : ℕ → ℂ) ?_)
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun 𝔞 : Ideal (𝓞 K) ↦ 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N)
          (fun 𝔞 ↦ galoisCharacterOnIdeal K L χ 𝔞 = v)).trans
          (Equiv.subtypeEquivRight fun 𝔞 ↦ and_assoc))
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℂ) * v := by
        rw [Finset.sum_insert h0R, mul_zero, zero_add]
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, ((((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v + ((C₀ * N : ℝ) : ℂ) * v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        push_cast
        ring
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_nthRootsFinset_eq_zero hζ₀ hord2, mul_zero, add_zero]

/-- The nonzero ideals of `𝓞 K` of bounded norm form a finite type: they embed into the (finitely
many) ideals of norm `≤ N`. -/
private theorem finite_nonzeroIdeal_absNorm_le (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N} :=
  haveI : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N).to_subtype
  Finite.of_injective (fun a ↦ (⟨a.1, a.2.2⟩ : {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
    fun _ _ hab ↦ Subtype.ext (by simpa using hab)

/-- Sharifi 7.1.19 step 1 (p. 142): geometry-of-numbers bound. The
partial-sum character sum `Σ_{N𝔞≤N} χ(𝔞)` (with `χ(𝔞) = galoisCharacterOnIdeal K L χ 𝔞` the
completely-multiplicative ideal character) is `O(N^{1-1/[K:ℚ]})` for a
nontrivial character `χ`. This is the convergence input that extends
`L(χ,·)` to `Z(1 - [K:ℚ]^{-1})`. -/
theorem character_sum_geometry_of_numbers_bound
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖∑' 𝔞 : {𝔞 : Ideal (𝓞 K) //
                𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1‖
        ≤ C * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨C₀, C', hcount⟩ := exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow K L m hm χ _hχ
  refine ⟨(orderOf χ : ℝ) * C', fun N ↦ ?_⟩
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (by simpa using hcount 1 (one_pow _) 1 le_rfl)
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · haveI : IsEmpty {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ 0} :=
      ⟨fun 𝔞 ↦ 𝔞.2.1 (Ideal.absNorm_eq_zero_iff.mp (Nat.le_zero.mp 𝔞.2.2))⟩
    rw [tsum_empty, norm_zero]
    positivity
  have hord0 : orderOf χ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'
  have hord2 : 1 < orderOf χ :=
    lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hord0) fun h ↦ _hχ (orderOf_eq_one_iff.mp h.symm)
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z : ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hord0⟩
  set R : Finset ℂ := Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ) with hR
  have hmemR : ∀ {z : ℂ}, z ∈ R ↔ z ^ orderOf χ = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hord0) 1
  haveI := finite_nonzeroIdeal_absNorm_le K N
  haveI := Fintype.ofFinite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}
  rw [tsum_fintype, sum_galoisCharacterOnIdeal_eq_sum_card_sub_mul K L m χ hord2 C₀ N]
  calc ‖∑ v ∈ R, (((Nat.card {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
          - C₀ * N : ℝ) : ℂ) * v‖
      ≤ ∑ v ∈ R, ‖(((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ R, C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (hmemR.mp hv) hord0, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact hcount v (hmemR.mp hv) N hN1
    _ = (orderOf χ : ℝ) * C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [Finset.sum_const, hR, hζ₀.card_nthRootsFinset, nsmul_eq_mul]
        ring

/-- The `n`-th Dirichlet coefficient of the Artin L-series `L(χ,·)`, i.e. the sum of the ideal
character `χ̃(𝔞)` over the (finitely many) nonzero ideals `𝔞` of `𝓞 K` with `N𝔞 = n`. This is the
arithmetic function whose L-series is `∑_𝔞 χ̃(𝔞) N𝔞^{-s}`. -/
private noncomputable def galoisCharacterCoeff
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) : ℂ :=
  ∑' 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, galoisCharacterOnIdeal K L χ 𝔞.1.1

/-- Each norm-fibre `{𝔞 : 𝓞 K // 𝔞 ≠ ⊥ ∧ N𝔞 = n}` is finite (there are finitely many ideals of
bounded norm), so the defining `tsum` of `galoisCharacterCoeff` is over a finite type. -/
private theorem finite_nonzeroIdeal_absNorm_eq
    (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal K ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

/-- The `0`-th coefficient vanishes: no nonzero ideal has norm `0`, so the fibre is empty. -/
@[simp] private theorem galoisCharacterCoeff_zero
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) : galoisCharacterCoeff K L χ 0 = 0 := by
  have : IsEmpty {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = 0} :=
    ⟨fun 𝔞 ↦ 𝔞.1.2 (Ideal.absNorm_eq_zero_iff.mp 𝔞.2)⟩
  rw [galoisCharacterCoeff, tsum_empty]

/-- The `n`-th coefficient is bounded in norm by the ideal-norm multiplicity: each ideal character
value has norm `≤ 1`, so the fibre sum has norm `≤` the number of fibre elements. -/
private theorem norm_galoisCharacterCoeff_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) :
    ‖galoisCharacterCoeff K L χ n‖ ≤ (idealNormMultiplicity K n : ℝ) := by
  haveI := finite_nonzeroIdeal_absNorm_eq K n
  haveI := Fintype.ofFinite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}
  calc ‖galoisCharacterCoeff K L χ n‖
      ≤ ∑' 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖galoisCharacterOnIdeal K L χ 𝔞.1.1‖ :=
        norm_tsum_le_tsum_norm Summable.of_finite
    _ = ∑ 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖galoisCharacterOnIdeal K L χ 𝔞.1.1‖ := tsum_fintype _
    _ ≤ ∑ _𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, (1 : ℝ) :=
        Finset.sum_le_sum fun 𝔞 _ ↦ norm_galoisCharacterOnIdeal_le_one K L χ 𝔞.1.1
    _ = (idealNormMultiplicity K n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, idealNormMultiplicity,
          Nat.card_eq_fintype_card]
        simp [Finset.card_univ]

/-- The partial sum of the coefficients `∑_{k ≤ n} galoisCharacterCoeff k` equals the character sum
`∑'_{N𝔞 ≤ n} χ̃(𝔞)` over nonzero ideals of bounded norm. Both sides are finite sums; the identity is
the fibrewise regrouping of the bounded-norm ideal sum by the value of `N𝔞 ∈ [1, n]`, matched
against the per-`n` fibre `tsum` defining each coefficient. -/
private theorem sum_galoisCharacterCoeff_eq_tsum_absNorm_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, galoisCharacterCoeff K L χ k =
      ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n},
        galoisCharacterOnIdeal K L χ 𝔞.1 := by
  classical
  haveI := finite_nonzeroIdeal_absNorm_le K n
  haveI := Fintype.ofFinite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n}
  rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
      (g := fun 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} ↦ Ideal.absNorm 𝔞.1)
      (fun 𝔞 _ ↦ Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔞.2.1), 𝔞.2.2⟩)
      (fun 𝔞 ↦ galoisCharacterOnIdeal K L χ 𝔞.1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [galoisCharacterCoeff, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  haveI := finite_nonzeroIdeal_absNorm_eq K k
  haveI := Fintype.ofFinite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = k}
  rw [tsum_fintype]
  exact Fintype.sum_equiv
    { toFun := fun ⟨⟨𝔞, h𝔞ne⟩, hnorm⟩ ↦
        (⟨⟨𝔞, h𝔞ne, hnorm.le.trans (Finset.mem_Icc.mp hk).2⟩, hnorm⟩ :
          {x : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} // Ideal.absNorm x.1 = k})
      invFun := fun ⟨⟨𝔞, h𝔞⟩, hnorm⟩ ↦ ⟨⟨𝔞, h𝔞.1⟩, hnorm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- **Step 1 (the LF3 input).** The partial sums of the L-series coefficients grow like
`O(n^{1-1/d})`, `d = [K:ℚ]`. This is the geometry-of-numbers character-sum bound
`character_sum_geometry_of_numbers_bound` rewritten through the partial-sum bridge. -/
private theorem sum_galoisCharacterCoeff_isBigO
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, galoisCharacterCoeff K L χ k)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) := by
  obtain ⟨C, hC⟩ := character_sum_geometry_of_numbers_bound K L m hm χ _hχ
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [sum_galoisCharacterCoeff_eq_tsum_absNorm_le K L χ n,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hC n

/-- **Step 2.** The partial sums of the coefficient *norms* grow like `O(n)`, the crude bound used
for absolute (`LSeriesSummable`) convergence on `Re s > 1`. Pointwise `‖coeff k‖ ≤
idealNormMultiplicity K k`, and the latter's partial sums are `O(n)` by
`sum_idealNormMultiplicity_isBigO`. -/
private theorem sum_norm_galoisCharacterCoeff_isBigO
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖galoisCharacterCoeff K L χ k‖)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  refine (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ ?_).trans
    (sum_idealNormMultiplicity_isBigO K)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  exact Finset.sum_le_sum fun k _ ↦ norm_galoisCharacterCoeff_le K L χ k

/-- **Step 3.** On `Re s > 1` the L-series of the coefficient function equals the absolutely
convergent ideal sum `∑'_𝔞 χ̃(𝔞) N𝔞^{-s}`. The regrouping skeleton mirrors
`hasSum_nonzeroIdeal_absNorm_cpow`: `Equiv.sigmaFiberEquiv` partitions the ideal sum by the value
`N𝔞`, the per-fibre sum collapses to `galoisCharacterCoeff n · n^{-s}`, and `LSeries.term_def₀`
(coefficient at `0` vanishes) identifies the L-series. Absolute summability is by termwise
comparison `‖χ̃(𝔞) N𝔞^{-s}‖ ≤ N𝔞^{-s}` against `ζ_K`. -/
private theorem lseries_galoisCharacterCoeff_eq_tsum
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℂ) (hs : 1 < s.re) :
    LSeries (galoisCharacterCoeff K L χ) s =
      ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal K ↦ Ideal.absNorm I.1) with he
  have hsummable : Summable fun I : NonzeroIdeal K ↦
      ‖galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
      (hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.norm
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_galoisCharacterOnIdeal_le_one K L χ I.1)
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal K // Ideal.absNorm I.1 = n} ↦
      galoisCharacterOnIdeal K L χ (e p).1 * (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal K ↦
      galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr hsummable.of_norm
  have hfiber_val : ∀ n : ℕ,
      (∑' y : {I : NonzeroIdeal K // Ideal.absNorm I.1 = n},
        galoisCharacterOnIdeal K L χ (y.1).1 * (Ideal.absNorm (y.1).1 : ℂ) ^ (-s))
        = galoisCharacterCoeff K L χ n * (n : ℂ) ^ (-s) := fun n ↦ by
    have hconst : ∀ y : {I : NonzeroIdeal K // Ideal.absNorm I.1 = n},
        galoisCharacterOnIdeal K L χ (y.1).1 * (Ideal.absNorm (y.1).1 : ℂ) ^ (-s) =
          galoisCharacterOnIdeal K L χ (y.1).1 * (n : ℂ) ^ (-s) := fun y ↦ by rw [y.2]
    rw [tsum_congr hconst, tsum_mul_right, galoisCharacterCoeff]
  rw [show LSeries (galoisCharacterCoeff K L χ) s =
      ∑' n, galoisCharacterCoeff K L χ n * (n : ℂ) ^ (-s) from
    tsum_congr fun n ↦ LSeries.term_def₀ (galoisCharacterCoeff_zero K L χ) s n,
    ← e.tsum_eq (fun I : NonzeroIdeal K ↦
      galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)),
    hsummable_sigma.tsum_sigma]
  exact (tsum_congr hfiber_val).symm

open _root_.MeasureTheory _root_.Set in
private theorem setIntegral_Ioi_one_mul_cpow_eq_mellin (S : ℝ → ℂ) (hS : ∀ t < 1, S t = 0) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1)) = mellin S (-s) := by
  rw [mellin, show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • S t) =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) • S t from ?_]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul]
    ring_nf
  · have hinter : Ioi (0 : ℝ) ∩ Ioi (1 : ℝ) = Ioi (1 : ℝ) :=
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 from
      ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with t ht _
    rw [indicator_apply]
    by_cases h1 : t ∈ Ioi (1 : ℝ)
    · rw [if_pos h1]
    · rw [if_neg h1, hS t (lt_of_le_of_ne (not_lt.mp (by simpa using h1)) ht), smul_zero]

open _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Asymptotics in
/-- Sharifi 7.1.19 step 1b (p. 142) — analytic extension of `L(χ,·)`.
Combining the geometry-of-numbers bound
`character_sum_geometry_of_numbers_bound`
with Sharifi Lemma 7.1.5 (p. 138, a generic Dirichlet-series
convergence criterion given a polynomial bound on partial sums), the
Dirichlet series `L(χ,s) = Σ_𝔞 χ(𝔞) N𝔞^{-s}` converges absolutely and
uniformly on every compact subset of `Z(1 - 1/[K:ℚ])`, defining an
analytic extension of `L(χ,·)` from `Re s > 1` to that half-plane.

Source quote (verbatim, p. 142):
> "By Lemma 7.1.5, we therefore have that `Σ_𝔞⊂𝓞_K χ(𝔞) N𝔞^{-s}`
> converges absolutely and uniformly on every compact subset of
> `Z(1 - d^{-1})`."

Mathlib analogue of Sharifi Lemma 7.1.5:
`LSeries.summable_of_partial_sums_le_const_mul_rpow` (or the
`LSeries.tendsto_neg_logDerivLSeries_eq_*` machinery in
`Mathlib.NumberTheory.LSeries.*`).

**Stated at cyclotomic generality** (`L = K(μ_m)`), like the geometry-of-numbers input it rests
on (`character_sum_geometry_of_numbers_bound`, leaf G — see the restatement note there, expert
review 2026-06-05): the general-abelian partial-sum bound needs class field theory, while for
`L = K(μ_m)` it is CFT-free. Every consumer (the non-vanishing chain, the cyclotomic Chebotarev
case) instantiates at a cyclotomic extension. -/
theorem artinLSeries_analytic_extension
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ Lf : ℂ → ℂ,
      AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        Lf s =
          ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            galoisCharacterOnIdeal K L χ 𝔞.1 *
              (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) := by
  classical
  set r : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹ with hr_def
  have hrinv : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [inv_pos]; exact_mod_cast Module.finrank_pos
  have hr0 : 0 ≤ r := by
    rw [hr_def, sub_nonneg, inv_le_one_iff₀]; right; exact_mod_cast Module.finrank_pos
  have hr1 : r < 1 := by rw [hr_def]; linarith
  set S : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galoisCharacterCoeff K L χ k with hS_def
  have hS_zero : ∀ t : ℝ, t < 1 → S t = 0 := fun t ht ↦ by
    change ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galoisCharacterCoeff K L χ k = 0
    rw [Nat.floor_eq_zero.mpr ht, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  have hS_bigO : S =O[Filter.atTop] (fun t : ℝ ↦ t ^ r) :=
    ((sum_galoisCharacterCoeff_isBigO K L m hm χ _hχ).comp_tendsto
      tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr0 (Filter.eventually_ge_atTop 0)
  refine ⟨fun s ↦ s * mellin S (-s), ?_, fun s hs ↦ ?_⟩
  · refine DifferentiableOn.analyticOn (fun s₀ hs₀ ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hs₀' : r < s₀.re := hs₀
    have hfc : LocallyIntegrableOn S (Ioi (0 : ℝ)) := by
      simpa only [one_mul] using (locallyIntegrableOn_mul_sum_Icc (a := 0) (m := 1)
        (galoisCharacterCoeff K L χ) le_rfl (locallyIntegrableOn_const 1)).mono_set
          Set.Ioi_subset_Ici_self
    have hf_top : S =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-(-r))) := by rw [neg_neg]; exact hS_bigO
    have hf_bot : S =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(-s₀.re - 1))) :=
      Filter.EventuallyEq.trans_isBigO
        (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
          hS_zero t (Set.mem_Ioo.mp ht).2) (Asymptotics.isBigO_zero _ _)
    have hmellin : DifferentiableAt ℂ (mellin S) (-s₀) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top (by rw [Complex.neg_re]; linarith)
        hf_bot (by rw [Complex.neg_re]; linarith)
    exact (differentiableAt_id.mul (hmellin.comp s₀ differentiableAt_id.neg)).differentiableWithinAt
  · have hssum : LSeriesSummable (galoisCharacterCoeff K L χ) s :=
      LSeriesSummable_of_sum_norm_bigO (sum_norm_galoisCharacterCoeff_isBigO K L χ) zero_le_one
        (by exact_mod_cast hs)
    rw [← lseries_galoisCharacterCoeff_eq_tsum K L χ s hs,
      LSeries_eq_mul_integral (galoisCharacterCoeff K L χ) hr0
        (lt_of_lt_of_le hr1 (by exact_mod_cast hs.le)) hssum
        (sum_galoisCharacterCoeff_isBigO K L m hm χ _hχ),
      setIntegral_Ioi_one_mul_cpow_eq_mellin S hS_zero s]

/-! ### Sub-lemmas for `artinLSeries_one_ne_zero` (Sharifi 7.1.19 step 2, p. 142)

The non-vanishing of `L(χ, 1)` for nontrivial `χ` is Dirichlet's argument, run globally over all
characters. The contradiction is purely real-variable: on real `s ↓ 1`,

* **(B)** `log ζ_L(s) ≥ log(1/(s-1)) - C` diverges to `+∞` (the simple pole of `ζ_L`); this is
  `Density.logDedekindZeta_sub_log_inv_sub_one_bounded` applied to the field `L`.
* **(A)** the factorisation `ζ_L(s) = ∏_χ L_χ(s)` (Sharifi 7.1.16) makes
  `log ζ_L(s) = Σ_χ log‖L_χ(s)‖` (the product is over the *finite* character group and
  `ζ_L(s)` is a positive real for real `s`).
* **(C)** if one nontrivial factor `Lf` has `Lf 1 = 0`, then `log‖Lf(s)‖ ≤ -log(1/(s-1)) + C`
  (an analytic zero of order `≥ 1`), while every other factor is bounded above. Summing, the pole
  of `L_1 = ζ_K` is cancelled by the zero and `log ζ_L(s)` stays bounded — contradicting (B).
-/

open _root_.Filter _root_.Topology _root_.Set in
/-- **Ingredient B.** `log (ζ_L(s)).re → +∞` as the real argument `s ↓ 1`, driven by the simple
pole of the Dedekind zeta of `L` at `s = 1`. This is `logDedekindZeta_sub_log_inv_sub_one_bounded`
(Sharifi 7.1.12, in `Density.lean`) applied to the number field `L`, squeezed against
`log(1/(s-1)) → +∞`. -/
private theorem logDedekindZeta_re_tendsto_atTop
    (L : Type*) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ ↦ Real.log (NumberField.dedekindZeta L (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) atTop := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded L
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1)) + -C) (𝓝[>] (1 : ℝ)) atTop :=
    tendsto_log_one_div_sub_one_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [hC] with s hs
  linarith [(abs_le.mp hs).1]

open _root_.Filter _root_.Topology _root_.Set in
/-- **Ingredient C.** If `f` is analytic at `1`, has a zero there (`f 1 = 0`), and is not locally
identically zero, then near `s ↓ 1` (real) the log-norm `log‖f s‖` is bounded **above** by
`-log(1/(s-1)) + C`. Proof: `exists_eventuallyEq_pow_smul_nonzero_iff` factors `f z = (z-1)^n g z`
with `g 1 ≠ 0` and (since `f 1 = 0`) `n ≥ 1`; then `log‖f s‖ = n·log(s-1) + log‖g s‖`, and on a
right neighbourhood of `1` we have `s - 1 ∈ (0,1)` (so `log(s-1) < 0`, hence `n·log(s-1) ≤
log(s-1) = -log(1/(s-1))`) and `‖g s‖` is bounded by continuity. -/
private theorem analytic_log_norm_le_of_apply_eq_zero {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 1) (hf0 : f 1 = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 (1 : ℂ), f z = 0) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖f (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + C := by
  obtain ⟨n, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff hf).mpr hne
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · refine absurd ?_ hg_ne
      have := hg_eq.self_of_nhds
      rw [pow_zero, one_smul] at this
      rw [← this, hf0]
    · exact h
  have hg_cont : ContinuousAt g 1 := hg_an.continuousAt
  have hCg : ∀ᶠ z in 𝓝 (1 : ℂ), ‖g z‖ ≤ ‖g 1‖ + 1 := by
    filter_upwards [hg_cont.norm.eventually (Metric.ball_mem_nhds ‖g 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  have hg0 : ∀ᶠ z in 𝓝 (1 : ℂ), g z ≠ 0 := hg_cont.eventually_ne hg_ne
  refine ⟨‖g 1‖ + 1, ?_⟩
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hIoo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmap.eventually hg_eq, hmap.eventually hCg, hmap.eventually hg0, hIoo]
    with s hfeq hgle hgne hsmem
  obtain ⟨hs1, hs2⟩ := hsmem
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have hlt1 : s - 1 < 1 := by linarith
  have hgpos : (0 : ℝ) < ‖g (s : ℂ)‖ := norm_pos_iff.mpr hgne
  have hnorm : ‖f (s : ℂ)‖ = (s - 1) ^ n * ‖g (s : ℂ)‖ := by
    rw [hfeq, norm_smul, norm_pow]
    congr 2
    rw [show ((s : ℂ) - 1) = (((s - 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [hnorm, Real.log_mul (by positivity) hgpos.ne', Real.log_pow]
  have hlog_neg : Real.log (s - 1) < 0 := Real.log_neg hpos hlt1
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_step : (n : ℝ) * Real.log (s - 1) ≤ Real.log (s - 1) := by
    nlinarith [hn_ge, hlog_neg]
  have hloginv : -Real.log (1 / (s - 1)) = Real.log (s - 1) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hloginv]
  have hgle' : Real.log ‖g (s : ℂ)‖ ≤ ‖g 1‖ + 1 := by
    calc Real.log ‖g (s : ℂ)‖ ≤ Real.log (‖g 1‖ + 1) :=
          Real.log_le_log hgpos hgle
      _ ≤ ‖g 1‖ + 1 := Real.log_le_self (by positivity)
  linarith

/-- The character group `galoisCharacter K L = Gal(L/K) →* ℂˣ` is finite (`Gal(L/K)` is a finite
group). A local `Fintype` instance so the finite products/sums `∏ χ` / `∑ χ` over the character
group parse in the statements below. -/
local instance galoisCharacter.instFintype
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] : Fintype (galoisCharacter K L) :=
  Fintype.ofFinite _

/-- The Dirichlet series `L_χ(s) = ∑'_{𝔞 ≠ ⊥} χ(𝔞) N𝔞^{-s}` of a Galois character, as a function
of `s`. This is the analytic engine of Sharifi 7.1.16–7.1.19; for `1 < Re s` it equals the Euler
product over unramified primes (`exists_artinLSeries_eulerProduct_abelian`). -/
noncomputable def artinDirichletSeries
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℂ) : ℂ :=
  ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
    galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)

/-- Pure-`ℂ` Euler-factor estimate: if `‖y‖ ≤ 1/2` then `‖(1 - y)^{-1} - 1‖ ≤ 2‖y‖`.
The shift is `(1 - y)^{-1} - 1 = y · (1 - y)^{-1}`, and `‖(1 - y)^{-1}‖ ≤ 2` because
`‖1 - y‖ ≥ 1 - ‖y‖ ≥ 1/2`. This is the per-factor bound feeding
`multipliable_one_add_of_summable` for both the Dedekind prime product and the χ-twisted local
Euler product. -/
private theorem norm_one_sub_inv_sub_one_le {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := by
  have hyne1 : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hy)
  have heq : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by field_simp; ring
  rw [heq, norm_mul]
  have hnorm_lb : (2 : ℝ)⁻¹ ≤ ‖(1 : ℂ) - y‖ :=
    calc (2 : ℝ)⁻¹ = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ‖y‖ := by linarith
      _ ≤ ‖(1 : ℂ)‖ - ‖y‖ := by rw [norm_one]
      _ ≤ ‖(1 : ℂ) - y‖ := norm_sub_norm_le 1 y
  have hinv : ‖(1 - y)⁻¹‖ ≤ 2 := by
    rw [norm_inv, show (2 : ℝ) = (2⁻¹ : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hnorm_lb
  rw [mul_comm 2 ‖y‖]
  gcongr

/-- A nonzero prime ideal `𝔭` of a number ring has `2 ≤ N𝔭`: its norm is neither `0` (only `⊥` has
norm `0`) nor `1` (only `⊤` has norm `1`). -/
private theorem two_le_absNorm {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {𝔭 : Ideal R} (hp : 𝔭.IsPrime) (hb : 𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hb (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia

/-- For a nonzero prime `𝔭` of a number ring and `Re s > 1`, `‖N𝔭^{-s}‖ ≤ 1/2` (since `N𝔭 ≥ 2`,
`Re s > 1`). The bound that lets the Euler factors enter `norm_one_sub_inv_sub_one_le`. -/
private theorem norm_absNorm_cpow_neg_le_half {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal R // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have h2le : 2 ≤ Ideal.absNorm 𝔭.1 := two_le_absNorm 𝔭.2.1 𝔭.2.2
  have hpos : 0 < Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have hb2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by exact_mod_cast h2le
  have hb1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := one_le_two.trans hb2
  calc (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re)
      ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    _ = ((Ideal.absNorm 𝔭.1 : ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := by rw [inv_le_inv₀ (by linarith) (by norm_num)]; exact hb2
    _ = 1 / 2 := by norm_num

/-- The Euler factor `(1 - N𝔓^{-s})^{-1}` of a nonzero prime `𝔓` of `𝓞 L`, written additively as
`1 + g 𝔓` with `g 𝔓 = (1 - N𝔓^{-s})^{-1} - 1`. Its norm is `≤ 2‖N𝔓^{-s}‖`
(`norm_one_sub_inv_sub_one_le`), and `∑_𝔓 ‖N𝔓^{-s}‖` converges (a sub-sum of the absolutely
convergent `ζ_L`). -/
private theorem summable_norm_primeIdeal_factor_sub_one
    (L : Type*) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re) :
    Summable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖ := by
  have hsum : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)‖ :=
    (hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm
  have hsumP : Summable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(Ideal.absNorm 𝔓.1 : ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (⟨𝔓.1, 𝔓.2.2⟩ : NonzeroIdeal L))
      (fun a b h ↦ Subtype.ext (by simpa using h))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔓 ↦ ?_) (hsumP.mul_left 2)
  exact norm_one_sub_inv_sub_one_le (norm_absNorm_cpow_neg_le_half (R := 𝓞 L) hs 𝔓)

/-- The prime-ideal Euler product of `ζ_L` is `Multipliable`, with `HasProd` value `ζ_L(s)`.
`Multipliable` (hence the partition / fiberwise-regrouping lemmas) follows from absolute
convergence (`summable_norm_primeIdeal_factor_sub_one`), and the value is pinned by the
prime-ideal Euler product `dedekindZeta_eq_tprod_primeIdeal`. -/
private theorem hasProd_primeIdeal_factor
    (L : Type*) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  have hmul : Multipliable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ := by
    simpa using multipliable_one_add_of_summable
      (f := fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1)
      (summable_norm_primeIdeal_factor_sub_one L hs)
  rw [dedekindZeta_eq_tprod_primeIdeal L hs]
  exact hmul.hasProd

/-- The prime-ideal Euler factor restricted to any predicate-subtype of the nonzero primes is
`Multipliable`. (`Multipliable.subtype` is avoided — it `comp_injective`s and whnf-explodes on the
`Ideal (𝓞 L)` prime subtype; we restrict the *summable* norm via `Summable.subtype`, which does not,
then rebuild multipliability with `multipliable_one_add_of_summable`.) -/
private theorem multipliable_primeIdeal_factor_subtype
    (L : Type*) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re)
    (p : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → Prop) :
    Multipliable fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ := by
  have hsum : Summable ((fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
      {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} → ℝ) :=
    (summable_norm_primeIdeal_factor_sub_one L hs).subtype p
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ - 1) hsum

/-- The χ-twisted local Euler product `∏'_{𝔭 unram} (1 - χ(σ_𝔭) N𝔭^{-s})^{-1} = L_χ` is
`Multipliable`. As for `ζ_L`, this is absolute convergence: `‖χ(σ_𝔭)‖ = 1`
(`norm_galoisCharacter_out`), so `‖χ(σ_𝔭) N𝔭^{-s}‖ = ‖N𝔭^{-s}‖ ≤ 1/2`, and `∑_{𝔭 unram} ‖N𝔭^{-s}‖`
is a sub-sum of the absolutely convergent `ζ_K`. -/
private theorem multipliable_artinLocalFactor
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hsum : Summable fun 𝔞 : NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)‖ :=
    (hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.norm
  have hsumP : Summable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ : NonzeroIdeal K))
      (fun _ _ h ↦ Subtype.ext (by simpa using h))
  have hsummable : Summable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔭 ↦ ?_) (hsumP.mul_left 2)
    set y : ℂ := (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s) with hy
    have hynorm : ‖y‖ ≤ 1 / 2 := by
      rw [hy, norm_mul, norm_galoisCharacter_out, one_mul]
      exact norm_absNorm_cpow_neg_le_half (R := 𝓞 K) hs
        ⟨𝔭.1, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩
    calc ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := norm_one_sub_inv_sub_one_le hynorm
      _ = 2 * ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ := by
          rw [hy, norm_mul, norm_galoisCharacter_out, one_mul]
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ - 1) hsummable

/-- The map sending an unramified-below `L`-prime `𝔓` to the unramified `K`-prime `𝔓.under` below
it. -/
private def underUP
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} :=
  ⟨𝔓.1.under (𝓞 K), by haveI := 𝔓.2.1; exact inferInstance, 𝔓.2.2.2⟩

@[simp] private theorem underUP_val
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    (underUP K L 𝔓).1 = 𝔓.1.under (𝓞 K) := rfl

/-- The fibre of `underUP` over an unramified `K`-prime `c` is, after reindexing, the set of primes
`𝔓` of `𝓞 L` lying over `c` (`LiesOver`). Used to match the fibre product against
`dedekindZeta_local_factor_eq_product_artin_local`. -/
private def fiberUnderEquiv
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}) :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))} //
        underUP K L 𝔓 = c} ≃
      {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, ⟨by
    have h := congrArg Subtype.val 𝔓.2; rw [underUP_val] at h; rw [← h]⟩, 𝔓.1.2.2.1⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.2, by
      haveI := 𝔔.2.1; haveI := 𝔔.2.2.1; rw [← 𝔔.2.2.1.over]; exact c.2.2⟩, by
    haveI := 𝔔.2.1; haveI := 𝔔.2.2.1
    exact Subtype.ext (by rw [underUP_val]; exact 𝔔.2.2.1.over.symm)⟩
  left_inv 𝔓 := by ext; rfl
  right_inv 𝔔 := by ext; rfl

/-- Flatten the doubly-nested unramified-below prime subtype `{{𝔓 // prime ∧ ≠⊥} // unram}` to the
triply-nested `{𝔓 // prime ∧ ≠⊥ ∧ unram}`. Extracted as a top-level `def` (with a fully ascribed
signature) so the subtype equivalence is elaborated once, not re-`whnf`'d inside each big
reindexing proof. -/
private def unramifiedFlattenEquiv
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔 : Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Flatten the doubly-nested ramified-below prime subtype `{{𝔓 // prime ∧ ≠⊥} // ¬unram}` to the
triply-nested `{𝔓 // prime ∧ ≠⊥ ∧ ¬unram}`. Extracted as a top-level `def` (with a fully ascribed
signature) so the subtype equivalence is elaborated once, not re-`whnf`'d inside the big reindexing
proof. -/
private def ramifiedFlattenEquiv
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔 : Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unramified part of the prime-ideal Euler product equals `∏_χ L_χ`. Regroup the unramified
`L`-primes fibrewise over the `K`-prime below them (`Equiv.sigmaFiberEquiv` +
`Multipliable.tprod_sigma`); each fibre product is `∏_χ (1 - χ(σ_𝔭) N𝔭^{-s})^{-1}`
(`dedekindZeta_local_factor_eq_product_artin_local`, `fiberUnderEquiv`); swap the finite character
product out (`Multipliable.tprod_finsetProd`) and apply the abelian Euler product
(`exists_artinLSeries_eulerProduct_abelian`). -/
private theorem tprod_unramified_eq_prod_artinDirichletSeries
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))},
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹)
      = ∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s := by
  classical
  set F : Ideal (𝓞 L) → ℂ := fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹ with hF
  set G : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} → ℂ :=
    fun c ↦ ∏' χ : galoisCharacter K L,
      (1 - (χ (frobeniusClass K L c.1).out : ℂ) * (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹ with hG
  -- `Multipliable.subtype` is avoided: it whnf-explodes on the `Ideal (𝓞 L)` prime subtype.
  -- Restrict the *summable* norm via `Summable.subtype`, then rebuild multipliability.
  have hmulU : Multipliable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))} ↦ F 𝔓.1 := by
    have hsumU : Summable ((fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
        {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (x.1.under (𝓞 K))} → ℝ) :=
      (summable_norm_primeIdeal_factor_sub_one L hs).subtype
        (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))
    have hmul1 : Multipliable fun 𝔓 : {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (x.1.under (𝓞 K))} ↦ F 𝔓.1.1 := by
      simpa [hF] using multipliable_one_add_of_summable
        (f := fun 𝔓 : {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
            UnramifiedIn K L (x.1.under (𝓞 K))} ↦
          (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ - 1) hsumU
    exact (Equiv.multipliable_iff (unramifiedFlattenEquiv K L).symm).mpr hmul1
  have hfibHasProd : ∀ c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      HasProd (fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} ↦ F 𝔓.1.1) (G c) := by
    intro c
    haveI : c.1.IsPrime := c.2.1
    haveI : c.1.IsMaximal := c.2.1.isMaximal (UnramifiedIn.ne_bot K L c.2.2)
    haveI : Finite (c.1.primesOver (𝓞 L)) :=
      (IsDedekindDomain.primesOver_finite c.1 (𝓞 L)).to_subtype
    haveI : Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} :=
      Finite.of_injective
        (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦
          (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : c.1.primesOver (𝓞 L)))
        (fun _ _ hab ↦ Subtype.ext (by simpa using hab))
    haveI : Finite {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
        UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} :=
      Finite.of_equiv _ (fiberUnderEquiv K L c).symm
    have hval : (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c}, F 𝔓.1.1) = G c := by
      simp only [hG]
      rw [← dedekindZeta_local_factor_eq_product_artin_local K L c.1 c.2.2 s hs,
        ← (fiberUnderEquiv K L c).tprod_eq
          (fun 𝔔 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦ F 𝔔.1)]
      rfl
    rw [← hval]
    exact (Multipliable.of_finite).hasProd
  have hsig : HasProd G (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))}, F 𝔓.1) :=
    ((Equiv.sigmaFiberEquiv (underUP K L)).hasProd_iff.mpr hmulU.hasProd).sigma hfibHasProd
  rw [← hsig.tprod_eq]
  simp only [hG]
  simp_rw [tprod_fintype]
  rw [Multipliable.tprod_finsetProd (s := (Finset.univ : Finset (galoisCharacter K L)))
    (f := fun χ : galoisCharacter K L ↦
      fun c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        (1 - (χ (frobeniusClass K L c.1).out : ℂ) * (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹)
    (fun χ _ ↦ multipliable_artinLocalFactor K L χ hs)]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [artinDirichletSeries, ← exists_artinLSeries_eulerProduct_abelian K L χ s hs]

/-- Partition `ζ_L`'s prime-ideal Euler product into the unramified-below and ramified-below halves,
via `HasProd.mul_compl` (the off-the-shelf `tprod_subtype_mul_tprod_subtype_compl` `comp_injective`s
and whnf-times-out). Extracted from `dedekindZeta_eq_prod_artinDirichletSeries` so the
`HasProd.mul_compl`/`HasProd.unique` higher-order unification on the `Ideal (𝓞 L)` prime subtype is
elaborated once. -/
private theorem dedekindZeta_eq_unramifiedNested_mul_ramifiedNested
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹) *
        ∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ := by
  -- `f`/`S` are pinned explicitly so `HasProd.mul_compl` does no higher-order unification
  -- (`?f ∘ Subtype.val`) on the nested `Ideal (𝓞 L)` prime subtype — that is the `whnf` bomb.
  let f : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → ℂ :=
    fun 𝔓 ↦ (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹
  let S : Set {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} :=
    {𝔓 | UnramifiedIn K L (𝔓.1.under (𝓞 K))}
  have hSU := (multipliable_primeIdeal_factor_subtype L hs
    (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  have hSUc := (multipliable_primeIdeal_factor_subtype L hs
    (fun 𝔓 ↦ ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  exact ((hSU.mul_compl (f := f) (s := S) hSUc).unique
    (hasProd_primeIdeal_factor L hs)).symm

/-- The unramified-below half of `ζ_L`'s prime product (in nested-subtype form) equals `∏_χ L_χ`:
flatten the nested subtype with `unramifiedFlattenEquiv`, then apply
`tprod_unramified_eq_prod_artinDirichletSeries`. Extracted so the `Equiv.tprod_eq` reindexing is
elaborated once. -/
private theorem tprod_unramifiedNested_eq_prod_artin
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹)
      = ∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s := by
  rw [← tprod_unramified_eq_prod_artinDirichletSeries K L hs]
  exact Equiv.tprod_eq (unramifiedFlattenEquiv K L)
    (fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1 : ℂ) ^ (-s))⁻¹)

/-- The ramified-below half of `ζ_L`'s prime product (in nested-subtype form) equals the same
product indexed by the flat triply-nested ramified subtype: flatten with `ramifiedFlattenEquiv`.
Extracted so the `Equiv.tprod_eq` reindexing is elaborated once. -/
private theorem tprod_ramifiedNested_eq_ramified
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s : ℂ} :
    (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹)
      = ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ :=
  Equiv.tprod_eq (ramifiedFlattenEquiv K L) fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1 : ℂ) ^ (-s))⁻¹

/-- **The zeta factorisation** (Sharifi 7.1.16, p. 141, with the ramified factor made explicit).
For `1 < Re s`, `ζ_L(s) = (∏_χ L_χ(s)) · R(s)`, where `L_χ = artinDirichletSeries K L χ` is the
Euler product over **unramified** primes only, and the correction `R(s)` is the (finite) product of
the Euler factors `(1 - N𝔓^{-s})^{-1}` over the primes `𝔓` of `𝓞 L` lying over a **ramified**
prime of `𝓞 K`.

The naive identity `ζ_L = ∏_χ L_χ` is false: `L_χ` drops the ramified primes (its ideal coefficient
`χ(𝔭)` is `0` at ramified `𝔭`), whereas `ζ_L = ∏'_{all 𝔓}(1 - N𝔓^{-s})^{-1}` keeps them; `R`
collects exactly the dropped factors. Only finitely many primes ramify, each with finitely many
`𝔓` above, so `R` is a finite product, nonzero for real `s > 1`. -/
theorem dedekindZeta_eq_prod_artinDirichletSeries
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s) *
        ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))},
          (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ := by
  rw [dedekindZeta_eq_unramifiedNested_mul_ramifiedNested K L hs,
    tprod_unramifiedNested_eq_prod_artin K L hs, tprod_ramifiedNested_eq_ramified K L]

/-- The primes `𝔓` of `𝓞 L` lying over a **ramified** `K`-prime form a finite set: only finitely
many `K`-primes ramify (`finite_ramifiedIn`), and each has finitely many primes above it. -/
private instance finite_ramifiedAbove
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := by
  classical
  haveI : Finite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭} :=
    (finite_ramifiedIn K L).to_subtype
  haveI : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
      Finite (𝔭.1.primesOver (𝓞 L)) := fun 𝔭 ↦ by
    haveI : 𝔭.1.IsPrime := 𝔭.2.1
    haveI : 𝔭.1.IsMaximal := 𝔭.2.1.isMaximal 𝔭.2.2.1
    exact (IsDedekindDomain.primesOver_finite 𝔭.1 (𝓞 L)).to_subtype
  refine Finite.of_injective
    (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} ↦
      (show Σ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
          𝔭.1.primesOver (𝓞 L) by
        haveI := 𝔓.2.1
        exact ⟨⟨𝔓.1.under (𝓞 K), inferInstance, Ideal.under_ne_bot (A := 𝓞 K) 𝔓.2.2.1, 𝔓.2.2.2⟩,
          ⟨𝔓.1, 𝔓.2.1, Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)⟩⟩))
    (fun a b hab ↦ Subtype.ext (by simpa using congrArg (fun x ↦ (x.2 : Ideal (𝓞 L))) hab))

/-- For real `s > 1`, `ζ_L(s)` is a (positive) **real** number: it equals the real-cast of its real
part. This is the companion of `dedekindZeta_re_pos_of_one_lt` recording that the value, not just
its real part, is real — the Dirichlet series `∑ₙ (mult n) n^{-s}` has real terms. -/
private theorem dedekindZeta_eq_ofReal_re
    (L : Type*) [Field L] [NumberField L] {s : ℝ} (hs : 1 < s) :
    NumberField.dedekindZeta L (s : ℂ) = ((NumberField.dedekindZeta L (s : ℂ)).re : ℂ) := by
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  set g : ℕ → ℝ := fun n ↦ (idealNormMultiplicity L n : ℝ) * (n : ℝ) ^ (-s) with hg
  have key : ∀ n : ℕ,
      (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) = ((g n : ℝ) : ℂ) := by
    intro n
    have hcast : ((n : ℝ) ^ (-s) : ℝ) = ((n : ℂ) ^ (-(s : ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]; norm_cast
    rw [hg]; push_cast [hcast]; ring
  have hval : NumberField.dedekindZeta L (s : ℂ) = ((∑' n, g n : ℝ) : ℂ) := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs', Complex.ofReal_tsum]
    exact tsum_congr key
  rw [hval, Complex.ofReal_re]

open _root_.Filter _root_.Topology _root_.Set in
/-- The ramified correction factor `R(s) = ∏'_{𝔓 ram-below} (1 - N𝔓^{-s})^{-1}` is a finite product
of factors each continuous at `s = 1` and tending to the finite nonzero limit `(1 - N𝔓^{-1})^{-1}`
(`N𝔓 ≥ 2`). Hence `‖R(s)‖` is bounded away from `0` and `∞` near `s ↓ 1`, so `|log ‖R(s)‖| ≤ C`.
This is the `O(1)` gap between `log ζ_L` and `Σ_χ log ‖L_χ‖` in the corrected factorisation. -/
private theorem log_norm_ramified_factor_bounded
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log ‖∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹‖| ≤
        C := by
  classical
  haveI : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := Fintype.ofFinite _
  set R : ℝ → ℂ := fun s ↦ ∏ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹ with hR
  have hbase : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (Ideal.absNorm 𝔓.1 : ℂ) ≠ 0 := fun 𝔓 ↦ by
    have hne0 : Ideal.absNorm 𝔓.1 ≠ 0 := fun h ↦ 𝔓.2.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast hne0
  have hden1 : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(1 : ℂ))) ≠ 0 :=
    fun 𝔓 ↦ by
    have h2 : 2 ≤ Ideal.absNorm 𝔓.1 := two_le_absNorm 𝔓.2.1 𝔓.2.2.1
    have hlt : ‖(Ideal.absNorm 𝔓.1 : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
      rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by lia : 1 < Ideal.absNorm 𝔓.1))
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hcont : ContinuousAt R 1 := by
    rw [ContinuousAt, hR]
    refine tendsto_finsetProd _ fun 𝔓 _ ↦ ?_
    have hcpow : ContinuousAt (fun s : ℝ ↦ (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ))) 1 :=
      (continuousAt_const_cpow (hbase 𝔓)).comp Complex.continuous_ofReal.continuousAt.neg
    exact (continuousAt_const.sub hcpow).inv₀ (by simpa using hden1 𝔓)
  have hR1_ne : R 1 ≠ 0 :=
    hR ▸ Finset.prod_ne_zero_iff.mpr fun 𝔓 _ ↦ inv_ne_zero (by simpa using hden1 𝔓)
  have hlogcont : ContinuousAt (fun s : ℝ ↦ Real.log ‖R s‖) 1 :=
    hcont.norm.log (norm_ne_zero_iff.mpr hR1_ne)
  refine ⟨|Real.log ‖R 1‖| + 1, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ),
      |Real.log ‖R s‖ - Real.log ‖R 1‖| ≤ 1 := by
    filter_upwards [hlogcont (Metric.closedBall_mem_nhds (Real.log ‖R 1‖) one_pos)] with s hs
    simpa only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] using hs
  filter_upwards [nhdsWithin_le_nhds hev] with s hs
  rw [show (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹) = R s
    by rw [hR]; exact tprod_fintype _]
  have htri : |Real.log ‖R s‖| ≤ |Real.log ‖R s‖ - Real.log ‖R 1‖| + |Real.log ‖R 1‖| := by
    simpa using abs_add_le (Real.log ‖R s‖ - Real.log ‖R 1‖) (Real.log ‖R 1‖)
  linarith

open _root_.Filter _root_.Topology _root_.Set in
/-- **Ingredient A, bounded real-log form.** Taking `log ‖·‖` of the corrected factorisation
`ζ_L(s) = (∏_χ L_χ(s)) · R(s)` and using that `ζ_L(s)` is a positive real gives
`log ζ_L(s) = Σ_χ log‖L_χ(s)‖ + log‖R(s)‖`. Since the ramified correction `‖R(s)‖` is bounded
away from `0` and `∞` near `s ↓ 1` (`log_norm_ramified_factor_bounded`), the gap between
`log ζ_L(s).re` and `Σ_χ log‖L_χ(s)‖` is `O(1)`. This `O(1)` slack is harmless for the pole-order
contradiction in `artinLSeries_one_ne_zero`. -/
private theorem log_dedekindZeta_re_sub_sum_log_norm_artinDirichlet_bounded
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log (NumberField.dedekindZeta L (s : ℂ)).re -
        ∑ χ : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖| ≤ C := by
  obtain ⟨C, hC⟩ := log_norm_ramified_factor_bounded K L
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs1
  have hpos : 0 < (NumberField.dedekindZeta L (s : ℂ)).re :=
    dedekindZeta_re_pos_of_one_lt L s hs1
  have hfact : NumberField.dedekindZeta L (s : ℂ) =
      (∏ χ : galoisCharacter K L, artinDirichletSeries K L χ (s : ℂ)) *
        ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹ := by
    rw [dedekindZeta_eq_prod_artinDirichletSeries K L hs', tprod_fintype]
  have hnorm : ‖NumberField.dedekindZeta L (s : ℂ)‖ = (NumberField.dedekindZeta L (s : ℂ)).re := by
    rw [dedekindZeta_eq_ofReal_re L hs1, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.ofReal_re]
  have hprodχ_ne : (∏ χ : galoisCharacter K L, artinDirichletSeries K L χ (s : ℂ)) ≠ 0 := fun h0 ↦
    hpos.ne' (by rw [hfact, h0, zero_mul, Complex.zero_re])
  have hR_ne : (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹) ≠ 0 :=
    fun h0 ↦ hpos.ne' (by rw [hfact, h0, mul_zero, Complex.zero_re])
  have hχ_ne : ∀ χ ∈ (Finset.univ : Finset (galoisCharacter K L)),
      ‖artinDirichletSeries K L χ (s : ℂ)‖ ≠ 0 := fun χ _ ↦
    norm_ne_zero_iff.mpr fun hχ0 ↦ hprodχ_ne (Finset.prod_eq_zero (Finset.mem_univ χ) hχ0)
  have hsplit : Real.log (NumberField.dedekindZeta L (s : ℂ)).re =
      (∑ χ : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖) +
        Real.log ‖∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹‖ := by
    rw [← hnorm, hfact, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hprodχ_ne) (norm_ne_zero_iff.mpr hR_ne),
      norm_prod, Real.log_prod hχ_ne]
  rw [hsplit]
  simpa using hCs

/-- `1` lies in the L-function analyticity domain `{s : ℂ | 1 - [K:ℚ]⁻¹ < Re s}` (the
geometry-of-numbers half-plane), which is open, so `AnalyticOn` there upgrades to
`AnalyticAt ℂ Lf 1` at the interior point `1`. -/
private theorem analyticAt_one_of_analyticOn_finrankDomain (K : Type*) [Field K] [NumberField K]
    {Lf : ℂ → ℂ} (hLf : AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re}) :
    AnalyticAt ℂ Lf 1 := by
  have hmem : (1 : ℂ) ∈ {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} := by
    have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by
      have : 0 < Module.finrank ℚ K := Module.finrank_pos
      positivity
    simp only [Set.mem_setOf_eq, Complex.one_re]; linarith
  exact hLf.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)

open _root_.Filter _root_.Topology _root_.Set in
/-- **Assembly helper (ii).** For a nontrivial character `χ'`, the L-series `L_{χ'}` extends
analytically across `s = 1` (`artinLSeries_analytic_extension`, the LF4 leaf), hence `‖L_{χ'}(s)‖`
is bounded above on a right neighbourhood of `s = 1`. (Here `L_{χ'}(s) = artinDirichletSeries`,
which agrees with the analytic extension on `Re s > 1`.) -/
private theorem artinDirichletSeries_norm_le_of_ne_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ' : galoisCharacter K L) (hχ' : χ' ≠ 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤ C := by
  obtain ⟨Lf', hLf'_an, hLf'_eq⟩ := artinLSeries_analytic_extension K L m hm χ' hχ'
  have hcont : ContinuousAt Lf' 1 :=
    (analyticAt_one_of_analyticOn_finrankDomain K hLf'_an).continuousAt
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hbdd : ∀ᶠ z in 𝓝 (1 : ℂ), ‖Lf' z‖ ≤ ‖Lf' 1‖ + 1 := by
    filter_upwards [hcont.norm.eventually (Metric.ball_mem_nhds ‖Lf' 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  refine ⟨‖Lf' 1‖ + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmap.eventually hbdd] with s hs1 hbdd_s
  simp only [mem_Ioi] at hs1
  have heq : artinDirichletSeries K L χ' (s : ℂ) = Lf' (s : ℂ) := by
    rw [artinDirichletSeries, ← hLf'_eq (s : ℂ) (by simpa using hs1)]
  rwa [heq]

open _root_.Filter _root_.Topology _root_.Set in
/-- **Assembly helper (i).** The trivial-character L-series `L_1(s) = artinDirichletSeries K L 1 s`
is bounded above by the simple-pole asymptotic of `ζ_K`:
`log‖L_1(s)‖ ≤ log(1/(s-1)) + C` near `s ↓ 1`.

`L_1(s) = ∑'_{𝔞} χ̃_1(𝔞) N𝔞^{-s}` with `‖χ̃_1(𝔞)‖ ≤ 1` (`norm_galoisCharacterOnIdeal_le_one`), so
termwise `‖χ̃_1(𝔞) N𝔞^{-s}‖ ≤ N𝔞^{-s}` and hence `‖L_1(s)‖ ≤ ∑'_{𝔞} N𝔞^{-s} = ζ_K(s)`
(`hasSum_nonzeroIdeal_absNorm_cpow` for `K`). For real `s > 1`, `ζ_K(s) ≥ 1` (the unit-ideal term),
so `0 ≤ log ζ_K(s)` and `log ‖L_1(s)‖ ≤ log ζ_K(s) ≤ log(1/(s-1)) + C`
(`logDedekindZeta_sub_log_inv_sub_one_bounded` for `K`). -/
private theorem log_norm_artinDirichletSeries_one_le
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs1
  have hζ := hasSum_nonzeroIdeal_absNorm_cpow K hs'
  have hnorm_eq : ∀ 𝔞 : NonzeroIdeal K,
      ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ = ((Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))).re := by
    intro 𝔞
    have hpos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero fun h ↦ 𝔞.2 (Ideal.absNorm_eq_zero_iff.mp h)
    have hcast : (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ)) =
        (((Ideal.absNorm 𝔞.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]; norm_cast
    rw [hcast, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : Summable fun 𝔞 : NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ :=
    hζ.summable.norm
  have hsum_norm_eq : (∑' 𝔞 : NonzeroIdeal K, ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖)
      = (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [tsum_congr hnorm_eq, ← Complex.re_tsum hζ.summable, hζ.tsum_eq]
  have hterm : ∀ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
      ‖galoisCharacterOnIdeal K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ ≤
        ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := by
    intro 𝔞
    rw [norm_mul]
    calc ‖galoisCharacterOnIdeal K L 1 𝔞.1‖ * ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖
        ≤ 1 * ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := by
          gcongr; exact norm_galoisCharacterOnIdeal_le_one K L 1 𝔞.1
      _ = ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := one_mul _
  have hsum_term : Summable fun 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦
      ‖galoisCharacterOnIdeal K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hL1_le : ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤ (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [artinDirichletSeries]
    refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
    rw [← hsum_norm_eq]
    exact Summable.tsum_le_tsum hterm hsum_term hsum_norm
  have hζ_ge1 : (1 : ℝ) ≤ (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [← hsum_norm_eq]
    refine le_trans ?_ (hsum_norm.le_tsum (⟨⊤, by simp⟩ : NonzeroIdeal K) fun 𝔞 _ ↦ norm_nonneg _)
    rw [Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, norm_one]
  have hlog_le : Real.log ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤
      Real.log (NumberField.dedekindZeta K (s : ℂ)).re := by
    rcases eq_or_lt_of_le (norm_nonneg (artinDirichletSeries K L 1 (s : ℂ))) with h0 | h0
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hζ_ge1
    · exact Real.log_le_log h0 hL1_le
  exact hlog_le.trans (by linarith [abs_le.mp hCs])

open Classical in
private theorem sum_ite_pole_zero_cancel
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] {χ : galoisCharacter K L} (hχ : χ ≠ 1) (a : ℝ) :
    ∑ χ' : galoisCharacter K L, (if χ' = 1 then a else if χ' = χ then -a else 0) = 0 := by
  have hsplit : ∀ χ' : galoisCharacter K L,
      (if χ' = 1 then a else if χ' = χ then -a else 0) =
        (if χ' = 1 then a else 0) + (if χ' = χ then -a else 0) := fun χ' ↦ by
    by_cases h1 : χ' = 1
    · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ Ne.symm hχ), add_zero]
    · rw [if_neg h1, if_neg h1]; by_cases hc : χ' = χ <;> simp [hc]
  rw [Finset.sum_congr rfl fun χ' _ ↦ hsplit χ', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (1 : galoisCharacter K L), Finset.sum_ite_eq' Finset.univ χ]
  simp

open Classical _root_.Filter _root_.Topology _root_.Set in
/-- **Per-character log bound (Dirichlet's contradiction, assembled over all characters).** Given a
nontrivial `χ` whose χ-factor `L_χ` has an analytic-zero bound `log‖L_χ(s)‖ ≤ -log(1/(s-1)) + Cχ`
near `s ↓ 1`, every character factor `L_{χ'}` satisfies an eventual upper bound of the matching
shape `log‖L_{χ'}(s)‖ ≤ (pole at χ'=1) + (zero at χ'=χ) + C`: the trivial factor is the `ζ_K`-pole
(`log_norm_artinDirichletSeries_one_le`), the `χ`-factor is the supplied zero bound, and every other
factor is `O(1)` via its analytic extension (`artinDirichletSeries_norm_le_of_ne_one`). -/
private theorem log_norm_artinDirichletSeries_le_pole_zero_ite
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) {χ : galoisCharacter K L} {Cχ : ℝ}
    (hCχ : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ)
    (χ' : galoisCharacter K L) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C := by
  by_cases h1 : χ' = 1
  · subst h1
    obtain ⟨C1, hC1⟩ := log_norm_artinDirichletSeries_one_le K L
    exact ⟨C1, by filter_upwards [hC1] with s hs; rwa [if_pos rfl]⟩
  · by_cases hc : χ' = χ
    · subst hc
      exact ⟨Cχ, by filter_upwards [hCχ] with s hs; rwa [if_neg h1, if_pos rfl]⟩
    · obtain ⟨C, hC⟩ := artinDirichletSeries_norm_le_of_ne_one K L m hm χ' h1
      refine ⟨Real.log (max C 1), ?_⟩
      filter_upwards [hC] with s hs
      simp only [if_neg h1, if_neg hc, zero_add]
      have hmax1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
      rcases le_total ‖artinDirichletSeries K L χ' (s : ℂ)‖ 0 with h0 | h0
      · have hz : ‖artinDirichletSeries K L χ' (s : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hz, Real.log_zero]
        exact Real.log_nonneg hmax1
      · rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0', Real.log_zero]; exact Real.log_nonneg hmax1
        · exact Real.log_le_log h0' (le_trans hs (le_max_left _ _))

/-- For real `s > 1` the χ-factor `L_χ(s) = artinDirichletSeries K L χ s` is nonzero: it is a
factor of the corrected factorisation `ζ_L(s) = (∏_{χ'} L_{χ'}(s)) · R(s)`, and `ζ_L(s)` is a
positive real (`dedekindZeta_re_pos_of_one_lt`), so no factor can vanish. -/
private theorem artinDirichletSeries_ne_zero_of_one_lt
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L) {s : ℝ}
    (hs : 1 < s) : artinDirichletSeries K L χ (s : ℂ) ≠ 0 := fun hzero ↦ by
  have hpos : 0 < (NumberField.dedekindZeta L (s : ℂ)).re := dedekindZeta_re_pos_of_one_lt L s hs
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  rw [show NumberField.dedekindZeta L (s : ℂ) = 0 by
    rw [dedekindZeta_eq_prod_artinDirichletSeries K L hs', tprod_fintype,
      Finset.prod_eq_zero (Finset.mem_univ χ) hzero, zero_mul], Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

open Classical _root_.Filter _root_.Topology _root_.Set in
/-- **Pole-cancellation contradiction.** If for a nontrivial `χ` every character factor obeys the
ite-bound `log‖L_{χ'}(s)‖ ≤ (pole at χ'=1) + (zero at χ'=χ) + C χ'` near `s ↓ 1`, then summing over
the finite character group cancels the `ζ_K`-pole (χ'=1) against the supposed zero (χ'=χ), leaving
`log ζ_L(s).re` bounded above — contradicting its divergence to `+∞`
(`logDedekindZeta_re_tendsto_atTop`, modulo the ramified `O(1)` slack
`log_dedekindZeta_re_sub_sum_log_norm_artinDirichlet_bounded`). -/
private theorem false_of_eventually_log_norm_le_pole_zero_ite
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {χ : galoisCharacter K L} (hχ : χ ≠ 1)
    {C : galoisCharacter K L → ℝ} (hC : ∀ χ' : galoisCharacter K L, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ') : False := by
  obtain ⟨CR, hCR⟩ := log_dedekindZeta_re_sub_sum_log_norm_artinDirichlet_bounded K L
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log (NumberField.dedekindZeta L (s : ℂ)).re ≤ (∑ χ', C χ') + CR := by
    filter_upwards [Filter.eventually_all.2 hC, hCR] with s hs_all hCRs
    have hsumle : ∑ χ' : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖
        ≤ ∑ χ', C χ' := by
      calc ∑ χ' : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖
          ≤ ∑ χ' : galoisCharacter K L,
              ((if χ' = 1 then Real.log (1 / (s - 1)) else
                if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ') :=
            Finset.sum_le_sum fun χ' _ ↦ hs_all χ'
        _ = ∑ χ' : galoisCharacter K L, C χ' := by
            rw [Finset.sum_add_distrib, sum_ite_pole_zero_cancel K L hχ (Real.log (1 / (s - 1))),
              zero_add]
    have := abs_le.mp hCRs
    linarith [this.1, this.2]
  obtain ⟨s, hge, hle⟩ :=
    (((logDedekindZeta_re_tendsto_atTop L).eventually_ge_atTop ((∑ χ', C χ') + CR + 1)).and
      hbound).exists
  linarith

open _root_.Filter _root_.Topology _root_.Set in
/-- Sharifi 7.1.19 step 2 (p. 142): non-vanishing of `L(χ,1)` for
nontrivial `χ`. Source argument: if any `L(χ,1) = 0`, the
`log ζ_L = Σ_χ log L(χ,·)` decomposition leads to a sub-asymptotic
strictly weaker than the simple pole `log ζ_L ~ log(1/(s-1))`, a
contradiction. Uses `artinLSeries_analytic_extension` so that
"`L(χ, 1)` is defined" makes sense — the extension brings `s = 1` into
the analyticity domain.

**Stated at cyclotomic generality** (`L = K(μ_m)`): the proof bounds every other nontrivial
factor `L_{χ'}` near `s = 1` via its analytic extension
(`artinDirichletSeries_norm_le_of_ne_one` ⟸ `artinLSeries_analytic_extension`), which — like
the geometry-of-numbers leaf it rests on — is CFT-free only cyclotomically (see the restatement
note on `exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow`, expert review 2026-06-05). -/
theorem artinLSeries_one_ne_zero
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∀ Lf : ℂ → ℂ,
      AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} →
      (∀ s : ℂ, 1 < s.re →
        Lf s = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
          galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) →
      Lf 1 ≠ 0 := by
  classical
  intro Lf hLf_an hLf_eq hLf0
  have hLf_eq' : ∀ s : ℂ, 1 < s.re → Lf s = artinDirichletSeries K L χ s :=
    fun s hs ↦ by rw [hLf_eq s hs, artinDirichletSeries]
  have hLf_at : AnalyticAt ℂ Lf 1 := analyticAt_one_of_analyticOn_finrankDomain K hLf_an
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hLf_ne : ¬ ∀ᶠ z in 𝓝 (1 : ℂ), Lf z = 0 := by
    intro hloc
    obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, Lf (s : ℂ) = 0 ∧ 1 < s :=
      ((hmap.eventually hloc).and self_mem_nhdsWithin).exists
    exact artinDirichletSeries_ne_zero_of_one_lt K L χ hs1
      (by rw [← hLf_eq' _ (by simpa using hs1), hs0])
  obtain ⟨Cχ, hCχ⟩ := analytic_log_norm_le_of_apply_eq_zero hLf_at hLf0 hLf_ne
  have hCχ' : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ := by
    filter_upwards [hCχ, self_mem_nhdsWithin] with s hs hs1
    simp only [mem_Ioi] at hs1
    rwa [← hLf_eq' (s : ℂ) (by simpa using hs1)]
  choose C hC using log_norm_artinDirichletSeries_le_pole_zero_ite K L m hm hCχ'
  exact false_of_eventually_log_norm_le_pole_zero_ite K L _hχ hC

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/Cyclotomic.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Chebotarev's theorem: cyclotomic case

For a number field `K`, an integer `m ≥ 1`, and the cyclotomic extension
`L = K(μ_m)`, the Dirichlet density of primes `𝔭` of `𝓞 K` (unramified in `L`)
whose Frobenius equals a given `σ ∈ Gal(L/K)` is `1 / |Gal(L/K)|`.

The proof is the direct generalisation of Dirichlet's theorem (Sharifi
§7.2.1; Stevenhagen–Lenstra Appendix paragraph 3). The argument:

1. By Frobenius reciprocity for cyclotomic extensions, `χ(σ_𝔭)` depends only
   on `N𝔭 mod m` for every character `χ` of `Gal(L/K)`.
2. The orthogonality relation `Σ_χ χ(σ)^{-1} χ(σ_𝔭) = |G|` if `σ_𝔭 = σ` (and
   `0` otherwise) holds character-by-character.
3. Combining the two and using `log ζ_K(s) ~ Σ_𝔭 N𝔭^{-s}`,
   `log L(χ, s)` bounded for `χ ≠ 1`, and `L(χ, 1) ≠ 0` from
   `ZetaProduct.artinLSeries_one_ne_zero`, the Dirichlet density of
   `{𝔭 : σ_𝔭 = σ}` equals `1 / |G|`.

## Main results

* `Chebotarev.chebotarev_cyclotomic` — the density of
  primes of `K` unramified in `K(μ_m)` with Frobenius equal to `σ` is
  `1 / |Gal(K(μ_m)/K)|`.

## References

* Sharifi, *Algebraic Number Theory*, §7.2.1 (`docs/algnum.pdf`, p. 142).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix
  paragraph 3 (`docs/cheb.pdf`, p. 18).
-/

noncomputable section

open NumberField _root_.Filter _root_.Topology

namespace Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

-- The unramified-prime subtype reindexes the `primeIdealZetaSum` index subtype for the unramified
-- set. The plain-lambda anonymous-constructor form (not an `Equiv` coercion) keeps both projections
-- `rfl`, so `Injective.tsum_eq` / `comp_injective` go through without the coercion whnf-explosion.
omit [NumberField K] [NumberField L] in
private theorem unramifiedPrime_toPrimeNeBot_injective :
    Function.Injective (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ :
        {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})) :=
  fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)

/-! ### Sub-lemmas for `chebotarev_cyclotomic`

Decomposed per Sharifi 7.2.1 proof (p. 142–143). Source quote
(verbatim, p. 142):

> "For a prime 𝔭 of K unramified in L, we have φ_𝔭(ζ_m) = ζ_m^{N𝔭} for a
> primitive mth root of unity ζ_m, and therefore χ(φ_𝔭) depends only on
> N𝔭 modulo m. Much as before, we have log L(χ,s) ~ Σ_𝔭 χ(𝔭) N𝔭^{-s}
> for Re(s) > 1. Given σ ∈ Gal(F(μ_m)/F) with σ(ζ_m) = ζ_m^a for some a
> prime to m, we have Σ_χ χ(σ)χ(𝔭)^{-1} = { 0 if a ≢ N𝔭 mod m, |G|
> otherwise. Now, on the one hand we have Σ_χ χ(σ)^{-1} log L(χ,s) ~ |G|
> Σ_{N𝔭≡a mod m} N𝔭^{-s}, whereas on the other we have Σ_χ χ(σ)^{-1}
> log L(χ,s) ~ log ζ_K(s) ~ log(s-1)^{-1}, since we know that L(χ,1) ≠ 0
> for all nontrivial χ."

Four sub-lemmas:
(i) Cyclotomic Frobenius formula `φ_𝔭(ζ_m) = ζ_m^{N𝔭}`.
(ii) Log-asymptotic `log L(χ,s) ~ Σ_𝔭 χ(𝔭) N𝔭^{-s}`.
(iii) Character orthogonality `Σ_χ χ(σ)χ(𝔭)^{-1} = |G|·[a ≡ N𝔭 mod m]`.
(iv) Two-sided asymptotic comparison yielding the density.
-/

open scoped Classical in
/-- Column orthogonality of the characters of a finite commutative group valued in `ℂˣ`:
`Σ_χ χ(g) = |G|` if `g = 1` and `0` otherwise. This is the only group-theoretic input to the
two cyclotomic orthogonality relations below; `ℂ` has enough roots of unity because it is
algebraically closed. -/
private theorem sum_galoisCharacter_eq_card_or_zero
    (G : Type*) [Group G] [IsMulCommutative G] [Finite G] [Fintype (G →* ℂˣ)] (g : G) :
    (∑ χ : G →* ℂˣ, (χ g : ℂ)) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let : CommGroup G := { mul_comm := mul_comm' }
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := inferInstance
  split_ifs with hg
  · subst hg
    simpa only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
      using congrArg Nat.cast (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
  · exact sum_char_apply_eq_zero_of_ne_one hg

open scoped Classical in
private theorem sum_galoisCharacter_mul_inv_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] [Fintype (galoisCharacter K L)] (σ τ : Gal(L/K)) :
    (∑ χ : galoisCharacter K L, (χ σ : ℂ) * ((χ τ : ℂ))⁻¹)
      = if σ * τ⁻¹ = 1 then (Nat.card Gal(L/K) : ℂ) else 0 := by
  rw [← sum_galoisCharacter_eq_card_or_zero Gal(L/K) (σ * τ⁻¹)]
  exact Finset.sum_congr rfl fun χ _ ↦ by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]

/-- Sharifi 7.2.1 step (iii) — character orthogonality for the cyclotomic
case (p. 142), **matching case**: when `frobeniusClass K L 𝔭 =
ConjClasses.mk σ`, the character sum equals `|G|`. -/
theorem character_orthogonality_cyclotomic_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (_h : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹)
      = (Nat.card Gal(L/K) : ℂ) := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobeniusClass K L 𝔭).out
  have hmk : ConjClasses.mk τ = frobeniusClass K L 𝔭 := Quotient.out_eq _
  have heq : σ * τ⁻¹ = 1 := by
    obtain ⟨c, hc⟩ : IsConj τ σ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (hmk.trans _h)
    rw [SemiconjBy, mul_comm' (c : Gal(L/K))] at hc
    rw [mul_right_cancel hc, mul_inv_cancel]
  rw [sum_galoisCharacter_mul_inv_eq K L σ τ, if_pos heq]

/-- Sharifi 7.2.1 character orthogonality, **non-matching case**:
when `frobeniusClass K L 𝔭 ≠ ConjClasses.mk σ`, the character sum
vanishes. -/
theorem character_orthogonality_cyclotomic_ne
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (_h : frobeniusClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹) = 0 := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobeniusClass K L 𝔭).out
  have hmk : ConjClasses.mk τ = frobeniusClass K L 𝔭 := Quotient.out_eq _
  have hne : σ * τ⁻¹ ≠ 1 := fun hσ ↦
    _h <| hmk.symm.trans (congrArg ConjClasses.mk (mul_inv_eq_one.mp hσ)).symm
  rw [sum_galoisCharacter_mul_inv_eq K L σ τ, if_neg hne]

/-! ### Complex-analytic core of the cyclotomic χ≠1 bound

These `private` helpers carry out the pure complex analysis behind
`artinLSeries_prime_sum_bounded_of_analytic_extension`. They are stated abstractly over an index
type `ι` with a "norm exponent base" `N : ι → ℕ` (`2 ≤ N i`) and a unit-norm coefficient
`c : ι → ℂ`. The substrate is `g(s) = Σ_i -Log(1 - c i · N i⁻ˢ)` (the "log sum") and the per-term
weight `w i s = c i · N i⁻ˢ`. -/

/-- The log sum `g(s) = Σ_i -Log(1 - c i · N i⁻ˢ)` is differentiable at each `s₀ > 1`. -/
private theorem differentiableAt_logSum_of_two_le
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (s₀ : ℝ) (hs₀ : 1 < s₀)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r))) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ ∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) s₀ := by
  set ε : ℝ := (s₀ - 1) / 2 with hε
  set t : Set ℝ := Set.Ioi (1 + ε) with ht
  have htopen : IsOpen t := isOpen_Ioi
  have htconn : IsPreconnected t := (convex_Ioi _).isPreconnected
  have hs₀t : s₀ ∈ t := by rw [ht]; simp only [Set.mem_Ioi]; rw [hε]; linarith
  set g : ι → ℝ → ℂ := fun i s ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) with hg
  set g' : ι → ℝ → ℂ := fun i s ↦
    -((-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) /
        (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) with hg'
  set u : ι → ℝ := fun i ↦ 2 * Real.log (N i) * (N i : ℝ) ^ (-(1 + ε)) with hu
  have hNRpos : ∀ i, (0 : ℝ) < N i := fun i ↦ by have := hN i; positivity
  have hN1 : ∀ i, (1 : ℝ) ≤ N i := fun i ↦ by have := hN i; exact_mod_cast Nat.one_le_of_lt this
  have hlog0 : ∀ i, 0 ≤ Real.log (N i) := fun i ↦ Real.log_nonneg (hN1 i)
  have hwn : ∀ i, ∀ s : ℝ, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hN2s : ∀ i, ∀ s : ℝ, 1 ≤ s → (2 : ℝ) ≤ (N i : ℝ) ^ s := fun i s hs ↦ by
    have h2N : (2 : ℝ) ≤ N i := by have := hN i; exact_mod_cast this
    exact h2N.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
  have hwle : ∀ i, ∀ s ∈ t, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    rw [hwn, Real.rpow_neg (hNRpos i).le,
      inv_le_comm₀ (Real.rpow_pos_of_pos (hNRpos i) _) (by norm_num)]
    linarith [hN2s i s (by linarith)]
  have hslit : ∀ i, ∀ s ∈ t, (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    intro i s hst
    have hlt : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ < 1 := lt_of_le_of_lt (hwle i s hst) (by norm_num)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  have husum : Summable u := by
    have hδpos : 0 < ε / 2 := by linarith
    have hr'1 : 1 < (1 + ε) - ε / 2 := by linarith
    refine Summable.of_nonneg_of_le ?_ ?_ ((hsummr ((1 + ε) - ε / 2) hr'1).mul_left (2 / (ε / 2)))
    · intro i; rw [hu]; have := hlog0 i; positivity
    · intro i
      rw [hu]
      set n : ℝ := (N i : ℝ)
      have hlog : Real.log n ≤ n ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div (hNRpos i).le hδpos
      calc 2 * Real.log n * n ^ (-(1 + ε)) ≤ 2 * (n ^ (ε / 2) / (ε / 2)) * n ^ (-(1 + ε)) := by
            gcongr
        _ = (2 / (ε / 2)) * n ^ (-((1 + ε) - ε / 2)) := by
              rw [show -((1 + ε) - ε / 2) = (ε / 2) + (-(1 + ε)) by ring, Real.rpow_add (hNRpos i)]
              field_simp
              ring
  have hderiv : ∀ i, ∀ s ∈ t, HasDerivAt (g i) (g' i s) s := by
    intro i s hst
    have hN0 : (N i : ℂ) ≠ 0 := by exact_mod_cast (by have := hN i; lia : N i ≠ 0)
    have hpow : HasDerivAt (fun z : ℂ ↦ (N i : ℂ) ^ (-z))
        ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)) (s : ℂ) := by
      have houter : HasDerivAt (fun z : ℂ ↦ (N i : ℂ) ^ z)
          ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ)) (-(s : ℂ)) :=
        (Complex.hasStrictDerivAt_const_cpow (Or.inl hN0)).hasDerivAt
      exact houter.comp (s : ℂ) (hasDerivAt_neg' (s : ℂ))
    have hin : HasDerivAt (fun z : ℂ ↦ 1 - c i * (N i : ℂ) ^ (-z))
        (-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) (s : ℂ) := by
      simpa using (hpow.const_mul (c i)).const_sub 1
    have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - c i * (N i : ℂ) ^ (-z)))
        ((-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) /
          (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) (s : ℂ) := hin.clog (by simpa using hslit i s hst)
    exact (hlog.neg).comp_ofReal
  have hbound : ∀ i, ∀ s ∈ t, ‖g' i s‖ ≤ u i := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    set w : ℂ := c i * (N i : ℂ) ^ (-(s : ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s (by simp [ht, hst])
    have hden : (1 : ℝ) / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
    have hdenpos : 0 < ‖1 - w‖ := by linarith
    have hnum : ‖(-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1))))‖
        = (N i : ℝ) ^ (-s) * Real.log (N i) := by
      rw [show c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1))
          = -(c i * (N i : ℂ) ^ (-(s : ℂ))) * Complex.log (N i : ℂ) by ring]
      rw [norm_neg, norm_mul, norm_neg, ← hw, hwn,
        show Complex.log (N i : ℂ) = ((Real.log (N i) : ℝ) : ℂ) by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (hNRpos i).le],
        Complex.norm_real, Real.norm_of_nonneg (hlog0 i)]
    rw [hg', norm_neg, norm_div, hnum, hu, div_le_iff₀ hdenpos]
    have hrns : 0 ≤ (N i : ℝ) ^ (-s) := Real.rpow_nonneg (hNRpos i).le _
    have hmono : (N i : ℝ) ^ (-s) ≤ (N i : ℝ) ^ (-(1 + ε)) := by
      apply Real.rpow_le_rpow_of_exponent_le (hN1 i); linarith
    have hrn1 : 0 ≤ (N i : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (hNRpos i).le _
    nlinarith [hden, hlog0 i, hrns, hmono, mul_nonneg hrns (hlog0 i), mul_nonneg hrn1 (hlog0 i)]
  have hg0 : Summable fun i ↦ g i s₀ := by
    have hbase : Summable (fun i ↦ (N i : ℝ) ^ (-s₀)) := hsummr s₀ hs₀
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (hbase.mul_left 2)
    set w : ℂ := c i * (N i : ℂ) ^ (-(s₀ : ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s₀ hs₀t
    have hkey : ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := by
      simpa [sub_eq_add_neg] using
        Complex.norm_log_one_add_half_le_self (z := -w) (by simpa using hwlei)
    rw [hg, norm_neg]
    calc ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := hkey
      _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
      _ = 2 * (N i : ℝ) ^ (-s₀) := by rw [hwn i s₀]
  exact (hasDerivAt_tsum_of_isPreconnected husum htopen htconn hderiv hbound hs₀t hg0
    hs₀t).differentiableAt

/-- `exp(g(s)) = ∏_i (1 - w i s)⁻¹` for the log sum `g`, when the weights `w i = c i · N i⁻ˢ` are
summable and `1 - w i` avoids the slit. -/
private theorem cexp_logSum_eq_tprod
    {ι : Type*} (w : ι → ℂ) (hsumw : Summable w) (hslit : ∀ i, (1 - w i) ∈ Complex.slitPlane) :
    Complex.exp (∑' i, -Complex.log (1 - w i)) = ∏' i, (1 - w i)⁻¹ := by
  set f : ι → ℂ := fun i ↦ (1 - w i)⁻¹ with hf
  have hfn : ∀ i, f i ≠ 0 := fun i ↦ inv_ne_zero (Complex.slitPlane_ne_zero (hslit i))
  have hlogf : ∀ i, Complex.log (f i) = -Complex.log (1 - w i) := fun i ↦ by
    rw [hf, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (hslit i))]
  have hsumlog : Summable (fun i ↦ Complex.log (f i)) :=
    (hsumw.clog_one_sub.neg).congr fun i ↦ (hlogf i).symm
  simp_rw [← hlogf]
  exact Complex.cexp_tsum_eq_tprod hfn hsumlog

/-- The derivative of the log sum `g` at `s₀ > 1` equals the logarithmic derivative `Lf'/Lf` of any
function `Lf` with `exp(g s) = Lf ↑s` near `s₀`, differentiable at `↑s₀` with `Lf ↑s₀ ≠ 0`. -/
private theorem hasDerivAt_logSum_eq_logDeriv
    (G : ℝ → ℂ) (G' : ℂ) (s₀ : ℝ) (hs₀ : 1 < s₀) (Lf : ℂ → ℂ) (hG : HasDerivAt G G' s₀)
    (hLfdiff : DifferentiableAt ℂ Lf (s₀ : ℂ))
    (heq : ∀ s : ℝ, 1 < s → Complex.exp (G s) = Lf (s : ℂ)) (hLf0 : Lf (s₀ : ℂ) ≠ 0) :
    G' = deriv Lf (s₀ : ℂ) / Lf (s₀ : ℂ) := by
  have hexpG : HasDerivAt (fun s : ℝ ↦ Complex.exp (G s)) (G' * Complex.exp (G s₀)) s₀ := by
    simpa [mul_comm] using hG.cexp
  have hLfreal : HasDerivAt (fun s : ℝ ↦ Lf (s : ℂ)) (deriv Lf (s₀ : ℂ)) s₀ :=
    (hLfdiff.hasDerivAt).comp_ofReal
  have hev : (fun s : ℝ ↦ Complex.exp (G s)) =ᶠ[𝓝 s₀] (fun s : ℝ ↦ Lf (s : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs using heq s hs
  have hdereq : G' * Complex.exp (G s₀) = deriv Lf (s₀ : ℂ) :=
    hexpG.unique (hLfreal.congr_of_eventuallyEq hev)
  rw [heq s₀ hs₀] at hdereq
  field_simp at hdereq ⊢
  linear_combination hdereq

/-- Mean-value packaging: if `G` is differentiable on `(1, ∞)` with derivative `F`, and `F` is
continuous on the compact `[1, 2]`, then `‖G‖` is bounded as `s ↓ 1`. -/
private theorem norm_bounded_nhdsGT_of_deriv_continuousOn
    (G : ℝ → ℂ) (F : ℝ → ℂ) (hGderiv : ∀ s : ℝ, 1 < s → HasDerivAt G (F s) s)
    (hFcont : ContinuousOn F (Set.Icc 1 2)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖G s‖ ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc (1 : ℝ) 2, ‖F s‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hFcont
  refine ⟨‖G 2‖ + M, ?_⟩
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), s < 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
  simp only [Set.mem_Ioi] at hs1
  have hsub : Set.Icc s 2 ⊆ Set.Icc (1 : ℝ) 2 := Set.Icc_subset_Icc hs1.le le_rfl
  have hdiff : ∀ x ∈ Set.Icc s 2, DifferentiableAt ℝ G x := fun x hx ↦
    (hGderiv x (lt_of_lt_of_le hs1 hx.1)).differentiableAt
  have hbnd : ∀ x ∈ Set.Icc s 2, ‖deriv G x‖ ≤ M := fun x hx ↦ by
    rw [(hGderiv x (lt_of_lt_of_le hs1 hx.1)).deriv]; exact hM x (hsub hx)
  have hmvt : ‖G s - G 2‖ ≤ M * ‖s - 2‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbnd (convex_Icc s 2)
      (Set.right_mem_Icc.mpr hs2.le) (Set.left_mem_Icc.mpr hs2.le)
  have hsm : ‖s - 2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by norm_num))
  calc ‖G s‖ ≤ ‖G s - G 2‖ + ‖G 2‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖G 2‖ + M := by nlinarith [hsm]

/-- The twisted prime sum `∑'_𝔭 χ(Frob 𝔭) N𝔭⁻ˢ` over the unramified primes, as a complex function of
`s`. The `χ = 1` value is the real prime sum `∑'_𝔭 N𝔭⁻ˢ`; the `χ ≠ 1` values are bounded near
`s = 1`. -/
private noncomputable def twistedPrimeSum
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℝ) : ℂ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
    (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))

/-- Each summand of `twistedPrimeSum` has norm `N𝔭⁻ˢ` (since `‖χ(Frob)‖ = 1`), so the family is
summable: it is dominated by the summable real prime sum `Σ_𝔭 N𝔭^{-s}` (for `1 < s`). -/
private theorem summable_twistedPrimeSum
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))) := by
  have hs0 : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    ((summable_prime_absNorm_rpow _ hs).comp_injective
      (unramifiedPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hnorm1 : ∀ c : ConjClasses Gal(L/K), ‖(χ c.out : ℂ)‖ = 1 := fun c ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one
  have hnormterm : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      ‖(χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ =
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ by
    have hpos : 0 < Ideal.absNorm 𝔭.1 := by
      have hne : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦
        UnramifiedIn.ne_bot K L 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
      lia
    rw [norm_mul, hnorm1, one_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
      Complex.ofReal_re]
  exact Summable.of_norm (hs0.congr fun 𝔭 ↦ (hnormterm 𝔭).symm)

/-- For nonzero prime ideals `𝔭` (so `𝔭 ≠ ⊤` and `N𝔭 ≠ 0`), the absolute norm is `≥ 2`. -/
private theorem two_le_absNorm_prime
    (K : Type*) [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia

/-- Per-term tail bound for the log sum: `‖-log(1 - c i N i⁻ˢ) - c i N i⁻ˢ‖ ≤ N i⁻²`, the quadratic
remainder estimate that makes the difference `G(s) - Σ_i c i N i⁻ˢ` bounded uniformly in `s > 1`. -/
private theorem norm_logSumTerm_sub_self_le_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (s : ℝ) (hs : 1 < s)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1) (i : ι) :
    ‖-Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) - c i * (N i : ℂ) ^ (-(s : ℂ))‖
      ≤ (N i : ℝ) ^ (-(2 : ℝ)) := by
  have hNRpos : (0 : ℝ) < N i := by have := hN i; positivity
  have hwn : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    have h1N : (1 : ℝ) < N i := by have := hN i; exact_mod_cast (by lia : 1 < N i)
    have hlt : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  set w : ℂ := c i * (N i : ℂ) ^ (-(s : ℂ)) with hw
  have h2N : (2 : ℝ) ≤ N i := by have := hN i; exact_mod_cast this
  have hwle : ‖w‖ ≤ 1 / 2 := by
    rw [hw, hwn]
    have hNs : (2 : ℝ) ≤ (N i : ℝ) ^ s :=
      le_trans h2N ((Real.rpow_one (N i : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le))
    rw [Real.rpow_neg hNRpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hNRpos _) (by norm_num)]
    linarith
  have hlt : ‖w‖ < 1 := by linarith
  have hkey := Complex.norm_log_one_sub_inv_sub_self_le hlt
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)] at hkey
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ‖-Complex.log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
    refine hkey.trans ?_; nlinarith [sq_nonneg ‖w‖, h1, norm_nonneg w]
  have hwsq : ‖w‖ ^ 2 = (N i : ℝ) ^ (-(2 * s)) := by
    rw [hw, hwn, ← Real.rpow_natCast ((N i : ℝ) ^ (-s)) 2, ← Real.rpow_mul hNRpos.le]
    ring_nf
  exact hsq.trans (hwsq.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))

/-- The log sum `G(s) = Σ_i -log(1 - c i N i⁻ˢ)` is bounded as `s ↓ 1`, given an analytic extension
`Lf` of `exp ∘ G` to an open set `D ⊇ [1, ∞)` with `Lf 1 ≠ 0`. Packages phases 1–3 of the bridge:
`G` is real-differentiable with logarithmic derivative `Lf'/Lf` (continuous on `[1,2]`), so the
mean-value bound applies. -/
private theorem norm_logSum_bounded_nhdsGT_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r)))
    (Lf : ℂ → ℂ) (D : Set ℂ) (hDopen : IsOpen D) (hmemD : ∀ s : ℝ, 1 ≤ s → (s : ℂ) ∈ D)
    (hLf_an : AnalyticOn ℂ Lf D) (hLf0 : Lf 1 ≠ 0)
    (hexpeq : ∀ s : ℝ, 1 < s →
      Complex.exp (∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) = Lf (s : ℂ)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))‖ ≤ C := by
  set G : ℝ → ℂ := fun s ↦ ∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) with hGdef
  have hLf_ne : ∀ s : ℝ, 1 ≤ s → Lf (s : ℂ) ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with hs1 | hs1
    · rw [← hs1]; simpa using hLf0
    · rw [← hexpeq s hs1]; exact Complex.exp_ne_zero _
  have hanNhd : AnalyticOnNhd ℂ Lf D := (hDopen.analyticOn_iff_analyticOnNhd).mp hLf_an
  have hLfdiff : ∀ s : ℝ, 1 ≤ s → DifferentiableAt ℂ Lf (s : ℂ) := fun s hs ↦
    (hanNhd (s : ℂ) (hmemD s hs)).differentiableAt
  set F : ℝ → ℂ := fun s ↦ deriv Lf (s : ℂ) / Lf (s : ℂ) with hF
  have hFcont : ContinuousOn F (Set.Icc 1 2) := by
    have hLfca : ∀ s : ℝ, 1 ≤ s → ContinuousAt (fun s : ℝ ↦ Lf (s : ℂ)) s := fun s hs ↦
      ((hanNhd (s : ℂ) (hmemD s hs)).continuousAt).comp Complex.continuous_ofReal.continuousAt
    have hdLfca : ∀ s : ℝ, 1 ≤ s → ContinuousAt (fun s : ℝ ↦ deriv Lf (s : ℂ)) s := fun s hs ↦
      (((hanNhd (s : ℂ) (hmemD s hs)).deriv).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ hLf_ne s hs.1)
    · exact fun s hs ↦ (hdLfca s hs.1).continuousWithinAt
    · exact fun s hs ↦ (hLfca s hs.1).continuousWithinAt
  have hGderiv : ∀ s : ℝ, 1 < s → HasDerivAt G (F s) s := by
    intro s hs
    have hGdiff : DifferentiableAt ℝ G s :=
      differentiableAt_logSum_of_two_le N c s hs hN hc hsummr
    have hval : deriv G s = F s :=
      hasDerivAt_logSum_eq_logDeriv G (deriv G s) s hs Lf hGdiff.hasDerivAt
        (hLfdiff s hs.le) hexpeq (hLf_ne s hs.le)
    rw [hF] at hval ⊢
    rw [← hval]
    exact hGdiff.hasDerivAt
  exact norm_bounded_nhdsGT_of_deriv_continuousOn G F hGderiv hFcont

/-- The linear sum `Σ_i c i N i⁻ˢ` is bounded as `s ↓ 1` once the log sum
`G(s) = Σ_i -log(1 - c i N i⁻ˢ)` is: it differs from `G` by the quadratically-convergent tail
`Σ_i (-log(1 - c i N i⁻ˢ) - c i N i⁻ˢ)`, uniformly bounded by `Σ_i N i⁻²`. -/
private theorem norm_tsumLinear_bounded_of_logSum_bounded_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r)))
    (hGbdd : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖∑' i, c i * (N i : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  obtain ⟨Cg, hCg⟩ := hGbdd
  have hsumN2 : Summable (fun i ↦ (N i : ℝ) ^ (-(2 : ℝ))) := hsummr 2 one_lt_two
  have hwn : ∀ i, ∀ s : ℝ, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hsumlin : ∀ s : ℝ, 1 < s → Summable (fun i ↦ c i * (N i : ℂ) ^ (-(s : ℂ))) := fun s hs ↦
    Summable.of_norm ((hsummr s hs).congr fun i ↦ (hwn i s).symm)
  have hsumtail : ∀ s : ℝ, 1 < s →
      Summable (fun i ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))
        - c i * (N i : ℂ) ^ (-(s : ℂ))) := fun s hs ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
      (fun i ↦ norm_logSumTerm_sub_self_le_aux N c s hs hN hc i) hsumN2)
  refine ⟨Cg + ∑' i, (N i : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [hCg, self_mem_nhdsWithin] with s hCgs hs1
  simp only [Set.mem_Ioi] at hs1
  have hsumG : Summable (fun i ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) := by
    simpa using (hsumtail s hs1).add (hsumlin s hs1)
  have hPsub : (∑' i, c i * (N i : ℂ) ^ (-(s : ℂ)))
      = (∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))))
        - ∑' i, (-Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))
          - c i * (N i : ℂ) ^ (-(s : ℂ))) := by
    rw [← hsumG.tsum_sub ((hsumG.sub (hsumlin s hs1)).congr fun i ↦ rfl)]
    exact tsum_congr fun i ↦ by ring
  rw [hPsub]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (norm_tsum_le_tsum_norm (hsumtail s hs1).norm).trans
    (((hsumtail s hs1).norm.tsum_le_tsum
      (fun i ↦ norm_logSumTerm_sub_self_le_aux N c s hs1 hN hc i) hsumN2))

/-- **Complex-analytic bridge of Dirichlet's argument (the substantive content of the cyclotomic
case).** Given the analytic extension `Lf` of `L(χ,·)` — analytic on `Z(1-[K:ℚ]⁻¹)` and agreeing
with the ideal Dirichlet series on `Re s > 1` (the `artinLSeries_analytic_extension` / LF4 leaf) —
which is nonzero at `s = 1` (`artinLSeries_one_ne_zero` / LF5), the twisted prime sum
`Σ_𝔭 χ(Frob 𝔭) N𝔭⁻ˢ` stays bounded as `s ↓ 1`. -/
private theorem artinLSeries_prime_sum_bounded_of_analytic_extension
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L)
    (_hχ : χ ≠ 1) (Lf : ℂ → ℂ)
    (hLf_an : AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re})
    (hLf_eq : ∀ s : ℂ, 1 < s.re →
      Lf s = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s))
    (hLf0 : Lf 1 ≠ 0) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  classical
  set ι := {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set N : ι → ℕ := fun 𝔭 ↦ Ideal.absNorm 𝔭.1
  set c : ι → ℂ := fun 𝔭 ↦ (χ (frobeniusClass K L 𝔭.1).out : ℂ) with hc
  set G : ℝ → ℂ := fun s ↦ ∑' 𝔭 : ι, -Complex.log (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) with hGdef
  have hc1 : ∀ 𝔭 : ι, ‖c 𝔭‖ = 1 := fun 𝔭 ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder
      (isOfFinOrder_of_finite (frobeniusClass K L 𝔭.1).out)).norm_eq_one
  have hN2 : ∀ 𝔭 : ι, 2 ≤ N 𝔭 := fun 𝔭 ↦
    two_le_absNorm_prime K 𝔭.1 𝔭.2.1 (UnramifiedIn.ne_bot K L 𝔭.2.2)
  have hsummr : ∀ r : ℝ, 1 < r → Summable (fun 𝔭 : ι ↦ (N 𝔭 : ℝ) ^ (-r)) := fun r hr ↦
    ((summable_prime_absNorm_rpow _ hr).comp_injective
      (unramifiedPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hwn : ∀ 𝔭 : ι, ∀ s : ℝ, ‖c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))‖ = (N 𝔭 : ℝ) ^ (-s) := by
    intro 𝔭 s
    rw [norm_mul, hc1, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN2 𝔭; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : ∀ 𝔭 : ι, ∀ s : ℝ, 1 < s →
      (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    intro 𝔭 s hs
    have h1N : (1 : ℝ) < N 𝔭 := by have := hN2 𝔭; exact_mod_cast (by lia : 1 < N 𝔭)
    have hlt : ‖c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  have hexpeq : ∀ s : ℝ, 1 < s → Complex.exp (G s) = Lf (s : ℂ) := by
    intro s hs
    have hsc : 1 < ((s : ℂ)).re := by simpa using hs
    have hsumw : Summable (fun 𝔭 : ι ↦ c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) :=
      summable_twistedPrimeSum K L χ hs
    rw [hGdef, cexp_logSum_eq_tprod _ hsumw (fun 𝔭 ↦ hslit 𝔭 s hs)]
    rw [show (fun 𝔭 : ι ↦ (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ)))⁻¹)
        = (fun 𝔭 : ι ↦ (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ)
            * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹) from rfl,
      exists_artinLSeries_eulerProduct_abelian K L χ (s : ℂ) hsc, ← hLf_eq (s : ℂ) hsc]
  set D : Set ℂ := {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} with hD
  have hDopen : IsOpen D := by rw [hD]; exact isOpen_lt continuous_const Complex.continuous_re
  have hmemD : ∀ s : ℝ, 1 ≤ s → (s : ℂ) ∈ D := fun s hs ↦ by
    rw [hD]; simp only [Set.mem_setOf_eq, Complex.ofReal_re]
    have hfr : 0 < Module.finrank ℚ K := Module.finrank_pos
    have : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by positivity
    linarith
  exact norm_tsumLinear_bounded_of_logSum_bounded_aux N c hN2 hc1 hsummr
    (norm_logSum_bounded_nhdsGT_aux N c hN2 hc1 hsummr Lf D hDopen hmemD hLf_an hLf0 hexpeq)

/-- **Analytic input of the cyclotomic case (Dirichlet's argument).** For a nontrivial abelian
character `χ`, the twisted prime sum `Σ_𝔭 χ(Frob 𝔭) N𝔭⁻ˢ` stays bounded as `s ↓ 1`. Now discharged
modulo the complex-analytic bridge: produce the analytic extension `Lf` (LF4
`artinLSeries_analytic_extension`, itself ⟸ the geometry-of-numbers leaf
`character_sum_geometry_of_numbers_bound`), note `Lf 1 ≠ 0` (LF5 `artinLSeries_one_ne_zero`), and
feed both to `artinLSeries_prime_sum_bounded_of_analytic_extension`. So this gap is **downstream of
the same geometry-of-numbers leaf** as LF4/LF5; its only extra content is the bridge. -/
private theorem artinLSeries_prime_sum_bounded_of_ne_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [hAb : IsMulCommutative Gal(L/K)] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  obtain ⟨Lf, hLf_an, hLf_eq⟩ := artinLSeries_analytic_extension K L m hm χ hχ
  exact artinLSeries_prime_sum_bounded_of_analytic_extension K L χ hχ Lf hLf_an hLf_eq
    (artinLSeries_one_ne_zero K L m hm χ hχ Lf hLf_an hLf_eq)

/-! ### Assembly helpers for `primeIdealZetaSum_frobeniusFibre_asymp`

The orthogonality collapse runs the character sum `∑_χ (χ σ)⁻¹ · (∑'_𝔭 χ(Frob 𝔭) N𝔭⁻ˢ)` two ways:

* interchanging the finite `∑_χ` with the prime `∑'_𝔭` and collapsing the inner character sum by
  orthogonality gives `|G| · P_σ(s)` (the fibre prime sum, real and nonnegative);
* splitting `∑_χ` into the trivial character `χ = 1` (contributing `∑'_𝔭 N𝔭⁻ˢ` over unramified
  primes, asymptotic to `log(1/(s-1))`) and the nontrivial characters (each bounded by
  `artinLSeries_prime_sum_bounded_of_ne_one`).

Comparing the two yields `|G| · P_σ(s) = log(1/(s-1)) + O(1)`, hence `P_σ(s)/log → 1/|G|`. -/

/-- The character-twist orthogonality collapse, matching case. When `frobeniusClass K L 𝔭 =
ConjClasses.mk σ`, the inner sum `∑_χ (χ σ)⁻¹ · χ(Frob 𝔭)` equals `|G|`. -/
private theorem sum_charTwist_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (h : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭).out : ℂ)) = (Nat.card Gal(L/K) : ℂ) := by
  rw [← character_orthogonality_cyclotomic_eq K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galoisCharacter K L))
      fun χ : galoisCharacter K L ↦ (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]

/-- The character-twist orthogonality collapse, non-matching case. When `frobeniusClass K L 𝔭 ≠
ConjClasses.mk σ`, the inner sum `∑_χ (χ σ)⁻¹ · χ(Frob 𝔭)` vanishes. -/
private theorem sum_charTwist_ne
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (h : frobeniusClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭).out : ℂ)) = 0 := by
  rw [← character_orthogonality_cyclotomic_ne K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galoisCharacter K L))
      fun χ : galoisCharacter K L ↦ (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]

/-- The bare prime sum over the unramified primes is asymptotic to `log(1/(s-1))`: it differs from
the universal prime sum by only finitely many ramified primes, whose bounded contribution is
negligible against `log → ∞`. -/
private theorem primeIdealZetaSum_unramified_div_log_tendsto_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) := by
  set U : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set R : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}
  have hdisj : Disjoint U R :=
    Set.disjoint_left.mpr fun 𝔭 hu hr ↦ hr.2.2 hu.2
  have hcover : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ U ∪ R := fun 𝔭 hp hne ↦ by
    by_cases hunr : UnramifiedIn K L 𝔭
    · exact Or.inl ⟨hp, hunr⟩
    · exact Or.inr ⟨hp, hne, hunr⟩
  have hRfin : R.Finite := finite_ramifiedIn K L
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), primeIdealZetaSum R s ≤ CR := by
    refine ⟨Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ R ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeIdealZetaSum_le_card_of_finite K hRfin (by linarith)
  have hRzero : Tendsto (fun s : ℝ ↦ primeIdealZetaSum R s / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CR))
    filter_upwards [hCR, hL.eventually_gt_atTop 0] with s hub hLpos
    have hRnn : 0 ≤ primeIdealZetaSum R s := by
      rw [primeIdealZetaSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hRnn hLpos.le)]
    gcongr
  have hcomb : Tendsto (fun s : ℝ ↦
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeIdealZetaSum R s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
    simpa using (primeIdealZetaSum_univ_tendsto_log K).sub hRzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd : primeIdealZetaSum U s + primeIdealZetaSum R s =
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := by
    rw [← primeIdealZetaSum_union_of_disjoint hdisj hs,
      primeIdealZetaSum_eq_univ_of_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]

/-- The trivial-character twisted prime sum is the bare unramified prime zeta sum: since
`1(Frob 𝔭) = 1`, every summand of `twistedPrimeSum K L 1 s` is `N𝔭⁻ˢ`. -/
private theorem twistedPrimeSum_one_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (s : ℝ) :
    twistedPrimeSum K L 1 s
      = (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s : ℂ) := by
  have hinj : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hsurj : Function.Surjective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun 𝔭 ↦ ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [twistedPrimeSum, primeIdealZetaSum_def, Complex.ofReal_tsum,
    ← hinj.tsum_eq (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ((1 : galoisCharacter K L) (frobeniusClass K L 𝔭.1).out : ℂ)
        * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))
      (by rw [hsurj.range_eq]; exact Set.subset_univ _)]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [show ((1 : galoisCharacter K L) (frobeniusClass K L 𝔭.1).out : ℂ) = 1 by simp, one_mul,
    show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]

/-- The orthogonality collapse (complex form): the character-twisted sum
`∑_χ (χ σ)⁻¹ · twistedPrimeSum χ s` collapses to `|G| · P_σ(s)`, the prime sum over the Frobenius
fibre `{σ_𝔭 = σ}`. Interchanging `∑_χ` with the prime `∑'_𝔭` and applying `sum_charTwist_eq` /
`sum_charTwist_ne` per prime kills every off-fibre prime and weights each fibre prime by `|G|`. -/
private theorem sum_charTwist_mul_twistedPrimeSum_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) {s : ℝ} (hs : 1 < s) :
    (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (Nat.card Gal(L/K) : ℂ) *
        (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} s : ℂ) := by
  classical
  have hfreal : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) = ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) : ℝ) := fun 𝔭 ↦ by
    rw [show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  have hinterchange : (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ))
            * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) := by
    have hstep : ∀ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s
        = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
            ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ)
              * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) := fun χ ↦ by
      rw [twistedPrimeSum, ← tsum_mul_left]
      exact tsum_congr fun 𝔭 ↦ by ring
    rw [Finset.sum_congr rfl fun χ _ ↦ hstep χ,
      ← Summable.tsum_finsetSum (fun χ _ ↦
        ((summable_twistedPrimeSum K L χ hs).mul_left ((χ σ : ℂ))⁻¹).congr fun 𝔭 ↦ by ring)]
    exact tsum_congr fun 𝔭 ↦ (Finset.sum_mul _ _ _).symm
  have hcollapse : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ))
          * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))
        = if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then
            (Nat.card Gal(L/K) : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) else 0 := fun 𝔭 ↦ by
    have := 𝔭.2.1
    by_cases h : frobeniusClass K L 𝔭.1 = ConjClasses.mk σ
    · rw [sum_charTwist_eq K L m σ 𝔭.1 𝔭.2.2 h, if_pos h]
    · rw [sum_charTwist_ne K L m σ 𝔭.1 𝔭.2.2 h, if_neg h, zero_mul]
  have hfinj : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2.1⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hfibre : primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ} s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
        (if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) else 0) :=
    by
    rw [primeIdealZetaSum_def, ← hfinj.tsum_eq
      (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) else 0)
      ?_]
    · exact tsum_congr fun 𝔭 ↦ (if_pos 𝔭.2.1.2.2).symm
    · rintro 𝔭 h𝔭
      have h : frobeniusClass K L 𝔭.1 = ConjClasses.mk σ := by
        by_contra hne
        exact h𝔭 (if_neg hne)
      exact ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2, h⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [hinterchange, tsum_congr hcollapse, hfibre, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [apply_ite (Complex.ofReal), mul_ite, Complex.ofReal_zero, mul_zero, hfreal 𝔭]

/-- The orthogonality-collapsed master identity (real form): `|G| · P_σ(s)` equals the bare
unramified prime sum `primeIdealZetaSum U s` plus the real part of the `χ ≠ 1` remainder
`∑_{χ≠1} (χ σ)⁻¹ · twistedPrimeSum χ s`. -/
private theorem card_mul_frobeniusFibre_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] [DecidableEq (galoisCharacter K L)] (σ : Gal(L/K))
    {s : ℝ} (hs : 1 < s) :
    (Nat.card Gal(L/K) : ℝ) *
        primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
      = primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
        + (∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
            ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s).re := by
  classical
  set U : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  have hMb : (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (primeIdealZetaSum U s : ℂ)
        + ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
            ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : galoisCharacter K L)),
      show ((1 : galoisCharacter K L) σ : ℂ) = 1 by simp, inv_one, one_mul, twistedPrimeSum_one_eq]
  have heq := (sum_charTwist_mul_twistedPrimeSum_eq K L m σ hs).symm.trans hMb
  have := congrArg Complex.re heq
  simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im] using this

/-- The nontrivial-character remainder `∑_{χ≠1} (χ σ)⁻¹ · twistedPrimeSum χ s` stays bounded as
`s ↓ 1`: each `χ ≠ 1` term is bounded by `artinLSeries_prime_sum_bounded_of_ne_one` (the `‖(χ σ)⁻¹‖
= 1` weight being harmless), and the finite sum of bounds is a bound for the sum. -/
private theorem exists_sum_charTwist_erase_norm_bounded
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    [Fintype (galoisCharacter K L)] [DecidableEq (galoisCharacter K L)] (σ : Gal(L/K)) :
    ∃ CB : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ‖∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
          ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ CB := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  have hterm : ∀ χ : galoisCharacter K L, χ ≠ 1 → ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ hχ ↦ by
    obtain ⟨C, hC⟩ := artinLSeries_prime_sum_bounded_of_ne_one K L m hm χ hχ
    refine ⟨C, ?_⟩
    filter_upwards [hC] with s hs
    have hnorm1 : ‖((χ σ : ℂ))⁻¹‖ = 1 := by
      rw [norm_inv, inv_eq_one]
      exact (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite σ)).norm_eq_one
    rw [norm_mul, hnorm1, one_mul]
    exact hs
  have hCfun : ∀ χ : galoisCharacter K L, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      χ ∈ Finset.univ.erase (1 : galoisCharacter K L) →
        ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ ↦ by
    by_cases hχ : χ = 1
    · refine ⟨0, ?_⟩
      filter_upwards with s hmem
      exact absurd (Finset.mem_erase.mp hmem).1 (not_not.mpr hχ)
    · obtain ⟨C, hC⟩ := hterm χ hχ
      refine ⟨C, ?_⟩
      filter_upwards [hC] with s hs _
      exact hs
  choose C hC using hCfun
  refine ⟨∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), C χ, ?_⟩
  have hall : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
      ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C χ :=
    (eventually_all_finset _).mpr fun χ hmem ↦ (hC χ).mono fun s hs ↦ hs hmem
  filter_upwards [hall] with s hs
  calc ‖∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖
      ≤ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
          ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), C χ :=
      Finset.sum_le_sum fun χ hχ ↦ hs χ hχ

/-- Sharifi 7.2.1 step (iv-a) — the numerator asymptotic. The prime-sum over the Frobenius fibre
`{σ_𝔭 = σ}` is asymptotic to `(1/|G|) log(1/(s-1))` as `s ↓ 1`. -/
theorem primeIdealZetaSum_frobeniusFibre_asymp
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹)) := by
  classical
  have : Fintype (galoisCharacter K L) := Fintype.ofFinite _
  set N : ℕ := Nat.card Gal(L/K) with hN
  have hNpos : 0 < N := Nat.card_pos
  set B : ℝ → ℂ := fun s ↦ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
    ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖B s‖ ≤ CB :=
    exists_sum_charTwist_erase_norm_bounded K L m hm σ
  have hBlog : Tendsto (fun s : ℝ ↦ (B s).re / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CB))
    filter_upwards [hCB, hL.eventually_gt_atTop 0] with s hub hLpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLpos]
    gcongr
    exact (RCLike.abs_re_le_norm (B s)).trans hub
  have hlim : Tendsto (fun s : ℝ ↦ (N : ℝ)⁻¹ *
      (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1))
        + (B s).re / Real.log (1 / (s - 1)))) (𝓝[>] 1) (𝓝 ((N : ℝ)⁻¹)) := by
    have := ((primeIdealZetaSum_unramified_div_log_tendsto_one K L).add hBlog).const_mul (N : ℝ)⁻¹
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hmaster : (N : ℝ) *
      primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
      = primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s + (B s).re := by
    rw [hN]
    exact card_mul_frobeniusFibre_eq K L m σ hs
  rw [← add_div, ← hmaster, mul_div_assoc, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hNpos.ne'), one_mul]

/-- Pure real-analysis glue: if `num(s) / log(1/(s-1)) → c` and
`den(s) / log(1/(s-1)) → 1` as `s ↓ 1`, then `num(s) / den(s) → c`. -/
theorem tendsto_ratio_of_log_asymp_numerator
    (num den : ℝ → ℝ) (c : ℝ)
    (hnum : Tendsto (fun s : ℝ ↦ num s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 c))
    (hden : Tendsto (fun s : ℝ ↦ den s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1)) :
    Tendsto (fun s : ℝ ↦ num s / den s) (𝓝[>] 1) (𝓝 c) := by
  have hL : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) ≠ 0 := by
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), s < 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
    have hpos : (0 : ℝ) < s - 1 := sub_pos.mpr hs1
    exact (Real.log_pos ((one_lt_div₀ hpos).2 (by linarith))).ne'
  exact (div_one c ▸ hnum.div hden one_ne_zero).congr'
    (hL.mono fun s hs ↦ div_div_div_cancel_right₀ hs (num s) (den s))

/-- Sharifi 7.2.1 step (iv) — two-sided log-asymptotic comparison (p. 142).
Source: "on the one hand we have Σ_χ χ(σ)^{-1} log L(χ,s) ~ |G|
Σ_{φ_𝔭=σ} N𝔭^{-s}, whereas on the other we have Σ_χ χ(σ)^{-1} log L(χ,s)
~ log ζ_K(s) ~ log(s-1)^{-1}". Comparing yields density `1/|G|`. -/
theorem cyclotomic_density_from_two_sided_asymp
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹)) :=
  tendsto_ratio_of_log_asymp_numerator _ _ _
    (primeIdealZetaSum_frobeniusFibre_asymp K L m hm σ)
    (primeIdealZetaSum_univ_tendsto_log K)

/-- **Chebotarev's theorem, cyclotomic case** (Sharifi §7.2.1).

For `K` a number field, `m ≥ 1`, and `L = K(μ_m)` the `m`-th cyclotomic
extension of `K`, every `σ ∈ Gal(L/K)` is the Frobenius of a set of primes
of `𝓞 K` (unramified in `L`) of Dirichlet density `1 / |Gal(L/K)|`. -/
theorem chebotarev_cyclotomic
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card Gal(L/K) : ℝ)⁻¹) :=
  cyclotomic_density_from_two_sided_asymp K L m hm σ

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/FixedFieldDensity.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Density transfer through a fixed-field subextension (Sharifi 7.2.2 Step 1)

The cyclic-reduction core of Chebotarev's density theorem. For `σ ∈ Gal(L/K)` and the
fixed field `E = L^⟨σ⟩` (so `L/E` is cyclic of degree `f = ord σ`), a counting argument
over the primes of `L` above a prime of `K` relates the Dirichlet density of the
`σ`-Frobenius fibre of `K` to that of the `σ_E`-Frobenius fibre of `E`:

  δ_K(S) = (f·|C|/|G|)·δ_E(T_σ).

The key result `density_lift_through_fixedField` packages this transfer: given the abelian
(cyclic) density `1/|Gal(L/E)|` of the `E`-fibre, it yields the `K`-fibre density
`|C|/|Gal(L/K)|`.

This is the Step-1 reduction of Sharifi 7.2.2 (p. 143), placed in its own module strictly
below both `Main.lean` (which consumes it for `chebotarev_density`) and `Abelian.lean`
(whose cyclotomic-crossing master leaf reuses it via the compositum `M/F`). The block is
independent of `chebotarev_abelian`: its only ingredients are the Frobenius/inertia counting
of `Frobenius.lean` and the Dirichlet-sum asymptotics of `Density.lean`/`ZetaProduct.lean`.

## Main results

* `Chebotarev.density_lift_through_fixedField` — the cyclic density transfer through `E/K`.

## References

* Sharifi, *Algebraic Number Theory*, Theorem 7.2.2 Step 1 (`docs/algnum.pdf`, p. 143).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix (`docs/cheb.pdf`, p. 18).
-/

noncomputable section

open _root_.Filter NumberField _root_.Topology _root_.Set

open scoped _root_.ENNReal

namespace Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

open scoped Pointwise in
/-- **Equipotent Frobenius fibres** (the "distributed evenly" of Sharifi 7.2.2, p. 143).
For `IsConj σ σ'`, conjugating by the witnessing element is a bijection between the primes
above `𝔭` with `Frob_𝔓 = σ` and those with `Frob_𝔓 = σ'` (via `IsArithFrobAt.conj`), so the
two Frobenius fibres have equal cardinality. -/
theorem frobeniusFibre_card_eq_of_isConj
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (_hunr : UnramifiedIn K L 𝔭)
    (σ σ' : Gal(L/K)) (hc : IsConj σ σ') :
    Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ 𝔓}
      = Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ' 𝔓} := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm c) fun 𝔓 ↦ ?_)
  simp only [MulAction.toPerm_apply]
  constructor
  · rintro ⟨hp, hP, hne, hfrob⟩
    haveI := hp
    haveI := hP
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · rw [← Ideal.smul_bot c]
      exact (MulAction.injective c).ne hne
    · exact hc ▸ hfrob.conj c
  · rintro ⟨hp, hP, hne, hfrob⟩
    haveI := hp
    haveI := hP
    have hsmul : c⁻¹ • (c • 𝔓) = 𝔓 := inv_smul_smul c 𝔓
    haveI hp' : 𝔓.IsPrime := hsmul ▸ (inferInstance : (c⁻¹ • (c • 𝔓)).IsPrime)
    haveI hP' : 𝔓.LiesOver 𝔭 := hsmul ▸ (inferInstance : (c⁻¹ • (c • 𝔓)).LiesOver 𝔭)
    have hne' : 𝔓 ≠ ⊥ := by
      rw [← hsmul, ← Ideal.smul_bot c⁻¹]
      exact (MulAction.injective c⁻¹).ne hne
    refine ⟨hp', hP', hne', ?_⟩
    have hconj := hfrob.conj c⁻¹
    rwa [hsmul, ← hc, show c⁻¹ * (c * σ * c⁻¹) * c⁻¹⁻¹ = σ by group] at hconj

set_option backward.isDefEq.respectTransparency false in
/-- **Balanced fibre count.** If every prime above `𝔭` has Frobenius in the class `C = [σ]`
and conjugate Frobenius values occur equally often (`hequi`), the total number of primes
above `𝔭` is `|C|` times the number with `Frob_𝔓 = σ`: partition by the (class-`C`-valued)
Frobenius via `Finset.card_eq_sum_card_fiberwise`, then `Finset.sum_const` using `hequi`. -/
theorem card_primesAbove_eq_card_carrier_mul_frobeniusFibre
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭) (hCfrob : frobeniusClass K L 𝔭 = C)
    (hequi : ∀ σ' : Gal(L/K), IsConj σ σ' →
      Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
          IsArithFrobAt (𝓞 K) σ 𝔓}
        = Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
          IsArithFrobAt (𝓞 K) σ' 𝔓}) :
    Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
      = Nat.card C.carrier
        * Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
          IsArithFrobAt (𝓞 K) σ 𝔓} := by
  have hpbot : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  haveI : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal hpbot
  haveI : Finite (𝔭.primesOver (𝓞 L)) := (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 L)).to_subtype
  haveI : Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} :=
    Finite.of_injective
      (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} ↦
        (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : 𝔭.primesOver (𝓞 L)))
      fun _ _ hab ↦ Subtype.ext (by simpa using hab)
  haveI : Fintype C.carrier := Fintype.ofFinite _
  have hfinP : ∀ (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hP : 𝔓.LiesOver 𝔭), Finite (𝓞 L ⧸ 𝔓) :=
    fun 𝔓 _ hP ↦ UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  have hmem : ∀ (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hP : 𝔓.LiesOver 𝔭),
      haveI := hfinP 𝔓 hP
      arithFrobAt (𝓞 K) Gal(L/K) 𝔓 ∈ C.carrier := by
    intro 𝔓 _ hP
    haveI := hfinP 𝔓 hP
    rw [ConjClasses.mem_carrier_iff_mk_eq, ← frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr _ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) hP, hCfrob]
  have hconj : ∀ g : C.carrier, IsConj σ g.1 := by
    rintro ⟨g, hg⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hg
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (hσ.trans hg.symm)
  let F : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} → C.carrier := fun 𝔓 ↦
    haveI := 𝔓.2.1
    haveI := hfinP 𝔓.1 𝔓.2.2.1
    ⟨arithFrobAt (𝓞 K) Gal(L/K) 𝔓.1, hmem 𝔓.1 𝔓.2.2.1⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma]
  have hfib : ∀ g : C.carrier,
      Nat.card {𝔓 // F 𝔓 = g}
        = Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
            IsArithFrobAt (𝓞 K) σ 𝔓} := by
    intro g
    rw [hequi g.1 (hconj g)]
    refine Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, ?_⟩,
      fun x ↦ ⟨⟨x.1, by obtain ⟨hp, hP, hne, _⟩ := x.2; exact ⟨hp, hP, hne⟩⟩, ?_⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · haveI := x.1.2.1
      haveI := hfinP x.1.1 x.1.2.2.1
      rw [← Subtype.ext_iff.mp x.2]
      exact IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) x.1.1
    · obtain ⟨hp, hP, hne, hg⟩ := x.2
      haveI := hp
      haveI := hP
      haveI := hfinP x.1 hP
      haveI : Algebra.IsUnramifiedAt (𝓞 K) x.1 :=
        Ideal.ramificationIdx_eq_one_iff.mp
          ((Ideal.ramificationIdx'_eq_ramificationIdx (x.1.under (𝓞 K)) x.1
            (Ideal.IsIntegral.comap_ne_bot (𝓞 K) hne)).symm.trans
            (UnramifiedIn.ramificationIdx_eq_one K L hunr x.1 hP))
      exact Subtype.ext (eq_arithFrobAt_of_isArithFrobAt K L x.1 g.1 hg).symm
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- **Even distribution of Frobenius over the conjugacy class** (Sharifi 7.2.2 Step 1,
p. 143). The Frobenius elements of the primes above `𝔭` sweep out the conjugacy class
`C = [σ]` evenly, so the number of primes above `𝔭` with `Frob_𝔓 = σ` times `|C|` equals
the total number of primes above `𝔭`. -/
theorem count_frobenius_eq_sigma_mul_card_carrier
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (_hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (_hCfrob : frobeniusClass K L 𝔭 = C) :
    Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭)
        (_ : 𝔓 ≠ ⊥), IsArithFrobAt (𝓞 K) σ 𝔓}
      * Nat.card C.carrier
      = Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} :=
  (mul_comm _ _).trans (card_primesAbove_eq_card_carrier_mul_frobeniusFibre K L σ C _hσ 𝔭 hunr
    _hCfrob fun σ' hc ↦ frobeniusFibre_card_eq_of_isConj K L 𝔭 hunr σ σ' hc).symm

/-- Sharifi 7.2.2 Step 1, above-counting (p. 143). Verbatim source quote:
"exactly `|G|/f|C|` of these have Frobenius σ". For a prime `𝔭` of
`𝓞 K` with Frobenius class `C` and a representative `σ ∈ C`, the count
of primes `𝔓` of `𝓞 L` above `𝔭` with `Frob_𝔓 = σ` is `|G|/(f·|C|)`.

This is the substantive new sub-lemma for the conjugacy-class →
cyclic reduction; the fixed-field cyclic-subextension setup
(`E = L^⟨σ⟩`, `[L:E] = ord σ`) is mathlib's `IntermediateField.fixedField`
and `IsGalois.card_aut_eq_finrank` applied at `⟨σ⟩`, and the density-lift
formula `δ_K(S) = (f|C|/|G|) δ_E(T_σ)` follows from this counting
together with `Σ N𝔭^{-s} ~ Σ NP^{-s}` (Sharifi 7.1.12 applied to both
`K` and `E`). -/
theorem count_primes_above_with_frobenius_eq_sigma
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (_hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (_hCfrob : frobeniusClass K L 𝔭 = C) :
    Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭)
        (_ : 𝔓 ≠ ⊥), IsArithFrobAt (𝓞 K) σ 𝔓}
      * orderOf σ * Nat.card C.carrier
      = Nat.card Gal(L/K) := by
  rw [mul_right_comm,
    count_frobenius_eq_sigma_mul_card_carrier K L σ C _hσ 𝔭 hunr _hCfrob]
  exact card_primesAbove_mul_orderOf_eq K L σ C _hσ 𝔭 hunr _hCfrob

omit [IsGalois K L] in
/-- The ratio of the full prime-ideal zeta sums over an intermediate field `E` and
over `K` tends to `1` as `s ↓ 1`. Both `Σ_univ^{↥E}` and `Σ_univ^K` are asymptotic to
`log(1/(s-1))` (`primeIdealZetaSum_univ_tendsto_log`, the `↥E` instance via
`NumberField.of_intermediateField`), so their ratio of ratios cancels. This is the
Lean form of Sharifi's "`Σ_𝔭 N𝔭^{-s} ~ Σ_P NP^{-s}`" (p. 143). -/
private theorem univ_ratio_E_K_tendsto_one (E : IntermediateField K L) :
    Tendsto (fun s : ℝ ↦ primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥E))) s
        / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s) (𝓝[>] 1) (𝓝 1) := by
  have hcancel := (primeIdealZetaSum_univ_tendsto_log (↥E)).div
    (primeIdealZetaSum_univ_tendsto_log K) one_ne_zero
  rw [one_div_one] at hcancel
  refine hcancel.congr' ?_
  filter_upwards [tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop 0] with s hs
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hs.ne']

open scoped Pointwise in
/-- **Frobenius restricts through the tower** (the E-bridge core, Sharifi 7.2.2 p. 143).
For an intermediate field `E` and an unramified prime `𝔓` of `𝓞 L` whose residue field over
`𝓞 ↥E` has the same cardinality as over `𝓞 K` (`hnorm`; the "`𝔓 ∩ E` has degree one over
`K`" condition of Sharifi p. 143), the `E`-Frobenius `Frob^E_𝔓` restricted to `Gal(L/K)`
equals the `K`-Frobenius `Frob^K_𝔓`.

Both are characterized as raising residue classes to a fixed power
(`IsArithFrobAt`): `Frob^K_𝔓` to the `N(𝔓 ∩ 𝓞 K)`-th and `Frob^E_𝔓` to the
`N(𝔓 ∩ 𝓞 ↥E)`-th. The restricted automorphism `(Frob^E_𝔓).restrictScalars K` acts on `𝓞 L`
exactly as `Frob^E_𝔓` does (`AlgEquiv.restrictScalars_apply`), so by `hnorm` it raises
residue classes to the `N(𝔓 ∩ 𝓞 K)`-th power too, i.e. it is a `K`-Frobenius at `𝔓`. The two
`K`-Frobenii then coincide by the uniqueness at an unramified prime
(`IsArithFrobAt.mul_inv_mem_inertia` + trivial inertia).

mathlib has only `isConj_arithFrobAt` (conjugacy of `arithFrobAt` at primes over the same
base); the restriction-through-a-subextension identity is the new tower content. -/
theorem arithFrobAt_restrictScalars_eq (E : IntermediateField K L)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hunrK : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1)
    (_hunrE : Ideal.ramificationIdx' (𝔓.under (𝓞 ↥E)) 𝔓 = 1)
    (hnorm : Nat.card (𝓞 ↥E ⧸ 𝔓.under (𝓞 ↥E)) = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))) :
    haveI : IsScalarTower K ↥E L := E.isScalarTower_mid'
    haveI : Finite (𝓞 L ⧸ 𝔓) :=
      Ideal.finiteQuotientOfFreeOfNeBot 𝔓 (ne_bot_of_ramificationIdx_eq_one K L hunrK)
    haveI : IsGalois (↥E) L := IsGalois.tower_top_intermediateField E
    (arithFrobAt (𝓞 ↥E) Gal(L/(↥E)) 𝔓).restrictScalars K = arithFrobAt (𝓞 K) Gal(L/K) 𝔓 := by
  haveI : IsScalarTower K ↥E L := E.isScalarTower_mid'
  haveI : IsGalois (↥E) L := IsGalois.tower_top_intermediateField E
  haveI : IsGaloisGroup Gal(L/(↥E)) (↥E) L := IsGaloisGroup.of_isGalois (↥E) L
  haveI hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hunrK
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  set σE := arithFrobAt (𝓞 ↥E) Gal(L/(↥E)) 𝔓 with hσE
  have hKfrob1 : IsArithFrobAt (𝓞 K) (σE.restrictScalars K) 𝔓 := by
    intro x
    have hact : (σE.restrictScalars K) • x = σE • x := Subtype.ext (by
      change (σE.restrictScalars K) • (x : L) = σE • (x : L)
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, AlgEquiv.restrictScalars_apply])
    change (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) (σE.restrictScalars K)) x
      - x ^ Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) ∈ 𝔓
    rw [show x ^ Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))
          = x ^ Nat.card (𝓞 ↥E ⧸ 𝔓.under (𝓞 ↥E)) by rw [hnorm],
      show (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) (σE.restrictScalars K)) x = σE • x by
        rw [← hact]
        rfl]
    exact IsArithFrobAt.arithFrobAt (𝓞 ↥E) Gal(L/(↥E)) 𝔓 x
  have hmem := hKfrob1.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)
  rw [inertiaGroup_trivial_of_unramified K L 𝔓 hunrK, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

open scoped Pointwise in
/-- **The decomposition group of `𝔓` equals `Gal(L/E)`** (Sharifi 7.2.2 p. 143, "`P` is by
definition inert in `L`"). For an unramified `𝔓` of `𝓞 L` over `𝔭 = 𝔓 ∩ 𝓞 K` whose
`K`-Frobenius is `σ`, with `E = L^⟨σ⟩` and `f = ord σ = [L : E]`, the decomposition group
`D_𝔓 = stab_{Gal(L/K)} 𝔓` is cyclic of order `f` generated by `Frob^K_𝔓 = σ`, hence equals
`⟨σ⟩ = fixingSubgroup E`. Therefore the stabiliser of `𝔓` inside `Gal(L/E)` is everything:
every `E`-automorphism fixes `𝔓` (its restriction to `K` lies in `⟨σ⟩ = D_𝔓`). In particular
`𝔓` is the unique prime of `𝓞 L` above `𝔓 ∩ 𝓞 E`. -/
private theorem stabilizer_intermediate_eq_top_of_frobenius
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunrK : UnramifiedIn K L (𝔓.under (𝓞 K))) (hPK : 𝔓.LiesOver (𝔓.under (𝓞 K)))
    (hfrob : IsArithFrobAt (𝓞 K) σ 𝔓)
    (_horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    MulAction.stabilizer
        Gal(L/↥(IntermediateField.fixedField (Subgroup.zpowers σ))) 𝔓 = ⊤ := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  have hraK := UnramifiedIn.ramificationIdx_eq_one K L hunrK 𝔓 hPK
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hraK
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := UnramifiedIn.ne_bot K L hunrK
  haveI : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  haveI : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  haveI : Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    letI : Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
    letI : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have hmem : σ ∈ MulAction.stabilizer Gal(L/K) 𝔓 := hfrob.mem_stabilizer
  have hinertK : (𝔓.under (𝓞 K)).inertiaDeg' 𝔓 = orderOf σ := by
    rw [Ideal.inertiaDeg'_algebraMap, orderOf_eq_finrank_of_isArithFrobAt K L σ 𝔓 hraK hfrob]
  have hcardstab' : Nat.card (MulAction.stabilizer Gal(L/K) 𝔓) = orderOf σ := by
    rw [Ideal.card_stabilizer_eq (𝔓.under (𝓞 K)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 Gal(L/K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot, hraK, one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg (𝔓.under (𝓞 K)) 𝔓 Gal(L/K),
      ← Ideal.inertiaDeg'_eq_inertiaDeg (𝔓.under (𝓞 K)) 𝔓, hinertK]
  have hstab : Subgroup.zpowers σ = MulAction.stabilizer Gal(L/K) 𝔓 :=
    Subgroup.eq_of_le_of_card_ge (by rwa [Subgroup.zpowers_le])
      (by rw [Nat.card_zpowers, hcardstab'])
  rw [eq_top_iff]
  intro τ _
  rw [MulAction.mem_stabilizer_iff]
  change τ • 𝔓 = 𝔓
  have hmemfix : τ.restrictScalars K
      ∈ IntermediateField.fixingSubgroup (IntermediateField.fixedField (Subgroup.zpowers σ)) :=
    fun x ↦ τ.commutes x
  rw [IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers σ)] at hmemfix
  have hstabmem : τ.restrictScalars K ∈ MulAction.stabilizer Gal(L/K) 𝔓 := hstab ▸ hmemfix
  exact MulAction.mem_stabilizer_iff.mp hstabmem

open scoped Pointwise in
/-- **The fixed-field prime below `𝔓` has degree one over `K`** (Sharifi 7.2.2 p. 143, "`P` has
degree one over `K`"). Continuing from `stabilizer_intermediate_eq_top_of_frobenius`: with
`P = 𝔓 ∩ 𝓞 E`, since `𝔓` is unramified over `K` the ramification index `e(𝔓 ∣ P) = 1`, and the
decomposition group of `𝔓` in `Gal(L/E)` being all of `Gal(L/E)` forces the inertia degree
`f(𝔓 ∣ P) = [L : E] = f`, hence by the tower law `f(P ∣ 𝔭) = f(𝔓 ∣ 𝔭)/f(𝔓 ∣ P) = f/f = 1`.
The residue field of `P` over `K` is therefore trivial, i.e. `N P = N 𝔭`. -/
private theorem inertiaDeg_under_E_eq_one_of_frobenius
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunrK : UnramifiedIn K L (𝔓.under (𝓞 K))) (hPK : 𝔓.LiesOver (𝔓.under (𝓞 K)))
    (hfrob : IsArithFrobAt (𝓞 K) σ 𝔓)
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    Ideal.ramificationIdx'
        (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓 = 1
      ∧ (𝔓.under (𝓞 K)).inertiaDeg'
          (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) = 1
      ∧ Nat.card (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
            ⧸ 𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))
          = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) := by
  set E := IntermediateField.fixedField (Subgroup.zpowers σ) with hE
  haveI : IsScalarTower K ↥E L := E.isScalarTower_mid'
  haveI : IsGalois (↥E) L := IsGalois.tower_top_intermediateField _
  have hraK := UnramifiedIn.ramificationIdx_eq_one K L hunrK 𝔓 hPK
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hraK
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := UnramifiedIn.ne_bot K L hunrK
  haveI : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  haveI : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  haveI hPEp : (𝔓.under (𝓞 ↥E)).IsPrime := inferInstance
  haveI hPK' : 𝔓.LiesOver (𝔓.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓)
  haveI hPEK : (𝔓.under (𝓞 ↥E)).LiesOver (𝔓.under (𝓞 K)) := inferInstance
  haveI hPPE : 𝔓.LiesOver (𝔓.under (𝓞 ↥E)) := Ideal.over_under (A := 𝓞 ↥E) (P := 𝔓)
  have hpEbot : 𝔓.under (𝓞 ↥E) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 ↥E) hPbot
  haveI : (𝔓.under (𝓞 ↥E)).IsMaximal := hPEp.isMaximal hpEbot
  have hraE : Ideal.ramificationIdx' (𝔓.under (𝓞 ↥E)) 𝔓 = 1 := by
    have htower := Ideal.ramificationIdx'_algebra_tower' (𝔓.under (𝓞 K)) (𝔓.under (𝓞 ↥E)) 𝔓
    rw [hraK] at htower
    exact Nat.eq_one_of_mul_eq_one_left htower.symm
  haveI : Algebra.IsSeparable (𝓞 ↥E ⧸ 𝔓.under (𝓞 ↥E)) (𝓞 L ⧸ 𝔓) := by
    letI : Field (𝓞 ↥E ⧸ 𝔓.under (𝓞 ↥E)) := Ideal.Quotient.field _
    letI : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have hstabE : MulAction.stabilizer Gal(L/(↥E)) 𝔓 = ⊤ :=
    stabilizer_intermediate_eq_top_of_frobenius σ 𝔓 hunrK hPK hfrob horderE
  have hcardE : Nat.card (MulAction.stabilizer Gal(L/(↥E)) 𝔓)
      = (𝔓.under (𝓞 ↥E)).ramificationIdxIn (𝓞 L) * (𝔓.under (𝓞 ↥E)).inertiaDegIn (𝓞 L) :=
    Ideal.card_stabilizer_eq (𝔓.under (𝓞 ↥E)) 𝔓
  rw [hstabE, Subgroup.card_top,
    Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 ↥E)) 𝔓 Gal(L/(↥E)),
    ← Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 ↥E)) 𝔓 hpEbot, hraE, one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg (𝔓.under (𝓞 ↥E)) 𝔓 Gal(L/(↥E)),
    ← Ideal.inertiaDeg'_eq_inertiaDeg (𝔓.under (𝓞 ↥E)) 𝔓,
    Ideal.inertiaDeg'_algebraMap] at hcardE
  have hinertTower : (𝔓.under (𝓞 K)).inertiaDeg' 𝔓
      = (𝔓.under (𝓞 K)).inertiaDeg' (𝔓.under (𝓞 ↥E))
        * (𝔓.under (𝓞 ↥E)).inertiaDeg' 𝔓 :=
    Ideal.inertiaDeg'_algebra_tower (𝔓.under (𝓞 K)) (𝔓.under (𝓞 ↥E)) 𝔓
  have hinertK : (𝔓.under (𝓞 K)).inertiaDeg' 𝔓 = orderOf σ := by
    rw [Ideal.inertiaDeg'_algebraMap, orderOf_eq_finrank_of_isArithFrobAt K L σ 𝔓 hraK hfrob]
  have hfPE : (𝔓.under (𝓞 ↥E)).inertiaDeg' 𝔓 = orderOf σ := by
    rw [Ideal.inertiaDeg'_algebraMap, ← hcardE, horderE]
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hinertPK : (𝔓.under (𝓞 K)).inertiaDeg' (𝔓.under (𝓞 ↥E)) = 1 := by
    rw [hinertK, hfPE] at hinertTower
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact hinertTower.symm)
  refine ⟨hraE, hinertPK, ?_⟩
  have hnormP : Nat.card (𝓞 ↥E ⧸ 𝔓.under (𝓞 ↥E))
      = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) ^ (𝔓.under (𝓞 K)).inertiaDeg' (𝔓.under (𝓞 ↥E)) := by
    simpa [Submodule.cardQuot_apply, Ideal.absNorm_apply] using
      Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver (𝔓.under (𝓞 ↥E)) (𝔓.under (𝓞 K))
        inferInstance hpbot
  rw [hnormP, hinertPK, pow_one]

open scoped Pointwise in
/-- **`𝔓` is the unique prime of `𝓞 L` above `𝔓 ∩ 𝓞 E`** (Sharifi 7.2.2 p. 143, "`P` is by
definition inert in `L`"). Since `stabilizer Gal(L/E) 𝔓 = ⊤` and `Gal(L/E)` acts transitively
on the primes above `𝔓 ∩ 𝓞 E`, any prime `𝔔` of `𝓞 L` above `𝔓 ∩ 𝓞 E` equals `𝔓`. -/
private theorem eq_of_liesOver_under_E_of_frobenius
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunrK : UnramifiedIn K L (𝔓.under (𝓞 K))) (hPK : 𝔓.LiesOver (𝔓.under (𝓞 K)))
    (hfrob : IsArithFrobAt (𝓞 K) σ 𝔓)
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (hQ : haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      𝔔.LiesOver (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))) :
    𝔔 = 𝔓 := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  haveI : IsGaloisGroup Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ))))
      (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L := IsGaloisGroup.of_isGalois _ L
  set E := IntermediateField.fixedField (Subgroup.zpowers σ) with hE
  haveI := hQ
  haveI : 𝔓.LiesOver (𝔓.under (𝓞 ↥E)) := Ideal.over_under (A := 𝓞 ↥E) (P := 𝔓)
  have hstabE : MulAction.stabilizer Gal(L/(↥E)) 𝔓 = ⊤ :=
    stabilizer_intermediate_eq_top_of_frobenius σ 𝔓 hunrK hPK hfrob horderE
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (𝔓.under (𝓞 ↥E)) 𝔓 𝔔 Gal(L/(↥E))
  rw [← hτ, MulAction.mem_stabilizer_iff.mp (hstabE ▸ Subgroup.mem_top τ)]

/-- **The fixed-field Frobenius below `𝔓` is `σ_E`** (Sharifi 7.2.2 p. 143). For an L-prime
`𝔓` with `Frob^K_𝔓 = σ` lying over a degree-one (over `K`) prime `P = 𝔓 ∩ 𝓞 E`, the
`E`-Frobenius `Frob^E_𝔓` restricts to `σ`, hence (as `σ_E` also restricts to `σ` and
`restrictScalars` is injective) `Frob^E_𝔓 = σ_E`. -/
private theorem arithFrobAt_E_eq_of_isArithFrobAt
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hunrK : UnramifiedIn K L (𝔓.under (𝓞 K)))
    (hPK : 𝔓.LiesOver (𝔓.under (𝓞 K)))
    (hfrob : IsArithFrobAt (𝓞 K) σ 𝔓)
    (_horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hraE : Ideal.ramificationIdx'
        (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓 = 1)
    (hnorm : Nat.card (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
          ⧸ 𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))
        = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓
      (ne_bot_of_ramificationIdx_eq_one K L (UnramifiedIn.ramificationIdx_eq_one K L hunrK 𝔓 hPK))
    haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
      IsGalois.tower_top_intermediateField _
    arithFrobAt (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
      Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓 = σE := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  have hraK : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1 :=
    UnramifiedIn.ramificationIdx_eq_one K L hunrK 𝔓 hPK
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hraK
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  haveI : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    Ideal.ramificationIdx_eq_one_iff.mp
      ((Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓
        (Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot)).symm.trans hraK)
  have hbridge := arithFrobAt_restrictScalars_eq
    (IntermediateField.fixedField (Subgroup.zpowers σ)) 𝔓 hraK hraE hnorm
  rw [(eq_arithFrobAt_of_isArithFrobAt K L 𝔓 σ hfrob).symm] at hbridge
  exact AlgEquiv.restrictScalars_injective K (hbridge.trans hσE.symm)

/-- For a degree-one fibre prime `P` of `𝓞 E` (unramified in `L`, with `Frob^E_P = [σ_E]`),
there is a prime `𝔓` of `𝓞 L` above `P` whose `K`-Frobenius is `σ`. This is the surjective
half of `card_fibre_E_eq_card_fibre_L` and the witness `frobeniusClass_under_eq_of_mem_fibre`
runs through: lift `P` to a prime of `L`, transport its norm and inertia data down to `E`, and
bridge `Frob^E_𝔓 = σ_E` back to `Frob^K_𝔓 = σ` via `arithFrobAt_restrictScalars_eq`. -/
private theorem exists_arithFrobAt_over_fibrePrime
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) [P.IsPrime]
    (hunrP : UnramifiedIn K L (P.under (𝓞 K)))
    (hPunr : UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P)
    (hPfrob : frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
      = ConjClasses.mk σE)
    (hPdeg : (P.under (𝓞 K)).inertiaDeg' P = 1) (hPbot : P ≠ ⊥) :
    ∃ (𝔓 : Ideal (𝓞 L)) (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver P) (_ : 𝔓 ≠ ⊥),
      𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) = P ∧
        IsArithFrobAt (𝓞 K) σ 𝔓 := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  obtain ⟨𝔓, h𝔓p, h𝔓lo, h𝔓bot⟩ := exists_prime_liesOver
    (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L P hPbot
  haveI := h𝔓p
  haveI := h𝔓lo
  have hPeq : 𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) = P :=
    h𝔓lo.over.symm
  haveI hPPE : 𝔓.LiesOver (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
    Ideal.over_under (A := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) (P := 𝔓)
  have hunderK : 𝔓.under (𝓞 K) = P.under (𝓞 K) := by
    rw [← Ideal.under_under (B := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) 𝔓, hPeq]
  have hunrK : UnramifiedIn K L (𝔓.under (𝓞 K)) := hunderK ▸ hunrP
  haveI : 𝔓.LiesOver (𝔓.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓)
  have hinertPK1 : (𝔓.under (𝓞 K)).inertiaDeg'
      (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) = 1 := by
    rw [hPeq, hunderK]
    exact hPdeg
  have hraE : Ideal.ramificationIdx'
      (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓 = 1 :=
    (Ideal.ramificationIdx'_eq_ramificationIdx
        (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓
        (Ideal.IsIntegral.comap_ne_bot _ h𝔓bot)).trans
      (Ideal.ramificationIdx_eq_one_iff.mpr
        (hPunr.2 𝔓 (h𝔓p.isMaximal h𝔓bot) (hPeq ▸ hPPE)))
  have hnorm : Nat.card (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
        ⧸ 𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))
      = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) := by
    have hnP := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver
      (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) (𝔓.under (𝓞 K))
      inferInstance (UnramifiedIn.ne_bot K L hunrK)
    simp only [Submodule.cardQuot_apply, Ideal.absNorm_apply] at hnP ⊢
    rw [hnP, hinertPK1, pow_one]
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓bot
  have hfrEeqσE : arithFrobAt (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
      Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓 = σE := by
    letI : CommMonoid Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
      IsMulCommutative.instCommMonoid
    have hcl := frobeniusClass_eq_mk_of_isArithFrobAt
      (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L P hPunr _ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
        Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓) (hPeq ▸ hPPE)
    rw [hPfrob] at hcl
    exact isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcl.symm)
  have hfrobK : arithFrobAt (𝓞 K) Gal(L/K) 𝔓 = σ := by
    have hbridge := arithFrobAt_restrictScalars_eq
      (IntermediateField.fixedField (Subgroup.zpowers σ)) 𝔓
      (UnramifiedIn.ramificationIdx_eq_one K L hunrK 𝔓 inferInstance) hraE hnorm
    rw [hfrEeqσE, hσE] at hbridge
    exact hbridge.symm
  exact ⟨𝔓, h𝔓p, hPeq ▸ hPPE, h𝔓bot, hPeq,
    hfrobK ▸ IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓⟩

/-- For a prime `𝔓` of `𝓞 L` above `𝔭` with `K`-Frobenius `σ`, its contraction `𝔓 ∩ 𝓞 E` is a
degree-one fibre prime: unramified in `L`, with `Frob^E = [σ_E]` and `f(· ∣ 𝔭) = 1`. This is
the forward (injective-side) map of the fibre bijection `card_fibre_E_eq_card_fibre_L`, run
through `inertiaDeg_under_E_eq_one_of_frobenius` and `arithFrobAt_E_eq_of_isArithFrobAt`. -/
private theorem under_E_mem_fibre_of_isArithFrobAt
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hP : 𝔓.LiesOver 𝔭) (hPbot : 𝔓 ≠ ⊥)
    (hfrob : IsArithFrobAt (𝓞 K) σ 𝔓) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) ∈
        {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
          P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
          frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
            = ConjClasses.mk σE ∧ (P.under (𝓞 K)).inertiaDeg' P = 1}
      ∧ (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))).LiesOver 𝔭
      ∧ (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) ≠ ⊥ := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  haveI := hP
  have hunderK : 𝔓.under (𝓞 K) = 𝔭 := hP.over.symm
  have hunrK : UnramifiedIn K L (𝔓.under (𝓞 K)) := hunderK ▸ hunr
  haveI : 𝔓.LiesOver (𝔓.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓)
  haveI : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  obtain ⟨hraE, hinPK, hnorm⟩ :=
    inertiaDeg_under_E_eq_one_of_frobenius σ 𝔓 hunrK inferInstance hfrob horderE
  have hfrE := arithFrobAt_E_eq_of_isArithFrobAt σ σE hσE 𝔓 hunrK inferInstance hfrob horderE
    hraE hnorm
  have hunram : UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L
      (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) := by
    refine ⟨Ideal.IsIntegral.comap_ne_bot _ hPbot, fun 𝔔 h𝔔max h𝔔lo ↦ ?_⟩
    haveI := h𝔔max.isPrime
    have h𝔔eq : 𝔔 = 𝔓 := eq_of_liesOver_under_E_of_frobenius σ 𝔓 hunrK inferInstance hfrob
      horderE 𝔔 h𝔔lo
    subst h𝔔eq
    exact Ideal.ramificationIdx_eq_one_iff.mp
      ((Ideal.ramificationIdx'_eq_ramificationIdx
        (𝔔.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔔
        (Ideal.IsIntegral.comap_ne_bot _ hPbot)).symm.trans hraE)
  haveI hPEK : (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))).LiesOver 𝔭 := by
    haveI : (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))).LiesOver
        (𝔓.under (𝓞 K)) := inferInstance
    rwa [hunderK] at this
  haveI hPPE : 𝔓.LiesOver (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
    Ideal.over_under (A := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) (P := 𝔓)
  refine ⟨⟨inferInstance, hunram, ?_, ?_⟩, hPEK, Ideal.IsIntegral.comap_ne_bot _ hPbot⟩
  · rw [frobeniusClass_eq_mk_of_isArithFrobAt
      (↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
      L (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) hunram _ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
        Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) 𝔓) hPPE,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨1, by simp [hfrE]⟩
  · rw [show (𝔓.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))).under (𝓞 K)
        = 𝔓.under (𝓞 K) from Ideal.under_under 𝔓]
    exact hinPK

/-- **Fibre bijection: degree-one `E`-primes with Frobenius `σ_E` ↔ `L`-primes with
Frobenius `σ`** (Sharifi 7.2.2 p. 143). For a prime `𝔭` of `𝓞 K` unramified in `L` with
Frobenius class `[σ]`, the map `𝔓 ↦ 𝔓 ∩ 𝓞 E` is a bijection from the primes `𝔓` of `𝓞 L`
above `𝔭` with `Frob^K_𝔓 = σ` onto the primes `P` of `𝓞 E` above `𝔭`, unramified in `L`,
with `Frob^E_P = [σ_E]` and `f(P ∣ 𝔭) = 1`. Hence the two fibres are equinumerous; combined
with the proven count `count_primes_above_with_frobenius_eq_sigma` this gives the number of
such `P` over `𝔭` as `|G|/(f·|C|)`. -/
private theorem card_fibre_E_eq_card_fibre_L
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (_hCfrob : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    Nat.card {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P ∈ {P | P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
              ∧ frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
                = ConjClasses.mk σE
              ∧ (P.under (𝓞 K)).inertiaDeg' P = 1} ∧ P.LiesOver 𝔭 ∧ P ≠ ⊥}
      = Nat.card {𝔓 : Ideal (𝓞 L) // ∃ (_ : 𝔓.IsPrime) (_ : 𝔓.LiesOver 𝔭) (_ : 𝔓 ≠ ⊥),
          IsArithFrobAt (𝓞 K) σ 𝔓} := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  refine (Nat.card_congr (Equiv.ofBijective
      (fun 𝔓 ↦ ⟨𝔓.1.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))),
        by obtain ⟨_, hP, hPbot, hfrob⟩ := 𝔓.2
           exact under_E_mem_fibre_of_isArithFrobAt σ σE hσE horderE 𝔭 hunr 𝔓.1 hP hPbot hfrob⟩)
      ⟨?_, ?_⟩)).symm
  · rintro ⟨𝔓₁, h𝔓₁, hP₁, hP₁bot, hfrob₁⟩ ⟨𝔓₂, h𝔓₂, hP₂, hP₂bot, hfrob₂⟩ hΦ
    haveI := h𝔓₁
    haveI := h𝔓₂
    haveI := hP₁
    haveI := hP₂
    have hunderK₁ : 𝔓₁.under (𝓞 K) = 𝔭 := hP₁.over.symm
    have hunrK₁ : UnramifiedIn K L (𝔓₁.under (𝓞 K)) := hunderK₁ ▸ hunr
    haveI : 𝔓₁.LiesOver (𝔓₁.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓₁)
    have hΦ' : 𝔓₂.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
        = 𝔓₁.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) :=
      congrArg Subtype.val hΦ |>.symm
    haveI hP₂lo : 𝔓₂.LiesOver
        (𝔓₁.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) := by
      haveI : 𝔓₂.LiesOver
        (𝔓₂.under (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
        Ideal.over_under (A := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) (P := 𝔓₂)
      rwa [hΦ'] at this
    exact Subtype.ext (eq_of_liesOver_under_E_of_frobenius σ 𝔓₁ hunrK₁ inferInstance hfrob₁
      horderE 𝔓₂ hP₂lo).symm
  · rintro ⟨P, ⟨hPp, hPunr, hPfrob, hPdeg⟩, hPlo, hPbot⟩
    haveI := hPp
    haveI := hPlo
    have hunrP : UnramifiedIn K L (P.under (𝓞 K)) := hPlo.over.symm ▸ hunr
    obtain ⟨𝔓, h𝔓p, h𝔓lo, h𝔓bot, hPeq, hfrobK⟩ :=
      exists_arithFrobAt_over_fibrePrime σ σE hσE P hunrP hPunr hPfrob hPdeg hPbot
    haveI := h𝔓p
    haveI := h𝔓lo
    have hunderK : 𝔓.under (𝓞 K) = 𝔭 := by
      rw [← Ideal.under_under (B := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) 𝔓,
        hPeq]
      exact hPlo.over.symm
    haveI hPK𝔓 : 𝔓.LiesOver 𝔭 := hunderK ▸ Ideal.over_under (A := 𝓞 K) (P := 𝔓)
    exact ⟨⟨𝔓, h𝔓p, hPK𝔓, h𝔓bot, hfrobK⟩, Subtype.ext hPeq⟩

/-- **A degree-one fibre prime has `K`-Frobenius class `[σ]`** (Sharifi 7.2.2 p. 143). If `P`
is a prime of `𝓞 E` above an unramified-in-`L` prime `𝔭 = P ∩ 𝓞 K`, unramified in `L`, with
`Frob^E_P = [σ_E]` and degree one over `K`, then the `K`-Frobenius class of `𝔭` is `[σ]`. -/
private theorem frobeniusClass_under_eq_of_mem_fibre
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (_horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) [P.IsPrime]
    (hunrP : UnramifiedIn K L (P.under (𝓞 K)))
    (hPunr : UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P)
    (hPfrob : frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
      = ConjClasses.mk σE)
    (hPdeg : (P.under (𝓞 K)).inertiaDeg' P = 1) (hPbot : P ≠ ⊥) :
    frobeniusClass K L (P.under (𝓞 K)) = ConjClasses.mk σ := by
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  obtain ⟨𝔓, h𝔓p, h𝔓lo, h𝔓bot, hPeq, hfrobK⟩ :=
    exists_arithFrobAt_over_fibrePrime σ σE hσE P hunrP hPunr hPfrob hPdeg hPbot
  haveI := h𝔓p
  haveI := h𝔓lo
  have hunderK : P.under (𝓞 K) = 𝔓.under (𝓞 K) := by
    rw [← hPeq, Ideal.under_under]
  have hunrK : UnramifiedIn K L (𝔓.under (𝓞 K)) := hunderK ▸ hunrP
  haveI : 𝔓.LiesOver (𝔓.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓)
  rw [hunderK,
    frobeniusClass_eq_mk_of_isArithFrobAt K L (𝔓.under (𝓞 K)) hunrK _ 𝔓 hfrobK inferInstance]

/-- **Fibre-counting equality for real-valued sums.** If every fibre `g ⁻¹' {y}` is finite of the
same cardinality `c`, then `Σ_b h(g b) = c · Σ_y h y`: group `b` by its image `g b`, on each fibre
the summand is the constant `h y` summed `c` times. The real-valued equality companion of
`tsum_comp_le_card_fibre_mul`. -/
private theorem tsum_comp_eq_card_fibre_smul {β γ : Type*} (g : β → γ) (h : γ → ℝ) (c : ℝ)
    (hsumm : Summable fun b ↦ h (g b)) (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β))
    (hcard : ∀ y, (Nat.card (g ⁻¹' {y} : Set β) : ℝ) = c) :
    ∑' b, h (g b) = c * ∑' y, h y := by
  rw [← (hsumm.hasSum.tsum_fiberwise g).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_congr fun b : (g ⁻¹' {y} : Set β) ↦ congrArg h b.2, tsum_fintype, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, hcard, mul_comm]

/-- The fibre over an unramified `K`-prime `𝔭` with `Frob^K = [σ]` of the degree-one `E`-primes
with `Frob^E = [σ_E]` has cardinality `|G|/(f·|C|)`, i.e. `(f·|C|)·#fibre = |G|`. Combines the
fibre bijection `card_fibre_E_eq_card_fibre_L` with the count
`count_primes_above_with_frobenius_eq_sigma`. -/
private theorem card_fibre_T1_over_prime
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr𝔭 : UnramifiedIn K L 𝔭)
    (hfrob𝔭 : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    (orderOf σ * Nat.card (ConjClasses.mk σ).carrier) *
        Nat.card {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
          P ∈ {P | P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
                ∧ frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
                  = ConjClasses.mk σE ∧ (P.under (𝓞 K)).inertiaDeg' P = 1}
            ∧ P.LiesOver 𝔭 ∧ P ≠ ⊥}
      = Nat.card Gal(L/K) := by
  rw [card_fibre_E_eq_card_fibre_L σ σE hσE horderE 𝔭 hunr𝔭 hfrob𝔭, mul_comm, ← mul_assoc]
  exact count_primes_above_with_frobenius_eq_sigma K L σ (ConjClasses.mk σ) rfl 𝔭 hunr𝔭 hfrob𝔭

set_option backward.isDefEq.respectTransparency false in
/-- **LEAF A: the degree-one part of `T` carries the main term** (Sharifi 7.2.2 p. 143). For
`1 < s`, the partial Dirichlet sum over the set `T₁` of degree-one (over `K`) primes `P` of
`𝓞 E` above an unramified-in-`L` prime, with `Frob^E_P = [σ_E]`, equals `|G|/(f·|C|)` times the
partial sum over `S` (the primes of `𝓞 K` with `K`-Frobenius class `[σ]`).  The fibre over
each `𝔭 ∈ S` has exactly `|G|/(f·|C|)` such primes `P` (the fibre bijection
`card_fibre_E_eq_card_fibre_L` together with the proven count
`count_primes_above_with_frobenius_eq_sigma`), and `N P = N 𝔭` for degree-one `P`. -/
private theorem primeIdealZetaSum_fibre_eq_smul
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (hσE : letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
        (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
      σE.restrictScalars K = σ)
    [IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (horderE : orderOf σ = Nat.card Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    {s : ℝ} (hs : 1 < s) :
    haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
      (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
    primeIdealZetaSum
        {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
          P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
          frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
            = ConjClasses.mk σE ∧ (P.under (𝓞 K)).inertiaDeg' P = 1 ∧
          UnramifiedIn K L (P.under (𝓞 K))} s
      = ((Nat.card Gal(L/K) : ℝ) / (orderOf σ * Nat.card (ConjClasses.mk σ).carrier))
        * primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
            frobeniusClass K L 𝔭 = ConjClasses.mk σ} s := by
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsGalois (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) L :=
    IsGalois.tower_top_intermediateField _
  set Sset := {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
    frobeniusClass K L 𝔭 = ConjClasses.mk σ} with hSset
  set T₁set := {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
    P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
    frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P = ConjClasses.mk σE ∧
    (P.under (𝓞 K)).inertiaDeg' P = 1 ∧ UnramifiedIn K L (P.under (𝓞 K))} with hT₁set
  set S' := {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ Sset ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} with hS'
  have hgmem : ∀ P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥},
      P.1.under (𝓞 K) ∈ Sset ∧ (P.1.under (𝓞 K)).IsPrime ∧ P.1.under (𝓞 K) ≠ ⊥ := by
    rintro ⟨P, ⟨hPp, hPunr, hPfrob, hPdeg, hunrP⟩, _, hPbot⟩
    haveI := hPp
    refine ⟨⟨inferInstance, hunrP, ?_⟩, inferInstance, UnramifiedIn.ne_bot K L hunrP⟩
    exact frobeniusClass_under_eq_of_mem_fibre σ σE hσE horderE P hunrP hPunr hPfrob hPdeg hPbot
  set g : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} → S' :=
    fun P ↦ ⟨P.1.under (𝓞 K), hgmem P⟩ with hg
  have hnormeq : ∀ P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥},
      (Ideal.absNorm P.1 : ℝ) = (Ideal.absNorm (P.1.under (𝓞 K)) : ℝ) := by
    rintro ⟨P, ⟨hPp, _, _, hPdeg, _⟩, _, hPbot⟩
    haveI := hPp
    have hpbot : P.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
    haveI : P.LiesOver (P.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := P)
    have hpow := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P (P.under (𝓞 K)) inferInstance hpbot
    rw [hPdeg, pow_one] at hpow
    rw [hpow]
  have hcardfib : ∀ 𝔭 : S', (orderOf σ * Nat.card (ConjClasses.mk σ).carrier) *
      Nat.card {P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} // g P = 𝔭} = Nat.card Gal(L/K) := by
    intro 𝔭
    obtain ⟨hp𝔭, hunr𝔭, hfrob𝔭⟩ := 𝔭.2.1
    haveI := hp𝔭
    have hreindex : Nat.card {P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} // g P = 𝔭}
        = Nat.card {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
            P ∈ {P | P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
                  L P ∧ frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
                  = ConjClasses.mk σE ∧ (P.under (𝓞 K)).inertiaDeg' P = 1}
              ∧ P.LiesOver 𝔭.1 ∧ P ≠ ⊥} := by
      refine Nat.card_congr ⟨fun x ↦ ⟨x.1.1, ?_, ?_, x.1.2.2.2⟩,
        fun y ↦ ⟨⟨y.1, ?_, y.2.1.1, y.2.2.2⟩, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨x.1.2.1.1, x.1.2.1.2.1, x.1.2.1.2.2.1, x.1.2.1.2.2.2.1⟩
      · exact ⟨(congrArg Subtype.val x.2).symm ▸ (Ideal.over_under (A := 𝓞 K) (P := x.1.1)).over⟩
      · haveI := y.2.1.1
        have hunderK : y.1.under (𝓞 K) = 𝔭.1 := (y.2.2.1).over.symm
        exact ⟨y.2.1.1, y.2.1.2.1, y.2.1.2.2.1, y.2.1.2.2.2, by rw [hunderK]; exact hunr𝔭⟩
      · exact Subtype.ext (y.2.2.1).over.symm
    rw [hreindex]
    exact card_fibre_T1_over_prime σ σE hσE horderE 𝔭.1 hunr𝔭 hfrob𝔭
  have hfibfin : ∀ 𝔭 : S', Finite {P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} // g P = 𝔭} := by
    intro 𝔭
    haveI := 𝔭.2.2.1
    haveI : 𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
    haveI : Finite (𝔭.1.primesOver
        (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
      (IsDedekindDomain.primesOver_finite 𝔭.1 _).to_subtype
    refine Finite.of_injective (β := 𝔭.1.primesOver
        (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))
      (fun P ↦ ⟨P.1.1, P.1.2.2.1, ?_⟩) ?_
    · haveI := P.1.2.2.1
      exact ⟨(congrArg Subtype.val P.2).symm ▸ (Ideal.over_under (A := 𝓞 K) (P := P.1.1)).over⟩
    · rintro ⟨⟨P, hP⟩, hgP⟩ ⟨⟨Q, hQ⟩, hgQ⟩ hPQ
      simpa using hPQ
  have hordC_pos : (0 : ℝ) < orderOf σ * Nat.card (ConjClasses.mk σ).carrier := by
    have h₁ : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
    have : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
    have h₂ : 0 < Nat.card (ConjClasses.mk σ).carrier := Nat.card_pos
    positivity
  set h : S' → ℝ := fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) with hh
  have hequivfib : ∀ 𝔭 : S', (g ⁻¹' {𝔭} : Set _) ≃
      {P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} // g P = 𝔭} :=
    fun 𝔭 ↦ Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  have hcard : ∀ 𝔭 : S', (Nat.card (g ⁻¹' {𝔭} : Set _) : ℝ)
      = (Nat.card Gal(L/K) : ℝ) / (orderOf σ * Nat.card (ConjClasses.mk σ).carrier) := by
    intro 𝔭
    rw [Nat.card_congr (hequivfib 𝔭), eq_div_iff hordC_pos.ne', mul_comm, ← hcardfib 𝔭]
    push_cast
    ring
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def,
    tsum_congr (fun P ↦ congrArg (· ^ (-s)) (hnormeq P)),
    show (fun P : {P // P ∈ T₁set ∧ P.IsPrime ∧ P ≠ ⊥} ↦
      (Ideal.absNorm (P.1.under (𝓞 K)) : ℝ) ^ (-s)) = (fun P ↦ h (g P)) from rfl]
  exact tsum_comp_eq_card_fibre_smul g h _
    ((summable_prime_absNorm_rpow T₁set hs).congr fun P ↦ congrArg (· ^ (-s)) (hnormeq P)) hfibfin
    hcard

/-! ### Sub-lemmas for `primeIdealZetaSum_T2_div_univ_tendsto_zero` (LEAF B)

The complement `T₂ = T ∖ T₁` of degree-one primes splits into

* `A`: primes `P` of `𝓞 E` whose underlying `K`-prime `𝔭 = P ∩ 𝓞 K` is unramified in `L` but
  whose inertia degree `f(P ∣ 𝔭) ≥ 2`, so `N P = N𝔭^f ≥ N𝔭²` and `N P^{-s} ≤ N𝔭^{-2}`; and
* `B`: primes `P` over one of the finitely many `K`-primes ramified in `L`.

The sum over `A` is bounded by `[E:K]·Σ_𝔭 N𝔭^{-2}` (a fibre-counting argument: each `𝔭` has at
most `[E:K]` primes of `𝓞 E` above it, by `Ideal.card_primesOverFinset_le_finrank`), and the sum
over `B` is bounded by the finite cardinality of `B`. Both are constants in `s`, so
`Σ_{T₂} s ≤ C` for all `s > 1`, whence `Σ_{T₂}/Σ_univ^E → 0` since `Σ_univ^E → ∞`. -/

/-- **Fibre-counting bound for `ℝ≥0∞`-valued sums.** If every fibre `g ⁻¹' {y}` is finite with at
most `d` elements, then `Σ_b f(g b) ≤ d · Σ_y f y`: group `b` by its image `g b`, on each fibre
the summand is the constant `f y`, and the fibre has `≤ d` terms. -/
private theorem tsum_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (f : γ → ℝ≥0∞) (d : ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d : ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y} : Set β) ↦ by rw [b.2])]
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y

/-- **Fibre-counting bound for real-valued sums.** The `ℝ`-valued companion of
`tsum_comp_le_card_fibre_mul`: for nonnegative summable `FA, FK` with `FA b ≤ FK (g b)` and every
fibre `g ⁻¹' {y}` finite of size `≤ d`, the sum `Σ_b FA b` is at most `d · Σ_y FK y`. -/
private theorem tsum_real_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (FA : β → ℝ)
    (FK : γ → ℝ) (d : ℕ) (hsummA : Summable FA) (hsummK : Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, FA b ≤ (d : ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_le_card_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain

omit [IsGalois K L] in
/-- For a degree-`≥ 2` prime `P` of `𝓞 E` over `𝔭 = P ∩ 𝓞 K`, the Dirichlet term is dominated by
the square term of `𝔭`: `N P^{-s} ≤ N𝔭^{-2}` for `1 < s`. Here `N P = N𝔭^{f}` with `f ≥ 2` and
`N𝔭 ≥ 2`, so the exponent `f·s ≥ 2` dominates. -/
private theorem absNorm_rpow_neg_le_under_sq (σ : Gal(L/K))
    (P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) [P.IsPrime]
    (hPb : P ≠ ⊥) {s : ℝ} (hs : 1 < s) (hdeg : 2 ≤ (P.under (𝓞 K)).inertiaDeg' P) :
    (Ideal.absNorm P : ℝ) ^ (-s) ≤ (Ideal.absNorm (P.under (𝓞 K)) : ℝ) ^ (-(2 : ℝ)) := by
  have hppr : (P.under (𝓞 K)).IsPrime := inferInstance
  have hpbot : P.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb
  haveI : P.LiesOver (P.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := P)
  have hpow := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P (P.under (𝓞 K)) hppr hpbot
  have hn2 : 2 ≤ Ideal.absNorm (P.under (𝓞 K)) := by
    have h0 : Ideal.absNorm (P.under (𝓞 K)) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hpbot
    have h1 : Ideal.absNorm (P.under (𝓞 K)) ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hppr.ne_top
    omega
  rw [hpow, Nat.cast_pow,
    ← Real.rpow_natCast (Ideal.absNorm (P.under (𝓞 K)) : ℝ) ((P.under (𝓞 K)).inertiaDeg' P),
    ← Real.rpow_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_of_lt hn2) ?_
  nlinarith [mul_le_mul (show (2 : ℝ) ≤ ((P.under (𝓞 K)).inertiaDeg' P : ℝ) by exact_mod_cast hdeg)
    hs.le (by norm_num) (by positivity : (0 : ℝ) ≤ ((P.under (𝓞 K)).inertiaDeg' P : ℝ))]

omit [IsGalois K L] in
/-- The number of primes of `𝓞 E` over a fixed maximal prime `𝔭` of `𝓞 K` is at most `[E : K]`,
a `Nat.card` repackaging of `Ideal.card_primesOverFinset_le_finrank`. -/
private theorem card_primesOver_le_finrank (σ : Gal(L/K))
    [NoZeroSMulDivisors (𝓞 K) (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭 : 𝔭 ≠ ⊥) :
    Nat.card {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P.IsPrime ∧ P.LiesOver 𝔭}
      ≤ Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) := by
  letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  rw [show {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P.IsPrime ∧ P.LiesOver 𝔭}
      = ↥(𝔭.primesOver (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) from rfl,
    Nat.card_coe_set_eq, ← IsDedekindDomain.coe_primesOverFinset h𝔭, Set.ncard_coe_finset]
  exact Ideal.card_primesOverFinset_le_finrank (R := 𝓞 K)
    (S := 𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))
    (K := K) (L := ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) h𝔭

/-- **The degree-`≥ 2` part of `T₂` is bounded by a constant.** For `1 < s`, the partial sum over
the set `A` of primes `P` of `𝓞 E` whose underlying `K`-prime is unramified in `L` but of inertia
degree `≥ 2` is bounded by `[E:K]·Σ_𝔭 N𝔭^{-2}`. Indeed `N P = N𝔭^{f}` with `f ≥ 2`
(`Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver`), so `N P^{-s} ≤ N𝔭^{-2}` for `s ≥ 1` and
`N𝔭 ≥ 2`; grouping the `E`-primes by their `K`-prime fibre (each of size `≤ [E:K]` via
`Ideal.card_primesOverFinset_le_finrank`) gives the bound. -/
private theorem primeIdealZetaSum_degTwo_le (σ : Gal(L/K)) {s : ℝ}
    (hs : 1 < s) (Aset : Set (Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))))
    (hA : Aset = {P | P.IsPrime ∧ P ≠ ⊥ ∧
      UnramifiedIn K L (P.under (𝓞 K)) ∧ 2 ≤ (P.under (𝓞 K)).inertiaDeg' P}) :
    primeIdealZetaSum Aset s
      ≤ (Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) : ℝ)
        * primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) 2 := by
  letI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : NoZeroSMulDivisors (𝓞 K)
      (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) :=
    ⟨fun {c x} h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun h ↦ RingOfIntegers.algebraMap.injective K _ (by rwa [map_zero])) id⟩
  set AP := {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
    P ∈ Aset ∧ P.IsPrime ∧ P ≠ ⊥} with hAP
  set KP := {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (univ : Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} with hKP
  have hunder : ∀ P : AP, (P.1.under (𝓞 K)).IsPrime ∧ P.1.under (𝓞 K) ≠ ⊥ := by
    rintro ⟨P, hPA, hPp, hPb⟩
    haveI := hPp
    exact ⟨inferInstance, Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb⟩
  set g : AP → KP := fun P ↦ ⟨P.1.under (𝓞 K), mem_univ _, (hunder P).1, (hunder P).2⟩ with hg
  have hterm : ∀ P : AP, (Ideal.absNorm P.1 : ℝ) ^ (-s)
      ≤ (Ideal.absNorm (g P).1 : ℝ) ^ (-(2 : ℝ)) := by
    rintro ⟨P, hPA, hPp, hPb⟩
    haveI := hPp
    rw [hA] at hPA
    exact absNorm_rpow_neg_le_under_sq σ P hPb hs hPA.2.2.2
  have hinj : ∀ 𝔭 : KP, Finite (g ⁻¹' {𝔭} : Set AP) ∧
      Nat.card (g ⁻¹' {𝔭} : Set AP)
        ≤ Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) := by
    intro 𝔭
    haveI := 𝔭.2.2.1
    haveI : 𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
    have hmem : ∀ P : (g ⁻¹' {𝔭} : Set AP), P.1.1.IsPrime ∧ P.1.1.LiesOver 𝔭.1 := by
      rintro ⟨⟨P, hPA, hPp, hPb⟩, hgP⟩
      haveI := hPp
      exact ⟨hPp, ⟨(congrArg Subtype.val hgP : P.under (𝓞 K) = 𝔭.1) ▸
        (Ideal.over_under (A := 𝓞 K) (P := P)).over⟩⟩
    set hmap : (g ⁻¹' {𝔭} : Set AP) → {P : Ideal (𝓞 ↥(IntermediateField.fixedField
        (Subgroup.zpowers σ))) // P.IsPrime ∧ P.LiesOver 𝔭.1} := fun P ↦ ⟨P.1.1, hmem P⟩ with hhmap
    have hmapinj : Function.Injective hmap := by
      rintro ⟨⟨P, hP⟩, hgP⟩ ⟨⟨Q, hQ⟩, hgQ⟩ hPQ
      exact Subtype.ext (Subtype.ext (by simpa only [hhmap, Subtype.mk.injEq] using hPQ))
    haveI : Finite {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P.IsPrime ∧ P.LiesOver 𝔭.1} :=
      (IsDedekindDomain.primesOver_finite 𝔭.1 _).to_subtype
    exact ⟨Finite.of_injective hmap hmapinj, (Nat.card_le_card_of_injective hmap hmapinj).trans
      (card_primesOver_le_finrank σ 𝔭.1 𝔭.2.2.2)⟩
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  exact tsum_real_comp_le_card_fibre_mul g _ _ _ (summable_prime_absNorm_rpow Aset (by linarith))
    (summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) (by norm_num)) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) hterm (fun 𝔭 ↦ (hinj 𝔭).1) (fun 𝔭 ↦ (hinj 𝔭).2)

/-- **The ramified part of `T₂` is a finite set.** The primes `P` of `𝓞 E` whose underlying
`K`-prime is ramified in `L` lie over one of the finitely many ramified `K`-primes
(`finite_ramifiedIn`), and each `K`-prime has finitely many primes of `𝓞 E` above it
(`IsDedekindDomain.primesOver_finite`); hence the set is finite. -/
private theorem ramifiedBelow_finite (σ : Gal(L/K))
    (Bset : Set (Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))))
    (hB : Bset = {P | P.IsPrime ∧ P ≠ ⊥ ∧ ¬ UnramifiedIn K L (P.under (𝓞 K))}) :
    Bset.Finite := by
  apply Set.Finite.subset ((finite_ramifiedIn K L).biUnion (t := fun 𝔭 ↦
    (𝔭.primesOver (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))))) ?_)
  · rw [hB]
    rintro P ⟨hPp, hPb, hPnu⟩
    haveI := hPp
    exact Set.mem_biUnion ⟨inferInstance, Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb, hPnu⟩
      ⟨hPp, Ideal.over_under (A := 𝓞 K) (P := P)⟩
  · rintro 𝔭 ⟨hp, hb, -⟩
    haveI := hp
    haveI : 𝔭.IsMaximal := hp.isMaximal hb
    exact IsDedekindDomain.primesOver_finite 𝔭 _

/-- **LEAF B: the degree-`≥ 2` part of `T` vanishes in the density ratio** (Sharifi 7.2.2
p. 143, "`Σ_𝔭 N𝔭⁻ˢ ~ Σ_P NP⁻ˢ`"). The complement `T₂ = T ∖ T₁` consists of primes `P` of `𝓞 E`
that are either of inertia degree `≥ 2` over `K` (so `N P = N(P ∩ 𝓞 K)^{≥2}`, contributing a
`Θ(Σ_𝔭 N𝔭⁻²ˢ)` tail that is bounded near `s = 1`) or lie over one of the finitely many primes
of `𝓞 K` ramified in `L` (a finite contribution).  Both are `o(Σ_univ^E)` since
`Σ_univ^E → ∞`, so `Σ_{T₂}/Σ_univ^E → 0`.

This is the asymptotic content that the (false) exact identity
`Σ_S = (f|C|/|G|)·Σ_T` elided: the relation `Σ_𝔭 N𝔭⁻ˢ ~ Σ_P NP⁻ˢ` holds only in the
`s → 1⁺` limit, with the higher-degree primes of `E` over `K` forming the discrepancy. -/
private theorem primeIdealZetaSum_T2_div_univ_tendsto_zero
    (σ : Gal(L/K))
    (σE : Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))))
    (T₂set : Set (Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))))
    (hT₂ : T₂set = {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
        P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
        frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
          = ConjClasses.mk σE} \
      {P ∈ {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
          P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
          frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
            = ConjClasses.mk σE} |
        (P.under (𝓞 K)).inertiaDeg' P = 1 ∧ UnramifiedIn K L (P.under (𝓞 K))}) :
    Tendsto (fun s : ℝ ↦ primeIdealZetaSum T₂set s
      / primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField
        (Subgroup.zpowers σ))))) s) (𝓝[>] 1) (𝓝 0) := by
  haveI : IsGalois ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    IsGalois.tower_top_intermediateField _
  set Aset := {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
    P.IsPrime ∧ P ≠ ⊥ ∧ UnramifiedIn K L (P.under (𝓞 K)) ∧
    2 ≤ (P.under (𝓞 K)).inertiaDeg' P} with hAdef
  set Bset := {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
    P.IsPrime ∧ P ≠ ⊥ ∧ ¬ UnramifiedIn K L (P.under (𝓞 K))} with hBdef
  have hsub : T₂set ⊆ Aset ∪ Bset := by
    rw [hT₂]
    rintro P ⟨⟨hPp, hPunr, hPfr⟩, hPnotT1⟩
    haveI := hPp
    simp only [Set.mem_setOf_eq, not_and] at hPnotT1
    have hPb : P ≠ ⊥ := UnramifiedIn.ne_bot _ L hPunr
    by_cases hunrK : UnramifiedIn K L (P.under (𝓞 K))
    · refine Or.inl ⟨hPp, hPb, hunrK, ?_⟩
      have hdegne : (P.under (𝓞 K)).inertiaDeg' P ≠ 1 := fun hdeg1 ↦
        hPnotT1 ⟨hPp, hPunr, hPfr⟩ hdeg1 hunrK
      have hppr : (P.under (𝓞 K)).IsPrime := inferInstance
      haveI : (P.under (𝓞 K)).IsMaximal :=
        hppr.isMaximal (Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb)
      haveI : P.LiesOver (P.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := P)
      have hpos : 0 < (P.under (𝓞 K)).inertiaDeg' P := Ideal.inertiaDeg_pos' _ _
      omega
    · exact Or.inr ⟨hPp, hPb, hunrK⟩
  have hdisj : Disjoint Aset Bset := by
    rw [Set.disjoint_left]
    rintro P ⟨-, -, hunrK, -⟩ ⟨-, -, hnunrK⟩
    exact hnunrK hunrK
  have hBfin : Bset.Finite := ramifiedBelow_finite σ Bset hBdef
  refine tendsto_primeIdealZetaSum_div_univ_zero_of_le_const
    (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) T₂set
    ((Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) : ℝ)
        * primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) 2
      + (Nat.card {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
          P ∈ Bset ∧ P.IsPrime ∧ P ≠ ⊥} : ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  calc primeIdealZetaSum T₂set s ≤ primeIdealZetaSum (Aset ∪ Bset) s :=
        primeIdealZetaSum_le_of_subset hsub hs
    _ = primeIdealZetaSum Aset s + primeIdealZetaSum Bset s :=
        primeIdealZetaSum_union_of_disjoint hdisj hs
    _ ≤ _ := add_le_add (primeIdealZetaSum_degTwo_le σ hs Aset hAdef)
        (primeIdealZetaSum_le_card_of_finite
          (↥(IntermediateField.fixedField (Subgroup.zpowers σ))) hBfin (by linarith))

omit [IsGalois K L] in
/-- `Gal(L / L^⟨σ⟩)` is commutative: it is the image of the cyclic subgroup `⟨σ⟩` under the
canonical isomorphism `Subgroup.zpowers σ ≃ Gal(L/L^⟨σ⟩)`. -/
private theorem isMulCommutative_galGroup_fixedField (σ : Gal(L/K)) :
    IsMulCommutative Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
  .of_comm fun a b ↦ by
    obtain ⟨x, rfl⟩ := (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)).surjective a
    obtain ⟨y, rfl⟩ := (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)).surjective b
    rw [← map_mul _ x y, ← map_mul _ y x, mul_comm' x y]

omit [IsGalois K L] in
/-- The Galois group `Gal(L / L^⟨σ⟩)` has order `ord σ`: it is isomorphic to the cyclic subgroup
`⟨σ⟩`, whose order is `ord σ`. -/
private theorem card_galGroup_fixedField_eq_orderOf (σ : Gal(L/K)) :
    Nat.card Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) = orderOf σ := by
  rw [← Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)).toEquiv,
    Nat.card_zpowers]

/-- **Density-lift through the fixed-field subextension** (Sharifi 7.2.2
Step 1, p. 143). Let `σ ∈ Gal(L/K)`, `E = L^⟨σ⟩` the fixed field of the
cyclic subgroup `⟨σ⟩`, and `σ_E ∈ Gal(L/E)` the corresponding element.
Given the abelian-case density over `E` for the Frobenius-fibre of `σ_E`
(value `1/|Gal(L/E)|`), the density over `K` of the Frobenius **class** of
`σ` is `|C|/|G|`.

Source quote (verbatim, p. 143): "δ(S) = … = (f|C|/|G|) δ(T_σ),
recalling once again that `Σ_𝔭 N𝔭^{-s} ~ Σ_P NP^{-s}`. Supposing the
theorem for K/E, we have δ(T_σ) = 1/f, and we therefore obtain δ(S) =
|C|/|G|." Here `f = ord σ = |Gal(L/E)|`, and the counting factor is
`count_primes_above_with_frobenius_eq_sigma`.

The hypothesis `hEfix` records that `E` is the fixed field of `⟨σ⟩`; the
hypothesis `hσE` records that `σ_E` restricts to `σ` over `K` (so `σ_E`
generates `Gal(L/E)` and a prime with `Frob^E_𝔓 = σ_E` has `Frob^K_𝔓 = σ`);
the hypothesis `hab` is the abelian-case output for `L/E` from
`chebotarev_abelian`. -/
theorem density_lift_through_fixedField
    (σ : Gal(L/K)) (E : IntermediateField K L) (σE : Gal(L/E))
    (hσE : letI : IsScalarTower K ↥E L := E.isScalarTower_mid'; σE.restrictScalars K = σ)
    (_hEfix : E = IntermediateField.fixedField (Subgroup.zpowers σ))
    (_hab : HasDirichletDensity
        {P : Ideal (𝓞 ↥E) | P.IsPrime ∧ UnramifiedIn ↥E L P ∧
          frobeniusClass ↥E L P = ConjClasses.mk σE}
        ((Nat.card Gal(L/E) : ℝ)⁻¹)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card Gal(L/K)) := by
  subst _hEfix
  haveI : IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  haveI : IsMulCommutative Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
    isMulCommutative_galGroup_fixedField σ
  have horderE' :
      orderOf σ = Nat.card Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
    (card_galGroup_fixedField_eq_orderOf σ).symm
  set Tset := {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
    P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
    frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P
      = ConjClasses.mk σE} with hTset
  set T₁set := {P ∈ Tset | (P.under (𝓞 K)).inertiaDeg' P = 1 ∧ UnramifiedIn K L (P.under (𝓞 K))}
    with hT₁set
  set T₂set := Tset \ T₁set with hT₂set
  have hT₁sub : T₁set ⊆ Tset := fun x hx ↦ hx.1
  have hsplit : ∀ {s : ℝ}, 1 < s → primeIdealZetaSum Tset s
      = primeIdealZetaSum T₁set s + primeIdealZetaSum T₂set s := by
    intro s hs
    rw [(Set.union_sdiff_cancel hT₁sub).symm,
      primeIdealZetaSum_union_of_disjoint (Set.disjoint_sdiff_right) hs]
  have hleafB : Tendsto (fun s : ℝ ↦ primeIdealZetaSum T₂set s
      / primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField
        (Subgroup.zpowers σ))))) s) (𝓝[>] 1) (𝓝 0) :=
    primeIdealZetaSum_T2_div_univ_tendsto_zero σ σE T₂set hT₂set
  have htendT₁ : Tendsto (fun s : ℝ ↦ primeIdealZetaSum T₁set s
      / primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField
        (Subgroup.zpowers σ))))) s) (𝓝[>] 1)
      (𝓝 ((Nat.card Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) : ℝ)⁻¹)) := by
    have := _hab.sub hleafB
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_Ioi] at hs
    rw [hsplit hs]
    ring
  rw [HasDirichletDensity]
  have hmain : Tendsto
      (fun s : ℝ ↦ ((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K))
        * (primeIdealZetaSum T₁set s
              / primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField
                (Subgroup.zpowers σ))))) s)
          * (primeIdealZetaSum (univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField
              (Subgroup.zpowers σ))))) s
              / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s))
      (𝓝[>] 1)
      (𝓝 (((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K))
        * (Nat.card Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) : ℝ)⁻¹ * 1)) :=
    ((htendT₁.const_mul _).mul (univ_ratio_E_K_tendsto_one _))
  have hval : ((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K))
        * (Nat.card Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) : ℝ)⁻¹ * 1
      = (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card Gal(L/K) := by
    have hordpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
    rw [← horderE', mul_one]
    field_simp
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (primeIdealZetaSum_univ_tendsto_atTop (↥(IntermediateField.fixedField
      (Subgroup.zpowers σ)))).eventually_gt_atTop 0] with s hs hEpos
  simp only [mem_Ioi] at hs
  have hT₁flat : T₁set = {P : Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) |
      P.IsPrime ∧ UnramifiedIn ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P ∧
      frobeniusClass ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L P = ConjClasses.mk σE ∧
      (P.under (𝓞 K)).inertiaDeg' P = 1 ∧ UnramifiedIn K L (P.under (𝓞 K))} := by
    rw [hT₁set, hTset]
    ext P
    simp only [Set.mem_setOf_eq]
    tauto
  have hleafA := primeIdealZetaSum_fibre_eq_smul σ σE hσE horderE' hs
  rw [← hT₁flat] at hleafA
  have hc_pos : (0 : ℝ) < orderOf σ * Nat.card (ConjClasses.mk σ).carrier := by
    have h₁ : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
    have : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
    have h₂ : 0 < Nat.card (ConjClasses.mk σ).carrier := Nat.card_pos
    positivity
  have hG_pos : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hAB : ((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K))
      * ((Nat.card Gal(L/K) : ℝ) / (orderOf σ * Nat.card (ConjClasses.mk σ).carrier)) = 1 := by
    rw [div_mul_div_comm, mul_comm ((orderOf σ : ℝ) * _), div_self (by positivity)]
  have hSeq : primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
      = ((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K))
        * primeIdealZetaSum T₁set s := by
    rw [hleafA, ← mul_assoc, hAB, one_mul]
  rw [hSeq, mul_assoc ((orderOf σ : ℝ) * Nat.card (ConjClasses.mk σ).carrier / Nat.card Gal(L/K)),
    div_mul_div_cancel₀ hEpos.ne']
  ring

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/Abelian.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Chebotarev's theorem: abelian case

For an abelian Galois extension `L/K` of number fields and any
`σ ∈ Gal(L/K)`, the Dirichlet density of primes `𝔭` of `𝓞 K` (unramified in
`L`) whose Frobenius equals `σ` is `1 / |Gal(L/K)|`.

The proof reduces to the cyclotomic case by *crossing with cyclotomic
extensions* (Chebotarev's original technique). For `m` coprime to the
discriminant of `L`, the field `L(μ_m)` is Galois over `K` with
`Gal(L(μ_m)/K) ≅ G × H` where `H = Gal(K(μ_m)/K) ⊆ (ℤ/mℤ)^×`. For `τ ∈ H`
with `|G| | ord(τ)`, the subgroup `⟨(σ, τ)⟩` has trivial intersection with
`G × {1}`, so its fixed field `F` satisfies `F(μ_m) = L(μ_m)` — making
`L(μ_m)/F` cyclotomic. The cyclotomic case applied to `L(μ_m)/F` and
`(σ, τ)` gives
`δ_F(primes P with σ_P = (σ, τ)) = 1/(|G| · |H|)`, and the (cyclic)
reduction lifts this through `F/K` to a lower-density bound on the primes
of `K` with Frobenius `σ`. Summing over `τ ∈ H_n = {τ : n | ord(τ)}`,

  δ_inf,K({𝔭 : σ_𝔭 = σ}) ≥ |H_n| / (|G| · |H|).

As `m` varies (chosen via Dirichlet's theorem to satisfy `m ≡ 1 mod n^k` for
large `k`), `|H_n|/|H| → 1`, so `δ_inf ≥ 1/|G|`. Summing over `σ ∈ G` then
forces equality.

## Main results

* `Chebotarev.chebotarev_abelian` — the density of primes
  of `K` unramified in an abelian extension `L/K` with Frobenius equal to
  `σ` is `1/|Gal(L/K)|`.

## References

* Sharifi, *Algebraic Number Theory*, §7.2.2 Step 2 (`docs/algnum.pdf`,
  pp. 143–144).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix
  paragraph 4 (`docs/cheb.pdf`, p. 18).
-/

noncomputable section

open NumberField _root_.Filter _root_.Topology

namespace Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-! ### Sub-lemmas for `chebotarev_abelian`

Decomposed per Sharifi 7.2.2 Step 2 (p. 143–144). Source quote
(verbatim, p. 143):

> "Choose m ≥ 1 not dividing the discriminant of L so that H =
> Gal(L(μ_m)/L) is isomorphic to (ℤ/mℤ)^× via the mod m cyclotomic
> character, and Gal(L(μ_m)/K) ≅ G × H. For σ ∈ G and τ ∈ H, let S_σ be
> the set of primes of K unramified in L with Frobenius σ in G, and let
> S_{σ,τ} be the set of primes of K unramified in L(μ_m) with Frobenius
> (σ,τ) ∈ G × H. Then δ_inf(S_σ) = Σ_{τ∈H} δ_inf(S_{σ,τ})."

And (p. 144):
> "Now suppose that |G| divides the order of τ. Then ⟨(σ,τ)⟩ ∩ (G × {1})
> = 1, which implies that L(μ_m) is given by adjoining μ_m to F =
> K(μ_m)^⟨(σ,τ)⟩."
>
> "[…] δ(S_{σ,τ}) exists and equals 1/|G||H|."
>
> "|H_n|/|H| = ∏_{i=1}^r (1 - p_i^{k_i-1}/p_i^{j_i k_i}) ≥ ∏_{i=1}^r
> (1 - 1/p^{(j-1)k_i + 1}) so |H_n|/|H| tends to 1 as j increases."

Five sub-lemmas (mirror Sharifi's structure):
-/

/-- The Dirichlet density of a finite pairwise-disjoint union of sets, each of the
*same* density `c`, is `|t| • c`. Used to sum the `|H_n|` equal cyclotomic-crossing fibre
densities `1/(|G|·|H|)` in `liminf_density_S_sigma_ge_card_H_n_div_GH`. -/
private theorem hasDirichletDensity_biUnion_const {F : Type*} [Field F] [NumberField F]
    {ι : Type*} (t : Finset ι) (S : ι → Set (Ideal (𝓞 F))) (c : ℝ)
    (hdisj : (t : Set ι).PairwiseDisjoint S)
    (hdens : ∀ i ∈ t, HasDirichletDensity (S i) c) :
    HasDirichletDensity (⋃ i ∈ t, S i) ((t.card : ℝ) • c) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using hasDirichletDensity_empty (K := F)
  | insert a t ha ih =>
      have hdisj' : (t : Set ι).PairwiseDisjoint S :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have hdisjUnion : Disjoint (S a) (⋃ i ∈ t, S i) :=
        Set.disjoint_iUnion₂_right.2 fun i hi ↦
          hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
      have hbase := hdens a (Finset.mem_insert_self a t)
      have hrec := ih hdisj' fun i hi ↦ hdens i (Finset.mem_insert_of_mem hi)
      have hcard : ((insert a t).card : ℝ) • c = c + (t.card : ℝ) • c := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      rw [Finset.set_biUnion_insert, hcard]
      exact hbase.union_of_disjoint hdisjUnion hrec

/-! ### Cyclotomic-crossing core `exists_cyclotomicCrossing_fibres` (Sharifi 7.2.2 Step 2)

Sharifi 7.2.2 Step 2 cyclotomic-crossing core (p. 144). For `m ≥ 1` and `σ ∈ G`,
there is a family of prime sets `S_{σ,τ}` of `K` indexed by `τ ∈ H_n(m) =
{τ : (ℤ/mℤ)ˣ // |G| ∣ ord τ}`, pairwise disjoint, each contained in the Frobenius
fibre `S_σ`, and each of Dirichlet density exactly `1/(|G|·|H(m)|)` (with
`H(m) = (ℤ/mℤ)ˣ`).
This is the substantive geometric content of the crossing: introduce the compositum
`M = L(μ_m)` (`Gal(M/K) ≅ G × H` via the mod-`m` cyclotomic character, valid since `m`
coprime to `disc L` makes `L` and `K(μ_m)` linearly disjoint over `K`). For each such
`τ`, the subgroup `⟨(σ,τ)⟩` meets `G × {1}` trivially
(`cyclic_subgroup_meets_G_times_one_trivially`), so `M = F(μ_m)` with
`F = K(μ_m)^{⟨(σ,τ)⟩}`, making `M/F` cyclotomic; `chebotarev_cyclotomic` applied to
`M/F` at `(σ,τ)` together with the Step-1 cyclic reduction through `F/K` gives a set
`S_{σ,τ}` of primes of `K` with `Gal(M/K)`-Frobenius `(σ,τ)` of density
`1/(|G|·|H|)`. Such primes have `Gal(L/K)`-Frobenius the `G`-projection `σ`, so
`S_{σ,τ} ⊆ S_σ`; distinct `τ` give disjoint sets.

This existence statement packages the compositum infrastructure (`Gal(L(μ_m)/K) ≅ G × H`
and the density transfer `F/K`); the `liminf` lower bound
`liminf_density_S_sigma_ge_card_H_n_div_GH` is assembled around it.

**Hypotheses.** The crossing is only valid at *admissible* `m`:
* `hcop : ((NumberField.discr L).natAbs).Coprime m` — coprimality of `m` to the
  discriminant of `L` is exactly what makes `L` and `K(μ_m)` linearly disjoint over `K`
  (`[K(μ_m):K] = φ(m)` and `Gal(L(μ_m)/K) ≅ G × (ZMod m)ˣ`): the intersection
  `L ∩ K(μ_m)` is unramified everywhere over `K` — the `K`-side via
  `NumberField.discr_dvd_discr` (a prime ramifying in `K(μ_m)` divides `m`, hence not
  `disc L`) and the `L`-side dually — so it is `K` itself (Minkowski).
* `hm4 : m % 4 ≠ 2` — fed verbatim into the downstream `chebotarev_cyclotomic` application
  (its `B2`-repaired signature carries this hypothesis ruling out the degenerate
  `m ≡ 2 mod 4` cyclotomic field).
As stated with `∀ m ≥ 1` the conclusion is false/unprovable at degenerate `m`; the
consumer `liminf_ratio_ge_inv_card_G` chooses `m` prime with `m ≡ 1 mod 4·|G|^k`, which
secures both hypotheses (`m % 4 = 1`; a prime exceeding `|disc L|` is coprime to it). -/
/-! #### Internal decomposition of `exists_cyclotomicCrossing_fibres`

The crossing's geometric content is isolated in the *tagged-family* master leaf
`exists_crossing_family_tagged` below: it produces the per-`τ` fibre sets `S_{σ,τ}` of `K`
*together with a single global tag* `t : Ideal (𝓞 K) → (ℤ/mℤ)ˣ` recording the
`H`-component of each prime's `Gal(M/K) = G × H`-Frobenius. The tag makes distinct-`τ` fibres
disjoint (a prime has one well-defined `M`-Frobenius), so `exists_cyclotomicCrossing_fibres`
reduces to that master leaf by a generic *distinct-tags ⟹ pairwise-disjoint* argument
(`pairwiseDisjoint_of_tag`), with no further geometry.

The master leaf is in turn intended to be discharged from the following five TRUE
infrastructure leaves (Sharifi 7.2.2 Step 2, p. 144), each independently attackable and
stated against the compositum `M = L(μ_m)` (carrier `CyclotomicField m L` with its
`K`-algebra/scalar-tower structure). They are pinned here as the decomposition targets:

* `cyclotomicField_finrank_eq` (C2a) — `[K(μ_m):K] = φ(m)` from `hcop` (the deep
  ramification/Minkowski input: a prime ramifying in `K(μ_m)` divides `m`, hence is coprime
  to `disc L`, so `K ∩ L = K` and `Gal(K(μ_m)/K) ≅ (ℤ/mℤ)ˣ` has full order `φ(m)`).
* `compositum_charProd_bijective` / `autToPow_L_bijective` (C1) — the `G × H` splitting
  `Gal(M/K) ≅ Gal(L/K) × (ℤ/mℤ)ˣ` via the restriction-pair and the mod-`m` cyclotomic
  character (uses the linear-disjointness degree count C2a / `hcop`).
* `compositum_isCyclotomic_over_fixedField` (C3) — for any `g ∈ Gal(M/K)` the fixed field
  `F = M^⟨g⟩` has `M/F` cyclotomic; applied at `g = (σ,τ)`, where the trivial meet
  `⟨(σ,τ)⟩ ∩ (G × {1}) = 1` (`cyclic_subgroup_meets_G_times_one_trivially`, needs
  `|G| ∣ ord τ`) gives `M = F(μ_m)`. **Gate-fix (2026-06-07):** the Lean encoding of
  `G × {1} = Gal(M/K(μ_m))` is `(IntermediateField.adjoin K {b | b^m=1}).fixingSubgroup`, NOT
  `ker(restrictNormalHom L)` (which is `{1} × H = Gal(M/L)`); see the C3 docstring for the
  necessity/sufficiency argument. The master leaf must supply the corrected gate.
* `frobeniusClass_proj` (C4) — a prime with `Gal(M/K)`-Frobenius `(σ,τ)` has
  `Gal(L/K)`-Frobenius the projection `σ` (restriction-compatibility of `frobeniusClass`,
  the `M/L/K`-tower analogue of `Main.arithFrobAt_restrictScalars_eq`; replicated in
  `Abelian` because `Main` imports `Abelian`).
* `density_lift_through_fixedField_repl` (C5) — the Step-1 cyclic density transfer through
  `F/K`, applied to `M/F` (so `chebotarev_cyclotomic` at `M/F` and `(σ,τ)`, density
  `1/|Gal(M/F)|` of primes of `F`, lifts to density `1/(|G|·|H|)` of primes of `K`). The
  shared lemma `density_lift_through_fixedField` (with its Step-1 dependency block) now lives in
  `CebotarevDensity.FixedFieldDensity`, a common ancestor of both `Abelian` and `Main`, so C5 is
  a one-line application at `L ↦ M`. `hm4` threads into the `chebotarev_cyclotomic` application;
  `hcop` threads into C1/C2a. -/

/-- Generic disjointness from a global tag: if every member of `S i` carries the same tag
`f i` under a single function `t`, and `f` is injective, the family `S` is pairwise disjoint.
Used to derive `exists_cyclotomicCrossing_fibres` from the tagged master leaf
`exists_crossing_family_tagged`. -/
private theorem pairwiseDisjoint_of_tag {α ι κ : Type*} (t : α → κ) (f : ι → κ)
    (hf : Function.Injective f) (S : ι → Set α) (htag : ∀ i, ∀ a ∈ S i, t a = f i) :
    (Set.univ : Set ι).PairwiseDisjoint S := by
  intro i _ j _ hij
  simp only [Function.onFun, Set.disjoint_left]
  intro a hi hj
  exact hij (hf ((htag i a hi).symm.trans (htag j a hj)))

/-! #### Infrastructure leaves for `exists_crossing_family_tagged` (C1–C5)

The five TRUE, independently-attackable leaves the master leaf composes (Sharifi 7.2.2 Step 2,
p. 144), stated against the compositum `M = L(μ_m)`. Recommended carrier: `CyclotomicField m L`
(it carries `[IsCyclotomicExtension {m} L M]`, `[NumberField M]`, `[FiniteDimensional L M]`
automatically; its `K`-algebra/scalar-tower structure comes from `RingHom.comp` /
`IsScalarTower.of_algebraMap_eq`). The leaves below abstract `M` as a hypothesis with the
relevant instance binders so they do not depend on that carrier choice. -/

/-- **C2a-ramif — primes ramifying in a rational cyclotomic field divide `m`.** A prime `p`
dividing the discriminant of an `{m}`-cyclotomic extension `E/ℚ` necessarily divides `m`: for
`p ∤ m` every prime `P` of `𝓞 E` lying over `p` is unramified
(`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd` gives `e = 1`, lifted to
`Algebra.IsUnramifiedAt` via `isUnramifiedAt_iff_of_isDedekindDomain`), so by
`not_dvd_discr_iff_forall_liesOver` we get `p ∤ discr E`. -/
private theorem prime_dvd_natAbs_discr_cyclotomic_dvd
    (E : Type*) [Field E] [NumberField E] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ E]
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ (NumberField.discr E).natAbs) : p ∣ m := by
  by_contra hpm
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine absurd (Int.ofNat_dvd_left.mpr hpd) ?_
  rw [NumberField.not_dvd_discr_iff_forall_liesOver E (𝓞 E) hpprime]
  intro P hPmax hlo
  haveI := hPmax.isPrime
  haveI := hlo
  have hspanbot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpprime.ne_zero
  have hPbot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspanbot P
  rw [← Ideal.ramificationIdx_eq_one_iff]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p E P hpm

/-- **C2a — cyclotomic degree over the base** (the deep ramification/Minkowski leaf). Source
(Sharifi p. 144): "Choose `m` not dividing the discriminant of `L` so that
`H = Gal(L(μ_m)/L) ≅ (ℤ/mℤ)ˣ` … and `Gal(L(μ_m)/K) ≅ G × H`." The full order `φ(m)`
of `H = (ℤ/mℤ)ˣ` is exactly `[K(μ_m):K] = φ(m)`, equivalently irreducibility of the `m`-th
cyclotomic polynomial over `K`; this holds because `m` is coprime to `disc L` (`hcop`): a
prime ramifying in `K(μ_m)` divides `m`, hence does not divide `disc L`, so `K ∩ L` is
unramified everywhere over `K` and equals `K` (Minkowski / `NumberField.discr_dvd_discr`),
giving linear disjointness of `L` and `K(μ_m)`. -/
private theorem cyclotomicField_finrank_eq
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K M]
    (hcop : ((NumberField.discr K).natAbs).Coprime m) :
    Module.finrank K M = m.totient := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  set K₁ : IntermediateField ℚ M := IntermediateField.adjoin ℚ {ζ} with hK₁def
  set K₂ : IntermediateField ℚ M := (IsScalarTower.toAlgHom ℚ K M).fieldRange with hK₂def
  haveI hK₁cyc : IsCyclotomicExtension {m} ℚ K₁ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  haveI : IsGalois ℚ K₁ := IsCyclotomicExtension.isGalois (S := {m}) (K := ℚ) (L := K₁)
  have hfinK₁ : Module.finrank ℚ K₁ = m.totient :=
    IsCyclotomicExtension.finrank K₁ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hsup : K₁ ⊔ K₂ = ⊤ := by
    have hζalg : IsAlgebraic ℚ ζ := Algebra.IsAlgebraic.isAlgebraic ζ
    have hsubalg : (IsScalarTower.toAlgHom ℚ K M).range ⊔ Algebra.adjoin ℚ {ζ}
        = (⊤ : Subalgebra ℚ M) := by
      have htop : (Algebra.adjoin K {ζ} : Subalgebra K M) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ
      rw [← Algebra.Subalgebra.restrictScalars_adjoin (R := ℚ) (S := K) (s := {ζ}), htop,
        Subalgebra.restrictScalars_top]
    apply IntermediateField.toSubalgebra_injective
    rw [hK₁def, hK₂def, IntermediateField.sup_toSubalgebra_of_isAlgebraic_left,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg,
      AlgHom.fieldRange_toSubalgebra, IntermediateField.top_toSubalgebra, sup_comm]
    exact hsubalg
  let eK₂ : K ≃+* K₂ := ((IsScalarTower.toAlgHom ℚ K M : K →+* M)).rangeRestrictFieldEquiv
  have hdiscrK₂ : NumberField.discr K₂ = NumberField.discr K :=
    (NumberField.discr_eq_discr_of_ringEquiv (f := eK₂)).symm
  have hcoprime : IsCoprime (NumberField.discr K₁) (NumberField.discr K₂) := by
    rw [hdiscrK₂, Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    rw [Nat.dvd_gcd_iff] at hpdvd
    obtain ⟨hpa, hpb⟩ := hpdvd
    have hpm : p ∣ m := prime_dvd_natAbs_discr_cyclotomic_dvd K₁ m hp hpa
    have hpgcd : p ∣ Nat.gcd (NumberField.discr K).natAbs m := Nat.dvd_gcd hpb hpm
    rw [hcop] at hpgcd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpgcd)
  have hld : K₁.LinearDisjoint K₂ :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := M) K₁ K₂ hcoprime
  have hfr : Module.finrank K₂ M = Module.finrank ℚ K₁ :=
    hld.finrank_right_eq_finrank hsup
  have hrelabel : Module.finrank K M = Module.finrank K₂ M := by
    refine Algebra.finrank_eq_of_equiv_equiv eK₂ (RingEquiv.refl M) ?_
    ext x
    change ((eK₂ x : M)) = (IsScalarTower.toAlgHom ℚ K M : K →+* M) x
    rfl
  rw [hrelabel, hfr, hfinK₁]

/-- **Joint-restriction bijectivity** — the analytic heart of C1, exposed with the explicit
primitive root `ζ` so that callers (C1 and the master leaf) can read off the two components.
The map `Φ = (restrictNormalHom L).prod (autToPow K hζ) : Gal(M/K) →* Gal(L/K) × (ℤ/mℤ)ˣ` is
bijective: injective because an automorphism trivial on `L` and fixing `ζ` is trivial on
`M = L(ζ)`; surjective by the degree count `[M:K] = [L:K]·φ(m) = [L:K]·[M:L]`
(`cyclotomicField_finrank_eq` at base `L`, hence `hcop`). -/
private theorem compositum_charProd_bijective
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (hcop : ((NumberField.discr L).natAbs).Coprime m) (ζ : M) (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K)) := by
  haveI : FiniteDimensional K M := inferInstance
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  set χK : Gal(M/K) →* (ZMod m)ˣ := hζ.autToPow K with hχK
  set Φ : Gal(M/K) →* Gal(L/K) × (ZMod m)ˣ :=
    (AlgEquiv.restrictNormalHom L).prod χK with hΦ
  have hML : Module.finrank L M = m.totient := cyclotomicField_finrank_eq L M m hcop
  have hcardMK : Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.card (ZMod m)ˣ := by
    rw [IsGalois.card_aut_eq_finrank K M, IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K L M, hML, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
      ZMod.card_units_eq_totient]
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    rw [hΦ, MonoidHom.prod_apply, Prod.mk_eq_one] at hσ
    obtain ⟨hσL, hσζ⟩ := hσ
    have hζfix : σ ζ = ζ := by
      have hspec := hζ.autToPow_spec K σ
      rw [hχK] at hσζ
      rw [hσζ] at hspec
      rw [← hspec, Units.val_one]
      rcases eq_or_lt_of_le (NeZero.one_le (n := m)) with h1 | h1
      · have hm1 : m = 1 := h1.symm
        subst hm1
        have : ζ = 1 := by simpa using hζ.pow_eq_one
        simp [this]
      · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by lia), pow_one]
    have hLfix : ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
      intro x
      have hcomm := σ.restrictNormal_commutes L x
      have hrn : σ.restrictNormal L = (1 : Gal(L/K)) := hσL
      rw [hrn] at hcomm
      simpa using hcomm.symm
    have htop : Algebra.adjoin L {ζ} = (⊤ : Subalgebra L M) :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ Algebra.adjoin L {ζ} := htop ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; rw [hζfix]; rfl
    · intro r; exact hLfix r
    · intro a b _ _ ha hb; rw [map_add, ha, hb]; rfl
    · intro a b _ _ ha hb; rw [map_mul, ha, hb]; rfl
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hΦinj, by rw [hcardMK, Nat.card_prod]⟩

/-- **The cyclotomic character `autToPow L : Gal(M/L) → (ℤ/mℤ)ˣ` is a bijection.** Faithful
(`autToPow_injective`) and surjective by `|Gal(M/L)| = [M:L] = φ(m) = |(ℤ/mℤ)ˣ|`
(`cyclotomicField_finrank_eq` at base `L`). This is the `H ≅ (ℤ/mℤ)ˣ` half of C1's `G × H`
splitting; the master leaf uses its inverse to turn an admissible residue `τ` into the
`Gal(M/L)`-component of the compositum Frobenius. -/
private theorem autToPow_L_bijective
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (hcop : ((NumberField.discr L).natAbs).Coprime m) (ζ : M) (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective (hζ.autToPow L) := by
  haveI : FiniteDimensional K M := inferInstance
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have hML : Module.finrank L M = m.totient := cyclotomicField_finrank_eq L M m hcop
  have hcardML : Nat.card Gal(M/L) = Nat.card (ZMod m)ˣ := by
    rw [IsGalois.card_aut_eq_finrank L M, hML, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hζ.autToPow_injective L, hcardML⟩

/-- **C3 — the compositum is cyclotomic over the `(σ,τ)`-fixed field** (Sharifi p. 144):
"… `L(μ_m)` is given by adjoining `μ_m` to `F = K(μ_m)^⟨(σ,τ)⟩`", i.e. `M = F(μ_m)`.
Stated for `g ∈ Gal(M/K)` and `F = M^⟨g⟩`: then `M/F` is the `m`-th cyclotomic extension.

**Gate correction (statement-fix, 2026-06-07).** The decomposition originally gated this leaf
by `⟨g⟩ ⊓ ker(restrictNormalHom L) = ⊥`. That is FALSE-as-stated: `ker(restrictNormalHom L)`
is `Gal(M/L) = {1} × H` (the `L`-fixers), whereas Sharifi's `⟨(σ,τ)⟩ ∩ (G × {1}) = 1` is about
`G × {1} = Gal(M/K(μ_m))`, the `μ_m`-fixers. Concretely with `g = (σ,τ)`: the *stated* meet
`⟨g⟩ ⊓ ({1}×H)` is trivial iff `ord τ ∣ ord σ`, which `|G| ∣ ord τ` does NOT give; the
*correct* meet `⟨g⟩ ⊓ (G×{1})` is trivial iff `ord σ ∣ ord τ`, which `ord σ ∣ |G| ∣ ord τ`
DOES give (matching `cyclic_subgroup_meets_G_times_one_trivially`). Moreover `M = F(μ_m)`
needs exactly `⟨g⟩ ⊓ Gal(M/K(μ_m)) = ⊥` (it is necessary and sufficient: `M = F ⊔ K(μ_m)`
⟺ `fixingSubgroup(F ⊔ K(μ_m)) = ⊥` ⟺ `⟨g⟩ ⊓ K(μ_m).fixingSubgroup = ⊥`). The hypothesis is
therefore corrected to `⟨g⟩ ⊓ (adjoin K μ_m).fixingSubgroup = ⊥`, where
`adjoin K {b | b^m = 1} = K(μ_m)` is the cyclotomic subfield (its fixing subgroup is
`Gal(M/K(μ_m)) = G × {1}`). The master-leaf assembly (`exists_crossing_family_tagged`) must
supply this corrected gate at `g = (σ,τ)`: from `|G| ∣ ord τ` via
`cyclic_subgroup_meets_G_times_one_trivially` transported across the `Gal(M/K) ≅ G × H`
splitting (C1) so that `G × {1}` is identified with `(adjoin K μ_m).fixingSubgroup`.

Proof: a primitive root `ζ ∈ M` exists (from `[IsCyclotomicExtension {m} L M]`);
`adjoin K {ζ} = adjoin K {b | b^m=1} = K(μ_m)`; the corrected meet gives `F ⊔ K(μ_m) = ⊤`
(`fixingSubgroup_sup` + `fixingSubgroup_fixedField` + the Galois correspondence
`fixedField_fixingSubgroup`); hence `adjoin F {ζ} = ⊤` over `F` (`restrictScalars_adjoin_eq_sup`),
and `adjoin F {ζ}` is `{m}`-cyclotomic over `F`
(`IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension`), transported to `M` along
`adjoin F {ζ} = ⊤ ≃ₐ M` (`IsCyclotomicExtension.equiv`, `IntermediateField.topEquiv`).
`[IsCyclotomicExtension {m} L M]` guarantees `μ_m ⊆ M` so the adjunction makes sense. -/
private theorem compositum_isCyclotomic_over_fixedField
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (g : Gal(M/K))
    (_hmeet : Subgroup.zpowers g ⊓
      (IntermediateField.adjoin K {b : M | b ^ m = 1}).fixingSubgroup = ⊥) :
    letI := (IntermediateField.fixedField (Subgroup.zpowers g)).isScalarTower_mid'
    IsCyclotomicExtension {m} ↥(IntermediateField.fixedField (Subgroup.zpowers g)) M := by
  set F : IntermediateField K M := IntermediateField.fixedField (Subgroup.zpowers g)
  set Kμ : IntermediateField K M := IntermediateField.adjoin K {b : M | b ^ m = 1}
  obtain ⟨ζ, hζ⟩ : ∃ r : M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) L M (Set.mem_singleton m) (NeZero.ne m)
  have hadjζ : IntermediateField.adjoin K {ζ} = Kμ :=
    le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin K _ hζ.pow_eq_one)))
      (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (Set.mem_setOf_eq ▸ hx)
        exact pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton ζ)) i)
  have hsup : (F ⊔ Kμ).fixingSubgroup = ⊥ := by
    rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField, _hmeet]
  have htop : F ⊔ Kμ = ⊤ := by
    have := congrArg IntermediateField.fixedField hsup
    rwa [IsGalois.fixedField_fixingSubgroup, IntermediateField.fixedField_bot] at this
  have htopF : IntermediateField.adjoin (↥F) {ζ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, hadjζ, htop]
    rfl
  haveI : Algebra.IsIntegral ↥F M := Algebra.IsIntegral.of_finite ↥F M
  haveI hcyc : IsCyclotomicExtension {m} ↥F (IntermediateField.adjoin (↥F) {ζ}) :=
    IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension (K := ↥F) hζ
  rw [htopF] at hcyc
  exact IsCyclotomicExtension.equiv (S := {m}) (A := ↥F) (f := IntermediateField.topEquiv)

/-- **Action intertwining for the downward normal restriction** (replica of
`CyclotomicNormResidue.smul_algebraMap_eq`, adapted to the abstract tower `K ⊆ L ⊆ M` with
`M` on top). The embedding `𝓞 L → 𝓞 M` intertwines the action of `σ : Gal(M/K)` with that of
its normal restriction `σ ↾ L : Gal(L/K)`:
`σ • algebraMap (𝓞 L) (𝓞 M) y = algebraMap (𝓞 L) (𝓞 M) (σ↾L • y)`. The CNR original is
`private`, hence unreachable here; replicated `_repl`. -/
private theorem smul_algebraMap_eq_repl
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (σ : Gal(M/K)) (y : 𝓞 L) :
    σ • (algebraMap (𝓞 L) (𝓞 M) y) = algebraMap (𝓞 L) (𝓞 M) ((σ.restrictNormal L) • y) := by
  haveI : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 M) := inferInstance
  have hbridgeM : ∀ (g : M ≃ₐ[K] M) (x : 𝓞 M), ((g • x : 𝓞 M) : M) = g • (x : M) := fun g x ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := M ≃ₐ[K] M) (R := 𝓞 M) (S := M) g x 1).symm
  have hbridgeL : ∀ (g : L ≃ₐ[K] L) (z : 𝓞 L), ((g • z : 𝓞 L) : L) = g • ((z : L)) := fun g z ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := L ≃ₐ[K] L) (R := 𝓞 L) (S := L) g z 1).symm
  have hcoe : ∀ z : 𝓞 L, ((algebraMap (𝓞 L) (𝓞 M) z : 𝓞 M) : M) = algebraMap L M (z : L) :=
    fun z ↦ by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M,
        RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 L) L M]
  rw [RingOfIntegers.ext_iff, hbridgeM, hcoe y, hcoe ((σ.restrictNormal L) • y), hbridgeL,
    AlgEquiv.smul_def, AlgEquiv.smul_def, AlgEquiv.restrictNormal_commutes]

/-- **Downward Frobenius restriction** (replica of
`CyclotomicNormResidue.isArithFrobAt_restrictNormal`
for the tower `K ⊆ L ⊆ M`). If `σ : Gal(M/K)` is an arithmetic Frobenius at a prime `𝔓` of `𝓞 M`,
its normal restriction `σ ↾ L` is an arithmetic Frobenius at `𝔮 = 𝔓 ∩ 𝓞 L`. The defining
congruence descends along `𝓞 L → 𝓞 M` via `smul_algebraMap_eq_repl` and `Ideal.under_under`. -/
private theorem isArithFrobAt_restrictNormal_repl
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (σ : Gal(M/K)) (𝔓 : Ideal (𝓞 M))
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    IsArithFrobAt (𝓞 K) (σ.restrictNormal L) (𝔓.under (𝓞 L)) := by
  haveI : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 M) := inferInstance
  have hunder : (𝔓.under (𝓞 L)).under (𝓞 K) = 𝔓.under (𝓞 K) := Ideal.under_under 𝔓
  intro y
  rw [hunder, Ideal.under, Ideal.mem_comap, map_sub, map_pow,
    MulSemiringAction.toAlgHom_apply, ← smul_algebraMap_eq_repl K L M σ y]
  exact hσ (algebraMap (𝓞 L) (𝓞 M) y)

private theorem frobeniusClass_proj_isPrime_aux
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M]
    (σ : Gal(L/K)) (τM : Gal(M/K)) (_hτM : AlgEquiv.restrictNormalHom L τM = σ)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (_hunrM : UnramifiedIn K M 𝔭) (_hunrL : UnramifiedIn K L 𝔭)
    (_hfr : frobeniusClass K M 𝔭 = ConjClasses.mk τM) :
    frobeniusClass K L 𝔭 = ConjClasses.mk σ := by
  obtain ⟨𝔓, h𝔓p, h𝔓lo, -⟩ := exists_prime_liesOver K M 𝔭 (UnramifiedIn.ne_bot K M _hunrM)
  haveI := h𝔓p
  haveI := h𝔓lo
  haveI : Finite (𝓞 M ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓
    (ne_bot_of_ramificationIdx_eq_one K M (UnramifiedIn.ramificationIdx_eq_one K M _hunrM 𝔓 h𝔓lo))
  set σM : Gal(M/K) := arithFrobAt (𝓞 K) Gal(M/K) 𝔓
  have hMfrobσM : IsArithFrobAt (𝓞 K) σM 𝔓 := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(M/K) 𝔓
  have hconjM : IsConj σM τM := ConjClasses.mk_eq_mk_iff_isConj.mp
    ((frobeniusClass_eq_mk_of_isArithFrobAt K M 𝔭 _hunrM σM 𝔓 hMfrobσM h𝔓lo).symm.trans _hfr)
  haveI : (𝔓.under (𝓞 L)).IsPrime := Ideal.IsPrime.under (𝓞 L) 𝔓
  haveI : (𝔓.under (𝓞 L)).LiesOver 𝔭 := ⟨((Ideal.under_under 𝔓).trans h𝔓lo.over.symm).symm⟩
  rw [frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 _hunrL (σM.restrictNormal L) (𝔓.under (𝓞 L))
    (isArithFrobAt_restrictNormal_repl K L M σM 𝔓 hMfrobσM) inferInstance]
  refine ConjClasses.mk_eq_mk_iff_isConj.mpr ?_
  have hconjL := MonoidHom.map_isConj (AlgEquiv.restrictNormalHom L) hconjM
  rwa [_hτM] at hconjL

/-- **C4 — Frobenius projects along the compositum tower** `M/L/K`. A prime `𝔭` of `K`
unramified in `M` (hence in `L`) whose `Gal(M/K)`-Frobenius class is `(σ,τ)` — i.e. equal to
`ConjClasses.mk τM` for `τM` restricting to `σ` over `L` — has `Gal(L/K)`-Frobenius class `σ`.
This is the restriction-compatibility of `frobeniusClass` along `K ⊆ L ⊆ M`, the tower
analogue of `Main.arithFrobAt_restrictScalars_eq` (replicated in `Abelian` because `Main`
imports `Abelian`). It is what makes each crossing fibre `S_{σ,τ}` land inside the
`σ`-Frobenius fibre `S_σ`. -/
private theorem frobeniusClass_proj
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M]
    (σ : Gal(L/K)) (τM : Gal(M/K)) (_hτM : AlgEquiv.restrictNormalHom L τM = σ)
    (𝔭 : Ideal (𝓞 K)) (_hunrM : UnramifiedIn K M 𝔭) (_hunrL : UnramifiedIn K L 𝔭)
    (_hfr : frobeniusClass K M 𝔭 = ConjClasses.mk τM) :
    frobeniusClass K L 𝔭 = ConjClasses.mk σ := by
  by_cases hp : 𝔭.IsPrime
  · haveI := hp
    exact frobeniusClass_proj_isPrime_aux K L M σ τM _hτM 𝔭 _hunrM _hunrL _hfr
  · have hMjunk : frobeniusClass K M 𝔭 = ConjClasses.mk 1 := by
      rw [frobeniusClass, dif_neg fun h ↦ hp h.1]
    have hLjunk : frobeniusClass K L 𝔭 = ConjClasses.mk 1 := by
      rw [frobeniusClass, dif_neg fun h ↦ hp h.1]
    have hconj : IsConj (1 : Gal(M/K)) τM :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (hMjunk.symm.trans _hfr)
    have hτM1 : τM = 1 := isConj_one_right.mp hconj
    have hσ1 : σ = 1 := by rw [← _hτM, hτM1, map_one]
    rw [hLjunk, hσ1]

/-- **C5 — density transfer through a fixed field** (Sharifi 7.2.2 Step 2 ⇒ Step 1 reuse,
p. 143–144). The Step-1 cyclic density transfer, restated with the top field `M` (the
compositum), so that the crossing can be assembled inside `Abelian`. Given `σM ∈ Gal(M/K)`, the
fixed field `E = M^⟨σM⟩`, a lift `σE` of `σM` to `Gal(M/E)`, and the cyclic-case density
`1/|Gal(M/E)|` of the `σE`-Frobenius fibre of `E`, the transfer yields density `|C|/|Gal(M/K)|`
of the `σM`-Frobenius fibre of `K`. In the crossing, `σM = (σ,τ)`, `E = F`, and
`chebotarev_cyclotomic` (at the cyclotomic `M/F`, valid by `hm4`) supplies the `_hab` input; the
resulting density is `1/(|G|·|H|)`.

**Resolution (relocation, 2026-06-07).** The proven Step-1 reduction
`density_lift_through_fixedField` and its ~18-declaration dependency block were *moved* out of
`Main.lean` into the new module `CebotarevDensity.FixedFieldDensity`, which sits strictly below
both `Main` (which re-imports it) and `Abelian` (the block is `chebotarev_abelian`-independent —
`Main`'s only use of `Abelian` is `chebotarev_abelian`, inside `chebotarev_density`, after all
the Step-1 helpers; so the block carries no `Abelian` dependency and no import cycle is created).
This leaf is now a one-line application of the shared lemma at `L ↦ M`, no longer a replica. -/
private theorem density_lift_through_fixedField_repl
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (σM : Gal(M/K)) (E : IntermediateField K M) (σE : Gal(M/E))
    (_hσE : letI : IsScalarTower K ↥E M := E.isScalarTower_mid'; σE.restrictScalars K = σM)
    (_hEfix : E = IntermediateField.fixedField (Subgroup.zpowers σM))
    (_hab : HasDirichletDensity
        {P : Ideal (𝓞 ↥E) | P.IsPrime ∧ UnramifiedIn ↥E M P ∧
          frobeniusClass ↥E M P = ConjClasses.mk σE}
        ((Nat.card Gal(M/E) : ℝ)⁻¹)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K M 𝔭 ∧
        frobeniusClass K M 𝔭 = ConjClasses.mk σM}
      ((Nat.card (ConjClasses.mk σM).carrier : ℝ) / Nat.card Gal(M/K)) :=
  density_lift_through_fixedField σM E σE _hσE _hEfix _hab

/-- **The compositum `M = L(μ_m)` is Galois over the base `K`.** For an abelian (indeed any)
Galois extension `L/K` of number fields and the `{m}`-cyclotomic extension `M/L`, the tower
`M/K` is Galois: it is separable (number-field base, characteristic zero) and normal because
`M = A ⊔ B` is the compositum of the (normal) image `A` of `L` and the (normal, cyclotomic)
subfield `B = K(μ_m) = adjoin K {ζ}` — both normal over `K`, so their join is normal
(`normal_sup`). Supplies the `[IsGalois K M]` binder demanded by C1/C3/C4/C5 at the carrier
`M = CyclotomicField m L`. -/
private theorem isGalois_compositum_base
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsCyclotomicExtension {m} L M] : IsGalois K M := by
  obtain ⟨ζ, hζ⟩ : ∃ r : M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) L M (Set.mem_singleton m) (NeZero.ne m)
  haveI : FiniteDimensional K M := inferInstance
  haveI hsep : Algebra.IsSeparable K M := inferInstance
  set A : IntermediateField K M := (IsScalarTower.toAlgHom K L M).fieldRange with hA
  set B : IntermediateField K M := IntermediateField.adjoin K {ζ} with hB
  haveI hAnormal : Normal K A :=
    Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M))
  haveI hBcyc : IsCyclotomicExtension {m} K B :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := K)
  haveI hBgal : IsGalois K B := IsCyclotomicExtension.isGalois (S := {m}) (K := K) (L := B)
  haveI hBnormal : Normal K B := hBgal.to_normal
  have hsup : A ⊔ B = ⊤ := by
    have hζalg : IsAlgebraic K ζ := Algebra.IsAlgebraic.isAlgebraic ζ
    have hsubalg : (IsScalarTower.toAlgHom K L M).range ⊔ Algebra.adjoin K {ζ}
        = (⊤ : Subalgebra K M) := by
      have htop : (Algebra.adjoin L {ζ} : Subalgebra L M) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ
      rw [← Algebra.Subalgebra.restrictScalars_adjoin (R := K) (S := L) (s := {ζ}), htop,
        Subalgebra.restrictScalars_top]
    apply IntermediateField.toSubalgebra_injective
    rw [hA, hB, IntermediateField.sup_toSubalgebra_of_isAlgebraic_left,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg,
      AlgHom.fieldRange_toSubalgebra, IntermediateField.top_toSubalgebra]
    exact hsubalg
  haveI hnormal : Normal K M := by
    have h := IntermediateField.normal_sup K M A B
    rw [hsup] at h
    exact Normal.of_algEquiv (IntermediateField.topEquiv (F := K) (E := M))
  exact IsGalois.mk

/-- **Unramifiedness descends to an intermediate field.** If a prime `𝔭` of `K` is unramified
in the top field `M` of a tower `K ⊆ L ⊆ M`, it is unramified in `L`: for a maximal prime `𝔮`
of `𝓞 L` over `𝔭`, pick a prime `𝔓` of `𝓞 M` over `𝔮`; then `e(𝔓/𝔭) = 1` (from the `M`-side
hypothesis) factors as `e(𝔮/𝔭)·e(𝔓/𝔮)` (`Ideal.ramificationIdx_algebra_tower`), forcing
`e(𝔮/𝔭) = 1`. Supplies C4's `_hunrL : UnramifiedIn K L 𝔭` input from `UnramifiedIn K M 𝔭`. -/
private theorem unramifiedIn_tower_descend
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
    (𝔭 : Ideal (𝓞 K)) (hunr : UnramifiedIn K M 𝔭) : UnramifiedIn K L 𝔭 := by
  haveI : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 M) := inferInstance
  refine ⟨hunr.1, fun 𝔮 h𝔮max h𝔮lo ↦ ?_⟩
  haveI := h𝔮max
  haveI := h𝔮lo
  haveI h𝔮p : 𝔮.IsPrime := h𝔮max.isPrime
  have h𝔮bot : 𝔮 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔮
  obtain ⟨𝔓, _, h𝔓p, h𝔓comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) 𝔮 ⊥ (by simp)
  haveI := h𝔓p
  haveI h𝔓lo𝔮 : 𝔓.LiesOver 𝔮 := ⟨h𝔓comap.symm⟩
  have h𝔓bot : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔮bot 𝔓
  haveI h𝔓max : 𝔓.IsMaximal := h𝔓p.isMaximal h𝔓bot
  have h𝔮under : Ideal.under (𝓞 L) 𝔓 = 𝔮 := h𝔓lo𝔮.over.symm
  have h𝔭under : Ideal.under (𝓞 K) 𝔮 = 𝔭 := h𝔮lo.over.symm
  haveI h𝔓lo𝔭 : 𝔓.LiesOver 𝔭 := ⟨by rw [← h𝔭under, ← h𝔮under, Ideal.under_under]⟩
  have hunderP : Ideal.under (𝓞 K) 𝔓 = 𝔭 := h𝔓lo𝔭.over.symm
  have hP1 : (Ideal.under (𝓞 K) 𝔓).ramificationIdx' 𝔓 = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ 𝔓 (hunderP ▸ hunr.1)]
    exact Ideal.ramificationIdx_eq_one_iff.mpr (hunr.2 𝔓 h𝔓max h𝔓lo𝔭)
  rw [hunderP] at hP1
  have htower := Ideal.ramificationIdx_algebra_tower (R := 𝓞 K) (S := 𝓞 L) (T := 𝓞 M)
    (p := 𝔭) (P := 𝔮) (Q := 𝔓) (Ideal.map_ne_bot_of_ne_bot h𝔮bot)
    (Ideal.map_ne_bot_of_ne_bot hunr.1) (by rw [Ideal.map_le_iff_le_comap, h𝔓comap])
  rw [hP1] at htower
  have he𝔮 : 𝔭.ramificationIdx' 𝔮 = 1 := Nat.eq_one_of_mul_eq_one_right htower.symm
  rw [← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 𝔮 hunr.1]
  exact he𝔮

/-- **An automorphism fixing a primitive root has trivial cyclotomic character.** If
`g : Gal(M/K)` fixes a primitive `m`-th root `ζ`, then `autToPow K hζ g = 1` (the character
records the power `g(ζ) = ζ^c`, here `c = 1`). No cyclotomic-over-`K` hypothesis is needed —
only `ζ`'s primitivity. Used in the master leaf to identify `K(μ_m).fixingSubgroup` with the
kernel of the cyclotomic character (the `G × {1}` factor of C1's splitting). -/
private theorem autToPow_eq_one_of_fixes
    (K M : Type*) [Field K] [Field M] [Algebra K M] (m : ℕ) [NeZero m]
    (ζ : M) (hζ : IsPrimitiveRoot ζ m) (g : Gal(M/K)) (hg : g ζ = ζ) :
    hζ.autToPow K g = 1 := by
  have hspec := hζ.autToPow_spec K g
  rw [hg] at hspec
  set u : (ZMod m)ˣ := hζ.autToPow K g with hu
  have hmod : (u : ZMod m).val ≡ 1 [MOD m] := by
    have hisu : IsUnit ζ := hζ.isUnit (NeZero.ne m)
    lift ζ to Mˣ using hisu with z hz
    have hzp : IsPrimitiveRoot z m := by rwa [IsPrimitiveRoot.coe_units_iff] at hζ
    have hord : orderOf z = m := (IsPrimitiveRoot.eq_orderOf hzp).symm
    have h' : z ^ (u : ZMod m).val = z ^ (1 : ℕ) := by
      apply Units.ext
      push_cast
      rwa [pow_one]
    rwa [pow_eq_pow_iff_modEq, hord] at h'
  have hu1 : (u : ZMod m) = 1 := by
    have hcast : ((u : ZMod m).val : ZMod m) = (1 : ZMod m) := by
      rw [← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rwa [ZMod.natCast_val, ZMod.cast_id] at hcast
  exact Units.ext hu1

/-- Concrete realisation of `cyclic_subgroup_meets_G_times_one_trivially` inside `Gal(M/K)`:
for `s` with `|G| ∣ ord τ`, restricting to `σ` over `L` and with cyclotomic character `τ`, the
cyclic subgroup `⟨s⟩` meets the fixing subgroup of `K(μ_m) = adjoin K {b | b ^ m = 1}` (the
`G × {1}` factor) trivially. The defining fact for `compositum_isCyclotomic_over_fixedField`
(C3) at `s = (σ, τ)`. -/
private theorem zpowers_inf_fixingSubgroup_eq_bot_aux
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
    (m : ℕ) [NeZero m] (ζ : M) (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ)
    (hτ : Nat.card Gal(L/K) ∣ orderOf τ) (s : Gal(M/K))
    (hsrestr : AlgEquiv.restrictNormalHom L s = σ) (hschar : hζ.autToPow K s = τ)
    (hΦbij : Function.Bijective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K))) :
    Subgroup.zpowers s ⊓
        (IntermediateField.adjoin K {b : M | b ^ m = 1}).fixingSubgroup = ⊥ := by
  rw [eq_bot_iff]
  rintro g hg
  rw [Subgroup.mem_inf] at hg
  obtain ⟨⟨k, hk⟩, hgfix⟩ := hg
  simp only at hk
  have hgζ : g ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff _ g).mp hgfix ζ <|
      IntermediateField.subset_adjoin K _ hζ.pow_eq_one
  have hχg : hζ.autToPow K g = 1 := autToPow_eq_one_of_fixes K M m ζ hζ g hgζ
  have hχgτ : τ ^ k = 1 := by
    rw [← hschar, ← map_zpow, hk]
    exact hχg
  have hGk : (Nat.card Gal(L/K) : ℤ) ∣ k :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hτ) (orderOf_dvd_iff_zpow_eq_one.mpr hχgτ)
  have hσk : σ ^ k = 1 :=
    orderOf_dvd_iff_zpow_eq_one.mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard σ)) hGk)
  have hrestrg : AlgEquiv.restrictNormalHom L g = 1 := by rw [← hk, map_zpow, hsrestr, hσk]
  rw [Subgroup.mem_bot]
  apply hΦbij.injective
  rw [MonoidHom.prod_apply, MonoidHom.prod_apply, hrestrg, hχg, map_one, map_one]

/-- Per-`τ` density of the crossing fibre (Sharifi 7.2.2 Step 2, p. 144, density `1/(|G|·|H|)`).
For `s ∈ Gal(M/K)` whose cyclic group meets `Gal(M/K(μ_m))` trivially (so `M/F` is cyclotomic at
`F = M^⟨s⟩`), `chebotarev_cyclotomic` at `M/F` and `s`, lifted through `F/K` by
`density_lift_through_fixedField_repl` (C5), gives the `s`-Frobenius fibre of `K` density
`1/(|G|·|H|)` — using `|carrier| = 1` (commutativity) and `|Gal(M/K)| = |G|·φ(m)`. -/
private theorem density_crossing_fibre_aux
    (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
    [IsMulCommutative Gal(M/K)] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (hm4 : m % 4 ≠ 2) (hcop : ((NumberField.discr L).natAbs).Coprime m) (s : Gal(M/K))
    (hgate : Subgroup.zpowers s ⊓
      (IntermediateField.adjoin K {b : M | b ^ m = 1}).fixingSubgroup = ⊥) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K M 𝔭 ∧
        frobeniusClass K M 𝔭 = ConjClasses.mk s}
      ((Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ) : ℝ)⁻¹) := by
  set F : IntermediateField K M := IntermediateField.fixedField (Subgroup.zpowers s) with hF
  haveI : IsScalarTower K ↥F M := F.isScalarTower_mid'
  haveI : IsCyclotomicExtension {m} ↥F M :=
    compositum_isCyclotomic_over_fixedField K L M m s hgate
  set σE : Gal(M/↥F) :=
    IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers s) ⟨s, Subgroup.mem_zpowers s⟩
  have hlift := density_lift_through_fixedField_repl K M s F σE
    (by ext x; rfl) rfl (chebotarev_cyclotomic (K := ↥F) (L := M) m hm4 σE)
  have hcarrier : Nat.card (ConjClasses.mk s).carrier = 1 := by
    letI : CommMonoid Gal(M/K) := IsMulCommutative.instCommMonoid
    have hcar : (ConjClasses.mk s).carrier = {s} := by
      ext a
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_iff_eq, Set.mem_singleton_iff]
    rw [hcar, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hcardMK : Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.card (ZMod m)ˣ := by
    rw [IsGalois.card_aut_eq_finrank K M, IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K L M, cyclotomicField_finrank_eq L M m hcop,
      Nat.card_eq_fintype_card (α := (ZMod m)ˣ), ZMod.card_units_eq_totient]
  rw [hcarrier, hcardMK] at hlift
  simpa using hlift

/-- **Cyclotomic-crossing tagged master leaf** (Sharifi 7.2.2 Step 2, p. 144). For admissible
`m` (`hm4 : m % 4 ≠ 2`, `hcop : (disc L).natAbs.Coprime m`) and `σ ∈ G = Gal(L/K)`, there is a
single global tag `t : Ideal (𝓞 K) → (ℤ/mℤ)ˣ` — the `H`-component of the prime's
`Gal(M/K) = G × H`-Frobenius, `M = L(μ_m)` — and a family of prime sets `S_{σ,τ}` indexed by
`τ ∈ H_n = {τ : |G| ∣ ord τ}` such that:
* each `S_{σ,τ}` lies in the `σ`-Frobenius fibre of `K` (`frobeniusClass_proj`, C4);
* every prime of `S_{σ,τ}` has tag exactly `τ` (its `M`-Frobenius `H`-component);
* each `S_{σ,τ}` has Dirichlet density `1/(|G|·|H|)` (`chebotarev_cyclotomic` at `M/F` with
  `F = M^⟨(σ,τ)⟩`, C3, lifted through `F/K` by `density_lift_through_fixedField_repl`, C5).

The global tag makes the distinct-`τ` fibres disjoint (`pairwiseDisjoint_of_tag`), which is the
only extra fact `exists_cyclotomicCrossing_fibres` needs on top of this leaf.

This packages the compositum infrastructure (`compositum_charProd_bijective` /
`autToPow_L_bijective` (C1), `cyclotomicField_finrank_eq` (C2a)) and the per-`τ` density chain
(C3/C4/C5); see the decomposition note above. `hm4`/`hcop` are threaded verbatim into those
leaves. -/
private theorem exists_crossing_family_tagged
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) (m : ℕ) (_hm : 1 ≤ m)
    (hm4 : m % 4 ≠ 2) (hcop : ((NumberField.discr L).natAbs).Coprime m) :
    ∃ (t : Ideal (𝓞 K) → (ZMod m)ˣ)
      (S : {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} → Set (Ideal (𝓞 K))),
      (∀ τ, S τ ⊆ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ}) ∧
      (∀ τ, ∀ 𝔭 ∈ S τ, t 𝔭 = (τ : (ZMod m)ˣ)) ∧
      (∀ τ, HasDirichletDensity (S τ)
          ((Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ) : ℝ)⁻¹)) := by
  classical
  haveI : NeZero m := ⟨by lia⟩
  let M := CyclotomicField m L
  haveI : IsGalois K M := isGalois_compositum_base K L m M
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  haveI : FiniteDimensional K M := inferInstance
  obtain ⟨ζ, hζ⟩ : ∃ r : M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) L M (Set.mem_singleton m) (NeZero.ne m)
  set χK : Gal(M/K) →* (ZMod m)ˣ := hζ.autToPow K with hχK
  have hΦbij : Function.Bijective ((AlgEquiv.restrictNormalHom L).prod χK) :=
    compositum_charProd_bijective K L M m hcop ζ hζ
  set equivΦ : Gal(M/K) ≃* Gal(L/K) × (ZMod m)ˣ :=
    MulEquiv.ofBijective _ hΦbij with hequivΦ
  set e2 : Gal(M/L) ≃* (ZMod m)ˣ :=
    MulEquiv.ofBijective (hζ.autToPow L) (autToPow_L_bijective K L M m hcop ζ hζ) with he2
  haveI : IsMulCommutative Gal(M/L) :=
    .of_comm fun a b ↦ e2.injective (by rw [map_mul, map_mul]; exact mul_comm (e2 a) (e2 b))
  haveI hGcomm : ∀ x y : Gal(L/K), x * y = y * x := fun x y ↦ mul_comm' x y
  haveI : IsMulCommutative Gal(M/K) :=
    .of_comm fun a b ↦ equivΦ.injective (by
      rw [map_mul, map_mul, Prod.mul_def, Prod.mul_def, hGcomm, mul_comm
        ((equivΦ a).2) ((equivΦ b).2)])
  set σM : (ZMod m)ˣ → Gal(M/K) := fun τ ↦ equivΦ.symm (σ, τ) with hσM
  have hσMpair : ∀ τ, (AlgEquiv.restrictNormalHom L (σM τ), χK (σM τ)) = (σ, τ) :=
    fun τ ↦ equivΦ.apply_symm_apply (σ, τ)
  have hσMrestr : ∀ τ, AlgEquiv.restrictNormalHom L (σM τ) = σ :=
    fun τ ↦ congrArg Prod.fst (hσMpair τ)
  have hσMchar : ∀ τ, χK (σM τ) = τ :=
    fun τ ↦ congrArg Prod.snd (hσMpair τ)
  refine ⟨fun 𝔭 ↦ χK (frobeniusClass K M 𝔭).out,
    fun τ ↦ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K M 𝔭 ∧
      frobeniusClass K M 𝔭 = ConjClasses.mk (σM τ)}, ?_, ?_, ?_⟩
  · rintro τ 𝔭 ⟨hp, hunrM, hfr⟩
    have hunrL : UnramifiedIn K L 𝔭 := unramifiedIn_tower_descend K L M 𝔭 hunrM
    exact ⟨hp, hunrL,
      frobeniusClass_proj K L M σ (σM τ) (hσMrestr τ) 𝔭 hunrM hunrL hfr⟩
  · rintro τ 𝔭 ⟨-, -, hfr⟩
    have hconj : IsConj (frobeniusClass K M 𝔭).out (σM (τ : (ZMod m)ˣ)) := by
      rw [hfr]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq _)
    change χK (frobeniusClass K M 𝔭).out = (τ : (ZMod m)ˣ)
    rw [isConj_iff_eq.mp (χK.map_isConj hconj), hσMchar]
  · rintro ⟨τ, hτ⟩
    exact density_crossing_fibre_aux K L M m hm4 hcop (σM τ)
      (zpowers_inf_fixingSubgroup_eq_bot_aux K L M m ζ hζ σ τ hτ (σM τ) (hσMrestr τ)
        (hσMchar τ) hΦbij)

private theorem exists_cyclotomicCrossing_fibres
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) (m : ℕ) (hm : 1 ≤ m)
    (hm4 : m % 4 ≠ 2) (hcop : ((NumberField.discr L).natAbs).Coprime m) :
    ∃ S : {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} → Set (Ideal (𝓞 K)),
      (Set.univ : Set {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ}).PairwiseDisjoint S ∧
      (∀ τ, S τ ⊆ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ}) ∧
      (∀ τ, HasDirichletDensity (S τ)
          ((Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ) : ℝ)⁻¹)) := by
  obtain ⟨t, S, hsub, htag, hd⟩ := exists_crossing_family_tagged K L σ m hm hm4 hcop
  exact ⟨S, pairwiseDisjoint_of_tag t Subtype.val Subtype.val_injective S htag, hsub, hd⟩

/-- Sharifi 7.2.2 Step 2 — partial **lower bound** on `δ_inf(S_σ)` coming from one
cyclotomic crossing modulus `m`: `|H_n(m)|/(|G|·|H(m)|)` bounds the `liminf` of the
density ratio for `S_σ` in `K`. Source quote (p. 144): "δ_inf(S_σ) ≥ |H_n|/(|G|·|H|)".

The crossing is only valid at *admissible* `m`, so this per-`m` bound carries the same
two hypotheses as `exists_cyclotomicCrossing_fibres`: `hm4 : m % 4 ≠ 2` (feeding the
cyclotomic case) and `hcop : ((NumberField.discr L).natAbs).Coprime m` (the
linear-disjointness via the everywhere-unramified intersection / `discr_dvd_discr`). The
consumer `liminf_ratio_ge_inv_card_G` drives `m` along admissible primes. -/
theorem liminf_density_S_sigma_ge_card_H_n_div_GH
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb : IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) (m : ℕ) (_hm : 1 ≤ m)
    (hm4 : m % 4 ≠ 2) (hcop : ((NumberField.discr L).natAbs).Coprime m) :
    (Nat.card {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} : ℝ)
        / (Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ))
      ≤ Filter.liminf
          (fun s : ℝ ↦
            primeIdealZetaSum
                {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
                  frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
              / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
          (𝓝[>] 1) := by
  classical
  set Sσ : Set (Ideal (𝓞 K)) :=
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ frobeniusClass K L 𝔭 = ConjClasses.mk σ}
    with hSσ
  set c : ℝ := (Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ) : ℝ)⁻¹ with hc
  obtain ⟨S, hpd, hsub, hd⟩ := exists_cyclotomicCrossing_fibres K L σ m _hm hm4 hcop
  have : Fintype {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} := Fintype.ofFinite _
  set t : Finset {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} := Finset.univ with ht
  have hpd' : (t : Set {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ}).PairwiseDisjoint S := by
    rw [ht, Finset.coe_univ]; exact hpd
  have hUdens : HasDirichletDensity (⋃ i ∈ t, S i) ((t.card : ℝ) • c) :=
    hasDirichletDensity_biUnion_const t S c hpd' fun i _ ↦ hd i
  have hUsub : (⋃ i ∈ t, S i) ⊆ Sσ := Set.iUnion₂_subset fun i _ ↦ hsub i
  have hUlow : HasLowerDirichletDensity (⋃ i ∈ t, S i) ((t.card : ℝ) • c) := hUdens.hasLower
  have hSσlow : HasLowerDirichletDensity Sσ
      (Filter.liminf
        (fun s : ℝ ↦ primeIdealZetaSum Sσ s / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
        (𝓝[>] 1)) := rfl
  have hmono := HasLowerDirichletDensity.mono hUsub hUlow hSσlow
  have htcard : (t.card : ℝ) • c
      = (Nat.card {τ : (ZMod m)ˣ // Nat.card Gal(L/K) ∣ orderOf τ} : ℝ)
          / (Nat.card Gal(L/K) * Nat.card ((ZMod m)ˣ)) := by
    rw [ht, Finset.card_univ, hc, smul_eq_mul, ← Nat.card_eq_fintype_card, div_eq_mul_inv]
  rw [htcard] at hmono
  exact hmono

/-! #### Number-theoretic helpers for `H_n_over_H_tends_to_one`

The proof is a direct CRT-free argument: writing `total k = φ(n^k)`,
`good k = #{τ : n ∣ ord τ}` and `bad k = #{τ : n ∤ ord τ}` in the unit group
`(ZMod (n^k))ˣ`, we bound `bad k / total k → 0` and conclude `good k / total k → 1`.
The key is a *uniform* (cyclicity-free) torsion bound `torsion_card_le`, fed at the
exponent `E = λ(n^k)`. The `p = 2` non-cyclic prime power needs no special handling:
the argument stays at the level of the relatively-negligible "bad" set. -/

/-- Uniform torsion bound in any finite commutative group:
`#{x : xᴹ = 1} · (E / gcd(E, M)) ≤ |G|`, where `E = Monoid.exponent G`. -/
private theorem torsion_card_le (G : Type*) [CommGroup G] [Finite G] (M : ℕ) :
    Nat.card {x : G // x ^ M = 1} * (Monoid.exponent G / Nat.gcd (Monoid.exponent G) M)
      ≤ Nat.card G := by
  classical
  set f : G →* G := powMonoidHom M with hf
  have hker : Nat.card f.ker = Nat.card {x : G // x ^ M = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [MonoidHom.mem_ker]; rfl)
  have hcard : Nat.card f.ker * Nat.card f.range = Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
    ring
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
  have hord : orderOf (g ^ M) = Monoid.exponent G / Nat.gcd (Monoid.exponent G) M := by
    rw [orderOf_pow, hg]
  have hle : orderOf (g ^ M) ≤ Nat.card f.range := by
    rw [← Nat.card_zpowers]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion (by
      rw [Subgroup.zpowers_le]; exact ⟨g, rfl⟩)) (Subgroup.inclusion_injective _)
  rw [← hord]
  calc Nat.card {x : G // x ^ M = 1} * orderOf (g ^ M)
      = Nat.card f.ker * orderOf (g ^ M) := by rw [hker]
    _ ≤ Nat.card f.ker * Nat.card f.range := Nat.mul_le_mul_left _ hle
    _ = Nat.card G := hcard

/-- The `q`-adic valuation of the "capped" modulus `ordCompl[p] E * p ^ (v - 1)` (which
replaces `E`'s `p`-part by `p ^ (v - 1)`): it is `v - 1` at `q = p` and `v_q(E)` elsewhere. -/
private theorem factorization_ordCompl_mul_pow (E p v : ℕ) (hp : p.Prime) (hE : E ≠ 0) (q : ℕ) :
    (ordCompl[p] E * p ^ (v - 1)).factorization q
      = if q = p then v - 1 else E.factorization q := by
  rw [Nat.factorization_mul (Nat.ordCompl_pos p hE).ne' (pow_ne_zero _ hp.ne_zero)]
  simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_apply,
    Nat.factorization_ordCompl]
  by_cases hq : q = p
  · subst hq; rw [Finsupp.erase_same, if_pos rfl, if_pos rfl, zero_add]
  · rw [Finsupp.erase_ne hq, if_neg fun h ↦ hq h.symm, if_neg hq, add_zero]

/-- If `d ∣ E` and the `p`-adic valuation of `d` is `≤ v - 1`, then `d` divides the
"capped" modulus `ordCompl[p] E * p ^ (v - 1)` (which replaces `E`'s `p`-part by
`p ^ (v - 1)`). Used to land a small-order element in an `M`-torsion subgroup. -/
private theorem dvd_capped (E d p v : ℕ) (hp : p.Prime) (hE : E ≠ 0) (hd : d ∣ E)
    (hvp : d.factorization p ≤ v - 1) : d ∣ ordCompl[p] E * p ^ (v - 1) := by
  have hdne : d ≠ 0 := fun h ↦ by subst h; exact hE (Nat.eq_zero_of_zero_dvd hd)
  rw [← Nat.factorization_le_iff_dvd hdne
    (mul_ne_zero (Nat.ordCompl_pos p hE).ne' (pow_ne_zero _ hp.ne_zero))]
  intro q
  rw [factorization_ordCompl_mul_pow E p v hp hE q]
  by_cases hq : q = p
  · subst hq; rwa [if_pos rfl]
  · rw [if_neg hq]; exact (Nat.factorization_le_iff_dvd hdne hE).mpr hd q

/-- The capped modulus `ordCompl[p] E * p ^ (v - 1)` divides `E` when `v - 1 ≤ v_p(E)`. -/
private theorem M_dvd_E (E p v : ℕ) (hp : p.Prime) (hE : E ≠ 0) (hle : v - 1 ≤ E.factorization p) :
    ordCompl[p] E * p ^ (v - 1) ∣ E := by
  rw [← Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.ordCompl_pos p hE).ne' (pow_ne_zero _ hp.ne_zero)) hE]
  intro q
  rw [factorization_ordCompl_mul_pow E p v hp hE q]
  by_cases hq : q = p
  · subst hq; rwa [if_pos rfl]
  · rw [if_neg hq]

/-- Factoring out the complementary `p`-power: `E = (ordCompl[p] E * p ^ (v - 1)) *
p ^ (v_p(E) - (v - 1))`, used to compute `E / M = p ^ (v_p(E) - (v - 1))`. -/
private theorem E_eq_M_mul (E p v : ℕ) (hle : v - 1 ≤ E.factorization p) :
    E = ordCompl[p] E * p ^ (v - 1) * p ^ (E.factorization p - (v - 1)) := by
  rw [mul_assoc, ← pow_add,
    show v - 1 + (E.factorization p - (v - 1)) = E.factorization p by lia,
    mul_comm (ordCompl[p] E), Nat.ordProj_mul_ordCompl_eq_self]

/-- Cardinality monotonicity for the "bad at `p`" set sitting inside an `M`-torsion
subgroup, given each bad element satisfies `xᴹ = 1`. -/
private theorem bad_le_torsion (G : Type*) [Finite G] [Monoid G] (M p v : ℕ)
    (h : ∀ x : G, ¬ p ^ v ∣ orderOf x → x ^ M = 1) :
    Nat.card {x : G // ¬ p ^ v ∣ orderOf x} ≤ Nat.card {x : G // x ^ M = 1} :=
  Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ h).injective

/-- If `n ∤ d` (with `n, d ≠ 0`) then some prime power `p ^ v_p(n)` already fails to
divide `d`: the contrapositive of the prime-power criterion `n ∣ d`. -/
private theorem exists_prime_pow_not_dvd (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) (hndvd : ¬ n ∣ d) :
    ∃ p ∈ n.primeFactors, ¬ p ^ (n.factorization p) ∣ d := by
  by_contra! hcon
  apply hndvd
  rw [← Nat.factorization_le_iff_dvd hn hd]
  intro p
  by_cases hp : p ∈ n.primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hd).mp (hcon p hp)
  · have hzero : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    rw [hzero]; exact Nat.zero_le _

/-- A subtype carved by `P` injects into a finite union of subtypes carved by `Q i`
whenever `P x` forces some `Q i x` with `i ∈ s`; hence its card is `≤ Σ_i #{Q i}`. -/
private theorem card_le_sum_card {G : Type*} [Finite G] {ι : Type*} (s : Finset ι)
    (P : G → Prop) (Q : ι → G → Prop) (h : ∀ x, P x → ∃ i ∈ s, Q i x) :
    Nat.card {x : G // P x} ≤ ∑ i ∈ s, Nat.card {x : G // Q i x} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card]
  calc Fintype.card {x : G // P x}
      = (Finset.univ.filter P).card := by rw [Fintype.card_subtype]
    _ ≤ (s.biUnion (fun i ↦ Finset.univ.filter (Q i))).card := by
        refine Finset.card_le_card (fun x hx ↦ ?_)
        rw [Finset.mem_filter] at hx
        obtain ⟨i, hi, hqi⟩ := h x hx.2
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hqi⟩⟩
    _ ≤ ∑ i ∈ s, (Finset.univ.filter (Q i)).card := Finset.card_biUnion_le
    _ = ∑ i ∈ s, Fintype.card {x : G // Q i x} :=
        Finset.sum_congr rfl (fun i _ ↦ by rw [Fintype.card_subtype])

/-- Each per-prime tail `1 / p ^ (k · v - v - 1) → 0` as `k → ∞` (base `p ≥ 2`,
exponent `→ ∞`). -/
private theorem summand_tendsto (p v : ℕ) (hp : 2 ≤ p) (hv : 1 ≤ v) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (k * v - v - 1)) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hpinv1 : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hp0]; exact_mod_cast hp.trans_lt' Nat.one_lt_two
  have hbase : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpinv1
  have hexp : Tendsto (fun k : ℕ ↦ k * v - v - 1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ ↦ k - (v + 1)) (fun k ↦ ?_)
      (tendsto_sub_atTop_nat (v + 1))
    have : k ≤ k * v := Nat.le_mul_of_pos_right k hv; lia
  refine (hbase.comp hexp).congr (fun k ↦ ?_)
  simp [Function.comp_apply, one_div, inv_pow]

/-- The "bad" ratio is bounded by the sum of per-prime tails: from a cover
`bad ≤ Σ_p badp` and the per-prime bounds `badp · P p ^ e ≤ total`, conclude
`bad / total ≤ Σ_p 1 / P p ^ e` in `ℝ`. -/
private theorem ratio_bound (bad total : ℕ) (s : Finset ℕ) (badp : ℕ → ℕ) (e : ℕ → ℕ) (P : ℕ → ℕ)
    (htot : 0 < total) (hcover : bad ≤ ∑ p ∈ s, badp p) (hP : ∀ p ∈ s, 0 < P p)
    (hbound : ∀ p ∈ s, badp p * (P p) ^ (e p) ≤ total) :
    (bad : ℝ) / total ≤ ∑ p ∈ s, (1 : ℝ) / (P p : ℝ) ^ (e p) := by
  have htotR : (0 : ℝ) < total := by exact_mod_cast htot
  have hnum : (bad : ℝ) ≤ ∑ p ∈ s, (badp p : ℝ) := by
    calc (bad : ℝ) ≤ ((∑ p ∈ s, badp p : ℕ) : ℝ) := by exact_mod_cast hcover
      _ = ∑ p ∈ s, (badp p : ℝ) := by push_cast; ring
  calc (bad : ℝ) / total
      ≤ (∑ p ∈ s, (badp p : ℝ)) / total := by gcongr
    _ = ∑ p ∈ s, (badp p : ℝ) / total := by rw [Finset.sum_div]
    _ ≤ ∑ p ∈ s, (1 : ℝ) / (P p : ℝ) ^ (e p) := by
        refine Finset.sum_le_sum (fun p hps ↦ ?_)
        have hPp : (0 : ℝ) < (P p : ℝ) ^ (e p) := by have := hP p hps; positivity
        rw [div_le_div_iff₀ htotR hPp, one_mul]
        calc (badp p : ℝ) * (P p : ℝ) ^ (e p) = ((badp p * (P p) ^ (e p) : ℕ) : ℝ) := by
              push_cast; ring
          _ ≤ (total : ℝ) := by exact_mod_cast hbound p hps

/-- Shared core of the per-prime bounds: in a finite commutative group `G` whose exponent
has `p`-adic valuation at least `e + (v - 1)`, the number of `x` with `p ^ v ∤ ord x`, times
`p ^ e`, is at most `|G|`. The small-order elements all land in the `M`-torsion subgroup
for the capped modulus `M = ordCompl[p] E · p ^ (v - 1)`, whose index supplies the `p ^ e`
factor via `torsion_card_le`. -/
private theorem perprime_bound_core (G : Type*) [CommGroup G] [Finite G] (p v e : ℕ)
    (hp : p.Prime) (hv1 : 1 ≤ v) (he : e + (v - 1) ≤ (Monoid.exponent G).factorization p) :
    Nat.card {x : G // ¬ p ^ v ∣ orderOf x} * p ^ e ≤ Nat.card G := by
  classical
  set E := Monoid.exponent G with hE
  have hEne : E ≠ 0 := hE ▸ (Monoid.ExponentExists.of_finite (G := G)).exponent_ne_zero
  set M := ordCompl[p] E * p ^ (v - 1)
  have hMne : M ≠ 0 := mul_ne_zero (Nat.ordCompl_pos p hEne).ne' (pow_ne_zero _ hp.ne_zero)
  have hle1 : v - 1 ≤ E.factorization p := by lia
  have hMdvdE : M ∣ E := M_dvd_E E p v hp hEne hle1
  have hgcd : Nat.gcd E M = M := Nat.gcd_eq_right hMdvdE
  have hEdivM : E / M = p ^ (E.factorization p - (v - 1)) :=
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hMne) (E_eq_M_mul E p v hle1)
  have hbad_sub : Nat.card {x : G // ¬ p ^ v ∣ orderOf x} ≤ Nat.card {x : G // x ^ M = 1} := by
    refine bad_le_torsion G M p v (fun x hx ↦ ?_)
    rw [← orderOf_dvd_iff_pow_eq_one]
    refine dvd_capped E (orderOf x) p v hp hEne ?_ ?_
    · rw [hE]; exact Monoid.order_dvd_exponent x
    · by_contra! hcon
      exact hx ((Nat.Prime.pow_dvd_iff_le_factorization hp (orderOf_pos x).ne').mpr (by lia))
  have hEM : p ^ e ≤ E / M := by
    rw [hEdivM]; exact pow_le_pow_right₀ hp.one_le (by lia)
  calc Nat.card {x : G // ¬ p ^ v ∣ orderOf x} * p ^ e
      ≤ Nat.card {x : G // x ^ M = 1} * p ^ e := Nat.mul_le_mul_right _ hbad_sub
    _ ≤ Nat.card {x : G // x ^ M = 1} * (E / M) := Nat.mul_le_mul_left _ hEM
    _ = Nat.card {x : G // x ^ M = 1} * (E / Nat.gcd E M) := by rw [hgcd]
    _ ≤ Nat.card G := torsion_card_le G M

/-- Exponent-keyed per-prime bound — the generalisation of `perprime_bound` from the
specific group `(ZMod (n^k))ˣ` to *any* finite commutative group `G`, keyed on a
divisibility `p ^ a ∣ Monoid.exponent G` rather than on the Carmichael function of `n^k`.
The number of `x : G` with `p ^ v ∤ ord x`, times `p ^ (a - v - 1)`, is at most `|G|`.

Used at the admissible-prime sequence `m ≡ 1 (mod 4·n^k)` of `liminf_ratio_ge_inv_card_G`:
there `G = (ZMod m)ˣ` is cyclic of exponent `m - 1`, and `n^k ∣ m - 1`, so
`p ^ (k·v_p(n)) ∣ m - 1 = exponent`. -/
private theorem perprime_bound_exp (G : Type*) [CommGroup G] [Finite G] (p a v : ℕ)
    (hp : p.Prime) (hv1 : 1 ≤ v) (hav : v ≤ a) (hdvd : p ^ a ∣ Monoid.exponent G) :
    Nat.card {x : G // ¬ p ^ v ∣ orderOf x} * p ^ (a - v - 1) ≤ Nat.card G := by
  have haE : a ≤ (Monoid.exponent G).factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp
      (Monoid.ExponentExists.of_finite (G := G)).exponent_ne_zero).mp hdvd
  exact perprime_bound_core G p v _ hp hv1 (by lia)

/-- Single-group form of the `H_n` ratio lower bound — the generalisation of (the per-`k`
step inside) `H_n_over_H_tends_to_one` to *any* finite commutative group `G` whose
exponent is divisible by `p ^ (k·v_p(n))` for every prime `p ∣ n`. Then
`|{τ : n ∣ ord τ}| / |G| ≥ 1 - Σ_{p ∣ n} 1/p^(k·v_p(n) - v_p(n) - 1)`. Used at the
admissible-prime sequence (`G = (ZMod m)ˣ`, exponent `m - 1`, `n^k ∣ m - 1`) to drive
the ratio to `1` by `k → ∞`. Built from `card_le_sum_card`, `exists_prime_pow_not_dvd`,
`ratio_bound` and the exponent-keyed `perprime_bound_exp`. -/
private theorem H_n_ratio_ge (G : Type*) [CommGroup G] [Finite G] (n k : ℕ) (hn2 : 2 ≤ n)
    (hk : 1 ≤ k)
    (hexp : ∀ p ∈ n.primeFactors, p ^ (k * n.factorization p) ∣ Monoid.exponent G) :
    1 - (∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ^ (k * n.factorization p - n.factorization p - 1))
      ≤ (Nat.card {τ : G // n ∣ orderOf τ} : ℝ) / Nat.card G := by
  classical
  set total : ℕ := Nat.card G with htotal
  set good : ℕ := Nat.card {τ : G // n ∣ orderOf τ} with hgood
  set bad : ℕ := Nat.card {τ : G // ¬ n ∣ orderOf τ} with hbad
  have htotpos : 0 < total := Nat.card_pos
  have hgb : good + bad = total := by
    have : Fintype G := Fintype.ofFinite G
    rw [hgood, hbad, htotal]
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl]
    have hle : Fintype.card {τ : G // n ∣ orderOf τ} ≤ Fintype.card G := Fintype.card_subtype_le _
    lia
  have hbadratio : (bad : ℝ) / total
      ≤ ∑ p ∈ n.primeFactors,
          (1 : ℝ) / (p : ℝ) ^ (k * n.factorization p - n.factorization p - 1) := by
    refine ratio_bound bad total n.primeFactors
      (fun p ↦ Nat.card {τ : G // ¬ p ^ n.factorization p ∣ orderOf τ})
      (fun p ↦ k * n.factorization p - n.factorization p - 1) (fun p ↦ p)
      htotpos ?_ ?_ ?_
    · rw [hbad]
      refine card_le_sum_card n.primeFactors (fun τ ↦ ¬ n ∣ orderOf τ)
        (fun p τ ↦ ¬ p ^ n.factorization p ∣ orderOf τ) (fun τ hτ ↦ ?_)
      exact exists_prime_pow_not_dvd n (orderOf τ) (by lia) (orderOf_pos τ).ne' hτ
    · exact fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hv1 : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hpp (by lia) hpn
      have hav : n.factorization p ≤ k * n.factorization p := Nat.le_mul_of_pos_left _ hk
      exact perprime_bound_exp G p (k * n.factorization p) (n.factorization p) hpp hv1 hav
        (hexp p hp)
  have htk : (total : ℝ) ≠ 0 := by exact_mod_cast htotpos.ne'
  have heq : (good : ℝ) / total = 1 - (bad : ℝ) / total := by
    have hgbk : (good : ℝ) + (bad : ℝ) = (total : ℝ) := by exact_mod_cast hgb
    field_simp
    linarith [hgbk]
  rw [heq]
  linarith [hbadratio]

/-- For a sequence of moduli `m k` with `n ^ k` dividing the exponent of `(ZMod (m k))ˣ`,
the ratio `|H_n(m k)|/|H(m k)| → 1` as `k → ∞`: the `n = 1` case is constant `1`, and the
`n ≥ 2` case is squeezed between `1 - Σ_{p ∣ n} p^{-(k·v_p(n) - v_p(n) - 1)} → 1` and `1`. -/
private theorem ratio_card_dvd_orderOf_tendsto_one (n : ℕ) (hn1 : 1 ≤ n) (m : ℕ → ℕ)
    (hmNeZero : ∀ k, NeZero (m k))
    (hdvd : ∀ k, 1 ≤ k → ∀ p ∈ n.primeFactors,
      p ^ (k * n.factorization p) ∣ Monoid.exponent (ZMod (m k))ˣ) :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.card {τ : (ZMod (m k))ˣ // n ∣ orderOf τ} : ℝ)
      / Nat.card ((ZMod (m k))ˣ)) Filter.atTop (𝓝 1) := by
  rcases eq_or_lt_of_le hn1 with hn1' | hn2'
  · have hconst : ∀ k, (Nat.card {τ : (ZMod (m k))ˣ // n ∣ orderOf τ} : ℝ)
        / Nat.card ((ZMod (m k))ˣ) = 1 := fun k ↦ by
      have := hmNeZero k
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x ↦ hn1'.symm ▸ one_dvd _)),
        div_self (by exact_mod_cast Nat.card_pos.ne')]
    rw [tendsto_congr hconst]
    exact tendsto_const_nhds
  · have hn2 : 2 ≤ n := hn2'
    set S : ℕ → ℝ := fun k ↦ ∑ p ∈ n.primeFactors,
      (1 : ℝ) / (p : ℝ) ^ (k * n.factorization p - n.factorization p - 1) with hSdef
    have hSt : Filter.Tendsto S Filter.atTop (𝓝 0) := by
      rw [hSdef, show (0 : ℝ) = ∑ _p ∈ n.primeFactors, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ (fun p hp ↦ ?_)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact summand_tendsto p (n.factorization p) hpp.two_le
        (Nat.Prime.factorization_pos_of_dvd hpp (by lia) (Nat.dvd_of_mem_primeFactors hp))
    have hlo : Filter.Tendsto (fun k ↦ 1 - S k) Filter.atTop (𝓝 1) := by
      simpa using hSt.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
      (Filter.Eventually.of_forall (fun k ↦ ?_))
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
      exact H_n_ratio_ge (ZMod (m k))ˣ n k hn2 hk1 (hdvd k hk1)
    · have := hmNeZero k
      rw [div_le_one (by exact_mod_cast (Nat.card_pos : 0 < Nat.card ((ZMod (m k))ˣ)))]
      exact_mod_cast Nat.card_le_card_of_injective
        (Subtype.val : {τ : (ZMod (m k))ˣ // n ∣ orderOf τ} → _) Subtype.val_injective

/-- For each `k` there is a prime `m > d` with `m % 4 ≠ 2` and `n ^ k ∣ m - 1`: an admissible
modulus for the cyclotomic crossing, from Dirichlet's theorem on primes in `1 (mod 4·n^k)`. -/
private theorem exists_admissible_prime (n d : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∃ m : ℕ, m.Prime ∧ d < m ∧ m % 4 ≠ 2 ∧ n ^ k ∣ m - 1 := by
  obtain ⟨m, hmgt, hmp, hmeq⟩ := Nat.forall_exists_prime_gt_and_modEq (max d 1)
    (q := 4 * n ^ k) (by positivity) (Nat.coprime_one_left _)
  have hdvd : 4 * n ^ k ∣ m - 1 := (Nat.modEq_iff_dvd' hmp.one_lt.le).mp hmeq.symm
  refine ⟨m, hmp, by omega, ?_, dvd_trans ⟨4, by ring⟩ hdvd⟩
  have := dvd_trans ⟨n ^ k, rfl⟩ hdvd
  omega

/-- Per-`σ` lower bound `δ_inf(S_σ) ≥ 1/|G|`, the limit of the per-`m` bound
`liminf_density_S_sigma_ge_card_H_n_div_GH` as `m → ∞` along a sequence of
*admissible primes* `m_k ≡ 1 (mod 4·n^k)` with `m_k > |disc L|` (Dirichlet's theorem on
primes in arithmetic progression). The lower half of Sharifi 7.2.2 Step 2 (p. 144). -/
theorem liminf_ratio_ge_inv_card_G
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb : IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    (Nat.card Gal(L/K) : ℝ)⁻¹
      ≤ Filter.liminf
          (fun s : ℝ ↦
            primeIdealZetaSum
                {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
                  frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
              / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
          (𝓝[>] 1) := by
  classical
  set n : ℕ := Nat.card Gal(L/K) with hn
  set L_inf : ℝ :=
    Filter.liminf
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
      (𝓝[>] 1) with hLinf
  have hnpos : 0 < n := hn ▸ Nat.card_pos
  have hn1 : 1 ≤ n := hnpos
  set dB : ℕ := (NumberField.discr L).natAbs with hdB
  have hdBpos : 0 < dB := by
    rw [hdB, Int.natAbs_pos]
    exact NumberField.discr_ne_zero L
  choose m hmp hmgt hm4 hmdvd using exists_admissible_prime n dB hn1
  have hm1 : ∀ k, 1 ≤ m k := fun k ↦ (hmp k).one_lt.le
  have hmne : ∀ k, m k ≠ 0 := fun k ↦ (hmp k).pos.ne'
  have hmNeZero : ∀ k, NeZero (m k) := fun k ↦ ⟨hmne k⟩
  have hmcop : ∀ k, dB.Coprime (m k) := fun k ↦ by
    rw [Nat.coprime_comm, (hmp k).coprime_iff_not_dvd]
    exact fun hdvd ↦ absurd (Nat.le_of_dvd hdBpos hdvd) (Nat.not_le.mpr (hmgt k))
  have hexp : ∀ k, Monoid.exponent (ZMod (m k))ˣ = m k - 1 := fun k ↦ by
    haveI : Fact (m k).Prime := ⟨hmp k⟩
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (hmp k)]
  have hbound : ∀ k : ℕ,
      (Nat.card {τ : (ZMod (m k))ˣ // n ∣ orderOf τ} : ℝ)
          / Nat.card ((ZMod (m k))ˣ) * (n : ℝ)⁻¹ ≤ L_inf := by
    intro k
    have hbnd := liminf_density_S_sigma_ge_card_H_n_div_GH K L σ (m k) (hm1 k) (hm4 k)
      (hdB ▸ hmcop k)
    rw [← hn, ← hLinf] at hbnd
    refine le_trans (le_of_eq ?_) hbnd
    have hHpos : (0 : ℝ) < Nat.card ((ZMod (m k))ˣ) := by
      have := hmNeZero k
      exact_mod_cast Nat.card_pos
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    field_simp
  have hexpdvd : ∀ k, 1 ≤ k → ∀ p ∈ n.primeFactors,
      p ^ (k * n.factorization p) ∣ Monoid.exponent (ZMod (m k))ˣ := fun k _ p hp ↦ by
    rw [hexp k]
    refine dvd_trans ?_ (hmdvd k)
    calc p ^ (k * n.factorization p) = (p ^ n.factorization p) ^ k := by rw [← pow_mul, mul_comm]
      _ ∣ n ^ k := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) k
  have htends : Filter.Tendsto
      (fun k : ℕ ↦ (Nat.card {τ : (ZMod (m k))ˣ // n ∣ orderOf τ} : ℝ)
          / Nat.card ((ZMod (m k))ˣ) * (n : ℝ)⁻¹)
      Filter.atTop (𝓝 ((n : ℝ)⁻¹)) := by
    simpa using
      (ratio_card_dvd_orderOf_tendsto_one n hn1 m hmNeZero hexpdvd).mul_const ((n : ℝ)⁻¹)
  exact le_of_tendsto htends (Filter.Eventually.of_forall hbound)

/-- The density ratios of the `|G|` Frobenius-fibres `S_σ` (over
`σ ∈ Gal(L/K)`) sum to the ratio for the unramified primes, which tends
to `1` as `s ↓ 1` since the ramified primes are finite
(`finite_ramifiedIn`, density `0`). Sharifi 7.2.2 Step 2: the `S_σ`
partition the unramified primes. -/
theorem ratioSum_frobeniusFibres_tendsto_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb : IsMulCommutative Gal(L/K)] :
    Filter.Tendsto
      (fun s : ℝ ↦ ∑ σ : Gal(L/K),
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
      (𝓝[>] 1) (𝓝 1) := by
  classical
  set S : Gal(L/K) → Set (Ideal (𝓞 K)) := fun σ ↦
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ frobeniusClass K L 𝔭 = ConjClasses.mk σ}
    with hS
  set R : Set (Ideal (𝓞 K)) :=
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭} with hR
  set D : ℝ → ℝ := primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) with hD
  letI : CommMonoid Gal(L/K) := IsMulCommutative.instCommMonoid
  have hmk_inj : Function.Injective (ConjClasses.mk : Gal(L/K) → ConjClasses Gal(L/K)) :=
    ConjClasses.mk_injective
  have hpd : ((Finset.univ : Finset Gal(L/K)) : Set Gal(L/K)).PairwiseDisjoint S := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun 𝔭 ha hb ↦ hab (hmk_inj ?_)
    rw [hS] at ha hb
    exact ha.2.2.symm.trans hb.2.2
  have hdisjR : Disjoint (⋃ σ ∈ (Finset.univ : Finset Gal(L/K)), S σ) R := by
    refine Set.disjoint_left.mpr fun 𝔭 hmem hbad ↦ ?_
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨σ, -, hσ⟩ := hmem
    exact hbad.2.2 (hS ▸ hσ).2.1
  have hcover : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
      𝔭 ∈ (⋃ σ ∈ (Finset.univ : Finset Gal(L/K)), S σ) ∪ R := by
    intro 𝔭 hp hne
    by_cases hunr : UnramifiedIn K L 𝔭
    · obtain ⟨σ, hσ⟩ := ConjClasses.mk_surjective (frobeniusClass K L 𝔭)
      exact Or.inl <| Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨Finset.mem_univ σ,
        hS ▸ ⟨hp, hunr, hσ.symm⟩⟩⟩
    · exact Or.inr ⟨hp, hne, hunr⟩
  have hRfin : R.Finite := finite_ramifiedIn K L
  have hR0 : Filter.Tendsto (fun s ↦ primeIdealZetaSum R s / D s) (𝓝[>] 1) (𝓝 0) :=
    hasDirichletDensity_of_finite K hRfin
  have hDpos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < D s :=
    (primeIdealZetaSum_univ_tendsto_atTop K).eventually_gt_atTop 0
  have hcomp : Filter.Tendsto (fun s ↦ 1 - primeIdealZetaSum R s / D s) (𝓝[>] 1) (𝓝 1) := by
    simpa using hR0.const_sub 1
  refine hcomp.congr' ?_
  filter_upwards [hDpos, self_mem_nhdsWithin] with s hpos hs1
  simp only [Set.mem_Ioi] at hs1
  have hsum : ∑ σ : Gal(L/K), primeIdealZetaSum (S σ) s
      = primeIdealZetaSum (⋃ σ ∈ (Finset.univ : Finset Gal(L/K)), S σ) s :=
    (primeIdealZetaSum_biUnion_of_pairwiseDisjoint Finset.univ S hpd hs1).symm
  have hadd : primeIdealZetaSum (⋃ σ ∈ (Finset.univ : Finset Gal(L/K)), S σ) s
      + primeIdealZetaSum R s = D s := by
    rw [← primeIdealZetaSum_union_of_disjoint hdisjR hs1, hD]
    exact primeIdealZetaSum_eq_univ_of_forall_prime_mem hcover s
  rw [← Finset.sum_div, hsum]
  field_simp
  linarith [hadd]

section LiminfSumGlue

/-! Generic real-analysis helpers for the pigeonhole glue below. They live in a
conditionally complete linearly ordered topological additive group; the only
instance we apply them at is `ℝ`. -/

variable {ι α : Type*} [AddCommGroup α] [ConditionallyCompleteLinearOrder α]
  [DenselyOrdered α] [AddLeftMono α] {l : Filter ι} [l.NeBot]

/-- Superadditivity of `liminf` over a `Finset.sum`: the sum of the `liminf`s is
at most the `liminf` of the sum. -/
private lemma sum_liminf_le_liminf_sum {κ : Type*} (g : κ → ι → α) (t : Finset κ)
    (hbelow : ∀ j ∈ t, l.IsBoundedUnder (· ≥ ·) (g j))
    (habove : ∀ j ∈ t, l.IsBoundedUnder (· ≤ ·) (g j)) :
    ∑ j ∈ t, liminf (g j) l ≤ liminf (fun x ↦ ∑ j ∈ t, g j x) l := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hbS : l.IsBoundedUnder (· ≥ ·) (fun x ↦ ∑ j ∈ s, g j x) :=
        Finset.sum_fn s g ▸ Filter.isBoundedUnder_ge_sum s
          (fun j hj ↦ hbelow j (Finset.mem_insert_of_mem hj))
      have haS : l.IsBoundedUnder (· ≤ ·) (fun x ↦ ∑ j ∈ s, g j x) :=
        Finset.sum_fn s g ▸ Filter.isBoundedUnder_le_sum s
          (fun j hj ↦ habove j (Finset.mem_insert_of_mem hj))
      have step : liminf (g a) l + liminf (fun x ↦ ∑ j ∈ s, g j x) l
          ≤ liminf (fun x ↦ g a x + ∑ j ∈ s, g j x) l :=
        le_liminf_add (hbelow a (Finset.mem_insert_self a s))
          (habove a (Finset.mem_insert_self a s)) hbS (IsBoundedUnder.isCoboundedUnder_ge haS)
      calc liminf (g a) l + ∑ j ∈ s, liminf (g j) l
          ≤ liminf (g a) l + liminf (fun x ↦ ∑ j ∈ s, g j x) l := by
            gcongr
            exact ih (fun j hj ↦ hbelow j (Finset.mem_insert_of_mem hj))
              (fun j hj ↦ habove j (Finset.mem_insert_of_mem hj))
        _ ≤ liminf (fun x ↦ g a x + ∑ j ∈ s, g j x) l := step
        _ = liminf (fun x ↦ ∑ j ∈ insert a s, g j x) l := by simp_rw [Finset.sum_insert ha]

end LiminfSumGlue

/-- If a finite sum `∑ gᵢ` is above-bounded and each `gⱼ` is below-bounded, then every
`gᵢ` is above-bounded: write `gᵢ = (∑ gⱼ) - ∑_{j ≠ i} gⱼ`. -/
private theorem isBoundedUnder_le_of_isBoundedUnder_le_sum {β ι : Type*} [Fintype ι] {l : Filter β}
    (g : ι → β → ℝ) (hF : l.IsBoundedUnder (· ≤ ·) (fun s ↦ ∑ i, g i s))
    (hbelow : ∀ i, l.IsBoundedUnder (· ≥ ·) (g i)) (i : ι) :
    l.IsBoundedUnder (· ≤ ·) (g i) := by
  classical
  obtain ⟨a, ha⟩ := hF.eventually_le
  obtain ⟨b, hb⟩ := (Finset.sum_fn _ g ▸
    Filter.isBoundedUnder_ge_sum (Finset.univ.erase i) (fun j _ ↦ hbelow j)).eventually_ge
  refine isBoundedUnder_of_eventually_le (a := a - b) ?_
  filter_upwards [ha, hb] with s hsa hsb
  have := Finset.add_sum_erase Finset.univ (fun j ↦ g j s) (Finset.mem_univ i)
  linarith

/-- Pure real-analysis glue: a finite family `gᵢ` of functions, each with
`liminf gᵢ ≥ 1/N` (where `N` is the family size) and bounded below, whose sum
tends to `1`, must each tend to `1/N`. (The lower bounds and the sum-limit pin
every `gᵢ` to `1/N` by a pigeonhole on `liminf`/`limsup`.)

The below-boundedness hypothesis `hbelow` is genuinely needed: a finite `liminf`
lower bound alone does not force below-boundedness in a conditionally complete
order, so without it the statement is false (one `gᵢ` could dip to `-∞` while
keeping a spurious `liminf` and the sum still converging). At the only call site
(`chebotarev_abelian`) each `gᵢ` is a ratio of nonnegative Dirichlet sums, hence
`0 ≤ gᵢ`, so `hbelow` is immediate. -/
theorem tendsto_inv_card_of_liminf_ge_of_sum_tendsto_one {ι : Type*} [Fintype ι]
    {γ : Type*} {l : Filter γ} [l.NeBot] (g : ι → γ → ℝ)
    (hlo : ∀ i, (Fintype.card ι : ℝ)⁻¹ ≤ Filter.liminf (g i) l)
    (hbelow : ∀ i, Filter.IsBoundedUnder (· ≥ ·) l (g i))
    (hsum : Filter.Tendsto (fun s ↦ ∑ i, g i s) l (𝓝 (1 : ℝ))) (i₀ : ι) :
    Filter.Tendsto (g i₀) l (𝓝 (Fintype.card ι : ℝ)⁻¹) := by
  classical
  set N : ℕ := Fintype.card ι with hN
  set F : γ → ℝ := fun s ↦ ∑ i, g i s with hF
  have hFle : l.IsBoundedUnder (· ≤ ·) F := hsum.isBoundedUnder_le
  have hFlimsup : limsup F l = 1 := hsum.limsup_eq
  have hgle : ∀ i, l.IsBoundedUnder (· ≤ ·) (g i) :=
    isBoundedUnder_le_of_isBoundedUnder_le_sum g hFle hbelow
  haveI : Nonempty ι := ⟨i₀⟩
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  set t : Finset ι := Finset.univ.erase i₀ with ht
  have hrestge : l.IsBoundedUnder (· ≥ ·) (fun s ↦ ∑ j ∈ t, g j s) :=
    Finset.sum_fn t g ▸ Filter.isBoundedUnder_ge_sum t (fun j _ ↦ hbelow j)
  have hrestle : l.IsBoundedUnder (· ≤ ·) (fun s ↦ ∑ j ∈ t, g j s) :=
    Finset.sum_fn t g ▸ Filter.isBoundedUnder_le_sum t (fun j _ ↦ hgle j)
  have hcard : t.card = N - 1 := Finset.card_erase_of_mem (Finset.mem_univ i₀)
  have hliminf_rest : ((N : ℝ) - 1) / N ≤ liminf (fun s ↦ ∑ j ∈ t, g j s) l := by
    have hsuper : ∑ j ∈ t, liminf (g j) l ≤ liminf (fun s ↦ ∑ j ∈ t, g j s) l :=
      sum_liminf_le_liminf_sum g t (fun j _ ↦ hbelow j) (fun j _ ↦ hgle j)
    have hlb : ∑ j ∈ t, ((N : ℝ))⁻¹ ≤ ∑ j ∈ t, liminf (g j) l :=
      Finset.sum_le_sum (fun j _ ↦ hlo j)
    have hconst : ∑ _j ∈ t, ((N : ℝ))⁻¹ = (t.card : ℝ) * (N : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hcard] at hlb
    have hcast : ((N : ℝ) - 1) / N = ((N - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by
      have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : (1 : ℕ) ≤ N := hNpos
        push_cast [Nat.cast_sub this]
        ring
      rw [hsub]
      ring
    rw [hcast]
    exact le_trans hlb hsuper
  have hFeq : (fun s ↦ g i₀ s + ∑ j ∈ t, g j s) = F := by
    funext s
    rw [hF]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ g j s) (Finset.mem_univ i₀)
  have hadd : limsup (g i₀) l + liminf (fun s ↦ ∑ j ∈ t, g j s) l
      ≤ limsup (fun s ↦ g i₀ s + ∑ j ∈ t, g j s) l :=
    le_limsup_add (hgle i₀) (IsBoundedUnder.isCoboundedUnder_le (hbelow i₀)) hrestle hrestge
  rw [hFeq, hFlimsup] at hadd
  have hlimsup_le : limsup (g i₀) l ≤ (N : ℝ)⁻¹ := by
    have hrest_le : liminf (fun s ↦ ∑ j ∈ t, g j s) l ≤ 1 - limsup (g i₀) l := by linarith
    have h1 : limsup (g i₀) l ≤ 1 - ((N : ℝ) - 1) / N := by
      linarith [le_trans hliminf_rest hrest_le]
    have h2 : 1 - ((N : ℝ) - 1) / N = (N : ℝ)⁻¹ := by
      field_simp
      ring
    rwa [h2] at h1
  exact tendsto_of_le_liminf_of_limsup_le (hlo i₀) hlimsup_le (hgle i₀) (hbelow i₀)

private theorem isBoundedUnder_ge_ratio_zetaSum (T : Set (Ideal (𝓞 K))) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (1 : ℝ))
      (fun s ↦ primeIdealZetaSum T s / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s) :=
  have hnn : ∀ (S : Set (Ideal (𝓞 K))) (s : ℝ), 0 ≤ primeIdealZetaSum S s := fun S s ↦
    primeIdealZetaSum_def S s ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  isBoundedUnder_of_eventually_ge (a := 0)
    (Filter.Eventually.of_forall fun s ↦ div_nonneg (hnn _ s) (hnn _ s))

/-- **Chebotarev's theorem, abelian case** (Sharifi 7.2.2 Step 2).

For an abelian Galois extension `L/K` of number fields and any
`σ ∈ Gal(L/K)`, the Dirichlet density of primes `𝔭` of `𝓞 K` unramified in
`L` whose Frobenius equals `σ` is `1 / |Gal(L/K)|`.

**Composition**: the `|G|` fibres `S_σ` each have `liminf ≥ 1/|G|`
(`liminf_ratio_ge_inv_card_G`) and their density ratios sum to `1`
(`ratioSum_frobeniusFibres_tendsto_one`); the pigeonhole glue
`tendsto_inv_card_of_liminf_ge_of_sum_tendsto_one` forces each to the
limit `1/|G|`. -/
theorem chebotarev_abelian
    [hAb : IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card Gal(L/K) : ℝ)⁻¹) := by
  simp only [HasDirichletDensity, Nat.card_eq_fintype_card]
  refine tendsto_inv_card_of_liminf_ge_of_sum_tendsto_one
    (fun τ s ↦
      primeIdealZetaSum
          {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
            frobeniusClass K L 𝔭 = ConjClasses.mk τ} s
        / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
    (fun τ ↦ ?_) (fun τ ↦ isBoundedUnder_ge_ratio_zetaSum K _)
    (ratioSum_frobeniusFibres_tendsto_one K L) σ
  simpa only [Nat.card_eq_fintype_card] using liminf_ratio_ge_inv_card_G K L τ

end Chebotarev

end
end

/-! ### Upstream module `CebotarevDensity/Main.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Chebotarev's density theorem

For a finite Galois extension `L/K` of number fields with Galois group
`G = Gal(L/K)` and a conjugacy class `C` of `G`, the Dirichlet density of
primes `𝔭` of `𝓞 K` (unramified in `L`) whose Frobenius conjugacy class is
`C` equals `|C| / |G|`.

The proof (Sharifi 7.2.2 Step 1; Stevenhagen–Lenstra Appendix paragraph 2)
reduces the conjugacy-class statement to the cyclic case via the
intermediate field `E = L^⟨σ⟩` for `σ ∈ C`:

- `L/E` is cyclic of degree `f = |⟨σ⟩|`, hence abelian, so the abelian case
  (`chebotarev_abelian`) gives density `1/f` for primes of `E` with
  Frobenius `σ`.
- A counting argument over the primes of `L` lying above a prime of `K`
  shows that, for the set `S` of primes `𝔭` of `K` whose Frobenius class is
  `C`, and `T_σ` the set of primes `P` of `E` with `σ_P = σ`,

      δ_K(S) = (f · |C| / |G|) · δ_E(T_σ).

  With `δ_E(T_σ) = 1/f` from the cyclic case, this gives `δ_K(S) = |C|/|G|`.

## Main results

* `Chebotarev.chebotarev_density` — Chebotarev's density
  theorem in conjugacy-class form.
* `Chebotarev.dirichlet_primes_in_AP` — Dirichlet's theorem
  on primes in arithmetic progressions, as a corollary.
* `Chebotarev.density_split_completely` — the density of
  primes of `K` that split completely in `L` is `1/[L:K]`.

## References

* Sharifi, *Algebraic Number Theory*, Theorem 7.2.2 (`docs/algnum.pdf`,
  pp. 142–144).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix
  (`docs/cheb.pdf`, p. 18).
-/

noncomputable section

open _root_.Filter NumberField _root_.Topology _root_.Set

namespace Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **Chebotarev's density theorem** (Sharifi 7.2.2; SL Appendix).

For a finite Galois extension `L/K` of number fields with Galois group `G`
and a conjugacy class `C ⊆ G`, the Dirichlet density of the set of primes
`𝔭` of `𝓞 K` (unramified in `L`) such that the Frobenius conjugacy class of
`𝔭` is `C` equals `|C| / |G|`. -/
theorem chebotarev_density
    [FiniteDimensional K L] (C : ConjClasses Gal(L/K)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = C}
      ((Nat.card C.carrier : ℝ) / Nat.card Gal(L/K)) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  let e := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)
  have : IsMulCommutative Gal(L/(IntermediateField.fixedField (Subgroup.zpowers σ))) :=
    .of_comm fun a b ↦ by
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      rw [← map_mul e x y, ← map_mul e y x, mul_comm' x y]
  exact density_lift_through_fixedField σ
    (IntermediateField.fixedField (Subgroup.zpowers σ))
    (e ⟨σ, Subgroup.mem_zpowers σ⟩) rfl rfl
    (chebotarev_abelian _ L (e ⟨σ, Subgroup.mem_zpowers σ⟩))

/-- A set of prime ideals with positive Dirichlet density is infinite. -/
theorem infinite_of_hasDirichletDensity_pos
    {S : Set (Ideal (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity S δ) (hδ : 0 < δ) :
    S.Infinite :=
  fun hfin ↦ hδ.ne' (tendsto_nhds_unique h (hasDirichletDensity_of_finite K hfin))

/-- The carrier of a conjugacy class in a finite monoid has positive cardinality. -/
theorem ConjClasses_carrier_card_pos
    {G : Type*} [Monoid G] [Finite G] (C : ConjClasses G) :
    0 < Nat.card C.carrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective C
  have : Nonempty (ConjClasses.mk a).carrier := ⟨⟨a, ConjClasses.mem_carrier_mk⟩⟩
  exact Nat.card_pos

/-- Existence of *infinitely many* primes with each Frobenius conjugacy class
— a qualitative corollary of `chebotarev_density`. -/
theorem infinite_setOf_frobenius_class
    (C : ConjClasses Gal(L/K)) :
    Set.Infinite
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = C} := by
  refine infinite_of_hasDirichletDensity_pos (chebotarev_density C) ?_
  apply div_pos
  · exact_mod_cast ConjClasses_carrier_card_pos C
  · exact_mod_cast Nat.card_pos (α := Gal(L/K))

/-! ### Sub-lemmas for `dirichlet_primes_in_AP`

The `K = ℚ`, `L = ℚ(μ_n)` specialisation of Chebotarev (Sharifi 7.2.3). The target image-set
of rational primes `p ≡ a [n]` is identified — up to a *finite* set of bad primes — with the
cyclotomic Frobenius-fibre of a Galois element `σ` chosen so that the cyclotomic character
sends `σ` to the unit `a`. Two ingredients beyond `chebotarev_cyclotomic`:

* density is insensitive to finite symmetric differences
  (`hasDirichletDensity_of_finite_symmDiff`), letting us discard the finitely many primes
  dividing `n` (or the single prime `2` in the degenerate `n ≡ 2 [4]` corner);
* the `𝓞 ℚ ≃+* ℤ` dictionary (`Rat.ringOfIntegersEquiv`): every nonzero prime of `𝓞 ℚ` is
  `span {(p)}` for a unique rational prime `p` with `N(span {(p)}) = p`. -/

end Chebotarev

end
end

/-! ### Upstream module `ErdosProblems/Erdos1214.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 1214.
https://www.erdosproblems.com/forum/thread/1214

Informal authors:
- Capi Corrales-Rodrigáñez
- René Schoof

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1214.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1214.lean
-/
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
# Erdős Problem 1214

The mathematical proof and a declaration-by-declaration Leanization plan are in
`tex/1214.tex`.
-/

open _root_.Polynomial
open NumberField
noncomputable section

/-- The elementary two-generator Kummer calculation used after the Chebotarev step.
If an `l`-th root of `b` lies in the irreducible Kummer extension obtained by adjoining an
`l`-th root of `a`, then the class of `b` is generated by the class of `a` modulo `l`-th
powers. -/
private theorem kummer_relation_of_root
    {K : Type*} [Field K] {l : ℕ} [NeZero l]
    {ζ a b : K} (hζ : IsPrimitiveRoot ζ l) (hb : b ≠ 0)
    (hirr : Irreducible (X ^ l - C a))
    (c : AdjoinRoot (X ^ l - C a))
    (hc : c ^ l = algebraMap K (AdjoinRoot (X ^ l - C a)) b) :
    ∃ j < l, ∃ z : K, b = a ^ j * z ^ l := by
  let : Fact (Irreducible (X ^ l - C a)) := ⟨hirr⟩
  have hf : X ^ l - C a ≠ 0 :=
    X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (NeZero.ne l)) a
  let pb := AdjoinRoot.powerBasis hf
  have hdim : pb.dim = l := by
    simp [pb]
  let B : Module.Basis (Fin l) K (AdjoinRoot (X ^ l - C a)) :=
    pb.basis.reindex (finCongr hdim)
  let η : rootsOfUnity l K := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  let τ : AdjoinRoot (X ^ l - C a) ≃ₐ[K] AdjoinRoot (X ^ l - C a) :=
    autAdjoinRootXPowSubC l a η
  have hτroot : τ (AdjoinRoot.root (X ^ l - C a)) =
      algebraMap K (AdjoinRoot (X ^ l - C a)) ζ *
        AdjoinRoot.root (X ^ l - C a) := by
    simpa [τ, η, Algebra.smul_def] using autAdjoinRootXPowSubC_root a η
  have hB (i : Fin l) : B i = AdjoinRoot.root (X ^ l - C a) ^ (i : ℕ) := by
    simp [B, pb, Module.Basis.reindex_apply, AdjoinRoot.powerBasis_gen]
  have hsum : ∑ i : Fin l, (B.repr c i) • B i = c := B.sum_repr c
  have hτB (i : Fin l) : τ (B i) = (ζ ^ (i : ℕ)) • B i := by
    rw [hB, map_pow, hτroot, mul_pow, ← map_pow, Algebra.smul_def]
  have hτsum : τ c = ∑ i : Fin l,
      (B.repr c i * ζ ^ (i : ℕ)) • B i := by
    calc
      τ c = τ (∑ i : Fin l, (B.repr c i) • B i) := congrArg τ hsum.symm
      _ = ∑ i : Fin l, (B.repr c i * ζ ^ (i : ℕ)) • B i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, hτB, smul_smul]
  have hcoord (i : Fin l) :
      B.repr (τ c) i = ζ ^ (i : ℕ) * B.repr c i := by
    rw [hτsum, B.repr_sum_self]
    exact mul_comm _ _
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne l)] at hc
    exact hb ((algebraMap K (AdjoinRoot (X ^ l - C a))).injective (by simpa using hc.symm))
  let ξ := τ c / c
  have hξpow : ξ ^ l = 1 := by
    dsimp [ξ]
    rw [div_pow, ← map_pow, hc, τ.commutes]
    exact div_self ((map_ne_zero_iff
      (algebraMap K (AdjoinRoot (X ^ l - C a)))
      (algebraMap K (AdjoinRoot (X ^ l - C a))).injective).mpr hb)
  have hζL : IsPrimitiveRoot (algebraMap K (AdjoinRoot (X ^ l - C a)) ζ) l :=
    hζ.map_of_injective (algebraMap K (AdjoinRoot (X ^ l - C a))).injective
  obtain ⟨j, hj, hjξ⟩ := hζL.eq_pow_of_pow_eq_one hξpow
  have hτc : τ c = algebraMap K (AdjoinRoot (X ^ l - C a)) (ζ ^ j) * c := by
    rw [map_pow, hjξ]
    simpa [ξ] using (div_mul_cancel₀ (τ c) hc0).symm
  let jf : Fin l := ⟨j, hj⟩
  have hcoef (i : Fin l) (hij : i ≠ jf) : B.repr c i = 0 := by
    have heq := congrArg (fun z ↦ B.repr z i) hτc
    rw [hcoord] at heq
    have hrhs : B.repr
        (algebraMap K (AdjoinRoot (X ^ l - C a)) (ζ ^ j) * c) i =
        ζ ^ j * B.repr c i := by
      rw [← Algebra.smul_def, map_smul]
      rfl
    rw [hrhs] at heq
    have hpows : ζ ^ (i : ℕ) ≠ ζ ^ j := by
      intro h
      have hi_eq : (i : ℕ) = j := hζ.injOn_pow (Finset.mem_range.mpr i.isLt)
        (Finset.mem_range.mpr hj) h
      exact hij (Fin.ext hi_eq)
    have hzero : (ζ ^ (i : ℕ) - ζ ^ j) * B.repr c i = 0 := by
      rw [sub_mul, heq, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hpows)
  let z : K := B.repr c jf
  have hcform : c = algebraMap K (AdjoinRoot (X ^ l - C a)) z *
      AdjoinRoot.root (X ^ l - C a) ^ j := by
    rw [← hsum, Finset.sum_eq_single jf]
    · dsimp [z, jf]
      rw [Algebra.smul_def, hB]
      simp only [AdjoinRoot.algebraMap_eq]
    · intro i _ hne
      simp [hcoef i hne]
    · intro hnot
      exact (hnot (Finset.mem_univ jf)).elim
  refine ⟨j, hj, z, ?_⟩
  apply (algebraMap K (AdjoinRoot (X ^ l - C a))).injective
  rw [← hc, hcform, mul_pow, ← pow_mul, Nat.mul_comm j l, pow_mul,
    root_X_pow_sub_C_pow]
  simp [AdjoinRoot.algebraMap_eq, map_mul, map_pow, mul_comm]

/-- Transfer the original rational-prime support hypothesis through a prime of a number-field
extension.  This is the only place where prime ideals are converted back to rational primes. -/
private theorem support_transfer_at_liesOver
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {𝔭 : Ideal (𝓞 K)} [𝔭.IsPrime]
    {𝔓 : Ideal (𝓞 E)} [𝔓.IsPrime] [𝔓.LiesOver 𝔭]
    {x y n : ℕ}
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1))
    (h𝔭ne : 𝔭 ≠ ⊥) (hn : 1 ≤ n)
    (hxmem : ((x ^ n - 1 : ℕ) : 𝓞 E) ∈ 𝔓) :
    ((y ^ n - 1 : ℕ) : 𝓞 E) ∈ 𝔓 := by
  have hxmemK : ((x ^ n - 1 : ℕ) : 𝓞 K) ∈ 𝔭 := by
    rw [Ideal.LiesOver.over (P := 𝔓) (p := 𝔭), Ideal.under, Ideal.mem_comap]
    simpa using hxmem
  have hunderPrime : (𝔭.under ℤ).IsPrime := Ideal.IsPrime.under ℤ 𝔭
  have hunderNe : 𝔭.under ℤ ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot ℤ h𝔭ne
  obtain ⟨p, hp, hpunder⟩ :
      ∃ p : ℕ, p.Prime ∧ 𝔭.under ℤ = Ideal.span {(p : ℤ)} := by
    rcases Ideal.isPrime_int_iff.mp hunderPrime with hbot | h
    · exact (hunderNe hbot).elim
    · exact h
  have hxmemZ : ((x ^ n - 1 : ℕ) : ℤ) ∈ 𝔭.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap]
    simpa using hxmemK
  have hpdiv : p ∣ x ^ n - 1 := by
    rw [hpunder, Ideal.mem_span_singleton] at hxmemZ
    exact Int.natCast_dvd_natCast.mp hxmemZ
  have hydiv : p ∣ y ^ n - 1 := (hsupport n hn p hp).mp hpdiv
  have hymemZ : ((y ^ n - 1 : ℕ) : ℤ) ∈ 𝔭.under ℤ := by
    rw [hpunder, Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast.mpr hydiv
  have hymemK : ((y ^ n - 1 : ℕ) : 𝓞 K) ∈ 𝔭 := by
    rw [Ideal.under, Ideal.mem_comap] at hymemZ
    simpa using hymemZ
  have : ((y ^ n - 1 : ℕ) : 𝓞 K) ∈ 𝔓.under (𝓞 K) := by
    rw [← Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)]
    exact hymemK
  rw [Ideal.under, Ideal.mem_comap] at this
  simpa using this

/-- Chebotarev contradiction at the heart of the support argument.  The automorphism `σ` fixes
an `l`-th root of `x` and multiplies an `l`-th root of `y` by a primitive `l`-th root of unity.
Chebotarev supplies a conjugate arithmetic Frobenius.  Reduction modulo its prime then transfers
`x^n = 1` to `y^n = 1`, forcing the primitive root of unity to reduce to `1` at a prime not above
`l`. -/
private theorem kummer_chebotarev_contradiction
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    {l x y : ℕ} (hl : l.Prime) (hx : 1 ≤ x) (hy : 1 ≤ y)
    {ζ : K} (hζ : IsPrimitiveRoot ζ l)
    {α β : E} (hαpow : α ^ l = (x : E)) (hβpow : β ^ l = (y : E))
    (σ : E ≃ₐ[K] E) (hσα : σ α = α)
    (hσβ : σ β = algebraMap K E ζ * β)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1)) : False := by
  let : NeZero l := ⟨hl.ne_zero⟩
  let S : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ Chebotarev.UnramifiedIn K E 𝔭 ∧
    Chebotarev.frobeniusClass K E 𝔭 = ConjClasses.mk σ}
  have hS : S.Infinite := Chebotarev.infinite_setOf_frobenius_class
    (K := K) (L := E) (ConjClasses.mk σ)
  let bad : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
    ((l * x * y : ℕ) : 𝓞 K) ∈ 𝔭}
  have hprod : l * x * y ≠ 0 :=
    mul_ne_zero (mul_ne_zero hl.ne_zero (by omega)) (by omega)
  have hbad : bad.Finite := Chebotarev.finite_primes_natCast_mem K (l * x * y) hprod
  rcases (hS.sdiff hbad).nonempty with ⟨𝔭, h𝔭⟩
  have h𝔭S : 𝔭 ∈ S := h𝔭.1
  have h𝔭bad : 𝔭 ∉ bad := h𝔭.2
  change 𝔭.IsPrime ∧ Chebotarev.UnramifiedIn K E 𝔭 ∧
    Chebotarev.frobeniusClass K E 𝔭 = ConjClasses.mk σ at h𝔭S
  rcases h𝔭S with ⟨h𝔭prime, hunr, hclass⟩
  let : 𝔭.IsPrime := h𝔭prime
  have h𝔭ne : 𝔭 ≠ ⊥ := Chebotarev.UnramifiedIn.ne_bot K E hunr
  have hprodnot : ((l * x * y : ℕ) : 𝓞 K) ∉ 𝔭 := by
    intro h
    exact h𝔭bad ⟨h𝔭prime, h𝔭ne, h⟩
  have hl𝔭 : (l : 𝓞 K) ∉ 𝔭 := by
    intro h
    apply hprodnot
    simpa [Nat.cast_mul, mul_assoc] using 𝔭.mul_mem_right (x * y : 𝓞 K) h
  have hx𝔭 : (x : 𝓞 K) ∉ 𝔭 := by
    intro h
    apply hprodnot
    have := 𝔭.mul_mem_left (l : 𝓞 K) (𝔭.mul_mem_right (y : 𝓞 K) h)
    simpa [Nat.cast_mul, mul_assoc] using this
  have hy𝔭 : (y : 𝓞 K) ∉ 𝔭 := by
    intro h
    apply hprodnot
    have := 𝔭.mul_mem_left (l * x : 𝓞 K) h
    simpa [Nat.cast_mul, mul_assoc] using this
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, h𝔓ne⟩ :=
    Chebotarev.exists_prime_liesOver K E 𝔭 h𝔭ne
  let : 𝔓.IsPrime := h𝔓prime
  let : 𝔓.LiesOver 𝔭 := h𝔓lo
  let : 𝔓.IsMaximal := h𝔓prime.isMaximal h𝔓ne
  let : Finite (𝓞 E ⧸ 𝔓) :=
    Chebotarev.UnramifiedIn.finite_quotient K E hunr 𝔓 h𝔓lo
  let ρ : E ≃ₐ[K] E := arithFrobAt (𝓞 K) Gal(E/K) 𝔓
  have hρfrob : IsArithFrobAt (𝓞 K) ρ 𝔓 :=
    IsArithFrobAt.arithFrobAt (𝓞 K) Gal(E/K) 𝔓
  have hρclass : Chebotarev.frobeniusClass K E 𝔭 = ConjClasses.mk ρ :=
    Chebotarev.frobeniusClass_eq_mk_of_isArithFrobAt K E 𝔭 hunr ρ 𝔓 hρfrob h𝔓lo
  have hconj : IsConj σ ρ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hclass, hρclass]
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have hρeq : ρ = g * σ * g⁻¹ := hg.symm
  let α' : E := g α
  let β' : E := g β
  have hρα : ρ α' = α' := by
    rw [hρeq]
    simp [α', hσα]
  have hρβ : ρ β' = algebraMap K E ζ * β' := by
    rw [hρeq]
    simp [β', hσβ]
  have hα'pow : α' ^ l = (x : E) := by
    dsimp [α']
    rw [← map_pow, hαpow]
    simp
  have hβ'pow : β' ^ l = (y : E) := by
    dsimp [β']
    rw [← map_pow, hβpow]
    simp
  have hαint : IsIntegral ℤ α' :=
    IsIntegral.of_pow hl.pos (hα'pow ▸ isIntegral_natCast x)
  have hβint : IsIntegral ℤ β' :=
    IsIntegral.of_pow hl.pos (hβ'pow ▸ isIntegral_natCast y)
  let aI : 𝓞 E := ⟨α', hαint⟩
  let bI : 𝓞 E := ⟨β', hβint⟩
  have hl𝔓 : (l : 𝓞 E) ∉ 𝔓 := by
    intro h
    apply hl𝔭
    have : (l : 𝓞 K) ∈ 𝔓.under (𝓞 K) := by
      rw [Ideal.under, Ideal.mem_comap]
      simpa using h
    rwa [← Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)] at this
  have hx𝔓 : (x : 𝓞 E) ∉ 𝔓 := by
    intro h
    apply hx𝔭
    have : (x : 𝓞 K) ∈ 𝔓.under (𝓞 K) := by
      rw [Ideal.under, Ideal.mem_comap]
      simpa using h
    rwa [← Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)] at this
  have hy𝔓 : (y : 𝓞 E) ∉ 𝔓 := by
    intro h
    apply hy𝔭
    have : (y : 𝓞 K) ∈ 𝔓.under (𝓞 K) := by
      rw [Ideal.under, Ideal.mem_comap]
      simpa using h
    rwa [← Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)] at this
  let q := Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))
  have hqnorm : q = Ideal.absNorm 𝔭 := by
    dsimp [q]
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)]
  have hq0 : q ≠ 0 := by
    rw [hqnorm, Ne, Ideal.absNorm_eq_zero_iff]
    exact h𝔭ne
  have hq1 : q ≠ 1 := by
    rw [hqnorm, Ne, Ideal.absNorm_eq_one_iff]
    exact h𝔭prime.ne_top
  have hqgt : 1 < q := by omega
  have hζE : IsPrimitiveRoot (algebraMap K E ζ) l :=
    hζ.map_of_injective (algebraMap K E).injective
  let zI : 𝓞 E := hζE.toInteger
  have hzactI := hρfrob.apply_of_pow_eq_one
    hζE.toInteger_isPrimitiveRoot.pow_eq_one hl𝔓
  have hzact := congrArg (algebraMap (𝓞 E) E) hzactI
  have hzpow : algebraMap K E ζ ^ q = algebraMap K E ζ := by
    change ρ (algebraMap K E ζ) = algebraMap K E ζ ^ q at hzact
    rw [ρ.commutes] at hzact
    exact hzact.symm
  have hmod : q ≡ 1 [MOD l] := by
    have hpows : algebraMap K E ζ ^ q = algebraMap K E ζ ^ 1 := by simpa using hzpow
    have hm : q ≡ 1 [MOD orderOf (algebraMap K E ζ)] :=
      (hζE.isOfFinOrder hl.ne_zero).pow_eq_pow_iff_modEq.mp hpows
    simpa [hζE.eq_orderOf] using hm
  have hldvd : l ∣ q - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hmod.symm
  let n := (q - 1) / l
  have hln : l * n = q - 1 := Nat.mul_div_cancel' hldvd
  have hn : 1 ≤ n := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hn0
    rw [hn0, mul_zero] at hln
    omega
  let Q := 𝓞 E ⧸ 𝔓
  let : Field Q := Ideal.Quotient.field 𝔓
  let abar : Q := Ideal.Quotient.mk 𝔓 aI
  let bbar : Q := Ideal.Quotient.mk 𝔓 bI
  let zbar : Q := Ideal.Quotient.mk 𝔓 zI
  have haIpow : aI ^ l = (x : 𝓞 E) := by
    ext
    exact hα'pow
  have hbIpow : bI ^ l = (y : 𝓞 E) := by
    ext
    exact hβ'pow
  have habarne : abar ≠ 0 := by
    intro h
    have haImem : aI ∈ 𝔓 := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact hx𝔓 (haIpow ▸ Ideal.pow_mem_of_mem 𝔓 haImem l hl.pos)
  have hbbarne : bbar ≠ 0 := by
    intro h
    have hbImem : bI ∈ 𝔓 := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact hy𝔓 (hbIpow ▸ Ideal.pow_mem_of_mem 𝔓 hbImem l hl.pos)
  have hρaI : (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 E) ρ) aI = aI := by
    ext
    exact hρα
  have hρbI : (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 E) ρ) bI = zI * bI := by
    ext
    exact hρβ
  have habarpowq : abar ^ q = abar := by
    have h := hρfrob.mk_apply aI
    rw [hρaI] at h
    exact h.symm
  have hbbarpowq : bbar ^ q = zbar * bbar := by
    have h := hρfrob.mk_apply bI
    rw [hρbI, map_mul] at h
    exact h.symm
  have habarpred : abar ^ (q - 1) = 1 := by
    apply mul_right_cancel₀ habarne
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), habarpowq]
  have hxbar : ((x : 𝓞 E) : Q) ^ n = 1 := by
    rw [← haIpow, map_pow, ← pow_mul, hln, habarpred]
  have hxmem : ((x ^ n - 1 : ℕ) : 𝓞 E) ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [Nat.cast_sub (one_le_pow₀ hx), map_sub, map_pow] using sub_eq_zero.mpr hxbar
  have hymem : ((y ^ n - 1 : ℕ) : 𝓞 E) ∈ 𝔓 :=
    support_transfer_at_liesOver hsupport h𝔭ne hn hxmem
  have hybar : ((y : 𝓞 E) : Q) ^ n = 1 := by
    have hzero : (((y ^ n - 1 : ℕ) : 𝓞 E) : Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hymem
    simpa [Nat.cast_sub (one_le_pow₀ hy), map_sub, map_pow, sub_eq_zero] using hzero
  have hbbarpred : bbar ^ (q - 1) = 1 := by
    calc
      bbar ^ (q - 1) = (bbar ^ l) ^ n := by rw [← hln, pow_mul]
      _ = (((y : 𝓞 E) : Q)) ^ n := by rw [← map_pow, hbIpow]
      _ = 1 := hybar
  have hbbarpowq' : bbar ^ q = bbar := by
    rw [show q = (q - 1) + 1 by omega, pow_succ, hbbarpred, one_mul]
  have hzbar : zbar = 1 := by
    apply mul_right_cancel₀ hbbarne
    rw [one_mul, ← hbbarpowq, hbbarpowq']
  have hzmem : zI - 1 ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    change zbar - 1 = 0
    rw [hzbar, sub_self]
  have hzdiv : zI - 1 ∣ (l : 𝓞 E) :=
    sub_one_dvd_natCast_of_pow_eq_one hζE.toInteger_isPrimitiveRoot.pow_eq_one
      (hζE.toInteger_isPrimitiveRoot.ne_one hl.one_lt)
  exact hl𝔓 (𝔓.mem_of_dvd hzdiv hzmem)

/-- For every prime `l`, the one-sided support hypothesis puts `y` in the subgroup generated by
`x` and `l`-th powers in the cyclotomic field `ℚ(ζ_l)`. -/
private theorem support_kummer_relation
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1))
    (l : ℕ) (hl : l.Prime) :
    let K := CyclotomicField l ℚ
    ∃ j < l, ∃ z : K, (y : K) = (x : K) ^ j * z ^ l := by
  let : NeZero l := ⟨hl.ne_zero⟩
  let K := CyclotomicField l ℚ
  let : IsCyclotomicExtension {l} ℚ K :=
    CyclotomicField.isCyclotomicExtension l ℚ
  let ζ : K := IsCyclotomicExtension.zeta l ℚ K
  have hζ : IsPrimitiveRoot ζ l := IsCyclotomicExtension.zeta_spec l ℚ K
  have hroots : (primitiveRoots l K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots hl.pos).mpr hζ⟩
  let a : K := x
  let b : K := y
  by_cases ha : ∃ u : K, u ^ l = a
  · obtain ⟨u, hu⟩ := ha
    by_cases hb : ∃ v : K, v ^ l = b
    · obtain ⟨v, hv⟩ := hb
      exact ⟨0, hl.pos, v, by simp [b, hv]⟩
    · have hirrb : Irreducible (X ^ l - C b) :=
        (X_pow_sub_C_irreducible_iff_of_prime hl).mpr fun v hv ↦ hb ⟨v, hv⟩
      let : Fact (Irreducible (X ^ l - C b)) := ⟨hirrb⟩
      let E := AdjoinRoot (X ^ l - C b)
      let : FiniteDimensional K E :=
        (AdjoinRoot.powerBasis hirrb.ne_zero).finite
      let : NumberField E := NumberField.of_module_finite K E
      let : IsSplittingField K E (X ^ l - C b) :=
        isSplittingField_AdjoinRoot_X_pow_sub_C hroots hirrb
      let : IsGalois K E :=
        isGalois_of_isSplittingField_X_pow_sub_C hroots hirrb E
      let η : rootsOfUnity l K := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
      let σ : E ≃ₐ[K] E := autAdjoinRootXPowSubC l b η
      have hαpow : (algebraMap K E u) ^ l = (x : E) := by
        calc
          (algebraMap K E u) ^ l = algebraMap K E (u ^ l) := by rw [map_pow]
          _ = algebraMap K E a := by rw [hu]
          _ = algebraMap K E (x : K) := rfl
          _ = (x : E) := map_natCast (algebraMap K E) x
      have hβpow : (AdjoinRoot.root (X ^ l - C b) : E) ^ l = (y : E) := by
        calc
          (AdjoinRoot.root (X ^ l - C b) : E) ^ l =
              AdjoinRoot.of (X ^ l - C b) b := root_X_pow_sub_C_pow l b
          _ = algebraMap K E b := by rw [AdjoinRoot.algebraMap_eq]
          _ = algebraMap K E (y : K) := rfl
          _ = (y : E) := map_natCast (algebraMap K E) y
      have hσα : σ (algebraMap K E u) = algebraMap K E u := σ.commutes u
      have hσβ : σ (AdjoinRoot.root (X ^ l - C b)) =
          algebraMap K E ζ * AdjoinRoot.root (X ^ l - C b) := by
        change σ (AdjoinRoot.root (X ^ l - C b)) =
          AdjoinRoot.of (X ^ l - C b) ζ * AdjoinRoot.root (X ^ l - C b)
        simpa [σ, η, Algebra.smul_def] using autAdjoinRootXPowSubC_root b η
      exact (kummer_chebotarev_contradiction hl hx hy hζ hαpow hβpow σ hσα hσβ
        hsupport).elim
  · have hirra : Irreducible (X ^ l - C a) :=
      (X_pow_sub_C_irreducible_iff_of_prime hl).mpr fun u hu ↦ ha ⟨u, hu⟩
    let : Fact (Irreducible (X ^ l - C a)) := ⟨hirra⟩
    let A := AdjoinRoot (X ^ l - C a)
    let : FiniteDimensional K A :=
      (AdjoinRoot.powerBasis hirra.ne_zero).finite
    let : NumberField A := NumberField.of_module_finite K A
    let : IsSplittingField K A (X ^ l - C a) :=
      isSplittingField_AdjoinRoot_X_pow_sub_C hroots hirra
    let : IsGalois K A :=
      isGalois_of_isSplittingField_X_pow_sub_C hroots hirra A
    by_cases hbA : ∃ c : A, c ^ l = algebraMap K A b
    · obtain ⟨c, hc⟩ := hbA
      exact kummer_relation_of_root hζ (by
        exact_mod_cast (show y ≠ 0 by omega)) hirra c hc
    · have hirrbA : Irreducible
          (X ^ l - C (algebraMap K A b)) :=
        (X_pow_sub_C_irreducible_iff_of_prime hl).mpr fun c hc ↦ hbA ⟨c, hc⟩
      let : Fact (Irreducible (X ^ l - C (algebraMap K A b))) := ⟨hirrbA⟩
      let E := AdjoinRoot (X ^ l - C (algebraMap K A b))
      let : FiniteDimensional A E :=
        (AdjoinRoot.powerBasis hirrbA.ne_zero).finite
      let : NumberField E := NumberField.of_module_finite A E
      let : IsScalarTower K A E := inferInstance
      have hirrb : Irreducible (X ^ l - C b) :=
        (X_pow_sub_C_irreducible_iff_of_prime hl).mpr fun v hv ↦ hbA ⟨algebraMap K A v, by
          rw [← map_pow, hv]
        ⟩
      have hab : a ≠ b := by
        intro hab
        apply hbA
        refine ⟨AdjoinRoot.root (X ^ l - C a), ?_⟩
        rw [root_X_pow_sub_C_pow, ← hab, AdjoinRoot.algebraMap_eq]
      have hpoly : X ^ l - C a ≠ X ^ l - C b := by
        intro h
        apply hab
        exact C_injective (sub_right_inj.mp h)
      have hcop : IsCoprime (X ^ l - C a) (X ^ l - C b) := by
        rcases hirra.isCoprime_or_dvd (X ^ l - C b) with h | h
        · exact h
        · exact (hpoly (Polynomial.eq_of_monic_of_associated
            (monic_X_pow_sub_C a hl.ne_zero) (monic_X_pow_sub_C b hl.ne_zero)
            (hirra.associated_of_dvd hirrb h))).elim
      let : IsSplittingField A E
          ((X ^ l - C b).map (algebraMap K A)) := by
        simpa [map_sub, map_pow] using
          (isSplittingField_AdjoinRoot_X_pow_sub_C
            (show (primitiveRoots l A).Nonempty from
              ⟨algebraMap K A ζ, (mem_primitiveRoots hl.pos).mpr
                (hζ.map_of_injective (algebraMap K A).injective)⟩)
            hirrbA)
      let : IsSplittingField K E ((X ^ l - C a) * (X ^ l - C b)) :=
        Polynomial.IsSplittingField.mul (K := A) E (X ^ l - C a) (X ^ l - C b)
          hirra.ne_zero hirrb.ne_zero
      have hsepA : (X ^ l - C a).Separable :=
        separable_X_pow_sub_C_of_irreducible hroots a hirra
      have hsepB : (X ^ l - C b).Separable :=
        separable_X_pow_sub_C_of_irreducible hroots b hirrb
      let : IsGalois K E := IsGalois.of_separable_splitting_field
        (hsepA.mul hsepB hcop)
      let ηA : rootsOfUnity l A := rootsOfUnity.mkOfPowEq (algebraMap K A ζ)
        (by rw [← map_pow, hζ.pow_eq_one, map_one])
      let σA : E ≃ₐ[A] E := autAdjoinRootXPowSubC l (algebraMap K A b) ηA
      let σ : E ≃ₐ[K] E := σA.restrictScalars K
      let αE : E := algebraMap A E (AdjoinRoot.root (X ^ l - C a))
      let βE : E := AdjoinRoot.root (X ^ l - C (algebraMap K A b))
      have hαpow : αE ^ l = (x : E) := by
        calc
          αE ^ l = algebraMap A E
              ((AdjoinRoot.root (X ^ l - C a) : A) ^ l) := by
                dsimp [αE]
                rw [map_pow]
          _ = algebraMap A E (algebraMap K A a) := by
                rw [root_X_pow_sub_C_pow]
                rfl
          _ = algebraMap K E a := by
                rw [IsScalarTower.algebraMap_apply K A E]
          _ = algebraMap K E (x : K) := rfl
          _ = (x : E) := map_natCast (algebraMap K E) x
      have hβpow : βE ^ l = (y : E) := by
        calc
          βE ^ l = AdjoinRoot.of (X ^ l - C (algebraMap K A b))
              (algebraMap K A b) := by
                dsimp [βE]
                exact root_X_pow_sub_C_pow l (algebraMap K A b)
          _ = algebraMap A E (algebraMap K A b) := by
                rfl
          _ = algebraMap K E b := by
                rw [IsScalarTower.algebraMap_apply K A E]
          _ = algebraMap K E (y : K) := rfl
          _ = (y : E) := map_natCast (algebraMap K E) y
      have hσα : σ αE = αE := by
        exact σA.commutes (AdjoinRoot.root (X ^ l - C a))
      have hσβ : σ βE = algebraMap K E ζ * βE := by
        have hσβA : σA βE = algebraMap A E (algebraMap K A ζ) * βE := by
          dsimp [βE, σA]
          change (autAdjoinRootXPowSubC l (algebraMap K A b) ηA)
              (AdjoinRoot.root (X ^ l - C (algebraMap K A b))) =
            AdjoinRoot.of (X ^ l - C (algebraMap K A b)) (algebraMap K A ζ) *
              AdjoinRoot.root (X ^ l - C (algebraMap K A b))
          simpa [ηA, Algebra.smul_def] using
            autAdjoinRootXPowSubC_root (algebraMap K A b) ηA
        calc
          σ βE = σA βE := rfl
          _ = algebraMap A E (algebraMap K A ζ) * βE := hσβA
          _ = algebraMap K E ζ * βE := by
                rw [IsScalarTower.algebraMap_apply K A E]
      exact (kummer_chebotarev_contradiction hl hx hy hζ hαpow hβpow σ hσα hσβ
        hsupport).elim

/-- Taking the rational norm of the cyclotomic Kummer relation gives one congruence,
with a coefficient independent of the rational prime whose valuation is used. -/
private theorem support_valuation_modeq
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1))
    (l : ℕ) (hl : l.Prime) :
    ∃ j < l, ∀ r : ℕ, r.Prime →
      (padicValNat r y : ℤ) ≡ (j : ℤ) * padicValNat r x [ZMOD l] := by
  let : NeZero l := ⟨hl.ne_zero⟩
  let K := CyclotomicField l ℚ
  let : IsCyclotomicExtension {l} ℚ K :=
    CyclotomicField.isCyclotomicExtension l ℚ
  obtain ⟨j, hj, z, hzrel⟩ := support_kummer_relation hx hy hsupport l hl
  have hrel : algebraMap ℚ K (y : ℚ) =
      (algebraMap ℚ K (x : ℚ)) ^ j * z ^ l := by
    simpa only [map_natCast] using hzrel
  have hz : z ≠ 0 := by
    intro hz
    have hy0 : (y : K) = 0 := by simpa [hz, hl.ne_zero] using hzrel
    exact (Nat.cast_ne_zero.mpr (by omega : y ≠ 0)) hy0
  have hdim : Module.finrank ℚ K = l - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank l K, Nat.totient_prime hl]
  have hnorm : (y : ℚ) ^ (l - 1) =
      ((x : ℚ) ^ (l - 1)) ^ j * (Algebra.norm ℚ z) ^ l := by
    have hn := congrArg (Algebra.norm ℚ) hrel
    simpa only [map_mul, map_pow, Algebra.norm_algebraMap, hdim] using hn
  have hnormz : Algebra.norm ℚ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  refine ⟨j, hj, ?_⟩
  intro r hr
  let : Fact r.Prime := ⟨hr⟩
  have hv := congrArg (padicValRat r) hnorm
  have hval : ((l - 1 : ℕ) : ℤ) * padicValNat r y =
      ((l - 1 : ℕ) : ℤ) * ((j : ℤ) * padicValNat r x) +
        (l : ℤ) * padicValRat r (Algebra.norm ℚ z) := by
    rw [padicValRat.mul
      (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : x ≠ 0))))
      (pow_ne_zero _ hnormz)] at hv
    simp only [padicValRat.pow, padicValRat.of_nat] at hv
    linear_combination hv
  have hmodD : ((l - 1 : ℕ) : ℤ) * padicValNat r y ≡
      ((l - 1 : ℕ) : ℤ) * ((j : ℤ) * padicValNat r x) [ZMOD l] := by
    rw [Int.modEq_iff_dvd]
    use -padicValRat r (Algebra.norm ℚ z)
    linear_combination -hval
  have hD : ((l - 1 : ℕ) : ℤ) ≡ -1 [ZMOD l] := by
    rw [Int.modEq_iff_dvd]
    rw [Int.natCast_sub (by omega : 1 ≤ l)]
    use -1
    ring
  have hneg : (-1 : ℤ) * padicValNat r y ≡
      (-1 : ℤ) * ((j : ℤ) * padicValNat r x) [ZMOD l] :=
    (hD.mul Int.ModEq.rfl).symm.trans (hmodD.trans (hD.mul Int.ModEq.rfl))
  simpa using hneg.neg

/-- Every two-by-two minor of the rational-prime valuation vectors of `x` and `y`
vanishes.  A prime larger than the absolute value of a chosen minor detects this. -/
private theorem valuation_minor_eq_zero
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1))
    (r s : ℕ) (hr : r.Prime) (hs : s.Prime) :
    (padicValNat r x : ℤ) * padicValNat s y -
      (padicValNat s x : ℤ) * padicValNat r y = 0 := by
  let D : ℤ := (padicValNat r x : ℤ) * padicValNat s y -
    (padicValNat s x : ℤ) * padicValNat r y
  obtain ⟨l, hlD, hl⟩ := Nat.exists_infinite_primes (D.natAbs + 1)
  obtain ⟨j, -, hj⟩ := support_valuation_modeq hx hy hsupport l hl
  have hjr := hj r hr
  have hjs := hj s hs
  have hmul1 : (padicValNat r x : ℤ) * padicValNat s y ≡
      (padicValNat r x : ℤ) * ((j : ℤ) * padicValNat s x) [ZMOD l] :=
    Int.ModEq.rfl.mul hjs
  have hmul2 : (padicValNat s x : ℤ) * padicValNat r y ≡
      (padicValNat s x : ℤ) * ((j : ℤ) * padicValNat r x) [ZMOD l] :=
    Int.ModEq.rfl.mul hjr
  have hD0 : D ≡ 0 [ZMOD l] := by
    dsimp [D]
    convert hmul1.sub hmul2 using 1
    all_goals ring
  have hldiv : (l : ℤ) ∣ D := by
    have := Int.modEq_iff_dvd.mp hD0
    simpa using this
  have hDltNat : D.natAbs < l := by omega
  have hDlt : |D| < (l : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hDltNat
  exact Int.eq_zero_of_abs_lt_dvd hldiv hDlt

/-- The prime-power cyclotomic value of an integer greater than one has a prime
divisor different from the indexing prime. -/
private theorem exists_other_prime_dvd_prime_power_geom_sum
    {g q k : ℕ} (hg : 1 < g) (hq : q.Prime) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧
      p ∣ ∑ i ∈ Finset.range q, (g ^ (q ^ (k - 1))) ^ i := by
  let u := g ^ (q ^ (k - 1))
  let C := ∑ i ∈ Finset.range q, u ^ i
  have hu : 1 < u := by
    exact one_lt_pow₀ hg (pow_ne_zero _ hq.ne_zero)
  have hCgt : q < C := by
    calc
      q = ∑ _i ∈ Finset.range q, 1 := by simp
      _ < ∑ i ∈ Finset.range q, u ^ i := by
        apply Finset.sum_lt_sum
        · intro i _
          exact one_le_pow₀ hu.le
        · exact ⟨1, Finset.mem_range.mpr hq.one_lt, by simpa using hu⟩
      _ = C := rfl
  have hCne : C ≠ 0 := by omega
  have hgeom : C * (u - 1) = u ^ q - 1 := by
    have hadd : C * (u - 1) + 1 = u ^ q := by
      simpa [C, Nat.sub_add_cancel hu.le] using geom_sum_mul_add (u - 1) q
    omega
  by_cases hqC : q ∣ C
  · let : Fact q.Prime := ⟨hq⟩
    have hCzero : (C : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff C q).2 hqC
    have hgeomZ := congrArg (Nat.castRingHom (ZMod q)) hgeom
    have huZ : (u : ZMod q) = 1 := by
      simp only [map_mul] at hgeomZ
      change (C : ZMod q) * ((u - 1 : ℕ) : ZMod q) =
        ((u ^ q - 1 : ℕ) : ZMod q) at hgeomZ
      rw [Nat.cast_sub hu.le, Nat.cast_sub (one_le_pow₀ hu.le)] at hgeomZ
      have hupow : ((u ^ q : ℕ) : ZMod q) = (u : ZMod q) ^ q :=
        map_pow (Nat.castRingHom (ZMod q)) u q
      rw [hCzero, zero_mul, hupow, ZMod.pow_card] at hgeomZ
      norm_num at hgeomZ
      exact sub_eq_zero.mp hgeomZ.symm
    have hqusub : q ∣ u - 1 := by
      apply (ZMod.natCast_eq_zero_iff (u - 1) q).mp
      rw [Nat.cast_sub hu.le, huZ]
      norm_num
    have hqnu : ¬q ∣ u := by
      intro hqu
      have huzero : (u : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff u q).2 hqu
      rw [huzero] at huZ
      exact zero_ne_one huZ
    have hqSqC : ¬q ^ 2 ∣ C := by
      by_cases hq2 : q = 2
      · subst q
        have hCeq : C = u + 1 := by simp [C]
        obtain ⟨v, huv⟩ : ∃ v : ℕ, u = v ^ 2 := by
          refine ⟨g ^ (2 ^ (k - 2)), ?_⟩
          dsimp [u]
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, pow_succ, pow_mul]
        intro h4
        have hCfour : (C : ZMod 4) = 0 :=
          (ZMod.natCast_eq_zero_iff C 4).2 h4
        rw [hCeq, huv] at hCfour
        push_cast at hCfour
        have hnosq : ∀ a : ZMod 4, a ^ 2 + 1 ≠ 0 := by decide
        exact hnosq (v : ZMod 4) hCfour
      · have hodd : Odd q := hq.odd_of_ne_two hq2
        have hprodval : padicValNat q C + padicValNat q (u - 1) =
            padicValNat q (u ^ q - 1) := by
          rw [← padicValNat.mul hCne (by omega : u - 1 ≠ 0), hgeom]
        have hlte : padicValNat q (u ^ q - 1) =
            padicValNat q (u - 1) + padicValNat q q :=
          by simpa using
            (padicValNat.pow_sub_pow hodd hu hqusub hqnu hq.ne_zero)
        have hvalC : padicValNat q C = 1 := by
          rw [padicValNat_self] at hlte
          omega
        intro hqpowC
        have htwo : 2 ≤ padicValNat q C :=
          (padicValNat_dvd_iff_le hCne).mp hqpowC
        omega
    have hdivgt : 1 < C / q := by
      rw [Nat.lt_div_iff_mul_lt' hqC]
      simpa using hCgt
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (by omega : C / q ≠ 1)
    have hpC : p ∣ C := hpdiv.trans (Nat.div_dvd_of_dvd hqC)
    have hpq : p ≠ q := by
      intro hpq
      subst p
      apply hqSqC
      rw [pow_two, ← Nat.dvd_div_iff_mul_dvd hqC]
      exact hpdiv
    exact ⟨p, hp, hpq, by simpa [C, u] using hpC⟩
  · have hCone : C ≠ 1 :=
      ne_of_gt (lt_trans Nat.one_lt_two (hq.two_le.trans_lt hCgt))
    obtain ⟨p, hp, hpC⟩ := Nat.exists_prime_and_dvd hCone
    have hpq : p ≠ q := by
      intro hpq
      exact hqC (hpq ▸ hpC)
    exact ⟨p, hp, hpq, by simpa [C, u] using hpC⟩

/-- For every prime power `q^k`, with `k ≥ 2`, reduction of `g > 1` has exact
multiplicative order `q^k` modulo some rational prime. -/
private theorem exists_prime_orderOf_eq_prime_power
    {g q k : ℕ} (hg : 1 < g) (hq : q.Prime) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ ¬p ∣ g ∧
      orderOf (g : ZMod p) = q ^ k := by
  obtain ⟨p, hp, hpq, hpC⟩ :=
    exists_other_prime_dvd_prime_power_geom_sum hg hq hk
  let : Fact p.Prime := ⟨hp⟩
  have hpqpow : ¬p ∣ q ^ k := by
    exact (hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq).2 hpq)))
  let : NeZero ((q ^ k : ℕ) : ZMod p) := NeZero.of_not_dvd (ZMod p) hpqpow
  have hzero :
      (↑(∑ i ∈ Finset.range q, (g ^ (q ^ (k - 1))) ^ i) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hpC
  have hroot : (cyclotomic (q ^ k) (ZMod p)).IsRoot (g : ZMod p) := by
    rw [show k = (k - 1) + 1 by omega,
      cyclotomic_prime_pow_eq_geom_sum hq]
    rw [IsRoot.def, eval_finsetSum]
    simp only [eval_pow, eval_X]
    push_cast at hzero
    exact hzero
  have hprim : IsPrimitiveRoot (g : ZMod p) (q ^ k) :=
    isRoot_cyclotomic_iff.mp hroot
  have hcop : g.Coprime p :=
    coprime_of_root_cyclotomic (pow_pos hq.pos k) hroot
  have hpnotg : ¬p ∣ g := hp.coprime_iff_not_dvd.mp hcop.symm
  exact ⟨p, hp, hpq, hpnotg, hprim.eq_orderOf.symm⟩

/-- When both integers exceed one, the vanishing valuation minors give a
positive integral power relation. -/
private theorem exists_positive_power_relation
    {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1)) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ x ^ B = y ^ A := by
  obtain ⟨r, hr, hrx⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hx.ne'
  obtain ⟨s, hs, hsy⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hy.ne'
  let A := padicValNat r x
  let B := padicValNat r y
  let : Fact r.Prime := ⟨hr⟩
  have hA : 0 < A := one_le_padicValNat_of_dvd (by omega : x ≠ 0) hrx
  have hsyval : 0 < padicValNat s y := by
    let : Fact s.Prime := ⟨hs⟩
    exact one_le_padicValNat_of_dvd (by omega : y ≠ 0) hsy
  have hminorRS := valuation_minor_eq_zero hx.le hy.le hsupport r s hr hs
  have hminorNat : padicValNat r x * padicValNat s y =
      padicValNat s x * padicValNat r y := by
    exact_mod_cast sub_eq_zero.mp hminorRS
  have hB : 0 < B := by
    by_contra hB0
    have hBzero : padicValNat r y = 0 := by omega
    rw [hBzero, mul_zero] at hminorNat
    have hprodpos : 0 < padicValNat r x * padicValNat s y :=
      Nat.mul_pos (by simpa [A] using hA) hsyval
    omega
  refine ⟨A, B, hA, hB, Nat.eq_of_factorization_eq
    (pow_ne_zero _ (by omega : x ≠ 0))
    (pow_ne_zero _ (by omega : y ≠ 0)) ?_⟩
  intro p
  by_cases hp : p.Prime
  · have hminor := valuation_minor_eq_zero hx.le hy.le hsupport r p hr hp
    have hminorP : padicValNat r x * padicValNat p y =
        padicValNat p x * padicValNat r y := by
      exact_mod_cast sub_eq_zero.mp hminor
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_def _ hp]
    simpa [A, B, mul_comm, mul_left_comm, mul_assoc] using hminorP.symm
  · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_prime, hp]

/-- Equality of supports for all positive exponents makes the two nonzero
residue classes have the same multiplicative order. -/
private theorem orderOf_zmod_eq_of_support
    {x y p : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1))
    (hp : p.Prime) (hpx : ¬p ∣ x) (hpy : ¬p ∣ y) :
    orderOf (x : ZMod p) = orderOf (y : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hx0 : (x : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hpx
  have hy0 : (y : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hpy
  have hxfin : IsOfFinOrder (x : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one hx0⟩
  have hyfin : IsOfFinOrder (y : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one hy0⟩
  have transfer (n : ℕ) (hn : 1 ≤ n)
      (hxn : (x : ZMod p) ^ n = 1) : (y : ZMod p) ^ n = 1 := by
    have hpxn : p ∣ x ^ n - 1 := by
      apply (ZMod.natCast_eq_zero_iff (x ^ n - 1) p).mp
      rw [Nat.cast_sub (one_le_pow₀ hx)]
      push_cast
      rw [hxn, sub_self]
    have hpyn := (hsupport n hn p hp).mp hpxn
    have hzero : ((y ^ n - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hpyn
    rw [Nat.cast_sub (one_le_pow₀ hy)] at hzero
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  have transfer' (n : ℕ) (hn : 1 ≤ n)
      (hyn : (y : ZMod p) ^ n = 1) : (x : ZMod p) ^ n = 1 := by
    have hpyn : p ∣ y ^ n - 1 := by
      apply (ZMod.natCast_eq_zero_iff (y ^ n - 1) p).mp
      rw [Nat.cast_sub (one_le_pow₀ hy)]
      push_cast
      rw [hyn, sub_self]
    have hpxn := (hsupport n hn p hp).mpr hpyn
    have hzero : ((x ^ n - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hpxn
    rw [Nat.cast_sub (one_le_pow₀ hx)] at hzero
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one
      (transfer' (orderOf (y : ZMod p)) hyfin.orderOf_pos
        (pow_orderOf_eq_one (y : ZMod p)))
  · exact orderOf_dvd_of_pow_eq_one
      (transfer (orderOf (x : ZMod p)) hxfin.orderOf_pos
        (pow_orderOf_eq_one (x : ZMod p)))

/-- If positive powers of `x` and `y` agree, equality of the prime supports forces the
two exponents to agree.  At each prime `q`, choose an auxiliary prime modulo which `x`
has order a sufficiently large power of `q`; the common-support hypothesis makes the
order of `y` the same.  Taking orders in `x ^ B = y ^ A` then reads off the truncated
`q`-adic valuations of `A` and `B`. -/
private theorem exponents_eq_of_power_relation
    {x y A B : ℕ} (hx : 1 < x) (hy : 1 < y) (hA : 0 < A) (hB : 0 < B)
    (hpower : x ^ B = y ^ A)
    (hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
      p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1)) :
    A = B := by
  apply Nat.eq_of_factorization_eq hA.ne' hB.ne'
  intro q
  by_cases hq : q.Prime
  · let k := max (A.factorization q) (B.factorization q) + 2
    have hk : 2 ≤ k := by simp [k]
    obtain ⟨p, hp, hpq, hpx, hordx⟩ :=
      exists_prime_orderOf_eq_prime_power hx hq hk
    have hpy : ¬p ∣ y := by
      intro hpdy
      apply hpx
      apply hp.dvd_of_dvd_pow
      rw [hpower]
      exact dvd_pow hpdy hA.ne'
    have hordxy := orderOf_zmod_eq_of_support hx.le hy.le hsupport hp hpx hpy
    have hpowZ : (x : ZMod p) ^ B = (y : ZMod p) ^ A := by
      simpa only [Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod p)) hpower
    have hquot : q ^ k / (q ^ k).gcd B = q ^ k / (q ^ k).gcd A := by
      have horders := congrArg orderOf hpowZ
      rw [orderOf_pow' _ hB.ne', orderOf_pow' _ hA.ne', ← hordxy, hordx] at horders
      exact horders
    have hqpow : 0 < q ^ k := pow_pos hq.pos k
    have hgcdB : 0 < (q ^ k).gcd B := Nat.gcd_pos_of_pos_left B hqpow
    have hquotpos : 0 < q ^ k / (q ^ k).gcd B :=
      Nat.div_pos (Nat.gcd_le_left B hqpow) hgcdB
    have hgcd : (q ^ k).gcd B = (q ^ k).gcd A := by
      apply Nat.mul_left_cancel hquotpos
      calc
        (q ^ k / (q ^ k).gcd B) * (q ^ k).gcd B = q ^ k :=
          Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        _ = (q ^ k / (q ^ k).gcd A) * (q ^ k).gcd A :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        _ = (q ^ k / (q ^ k).gcd B) * (q ^ k).gcd A := by rw [hquot]
    have hfac := congrArg (fun n : ℕ => n.factorization q) hgcd
    have htrunc : min k (B.factorization q) = min k (A.factorization q) := by
      simpa only [Nat.factorization_gcd (pow_ne_zero _ hq.ne_zero) hB.ne',
        Nat.factorization_gcd (pow_ne_zero _ hq.ne_zero) hA.ne',
        Finsupp.inf_apply, Nat.factorization_pow_self hq] using hfac
    have hBk : B.factorization q ≤ k := by
      have := le_max_right (A.factorization q) (B.factorization q)
      dsimp [k]
      omega
    have hAk : A.factorization q ≤ k := by
      have := le_max_left (A.factorization q) (B.factorization q)
      dsimp [k]
      omega
    simpa [Nat.min_eq_right hBk, Nat.min_eq_right hAk] using htrunc.symm
  · simp [Nat.factorization_eq_zero_of_not_prime, hq]

/-- Erdős Problem 1214.  If the prime supports of `x ^ n - 1` and `y ^ n - 1`
coincide for every positive `n`, then `x = y`. -/
theorem erdos_1214 :
    ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
      (∀ n : ℕ, n ≥ 1 →
        {p : ℕ | p.Prime ∧ p ∣ x ^ n - 1} =
          {p : ℕ | p.Prime ∧ p ∣ y ^ n - 1}) →
      x = y := by
  refine Iff.mp ?_ trivial
  constructor
  · intro _ x y hx hy hsets
    have hsupport : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ,
        p.Prime → (p ∣ x ^ m - 1 ↔ p ∣ y ^ m - 1) := by
      intro m hm p hp
      have hmem := Set.ext_iff.mp (hsets m hm) p
      simpa only [Set.mem_ofPred_eq, hp, true_and] using hmem
    by_cases hxone : x = 1
    · subst x
      have hyone : y = 1 := by
        by_contra hyne
        have hylt : 1 < y := by omega
        obtain ⟨p, hpy, hp⟩ := Nat.exists_infinite_primes (y + 1)
        have hpdiv : p ∣ y - 1 := by
          simpa using (hsupport 1 (by omega) p hp).mp (by simp)
        have hple : p ≤ y - 1 := Nat.le_of_dvd (by omega) hpdiv
        omega
      exact hyone.symm
    by_cases hyone : y = 1
    · subst y
      have hxone' : x = 1 := by
        by_contra hxne
        have hxlt : 1 < x := by omega
        obtain ⟨p, hpx, hp⟩ := Nat.exists_infinite_primes (x + 1)
        have hpdiv : p ∣ x - 1 := by
          simpa using (hsupport 1 (by omega) p hp).mpr (by simp)
        have hple : p ≤ x - 1 := Nat.le_of_dvd (by omega) hpdiv
        omega
      exact hxone'
    have hxlt : 1 < x := by omega
    have hylt : 1 < y := by omega
    obtain ⟨A, B, hA, hB, hpower⟩ :=
      exists_positive_power_relation hxlt hylt hsupport
    have hAB := exponents_eq_of_power_relation hxlt hylt hA hB hpower hsupport
    rw [hAB] at hpower
    exact Nat.pow_left_injective hB.ne' hpower
  · intro _
    trivial

end

end

#print axioms erdos_1214
-- 'Erdos1214.erdos_1214' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1214
