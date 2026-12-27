import Mathlib

namespace Erdos438

/-
# Erdős Problem 438

How large can $A\subseteq \{1,\ldots,N\}$ be if $A+A$ contains no square numbers?

The maximum is $(\frac{11}{32} + o(1))N$, by Khalfalah, Lodha and Szemerédi, the lower bound coming
from Massias's construction: `erdos_438` shows that the maximal size divided by $N$ tends to
$\frac{11}{32}$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos438.lean`), with Codex and GPT-5.6
Sol as formal authors; the 20 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_438` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos438/Basic.lean` -/

/-!
# Erdős Problem 438: finite extremal definitions

This file gives the exact finite formulation of the square-sum-free problem.
In particular, the two summands are allowed to be equal, as they are in the
sumset `A + A`.
-/

/-- A finite set of natural numbers is square-sum-free when the sum of every
ordered pair of its elements (including a repeated element) is not a square. -/
def SquareSumFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ IsSquare (a + b)

/-- The predicate that `A` is one of the sets considered at cutoff `N`. -/
def admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ SquareSumFree A

/-- All square-sum-free subsets of `{1, ..., N}`. -/
noncomputable def candidateSets (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 N).powerset.filter SquareSumFree

/-- The largest cardinality of a square-sum-free subset of `{1, ..., N}`. -/
noncomputable def extremalSize (N : ℕ) : ℕ :=
  (candidateSets N).sup Finset.card

@[simp] theorem squareSumFree_empty : SquareSumFree ∅ := by
  simp [SquareSumFree]

@[simp] theorem admissible_empty (N : ℕ) : admissible N ∅ := by
  simp [admissible]

@[simp] theorem mem_candidateSets_iff {N : ℕ} {A : Finset ℕ} :
    A ∈ candidateSets N ↔ admissible N A := by
  classical
  simp [candidateSets, admissible]

theorem candidateSets_nonempty (N : ℕ) : (candidateSets N).Nonempty := by
  exact ⟨∅, mem_candidateSets_iff.mpr (admissible_empty N)⟩

/-- Every admissible set is bounded by the finite extremal value. -/
theorem card_le_extremalSize {N : ℕ} {A : Finset ℕ} (hA : admissible N A) :
    A.card ≤ extremalSize N := by
  exact Finset.le_sup (f := Finset.card) (mem_candidateSets_iff.mpr hA)

/-- The supremum defining `extremalSize` is attained by an admissible set. -/
theorem exists_extremizer (N : ℕ) :
    ∃ A : Finset ℕ, admissible N A ∧ A.card = extremalSize N := by
  obtain ⟨A, hA, hmax⟩ :=
    Finset.exists_mem_eq_sup (candidateSets N) (candidateSets_nonempty N) Finset.card
  exact ⟨A, mem_candidateSets_iff.mp hA, hmax.symm⟩

/-! ### Upstream module `ErdosProblems/Erdos438/Massias.lean` -/

section
/-
Copyright 2026.
Released under Apache 2.0 license.
-/

/-!
# The Massias construction for Erdős Problem 438

This file verifies, in the kernel, the eleven residue classes modulo `32`
found by Massias.  It also proves exact two-sided block estimates for their
count in `{1, ..., N}`, and hence their limiting density `11 / 32`.
-/

open _root_.Filter
open scoped _root_.Topology

/-- The eleven residue classes modulo `32` in Massias's construction. -/
def massiasResidues : Finset (ZMod 32) :=
  {1, 5, 9, 13, 14, 17, 21, 25, 26, 29, 30}

/-- Natural representatives of `massiasResidues`, all in `[0, 32)`. -/
def massiasNatResidues : Finset ℕ :=
  {1, 5, 9, 13, 14, 17, 21, 25, 26, 29, 30}

theorem massiasNatResidues_card : massiasNatResidues.card = 11 := by
  decide +kernel

/-- No sum of two Massias residues is a square modulo `32`.

This is a finite certificate, checked by the Lean kernel rather than by native
code generation.
-/
theorem massiasResidues_sum_not_square :
    ∀ a ∈ massiasResidues, ∀ b ∈ massiasResidues, ¬ IsSquare (a + b) := by
  decide +kernel

private lemma massiasNatResidues_bounds {r : ℕ} (hr : r ∈ massiasNatResidues) :
    1 ≤ r ∧ r < 32 := by
  simp [massiasNatResidues] at hr
  omega

private lemma mem_massiasNatResidues_iff_zmod {r : ℕ} (hr : r < 32) :
    r ∈ massiasNatResidues ↔ (r : ZMod 32) ∈ massiasResidues := by
  interval_cases r <;> decide +kernel

/-- If two natural numbers occupy Massias residue classes, their sum is not a
natural-number square. -/
theorem massias_nat_sum_not_square {a b : ℕ}
    (ha : a % 32 ∈ massiasNatResidues)
    (hb : b % 32 ∈ massiasNatResidues) :
    ¬ IsSquare (a + b) := by
  intro hs
  have ha_lt : a % 32 < 32 := Nat.mod_lt _ (by omega)
  have hb_lt : b % 32 < 32 := Nat.mod_lt _ (by omega)
  have haZ : (a : ZMod 32) ∈ massiasResidues := by
    rw [← ZMod.natCast_mod a 32]
    exact (mem_massiasNatResidues_iff_zmod ha_lt).mp ha
  have hbZ : (b : ZMod 32) ∈ massiasResidues := by
    rw [← ZMod.natCast_mod b 32]
    exact (mem_massiasNatResidues_iff_zmod hb_lt).mp hb
  rcases hs with ⟨z, hz⟩
  apply massiasResidues_sum_not_square (a : ZMod 32) haZ (b : ZMod 32) hbZ
  refine ⟨(z : ZMod 32), ?_⟩
  simpa using congrArg (fun n : ℕ => (n : ZMod 32)) hz

/-- The truncation of the periodic Massias construction to `{1, ..., N}`. -/
def massiasSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => n % 32 ∈ massiasNatResidues

@[simp] theorem mem_massiasSet {N n : ℕ} :
    n ∈ massiasSet N ↔ 1 ≤ n ∧ n ≤ N ∧ n % 32 ∈ massiasNatResidues := by
  simp [massiasSet, and_assoc]

theorem massiasSet_subset_Icc (N : ℕ) : massiasSet N ⊆ Finset.Icc 1 N := by
  intro n hn
  exact Finset.mem_Icc.mpr ⟨(mem_massiasSet.mp hn).1, (mem_massiasSet.mp hn).2.1⟩

theorem massiasSet_squareSumFree (N : ℕ) : SquareSumFree (massiasSet N) := by
  intro a ha b hb
  exact massias_nat_sum_not_square (mem_massiasSet.mp ha).2.2 (mem_massiasSet.mp hb).2.2

theorem massiasSet_admissible (N : ℕ) : admissible N (massiasSet N) :=
  ⟨massiasSet_subset_Icc N, massiasSet_squareSumFree N⟩

private def massiasBlocks (q : ℕ) : Finset ℕ :=
  ((Finset.range q).product massiasNatResidues).image fun kr => 32 * kr.1 + kr.2

private lemma massiasBlocks_card (q : ℕ) : (massiasBlocks q).card = 11 * q := by
  rw [massiasBlocks, Finset.card_image_iff.mpr]
  · simp [massiasNatResidues_card, mul_comm]
  · rintro ⟨k, r⟩ hkr ⟨l, s⟩ hls heq
    have hkr' := Finset.mem_product.mp
      (show (k, r) ∈ (Finset.range q).product massiasNatResidues from hkr)
    have hls' := Finset.mem_product.mp
      (show (l, s) ∈ (Finset.range q).product massiasNatResidues from hls)
    have hr := massiasNatResidues_bounds hkr'.2
    have hs := massiasNatResidues_bounds hls'.2
    change 32 * k + r = 32 * l + s at heq
    apply Prod.ext
    · omega
    · omega

private lemma massiasBlocks_mono (N : ℕ) :
    massiasBlocks (N / 32) ⊆ massiasSet N := by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨⟨k, r⟩, hkr, rfl⟩
  have hkr' := Finset.mem_product.mp hkr
  rw [Finset.mem_range] at hkr'
  have hr := massiasNatResidues_bounds hkr'.2
  have hdiv := Nat.div_mul_le_self N 32
  apply mem_massiasSet.mpr
  constructor
  · omega
  constructor
  · omega
  · have hmod : (32 * k + r) % 32 = r := by omega
    simpa [hmod] using hkr'.2

/-- Every complete block of length `32` contributes all eleven Massias
residues. -/
theorem massiasSet_card_lower (N : ℕ) :
    11 * (N / 32) ≤ (massiasSet N).card := by
  rw [← massiasBlocks_card (N / 32)]
  exact Finset.card_le_card (massiasBlocks_mono N)

private lemma massiasSet_subset_blocks (N : ℕ) :
    massiasSet N ⊆ massiasBlocks (N / 32 + 1) := by
  intro n hn
  have hn' := mem_massiasSet.mp hn
  let k := n / 32
  let r := n % 32
  have hr_lt : r < 32 := Nat.mod_lt _ (by omega)
  have hr : r ∈ massiasNatResidues := hn'.2.2
  have hk : k < N / 32 + 1 := by
    dsimp [k]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn'.2.1)
  rw [massiasBlocks, Finset.mem_image]
  refine ⟨(k, r), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, hr⟩
  · dsimp [k, r]
    omega

/-- At most eleven further terms occur after the last complete block. -/
theorem massiasSet_card_upper (N : ℕ) :
    (massiasSet N).card ≤ 11 * (N / 32 + 1) := by
  calc
    (massiasSet N).card ≤ (massiasBlocks (N / 32 + 1)).card :=
      Finset.card_le_card (massiasSet_subset_blocks N)
    _ = 11 * (N / 32 + 1) := massiasBlocks_card _

private lemma tendsto_natDiv_div (d : ℕ) (_hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop
      (𝓝 ((d : ℝ)⁻¹)) := by
  have h := tendsto_nat_floor_mul_div_atTop
    (R := ℝ) (a := (d : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg d))
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [show (d : ℝ)⁻¹ * (N : ℝ) = (N : ℝ) / (d : ℝ) by
    simp [div_eq_mul_inv, mul_comm]]
  rw [Nat.floor_div_eq_div]

/-- The Massias construction has asymptotic density exactly `11 / 32`. -/
theorem tendsto_massiasSet_density :
    Tendsto (fun N : ℕ => ((massiasSet N).card : ℝ) / (N : ℝ)) atTop
      (𝓝 ((11 : ℝ) / 32)) := by
  have hdiv := tendsto_natDiv_div 32 (by omega)
  have hlower :
      Tendsto (fun N : ℕ => ((11 * (N / 32) : ℕ) : ℝ) / (N : ℝ)) atTop
        (𝓝 ((11 : ℝ) / 32)) := by
    have hconst : Tendsto (fun _ : ℕ => (11 : ℝ)) atTop (𝓝 11) :=
      tendsto_const_nhds
    have h := hconst.mul hdiv
    simpa [div_eq_mul_inv, mul_assoc] using h
  have herror :
      Tendsto (fun N : ℕ => (11 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hupper :
      Tendsto (fun N : ℕ => ((11 * (N / 32 + 1) : ℕ) : ℝ) / (N : ℝ)) atTop
        (𝓝 ((11 : ℝ) / 32)) := by
    have h := hlower.add herror
    convert h using 1
    · funext N
      push_cast
      ring
    · norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_atTop.2 ⟨1, fun _ h => h⟩] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (by exact_mod_cast massiasSet_card_lower N) hNpos.le
  · filter_upwards [eventually_atTop.2 ⟨1, fun _ h => h⟩] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_le_div_of_nonneg_right (by exact_mod_cast massiasSet_card_upper N) hNpos.le

end

/-! ### Upstream module `ErdosProblems/Erdos438/Limit.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026.
Released under Apache 2.0 license.
-/

/-!
# Erdős Problem 438: the final limiting argument

This file contains the order-theoretic bookkeeping which turns a convergent
family of explicit examples and the quantitative eventual upper bound into the
limit of the finite extremal function.
-/

open _root_.Filter

/-- A squeeze lemma tailored to the form in which the two substantive halves
of the proof are used.  The lower comparison tends to `c`, while the upper
estimate is allowed to be stated with an arbitrary positive additive error. -/
theorem tendsto_of_lower_comparison_of_eventually_le_add
    {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (nhds c))
    (hgf : ∀ᶠ n in atTop, g n ≤ f n)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ c + ε) :
    Tendsto f atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hg) (ε / 2) hhalf
  obtain ⟨N₂, hN₂⟩ := (eventually_atTop.1 hgf)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hupper (ε / 2) hhalf)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right N₁ (max N₂ N₃)) hn)
  have hn₃ : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right N₁ (max N₂ N₃)) hn)
  have hclose := hN₁ n hn₁
  have hlower : c - ε / 2 < g n := by
    rw [Real.dist_eq] at hclose
    have := (abs_lt.mp hclose).1
    linarith
  have hgf' : g n ≤ f n := hN₂ n hn₂
  have hupper' : f n ≤ c + ε / 2 := hN₃ n hn₃
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- An eventual estimate for every admissible set applies in particular to the
extremizer which realizes `extremalSize`. -/
theorem eventually_extremalSize_div_le_of_eventually_all
    {C : ℝ}
    (hupper : ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, admissible N A →
      (A.card : ℝ) / (N : ℝ) ≤ C) :
    ∀ᶠ N : ℕ in atTop, (extremalSize N : ℝ) / (N : ℝ) ≤ C := by
  filter_upwards [hupper] with N hN
  obtain ⟨A, hA, hcard⟩ := exists_extremizer N
  rw [← hcard]
  exact hN A hA

/-- Abstract final assembly: any family of admissible examples whose density
tends to `c`, together with the eventual `c + ε` upper estimate for all
admissible sets, determines the limit of the extremal density. -/
theorem tendsto_extremalSize_div_of_construction_and_upper
    {construction : ℕ → Finset ℕ} {c : ℝ}
    (hconstruction : ∀ N, admissible N (construction N))
    (hlower : Tendsto
      (fun N : ℕ ↦ ((construction N).card : ℝ) / (N : ℝ)) atTop (nhds c))
    (hupper : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, admissible N A →
        (A.card : ℝ) / (N : ℝ) ≤ c + ε) :
    Tendsto (fun N : ℕ ↦ (extremalSize N : ℝ) / (N : ℝ)) atTop (nhds c) := by
  apply tendsto_of_lower_comparison_of_eventually_le_add hlower
  · filter_upwards with N
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_extremalSize (hconstruction N)) (Nat.cast_nonneg N)
  · intro ε hε
    exact eventually_extremalSize_div_le_of_eventually_all (hupper ε hε)

/-- The concrete final squeeze for Problem 438, parameterized only by the KLS
eventual upper bound proved in `Upper.lean`.  The lower side is the explicit
Massias construction and the extremal maximum is attained by
`exists_extremizer`. -/
theorem tendsto_extremalSize_density_of_eventually_upper
    (hupper : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, admissible N A →
        (A.card : ℝ) / (N : ℝ) ≤ (11 : ℝ) / 32 + ε) :
    Tendsto (fun N : ℕ ↦ (extremalSize N : ℝ) / (N : ℝ)) atTop
      (nhds ((11 : ℝ) / 32)) := by
  exact tendsto_extremalSize_div_of_construction_and_upper
    massiasSet_admissible tendsto_massiasSet_density hupper

end

/-! ### Upstream module `ErdosProblems/Erdos438/Energy.lean` -/

/-!
# Residue-density energy for Erdős Problem 438

This file contains the finite, exact part of the Khalfalah--Lodha--Szemerédi
energy increment argument.  A density profile modulo `q` is represented by a
function `Fin q → ℝ`.  Refining each residue class into `r` classes is
represented without any choice of representatives by a function
`Fin q → Fin r → ℝ`.  This nested representation makes all mean and variance
identities definitionally independent of endpoint conventions.
-/

namespace Energy

noncomputable section

/-- The normalized mean of a real-valued function on `Fin q`. -/
def mean {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  (∑ j, x j) / q

/-- The normalized second moment (energy) of a density profile. -/
def energy {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  mean fun j => (x j) ^ 2

/-- Every entry of a density profile lies in the unit interval. -/
def IsDensity {q : ℕ} (x : Fin q → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ 1

/-- The coarse profile is obtained by averaging each block of refinements. -/
def Refines {q r : ℕ} (coarse : Fin q → ℝ) (fine : Fin q → Fin r → ℝ) : Prop :=
  ∀ j, coarse j = mean (fine j)

/-- The second moment after refining every coarse residue into `r` residues. -/
def refinedEnergy {q r : ℕ} (fine : Fin q → Fin r → ℝ) : ℝ :=
  mean fun j => mean fun k => (fine j k) ^ 2

/-- The variance contributed by the refinements of one parent residue. -/
def parentVariance {q r : ℕ} (coarse : Fin q → ℝ)
    (fine : Fin q → Fin r → ℝ) (j : Fin q) : ℝ :=
  mean fun k => (fine j k - coarse j) ^ 2

theorem mean_nonneg {q : ℕ} (_hq : 0 < q) {x : Fin q → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ mean x := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg fun j _ => hx j) (Nat.cast_nonneg q)

theorem mean_le_mean {q : ℕ} (hq : 0 < q) {x y : Fin q → ℝ}
    (hxy : ∀ j, x j ≤ y j) : mean x ≤ mean y := by
  unfold mean
  gcongr with j
  exact hxy j

@[simp] theorem mean_const {q : ℕ} (hq : 0 < q) (c : ℝ) :
    mean (fun _ : Fin q => c) = c := by
  simp [mean, hq.ne']

theorem mean_sub {q : ℕ} (x y : Fin q → ℝ) :
    mean (fun j => x j - y j) = mean x - mean y := by
  simp only [mean, Finset.sum_sub_distrib]
  ring

theorem mean_add {q : ℕ} (x y : Fin q → ℝ) :
    mean (fun j => x j + y j) = mean x + mean y := by
  simp only [mean, Finset.sum_add_distrib]
  ring

theorem mean_smul {q : ℕ} (c : ℝ) (x : Fin q → ℝ) :
    mean (fun j => c * x j) = c * mean x := by
  simp only [mean, ← Finset.mul_sum]
  ring

/-- The elementary identity `E[X²] - E[X]² = E[(X-E[X])²]`. -/
theorem mean_sq_sub_sq_eq_variance {r : ℕ} (hr : 0 < r)
    (x : Fin r → ℝ) (c : ℝ) (hmean : mean x = c) :
    mean (fun k => (x k) ^ 2) - c ^ 2 =
      mean (fun k => (x k - c) ^ 2) := by
  rw [show (fun k => (x k - c) ^ 2) =
      (fun k => (x k) ^ 2 - (2 * c) * x k + c ^ 2) by
        funext k
        ring]
  rw [mean_add, mean_sub, mean_smul, mean_const hr, hmean]
  ring

/-- Exact refinement/variance identity, equation (4.9) in the write-up. -/
theorem refinedEnergy_sub_energy_eq_mean_variance
    {q r : ℕ} (_hq : 0 < q) (hr : 0 < r)
    {coarse : Fin q → ℝ} {fine : Fin q → Fin r → ℝ}
    (href : Refines coarse fine) :
    refinedEnergy fine - energy coarse =
      mean (fun j => parentVariance coarse fine j) := by
  have hpoint : ∀ j, mean (fun k => (fine j k) ^ 2) - (coarse j) ^ 2 =
      parentVariance coarse fine j := by
    intro j
    exact mean_sq_sub_sq_eq_variance hr (fine j) (coarse j) (href j).symm
  unfold refinedEnergy energy
  rw [← mean_sub]
  apply congrArg mean
  funext j
  exact hpoint j

theorem parentVariance_nonneg {q r : ℕ} (hr : 0 < r)
    (coarse : Fin q → ℝ) (fine : Fin q → Fin r → ℝ) (j : Fin q) :
    0 ≤ parentVariance coarse fine j := by
  apply mean_nonneg hr
  intro k
  positivity

/-- A density has second moment at most its first moment. -/
theorem energy_le_mean {q : ℕ} (hq : 0 < q) {x : Fin q → ℝ}
    (hx : IsDensity x) : energy x ≤ mean x := by
  apply mean_le_mean hq
  intro j
  nlinarith [(hx j).1, (hx j).2]

/-- A finite form of Cauchy--Schwarz: the second moment dominates the square
of the first moment. -/
theorem sq_mean_le_energy {q : ℕ} (hq : 0 < q) (x : Fin q → ℝ) :
    (mean x) ^ 2 ≤ energy x := by
  unfold energy
  rw [← sub_nonneg, mean_sq_sub_sq_eq_variance hq x (mean x) rfl]
  apply mean_nonneg hq
  intro j
  positivity

/-- Exact energy envelope used to pigeonhole a small increment. -/
theorem energy_bounds {q : ℕ} (hq : 0 < q) {x : Fin q → ℝ}
    (hx : IsDensity x) :
    (mean x) ^ 2 ≤ energy x ∧ energy x ≤ mean x :=
  ⟨sq_mean_le_energy hq x, energy_le_mean hq hx⟩

/-! ## Pigeonholing a small energy increment -/

/-! ## Quantitative bad-parent estimates -/

/-- If a positive proportion of children differ from their parent by at
least `δ/4`, that parent contributes variance at least `δ²/128`.  The
cardinality hypothesis is written over `ℝ`, avoiding any divisibility
assumption on `r`. -/
theorem parentVariance_ge_of_many_deviations
    {q r : ℕ} (hr : 0 < r) {coarse : Fin q → ℝ}
    {fine : Fin q → Fin r → ℝ} {j : Fin q} {δ : ℝ}
    (hδ : 0 ≤ δ) (S : Finset (Fin r))
    (hS : (r : ℝ) / 8 ≤ S.card)
    (hdev : ∀ k ∈ S, δ / 4 ≤ |fine j k - coarse j|) :
    δ ^ 2 / 128 ≤ parentVariance coarse fine j := by
  have hterm : ∀ k ∈ S, δ ^ 2 / 16 ≤ (fine j k - coarse j) ^ 2 := by
    intro k hk
    have hsquare : (δ / 4) ^ 2 ≤ |fine j k - coarse j| ^ 2 :=
      (sq_le_sq₀ (div_nonneg hδ (by norm_num)) (abs_nonneg _)).2 (hdev k hk)
    rw [sq_abs] at hsquare
    convert hsquare using 1
    ring
  have hsumS : (S.card : ℝ) * (δ ^ 2 / 16) ≤
      ∑ k ∈ S, (fine j k - coarse j) ^ 2 := by
    calc
      (S.card : ℝ) * (δ ^ 2 / 16) = ∑ _k ∈ S, δ ^ 2 / 16 := by simp
      _ ≤ ∑ k ∈ S, (fine j k - coarse j) ^ 2 :=
        Finset.sum_le_sum fun k hk => hterm k hk
  have hsumAll : (∑ k ∈ S, (fine j k - coarse j) ^ 2) ≤
      ∑ k, (fine j k - coarse j) ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun k _ _ => sq_nonneg (fine j k - coarse j))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  unfold parentVariance mean
  rw [le_div_iff₀ hrR]
  have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  calc
    δ ^ 2 / 128 * (r : ℝ) ≤
        (S.card : ℝ) * (δ ^ 2 / 16) := by nlinarith
    _ ≤ ∑ k ∈ S, (fine j k - coarse j) ^ 2 := hsumS
    _ ≤ ∑ k, (fine j k - coarse j) ^ 2 := hsumAll

/-- A set of parents each contributing variance at least `t` has total
cardinality bounded by the global mean variance. -/
theorem badParents_card_mul_le
    {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (B : Finset (Fin q))
    {t σ : ℝ} (hv : ∀ j, 0 ≤ v j)
    (hbad : ∀ j ∈ B, t ≤ v j) (hglobal : mean v ≤ σ) :
    (B.card : ℝ) * t ≤ (q : ℝ) * σ := by
  have hsumB : (B.card : ℝ) * t ≤ ∑ j ∈ B, v j := by
    calc
      (B.card : ℝ) * t = ∑ _j ∈ B, t := by simp
      _ ≤ ∑ j ∈ B, v j := Finset.sum_le_sum fun j hj => hbad j hj
  have hsumAll : (∑ j ∈ B, v j) ≤ ∑ j, v j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun j _ _ => hv j)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsumGlobal : (∑ j, v j) ≤ (q : ℝ) * σ := by
    unfold mean at hglobal
    rw [div_le_iff₀ hqR] at hglobal
    simpa [mul_comm] using hglobal
  exact hsumB.trans (hsumAll.trans hsumGlobal)

/-- The numerical specialization used in the proof: if the mean variance is
smaller than `δ³/8192`, fewer than `δ q / 2` parents can have variance at
least `δ²/128`. -/
theorem badParents_card_lt_half
    {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (B : Finset (Fin q))
    {δ σ : ℝ} (hδ : 0 < δ) (hv : ∀ j, 0 ≤ v j)
    (hbad : ∀ j ∈ B, δ ^ 2 / 128 ≤ v j)
    (hglobal : mean v ≤ σ) (hσ : σ < δ ^ 3 / 8192) :
    (B.card : ℝ) < δ * q / 2 := by
  have hcard := badParents_card_mul_le hq v B hv hbad hglobal
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  nlinarith [mul_pos hδsq hqR]

/-! ## Padded lengths and nested moduli -/

/-! ## Profiles arising from an actual finite set -/

/-- The canonical residue of a natural number, as an element of `Fin q`. -/
def residueIndex (q : ℕ) (hq : 0 < q) (a : ℕ) : Fin q :=
  ⟨a % q, Nat.mod_lt a hq⟩

/-- Number of elements of `A` in one residue class modulo `q`. -/
def residueClassCard (A : Finset ℕ) (q : ℕ) (hq : 0 < q) (j : Fin q) : ℕ :=
  (A.filter fun a => residueIndex q hq a = j).card

theorem sum_residueClassCard (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    ∑ j, residueClassCard A q hq j = A.card := by
  have hmap : (A : Set ℕ).MapsTo (residueIndex q hq)
      (Finset.univ : Finset (Fin q)) := by
    intro a ha
    exact Finset.mem_univ _
  symm
  simpa [residueClassCard] using Finset.card_eq_sum_card_fiberwise hmap

/-! ## Dense good support -/

/-- Delete a chosen set of bad parent residues from a density profile. -/
def discard (B : Finset (Fin q)) (x : Fin q → ℝ) (j : Fin q) : ℝ :=
  if j ∈ B then 0 else x j

/-- Good parents whose coarse density is at least `δ/2`. -/
def denseGoodSupport (B : Finset (Fin q)) (δ : ℝ)
    (x : Fin q → ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun j => j ∉ B ∧ δ / 2 ≤ x j

theorem mean_indicator {q : ℕ} (_hq : 0 < q) (D : Finset (Fin q)) :
    mean (fun j => if j ∈ D then (1 : ℝ) else 0) = D.card / q := by
  unfold mean
  simp

/-- Deleting `B` loses at most `|B|/q` of the normalized mass. -/
theorem mean_sub_discard_le_card
    {q : ℕ} (hq : 0 < q) {x : Fin q → ℝ} (hx : IsDensity x)
    (B : Finset (Fin q)) :
    mean x - mean (discard B x) ≤ B.card / q := by
  rw [← mean_sub]
  calc
    mean (fun j => x j - discard B x j) ≤
        mean (fun j => if j ∈ B then (1 : ℝ) else 0) := by
      apply mean_le_mean hq
      intro j
      by_cases hj : j ∈ B
      · simp [discard, hj, (hx j).2]
      · simp [discard, hj]
    _ = B.card / q := mean_indicator hq B

/-- Pointwise majorant used to turn mass on good residues into a lower bound
for the number of dense good residues. -/
theorem discard_le_denseGood_majorant
    {q : ℕ} {x : Fin q → ℝ} (hx : IsDensity x)
    (B : Finset (Fin q)) {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin q) :
    discard B x j ≤
      if j ∈ denseGoodSupport B δ x then 1 else δ / 2 := by
  classical
  by_cases hjB : j ∈ B
  · have hδhalf : 0 ≤ δ / 2 := div_nonneg hδ (by norm_num)
    simpa [discard, denseGoodSupport, hjB] using hδhalf
  · by_cases hjδ : δ / 2 ≤ x j
    · simp [discard, denseGoodSupport, hjB, hjδ, (hx j).2]
    · simp [discard, denseGoodSupport, hjB, hjδ, le_of_not_ge hjδ]

theorem mean_denseGood_majorant
    {q : ℕ} (hq : 0 < q) {x : Fin q → ℝ} (hx : IsDensity x)
    (B : Finset (Fin q)) {δ : ℝ} (hδ : 0 ≤ δ) :
    mean (discard B x) ≤
      mean (fun j => if j ∈ denseGoodSupport B δ x then 1 else δ / 2) := by
  exact mean_le_mean hq fun j => discard_le_denseGood_majorant hx B hδ j

theorem mean_two_level {q : ℕ} (hq : 0 < q) (D : Finset (Fin q)) (c : ℝ) :
    mean (fun j => if j ∈ D then (1 : ℝ) else c) =
      D.card / q + (1 - D.card / q) * c := by
  have hfun : (fun j : Fin q => if j ∈ D then (1 : ℝ) else c) =
      (fun j => c + (1 - c) * (if j ∈ D then (1 : ℝ) else 0)) := by
    funext j
    by_cases hj : j ∈ D <;> simp [hj]
  rw [hfun, mean_add, mean_smul, mean_const hq, mean_indicator hq]
  ring

/-- Abstract extraction of the support to which the LOS modular theorem is
applied.  It proves strictly more than `11q/32` dense good parents, but does
not invoke LOS itself. -/
theorem eleven_thirtytwo_lt_denseGoodSupport
    {q : ℕ} (hq : 0 < q) {x : Fin q → ℝ} (hx : IsDensity x)
    (B : Finset (Fin q)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmass : 11 / 32 + δ ≤ mean x)
    (hbad : (B.card : ℝ) < δ * q / 2) :
    (11 : ℝ) / 32 < ((denseGoodSupport B δ x).card : ℝ) / q := by
  let D := denseGoodSupport B δ x
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlost := mean_sub_discard_le_card hq hx B
  have hbad' : (B.card : ℝ) / q < δ / 2 := by
    rw [div_lt_iff₀ hqR]
    nlinarith
  have hgoodMass : 11 / 32 + δ / 2 < mean (discard B x) := by
    nlinarith
  have hupper := mean_denseGood_majorant hq hx B hδ.le
  rw [mean_two_level hq D (δ / 2)] at hupper
  change mean (discard B x) ≤
    (D.card : ℝ) / q + (1 - (D.card : ℝ) / q) * (δ / 2) at hupper
  by_contra! hD
  change (D.card : ℝ) / q ≤ (11 : ℝ) / 32 at hD
  have hcoef : 0 ≤ 1 - δ / 2 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hD hcoef
  have hmajor :
      (D.card : ℝ) / q + (1 - (D.card : ℝ) / q) * (δ / 2) ≤
        11 / 32 + 21 * δ / 64 := by
    nlinarith
  have hstrict : 11 / 32 + 21 * δ / 64 < 11 / 32 + δ / 2 := by
    nlinarith
  linarith

end

end Energy

/-! ### Upstream module `ErdosProblems/Erdos438/LOSCover.lean` -/

/-!
# Uniform relational covers

This file isolates the finite double-counting argument used in the
Lagarias--Odlyzko--Shearer modular reduction for Erdős problem 438.  We use
relations rather than `SimpleGraph`, since the square-sum graph genuinely has
loops.
-/

/-- The looped square-sum relation on `ZMod m`. -/
def SquareSumRel (m : ℕ) (x y : ZMod m) : Prop :=
  ∃ z : ZMod m, z ^ 2 = x + y

theorem squareSumRel_comm {m : ℕ} {x y : ZMod m} :
    SquareSumRel m x y ↔ SquareSumRel m y x := by
  simp only [SquareSumRel, add_comm]

/-- A homomorphism of (possibly looped) binary relations. -/
def RelHom {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop)
    (f : X → Y) : Prop :=
  ∀ {x y}, R x y → S (f x) (f y)

/-- An independent finite set for a possibly looped relation. -/
def RelIndependent {X : Type*} (R : X → X → Prop) (A : Finset X) : Prop :=
  ∀ {x}, x ∈ A → ∀ {y}, y ∈ A → ¬ R x y

/-- The categorical product of two binary relations. -/
def RelProd {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop) :
    X × Y → X × Y → Prop :=
  fun x y ↦ R x.1 y.1 ∧ S x.2 y.2

/-- The complete irreflexive relation on three vertices. -/
def K3Rel (i j : Fin 3) : Prop := i ≠ j

section FiniteCover

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V]

/-- The number of elements of the source sent to `v`. -/
def fiberCard (f : W → V) (v : V) : ℕ :=
  (Finset.univ.filter fun w : W ↦ f w = v).card

/-- Pull a subset of `U × V` back along `id × f`. -/
def coverPullback (f : W → V) (A : Finset (U × V)) : Finset (U × W) :=
  Finset.univ.filter fun p ↦ (p.1, f p.2) ∈ A

/-- Total preimage multiplicity of a vertex under a multiset of maps. -/
def coverMultiplicity (F : Multiset (W → V)) (v : V) : ℕ :=
  (F.map fun f ↦ fiberCard f v).sum

/-- A multiset of maps is `D`-uniform when every target vertex occurs exactly
`D` times, counting all preimages and all repetitions of maps. -/
def UniformCover (F : Multiset (W → V)) (D : ℕ) : Prop :=
  ∀ v, coverMultiplicity F v = D

/-- A multiset relational cover consists only of relation homomorphisms. -/
def IsRelCover (R : W → W → Prop) (S : V → V → Prop)
    (F : Multiset (W → V)) : Prop :=
  ∀ f ∈ F, RelHom R S f

omit [Fintype V] in
theorem coverPullback_independent (RU : U → U → Prop) (RV : V → V → Prop)
    (RW : W → W → Prop) (f : W → V) (A : Finset (U × V))
    (hf : RelHom RW RV f) (hA : RelIndependent (RelProd RU RV) A) :
    RelIndependent (RelProd RU RW) (coverPullback f A) := by
  intro x hx y hy hxy
  rw [coverPullback, Finset.mem_filter] at hx hy
  exact hA hx.2 hy.2 ⟨hxy.1, hf hxy.2⟩

theorem card_coverPullback_eq_sum_fibers (f : W → V) (A : Finset (U × V)) :
    (coverPullback f A).card =
      ∑ v : V, fiberCard f v *
        (Finset.univ.filter fun u : U ↦ (u, v) ∈ A).card := by
  classical
  calc
    (coverPullback f A).card =
        ∑ u : U, ∑ w : W, if (u, f w) ∈ A then 1 else 0 := by
      rw [coverPullback, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    _ = ∑ u : U, ∑ v : V,
        ∑ w ∈ (Finset.univ : Finset W) with f w = v,
          if (u, f w) ∈ A then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact (Finset.sum_fiberwise Finset.univ f
        (fun w ↦ if (u, f w) ∈ A then 1 else 0)).symm
    _ = ∑ v : V, fiberCard f v *
        (Finset.univ.filter fun u : U ↦ (u, v) ∈ A).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      calc
        (∑ u : U, ∑ w ∈ (Finset.univ : Finset W) with f w = v,
            if (u, f w) ∈ A then 1 else 0) =
            ∑ u : U, if (u, v) ∈ A then fiberCard f v else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : (u, v) ∈ A
          · rw [if_pos hu, fiberCard, Finset.card_eq_sum_ones]
            apply Finset.sum_congr rfl
            intro w hw
            simp only [Finset.mem_filter] at hw
            simp [hw.2, hu]
          · rw [if_neg hu]
            apply Finset.sum_eq_zero
            intro w hw
            simp only [Finset.mem_filter] at hw
            simp [hw.2, hu]
        _ = ∑ u ∈ (Finset.univ : Finset U) with (u, v) ∈ A,
            fiberCard f v := (Finset.sum_filter _ _).symm
        _ = fiberCard f v *
            (Finset.univ.filter fun u : U ↦ (u, v) ∈ A).card := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_comm _ _

/-- Exact double counting for a multiset cover. -/
theorem sum_card_coverPullback (F : Multiset (W → V)) (A : Finset (U × V)) :
    (F.map fun f ↦ (coverPullback f A).card).sum =
      ∑ v : V, coverMultiplicity F v *
        (Finset.univ.filter fun u : U ↦ (u, v) ∈ A).card := by
  classical
  induction F using Multiset.induction_on with
  | empty => simp [coverMultiplicity]
  | @cons f F ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, card_coverPullback_eq_sum_fibers]
      simp only [coverMultiplicity, Multiset.map_cons, Multiset.sum_cons]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      exact (Nat.add_mul _ _ _).symm

omit [Fintype V] in
/-- A `D`-uniform cover counts every subset exactly `D` times. -/
theorem sum_card_coverPullback_of_uniform [Finite V] {F : Multiset (W → V)} {D : ℕ}
    (hF : UniformCover F D) (A : Finset (U × V)) :
    (F.map fun f ↦ (coverPullback f A).card).sum = D * A.card := by
  let : Fintype V := Fintype.ofFinite V
  rw [sum_card_coverPullback]
  unfold UniformCover at hF
  simp_rw [hF]
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ v : V, (Finset.univ.filter fun u : U ↦ (u, v) ∈ A).card) =
        ∑ v : V, ∑ u : U, if (u, v) ∈ A then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p : U × V, if p ∈ A then 1 else 0 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ = A.card := by
      simp

/-- The total mass identity forced by a uniform cover. -/
theorem card_mul_of_uniform {F : Multiset (W → V)} {D : ℕ}
    (hF : UniformCover F D) :
    F.card * Fintype.card W = D * Fintype.card V := by
  classical
  have h := sum_card_coverPullback_of_uniform (U := Unit) (V := V) (W := W)
    hF (Finset.univ : Finset (Unit × V))
  simpa [coverPullback, mul_comm] using h

/-- The `K₃` specialization of the uniform-cover mass identity. -/
theorem three_mul_card_of_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {F : Multiset (Fin 3 → V)} {D : ℕ} (hF : UniformCover F D) :
    3 * F.card = D * Fintype.card V := by
  simpa [mul_comm] using card_mul_of_uniform hF

omit [Fintype V] in
/-- General fractional-cover transfer.  If every pullback along the cover has
at most `B` elements, then `D * |A| ≤ |F| * B`. -/
theorem uniform_cover_transfer [Finite V] {F : Multiset (W → V)} {D B : ℕ}
    (hF : UniformCover F D) (A : Finset (U × V))
    (hB : ∀ f ∈ F, (coverPullback f A).card ≤ B) :
    D * A.card ≤ F.card * B := by
  rw [← sum_card_coverPullback_of_uniform hF A]
  clear hF
  revert hB
  induction F using Multiset.induction_on with
  | empty => simp
  | @cons f F ih =>
      intro hB
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      rw [Nat.add_comm (F.card * B) B]
      exact Nat.add_le_add (hB f (by simp))
        (ih (fun g hg ↦ hB g (by simp [hg])))

omit [Fintype U] [Fintype V] [DecidableEq U] in
/-- Relation-aware form of `uniform_cover_transfer`: homomorphism pullbacks
are independent, so any uniform bound for independent pullbacks transfers. -/
theorem uniform_relCover_transfer [Finite U] [Finite V]
    (RU : U → U → Prop) (RV : V → V → Prop) (RW : W → W → Prop)
    {F : Multiset (W → V)} {D B : ℕ}
    (hUniform : UniformCover F D) (hCover : IsRelCover RW RV F)
    (hBound : ∀ B' : Finset (U × W), RelIndependent (RelProd RU RW) B' → B'.card ≤ B)
    (A : Finset (U × V)) (hA : RelIndependent (RelProd RU RV) A) :
    D * A.card ≤ F.card * B := by
  classical
  let : Fintype U := Fintype.ofFinite U
  apply uniform_cover_transfer hUniform A
  intro f hf
  exact hBound _ (coverPullback_independent RU RV RW f A (hCover f hf) hA)

end FiniteCover

/-- Under the Chinese remainder equivalence, the square-sum relation is the
categorical product of the corresponding relations. -/
theorem squareSumRel_chineseRemainder {m n : ℕ} (h : m.Coprime n) (x y : ZMod (m * n)) :
    SquareSumRel (m * n) x y ↔
      RelProd (SquareSumRel m) (SquareSumRel n)
        (ZMod.chineseRemainder h x) (ZMod.chineseRemainder h y) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨⟨(ZMod.chineseRemainder h z).1, ?_⟩,
      ⟨(ZMod.chineseRemainder h z).2, ?_⟩⟩
    · simpa using congrArg (fun w ↦ (ZMod.chineseRemainder h w).1) hz
    · simpa using congrArg (fun w ↦ (ZMod.chineseRemainder h w).2) hz
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let z := (ZMod.chineseRemainder h).symm (a, b)
    refine ⟨z, (ZMod.chineseRemainder h).injective ?_⟩
    apply Prod.ext
    · simpa [z] using ha
    · simpa [z] using hb

/-! ### Upstream module `ErdosProblems/Erdos587/Hensel.lean` -/

namespace Erdos587

lemma exists_square_modEq_primePower_succ
    {p k : ℕ} {a z : ℤ} (hk : 0 < k)
    (hcop : IsCoprime (2 * z) (p : ℤ))
    (h : a ≡ z ^ 2 [ZMOD ((p ^ k : ℕ) : ℤ)]) :
    ∃ z' : ℤ, IsCoprime (2 * z') (p : ℤ) ∧
      a ≡ z' ^ 2 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨w, hw⟩ := h
  have hcop' := hcop
  obtain ⟨u, v, huv⟩ := hcop
  let t : ℤ := -u * w
  have hpk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact dvd_pow_self _ (Nat.ne_of_gt hk)
  let z' : ℤ := z + (p ^ k : ℕ) * t
  refine ⟨z', ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hpk
    have hz' : 2 * z' = 2 * z + (p : ℤ) * (2 * d * t) := by
      dsimp only [z']
      rw [hd]
      ring
    rw [hz']
    exact hcop'.add_mul_left_left _
  · rw [Int.modEq_iff_dvd]
    have hlin : (p : ℤ) ∣ w + 2 * z * t := by
      refine ⟨v * w, ?_⟩
      dsimp only [t]
      calc
        w + 2 * z * (-u * w) = (1 - u * (2 * z)) * w := by ring
        _ = ((p : ℤ) * v) * w := by
          rw [show 1 - u * (2 * z) = (p : ℤ) * v by linarith [huv]]
        _ = (p : ℤ) * (v * w) := by ring
    obtain ⟨c, hc⟩ := hlin
    obtain ⟨d, hd⟩ := hpk
    refine ⟨c + d * t ^ 2, ?_⟩
    have hpow : (((p ^ (k + 1) : ℕ) : ℤ)) = (p : ℤ) ^ k * (p : ℤ) := by
      push_cast
      exact pow_succ (p : ℤ) k
    rw [hpow]
    calc
      z' ^ 2 - a =
          ((p ^ k : ℕ) : ℤ) *
            (w + 2 * z * t + ((p ^ k : ℕ) : ℤ) * t ^ 2) := by
        dsimp only [z']
        rw [show a = z ^ 2 - ((p ^ k : ℕ) : ℤ) * w by linarith [hw]]
        push_cast
        ring
      _ = ((p ^ k : ℕ) : ℤ) *
            ((p : ℤ) * c + (p : ℤ) * d * t ^ 2) := by
        rw [hc, hd]
      _ = ((p : ℤ) ^ k * (p : ℤ)) * (c + d * t ^ 2) := by
        push_cast
        ring

lemma isCoprime_two_mul_of_square_modEq_odd_prime
    {p : ℕ} {a z : ℤ} (hp : p.Prime) (hodd : p ≠ 2)
    (ha : IsCoprime a (p : ℤ))
    (h : a ≡ z ^ 2 [ZMOD (p : ℤ)]) :
    IsCoprime (2 * z) (p : ℤ) := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨w, hw⟩ := h
  have hzsq : IsCoprime (z ^ 2) (p : ℤ) := by
    rw [show z ^ 2 = a + (p : ℤ) * w by linarith [hw]]
    exact ha.add_mul_left_left w
  have hz : IsCoprime z (p : ℤ) :=
    (IsCoprime.pow_left_iff (by decide : 0 < 2)).mp hzsq
  have hpnot : ¬p ∣ 2 := by
    intro hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with hp1 | hp2eq
    · exact hp.ne_one hp1
    · exact hodd hp2eq
  have h2nat : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact hpnot
  exact h2nat.isCoprime.mul_left hz

lemma exists_square_modEq_primePower
    {p e : ℕ} {a z : ℤ} (he : 0 < e)
    (hcop : IsCoprime (2 * z) (p : ℤ))
    (h : a ≡ z ^ 2 [ZMOD (p : ℤ)]) :
    ∃ z' : ℤ, IsCoprime (2 * z') (p : ℤ) ∧
      a ≡ z' ^ 2 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  induction e using Nat.case_strong_induction_on with
  | hz => omega
  | hi e ih =>
      by_cases he0 : e = 0
      · subst e
        exact ⟨z, hcop, by simpa using h⟩
      · have hepos : 0 < e := Nat.pos_of_ne_zero he0
        obtain ⟨z', hz'cop, hz'⟩ := ih e le_rfl hepos
        exact exists_square_modEq_primePower_succ hepos hz'cop hz'

lemma exists_square_modEq_primePower_of_odd_prime
    {p e : ℕ} {a z : ℤ} (hp : p.Prime) (hodd : p ≠ 2) (he : 0 < e)
    (ha : IsCoprime a (p : ℤ))
    (h : a ≡ z ^ 2 [ZMOD (p : ℤ)]) :
    ∃ z' : ℤ, a ≡ z' ^ 2 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  obtain ⟨z', _hz'cop, hz'⟩ := exists_square_modEq_primePower he
    (isCoprime_two_mul_of_square_modEq_odd_prime hp hodd ha h) h
  exact ⟨z', hz'⟩

end Erdos587

/-! ### Upstream module `ErdosProblems/Erdos438/LOSOdd.lean` -/

/-!
# The odd part of the Lagarias--Odlyzko--Shearer cover

This file constructs the uniform cover of the square-sum relation modulo an
odd integer by (possibly collapsed) triangles.  Loops are retained throughout:
the source relation is `K3Rel`, while the target is the looped relation
`SquareSumRel` from `LOSCover`.
-/

/-! ## A universal parametrization of square-sum triangles -/

theorem squareSumRel_iff_isSquare {m : ℕ} {x y : ZMod m} :
    SquareSumRel m x y ↔ IsSquare (x + y) := by
  simp [SquareSumRel, isSquare_iff_exists_sq, eq_comm]

/-- The elementary two-parameter square-sum triangle

`(-rs, r(r+s), s(r+s))`.

Its three edge sums are respectively `r^2`, `s^2`, and `(r+s)^2`.
-/
def parameterTriangle {R : Type*} [CommRing R] (r s : R) : Fin 3 → R
  | 0 => -r * s
  | 1 => r * (r + s)
  | 2 => s * (r + s)

@[simp] theorem parameterTriangle_zero {R : Type*} [CommRing R] (r s : R) :
    parameterTriangle r s 0 = -r * s := rfl

@[simp] theorem parameterTriangle_one {R : Type*} [CommRing R] (r s : R) :
    parameterTriangle r s 1 = r * (r + s) := rfl

@[simp] theorem parameterTriangle_two {R : Type*} [CommRing R] (r s : R) :
    parameterTriangle r s 2 = s * (r + s) := rfl

theorem parameterTriangle_isRelHom {R : Type*} [CommRing R] (r s : R) :
    RelHom K3Rel (fun x y : R => IsSquare (x + y)) (parameterTriangle r s) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all only [K3Rel, Fin.mk_one, Fin.isValue,
    parameterTriangle_one, Fin.reduceFinMk, parameterTriangle_two, Fin.zero_eta,
    parameterTriangle_zero, neg_mul, ne_eq, not_true_eq_false]
  · exact ⟨r, by ring⟩
  · exact ⟨s, by ring⟩
  · exact ⟨r, by ring⟩
  · exact ⟨r + s, by ring⟩
  · exact ⟨s, by ring⟩
  · exact ⟨r + s, by ring⟩

theorem parameterTriangle_zmod_isRelHom (q : ℕ) [NeZero q]
    (r s : ZMod q) :
    RelHom K3Rel (SquareSumRel q) (parameterTriangle r s) := by
  intro i j hij
  rcases parameterTriangle_isRelHom r s hij with ⟨z, hz⟩
  exact ⟨z, by simpa [pow_two] using hz.symm⟩

theorem const_isRelHom_of_isSquare_two_mul {m : ℕ} {v : ZMod m}
    (hv : IsSquare (2 * v)) :
    RelHom K3Rel (SquareSumRel m) (fun _ : Fin 3 => v) := by
  intro i j hij
  exact squareSumRel_iff_isSquare.mpr (by simpa [two_mul] using hv)

/-! ## Nonsingular square lifting -/

/-- Reduction from a positive prime power to its residue field. -/
noncomputable def primePowerReduction (p k : ℕ) (hk : 0 < k) :
    ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

/-- A unit residue modulo an odd prime power is a square as soon as its
reduction modulo the prime is a nonzero square.  This is the elementary
nonsingular Hensel step, iterated through the exponent. -/
theorem isSquare_primePower_of_reduction
    {p k : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (x : ZMod (p ^ k))
    (hx0 : primePowerReduction p k hk x ≠ 0)
    (hxsq : IsSquare (primePowerReduction p k hk x)) :
    IsSquare x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hredval :
      primePowerReduction p k hk x = (x.val : ZMod p) := by
    unfold primePowerReduction
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hpndvd : ¬p ∣ x.val := by
    intro hdiv
    apply hx0
    rw [hredval]
    exact (ZMod.natCast_eq_zero_iff x.val p).2 hdiv
  have hcopNat : x.val.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact hpndvd
  have hcopInt : IsCoprime (x.val : ℤ) (p : ℤ) := hcopNat.isCoprime
  rcases hxsq with ⟨z, hz⟩
  have hzmod : (x.val : ℤ) ≡ (z.val : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [← hredval, hz, ZMod.natCast_zmod_val]
    simp [pow_two]
  obtain ⟨z', hz'⟩ :=
    Erdos587.exists_square_modEq_primePower_of_odd_prime hp hpodd hk hcopInt hzmod
  refine ⟨(z' : ZMod (p ^ k)), ?_⟩
  rw [← ZMod.natCast_zmod_val x]
  have heq :
      ((x.val : ℤ) : ZMod (p ^ k)) = ((z' ^ 2 : ℤ) : ZMod (p ^ k)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 hz'
  push_cast at heq
  simpa [pow_two] using heq

/-! Square classes of prime-power units are detected in the residue field. -/

theorem primePowerReduction_ne_zero_iff_isUnit
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ZMod (p ^ k)) :
    primePowerReduction p k hk x ≠ 0 ↔ IsUnit x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hredval :
      primePowerReduction p k hk x = (x.val : ZMod p) := by
    unfold primePowerReduction
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · intro hne
    rw [← ZMod.natCast_zmod_val x,
      ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
    intro hdiv
    apply hne
    rw [hredval]
    exact (ZMod.natCast_eq_zero_iff x.val p).2 hdiv
  · intro hunit hzero
    have hnotdiv : ¬p ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x] at hunit
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).1 hunit
    apply hnotdiv
    rw [hredval] at hzero
    exact (ZMod.natCast_eq_zero_iff x.val p).1 hzero

/-- In a finite prime field of odd characteristic, some nonzero square becomes
a nonsquare after adding one.  A short induction through the standard
representatives avoids any character-sum calculation. -/
theorem exists_square_add_one_nonsquare
    {p : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) :
    ∃ a : ZMod p, a ≠ 0 ∧ IsSquare a ∧ ¬IsSquare (1 + a) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare
    ((ZMod.ringChar_zmod_n p).substr hpodd)
  by_contra hnone
  have hstep : ∀ a : ZMod p, a ≠ 0 → IsSquare a → IsSquare (1 + a) := by
    intro a ha hsa
    by_contra hnext
    exact hnone ⟨a, ha, hsa, hnext⟩
  have hall : ∀ n : ℕ, n < p → IsSquare (n : ZMod p) := by
    intro n hn
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
        by_cases hn0 : n = 0
        · subst n
          exact ⟨1, by simp⟩
        · have hnlt : n < p := lt_trans (Nat.lt_succ_self n) hn
          have hncast : (n : ZMod p) ≠ 0 := by
            intro hz
            have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).1 hz
            exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hnlt) hdvd
          simpa [Nat.cast_succ, add_comm] using hstep (n : ZMod p) hncast (ih hnlt)
  apply hx
  rw [← ZMod.natCast_zmod_val x]
  exact hall x.val x.val_lt

/-! ## Labelwise uniform covers -/

section Rooted

variable {V : Type*} [DecidableEq V]

def rootedMultiplicity (F : Multiset (Fin 3 → V)) (i : Fin 3) (x : V) : ℕ :=
  (F.filter fun f => f i = x).card

theorem fiberCard_eq_sum_rootIndicator (f : Fin 3 → V) (x : V) :
    fiberCard f x = ∑ i : Fin 3, if f i = x then 1 else 0 := by
  unfold fiberCard
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter]

theorem coverMultiplicity_eq_sum_rootedMultiplicity
    (F : Multiset (Fin 3 → V)) (x : V) :
    coverMultiplicity F x = ∑ i : Fin 3, rootedMultiplicity F i x := by
  classical
  induction F using Multiset.induction_on with
  | empty => simp [coverMultiplicity, rootedMultiplicity]
  | @cons f F ih =>
      simp only [coverMultiplicity, Multiset.map_cons, Multiset.sum_cons]
      change fiberCard f x + coverMultiplicity F x = _
      rw [ih]
      rw [fiberCard_eq_sum_rootIndicator, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : f i = x <;> simp [rootedMultiplicity, h]; omega

end Rooted

/-! ## The primitive parameter family over a prime power -/

noncomputable section

attribute [local instance] Classical.propDecidable

section BroadGeneric

variable (R : Type*) [CommRing R]

abbrev leftProductSolutions (x : R) :=
  {p : R × R // IsUnit p.1 ∧ -p.1 * p.2 = x}

abbrev rightProductSolutions (x : R) :=
  {p : R × R // IsUnit p.2 ∧ -p.1 * p.2 = x}

abbrev broadProductSolutions (x : R) :=
  {p : R × R // (IsUnit p.1 ∨ IsUnit p.2) ∧ -p.1 * p.2 = x}

noncomputable def leftProductEquiv (x : R) :
    Rˣ ≃ leftProductSolutions R x where
  toFun u := ⟨((u : R), -(↑(u⁻¹) : R) * x), u.isUnit, by simp⟩
  invFun p := p.property.1.unit
  left_inv u := by
    apply Units.ext
    simp
  right_inv := by
    rintro ⟨⟨a, b⟩, ha, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · simp [IsUnit.unit_spec]
    · change -(↑(ha.unit⁻¹) : R) * x = b
      apply_fun (fun y => a * y) using ha.mul_right_injective
      have hmul : a * (↑(ha.unit⁻¹) : R) = 1 := by
        simp
      calc
        a * (-((↑(ha.unit⁻¹) : R)) * x) =
            -(a * (↑(ha.unit⁻¹) : R)) * x := by ring
        _ = -x := by rw [hmul]; simp
        _ = a * b := by rw [← hab]; ring

noncomputable def rightProductEquiv (x : R) :
    Rˣ ≃ rightProductSolutions R x where
  toFun u := ⟨(-(↑(u⁻¹) : R) * x, (u : R)), u.isUnit, by
    simp [mul_comm, mul_left_comm]⟩
  invFun p := p.property.1.unit
  left_inv u := by
    apply Units.ext
    simp
  right_inv := by
    rintro ⟨⟨a, b⟩, hb, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · change -(↑(hb.unit⁻¹) : R) * x = a
      apply_fun (fun y => y * b) using hb.mul_left_injective
      calc
        (-((↑(hb.unit⁻¹) : R)) * x) * b = -x := by
          rw [mul_assoc, mul_comm x b, ← mul_assoc]
          simp
        _ = a * b := by rw [← hab]; ring
    · simp [IsUnit.unit_spec]

noncomputable def leftEquivBroadOfUnit (x : R) (hx : IsUnit x) :
    leftProductSolutions R x ≃ broadProductSolutions R x where
  toFun p := ⟨p.1, Or.inl p.property.1, p.property.2⟩
  invFun := by
    rintro ⟨⟨a, b⟩, habu, hab⟩
    refine ⟨(a, b), ?_, hab⟩
    have hp : IsUnit (-a * b) := hab.symm ▸ hx
    have hp' : IsUnit (-(a * b)) := by simpa only [neg_mul] using hp
    exact isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).mp hp')
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, habu, hab⟩
    apply Subtype.ext
    rfl

noncomputable def sumEquivBroadOfNotUnit (x : R) (hx : ¬IsUnit x) :
    Sum (leftProductSolutions R x) (rightProductSolutions R x) ≃
      broadProductSolutions R x where
  toFun
    | Sum.inl p => ⟨p.1, Or.inl p.property.1, p.property.2⟩
    | Sum.inr p => ⟨p.1, Or.inr p.property.1, p.property.2⟩
  invFun := by
    rintro ⟨⟨a, b⟩, habu, hab⟩
    classical
    by_cases ha : IsUnit a
    · exact Sum.inl ⟨(a, b), ha, hab⟩
    · exact Sum.inr ⟨(a, b), habu.resolve_left ha, hab⟩
  left_inv := by
    rintro (p | p)
    · classical
      rcases p with ⟨⟨a, b⟩, ha, hab⟩
      simp only
      split
      · exact congrArg Sum.inl (Subtype.ext rfl)
      · rename_i hna
        exact (hna ha).elim
    · classical
      rcases p with ⟨⟨a, b⟩, hb, hab⟩
      simp only
      split
      · rename_i hunit
        exfalso
        apply hx
        rw [← hab]
        exact hunit.neg.mul hb
      · exact congrArg Sum.inr (Subtype.ext rfl)
  right_inv := by
    rintro ⟨⟨a, b⟩, habu, hab⟩
    apply Subtype.ext
    classical
    by_cases ha : IsUnit a <;> simp [ha]

theorem card_broadProductSolutions [Fintype R] [DecidableEq R] (x : R) :
    Fintype.card (broadProductSolutions R x) =
      if IsUnit x then Fintype.card Rˣ else 2 * Fintype.card Rˣ := by
  classical
  by_cases hx : IsUnit x
  · rw [if_pos hx]
    calc
      Fintype.card (broadProductSolutions R x) =
          Fintype.card (leftProductSolutions R x) :=
        Fintype.card_congr (leftEquivBroadOfUnit R x hx).symm
      _ = Fintype.card Rˣ :=
        Fintype.card_congr (leftProductEquiv R x).symm
  · rw [if_neg hx]
    calc
      Fintype.card (broadProductSolutions R x) =
          Fintype.card (Sum (leftProductSolutions R x) (rightProductSolutions R x)) :=
        Fintype.card_congr (sumEquivBroadOfNotUnit R x hx).symm
      _ = Fintype.card (leftProductSolutions R x) +
          Fintype.card (rightProductSolutions R x) := Fintype.card_sum
      _ = Fintype.card Rˣ + Fintype.card Rˣ := by
        rw [Fintype.card_congr (leftProductEquiv R x).symm,
          Fintype.card_congr (rightProductEquiv R x).symm]
      _ = 2 * Fintype.card Rˣ := by omega

end BroadGeneric

noncomputable def broadParams (p k : ℕ) [NeZero (p ^ k)] (hk : 0 < k) :
    Finset (ZMod (p ^ k) × ZMod (p ^ k)) :=
  Finset.univ.filter fun rs =>
    primePowerReduction p k hk rs.1 ≠ 0 ∨
      primePowerReduction p k hk rs.2 ≠ 0

noncomputable def broadFamily (p k : ℕ) [NeZero (p ^ k)] (hk : 0 < k) :
    Multiset (Fin 3 → ZMod (p ^ k)) :=
  (broadParams p k hk).val.map fun rs => parameterTriangle rs.1 rs.2

abbrev broadLabelSolutions (p k : ℕ) (hk : 0 < k)
    (i : Fin 3) (x : ZMod (p ^ k)) :=
  {rs : ZMod (p ^ k) × ZMod (p ^ k) //
    (primePowerReduction p k hk rs.1 ≠ 0 ∨
      primePowerReduction p k hk rs.2 ≠ 0) ∧
    parameterTriangle rs.1 rs.2 i = x}

theorem broadFamily_isRelCover
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) :
    IsRelCover K3Rel (SquareSumRel (p ^ k)) (broadFamily p k hk) := by
  intro f hf
  simp only [broadFamily, Multiset.mem_map] at hf
  obtain ⟨rs, hrs, rfl⟩ := hf
  exact parameterTriangle_zmod_isRelHom _ rs.1 rs.2

theorem broadFamily_rootedMultiplicity_eq_card
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k)
    (i : Fin 3) (x : ZMod (p ^ k)) :
    rootedMultiplicity (broadFamily p k hk) i x =
      Fintype.card (broadLabelSolutions p k hk i x) := by
  classical
  simp only [rootedMultiplicity, broadFamily, broadParams]
  rw [Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_apply, ne_eq, Finset.filter_val, Multiset.filter_filter]
  rw [Fintype.card_subtype]
  congr 1
  ext rs
  simp [and_comm]

theorem broadFamily_rootedMultiplicity_zero
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    rootedMultiplicity (broadFamily p k hk) 0 x =
      Fintype.card (broadProductSolutions (ZMod (p ^ k)) x) := by
  classical
  rw [broadFamily_rootedMultiplicity_eq_card hk]
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (by
    intro rs
    simp only [Equiv.refl_apply, parameterTriangle_zero, neg_mul]
    rw [primePowerReduction_ne_zero_iff_isUnit hp hk,
      primePowerReduction_ne_zero_iff_isUnit hp hk])

def parameterSwap01Equiv {R : Type*} [AddGroup R] : R × R ≃ R × R where
  toFun rs := (-rs.1, rs.1 + rs.2)
  invFun rs := (-rs.1, rs.1 + rs.2)
  left_inv rs := by ext <;> simp
  right_inv rs := by ext <;> simp

def parameterSwap02Equiv {R : Type*} [AddGroup R] : R × R ≃ R × R where
  toFun rs := (rs.1 + rs.2, -rs.2)
  invFun rs := (rs.1 + rs.2, -rs.2)
  left_inv rs := by ext <;> simp
  right_inv rs := by ext <;> simp

theorem reduction_admissible_swap01
    {p k : ℕ} (hk : 0 < k) (r s : ZMod (p ^ k)) :
    (primePowerReduction p k hk (-r) ≠ 0 ∨
      primePowerReduction p k hk (r + s) ≠ 0) ↔
    (primePowerReduction p k hk r ≠ 0 ∨
      primePowerReduction p k hk s ≠ 0) := by
  by_cases hr : primePowerReduction p k hk r = 0
  · simp [map_neg, map_add, hr]
  · simp [map_neg, map_add, hr]

theorem reduction_admissible_swap02
    {p k : ℕ} (hk : 0 < k) (r s : ZMod (p ^ k)) :
    (primePowerReduction p k hk (r + s) ≠ 0 ∨
      primePowerReduction p k hk (-s) ≠ 0) ↔
    (primePowerReduction p k hk r ≠ 0 ∨
      primePowerReduction p k hk s ≠ 0) := by
  by_cases hs : primePowerReduction p k hk s = 0
  · simp [map_neg, map_add, hs]
  · simp [map_neg, map_add, hs]

noncomputable def broadLabelOneEquivZero
    {p k : ℕ} (hk : 0 < k) (x : ZMod (p ^ k)) :
    broadLabelSolutions p k hk 1 x ≃ broadLabelSolutions p k hk 0 x :=
  Equiv.subtypeEquiv parameterSwap01Equiv (by
    rintro ⟨r, s⟩
    constructor
    · rintro ⟨hadm, hout⟩
      refine ⟨(reduction_admissible_swap01 hk r s).2 hadm, ?_⟩
      simpa [parameterSwap01Equiv, parameterTriangle] using hout
    · rintro ⟨hadm, hout⟩
      refine ⟨(reduction_admissible_swap01 hk r s).1 hadm, ?_⟩
      simpa [parameterSwap01Equiv, parameterTriangle] using hout)

noncomputable def broadLabelTwoEquivZero
    {p k : ℕ} (hk : 0 < k) (x : ZMod (p ^ k)) :
    broadLabelSolutions p k hk 2 x ≃ broadLabelSolutions p k hk 0 x :=
  Equiv.subtypeEquiv parameterSwap02Equiv (by
    rintro ⟨r, s⟩
    constructor
    · rintro ⟨hadm, hout⟩
      refine ⟨(reduction_admissible_swap02 hk r s).2 hadm, ?_⟩
      calc
        parameterTriangle
            (parameterSwap02Equiv (r, s)).1
            (parameterSwap02Equiv (r, s)).2 0 =
            parameterTriangle r s 2 := by
          simp [parameterSwap02Equiv, parameterTriangle]
          ring
        _ = x := hout
    · rintro ⟨hadm, hout⟩
      refine ⟨(reduction_admissible_swap02 hk r s).1 hadm, ?_⟩
      calc
        parameterTriangle r s 2 =
            parameterTriangle
              (parameterSwap02Equiv (r, s)).1
              (parameterSwap02Equiv (r, s)).2 0 := by
          simp [parameterSwap02Equiv, parameterTriangle]
          ring
        _ = x := hout)

theorem card_broadLabelOne_eq_zero
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) (x : ZMod (p ^ k)) :
    Fintype.card (broadLabelSolutions p k hk 1 x) =
      Fintype.card (broadLabelSolutions p k hk 0 x) :=
  Fintype.card_congr (broadLabelOneEquivZero hk x)

theorem card_broadLabelTwo_eq_zero
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) (x : ZMod (p ^ k)) :
    Fintype.card (broadLabelSolutions p k hk 2 x) =
      Fintype.card (broadLabelSolutions p k hk 0 x) :=
  Fintype.card_congr (broadLabelTwoEquivZero hk x)

theorem broadFamily_rootedMultiplicity_one_eq_zero
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) (x : ZMod (p ^ k)) :
    rootedMultiplicity (broadFamily p k hk) 1 x =
      rootedMultiplicity (broadFamily p k hk) 0 x := by
  rw [broadFamily_rootedMultiplicity_eq_card hk,
    broadFamily_rootedMultiplicity_eq_card hk,
    card_broadLabelOne_eq_zero hk]

theorem broadFamily_rootedMultiplicity_two_eq_zero
    {p k : ℕ} [NeZero (p ^ k)] (hk : 0 < k) (x : ZMod (p ^ k)) :
    rootedMultiplicity (broadFamily p k hk) 2 x =
      rootedMultiplicity (broadFamily p k hk) 0 x := by
  rw [broadFamily_rootedMultiplicity_eq_card hk,
    broadFamily_rootedMultiplicity_eq_card hk,
    card_broadLabelTwo_eq_zero hk]

theorem broadFamily_rootedMultiplicity
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (i : Fin 3) (x : ZMod (p ^ k)) :
    rootedMultiplicity (broadFamily p k hk) i x =
      if IsUnit x then Fintype.card (ZMod (p ^ k))ˣ
      else 2 * Fintype.card (ZMod (p ^ k))ˣ := by
  classical
  have h0 := broadFamily_rootedMultiplicity_zero hp hk x
  rw [card_broadProductSolutions] at h0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h0
  · exact (broadFamily_rootedMultiplicity_one_eq_zero hk x).trans h0
  · exact (broadFamily_rootedMultiplicity_two_eq_zero hk x).trans h0

theorem broadFamily_coverMultiplicity
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    coverMultiplicity (broadFamily p k hk) x =
      if IsUnit x then 3 * Fintype.card (ZMod (p ^ k))ˣ
      else 6 * Fintype.card (ZMod (p ^ k))ˣ := by
  classical
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp_rw [broadFamily_rootedMultiplicity hp hk]
  by_cases hx : IsUnit x
  · simp [hx]
  · simp [hx]
    omega

end

/-! ## Coprime products

The six permutations are used in the product construction.  Averaging over
them is exactly what makes aggregate (rather than labelwise) uniformity
multiply under CRT.
-/

def fin3Permutations : Multiset (Fin 3 → Fin 3) :=
  ([
    (fun i : Fin 3 ↦ ⟨i.val, by omega⟩),
    (fun i : Fin 3 ↦ ⟨(i.val + 1) % 3, by omega⟩),
    (fun i : Fin 3 ↦ ⟨(i.val + 2) % 3, by omega⟩),
    (fun i : Fin 3 ↦ ⟨2 * i.val % 3, by omega⟩),
    (fun i : Fin 3 ↦ ⟨(2 * i.val + 1) % 3, by omega⟩),
    (fun i : Fin 3 ↦ ⟨(2 * i.val + 2) % 3, by omega⟩)
  ] : List (Fin 3 → Fin 3))

theorem fin3Permutations_pair_count (f : Fin 3 → α) (g : Fin 3 → β)
    [DecidableEq α] [DecidableEq β] (x : α) (y : β) :
    (fin3Permutations.map fun σ ↦
      (Finset.univ.filter fun i : Fin 3 ↦ f i = x ∧ g (σ i) = y).card).sum =
      2 * fiberCard f x * fiberCard g y := by
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  by_cases hf0 : f 0 = x <;> by_cases hf1 : f 1 = x <;> by_cases hf2 : f 2 = x <;>
    by_cases hg0 : g 0 = y <;> by_cases hg1 : g 1 = y <;> by_cases hg2 : g 2 = y <;>
    simp [fin3Permutations, fiberCard, h3, Finset.filter_insert,
      Finset.filter_singleton, hf0, hf1, hf2, hg0, hg1, hg2]

theorem fin3Permutations_injective :
    ∀ σ ∈ fin3Permutations, Function.Injective σ := by
  decide

def crtPermutedMaps {m n : ℕ} (h : m.Coprime n)
    (f : Fin 3 → ZMod m) (g : Fin 3 → ZMod n) :
    Multiset (Fin 3 → ZMod (m * n)) :=
  fin3Permutations.map fun σ i ↦
    (ZMod.chineseRemainder h).symm (f i, g (σ i))

def crtAggregate {m n : ℕ} (h : m.Coprime n)
    (Fm : Multiset (Fin 3 → ZMod m)) (Fn : Multiset (Fin 3 → ZMod n)) :
    Multiset (Fin 3 → ZMod (m * n)) :=
  Fm.bind fun f ↦ Fn.bind fun g ↦ crtPermutedMaps h f g

theorem coverMultiplicity_crtPermutedMaps {m n : ℕ} (h : m.Coprime n)
    [NeZero m] [NeZero n]
    (f : Fin 3 → ZMod m) (g : Fin 3 → ZMod n) (z : ZMod (m * n)) :
    coverMultiplicity (crtPermutedMaps h f g) z =
      2 * fiberCard f (ZMod.chineseRemainder h z).1 *
        fiberCard g (ZMod.chineseRemainder h z).2 := by
  simpa [crtPermutedMaps, coverMultiplicity, fiberCard, RingEquiv.symm_apply_eq,
    Prod.ext_iff] using
    fin3Permutations_pair_count f g (ZMod.chineseRemainder h z).1
      (ZMod.chineseRemainder h z).2

theorem coverMultiplicity_bind {A V W : Type*}
    [Fintype V] [DecidableEq W]
    (F : Multiset A) (G : A → Multiset (V → W)) (w : W) :
    coverMultiplicity (F.bind G) w =
      (F.map fun a ↦ coverMultiplicity (G a) w).sum := by
  simp [coverMultiplicity, Multiset.map_bind, Multiset.sum_bind]

theorem coverMultiplicity_crtAggregate {m n : ℕ} (h : m.Coprime n)
    [NeZero m] [NeZero n]
    (Fm : Multiset (Fin 3 → ZMod m)) (Fn : Multiset (Fin 3 → ZMod n))
    (z : ZMod (m * n)) :
    coverMultiplicity (crtAggregate h Fm Fn) z =
      2 * coverMultiplicity Fm (ZMod.chineseRemainder h z).1 *
        coverMultiplicity Fn (ZMod.chineseRemainder h z).2 := by
  rw [crtAggregate, coverMultiplicity_bind]
  simp_rw [coverMultiplicity_bind, coverMultiplicity_crtPermutedMaps]
  simp [coverMultiplicity, Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_right, mul_assoc, mul_comm, mul_left_comm]

theorem crtAggregate_uniform {m n Dm Dn : ℕ} (h : m.Coprime n)
    [NeZero m] [NeZero n]
    {Fm : Multiset (Fin 3 → ZMod m)} {Fn : Multiset (Fin 3 → ZMod n)}
    (hm : UniformCover Fm Dm) (hn : UniformCover Fn Dn) :
    UniformCover (crtAggregate h Fm Fn) (2 * Dm * Dn) := by
  intro z
  rw [coverMultiplicity_crtAggregate h Fm Fn z, hm, hn]

theorem crtAggregate_isRelCover {m n : ℕ} (h : m.Coprime n)
    {Fm : Multiset (Fin 3 → ZMod m)} {Fn : Multiset (Fin 3 → ZMod n)}
    (hm : IsRelCover K3Rel (SquareSumRel m) Fm)
    (hn : IsRelCover K3Rel (SquareSumRel n) Fn) :
    IsRelCover K3Rel (SquareSumRel (m * n)) (crtAggregate h Fm Fn) := by
  intro k hk
  rw [crtAggregate, Multiset.mem_bind] at hk
  rcases hk with ⟨f, hf, hk⟩
  rw [Multiset.mem_bind] at hk
  rcases hk with ⟨g, hg, hk⟩
  rw [crtPermutedMaps, Multiset.mem_map] at hk
  rcases hk with ⟨σ, hσ, rfl⟩
  intro i j hij
  rw [squareSumRel_chineseRemainder h]
  simp only [RingEquiv.apply_symm_apply]
  exact ⟨hm f hf hij,
    hn g hg (fun hEq ↦ hij (fin3Permutations_injective σ hσ hEq))⟩

/-! ## Assembly from prime powers -/

/-- A positive uniform triangle cover, packaged together with the
nonzeroness of its modulus. -/
def HasPositiveTriangleCover (n : ℕ) : Prop :=
  ∃ hn : n ≠ 0,
    letI : NeZero n := ⟨hn⟩
    ∃ D : ℕ, 0 < D ∧ ∃ F : Multiset (Fin 3 → ZMod n),
      UniformCover F D ∧ IsRelCover K3Rel (SquareSumRel n) F

theorem hasPositiveTriangleCover_one : HasPositiveTriangleCover 1 := by
  refine ⟨one_ne_zero, 3, by omega, {fun _ : Fin 3 ↦ (0 : ZMod 1)}, ?_, ?_⟩
  · intro x
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    simp [coverMultiplicity, fiberCard]
  · intro f hf
    simp only [Multiset.mem_singleton] at hf
    subst f
    intro i j hij
    exact ⟨0, by simp⟩

theorem HasPositiveTriangleCover.mul {m n : ℕ}
    (hm : HasPositiveTriangleCover m) (hn : HasPositiveTriangleCover n)
    (hcop : m.Coprime n) : HasPositiveTriangleCover (m * n) := by
  rcases hm with ⟨hm0, Dm, hDm, Fm, hFmU, hFmR⟩
  rcases hn with ⟨hn0, Dn, hDn, Fn, hFnU, hFnR⟩
  let : NeZero m := ⟨hm0⟩
  let : NeZero n := ⟨hn0⟩
  refine ⟨mul_ne_zero hm0 hn0, 2 * Dm * Dn, by positivity,
    crtAggregate hcop Fm Fn, crtAggregate_uniform hcop hFmU hFnU,
    crtAggregate_isRelCover hcop hFmR hFnR⟩

theorem hasPositiveTriangleCover_finset_prod
    {I : Type*} (s : Finset I) (q : I → ℕ)
    (hpair : Set.Pairwise (↑s : Set I) (Function.onFun Nat.Coprime q))
    (hq : ∀ i ∈ s, HasPositiveTriangleCover (q i)) :
    HasPositiveTriangleCover (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPositiveTriangleCover_one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      apply HasPositiveTriangleCover.mul (hq a (by simp))
      · apply ih
        · intro i hi j hj hij
          exact hpair (by simp [hi]) (by simp [hj]) hij
        · intro i hi
          exact hq i (by simp [hi])
      · rw [Nat.coprime_prod_right_iff]
        intro i hi
        exact hpair (by simp) (by simp [hi]) (by
          intro hai
          subst i
          exact ha hi)

theorem odd_hasPositiveTriangleCover_of_primePowers
    (hprimePower : ∀ (p k : ℕ), p.Prime → p ≠ 2 → 0 < k →
      HasPositiveTriangleCover (p ^ k))
    (v : ℕ) (hv0 : v ≠ 0) (hvodd : Odd v) :
    HasPositiveTriangleCover v := by
  have hprod := hasPositiveTriangleCover_finset_prod
    (s := v.primeFactors) (q := fun p ↦ p ^ v.factorization p)
    (by
      intro p hp q hq hpq
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)
    (by
      intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      apply hprimePower p (v.factorization p) hpprime
      · intro hp2
        subst p
        exact (hvodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      · exact hpprime.factorization_pos_of_dvd hv0
          (Nat.dvd_of_mem_primeFactors hp))
  rwa [← Nat.prod_primeFactors_pow_factorization hv0] at hprod

theorem odd_uniform_triangle_cover_of_primePowers
    (hprimePower : ∀ (p k : ℕ), p.Prime → p ≠ 2 → 0 < k →
      HasPositiveTriangleCover (p ^ k))
    (v : ℕ) [NeZero v] (hvodd : Odd v) :
    ∃ D : ℕ, 0 < D ∧ ∃ F : Multiset (Fin 3 → ZMod v),
      UniformCover F D ∧ IsRelCover K3Rel (SquareSumRel v) F := by
  rcases odd_hasPositiveTriangleCover_of_primePowers hprimePower v
    (NeZero.ne v) hvodd with ⟨_, D, hD, F, hFU, hFR⟩
  exact ⟨D, hD, F, hFU, hFR⟩

/-! ## The exceptional prime three -/

namespace Prime3

variable {q h : ℕ} [NeZero q]

def red (hq : 3 ∣ q) : ZMod q →+* ZMod 3 :=
  ZMod.castHom hq (ZMod 3)

def fiber (hq : 3 ∣ q) (a : ZMod 3) : Finset (ZMod q) :=
  Finset.univ.filter fun x ↦ red hq x = a

def triA (x : ZMod q) : Fin 3 → ZMod q := ![x, -x, -x]

def triB (u z : ZMod q) : Fin 3 → ZMod q := ![u, -u, z]

def familyA (hq : 3 ∣ q) (h : ℕ) : Multiset (Fin 3 → ZMod q) :=
  h • ((fiber hq 1).val.map triA)

def familyB (hq : 3 ∣ q) : Multiset (Fin 3 → ZMod q) :=
  (((fiber hq 0).product (fiber hq 1)).val.map fun p ↦ triB p.1 p.2)

def cover (hq : 3 ∣ q) (h : ℕ) : Multiset (Fin 3 → ZMod q) :=
  familyA hq h + familyB hq

lemma triA_relHom (hq : 3 ∣ q)
    (unitSquare : ∀ w : ZMod q, red hq w = 1 → IsSquare w)
    {x : ZMod q} (hx : x ∈ fiber hq 1) :
    RelHom K3Rel (SquareSumRel q) (triA x) := by
  have hx' : red hq x = 1 := (Finset.mem_filter.mp hx).2
  have hneg : red hq (-x + -x) = 1 := by
    calc
      red hq (-x + -x) = (-1 : ZMod 3) + -1 := by simp [hx']
      _ = 1 := by decide
  have hs : IsSquare (-x + -x) := unitSquare _ hneg
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [K3Rel, triA, squareSumRel_iff_isSquare]

lemma triB_relHom (hq : 3 ∣ q)
    (unitSquare : ∀ w : ZMod q, red hq w = 1 → IsSquare w)
    {u z : ZMod q} (hu : u ∈ fiber hq 0) (hz : z ∈ fiber hq 1) :
    RelHom K3Rel (SquareSumRel q) (triB u z) := by
  have hu' : red hq u = 0 := (Finset.mem_filter.mp hu).2
  have hz' : red hq z = 1 := (Finset.mem_filter.mp hz).2
  have hp : red hq (u + z) = 1 := by simp [map_add, hu', hz']
  have hm : red hq (-u + z) = 1 := by simp [map_add, map_neg, hu', hz']
  have hsp : IsSquare (u + z) := unitSquare _ hp
  have hsm : IsSquare (-u + z) := unitSquare _ hm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [K3Rel, triB, squareSumRel_iff_isSquare, add_comm]

lemma cover_isRelCover (hq : 3 ∣ q)
    (unitSquare : ∀ w : ZMod q, red hq w = 1 → IsSquare w) :
    IsRelCover K3Rel (SquareSumRel q) (cover hq h) := by
  intro f hf
  rw [cover, Multiset.mem_add] at hf
  rcases hf with hf | hf
  · rw [familyA, Multiset.mem_nsmul] at hf
    rcases hf with ⟨_, hf⟩
    rw [Multiset.mem_map] at hf
    rcases hf with ⟨x, hx, rfl⟩
    exact triA_relHom hq unitSquare hx
  · rw [familyB, Multiset.mem_map] at hf
    rcases hf with ⟨p, hp, rfl⟩
    change p ∈ (fiber hq 0).product (fiber hq 1) at hp
    rcases p with ⟨u, z⟩
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp
    exact triB_relHom hq unitSquare hp.1 hp.2

omit [NeZero q] in
lemma fiberCard_triA (x v : ZMod q) :
    fiberCard (triA x) v =
      (if x = v then 1 else 0) + 2 * (if -x = v then 1 else 0) := by
  rw [fiberCard, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
  simp [triA]
  by_cases hv : -x = v <;> simp [hv] <;> rfl

omit [NeZero q] in
lemma fiberCard_triB (u z v : ZMod q) :
    fiberCard (triB u z) v =
      (if u = v then 1 else 0) + (if -u = v then 1 else 0) +
        (if z = v then 1 else 0) := by
  rw [fiberCard, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
  simp [triB]
  rfl

lemma coverMultiplicity_familyA (hq : 3 ∣ q) (h : ℕ) (v : ZMod q) :
    coverMultiplicity (familyA hq h) v =
      h * ∑ x ∈ fiber hq 1, fiberCard (triA x) v := by
  rw [coverMultiplicity, familyA, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_map]
  rfl

lemma coverMultiplicity_familyB (hq : 3 ∣ q) (v : ZMod q) :
    coverMultiplicity (familyB hq) v =
      ∑ p ∈ (fiber hq 0).product (fiber hq 1),
        fiberCard (triB p.1 p.2) v := by
  rw [coverMultiplicity, familyB, Multiset.map_map, Finset.product_eq_sprod]
  rfl

lemma familyA_count (hq : 3 ∣ q) (h : ℕ) (v : ZMod q) :
    coverMultiplicity (familyA hq h) v =
      h * ((if v ∈ fiber hq 1 then 1 else 0) +
        2 * (if -v ∈ fiber hq 1 then 1 else 0)) := by
  rw [coverMultiplicity_familyA]
  simp_rw [fiberCard_triA]
  rw [Finset.sum_add_distrib]
  simp_rw [neg_eq_iff_eq_neg]
  simp

lemma familyB_count (hq : 3 ∣ q) (v : ZMod q) :
    coverMultiplicity (familyB hq) v =
      (fiber hq 1).card * (if v ∈ fiber hq 0 then 1 else 0) +
      (fiber hq 1).card * (if -v ∈ fiber hq 0 then 1 else 0) +
      (fiber hq 0).card * (if v ∈ fiber hq 1 then 1 else 0) := by
  rw [coverMultiplicity_familyB, Finset.product_eq_sprod, Finset.sum_product]
  simp_rw [fiberCard_triB, Finset.sum_add_distrib]
  simp_rw [neg_eq_iff_eq_neg]
  simp

omit [NeZero q] in
lemma coverMultiplicity_add (F G : Multiset (Fin 3 → ZMod q)) (v : ZMod q) :
    coverMultiplicity (F + G) v =
      coverMultiplicity F v + coverMultiplicity G v := by
  simp [coverMultiplicity]

theorem cover_uniform (hq : 3 ∣ q)
    (hfiber : ∀ a : ZMod 3, (fiber hq a).card = h) :
    UniformCover (cover hq h) (2 * h) := by
  intro v
  rw [cover, coverMultiplicity_add, familyA_count, familyB_count,
    hfiber, hfiber]
  have hv : red hq v = 0 ∨ red hq v = 1 ∨ red hq v = 2 := by
    exact (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2) _
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases hv with hv | hv | hv
  · have hn : red hq (-v) = 0 := by simp [hv]
    simp [fiber, hv, hn, h01]
    ring
  · have hn : red hq (-v) = 2 := by
      calc
        red hq (-v) = -(red hq v) := map_neg (red hq) v
        _ = 2 := by rw [hv]; decide
    simp [fiber, hv, hn, h10, h20, h21]
    ring
  · have hn : red hq (-v) = 1 := by
      calc
        red hq (-v) = -(red hq v) := map_neg (red hq) v
        _ = 1 := by rw [hv]; decide
    simp [fiber, hv, hn, h10, h20, h21]
    ring

lemma fiber_card_eq (hq : 3 ∣ q) (a b : ZMod 3) :
    (fiber hq a).card = (fiber hq b).card := by
  obtain ⟨d, hd⟩ := ZMod.castHom_surjective hq (b - a)
  change red hq d = b - a at hd
  apply Finset.card_bij (fun x _ ↦ x + d)
  · intro x hx
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_add, hx, hd]
    ring
  · intro x _ y _ hxy
    exact add_right_cancel hxy
  · intro y hy
    refine ⟨y - d, ?_, ?_⟩
    · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_sub, hy, hd]
      ring
    · simp

lemma three_mul_fiber_card (hq : 3 ∣ q) :
    3 * (fiber hq 0).card = q := by
  have htotal := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod q)))
    (t := (Finset.univ : Finset (ZMod 3)))
    (f := red hq) (by simp)
  rw [Finset.card_univ, ZMod.card] at htotal
  change q = ∑ b : ZMod 3, (fiber hq b).card at htotal
  rw [← (ZMod.finEquiv 3).toEquiv.sum_comp] at htotal
  rw [Fin.sum_univ_three] at htotal
  norm_num at htotal
  rw [fiber_card_eq hq 1 0,
    fiber_card_eq hq ((ZMod.finEquiv 3) 2) 0] at htotal
  omega

lemma power_three_fiber_card {k : ℕ} (hk : 1 ≤ k) (a : ZMod 3) :
    let hq : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    (fiber hq a).card = 3 ^ (k - 1) := by
  let hq : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ']
  have h0 : (fiber hq 0).card = 3 ^ (k - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
    exact (three_mul_fiber_card hq).trans hpow
  exact (fiber_card_eq hq a 0).trans h0

theorem power_three_uniform_triangle_cover {k : ℕ} (hk : 1 ≤ k)
    (unitSquare : ∀ w : ZMod (3 ^ k),
      red (dvd_pow_self 3 (by omega)) w = 1 → IsSquare w) :
    ∃ F : Multiset (Fin 3 → ZMod (3 ^ k)),
      UniformCover F (2 * 3 ^ (k - 1)) ∧
      IsRelCover K3Rel (SquareSumRel (3 ^ k)) F := by
  let hq : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  refine ⟨cover hq (3 ^ (k - 1)), cover_uniform hq ?_, ?_⟩
  · intro a
    exact power_three_fiber_card hk a
  · apply cover_isRelCover hq
    intro w hw
    exact unitSquare w hw

end Prime3

theorem threePower_hasPositiveTriangleCover {k : ℕ} (hk : 0 < k) :
    HasPositiveTriangleCover (3 ^ k) := by
  let : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by norm_num)⟩
  obtain ⟨F, hFU, hFR⟩ := Prime3.power_three_uniform_triangle_cover hk (by
    intro w hw
    have hred : primePowerReduction 3 k hk w = 1 := by
      simpa [Prime3.red, primePowerReduction] using hw
    apply isSquare_primePower_of_reduction
      (p := 3) (k := k) (by norm_num) (by norm_num) hk w
    · rw [hred]
      exact one_ne_zero
    · rw [hred]
      exact ⟨1, by simp⟩)
  exact ⟨pow_ne_zero _ (by norm_num), 2 * 3 ^ (k - 1), by positivity,
    F, hFU, hFR⟩

/-! ## The exceptional prime five -/

namespace Prime5

section AbstractFivePowerCover

variable {V : Type*} [DecidableEq V] [AddCommGroup V]

def mainMap (u x : V) : Fin 3 → V
  | 0 => u
  | 1 => x
  | 2 => -x

def loopMap (y : V) : Fin 3 → V := fun _ => y

def basicFamily (N Q : Finset V) : Multiset (Fin 3 → V) :=
  (N ×ˢ Q).val.map fun p => mainMap p.1 p.2

def coverFamily (N Q R : Finset V) (t : ℕ) : Multiset (Fin 3 → V) :=
  3 • basicFamily N Q +
    R.val.bind (fun y => Multiset.replicate (2 * t) (loopMap y))

theorem fiberCard_mainMap (u x z : V) :
    fiberCard (mainMap u x) z =
      (if u = z then 1 else 0) + (if x = z then 1 else 0) +
        (if -x = z then 1 else 0) := by
  rw [fiberCard, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_three]
  simp [mainMap]
  rfl

omit [AddCommGroup V] in
theorem fiberCard_loopMap (y z : V) :
    fiberCard (loopMap y) z = if y = z then 3 else 0 := by
  by_cases h : y = z <;> simp [fiberCard, loopMap, h]

theorem coverMultiplicity_basicFamily (N Q : Finset V) (z : V) :
    coverMultiplicity (basicFamily N Q) z =
      (if z ∈ N then Q.card else 0) +
      (if z ∈ Q then N.card else 0) +
      (if -z ∈ Q then N.card else 0) := by
  classical
  unfold coverMultiplicity basicFamily
  rw [Multiset.map_map]
  change (∑ p ∈ N ×ˢ Q, fiberCard (mainMap p.1 p.2) z) = _
  rw [Finset.sum_product]
  simp_rw [fiberCard_mainMap]
  simp only [Finset.sum_add_distrib]
  by_cases hn : z ∈ N <;> by_cases hq : z ∈ Q <;>
    by_cases hm : -z ∈ Q <;> simp [hn, hq, hm, neg_eq_iff_eq_neg]

omit [AddCommGroup V] in
theorem coverMultiplicity_loopFamily (R : Finset V) (t : ℕ) (z : V) :
    coverMultiplicity
        (R.val.bind (fun y => Multiset.replicate (2 * t) (loopMap y))) z =
      if z ∈ R then 6 * t else 0 := by
  classical
  simp only [coverMultiplicity, Multiset.map_bind, Multiset.sum_bind,
    Multiset.map_replicate, Multiset.sum_replicate, fiberCard_loopMap]
  by_cases hz : z ∈ R
  · simp [hz, mul_assoc, mul_comm, mul_left_comm]
  · simp [hz]

theorem coverMultiplicity_coverFamily (N Q R : Finset V) (t : ℕ) (z : V) :
    coverMultiplicity (coverFamily N Q R t) z =
      3 * ((if z ∈ N then Q.card else 0) +
        (if z ∈ Q then N.card else 0) +
        (if -z ∈ Q then N.card else 0)) +
      (if z ∈ R then 6 * t else 0) := by
  classical
  change
    (Multiset.map (fun f => fiberCard f z)
      (3 • basicFamily N Q +
        R.val.bind (fun y => Multiset.replicate (2 * t) (loopMap y)))).sum = _
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul]
  change 3 * coverMultiplicity (basicFamily N Q) z +
    coverMultiplicity
      (R.val.bind (fun y => Multiset.replicate (2 * t) (loopMap y))) z = _
  rw [coverMultiplicity_basicFamily, coverMultiplicity_loopFamily]

theorem coverFamily_uniform
    (N Q R : Finset V) (t : ℕ)
    (hN : N.card = t) (hQ : Q.card = 2 * t)
    (hpart : ∀ z : V, z ∈ N ∨ z ∈ Q ∨ z ∈ R)
    (hNQ : Disjoint N Q) (hNR : Disjoint N R) (hQR : Disjoint Q R)
    (hnegQ : ∀ z : V, -z ∈ Q ↔ z ∈ Q) :
    UniformCover (coverFamily N Q R t) (6 * t) := by
  intro z
  rw [coverMultiplicity_coverFamily, hN, hQ]
  rcases hpart z with hzN | hzQ | hzR
  · have hzQ : z ∉ Q := fun hz => Finset.disjoint_left.mp hNQ hzN hz
    have hzR : z ∉ R := fun hz => Finset.disjoint_left.mp hNR hzN hz
    have hneg : -z ∉ Q := by simpa [hnegQ] using hzQ
    simp [hzN, hzQ, hzR, hneg]
    omega
  · have hzN : z ∉ N := fun hz => Finset.disjoint_left.mp hNQ hz hzQ
    have hzR : z ∉ R := fun hz => Finset.disjoint_left.mp hQR hzQ hz
    have hneg : -z ∈ Q := (hnegQ z).2 hzQ
    simp [hzN, hzQ, hzR, hneg]
    omega
  · have hzN : z ∉ N := fun hz => Finset.disjoint_left.mp hNR hz hzR
    have hzQ : z ∉ Q := fun hz => Finset.disjoint_left.mp hQR hz hzR
    have hneg : -z ∉ Q := by simpa [hnegQ] using hzQ
    simp [hzN, hzQ, hzR, hneg]

omit [DecidableEq V] in
theorem coverFamily_isRelCover
    (N Q R : Finset V) (S : V → V → Prop)
    (hmain : ∀ u ∈ N, ∀ x ∈ Q, RelHom K3Rel S (mainMap u x))
    (hloop : ∀ y ∈ R, RelHom K3Rel S (loopMap y)) :
    IsRelCover K3Rel S (coverFamily N Q R t) := by
  intro f hf
  simp only [coverFamily, Multiset.mem_add, Multiset.mem_nsmul,
    basicFamily, Multiset.mem_map, Finset.mem_product, Finset.mem_val,
    Multiset.mem_bind, Multiset.mem_replicate] at hf
  rcases hf with ⟨_, p, hp, rfl⟩ | ⟨y, hy, _, rfl⟩
  · exact hmain p.1 hp.1 p.2 hp.2
  · exact hloop y hy

end AbstractFivePowerCover

def reduction (k : ℕ) : ZMod (5 ^ (k + 1)) →+* ZMod 5 :=
  ZMod.castHom (by simp [pow_succ]) (ZMod 5)

def fiber (k : ℕ) (a : ZMod 5) : Finset (ZMod (5 ^ (k + 1))) :=
  Finset.univ.filter fun z => reduction k z = a

theorem reduction_surjective (k : ℕ) : Function.Surjective (reduction k) := by
  exact ZMod.castHom_surjective (by simp [pow_succ])

theorem fiber_card (k : ℕ) (a : ZMod 5) :
    (fiber k a).card = 5 ^ k := by
  classical
  have hsame : ∀ b : ZMod 5, (fiber k b).card = (fiber k a).card := by
    intro b
    exact AddMonoidHom.card_fiber_eq_of_mem_range (reduction k).toAddMonoidHom
      (reduction_surjective k b) (reduction_surjective k a)
  have hsum :
      Fintype.card (ZMod (5 ^ (k + 1))) =
        ∑ b : ZMod 5, (fiber k b).card := by
    rw [← Finset.card_univ]
    apply Finset.card_eq_sum_card_fiberwise
    intro z hz
    simp
  rw [ZMod.card] at hsum
  simp_rw [hsame] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ : Finset (ZMod 5)).card = 5 := by simp
  rw [hcard] at hsum
  have hp : 5 ^ (k + 1) = 5 * 5 ^ k := by simp [pow_succ, Nat.mul_comm]
  omega

theorem fiber_disjoint (k : ℕ) {a b : ZMod 5} (hab : a ≠ b) :
    Disjoint (fiber k a) (fiber k b) := by
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hza hzb
  exact hab (hza.symm.trans hzb)

def nonunitResidues (k : ℕ) : Finset (ZMod (5 ^ (k + 1))) :=
  fiber k 0

def squareUnitResidues (k : ℕ) : Finset (ZMod (5 ^ (k + 1))) :=
  fiber k 1 ∪ fiber k 4

def nonsquareUnitResidues (k : ℕ) : Finset (ZMod (5 ^ (k + 1))) :=
  fiber k 2 ∪ fiber k 3

theorem nonunitResidues_card (k : ℕ) :
    (nonunitResidues k).card = 5 ^ k := fiber_card k 0

theorem squareUnitResidues_card (k : ℕ) :
    (squareUnitResidues k).card = 2 * 5 ^ k := by
  rw [squareUnitResidues, Finset.card_union_of_disjoint
      (fiber_disjoint k (by decide : (1 : ZMod 5) ≠ 4)),
    fiber_card, fiber_card]
  omega

theorem residue_partition (k : ℕ) (z : ZMod (5 ^ (k + 1))) :
    z ∈ nonunitResidues k ∨ z ∈ squareUnitResidues k ∨
      z ∈ nonsquareUnitResidues k := by
  have hcases : ∀ r : ZMod 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    decide
  rcases hcases (reduction k z) with h | h | h | h | h
  · exact Or.inl (by simpa [nonunitResidues, fiber] using h)
  · exact Or.inr (Or.inl (by simp [squareUnitResidues, fiber, h]))
  · exact Or.inr (Or.inr (by simp [nonsquareUnitResidues, fiber, h]))
  · exact Or.inr (Or.inr (by simp [nonsquareUnitResidues, fiber, h]))
  · exact Or.inr (Or.inl (by simp [squareUnitResidues, fiber, h]))

theorem residue_disjoint_NQ (k : ℕ) :
    Disjoint (nonunitResidues k) (squareUnitResidues k) := by
  rw [nonunitResidues, squareUnitResidues, Finset.disjoint_union_right]
  exact ⟨fiber_disjoint k (by decide : (0 : ZMod 5) ≠ 1),
    fiber_disjoint k (by decide : (0 : ZMod 5) ≠ 4)⟩

theorem residue_disjoint_NR (k : ℕ) :
    Disjoint (nonunitResidues k) (nonsquareUnitResidues k) := by
  rw [nonunitResidues, nonsquareUnitResidues, Finset.disjoint_union_right]
  exact ⟨fiber_disjoint k (by decide : (0 : ZMod 5) ≠ 2),
    fiber_disjoint k (by decide : (0 : ZMod 5) ≠ 3)⟩

theorem residue_disjoint_QR (k : ℕ) :
    Disjoint (squareUnitResidues k) (nonsquareUnitResidues k) := by
  rw [squareUnitResidues, nonsquareUnitResidues, Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨fiber_disjoint k (by decide : (1 : ZMod 5) ≠ 2),
      fiber_disjoint k (by decide : (1 : ZMod 5) ≠ 3)⟩,
    ⟨fiber_disjoint k (by decide : (4 : ZMod 5) ≠ 2),
      fiber_disjoint k (by decide : (4 : ZMod 5) ≠ 3)⟩⟩

theorem neg_mem_squareUnitResidues_iff (k : ℕ)
    (z : ZMod (5 ^ (k + 1))) :
    -z ∈ squareUnitResidues k ↔ z ∈ squareUnitResidues k := by
  simp only [squareUnitResidues, fiber, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [map_neg]
  change (-reduction k z = (1 : ZMod 5) ∨ -reduction k z = (4 : ZMod 5)) ↔
    (reduction k z = (1 : ZMod 5) ∨ reduction k z = (4 : ZMod 5))
  have h : ∀ r : ZMod 5, (-r = 1 ∨ -r = 4) ↔ (r = 1 ∨ r = 4) := by decide
  exact h _

def UnitSquareLift (k : ℕ) : Prop :=
  ∀ z : ZMod (5 ^ (k + 1)), reduction k z ≠ 0 →
    IsSquare (reduction k z) → IsSquare z

theorem unitSquareLift (k : ℕ) : UnitSquareLift k := by
  intro z hz0 hsq
  apply isSquare_primePower_of_reduction
    (p := 5) (k := k + 1) (by norm_num) (by norm_num) (by omega) z
  · simpa [reduction, primePowerReduction] using hz0
  · simpa [reduction, primePowerReduction] using hsq

theorem squareSumRel_of_reduction_square {k : ℕ} (hLift : UnitSquareLift k)
    (a b : ZMod (5 ^ (k + 1)))
    (hne : reduction k (a + b) ≠ 0)
    (hsq : IsSquare (reduction k (a + b))) :
    SquareSumRel (5 ^ (k + 1)) a b := by
  rcases hLift (a + b) hne hsq with ⟨w, hw⟩
  exact ⟨w, by simpa [pow_two] using hw.symm⟩

theorem mainMap_isRelHom {k : ℕ} (hLift : UnitSquareLift k)
    {u x : ZMod (5 ^ (k + 1))} (hu : u ∈ nonunitResidues k)
    (hx : x ∈ squareUnitResidues k) :
    RelHom K3Rel (SquareSumRel (5 ^ (k + 1))) (mainMap u x) := by
  simp only [nonunitResidues, squareUnitResidues, fiber, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union] at hu hx
  have hplus : SquareSumRel (5 ^ (k + 1)) u x := by
    apply squareSumRel_of_reduction_square hLift
    · simp only [map_add, hu, zero_add]
      rcases hx with hx | hx <;> rw [hx] <;> decide
    · simp only [map_add, hu, zero_add]
      rcases hx with hx | hx <;> rw [hx] <;> decide
  have hminus : SquareSumRel (5 ^ (k + 1)) u (-x) := by
    apply squareSumRel_of_reduction_square hLift
    · simp only [map_add, map_neg, hu, zero_add]
      rcases hx with hx | hx <;> rw [hx] <;> decide
    · simp only [map_add, map_neg, hu, zero_add]
      rcases hx with hx | hx <;> rw [hx] <;> decide
  have hzero : SquareSumRel (5 ^ (k + 1)) x (-x) := ⟨0, by simp⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [K3Rel] at hij
  all_goals simp only [mainMap]
  · exact hplus
  · exact hminus
  · exact squareSumRel_comm.mpr hplus
  · exact hzero
  · exact squareSumRel_comm.mpr hminus
  · exact squareSumRel_comm.mpr hzero

theorem loopMap_isRelHom {k : ℕ} (hLift : UnitSquareLift k)
    {y : ZMod (5 ^ (k + 1))} (hy : y ∈ nonsquareUnitResidues k) :
    RelHom K3Rel (SquareSumRel (5 ^ (k + 1))) (loopMap y) := by
  simp only [nonsquareUnitResidues, fiber, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy
  intro i j hij
  apply squareSumRel_of_reduction_square hLift
  · simp only [loopMap, map_add]
    rcases hy with hy | hy <;> rw [hy] <;> decide
  · simp only [loopMap, map_add]
    rcases hy with hy | hy <;> rw [hy] <;> decide

theorem power_five_uniform_relCover (k : ℕ) :
    ∃ F : Multiset (Fin 3 → ZMod (5 ^ (k + 1))),
      UniformCover F (6 * 5 ^ k) ∧
        IsRelCover K3Rel (SquareSumRel (5 ^ (k + 1))) F := by
  let F := coverFamily (nonunitResidues k) (squareUnitResidues k)
    (nonsquareUnitResidues k) (5 ^ k)
  refine ⟨F, ?_, ?_⟩
  · exact coverFamily_uniform _ _ _ _ (nonunitResidues_card k)
      (squareUnitResidues_card k) (residue_partition k)
      (residue_disjoint_NQ k) (residue_disjoint_NR k)
      (residue_disjoint_QR k) (neg_mem_squareUnitResidues_iff k)
  · exact coverFamily_isRelCover _ _ _ _
      (fun u hu x hx => mainMap_isRelHom (unitSquareLift k) hu hx)
      (fun y hy => loopMap_isRelHom (unitSquareLift k) hy)

end Prime5

theorem fivePower_hasPositiveTriangleCover {k : ℕ} (hk : 0 < k) :
    HasPositiveTriangleCover (5 ^ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨F, hFU, hFR⟩ := Prime5.power_five_uniform_relCover j
  exact ⟨pow_ne_zero _ (by norm_num), 6 * 5 ^ j, by positivity, F, hFU, hFR⟩

/-! ## Uniform unit supplements for prime powers p^k, p ≥ 7 -/

theorem finiteField_isSquare_mul_iff
    {F : Type*} [Field F] [Finite F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  constructor
  · intro hab
    constructor
    · intro haSq
      have h := hab.mul haSq.inv
      have heq : a * b * a⁻¹ = b := by
        rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      rwa [heq] at h
    · intro hbSq
      have h := hab.mul hbSq.inv
      have heq : a * b * b⁻¹ = a := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
      rwa [heq] at h
  · intro hsame
    by_cases haSq : IsSquare a
    · exact haSq.mul (hsame.mp haSq)
    · have hbSq : ¬IsSquare b := by
        intro h
        exact haSq (hsame.mpr h)
      apply (quadraticChar_one_iff_isSquare (mul_ne_zero ha hb)).mp
      rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr haSq,
        quadraticChar_neg_one_iff_not_isSquare.mpr hbSq]
      norm_num

theorem isSquare_mul_inv_iff_of_isSquare
    {G : Type*} [CommGroup G] (x t : G) (ht : IsSquare t) :
    IsSquare (x * t⁻¹) ↔ IsSquare x := by
  constructor
  · intro h
    have := h.mul ht
    simpa [mul_assoc] using this
  · intro h
    exact h.mul ht.inv

theorem isSquare_coe_unit_iff
    {R : Type*} [CommMonoid R] (u : Rˣ) :
    IsSquare (u : R) ↔ IsSquare u := by
  constructor
  · rintro ⟨r, hr⟩
    have hrUnit : IsUnit r := by
      apply isUnit_of_mul_isUnit_left
      rw [← hr]
      exact u.isUnit
    refine ⟨hrUnit.unit, Units.ext ?_⟩
    simp only [Units.val_mul, IsUnit.unit_spec]
    exact hr
  · exact fun h => h.map (Units.coeHom R)

noncomputable def primePowerReductionUnit (p k : ℕ) (hk : 0 < k) :
    (ZMod (p ^ k))ˣ →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self p hk.ne')

theorem primePowerReductionUnit_coe
    (p k : ℕ) (hk : 0 < k) [NeZero (p ^ k)] (u : (ZMod (p ^ k))ˣ) :
    ((primePowerReductionUnit p k hk u : (ZMod p)ˣ) : ZMod p) =
      primePowerReduction p k hk (u : ZMod (p ^ k)) := by
  simp [primePowerReductionUnit, primePowerReduction, ZMod.unitsMap_val,
    ZMod.castHom_apply]

theorem isSquare_unit_primePower_iff_reduction
    {p k : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (u : (ZMod (p ^ k))ˣ) :
    IsSquare u ↔ IsSquare (primePowerReductionUnit p k hk u) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · exact fun h => h.map (primePowerReductionUnit p k hk)
  · intro h
    apply (isSquare_coe_unit_iff u).mp
    apply isSquare_primePower_of_reduction hp hpodd hk
    · rw [← primePowerReductionUnit_coe]
      exact Units.ne_zero _
    · rw [← primePowerReductionUnit_coe]
      exact (isSquare_coe_unit_iff _).mpr h

theorem isSquare_unit_primePower_mul_iff
    {p k : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (a b : (ZMod (p ^ k))ˣ) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [isSquare_unit_primePower_iff_reduction hp hpodd hk,
    isSquare_unit_primePower_iff_reduction hp hpodd hk,
    isSquare_unit_primePower_iff_reduction hp hpodd hk, map_mul]
  rw [← isSquare_coe_unit_iff, ← isSquare_coe_unit_iff, ← isSquare_coe_unit_iff]
  simp only [Units.val_mul]
  exact finiteField_isSquare_mul_iff (Units.ne_zero _) (Units.ne_zero _)

theorem isSquare_unit_mul_inv_iff_not
    {p k : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (x t : (ZMod (p ^ k))ˣ) (ht : ¬IsSquare t) :
    IsSquare (x * t⁻¹) ↔ ¬IsSquare x := by
  rw [isSquare_unit_primePower_mul_iff hp hpodd hk, isSquare_inv]
  simp [ht]

theorem isSquare_unit_inv_mul_iff_of_isSquare
    {G : Type*} [CommGroup G] (x t : G) (ht : IsSquare t) :
    IsSquare (t⁻¹ * x) ↔ IsSquare x := by
  simpa [mul_comm] using isSquare_mul_inv_iff_of_isSquare x t ht

theorem isSquare_unit_inv_mul_iff_not
    {p k : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (x t : (ZMod (p ^ k))ˣ) (ht : ¬IsSquare t) :
    IsSquare (t⁻¹ * x) ↔ ¬IsSquare x := by
  simpa [mul_comm] using isSquare_unit_mul_inv_iff_not hp hpodd hk x t ht

theorem exists_unit_sq_ne_one_neg_one
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ w : (ZMod p)ˣ, w ^ 2 ≠ 1 ∧ w ^ 2 ≠ -1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  classical
  let bad : Finset (ZMod p)ˣ := Finset.univ.filter fun w => w ^ 2 = 1 ∨ w ^ 2 = -1
  have hbadcard : bad.card ≤ 4 := by
    by_cases hi : ∃ i : (ZMod p)ˣ, i ^ 2 = -1
    · rcases hi with ⟨i, hi⟩
      have hsub : bad ⊆ {1, -1, i, -i} := by
        intro w hw
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hw with h | h
        · have hsq : w ^ 2 = (1 : (ZMod p)ˣ) ^ 2 := by simpa using h
          rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have hsq : w ^ 2 = i ^ 2 := h.trans hi.symm
          rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hwi | hwi
          · exact Or.inr (Or.inr (Or.inl hwi))
          · exact Or.inr (Or.inr (Or.inr hwi))
      calc
        bad.card ≤ ({1, -1, i, -i} : Finset (ZMod p)ˣ).card := Finset.card_le_card hsub
        _ ≤ 4 := by
          have h1 := Finset.card_insert_le (1 : (ZMod p)ˣ) {-1, i, -i}
          have h2 := Finset.card_insert_le (-1 : (ZMod p)ˣ) {i, -i}
          have h3 := Finset.card_insert_le i ({-i} : Finset (ZMod p)ˣ)
          simp only [Finset.card_singleton] at h1 h2 h3
          omega
    · have hsub : bad ⊆ {1, -1} := by
        intro w hw
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hw with h | h
        · have hsq : w ^ 2 = (1 : (ZMod p)ˣ) ^ 2 := by simpa using h
          exact Units.sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · exact False.elim (hi ⟨w, h⟩)
      calc
        bad.card ≤ ({1, -1} : Finset (ZMod p)ˣ).card := Finset.card_le_card hsub
        _ ≤ 4 := by
          have h1 := Finset.card_insert_le (1 : (ZMod p)ˣ) {-1}
          simp only [Finset.card_singleton] at h1
          omega
  have hnot : ¬(Finset.univ : Finset (ZMod p)ˣ) ⊆ bad := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hle
    omega
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨w, hwuniv, hwbad⟩
  refine ⟨w, ?_⟩
  simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] using hwbad

theorem isUnit_primePower_of_reduction_ne_zero
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ZMod (p ^ k))
    (hx : primePowerReduction p k hk x ≠ 0) : IsUnit x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  intro hdiv
  apply hx
  unfold primePowerReduction
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff x.val p).2 hdiv

theorem exists_nonzero_square_with_square_one_add
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ a : ZMod p, a ≠ 0 ∧ 1 + a ≠ 0 ∧ IsSquare a ∧ IsSquare (1 + a) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  rcases exists_unit_sq_ne_one_neg_one hp hp7 with ⟨w, hw1, hwm1⟩
  let wr : ZMod p := w
  let x : ZMod p := (wr - wr⁻¹) / 2
  let y : ZMod p := (wr + wr⁻¹) / 2
  have hp2 : p ≠ 2 := by omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hple : p ≤ 2 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hwr : wr ≠ 0 := Units.ne_zero w
  have hx : x ≠ 0 := by
    intro hx0
    have hnum : wr - wr⁻¹ = 0 := by
      apply (div_eq_zero_iff).mp hx0 |>.resolve_right htwo
    have heq : wr = wr⁻¹ := sub_eq_zero.mp hnum
    apply hw1
    apply Units.ext
    change wr ^ 2 = (1 : ZMod p)
    calc
      wr ^ 2 = wr * wr := pow_two wr
      _ = wr * wr⁻¹ := congrArg (fun z => wr * z) heq
      _ = 1 := mul_inv_cancel₀ hwr
  have hy : y ≠ 0 := by
    intro hy0
    have hnum : wr + wr⁻¹ = 0 := by
      apply (div_eq_zero_iff).mp hy0 |>.resolve_right htwo
    have heq : wr = -wr⁻¹ := eq_neg_of_add_eq_zero_left hnum
    apply hwm1
    apply Units.ext
    change wr ^ 2 = (-1 : ZMod p)
    calc
      wr ^ 2 = wr * wr := pow_two wr
      _ = wr * (-wr⁻¹) := congrArg (fun z => wr * z) heq
      _ = -1 := by rw [mul_neg, mul_inv_cancel₀ hwr]
  have hyx : y ^ 2 = 1 + x ^ 2 := by
    dsimp only [x, y]
    field_simp
    ring
  refine ⟨x ^ 2, pow_ne_zero 2 hx, ?_, IsSquare.sq x, ?_⟩
  · rw [← hyx]
    exact pow_ne_zero 2 hy
  · rw [← hyx]
    exact IsSquare.sq y

section Orbit

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

def squareUnitFinset : Finset Rˣ :=
  Finset.univ.filter fun u => IsSquare u

def unitOrbit (tau : Fin 3 → Rˣ) : Multiset (Fin 3 → R) :=
  squareUnitFinset.val.map fun (u : Rˣ) i => ((u * tau i : Rˣ) : R)

def unitConstOrbit (c : Rˣ) : Multiset (Fin 3 → R) :=
  squareUnitFinset.val.map fun (u : Rˣ) _ => ((c * u : Rˣ) : R)

theorem rootedMultiplicity_unitOrbit (tau : Fin 3 → Rˣ) (i : Fin 3) (x : R) :
    rootedMultiplicity (unitOrbit tau) i x =
      ((squareUnitFinset : Finset Rˣ).filter fun u => ((u * tau i : Rˣ) : R) = x).card := by
  rw [rootedMultiplicity, unitOrbit, Multiset.filter_map]
  simp only [Multiset.card_map]
  change (Multiset.filter (fun u : Rˣ => ((u * tau i : Rˣ) : R) = x)
      squareUnitFinset.val).card =
    (((squareUnitFinset : Finset Rˣ).filter fun u => ((u * tau i : Rˣ) : R) = x).val).card
  rfl

theorem rootedMultiplicity_unitOrbit_coe (tau : Fin 3 → Rˣ) (i : Fin 3) (x : Rˣ) :
    rootedMultiplicity (unitOrbit tau) i (x : R) =
      if IsSquare (x * (tau i)⁻¹) then 1 else 0 := by
  rw [rootedMultiplicity_unitOrbit]
  classical
  let u : Rˣ := x * (tau i)⁻¹
  change ((squareUnitFinset : Finset Rˣ).filter fun z =>
      ((z * tau i : Rˣ) : R) = (x : R)).card = if IsSquare u then 1 else 0
  by_cases hu : IsSquare u
  · rw [if_pos hu]
    have hset : ((squareUnitFinset : Finset Rˣ).filter fun z =>
        ((z * tau i : Rˣ) : R) = (x : R)) = {u} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        squareUnitFinset, u]
      constructor
      · intro h
        apply Units.ext
        have heq := congrArg (fun y : R => y * (((tau i)⁻¹ : Rˣ) : R)) h.2
        simpa [u, mul_assoc] using heq
      · intro h
        subst z
        refine ⟨hu, ?_⟩
        simp [mul_assoc]
    rw [hset]
    simp
  · rw [if_neg hu]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro z h
    simp only [Finset.mem_filter, squareUnitFinset, Finset.mem_univ, true_and] at h
    apply hu
    have hz : z = u := by
      apply Units.ext
      have heq := congrArg (fun y : R => y * (((tau i)⁻¹ : Rˣ) : R)) h.2
      simpa [u, mul_assoc] using heq
    simpa [hz] using h.1

theorem rootedMultiplicity_unitConstOrbit_coe (c : Rˣ) (i : Fin 3) (x : Rˣ) :
    rootedMultiplicity (unitConstOrbit c) i (x : R) =
      if IsSquare (c⁻¹ * x) then 1 else 0 := by
  have hrewrite : unitConstOrbit c = unitOrbit (fun _ => c) := by
    apply Multiset.map_congr rfl
    intro u hu
    funext j
    simp [mul_comm]
  rw [hrewrite, rootedMultiplicity_unitOrbit_coe]
  congr 2
  simp [mul_comm]

theorem rootedMultiplicity_unitOrbit_nonunit (tau : Fin 3 → Rˣ) (i : Fin 3) (x : R)
    (hx : ¬IsUnit x) : rootedMultiplicity (unitOrbit tau) i x = 0 := by
  rw [rootedMultiplicity_unitOrbit]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  simp only [Finset.mem_filter] at hu
  apply hx
  rw [← hu.2]
  exact (u * tau i).isUnit

theorem rootedMultiplicity_unitConstOrbit_nonunit (c : Rˣ) (i : Fin 3) (x : R)
    (hx : ¬IsUnit x) : rootedMultiplicity (unitConstOrbit c) i x = 0 := by
  have hrewrite : unitConstOrbit c = unitOrbit (fun _ => c) := by
    apply Multiset.map_congr rfl
    intro u hu
    funext j
    simp [mul_comm]
  rw [hrewrite]
  exact rootedMultiplicity_unitOrbit_nonunit _ _ _ hx

omit [CommRing R] [Fintype R] in
theorem rootedMultiplicity_add (F G : Multiset (Fin 3 → R)) (i : Fin 3) (x : R) :
    rootedMultiplicity (F + G) i x =
      rootedMultiplicity F i x + rootedMultiplicity G i x := by
  simp [rootedMultiplicity]

def orbitSixCover (tau : Fin 3 → Rˣ) (c : Rˣ) : Multiset (Fin 3 → R) :=
  unitOrbit tau + unitOrbit tau + unitOrbit tau + unitConstOrbit c

def orbitThreeCover (tau : Fin 3 → Rˣ) (c : Rˣ) : Multiset (Fin 3 → R) :=
  unitOrbit tau + unitConstOrbit c

theorem orbitSixCover_unit
    (tau : Fin 3 → Rˣ) (c x : Rˣ)
    (h0 : IsSquare (x * (tau 0)⁻¹) ↔ ¬IsSquare x)
    (h1 : IsSquare (x * (tau 1)⁻¹) ↔ IsSquare x)
    (h2 : IsSquare (x * (tau 2)⁻¹) ↔ IsSquare x)
    (hc : IsSquare (c⁻¹ * x) ↔ ¬IsSquare x) :
    coverMultiplicity (orbitSixCover tau c) (x : R) = 6 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp only [orbitSixCover, rootedMultiplicity_add]
  rw [Fin.sum_univ_three]
  by_cases hx : IsSquare x <;>
    simp [rootedMultiplicity_unitOrbit_coe, rootedMultiplicity_unitConstOrbit_coe,
      h0, h1, h2, hc, hx]

theorem orbitSixCover_unit_alt
    (tau : Fin 3 → Rˣ) (c x : Rˣ)
    (h0 : IsSquare (x * (tau 0)⁻¹) ↔ IsSquare x)
    (h1 : IsSquare (x * (tau 1)⁻¹) ↔ ¬IsSquare x)
    (h2 : IsSquare (x * (tau 2)⁻¹) ↔ ¬IsSquare x)
    (hc : IsSquare (c⁻¹ * x) ↔ IsSquare x) :
    coverMultiplicity (orbitSixCover tau c) (x : R) = 6 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp only [orbitSixCover, rootedMultiplicity_add]
  rw [Fin.sum_univ_three]
  by_cases hx : IsSquare x <;>
    simp [rootedMultiplicity_unitOrbit_coe, rootedMultiplicity_unitConstOrbit_coe,
      h0, h1, h2, hc, hx]

theorem orbitSixCover_nonunit (tau : Fin 3 → Rˣ) (c : Rˣ) (x : R)
    (hx : ¬IsUnit x) : coverMultiplicity (orbitSixCover tau c) x = 0 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp [orbitSixCover, rootedMultiplicity_add,
    rootedMultiplicity_unitOrbit_nonunit _ _ _ hx,
    rootedMultiplicity_unitConstOrbit_nonunit _ _ _ hx]

theorem orbitThreeCover_unit
    (tau : Fin 3 → Rˣ) (c x : Rˣ)
    (h0 : IsSquare (x * (tau 0)⁻¹) ↔ IsSquare x)
    (h1 : IsSquare (x * (tau 1)⁻¹) ↔ IsSquare x)
    (h2 : IsSquare (x * (tau 2)⁻¹) ↔ IsSquare x)
    (hc : IsSquare (c⁻¹ * x) ↔ ¬IsSquare x) :
    coverMultiplicity (orbitThreeCover tau c) (x : R) = 3 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp only [orbitThreeCover, rootedMultiplicity_add]
  rw [Fin.sum_univ_three]
  by_cases hx : IsSquare x <;>
    simp [rootedMultiplicity_unitOrbit_coe, rootedMultiplicity_unitConstOrbit_coe,
      h0, h1, h2, hc, hx]

theorem orbitThreeCover_unit_alt
    (tau : Fin 3 → Rˣ) (c x : Rˣ)
    (h0 : IsSquare (x * (tau 0)⁻¹) ↔ ¬IsSquare x)
    (h1 : IsSquare (x * (tau 1)⁻¹) ↔ ¬IsSquare x)
    (h2 : IsSquare (x * (tau 2)⁻¹) ↔ ¬IsSquare x)
    (hc : IsSquare (c⁻¹ * x) ↔ IsSquare x) :
    coverMultiplicity (orbitThreeCover tau c) (x : R) = 3 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp only [orbitThreeCover, rootedMultiplicity_add]
  rw [Fin.sum_univ_three]
  by_cases hx : IsSquare x <;>
    simp [rootedMultiplicity_unitOrbit_coe, rootedMultiplicity_unitConstOrbit_coe,
      h0, h1, h2, hc, hx]

theorem orbitThreeCover_nonunit (tau : Fin 3 → Rˣ) (c : Rˣ) (x : R)
    (hx : ¬IsUnit x) : coverMultiplicity (orbitThreeCover tau c) x = 0 := by
  rw [coverMultiplicity_eq_sum_rootedMultiplicity]
  simp [orbitThreeCover, rootedMultiplicity_add,
    rootedMultiplicity_unitOrbit_nonunit _ _ _ hx,
    rootedMultiplicity_unitConstOrbit_nonunit _ _ _ hx]

def UnitSupplement (F : Multiset (Fin 3 → R)) (D : ℕ) : Prop :=
  ∀ x, coverMultiplicity F x = if IsUnit x then D else 0

theorem orbitSixCover_unitSupplement
    (tau : Fin 3 → Rˣ) (c : Rˣ)
    (h0 : ∀ x : Rˣ, IsSquare (x * (tau 0)⁻¹) ↔ ¬IsSquare x)
    (h1 : ∀ x : Rˣ, IsSquare (x * (tau 1)⁻¹) ↔ IsSquare x)
    (h2 : ∀ x : Rˣ, IsSquare (x * (tau 2)⁻¹) ↔ IsSquare x)
    (hc : ∀ x : Rˣ, IsSquare (c⁻¹ * x) ↔ ¬IsSquare x) :
    UnitSupplement (orbitSixCover tau c) 6 := by
  intro x
  by_cases hx : IsUnit x
  · rw [if_pos hx]
    rcases hx with ⟨u, rfl⟩
    exact orbitSixCover_unit tau c u (h0 u) (h1 u) (h2 u) (hc u)
  · rw [if_neg hx]
    exact orbitSixCover_nonunit tau c x hx

theorem orbitSixCover_unitSupplement_alt
    (tau : Fin 3 → Rˣ) (c : Rˣ)
    (h0 : ∀ x : Rˣ, IsSquare (x * (tau 0)⁻¹) ↔ IsSquare x)
    (h1 : ∀ x : Rˣ, IsSquare (x * (tau 1)⁻¹) ↔ ¬IsSquare x)
    (h2 : ∀ x : Rˣ, IsSquare (x * (tau 2)⁻¹) ↔ ¬IsSquare x)
    (hc : ∀ x : Rˣ, IsSquare (c⁻¹ * x) ↔ IsSquare x) :
    UnitSupplement (orbitSixCover tau c) 6 := by
  intro x
  by_cases hx : IsUnit x
  · rw [if_pos hx]
    rcases hx with ⟨u, rfl⟩
    exact orbitSixCover_unit_alt tau c u (h0 u) (h1 u) (h2 u) (hc u)
  · rw [if_neg hx]
    exact orbitSixCover_nonunit tau c x hx

theorem orbitThreeCover_unitSupplement
    (tau : Fin 3 → Rˣ) (c : Rˣ)
    (h0 : ∀ x : Rˣ, IsSquare (x * (tau 0)⁻¹) ↔ IsSquare x)
    (h1 : ∀ x : Rˣ, IsSquare (x * (tau 1)⁻¹) ↔ IsSquare x)
    (h2 : ∀ x : Rˣ, IsSquare (x * (tau 2)⁻¹) ↔ IsSquare x)
    (hc : ∀ x : Rˣ, IsSquare (c⁻¹ * x) ↔ ¬IsSquare x) :
    UnitSupplement (orbitThreeCover tau c) 3 := by
  intro x
  by_cases hx : IsUnit x
  · rw [if_pos hx]
    rcases hx with ⟨u, rfl⟩
    exact orbitThreeCover_unit tau c u (h0 u) (h1 u) (h2 u) (hc u)
  · rw [if_neg hx]
    exact orbitThreeCover_nonunit tau c x hx

theorem orbitThreeCover_unitSupplement_alt
    (tau : Fin 3 → Rˣ) (c : Rˣ)
    (h0 : ∀ x : Rˣ, IsSquare (x * (tau 0)⁻¹) ↔ ¬IsSquare x)
    (h1 : ∀ x : Rˣ, IsSquare (x * (tau 1)⁻¹) ↔ ¬IsSquare x)
    (h2 : ∀ x : Rˣ, IsSquare (x * (tau 2)⁻¹) ↔ ¬IsSquare x)
    (hc : ∀ x : Rˣ, IsSquare (c⁻¹ * x) ↔ IsSquare x) :
    UnitSupplement (orbitThreeCover tau c) 3 := by
  intro x
  by_cases hx : IsUnit x
  · rw [if_pos hx]
    rcases hx with ⟨u, rfl⟩
    exact orbitThreeCover_unit_alt tau c u (h0 u) (h1 u) (h2 u) (hc u)
  · rw [if_neg hx]
    exact orbitThreeCover_nonunit tau c x hx

theorem isRelHom_square_scale {m : ℕ} [NeZero m]
    (f : Fin 3 → ZMod m) (hf : RelHom K3Rel (SquareSumRel m) f)
    (u : ZMod m) (hu : IsSquare u) :
    RelHom K3Rel (SquareSumRel m) (fun i => u * f i) := by
  intro i j hij
  rcases hf hij with ⟨z, hz⟩
  rcases hu with ⟨w, rfl⟩
  refine ⟨w * z, ?_⟩
  rw [mul_pow, hz]
  ring

theorem unitOrbit_isRelCover {m : ℕ} [NeZero m]
    (tau : Fin 3 → (ZMod m)ˣ)
    (htau : RelHom K3Rel (SquareSumRel m) (fun i => (tau i : ZMod m))) :
    IsRelCover K3Rel (SquareSumRel m) (unitOrbit tau) := by
  intro f hf
  rw [unitOrbit, Multiset.mem_map] at hf
  rcases hf with ⟨u, hu, rfl⟩
  apply isRelHom_square_scale _ htau
  simp only [squareUnitFinset, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu
  exact hu.map (Units.coeHom (ZMod m))

theorem unitConstOrbit_two_isRelCover {m : ℕ} [NeZero m]
    (c : (ZMod m)ˣ) (hc : (c : ZMod m) = 2) :
    IsRelCover K3Rel (SquareSumRel m) (unitConstOrbit c) := by
  intro f hf
  rw [unitConstOrbit, Multiset.mem_map] at hf
  rcases hf with ⟨u, hu, rfl⟩
  apply const_isRelHom_of_isSquare_two_mul
  simp only [squareUnitFinset, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu
  rcases hu with ⟨w, hw⟩
  refine ⟨2 * (w : ZMod m), ?_⟩
  have hwu := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) hw
  simp only [Units.val_mul] at hwu
  change 2 * ((c : ZMod m) * (u : ZMod m)) =
    (2 * (w : ZMod m)) * (2 * (w : ZMod m))
  rw [hc, hwu]
  ring

theorem orbitSixCover_isRelCover {m : ℕ} [NeZero m]
    (tau : Fin 3 → (ZMod m)ˣ)
    (htau : RelHom K3Rel (SquareSumRel m) (fun i => (tau i : ZMod m)))
    (c : (ZMod m)ˣ) (hc : (c : ZMod m) = 2) :
    IsRelCover K3Rel (SquareSumRel m) (orbitSixCover tau c) := by
  intro f hf
  simp only [orbitSixCover, Multiset.mem_add] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact unitOrbit_isRelCover tau htau f hf
  · exact unitOrbit_isRelCover tau htau f hf
  · exact unitOrbit_isRelCover tau htau f hf
  · exact unitConstOrbit_two_isRelCover c hc f hf

theorem orbitThreeCover_isRelCover {m : ℕ} [NeZero m]
    (tau : Fin 3 → (ZMod m)ˣ)
    (htau : RelHom K3Rel (SquareSumRel m) (fun i => (tau i : ZMod m)))
    (c : (ZMod m)ˣ) (hc : (c : ZMod m) = 2) :
    IsRelCover K3Rel (SquareSumRel m) (orbitThreeCover tau c) := by
  intro f hf
  simp only [orbitThreeCover, Multiset.mem_add] at hf
  rcases hf with hf | hf
  · exact unitOrbit_isRelCover tau htau f hf
  · exact unitConstOrbit_two_isRelCover c hc f hf

theorem primePower_orbitSix_NQQ_N
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (tau : Fin 3 → (ZMod (p ^ k))ˣ)
    (htau : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))))
    (c : (ZMod (p ^ k))ˣ) (hcval : (c : ZMod (p ^ k)) = 2)
    (ht0 : ¬IsSquare (tau 0)) (ht1 : IsSquare (tau 1))
    (ht2 : IsSquare (tau 2)) (hc : ¬IsSquare c) :
    UnitSupplement (orbitSixCover tau c) 6 ∧
      IsRelCover K3Rel (SquareSumRel (p ^ k)) (orbitSixCover tau c) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨orbitSixCover_unitSupplement tau c ?_ ?_ ?_ ?_,
    orbitSixCover_isRelCover tau htau c hcval⟩
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 0) ht0
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 1) ht1
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 2) ht2
  · intro x
    exact isSquare_unit_inv_mul_iff_not hp hpodd hk x c hc

theorem primePower_orbitThree_QQQ_N
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (tau : Fin 3 → (ZMod (p ^ k))ˣ)
    (htau : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))))
    (c : (ZMod (p ^ k))ˣ) (hcval : (c : ZMod (p ^ k)) = 2)
    (ht0 : IsSquare (tau 0)) (ht1 : IsSquare (tau 1))
    (ht2 : IsSquare (tau 2)) (hc : ¬IsSquare c) :
    UnitSupplement (orbitThreeCover tau c) 3 ∧
      IsRelCover K3Rel (SquareSumRel (p ^ k)) (orbitThreeCover tau c) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨orbitThreeCover_unitSupplement tau c ?_ ?_ ?_ ?_,
    orbitThreeCover_isRelCover tau htau c hcval⟩
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 0) ht0
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 1) ht1
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 2) ht2
  · intro x
    exact isSquare_unit_inv_mul_iff_not hp hpodd hk x c hc

theorem primePower_orbitSix_QNN_Q
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (tau : Fin 3 → (ZMod (p ^ k))ˣ)
    (htau : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))))
    (c : (ZMod (p ^ k))ˣ) (hcval : (c : ZMod (p ^ k)) = 2)
    (ht0 : IsSquare (tau 0)) (ht1 : ¬IsSquare (tau 1))
    (ht2 : ¬IsSquare (tau 2)) (hc : IsSquare c) :
    UnitSupplement (orbitSixCover tau c) 6 ∧
      IsRelCover K3Rel (SquareSumRel (p ^ k)) (orbitSixCover tau c) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨orbitSixCover_unitSupplement_alt tau c ?_ ?_ ?_ ?_,
    orbitSixCover_isRelCover tau htau c hcval⟩
  · intro x
    exact isSquare_mul_inv_iff_of_isSquare x (tau 0) ht0
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 1) ht1
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 2) ht2
  · intro x
    exact isSquare_unit_inv_mul_iff_of_isSquare x c hc

theorem primePower_orbitThree_NNN_Q
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k)
    (tau : Fin 3 → (ZMod (p ^ k))ˣ)
    (htau : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))))
    (c : (ZMod (p ^ k))ˣ) (hcval : (c : ZMod (p ^ k)) = 2)
    (ht0 : ¬IsSquare (tau 0)) (ht1 : ¬IsSquare (tau 1))
    (ht2 : ¬IsSquare (tau 2)) (hc : IsSquare c) :
    UnitSupplement (orbitThreeCover tau c) 3 ∧
      IsRelCover K3Rel (SquareSumRel (p ^ k)) (orbitThreeCover tau c) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨orbitThreeCover_unitSupplement_alt tau c ?_ ?_ ?_ ?_,
    orbitThreeCover_isRelCover tau htau c hcval⟩
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 0) ht0
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 1) ht1
  · intro x
    exact isSquare_unit_mul_inv_iff_not hp hpodd hk x (tau 2) ht2
  · intro x
    exact isSquare_unit_inv_mul_iff_of_isSquare x c hc

theorem exists_primePower_unitSupplement_of_two_nonsquare
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 0 < k)
    (h2 : ¬IsSquare (2 : ZMod p)) :
    ∃ (F : Multiset (Fin 3 → ZMod (p ^ k))) (D : ℕ),
      0 < D ∧ UnitSupplement F D ∧
        IsRelCover K3Rel (SquareSumRel (p ^ k)) F := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p ≠ 2 := by omega
  rcases exists_nonzero_square_with_square_one_add hp hp7 with
    ⟨a, ha0, h1a0, haSq, h1aSq⟩
  obtain ⟨aq, haq⟩ := ZMod.castHom_surjective (dvd_pow_self p hk.ne') a
  have haqred : primePowerReduction p k hk aq = a := by
    simpa [primePowerReduction] using haq
  have h1aqred : primePowerReduction p k hk (1 + aq) = 1 + a := by
    rw [map_add, map_one, haqred]
  have haqUnit : IsUnit aq :=
    isUnit_primePower_of_reduction_ne_zero hp hk aq (haqred ▸ ha0)
  have h1aqUnit : IsUnit (1 + aq) :=
    isUnit_primePower_of_reduction_ne_zero hp hk (1 + aq) (h1aqred ▸ h1a0)
  have haqSq : IsSquare aq :=
    isSquare_primePower_of_reduction hp hpodd hk aq
      (haqred ▸ ha0) (haqred ▸ haSq)
  have h1aqSq : IsSquare (1 + aq) :=
    isSquare_primePower_of_reduction hp hpodd hk (1 + aq)
      (h1aqred ▸ h1a0) (h1aqred ▸ h1aSq)
  let au : (ZMod (p ^ k))ˣ := haqUnit.unit
  let bu : (ZMod (p ^ k))ˣ := h1aqUnit.unit
  let tau : Fin 3 → (ZMod (p ^ k))ˣ
    | 0 => -au
    | 1 => bu
    | 2 => au * bu
  have hauSq : IsSquare au := by
    apply (isSquare_coe_unit_iff au).mp
    simpa [au, IsUnit.unit_spec] using haqSq
  have hbuSq : IsSquare bu := by
    apply (isSquare_coe_unit_iff bu).mp
    simpa [bu, IsUnit.unit_spec] using h1aqSq
  have htau1 : IsSquare (tau 1) := by simpa [tau] using hbuSq
  have htau2 : IsSquare (tau 2) := by
    simpa [tau] using hauSq.mul hbuSq
  have htauRel : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))) := by
    have heq : (fun i => (tau i : ZMod (p ^ k))) = parameterTriangle 1 aq := by
      funext i
      fin_cases i <;> simp [tau, au, bu, parameterTriangle, IsUnit.unit_spec]
    rw [heq]
    intro i j hij
    exact parameterTriangle_zmod_isRelHom (p ^ k) 1 aq hij
  have hpnotdiv2 : ¬p ∣ 2 := by
    intro hdiv
    have hple := Nat.le_of_dvd (by omega) hdiv
    omega
  have htwoUnit : IsUnit (2 : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 hpnotdiv2
  let c : (ZMod (p ^ k))ˣ := htwoUnit.unit
  have hcval : (c : ZMod (p ^ k)) = 2 := by simp [c, IsUnit.unit_spec]
  have hcNSq : ¬IsSquare c := by
    intro hc
    apply h2
    have hc' : IsSquare (c : ZMod (p ^ k)) := (isSquare_coe_unit_iff c).mpr hc
    have hred := hc'.map (primePowerReduction p k hk)
    have hmap : primePowerReduction p k hk (2 : ZMod (p ^ k)) = (2 : ZMod p) := by
      exact map_ofNat (primePowerReduction p k hk) 2
    rw [hcval, hmap] at hred
    exact hred
  by_cases ht0 : IsSquare (tau 0)
  · refine ⟨orbitThreeCover tau c, 3, by omega, ?_⟩
    exact primePower_orbitThree_QQQ_N hp hpodd hk tau htauRel c hcval
      ht0 htau1 htau2 hcNSq
  · refine ⟨orbitSixCover tau c, 6, by omega, ?_⟩
    exact primePower_orbitSix_NQQ_N hp hpodd hk tau htauRel c hcval
      ht0 htau1 htau2 hcNSq

theorem exists_primePower_unitSupplement_of_two_square
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 0 < k)
    (h2 : IsSquare (2 : ZMod p)) :
    ∃ (F : Multiset (Fin 3 → ZMod (p ^ k))) (D : ℕ),
      0 < D ∧ UnitSupplement F D ∧
        IsRelCover K3Rel (SquareSumRel (p ^ k)) F := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p ≠ 2 := by omega
  rcases exists_square_add_one_nonsquare hp hpodd with ⟨a, ha0, haSq, h1aNSq⟩
  have h1a0 : 1 + a ≠ 0 := by
    intro hzero
    apply h1aNSq
    rw [hzero]
    exact IsSquare.zero
  obtain ⟨aq, haq⟩ := ZMod.castHom_surjective (dvd_pow_self p hk.ne') a
  have haqred : primePowerReduction p k hk aq = a := by
    simpa [primePowerReduction] using haq
  have h1aqred : primePowerReduction p k hk (1 + aq) = 1 + a := by
    rw [map_add, map_one, haqred]
  have haqUnit : IsUnit aq :=
    isUnit_primePower_of_reduction_ne_zero hp hk aq (haqred ▸ ha0)
  have h1aqUnit : IsUnit (1 + aq) :=
    isUnit_primePower_of_reduction_ne_zero hp hk (1 + aq) (h1aqred ▸ h1a0)
  have haqSq : IsSquare aq :=
    isSquare_primePower_of_reduction hp hpodd hk aq
      (haqred ▸ ha0) (haqred ▸ haSq)
  have h1aqNSq : ¬IsSquare (1 + aq) := by
    intro hs
    apply h1aNSq
    have hred := hs.map (primePowerReduction p k hk)
    rwa [h1aqred] at hred
  let au : (ZMod (p ^ k))ˣ := haqUnit.unit
  let bu : (ZMod (p ^ k))ˣ := h1aqUnit.unit
  let tau : Fin 3 → (ZMod (p ^ k))ˣ
    | 0 => -au
    | 1 => bu
    | 2 => au * bu
  have hauSq : IsSquare au := by
    apply (isSquare_coe_unit_iff au).mp
    simpa [au, IsUnit.unit_spec] using haqSq
  have hbuNSq : ¬IsSquare bu := by
    intro h
    apply h1aqNSq
    simpa [bu, IsUnit.unit_spec] using (isSquare_coe_unit_iff bu).mpr h
  have htau1 : ¬IsSquare (tau 1) := by simpa [tau] using hbuNSq
  have htau2 : ¬IsSquare (tau 2) := by
    intro h
    have hiff := (isSquare_unit_primePower_mul_iff hp hpodd hk au bu).mp
      (by simpa [tau] using h)
    exact hbuNSq (hiff.mp hauSq)
  have htauRel : RelHom K3Rel (SquareSumRel (p ^ k))
      (fun i => (tau i : ZMod (p ^ k))) := by
    have heq : (fun i => (tau i : ZMod (p ^ k))) = parameterTriangle 1 aq := by
      funext i
      fin_cases i <;> simp [tau, au, bu, parameterTriangle, IsUnit.unit_spec]
    rw [heq]
    intro i j hij
    exact parameterTriangle_zmod_isRelHom (p ^ k) 1 aq hij
  have hpnotdiv2 : ¬p ∣ 2 := by
    intro hdiv
    have hple := Nat.le_of_dvd (by omega) hdiv
    omega
  have htwoUnit : IsUnit (2 : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 hpnotdiv2
  let c : (ZMod (p ^ k))ˣ := htwoUnit.unit
  have hcval : (c : ZMod (p ^ k)) = 2 := by simp [c, IsUnit.unit_spec]
  have hcSq : IsSquare c := by
    apply (isSquare_coe_unit_iff c).mp
    rw [hcval]
    have hmap : primePowerReduction p k hk (2 : ZMod (p ^ k)) = (2 : ZMod p) :=
      map_ofNat (primePowerReduction p k hk) 2
    have htwo0 : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
      exact hpnotdiv2 hdiv
    exact isSquare_primePower_of_reduction hp hpodd hk (2 : ZMod (p ^ k))
      (by rw [hmap]; exact htwo0)
      (by rwa [hmap])
  by_cases ht0 : IsSquare (tau 0)
  · refine ⟨orbitSixCover tau c, 6, by omega, ?_⟩
    exact primePower_orbitSix_QNN_Q hp hpodd hk tau htauRel c hcval
      ht0 htau1 htau2 hcSq
  · refine ⟨orbitThreeCover tau c, 3, by omega, ?_⟩
    exact primePower_orbitThree_NNN_Q hp hpodd hk tau htauRel c hcval
      ht0 htau1 htau2 hcSq

theorem exists_primePower_unitSupplement
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 0 < k) :
    ∃ (F : Multiset (Fin 3 → ZMod (p ^ k))) (D : ℕ),
      0 < D ∧ UnitSupplement F D ∧
        IsRelCover K3Rel (SquareSumRel (p ^ k)) F := by
  classical
  by_cases h2 : IsSquare (2 : ZMod p)
  · exact exists_primePower_unitSupplement_of_two_square hp hp7 hk h2
  · exact exists_primePower_unitSupplement_of_two_nonsquare hp hp7 hk h2

/-! ## Completion of the prime-power construction -/

/-- For primes at least seven, scale the primitive family and the unit-only
supplement so that their two incidence profiles add to a constant profile. -/
theorem largePrimePower_hasPositiveTriangleCover
    {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 0 < k) :
    HasPositiveTriangleCover (p ^ k) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨H, D, hD, hHU, hHR⟩ :=
    exists_primePower_unitSupplement hp hp7 hk
  let phi := Fintype.card (ZMod (p ^ k))ˣ
  let F : Multiset (Fin 3 → ZMod (p ^ k)) :=
    D • broadFamily p k hk + (3 * phi) • H
  have hphi : 0 < phi := by
    dsimp only [phi]
    exact Fintype.card_pos
  refine ⟨pow_ne_zero _ hp.ne_zero, 6 * phi * D, by positivity, F, ?_, ?_⟩
  · intro x
    change coverMultiplicity
      (D • broadFamily p k hk + (3 * phi) • H) x = 6 * phi * D
    rw [coverMultiplicity, Multiset.map_add, Multiset.sum_add,
      Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.map_nsmul, Multiset.sum_nsmul]
    change D * coverMultiplicity (broadFamily p k hk) x +
      (3 * phi) * coverMultiplicity H x = 6 * phi * D
    rw [broadFamily_coverMultiplicity hp hk, hHU x]
    by_cases hx : IsUnit x
    · simp only [if_pos hx]
      dsimp only [phi]
      ring
    · simp only [if_neg hx]
      dsimp only [phi]
      ring
  · intro f hf
    change f ∈ D • broadFamily p k hk + (3 * phi) • H at hf
    simp only [Multiset.mem_add, Multiset.mem_nsmul] at hf
    rcases hf with ⟨_, hf⟩ | ⟨_, hf⟩
    · exact broadFamily_isRelCover hk f hf
    · exact hHR f hf

/-- Every positive power of an odd prime has a positive uniform triangle cover. -/
theorem oddPrimePower_hasPositiveTriangleCover
    (p k : ℕ) (hp : p.Prime) (hpodd : p ≠ 2) (hk : 0 < k) :
    HasPositiveTriangleCover (p ^ k) := by
  by_cases hp3 : p = 3
  · subst p
    exact threePower_hasPositiveTriangleCover hk
  by_cases hp5 : p = 5
  · subst p
    exact fivePower_hasPositiveTriangleCover hk
  have hp7 : 7 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hpodd
    omega
  exact largePrimePower_hasPositiveTriangleCover hp hp7 hk

/-- The Lagarias--Odlyzko--Shearer uniform triangle-cover lemma for every odd
modulus, including repeated vertices (loops) in the triangle maps. -/
theorem odd_uniform_triangle_cover (v : ℕ) [NeZero v] (hvodd : Odd v) :
    ∃ D : ℕ, 0 < D ∧ ∃ F : Multiset (Fin 3 → ZMod v),
      UniformCover F D ∧ IsRelCover K3Rel (SquareSumRel v) F := by
  exact odd_uniform_triangle_cover_of_primePowers
    oddPrimePower_hasPositiveTriangleCover v hvodd

end Orbit
/-! ### Upstream module `ErdosProblems/Erdos438/LOSTwoPower.lean` -/

/-!
# The two-primary finite lemma of Lagarias--Odlyzko--Shearer

This file proves the part of the modular theorem which remains after the odd
part has been fractionally covered by triangles.  A function `F` assigns to
each element of `ZMod n` the colours of `K_3` which occur above it.  The
condition `SquareSumColoring n F` says exactly that the corresponding subset
of `Q_n × K_3` is independent.
-/

/-- The fibre formulation of independence in `Q_n × K_3`. -/
def SquareSumColoring (n : ℕ) (F : ZMod n → Finset (Fin 3)) : Prop :=
  ∀ x y, IsSquare (x + y) → ∀ c ∈ F x, ∀ d ∈ F y, c = d

/-! ## Odd square roots modulo powers of two -/

/-- The elementary lifting calculation behind the fact that every integer
congruent to `1` modulo `8` is a square modulo every power of two.  Keeping an
explicit quotient makes the induction purely algebraic. -/
lemma odd_square_lift (a : ℤ) (k : ℕ)
    (ha : ∃ q : ℤ, a - 1 = 8 * q) :
    ∃ r q : ℤ, Odd r ∧ a - r * r = (2 : ℤ) ^ (k + 3) * q := by
  induction k with
  | zero =>
      obtain ⟨q, hq⟩ := ha
      refine ⟨1, q, odd_one, ?_⟩
      norm_num at hq ⊢
      simp [hq]
  | succ k ih =>
      obtain ⟨r, q, hr, hq⟩ := ih
      rcases Int.even_or_odd q with hqeven | hqodd
      · obtain ⟨s, rfl⟩ := hqeven
        refine ⟨r, s, hr, ?_⟩
        rw [hq, pow_succ]
        ring
      · obtain ⟨s, hs⟩ := hqodd
        obtain ⟨t, ht⟩ := hr
        let p : ℤ := (2 : ℤ) ^ (k + 2)
        refine ⟨r + p, s - t - (2 : ℤ) ^ k, ?_, ?_⟩
        · refine ⟨t + (2 : ℤ) ^ (k + 1), ?_⟩
          dsimp [p]
          rw [ht]
          ring
        · dsimp [p]
          calc
            a - (r + (2 : ℤ) ^ (k + 2)) * (r + (2 : ℤ) ^ (k + 2)) =
                (a - r * r) - 2 * r * 2 ^ (k + 2) - (2 ^ (k + 2)) ^ 2 := by ring
            _ = (2 : ℤ) ^ (k + 4) * (s - t - 2 ^ k) := by
              rw [hq, hs, ht]
              ring
            _ = (2 : ℤ) ^ (k + 1 + 3) * (s - t - 2 ^ k) := by ring

/-- Every natural number congruent to `1` modulo `8` is a square in
`ZMod (2^j)` for `j ≥ 3`. -/
lemma isSquare_zmod_two_pow_of_mod_eight_eq_one {j a : ℕ} (hj : 3 ≤ j)
    (ha : a % 8 = 1) : IsSquare (a : ZMod (2 ^ j)) := by
  have haMod : a ≡ 1 [MOD 8] := ha
  have hdvd : (8 : ℤ) ∣ (a : ℤ) - 1 := by
    have h := (Nat.modEq_iff_dvd.mp haMod)
    simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr h
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨r, q', -, hr⟩ := odd_square_lift (a : ℤ) k ⟨q, by simp [hq]⟩
  refine ⟨(r : ZMod (2 ^ (3 + k))), ?_⟩
  rw [show (a : ZMod (2 ^ (3 + k))) = ((a : ℤ) : ZMod (2 ^ (3 + k))) by simp]
  rw [show ((a : ℤ) : ZMod (2 ^ (3 + k))) = (r : ZMod (2 ^ (3 + k))) * r by
    apply sub_eq_zero.mp
    calc
      ((a : ℤ) : ZMod (2 ^ (3 + k))) - (r : ZMod (2 ^ (3 + k))) * r =
          ((a - r * r : ℤ) : ZMod (2 ^ (3 + k))) := by push_cast; rfl
      _ = ((2 : ℤ) ^ (k + 3) * q' : ℤ) := by rw [hr]
      _ = 0 := by
        rw [show k + 3 = 3 + k by omega, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_right _ _]

/-! ## Three-colour fibre estimates -/

lemma fin3_card_le (S : Finset (Fin 3)) : S.card ≤ 3 := by
  simpa using S.card_le_univ

lemma card_le_one_of_cross_eq {S T : Finset (Fin 3)} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ c ∈ S, ∀ d ∈ T, c = d) : S.card ≤ 1 ∧ T.card ≤ 1 := by
  obtain ⟨d, hd⟩ := hT
  obtain ⟨c, hc⟩ := hS
  constructor
  · rw [Finset.card_le_one]
    intro x hx y hy
    exact (h x hx d hd).trans (h y hy d hd).symm
  · rw [Finset.card_le_one]
    intro x hx y hy
    exact (h c hc x hx).symm.trans (h c hc y hy)

lemma card_add_card_le_three_of_cross_eq {S T : Finset (Fin 3)}
    (h : ∀ c ∈ S, ∀ d ∈ T, c = d) : S.card + T.card ≤ 3 := by
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨hS1, hT1⟩ := card_le_one_of_cross_eq hS hT h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simpa using fin3_card_le S
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa using fin3_card_le T

lemma card_three_le_three_of_pairwise_cross_eq {S T U : Finset (Fin 3)}
    (hST : ∀ c ∈ S, ∀ d ∈ T, c = d)
    (hSU : ∀ c ∈ S, ∀ d ∈ U, c = d)
    (hTU : ∀ c ∈ T, ∀ d ∈ U, c = d) :
    S.card + T.card + U.card ≤ 3 := by
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · have hS1 := (card_le_one_of_cross_eq hS hT hST).1
      have hT1 := (card_le_one_of_cross_eq hS hT hST).2
      by_cases hU : U.Nonempty
      · have hU1 := (card_le_one_of_cross_eq hS hU hSU).2
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
        simpa using Nat.add_le_add_right (card_add_card_le_three_of_cross_eq hST) 0
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simpa using card_add_card_le_three_of_cross_eq hSU
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa using card_add_card_le_three_of_cross_eq hTU

lemma four_fibers_card_le
    {S0 S1 S2 S3 : Finset (Fin 3)}
    (h0 : ∀ c ∈ S0, ∀ d ∈ S0, c = d)
    (h2 : ∀ c ∈ S2, ∀ d ∈ S2, c = d)
    (h01 : ∀ c ∈ S0, ∀ d ∈ S1, c = d)
    (h13 : ∀ c ∈ S1, ∀ d ∈ S3, c = d)
    (h23 : ∀ c ∈ S2, ∀ d ∈ S3, c = d) :
    S0.card + S1.card + S2.card + S3.card ≤ 4 := by
  have h0c : S0.card ≤ 1 := by
    rw [Finset.card_le_one]
    exact h0
  have h2c : S2.card ≤ 1 := by
    rw [Finset.card_le_one]
    exact h2
  by_cases h1 : S1.Nonempty
  · by_cases h3 : S3.Nonempty
    · have h1c := (card_le_one_of_cross_eq h1 h3 h13).1
      have h3c := (card_le_one_of_cross_eq h1 h3 h13).2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h3]
      have h01c := card_add_card_le_three_of_cross_eq h01
      simp only [Finset.card_empty, add_zero]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1]
    have h23c := card_add_card_le_three_of_cross_eq h23
    simp only [Finset.card_empty]
    omega

lemma squareSumColoring_four_bound
    (F : ZMod 4 → Finset (Fin 3)) (hF : SquareSumColoring 4 F) :
    ∑ x, (F x).card ≤ 4 := by
  have h0 : ∀ c ∈ F (0 : ZMod 4), ∀ d ∈ F 0, c = d := by
    exact hF 0 0 ⟨0, by norm_num⟩
  have h2 : ∀ c ∈ F (2 : ZMod 4), ∀ d ∈ F 2, c = d := by
    exact hF 2 2 ⟨0, by decide⟩
  have h01 : ∀ c ∈ F (0 : ZMod 4), ∀ d ∈ F 1, c = d := by
    exact hF 0 1 ⟨1, by norm_num⟩
  have h13 : ∀ c ∈ F (1 : ZMod 4), ∀ d ∈ F 3, c = d := by
    exact hF 1 3 ⟨0, by decide⟩
  have h23 : ∀ c ∈ F (2 : ZMod 4), ∀ d ∈ F 3, c = d := by
    exact hF 2 3 ⟨1, by decide⟩
  have h := four_fibers_card_le h0 h2 h01 h13 h23
  calc
    ∑ x : ZMod 4, (F x).card =
        ∑ i : Fin 4, (F (ZMod.finEquiv 4 i)).card :=
      ((ZMod.finEquiv 4).toEquiv.sum_comp (fun x ↦ (F x).card)).symm
    _ = (F 0).card + (F 1).card + (F 2).card + (F 3).card := by
      rw [Fin.sum_univ_four]
      rfl
    _ ≤ 4 := h

lemma los_eight_weight_linear_bound
    (m w0 w1 w2 w3 w4 w5 w6 w7 : ℕ)
    (h01 : w0 = 0 ∨ w1 = 0 ∨ (w0 ≤ m ∧ w1 ≤ m))
    (h27 : w2 = 0 ∨ w7 = 0 ∨ (w2 ≤ m ∧ w7 ≤ m))
    (h36 : w3 = 0 ∨ w6 = 0 ∨ (w3 ≤ m ∧ w6 ≤ m))
    (h45 : w4 = 0 ∨ w5 = 0 ∨ (w4 ≤ m ∧ w5 ≤ m))
    (h04 : 16 * (w0 + w4) ≤ 33 * m)
    (h17 : w1 + w7 ≤ 3 * m)
    (h35 : w3 + w5 ≤ 3 * m)
    (h13 : w1 + w3 ≤ 3 * m)
    (h57 : w5 + w7 ≤ 3 * m)
    (h6 : 2 * w6 ≤ 3 * m)
    (h26 : 2 * w2 + w6 ≤ 3 * m) :
    4 * (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7) ≤ 33 * m := by
  rcases h01 with h01 | h01 | h01 <;>
    rcases h27 with h27 | h27 | h27 <;>
      rcases h36 with h36 | h36 | h36 <;>
        rcases h45 with h45 | h45 | h45 <;>
          omega

/-! ## The eight residue fibres -/

/-- Mixed-radix enumeration, with the residue modulo eight as the low digit. -/
noncomputable def blockEquiv (m : ℕ) [NeZero m] :
    ZMod m × Fin 8 ≃ ZMod (m * 8) :=
  ((ZMod.finEquiv m).symm.toEquiv.prodCongr (Equiv.refl (Fin 8))).trans <|
    finProdFinEquiv.trans (ZMod.finEquiv (m * 8)).toEquiv

noncomputable def blockPoint (m : ℕ) [NeZero m] (r : Fin 8) (t : ZMod m) :
    ZMod (m * 8) :=
  blockEquiv m (t, r)

lemma val_finEquiv (n : ℕ) [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

lemma val_finEquiv_symm (n : ℕ) [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  have h := val_finEquiv n ((ZMod.finEquiv n).symm x)
  simpa using h.symm

lemma blockPoint_val (m : ℕ) [NeZero m] (r : Fin 8) (t : ZMod m) :
    (blockPoint m r t).val = r.val + 8 * t.val := by
  simp [blockPoint, blockEquiv, finProdFinEquiv, val_finEquiv,
    val_finEquiv_symm]

lemma blockPoint_eq (m : ℕ) [NeZero m] (r : Fin 8) (t : ZMod m) :
    blockPoint m r t = (r.val + 8 * t.val : ℕ) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
      have hval : (blockPoint (m + 1) r t).val = r.val + 8 * t.val := by
        exact blockPoint_val _ _ _
      calc
        blockPoint (m + 1) r t =
            ((blockPoint (m + 1) r t).val : ZMod ((m + 1) * 8)) :=
          (ZMod.natCast_zmod_val _).symm
        _ = (r.val + 8 * t.val : ℕ) := by rw [hval]

noncomputable def blockWeight (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) (r : Fin 8) : ℕ :=
  ∑ t : ZMod m, (F (blockPoint m r t)).card

lemma sum_blockWeight (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) :
    ∑ r : Fin 8, blockWeight m F r = ∑ x, (F x).card := by
  change ∑ r : Fin 8, ∑ t : ZMod m, (F (blockPoint m r t)).card = _
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type, blockPoint] using
    (blockEquiv m).sum_comp (fun x ↦ (F x).card)

/-- The low base-eight digit gives an equivalence with each residue fibre. -/
noncomputable def residueEquiv (m : ℕ) [NeZero m] (r : Fin 8) :
    ZMod m ≃ {x : ZMod (m * 8) // x.val % 8 = r.val} where
  toFun t := ⟨blockPoint m r t, by simp [blockPoint_val]⟩
  invFun x := ((blockEquiv m).symm x.1).1
  left_inv t := by
    change ((blockEquiv m).symm (blockEquiv m (t, r))).1 = t
    simp
  right_inv x := by
    let p := (blockEquiv m).symm x.1
    have hpval : p.2.val = r.val := by
      have hval := blockPoint_val m p.2 p.1
      have happ : blockPoint m p.2 p.1 = x.1 := by
        exact (blockEquiv m).apply_symm_apply x.1
      rw [happ] at hval
      have hx := x.2
      rw [hval, Nat.add_mod, Nat.mul_mod] at hx
      simpa [Nat.mod_eq_of_lt p.2.isLt] using hx
    have hp : p.2 = r := Fin.ext hpval
    apply Subtype.ext
    change blockEquiv m (p.1, r) = x.1
    rw [show (p.1, r) = p by ext <;> simp [hp]]
    exact (blockEquiv m).apply_symm_apply x.1

def residueFinset (n : ℕ) [NeZero n] (r : Fin 8) : Finset (ZMod n) :=
  Finset.univ.filter fun x ↦ x.val % 8 = r.val

noncomputable def residueWeight (n : ℕ) [NeZero n] (F : ZMod n → Finset (Fin 3))
    (r : Fin 8) : ℕ :=
  ∑ x ∈ residueFinset n r, (F x).card

lemma residueFinset_card (m : ℕ) [NeZero m] (r : Fin 8) :
    (residueFinset (m * 8) r).card = m := by
  rw [residueFinset, ← Fintype.card_subtype]
  simpa [ZMod.card] using (Fintype.card_congr (residueEquiv m r)).symm

lemma residueWeight_eq_blockWeight (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) (r : Fin 8) :
    residueWeight (m * 8) F r = blockWeight m F r := by
  rw [residueWeight, residueFinset]
  rw [← Finset.sum_subtype_eq_sum_filter]
  rw [show Finset.subtype (fun x : ZMod (m * 8) ↦ x.val % 8 = r.val) Finset.univ =
      Finset.univ by ext; simp]
  simpa only [blockWeight, residueEquiv, Equiv.coe_fn_mk] using
    ((residueEquiv m r).sum_comp (fun x ↦ (F x.1).card)).symm

lemma sum_residueWeight (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) :
    ∑ r : Fin 8, residueWeight (m * 8) F r = ∑ x, (F x).card := by
  simp_rw [residueWeight_eq_blockWeight]
  exact sum_blockWeight m F

lemma mem_residueFinset_iff_cast {n : ℕ} [NeZero n] {r : Fin 8} {x : ZMod n} :
    x ∈ residueFinset n r ↔ (x.cast : ZMod 8) = (r.val : ℕ) := by
  rw [residueFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt r.isLt]

lemma isSquare_of_cast_eight_eq_one {j : ℕ} (hj : 3 ≤ j) (x : ZMod (2 ^ j))
    (hx : (x.cast : ZMod 8) = 1) : IsSquare x := by
  have hmod : x.val % 8 = 1 := by
    have := hx
    rw [ZMod.cast_eq_val, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at this
    simpa using this
  have hs := isSquare_zmod_two_pow_of_mod_eight_eq_one hj hmod
  simpa only [ZMod.natCast_zmod_val] using hs

lemma isSquare_of_cast_eight_eq_one_of_eq {n j : ℕ} [NeZero n]
    (hn : n = 2 ^ j) (hj : 3 ≤ j) (x : ZMod n)
    (hx : (x.cast : ZMod 8) = 1) : IsSquare x := by
  subst n
  exact isSquare_of_cast_eight_eq_one hj x hx

lemma residue_cross_alternative (k : ℕ) [NeZero k]
    (F : ZMod (k * 8) → Finset (Fin 3)) (hF : SquareSumColoring (k * 8) F)
    (r s : Fin 8)
    (hsq : ∀ {x y : ZMod (k * 8)}, x ∈ residueFinset (k * 8) r →
      y ∈ residueFinset (k * 8) s → IsSquare (x + y)) :
    residueWeight (k * 8) F r = 0 ∨ residueWeight (k * 8) F s = 0 ∨
      (residueWeight (k * 8) F r ≤ k ∧ residueWeight (k * 8) F s ≤ k) := by
  by_cases hr0 : residueWeight (k * 8) F r = 0
  · exact Or.inl hr0
  by_cases hs0 : residueWeight (k * 8) F s = 0
  · exact Or.inr (Or.inl hs0)
  right; right
  have getWitness (q : Fin 8) (hq0 : residueWeight (k * 8) F q ≠ 0) :
      ∃ x ∈ residueFinset (k * 8) q, (F x).Nonempty := by
    rw [residueWeight] at hq0
    obtain ⟨x, hx, hcard⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
    exact ⟨x, hx, Finset.card_ne_zero.mp hcard⟩
  obtain ⟨xr, hxr, cr, hcr⟩ := getWitness r hr0
  obtain ⟨xs, hxs, cs, hcs⟩ := getWitness s hs0
  constructor
  · rw [residueWeight]
    calc
      ∑ x ∈ residueFinset (k * 8) r, (F x).card ≤
          ∑ _x ∈ residueFinset (k * 8) r, 1 := by
        gcongr with x hx
        rw [Finset.card_le_one]
        intro c hc d hd
        exact (hF x xs (hsq hx hxs) c hc cs hcs).trans
          (hF x xs (hsq hx hxs) d hd cs hcs).symm
      _ = k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact residueFinset_card k r
  · rw [residueWeight]
    calc
      ∑ x ∈ residueFinset (k * 8) s, (F x).card ≤
          ∑ _x ∈ residueFinset (k * 8) s, 1 := by
        gcongr with x hx
        rw [Finset.card_le_one]
        intro c hc d hd
        exact (hF xr x (hsq hxr hx) cr hcr c hc).symm.trans
          (hF xr x (hsq hxr hx) cr hcr d hd)
      _ = k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact residueFinset_card k s

lemma residueWeight_pair_le (k : ℕ) [NeZero k]
    (F : ZMod (k * 8) → Finset (Fin 3)) (hF : SquareSumColoring (k * 8) F)
    (r s : Fin 8) (e : ZMod (k * 8) ≃ ZMod (k * 8))
    (he : ∀ {x}, x ∈ residueFinset (k * 8) r → e x ∈ residueFinset (k * 8) s)
    (he' : ∀ {y}, y ∈ residueFinset (k * 8) s → e.symm y ∈ residueFinset (k * 8) r)
    (hsq : ∀ {x}, x ∈ residueFinset (k * 8) r → IsSquare (x + e x)) :
    residueWeight (k * 8) F r + residueWeight (k * 8) F s ≤ 3 * k := by
  have hsum :
      (∑ x ∈ residueFinset (k * 8) r, (F (e x)).card) =
        ∑ y ∈ residueFinset (k * 8) s, (F y).card := by
    apply Finset.sum_bij (fun x _hx ↦ e x)
    · intro x hx
      exact he hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, he' hy, e.apply_symm_apply y⟩
    · intro x hx
      rfl
  rw [residueWeight, residueWeight, ← hsum, ← Finset.sum_add_distrib,
    ]
  calc
    ∑ x ∈ residueFinset (k * 8) r, ((F x).card + (F (e x)).card) ≤
        ∑ _x ∈ residueFinset (k * 8) r, 3 := by
      gcongr with x hx
      apply card_add_card_le_three_of_cross_eq
      exact hF x (e x) (hsq hx)
    _ = 3 * k := by
      simp [residueFinset_card k r, mul_comm]

lemma residueWeight_sub_pair_le (k : ℕ) [NeZero k]
    (F : ZMod (k * 8) → Finset (Fin 3)) (hF : SquareSumColoring (k * 8) F)
    (c : ℕ) (r s : Fin 8)
    (hrs : (c : ZMod 8) - r.val = s.val)
    (hsr : (c : ZMod 8) - s.val = r.val)
    (hc : IsSquare (c : ZMod (k * 8))) :
    residueWeight (k * 8) F r + residueWeight (k * 8) F s ≤ 3 * k := by
  let e : ZMod (k * 8) ≃ ZMod (k * 8) := Equiv.subLeft (c : ZMod (k * 8))
  apply residueWeight_pair_le k F hF r s e
  · intro x hx
    apply mem_residueFinset_iff_cast.mpr
    change (((c : ZMod (k * 8)) - x).cast : ZMod 8) = _
    rw [ZMod.cast_sub (by simp) (c : ZMod (k * 8)) x,
      mem_residueFinset_iff_cast.mp hx]
    simpa using hrs
  · intro y hy
    apply mem_residueFinset_iff_cast.mpr
    have heq : e.symm y = (c : ZMod (k * 8)) - y := by
      apply e.injective
      simp [e, Equiv.subLeft_apply]
    rw [heq]
    change (((c : ZMod (k * 8)) - y).cast : ZMod 8) = _
    rw [ZMod.cast_sub (by simp) (c : ZMod (k * 8)) y,
      mem_residueFinset_iff_cast.mp hy]
    simpa using hsr
  · intro x _hx
    change IsSquare (x + ((c : ZMod (k * 8)) - x))
    simpa [add_sub_cancel_left] using hc

lemma square_add_of_block_residues_one (k : ℕ) {r s : Fin 8}
    (hrs : (r.val : ZMod 8) + s.val = 1)
    {x y : ZMod ((2 ^ k) * 8)} (hx : x ∈ residueFinset ((2 ^ k) * 8) r)
    (hy : y ∈ residueFinset ((2 ^ k) * 8) s) : IsSquare (x + y) := by
  apply isSquare_of_cast_eight_eq_one_of_eq
      (show (2 ^ k) * 8 = 2 ^ (k + 3) by ring) (by omega)
  rw [ZMod.cast_add (by simp) x y, mem_residueFinset_iff_cast.mp hx,
    mem_residueFinset_iff_cast.mp hy, hrs]

lemma block_cross_alternative (k : ℕ)
    (F : ZMod ((2 ^ k) * 8) → Finset (Fin 3))
    (hF : SquareSumColoring ((2 ^ k) * 8) F) (r s : Fin 8)
    (hrs : (r.val : ZMod 8) + s.val = 1) :
    residueWeight ((2 ^ k) * 8) F r = 0 ∨ residueWeight ((2 ^ k) * 8) F s = 0 ∨
      (residueWeight ((2 ^ k) * 8) F r ≤ 2 ^ k ∧
        residueWeight ((2 ^ k) * 8) F s ≤ 2 ^ k) := by
  apply residue_cross_alternative (2 ^ k) F hF r s
  intro x y hx hy
  exact square_add_of_block_residues_one k hrs hx hy

lemma block_sub_pair_le (k : ℕ)
    (F : ZMod ((2 ^ k) * 8) → Finset (Fin 3))
    (hF : SquareSumColoring ((2 ^ k) * 8) F) (c : ℕ) (r s : Fin 8)
    (hrs : (c : ZMod 8) - r.val = s.val)
    (hsr : (c : ZMod 8) - s.val = r.val)
    (hc : IsSquare (c : ZMod ((2 ^ k) * 8))) :
    residueWeight ((2 ^ k) * 8) F r + residueWeight ((2 ^ k) * 8) F s ≤
      3 * 2 ^ k := by
  exact residueWeight_sub_pair_le (2 ^ k) F hF c r s hrs hsr hc

/-! ## The induction on multiples of four -/

noncomputable def quarterPull (m : ℕ) (F : ZMod (m * 8) → Finset (Fin 3))
    (x : ZMod (m * 2)) : Finset (Fin 3) :=
  F ((4 * x.val : ℕ) : ZMod (m * 8))

lemma four_mul_modEq_eight_mul_of_modEq_two_mul {m a b : ℕ}
    (h : a ≡ b [MOD m * 2]) : 4 * a ≡ 4 * b [MOD m * 8] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  push_cast at ht ⊢
  calc
    4 * (b : ℤ) - 4 * (a : ℤ) = 4 * ((b : ℤ) - (a : ℤ)) := by ring
    _ = 4 * ((m : ℤ) * 2 * t) := by rw [ht]
    _ = (m : ℤ) * 8 * t := by ring

lemma isSquare_quarterLift {m : ℕ} [NeZero m] {x y : ZMod (m * 2)}
    (h : IsSquare (x + y)) :
    IsSquare (((4 * x.val : ℕ) : ZMod (m * 8)) +
      ((4 * y.val : ℕ) : ZMod (m * 8))) := by
  rcases h with ⟨z, hz⟩
  refine ⟨((2 * z.val : ℕ) : ZMod (m * 8)), ?_⟩
  have hz' : ((x.val + y.val : ℕ) : ZMod (m * 2)) =
      ((z.val * z.val : ℕ) : ZMod (m * 2)) := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y,
      ← ZMod.natCast_zmod_val z]
    simpa [pow_two] using hz
  have hmod : x.val + y.val ≡ z.val * z.val [MOD m * 2] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hz'
  have hmod4 := four_mul_modEq_eight_mul_of_modEq_two_mul hmod
  have hc : ((4 * (x.val + y.val) : ℕ) : ZMod (m * 8)) =
      ((4 * (z.val * z.val) : ℕ) : ZMod (m * 8)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod4
  calc
    ((4 * x.val : ℕ) : ZMod (m * 8)) + ((4 * y.val : ℕ) : ZMod (m * 8)) =
        ((4 * (x.val + y.val) : ℕ) : ZMod (m * 8)) := by push_cast; ring
    _ = ((4 * (z.val * z.val) : ℕ) : ZMod (m * 8)) := hc
    _ = ((2 * z.val : ℕ) : ZMod (m * 8)) *
        ((2 * z.val : ℕ) : ZMod (m * 8)) := by push_cast; ring

lemma squareSumColoring_quarterPull {m : ℕ} [NeZero m]
    {F : ZMod (m * 8) → Finset (Fin 3)}
    (hF : SquareSumColoring (m * 8) F) :
    SquareSumColoring (m * 2) (quarterPull m F) := by
  intro x y hxy c hc d hd
  exact hF _ _ (isSquare_quarterLift hxy) c hc d hd

noncomputable def halfBlockEquiv (m : ℕ) [NeZero m] :
    ZMod m × Fin 2 ≃ ZMod (m * 2) :=
  ((ZMod.finEquiv m).symm.toEquiv.prodCongr (Equiv.refl (Fin 2))).trans <|
    finProdFinEquiv.trans (ZMod.finEquiv (m * 2)).toEquiv

noncomputable def halfBlockPoint (m : ℕ) [NeZero m] (r : Fin 2) (t : ZMod m) :
    ZMod (m * 2) := halfBlockEquiv m (t, r)

lemma halfBlockPoint_val (m : ℕ) [NeZero m] (r : Fin 2) (t : ZMod m) :
    (halfBlockPoint m r t).val = r.val + 2 * t.val := by
  simp [halfBlockPoint, halfBlockEquiv, finProdFinEquiv, val_finEquiv,
    val_finEquiv_symm]

lemma quarterPull_halfBlockPoint_zero (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) (t : ZMod m) :
    quarterPull m F (halfBlockPoint m 0 t) = F (blockPoint m 0 t) := by
  unfold quarterPull
  apply congrArg F
  rw [halfBlockPoint_val, blockPoint_eq]
  norm_num
  ring

lemma quarterPull_halfBlockPoint_one (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) (t : ZMod m) :
    quarterPull m F (halfBlockPoint m 1 t) = F (blockPoint m 4 t) := by
  unfold quarterPull
  apply congrArg F
  rw [halfBlockPoint_val, blockPoint_eq]
  norm_num
  ring

lemma sum_quarterPull_eq_blockWeights (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) :
    (∑ x : ZMod (m * 2), (quarterPull m F x).card) =
      blockWeight m F 0 + blockWeight m F 4 := by
  rw [blockWeight, blockWeight]
  calc
    ∑ x : ZMod (m * 2), (quarterPull m F x).card =
        ∑ p : ZMod m × Fin 2,
          (quarterPull m F (halfBlockEquiv m p)).card := by
            exact ((halfBlockEquiv m).sum_comp
              (fun x ↦ (quarterPull m F x).card)).symm
    _ = ∑ t : ZMod m, ∑ r : Fin 2,
          (quarterPull m F (halfBlockPoint m r t)).card := by
            rw [Fintype.sum_prod_type]
            rfl
    _ = ∑ t : ZMod m,
          ((quarterPull m F (halfBlockPoint m 0 t)).card +
            (quarterPull m F (halfBlockPoint m 1 t)).card) := by
            simp_rw [Fin.sum_univ_two]
    _ = (∑ t : ZMod m, (F (blockPoint m 0 t)).card) +
          ∑ t : ZMod m, (F (blockPoint m 4 t)).card := by
            simp_rw [quarterPull_halfBlockPoint_zero,
              quarterPull_halfBlockPoint_one]
            exact Finset.sum_add_distrib

lemma sum_quarterPull_eq_residueWeights (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3)) :
    (∑ x : ZMod (m * 2), (quarterPull m F x).card) =
      residueWeight (m * 8) F 0 + residueWeight (m * 8) F 4 := by
  rw [residueWeight_eq_blockWeight m F 0,
    residueWeight_eq_blockWeight m F 4]
  exact sum_quarterPull_eq_blockWeights m F

lemma quarterPull_residue_bound {m : ℕ} [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3))
    (h : 32 * (∑ x : ZMod (m * 2), (quarterPull m F x).card) ≤
      33 * (m * 2)) :
    16 * (residueWeight (m * 8) F 0 + residueWeight (m * 8) F 4) ≤
      33 * m := by
  rw [sum_quarterPull_eq_residueWeights] at h
  omega

/-! ## The `R_2/R_6` triangle gadget -/

lemma isSquare_of_cast_thirtytwo_eq_four {j : ℕ} (hj : 3 ≤ j)
    (x : ZMod (2 ^ j)) (hx : (x.cast : ZMod 32) = 4) : IsSquare x := by
  have hmod : x.val % 32 = 4 := by
    have h := hx
    rw [ZMod.cast_eq_val] at h
    change (x.val : ZMod 32) = (4 : ZMod 32) at h
    have hm := (ZMod.natCast_eq_natCast_iff' x.val 4 32).mp h
    norm_num at hm
    exact hm
  let q := x.val / 32
  have hval : x.val = 4 * (1 + 8 * q) := by
    have hdecomp := Nat.mod_add_div x.val 32
    dsimp [q]
    omega
  obtain ⟨r, hr⟩ :=
    isSquare_zmod_two_pow_of_mod_eight_eq_one hj
      (a := 1 + 8 * q) (by simp)
  refine ⟨2 * r, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hval]
  push_cast
  norm_num [Nat.cast_add, Nat.cast_mul] at hr
  rw [hr]
  ring

def zmodSixteen (n : ℕ) : ZMod n := (16 : ℕ)

noncomputable def triangleEquiv (n : ℕ) (h16 : 16 ∣ n) : Equiv.Perm (ZMod n) where
  toFun x := if (x.cast : ZMod 16) = 2 then x else x + zmodSixteen n
  invFun x := if (x.cast : ZMod 16) = 2 then x else x - zmodSixteen n
  left_inv x := by
    have hz : ((16 : ℕ) : ZMod 16) = 0 := CharP.cast_eq_zero (ZMod 16) 16
    have hadd : ((x + zmodSixteen n).cast : ZMod 16) = x.cast := by
      rw [ZMod.cast_add h16]
      change x.cast + (((16 : ℕ) : ZMod n).cast : ZMod 16) = x.cast
      rw [ZMod.cast_natCast h16, hz, add_zero]
    by_cases hx : (x.cast : ZMod 16) = 2
    · simp [hx]
    · have hx' : ((x + zmodSixteen n).cast : ZMod 16) ≠ 2 := by rw [hadd]; exact hx
      simp [hx, hx']
  right_inv x := by
    have hz : ((16 : ℕ) : ZMod 16) = 0 := CharP.cast_eq_zero (ZMod 16) 16
    have hsub : ((x - zmodSixteen n).cast : ZMod 16) = x.cast := by
      rw [ZMod.cast_sub h16]
      change x.cast - (((16 : ℕ) : ZMod n).cast : ZMod 16) = x.cast
      rw [ZMod.cast_natCast h16, hz, sub_zero]
    by_cases hx : (x.cast : ZMod 16) = 2
    · simp [hx]
    · have hx' : ((x - zmodSixteen n).cast : ZMod 16) ≠ 2 := by rw [hsub]; exact hx
      simp [hx, hx']

lemma sixteen_dvd_two_pow_add_five (a : ℕ) : 16 ∣ 2 ^ (a + 5) := by
  refine ⟨2 ^ (a + 1), ?_⟩
  rw [show a + 5 = 4 + (a + 1) by omega, pow_add]
  norm_num

lemma thirtytwo_dvd_two_pow_add_five (a : ℕ) : 32 ∣ 2 ^ (a + 5) := by
  refine ⟨2 ^ a, ?_⟩
  rw [show a + 5 = 5 + a by omega, pow_add]
  norm_num

lemma isSquare_add_triangleEquiv (a : ℕ) (x : ZMod (2 ^ (a + 5)))
    (hx : x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8)) :
    IsSquare (x + triangleEquiv (2 ^ (a + 5))
      (sixteen_dvd_two_pow_add_five a) x) := by
  have h32 : 32 ∣ 2 ^ (a + 5) := thirtytwo_dvd_two_pow_add_five a
  have hx8 : x.val % 8 = 2 := by simpa [residueFinset] using hx
  apply isSquare_of_cast_thirtytwo_eq_four (by omega)
  simp only [triangleEquiv, Equiv.coe_fn_mk]
  by_cases hx16 : (x.cast : ZMod 16) = 2
  · rw [if_pos hx16, ZMod.cast_add h32]
    simp only [ZMod.cast_eq_val]
    change (x.val : ZMod 32) + x.val = (4 : ZMod 32)
    rw [← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff' (x.val + x.val) 4 32).2
    have hx16mod : x.val % 16 = 2 := by
      rw [ZMod.cast_eq_val] at hx16
      change (x.val : ZMod 16) = ((2 : ℕ) : ZMod 16) at hx16
      exact (ZMod.natCast_eq_natCast_iff' x.val 2 16).mp hx16
    have hdecomp := Nat.mod_add_div x.val 16
    omega
  · rw [if_neg hx16, ZMod.cast_add h32, ZMod.cast_add h32]
    change (x.cast : ZMod 32) +
      (x.cast + (((16 : ℕ) : ZMod (2 ^ (a + 5))).cast : ZMod 32)) = 4
    rw [ZMod.cast_natCast h32]
    simp only [ZMod.cast_eq_val]
    rw [← add_assoc, ← Nat.cast_add, ← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff' (x.val + x.val + 16) 4 32).2
    have hx16mod : x.val % 16 ≠ 2 := by
      intro h
      apply hx16
      rw [ZMod.cast_eq_val]
      apply (ZMod.natCast_eq_natCast_iff' x.val 2 16).2
      simpa using h
    have hdecomp8 := Nat.mod_add_div x.val 8
    have hdecomp16 := Nat.mod_add_div x.val 16
    omega

lemma triangle_cross_relations (a : ℕ)
    (F : ZMod (2 ^ (a + 5)) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ (a + 5)) F)
    (x : ZMod (2 ^ (a + 5)))
    (hx : x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8)) :
    (∀ c ∈ F x, ∀ d ∈ F (triangleEquiv (2 ^ (a + 5))
      (sixteen_dvd_two_pow_add_five a) x), c = d) ∧
    (∀ c ∈ F x, ∀ d ∈ F (-x), c = d) ∧
    (∀ c ∈ F (triangleEquiv (2 ^ (a + 5))
      (sixteen_dvd_two_pow_add_five a) x), ∀ d ∈ F (-x), c = d) := by
  let h16 : 16 ∣ 2 ^ (a + 5) := sixteen_dvd_two_pow_add_five a
  let e := triangleEquiv (2 ^ (a + 5)) h16
  have heq : triangleEquiv (2 ^ (a + 5)) (sixteen_dvd_two_pow_add_five a) = e := by
    simp [e]
  rw [heq]
  constructor
  · exact hF x (e x) (by simpa [e, h16] using isSquare_add_triangleEquiv a x hx)
  constructor
  · apply hF x (-x)
    simp
  · apply hF (e x) (-x)
    simp only [e, triangleEquiv, Equiv.coe_fn_mk]
    by_cases hx16 : (x.cast : ZMod 16) = 2
    · rw [if_pos hx16]
      simp
    · rw [if_neg hx16]
      refine ⟨4, ?_⟩
      simp [zmodSixteen]
      norm_num

lemma two_six_triangle_bound (a : ℕ)
    (F : ZMod (2 ^ (a + 5)) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ (a + 5)) F) :
    2 * residueWeight (2 ^ (a + 5)) F (2 : Fin 8) +
        residueWeight (2 ^ (a + 5)) F (6 : Fin 8) ≤ 3 * (4 * 2 ^ a) := by
  let e := triangleEquiv (2 ^ (a + 5)) (sixteen_dvd_two_pow_add_five a)
  have h8 : 8 ∣ 2 ^ (a + 5) := dvd_trans (by norm_num : 8 ∣ 16)
    (sixteen_dvd_two_pow_add_five a)
  have he : ∀ x : ZMod (2 ^ (a + 5)),
      x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8) ↔
        e x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8) := by
    intro x
    rw [mem_residueFinset_iff_cast, mem_residueFinset_iff_cast]
    by_cases hx : (x.cast : ZMod 16) = 2
    · simp [e, triangleEquiv, hx]
    · simp only [e, triangleEquiv, Equiv.coe_fn_mk, if_neg hx]
      rw [ZMod.cast_add h8]
      change (x.cast : ZMod 8) = 2 ↔
        x.cast + (((16 : ℕ) : ZMod (2 ^ (a + 5))).cast : ZMod 8) = 2
      rw [ZMod.cast_natCast h8]
      have hz : ((16 : ℕ) : ZMod 8) = 0 := CharP.cast_eq_zero (ZMod 8) 8
      rw [hz, add_zero]
  have hneg : ∀ x : ZMod (2 ^ (a + 5)),
      x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8) ↔
        -x ∈ residueFinset (2 ^ (a + 5)) (6 : Fin 8) := by
    intro x
    rw [mem_residueFinset_iff_cast, mem_residueFinset_iff_cast, ZMod.cast_neg h8]
    constructor <;> intro hx
    · rw [hx]; decide
    · calc
        (x.cast : ZMod 8) = -(-(x.cast : ZMod 8)) := by simp
        _ = -(6 : ZMod 8) := congrArg Neg.neg hx
        _ = 2 := by decide
  have hsumE := Finset.sum_equiv e he
      (f := fun x ↦ (F (e x)).card) (g := fun x ↦ (F x).card) (by simp)
  have hsumNeg := Finset.sum_equiv (Equiv.neg (ZMod (2 ^ (a + 5)))) hneg
      (f := fun x ↦ (F (-x)).card) (g := fun x ↦ (F x).card) (by simp)
  rw [residueWeight, residueWeight]
  calc
    2 * (∑ x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8), (F x).card) +
        ∑ x ∈ residueFinset (2 ^ (a + 5)) (6 : Fin 8), (F x).card =
      ∑ x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8),
        ((F x).card + (F (e x)).card + (F (-x)).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumE, hsumNeg]
          omega
    _ ≤ ∑ _x ∈ residueFinset (2 ^ (a + 5)) (2 : Fin 8), 3 := by
      gcongr with x hx
      exact card_three_le_three_of_pairwise_cross_eq
        (triangle_cross_relations a F hF x hx).1
        (triangle_cross_relations a F hF x hx).2.1
        (triangle_cross_relations a F hF x hx).2.2
    _ = 3 * (4 * 2 ^ a) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (residueFinset (2 ^ (a + 5)) (2 : Fin 8)).card = 4 * 2 ^ a := by
        have hn : 2 ^ (a + 5) = 2 ^ (a + 2) * 8 := by
          rw [show a + 5 = (a + 2) + 3 by omega, pow_add]
          norm_num
        have hcard : ∀ {n m : ℕ} [NeZero n] [NeZero m], n = m * 8 →
            (residueFinset n (2 : Fin 8)).card = m := by
          intro n m hnI hmI hEq
          subst n
          exact residueFinset_card m (2 : Fin 8)
        calc
          (residueFinset (2 ^ (a + 5)) (2 : Fin 8)).card = 2 ^ (a + 2) :=
            hcard hn
          _ = 4 * 2 ^ a := by rw [pow_add]; norm_num [mul_comm]
      rw [hc]
      simp [mul_comm]

/-- For the two small eight-blocks, the identity supplies the middle vertex
of the `R₂/R₆` triangle gadget. -/
lemma two_six_bound_of_self_square (m : ℕ) [NeZero m]
    (F : ZMod (m * 8) → Finset (Fin 3))
    (hF : SquareSumColoring (m * 8) F)
    (hself : ∀ x ∈ residueFinset (m * 8) (2 : Fin 8), IsSquare (x + x)) :
    2 * residueWeight (m * 8) F (2 : Fin 8) +
        residueWeight (m * 8) F (6 : Fin 8) ≤ 3 * m := by
  let R2 := residueFinset (m * 8) (2 : Fin 8)
  let R6 := residueFinset (m * 8) (6 : Fin 8)
  have h8 : 8 ∣ m * 8 := dvd_mul_left 8 m
  have hneg : ∀ x, x ∈ R2 ↔ -x ∈ R6 := by
    intro x
    rw [mem_residueFinset_iff_cast, mem_residueFinset_iff_cast, ZMod.cast_neg h8]
    constructor
    · intro hx
      rw [hx]
      decide
    · intro hx
      calc
        (x.cast : ZMod 8) = -(-(x.cast : ZMod 8)) := by simp
        _ = -(6 : ZMod 8) := congrArg Neg.neg hx
        _ = 2 := by decide
  have hsumNeg : (∑ x ∈ R2, (F (-x)).card) = ∑ x ∈ R6, (F x).card := by
    simpa using Finset.sum_equiv (Equiv.neg (ZMod (m * 8))) hneg
      (f := fun x ↦ (F (-x)).card) (g := fun x ↦ (F x).card) (by simp)
  rw [residueWeight, residueWeight, two_mul]
  change (∑ x ∈ R2, (F x).card) + (∑ x ∈ R2, (F x).card) +
      (∑ x ∈ R6, (F x).card) ≤ _
  rw [← hsumNeg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    ∑ x ∈ R2, ((F x).card + (F x).card + (F (-x)).card) ≤
        ∑ _x ∈ R2, 3 := by
      gcongr with x hx
      apply card_three_le_three_of_pairwise_cross_eq
      · exact hF x x (hself x (by simpa [R2] using hx))
      · apply hF x (-x)
        simp
      · apply hF x (-x)
        simp
    _ = 3 * m := by simp [R2, residueFinset_card, mul_comm]

lemma r2_self_square_eight (x : ZMod 8)
    (hx : x ∈ residueFinset 8 (2 : Fin 8)) : IsSquare (x + x) := by
  have hxmod : x.val % 8 = 2 := by simpa [residueFinset] using hx
  have hxlt := x.val_lt
  refine ⟨2, ?_⟩
  rw [← ZMod.natCast_zmod_val x]
  have hv : x.val = 2 := by omega
  rw [hv]
  norm_num

lemma r2_self_square_sixteen (x : ZMod 16)
    (hx : x ∈ residueFinset 16 (2 : Fin 8)) : IsSquare (x + x) := by
  have hxmod : x.val % 8 = 2 := by simpa [residueFinset] using hx
  have hxlt := x.val_lt
  refine ⟨2, ?_⟩
  rw [← ZMod.natCast_zmod_val x]
  have hv : x.val = 2 ∨ x.val = 10 := by omega
  rcases hv with hv | hv <;> rw [hv] <;> decide

lemma two_six_bound_eight (F : ZMod 8 → Finset (Fin 3))
    (hF : SquareSumColoring 8 F) :
    2 * residueWeight 8 F (2 : Fin 8) + residueWeight 8 F (6 : Fin 8) ≤ 3 := by
  simpa using two_six_bound_of_self_square 1 F hF r2_self_square_eight

lemma two_six_bound_sixteen (F : ZMod 16 → Finset (Fin 3))
    (hF : SquareSumColoring 16 F) :
    2 * residueWeight 16 F (2 : Fin 8) + residueWeight 16 F (6 : Fin 8) ≤ 6 := by
  simpa using two_six_bound_of_self_square 2 F hF r2_self_square_sixteen

/-! ## Assembly of the eight fibre inequalities -/

lemma eight_block_bound_of_special (k : ℕ)
    (F : ZMod ((2 ^ k) * 8) → Finset (Fin 3))
    (hF : SquareSumColoring ((2 ^ k) * 8) F)
    (h04 : 16 * (residueWeight ((2 ^ k) * 8) F (0 : Fin 8) +
        residueWeight ((2 ^ k) * 8) F (4 : Fin 8)) ≤ 33 * 2 ^ k)
    (h26 : 2 * residueWeight ((2 ^ k) * 8) F (2 : Fin 8) +
        residueWeight ((2 ^ k) * 8) F (6 : Fin 8) ≤ 3 * 2 ^ k) :
    32 * (∑ x, (F x).card) ≤ 33 * ((2 ^ k) * 8) := by
  let w : Fin 8 → ℕ := fun r ↦ residueWeight ((2 ^ k) * 8) F r
  have h01 : w 0 = 0 ∨ w 1 = 0 ∨ (w 0 ≤ 2 ^ k ∧ w 1 ≤ 2 ^ k) := by
    simpa [w] using block_cross_alternative k F hF 0 1 (by decide)
  have h27 : w 2 = 0 ∨ w 7 = 0 ∨ (w 2 ≤ 2 ^ k ∧ w 7 ≤ 2 ^ k) := by
    simpa [w] using block_cross_alternative k F hF 2 7 (by decide)
  have h36 : w 3 = 0 ∨ w 6 = 0 ∨ (w 3 ≤ 2 ^ k ∧ w 6 ≤ 2 ^ k) := by
    simpa [w] using block_cross_alternative k F hF 3 6 (by decide)
  have h45 : w 4 = 0 ∨ w 5 = 0 ∨ (w 4 ≤ 2 ^ k ∧ w 5 ≤ 2 ^ k) := by
    simpa [w] using block_cross_alternative k F hF 4 5 (by decide)
  have hsquare4 : IsSquare (4 : ZMod ((2 ^ k) * 8)) := ⟨2, by norm_num⟩
  have h17 : w 1 + w 7 ≤ 3 * 2 ^ k := by
    simpa [w] using block_sub_pair_le k F hF 0 1 7 (by decide) (by decide)
      (by exact ⟨0, by simp⟩)
  have h35 : w 3 + w 5 ≤ 3 * 2 ^ k := by
    simpa [w] using block_sub_pair_le k F hF 0 3 5 (by decide) (by decide)
      (by exact ⟨0, by simp⟩)
  have h13 : w 1 + w 3 ≤ 3 * 2 ^ k := by
    simpa [w] using block_sub_pair_le k F hF 4 1 3 (by decide) (by decide) hsquare4
  have h57 : w 5 + w 7 ≤ 3 * 2 ^ k := by
    simpa [w] using block_sub_pair_le k F hF 4 5 7 (by decide) (by decide) hsquare4
  have h6 : 2 * w 6 ≤ 3 * 2 ^ k := by
    have h66 := block_sub_pair_le k F hF 4 6 6 (by decide) (by decide) hsquare4
    simpa [w, two_mul] using h66
  have hlin := los_eight_weight_linear_bound (2 ^ k)
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
    h01 h27 h36 h45 (by simpa [w] using h04) h17 h35 h13 h57 h6
    (by simpa [w] using h26)
  have hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 =
      ∑ x, (F x).card := by
    rw [← sum_residueWeight (2 ^ k) F, Fin.sum_univ_eight]
  calc
    32 * (∑ x, (F x).card) = 8 *
        (4 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)) := by
      rw [hsum]
      ring
    _ ≤ 8 * (33 * 2 ^ k) := Nat.mul_le_mul_left 8 hlin
    _ = 33 * ((2 ^ k) * 8) := by ring

/-! ## Low powers and the complete two-primary bound -/

lemma coloring_sum_le_modulus_of_self_square {n : ℕ} [NeZero n]
    (F : ZMod n → Finset (Fin 3)) (hF : SquareSumColoring n F)
    (hself : ∀ x : ZMod n, IsSquare (x + x)) :
    (∑ x : ZMod n, (F x).card) ≤ n := by
  calc
    (∑ x : ZMod n, (F x).card) ≤ ∑ _x : ZMod n, 1 := by
      gcongr with x
      rw [Finset.card_le_one]
      intro c hc d hd
      exact hF x x (hself x) c hc d hd
    _ = n := by simp [ZMod.card]

lemma coloring_bound_pow_zero
    (F : ZMod (2 ^ 0) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ 0) F) :
    32 * (∑ x, (F x).card) ≤ 33 * 2 ^ 0 := by
  have hself : ∀ x : ZMod (2 ^ 0), IsSquare (x + x) := by
    intro x
    refine ⟨0, ?_⟩
    have hx := x.val_lt
    norm_num at hx
    simp [hx]
  have hsum := coloring_sum_le_modulus_of_self_square F hF hself
  norm_num at hsum ⊢
  omega

lemma coloring_bound_pow_one
    (F : ZMod (2 ^ 1) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ 1) F) :
    32 * (∑ x, (F x).card) ≤ 33 * 2 ^ 1 := by
  have hself : ∀ x : ZMod (2 ^ 1), IsSquare (x + x) := by
    intro x
    refine ⟨0, ?_⟩
    have hx : x + x = 0 := by
      have htwo : (2 : ZMod (2 ^ 1)) = 0 := ZMod.natCast_self 2
      calc
        x + x = (2 : ZMod (2 ^ 1)) * x := by ring
        _ = 0 * x := by rw [htwo]
        _ = 0 := zero_mul x
    simp [hx]
  have hsum := coloring_sum_le_modulus_of_self_square F hF hself
  norm_num at hsum ⊢
  omega

lemma coloring_bound_pow_two
    (F : ZMod (2 ^ 2) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ 2) F) :
    32 * (∑ x, (F x).card) ≤ 33 * 2 ^ 2 := by
  have hsum : (∑ x, (F x).card) ≤ 4 := by
    simpa using squareSumColoring_four_bound F hF
  norm_num at hsum ⊢
  omega

/-- The bound at an arbitrary modulus, packaged as a proposition so that
equalities of the modulus transport the dependent fibre type at once. -/
def TwoPowerBound (n : ℕ) : Prop :=
  ∀ [NeZero n], ∀ F : ZMod n → Finset (Fin 3), SquareSumColoring n F →
    32 * (∑ x, (F x).card) ≤ 33 * n

theorem los_two_power_all (j : ℕ) : TwoPowerBound (2 ^ j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      by_cases hj0 : j = 0
      · subst j
        exact coloring_bound_pow_zero
      by_cases hj1 : j = 1
      · subst j
        exact coloring_bound_pow_one
      by_cases hj2 : j = 2
      · subst j
        exact coloring_bound_pow_two
      have hj : 3 ≤ j := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hblock : TwoPowerBound ((2 ^ k) * 8) := by
        unfold TwoPowerBound
        intro _inst G hG
        let : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by norm_num)⟩
        have hprevEq : 2 ^ (k + 1) = (2 ^ k) * 2 := by rw [pow_succ]
        have hprev : TwoPowerBound ((2 ^ k) * 2) :=
          (congrArg TwoPowerBound hprevEq).mp (ih (k + 1) (by omega))
        have hquarter := hprev (quarterPull (2 ^ k) G)
          (squareSumColoring_quarterPull hG)
        have h04 := quarterPull_residue_bound G hquarter
        have h26 : 2 * residueWeight ((2 ^ k) * 8) G (2 : Fin 8) +
            residueWeight ((2 ^ k) * 8) G (6 : Fin 8) ≤ 3 * 2 ^ k := by
          rcases k with _ | k
          · simpa using two_six_bound_eight G hG
          rcases k with _ | a
          · simpa using two_six_bound_sixteen G hG
          let Special (n : ℕ) : Prop := ∀ [NeZero n],
            ∀ G : ZMod n → Finset (Fin 3),
            SquareSumColoring n G →
            2 * residueWeight n G (2 : Fin 8) +
              residueWeight n G (6 : Fin 8) ≤ 3 * (4 * 2 ^ a)
          have htriEq : 2 ^ (a + 5) = (2 ^ (a + 1 + 1)) * 8 := by
            rw [show a + 5 = (a + 1 + 1) + 3 by omega, pow_add]
            norm_num
          have htri0 : Special (2 ^ (a + 5)) := by
            unfold Special
            intro _inst
            exact two_six_triangle_bound a
          have htri : Special ((2 ^ (a + 1 + 1)) * 8) :=
            (congrArg Special htriEq).mp htri0
          have ht := htri G hG
          have hp : 4 * 2 ^ a = 2 ^ (a + 1 + 1) := by
            rw [show a + 1 + 1 = a + 2 by omega, pow_add]
            norm_num
            ring
          simpa only [hp] using ht
        exact eight_block_bound_of_special k G hG h04 h26
      have hblockEq : 2 ^ (3 + k) = (2 ^ k) * 8 := by
        rw [pow_add]
        norm_num
        ring
      exact (congrArg TwoPowerBound hblockEq).mpr hblock

/-- The two-primary Lagarias--Odlyzko--Shearer bound, in the fibre form used
by the CRT assembly. -/
theorem los_two_power (j : ℕ) (F : ZMod (2 ^ j) → Finset (Fin 3))
    (hF : SquareSumColoring (2 ^ j) F) :
    32 * (∑ x, (F x).card) ≤ 33 * 2 ^ j :=
  (los_two_power_all j) F hF

/-! ### Upstream module `ErdosProblems/Erdos438/LOSModular.lean` -/

/-!
# The Lagarias--Odlyzko--Shearer modular bound

This file assembles the odd uniform triangle cover and the sharp two-primary
estimate through the Chinese remainder theorem.  The intermediate relation is
looped: diagonal pairs are retained, exactly as required by the literal
sumset condition `B + B`.
-/

private def colorFibers {u : ℕ} (A : Finset (ZMod u × Fin 3))
    (x : ZMod u) : Finset (Fin 3) :=
  Finset.univ.filter fun c ↦ (x, c) ∈ A

private lemma sum_colorFibers_card {u : ℕ} [NeZero u]
    (A : Finset (ZMod u × Fin 3)) :
    (∑ x : ZMod u, (colorFibers A x).card) = A.card := by
  classical
  have hfiber (x : ZMod u) :
      (colorFibers A x).card = (A.filter fun p ↦ p.1 = x).card := by
    apply Finset.card_bij (fun c _ ↦ (x, c))
    · intro c hc
      simp only [Finset.mem_filter]
      exact ⟨by simpa [colorFibers] using hc, trivial⟩
    · intro c₁ _ c₂ _ h
      exact congrArg Prod.snd h
    · rintro ⟨y, c⟩ hp
      simp only [Finset.mem_filter] at hp
      refine ⟨c, ?_, ?_⟩
      · simpa [colorFibers, hp.2] using hp.1
      · simp [hp.2]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
    (f := Prod.fst) (by simp)]
  apply Finset.sum_congr rfl
  intro x _
  exact (hfiber x).symm

private lemma colorFibers_squareSumColoring {u : ℕ} [NeZero u]
    (A : Finset (ZMod u × Fin 3))
    (hA : RelIndependent (RelProd (SquareSumRel u) K3Rel) A) :
    ∀ x y, IsSquare (x + y) →
      ∀ c ∈ colorFibers A x, ∀ d ∈ colorFibers A y, c = d := by
  intro x y hxy c hc d hd
  by_contra hcd
  apply hA (x := (x, c)) (y := (y, d))
  · simpa [colorFibers] using hc
  · simpa [colorFibers] using hd
  · refine ⟨?_, hcd⟩
    rcases hxy with ⟨z, hz⟩
    exact ⟨z, by simpa [pow_two] using hz.symm⟩

private lemma independent_card_le_of_coloring_bound {u : ℕ} [NeZero u]
    (htwo : ∀ F : ZMod u → Finset (Fin 3),
      (∀ x y, IsSquare (x + y) → ∀ c ∈ F x, ∀ d ∈ F y, c = d) →
      32 * ∑ x, (F x).card ≤ 33 * u)
    (A : Finset (ZMod u × Fin 3))
    (hA : RelIndependent (RelProd (SquareSumRel u) K3Rel) A) :
    A.card ≤ (33 * u) / 32 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 32)).2
  rw [mul_comm, ← sum_colorFibers_card A]
  exact htwo (colorFibers A) (colorFibers_squareSumColoring A hA)

private def crtImage {u v : ℕ} (h : u.Coprime v)
    (B : Finset (ZMod (u * v))) : Finset (ZMod u × ZMod v) :=
  B.image (ZMod.chineseRemainder h)

private lemma card_crtImage {u v : ℕ} (h : u.Coprime v)
    (B : Finset (ZMod (u * v))) :
    (crtImage h B).card = B.card := by
  rw [crtImage, Finset.card_image_iff.mpr]
  exact (ZMod.chineseRemainder h).injective.injOn

private lemma crtImage_independent {u v : ℕ} (h : u.Coprime v)
    (B : Finset (ZMod (u * v)))
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) :
    RelIndependent (RelProd (SquareSumRel u) (SquareSumRel v)) (crtImage h B) := by
  intro p hp q hq hpq
  rw [crtImage, Finset.mem_image] at hp hq
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  have hab : SquareSumRel (u * v) a b :=
    (squareSumRel_chineseRemainder h a b).2 hpq
  rcases hab with ⟨z, hz⟩
  exact hB a ha b hb ⟨z, by simpa [pow_two] using hz.symm⟩

private lemma cancel_cover_bound
    {D v u b k f : ℕ} (hD : 0 < D) (hpull : D * b ≤ f * k)
    (htwo : 32 * k ≤ 33 * u) (hcover : 3 * f = D * v) :
    32 * b ≤ 11 * (u * v) := by
  have hmul : D * (32 * b) ≤ D * (11 * (u * v)) := by
    calc
      D * (32 * b) = 32 * (D * b) := by ring
      _ ≤ 32 * (f * k) := Nat.mul_le_mul_left 32 hpull
      _ = f * (32 * k) := by ring
      _ ≤ f * (33 * u) := Nat.mul_le_mul_left f htwo
      _ = 11 * u * (3 * f) := by ring
      _ = D * (11 * (u * v)) := by rw [hcover]; ring
  exact Nat.le_of_mul_le_mul_left hmul hD

private theorem los_modular_of_uniform_odd_cover
    {u v : ℕ} [NeZero u] [NeZero v] (huv : u.Coprime v)
    (htwo : ∀ F : ZMod u → Finset (Fin 3),
      (∀ x y, IsSquare (x + y) → ∀ c ∈ F x, ∀ d ∈ F y, c = d) →
      32 * ∑ x, (F x).card ≤ 33 * u)
    {D : ℕ} {F : Multiset (Fin 3 → ZMod v)}
    (hD : 0 < D) (hUniform : UniformCover F D)
    (hCover : IsRelCover K3Rel (SquareSumRel v) F)
    (B : Finset (ZMod (u * v)))
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) :
    32 * B.card ≤ 11 * (u * v) := by
  let K := (33 * u) / 32
  have hpull : D * (crtImage huv B).card ≤ F.card * K := by
    apply uniform_relCover_transfer (SquareSumRel u) (SquareSumRel v) K3Rel
      hUniform hCover
    · intro A hA
      exact independent_card_le_of_coloring_bound htwo A hA
    · exact crtImage_independent huv B hB
  have hK : 32 * K ≤ 33 * u := by
    dsimp [K]
    omega
  have hmass : 3 * F.card = D * v := by
    simpa using three_mul_card_of_uniform hUniform
  rw [card_crtImage] at hpull
  exact cancel_cover_bound hD hpull hK hmass

private lemma twoPart_mul_oddPart (m : ℕ) :
    2 ^ m.factorization 2 * ordCompl[2] m = m := by
  exact Nat.ordProj_mul_ordCompl_eq_self m 2

private lemma twoPart_coprime_oddPart {m : ℕ} (hm : m ≠ 0) :
    Nat.Coprime (2 ^ m.factorization 2) (ordCompl[2] m) := by
  exact (Nat.coprime_ordCompl Nat.prime_two hm).pow_left _

private theorem los_modular_from_primary_inputs
    (hodd : ∀ (v : ℕ) [NeZero v], Odd v →
      ∃ D : ℕ, 0 < D ∧ ∃ F : Multiset (Fin 3 → ZMod v),
        UniformCover F D ∧ IsRelCover K3Rel (SquareSumRel v) F)
    (htwo : ∀ (j : ℕ) (F : ZMod (2 ^ j) → Finset (Fin 3)),
      (∀ x y, IsSquare (x + y) → ∀ c ∈ F x, ∀ d ∈ F y, c = d) →
      32 * ∑ x, (F x).card ≤ 33 * 2 ^ j)
    {m : ℕ} (hm : 1 ≤ m) (B : Finset (ZMod m))
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) :
    32 * B.card ≤ 11 * m := by
  let j := m.factorization 2
  let v := ordCompl[2] m
  have hm0 : m ≠ 0 := by omega
  have huv : Nat.Coprime (2 ^ j) v := by
    simpa [j, v] using twoPart_coprime_oddPart hm0
  have hv0 : v ≠ 0 := by
    exact (Nat.ordCompl_pos 2 hm0).ne'
  let _ : NeZero v := ⟨hv0⟩
  have hvodd : Odd v := (Nat.coprime_ordCompl Nat.prime_two hm0).odd_of_left
  obtain ⟨D, hD, F, hUniform, hCover⟩ := hodd v hvodd
  have hdecomp : 2 ^ j * v = m := by
    simpa [j, v] using twoPart_mul_oddPart m
  let e : ZMod m ≃+* ZMod (2 ^ j * v) := ZMod.ringEquivCongr hdecomp.symm
  let B' : Finset (ZMod (2 ^ j * v)) := B.image e
  have hB'_def : B' = B.image e := rfl
  have hcard : B'.card = B.card := by
    rw [hB'_def, Finset.card_image_iff.mpr]
    exact e.injective.injOn
  have hB' : ∀ a ∈ B', ∀ b ∈ B', ¬ IsSquare (a + b) := by
    intro a ha b hb hab
    rw [hB'_def, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    apply hB x hx y hy
    rcases hab with ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    simpa using congrArg e.symm hz
  have hcore :=
    los_modular_of_uniform_odd_cover huv (htwo j) hD hUniform hCover B' hB'
  rwa [hcard, hdecomp] at hcore

/-- **Lagarias--Odlyzko--Shearer modular theorem.**  A subset of
`ZMod m` whose pairwise sums (including diagonal sums) avoid squares has
cardinality at most `11m/32`. -/
theorem los_modular {m : ℕ} (hm : 1 ≤ m) (B : Finset (ZMod m))
    (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) :
    32 * B.card ≤ 11 * m := by
  exact los_modular_from_primary_inputs odd_uniform_triangle_cover los_two_power hm B hB

/-! ### Upstream module `ErdosProblems/Erdos438/Fourier.lean` -/

/-!
# Elementary finite Fourier analysis for Erdős problem 438

The character in this file is the literal exponential
`exp (2 * π * I * t * x / T)`.  Residues are used only internally to prove
orthogonality; in particular, no ring homomorphism `ZMod T → ℂ` is introduced.
-/

section

open scoped BigOperators ComplexConjugate

namespace Fourier

/-- The explicit additive character `e_T(tx)`. Frequencies and arguments are
integers so that negative frequencies require no modular subtraction. -/
noncomputable def phase (T : ℕ) (t x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) / (T : ℂ))

theorem phase_add_right (T : ℕ) (t x y : ℤ) :
    phase T t (x + y) = phase T t x * phase T t y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg_right (T : ℕ) (t x : ℤ) :
    phase T t (-x) = (phase T t x)⁻¹ := by
  rw [phase, phase, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem phase_neg_left (T : ℕ) (t x : ℤ) :
    phase T (-t) x = (phase T t x)⁻¹ := by
  rw [phase, phase, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem norm_phase (T : ℕ) (t x : ℤ) : ‖phase T t x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  norm_num

theorem conj_phase (T : ℕ) (t x : ℤ) :
    conj (phase T t x) = phase T t (-x) := by
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  norm_num [map_div, map_mul, map_ofNat]

private theorem phase_eq_stdAddChar (T : ℕ) [NeZero T] (t x : ℤ) :
    phase T t x = ZMod.stdAddChar ((t * x : ℤ) : ZMod T) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

/-- Complete character orthogonality, indexed by the concrete interval
`0 ≤ t < T`. -/
theorem phase_orthogonality (T : ℕ) [NeZero T] (x : ℤ) :
    (∑ t ∈ Finset.range T, phase T (t : ℤ) x) =
      if (x : ZMod T) = 0 then (T : ℂ) else 0 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ t : Fin T, phase T (t : ℤ) x) = _
  have horth := AddChar.sum_mulShift (x : ZMod T) (ZMod.isPrimitive_stdAddChar T)
  calc
    (∑ t : Fin T, phase T (t : ℤ) x) =
        ∑ u : ZMod T, ZMod.stdAddChar (u * (x : ZMod T)) := by
      apply Fintype.sum_equiv (ZMod.finEquiv T)
      intro t
      rw [phase_eq_stdAddChar]
      congr 2
      simp only [Int.cast_mul, Int.cast_natCast]
      congr 1
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt t.isLt]
      cases T with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ T => rfl
    _ = if (x : ZMod T) = 0 then (T : ℂ) else 0 := by
      convert horth using 1
      simp

/-- An unnormalized Fourier coefficient of a finite set of naturals. -/
noncomputable def coefficient (T : ℕ) (s : Finset ℕ) (t : ℤ) : ℂ :=
  ∑ x ∈ s, phase T t (x : ℤ)

/-- A weighted unnormalized transform on the concrete interval `[0,T)`. -/
noncomputable def transform (T : ℕ) (f : ℕ → ℂ) (t : ℤ) : ℂ :=
  ∑ x ∈ Finset.range T, f x * phase T t (x : ℤ)

/-- Complex-algebra Parseval.  This form avoids taking real parts and is the
one from which the norm-squared statement is derived. -/
theorem parseval_transform (T : ℕ) [NeZero T] (f : ℕ → ℂ) :
    (∑ t ∈ Finset.range T,
        conj (transform T f (t : ℤ)) * transform T f (t : ℤ)) =
      (T : ℂ) * ∑ x ∈ Finset.range T, conj (f x) * f x := by
  classical
  calc
    (∑ t ∈ Finset.range T,
        conj (transform T f (t : ℤ)) * transform T f (t : ℤ)) =
      ∑ t ∈ Finset.range T, ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T,
        (conj (f x) * conj (phase T (t : ℤ) (x : ℤ))) *
          (f y * phase T (t : ℤ) (y : ℤ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [transform, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T, ∑ t ∈ Finset.range T,
        (conj (f x) * conj (phase T (t : ℤ) (x : ℤ))) *
          (f y * phase T (t : ℤ) (y : ℤ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T,
        (conj (f x) * f y) *
          ∑ t ∈ Finset.range T, phase T (t : ℤ) ((y : ℤ) - x) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [conj_phase]
      calc
        (conj (f x) * phase T (t : ℤ) (-(x : ℤ))) *
              (f y * phase T (t : ℤ) (y : ℤ)) =
            (conj (f x) * f y) *
              (phase T (t : ℤ) (-(x : ℤ)) *
                phase T (t : ℤ) (y : ℤ)) := by ring
        _ = (conj (f x) * f y) *
              phase T (t : ℤ) ((y : ℤ) - x) := by
          rw [← phase_add_right]
          congr 2
          ring
    _ = ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T,
        (conj (f x) * f y) *
          (if x = y then (T : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [phase_orthogonality]
      congr 2
      simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
      rw [ZMod.natCast_eq_natCast_iff]
      apply propext
      constructor
      · intro hmod
        exact (hmod.eq_of_lt_of_lt (Finset.mem_range.mp hy)
          (Finset.mem_range.mp hx)).symm
      · rintro rfl
        rfl
    _ = (T : ℂ) * ∑ x ∈ Finset.range T, conj (f x) * f x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
      ring

/-- Parseval for a finite set contained in `[0,T)`. -/
theorem parseval_coefficient (T : ℕ) [NeZero T] (s : Finset ℕ)
    (hs : s ⊆ Finset.range T) :
    ∑ t ∈ Finset.range T, ‖coefficient T s (t : ℤ)‖ ^ 2 = T * s.card := by
  classical
  let f : ℕ → ℂ := fun x => if x ∈ s then 1 else 0
  have hf (t : ℤ) : transform T f t = coefficient T s t := by
    unfold transform coefficient
    calc
      (∑ x ∈ Finset.range T, f x * phase T t (x : ℤ)) =
          ∑ x ∈ s, f x * phase T t (x : ℤ) := by
        symm
        apply Finset.sum_subset hs
        intro x hx hxs
        simp [f, hxs]
      _ = ∑ x ∈ s, phase T t (x : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [f, hx]
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hnorm' (z : ℂ) : (‖z‖ : ℂ) ^ 2 = conj z * z := by
    rw [← Complex.ofReal_pow]
    exact hnorm z
  have hp :
      (∑ t ∈ Finset.range T, ‖coefficient T s (t : ℤ)‖ ^ 2) =
        T * ∑ x ∈ Finset.range T, ‖f x‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hnorm', ← hf]
    exact parseval_transform T f
  have hfsum : (∑ x ∈ Finset.range T, ‖f x‖ ^ 2) = s.card := by
    calc
      (∑ x ∈ Finset.range T, ‖f x‖ ^ 2) =
          ∑ x ∈ s, ‖f x‖ ^ 2 := by
        symm
        apply Finset.sum_subset hs
        intro x hx hxs
        simp [f, hxs]
      _ = ∑ _x ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [f, hx]
      _ = s.card := by simp
  simpa [hfsum] using hp

/-- The exact number (cast to `ℂ`) of ordered pairs whose sum belongs to
`S`. -/
noncomputable def pairSumCount (X Y S : Finset ℕ) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ Y, if x + y ∈ S then 1 else 0

/-- Exact finite Fourier pair/square count.  The hypotheses are the explicit
"no wrap" conditions: every source sum and every target is below `T`. -/
theorem pairSumCount_eq_fourier (T : ℕ) [NeZero T]
    (X Y S : Finset ℕ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x + y < T)
    (hS : S ⊆ Finset.range T) :
    (T : ℂ) * pairSumCount X Y S =
      ∑ t ∈ Finset.range T,
        coefficient T X (t : ℤ) * coefficient T Y (t : ℤ) *
          coefficient T S (-(t : ℤ)) := by
  classical
  symm
  calc
    (∑ t ∈ Finset.range T,
        coefficient T X (t : ℤ) * coefficient T Y (t : ℤ) *
          coefficient T S (-(t : ℤ))) =
      ∑ t ∈ Finset.range T, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ S,
        (phase T (t : ℤ) (x : ℤ) * phase T (t : ℤ) (y : ℤ)) *
          phase T (-(t : ℤ)) (z : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [coefficient, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := S) (t := Y)]
      simp_rw [Finset.sum_comm (s := S) (t := X)]
      rw [Finset.sum_comm (s := Y) (t := X)]
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ S, ∑ t ∈ Finset.range T,
        (phase T (t : ℤ) (x : ℤ) * phase T (t : ℤ) (y : ℤ)) *
          phase T (-(t : ℤ)) (z : ℤ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ S,
        ∑ t ∈ Finset.range T,
          phase T (t : ℤ) (((x : ℤ) + y) - z) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro t ht
      rw [phase_neg_left, ← phase_neg_right]
      rw [← phase_add_right, ← phase_add_right]
      congr 1
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ S,
        (if x + y = z then (T : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      rw [phase_orthogonality]
      have hcond :
          (((((x : ℤ) + y) - z : ℤ) : ZMod T) = 0) ↔ x + y = z := by
        push_cast
        rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
        constructor
        · intro hmod
          have hzT : z < T := Finset.mem_range.mp (hS hz)
          have hsumT : x + y < T := hXY x hx y hy
          exact hmod.eq_of_lt_of_lt hsumT hzT
        · rintro rfl
          rfl
      simp only [hcond]
    _ = ∑ x ∈ X, ∑ y ∈ Y,
        (if x + y ∈ S then (T : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hmem : x + y ∈ S
      · rw [Finset.sum_eq_single (x + y)]
        · simp [hmem]
        · intro z hz hne
          simp [hne.symm]
        · intro hnot
          exact (hnot hmem).elim
      · simp [hmem]
    _ = (T : ℂ) * pairSumCount X Y S := by
      rw [pairSumCount, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hmem : x + y ∈ S <;> simp [hmem]

/-- The square numbers in the half-open interval `[0,T)`. -/
def squaresBelow (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter IsSquare

theorem squaresBelow_subset_range (T : ℕ) :
    squaresBelow T ⊆ Finset.range T :=
  Finset.filter_subset _ _

/-- Number of ordered pairs whose sum is a square below `T`. -/
noncomputable def squarePairCount (T : ℕ) (X Y : Finset ℕ) : ℂ :=
  pairSumCount X Y (squaresBelow T)

/-- The square-specialized exact Fourier identity.  The strict sum bound is
what turns cyclic congruence into literal equality, so the theorem has no
wrap-around terms. -/
theorem squarePairCount_eq_fourier (T : ℕ) [NeZero T]
    (X Y : Finset ℕ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x + y < T) :
    (T : ℂ) * squarePairCount T X Y =
      ∑ t ∈ Finset.range T,
        coefficient T X (t : ℤ) * coefficient T Y (t : ℤ) *
          coefficient T (squaresBelow T) (-(t : ℤ)) := by
  exact pairSumCount_eq_fourier T X Y (squaresBelow T) hXY
    (squaresBelow_subset_range T)

/-- Cauchy--Schwarz on any chosen set of frequencies.  This is the exact
minor-arc estimate used after bounding the square coefficient pointwise. -/
theorem minorArc_cauchy_bound (U : Finset ℕ) (F G H : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hH : ∀ t ∈ U, ‖H t‖ ≤ B) :
    ‖∑ t ∈ U, F t * G t * H t‖ ≤
      B * Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖G t‖ ^ 2) := by
  have hcs :
      (∑ t ∈ U, ‖F t‖ * ‖G t‖) ≤
        Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖G t‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt U (fun t => ‖F t‖) (fun t => ‖G t‖)
  calc
    ‖∑ t ∈ U, F t * G t * H t‖ ≤
        ∑ t ∈ U, ‖F t * G t * H t‖ := by
      exact norm_sum_le _ _
    _ = ∑ t ∈ U, (‖F t‖ * ‖G t‖) * ‖H t‖ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [norm_mul, norm_mul]
    _ ≤ ∑ t ∈ U, (‖F t‖ * ‖G t‖) * B := by
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left (hH t ht)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = B * ∑ t ∈ U, ‖F t‖ * ‖G t‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ ≤ B * (Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖G t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs hB
    _ = B * Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖G t‖ ^ 2) := by ring

end Fourier

end

/-! ### Upstream module `ErdosProblems/Erdos387/AdditiveCharacterOrthogonality.lean` -/

/-!
# Finite additive-character orthogonality

This file records the exact finite identities used when the high-moment
argument of BNPZ Lemma 9.2 is opened.  Keeping these identities separate
from the later dyadic and divisor bookkeeping makes clear that no analytic
estimate is hidden in the character-orthogonality step.
-/

/-! ### Upstream module `ErdosProblems/Erdos387/KloostermanOrthogonality.lean` -/

/-!
# Elementary mean-square identities for Kloosterman phases

The pointwise Weil estimate is deeper, but its surrounding mean-square
structure is pure finite Fourier analysis.  This file isolates the exact
identity available without any unproved character-sum input.
-/

/-! ### Upstream module `ErdosProblems/Erdos387/InverseWeylDifferencing.lean` -/

/-!
# Weyl differencing for reciprocal additive phases

This file records the exact phase after any finite list of positive-shift
correlations.  It is independent of the later analytic estimate for the
resulting rational-function character sum.
-/

namespace Erdos387

open scoped BigOperators ComplexConjugate

namespace InverseWeyl

/-- Correlation with the translate by the positive shift `h+1`. -/
def positiveShiftCorrelation
    (z : ℕ → ℂ) (h x : ℕ) : ℂ :=
  z (x + h + 1) * conj (z x)

end InverseWeyl

end Erdos387

/-! ### Upstream module `ErdosProblems/Erdos387/FiniteWeylInequality.lean` -/

/-!
# A finite positive-shift Weyl inequality

The result is purely algebraic: expand a squared finite sum, separate the
diagonal, and reindex the strict upper triangle by its positive gap.
-/

namespace Erdos387

open scoped BigOperators ComplexConjugate

namespace FiniteWeyl

def strictUpperCorrelation (z : ℕ → ℂ) (P : ℕ) : ℂ :=
  ∑ x ∈ Finset.range P, ∑ y ∈ Finset.range x,
    z x * conj (z y)

theorem sum_mul_conj_sum_eq_diagonal_add_strictUpper
    (z : ℕ → ℂ) (P : ℕ) :
    (∑ x ∈ Finset.range P, z x) *
        conj (∑ x ∈ Finset.range P, z x) =
      (∑ x ∈ Finset.range P, z x * conj (z x)) +
        strictUpperCorrelation z P + conj (strictUpperCorrelation z P) := by
  induction P with
  | zero => simp [strictUpperCorrelation]
  | succ P ih =>
      have hupper : strictUpperCorrelation z (P + 1) =
          strictUpperCorrelation z P +
            ∑ y ∈ Finset.range P, z P * conj (z y) := by
        simp [strictUpperCorrelation, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, map_add, hupper]
      simp only [Finset.sum_range_succ, map_add, starRingEnd_apply]
      simp_rw [← Finset.mul_sum]
      simp only [← star_sum, star_mul, star_star]
      simp only [Complex.star_def] at ih ⊢
      linear_combination ih

theorem norm_sum_range_sq_le_add_two_norm_strictUpper
    (z : ℕ → ℂ) (P : ℕ)
    (hz : ∀ x < P, ‖z x‖ = 1) :
    ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
      P + 2 * ‖strictUpperCorrelation z P‖ := by
  have hdiag :
      (∑ x ∈ Finset.range P, z x * conj (z x)) = (P : ℂ) := by
    calc
      (∑ x ∈ Finset.range P, z x * conj (z x)) =
          ∑ _x ∈ Finset.range P, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Complex.mul_conj']
        rw [hz x (Finset.mem_range.mp hx)]
        norm_num
      _ = (P : ℂ) := by simp
  have hnormExpand :
      ‖∑ x ∈ Finset.range P, z x‖ ^ 2 =
        ‖(P : ℂ) + strictUpperCorrelation z P +
          conj (strictUpperCorrelation z P)‖ := by
    calc
      ‖∑ x ∈ Finset.range P, z x‖ ^ 2 =
          ‖(∑ x ∈ Finset.range P, z x) *
            conj (∑ x ∈ Finset.range P, z x)‖ := by
        rw [norm_mul, Complex.norm_conj, pow_two]
      _ = ‖(∑ x ∈ Finset.range P, z x * conj (z x)) +
            strictUpperCorrelation z P +
              conj (strictUpperCorrelation z P)‖ := by
        rw [sum_mul_conj_sum_eq_diagonal_add_strictUpper]
      _ = _ := by rw [hdiag]
  rw [hnormExpand]
  calc
    ‖(P : ℂ) + strictUpperCorrelation z P +
        conj (strictUpperCorrelation z P)‖ ≤
      ‖(P : ℂ)‖ + ‖strictUpperCorrelation z P‖ +
        ‖conj (strictUpperCorrelation z P)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = P + 2 * ‖strictUpperCorrelation z P‖ := by
      rw [Complex.norm_natCast, Complex.norm_conj]
      ring

theorem strictUpperCorrelation_eq_sum_positiveShift
    (z : ℕ → ℂ) (P : ℕ) :
    strictUpperCorrelation z P =
      ∑ h ∈ Finset.range P, ∑ y ∈ Finset.range (P - h - 1),
        InverseWeyl.positiveShiftCorrelation z h y := by
  rw [strictUpperCorrelation, Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij
      (fun p _ => ⟨p.1 - p.2 - 1, p.2⟩)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    exact ⟨by omega, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
    apply Sigma.ext
    · omega
    · exact heq_of_eq hxy.2
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨p.2 + p.1 + 1, p.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · apply Sigma.ext
      · change p.2 + p.1 + 1 - p.2 - 1 = p.1
        omega
      · rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hx : p.2 + (p.1 - p.2 - 1) + 1 = p.1 := by omega
    change z p.1 * conj (z p.2) =
      InverseWeyl.positiveShiftCorrelation z (p.1 - p.2 - 1) p.2
    simp only [InverseWeyl.positiveShiftCorrelation, hx]

/-- First finite Weyl-differencing inequality in positive-shift form. -/
theorem norm_sum_range_sq_le_sum_positiveShift
    (z : ℕ → ℂ) (P : ℕ) (hz : ∀ x < P, ‖z x‖ = 1) :
    ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
      P + 2 * ∑ h ∈ Finset.range P,
        ‖∑ y ∈ Finset.range (P - h - 1),
          InverseWeyl.positiveShiftCorrelation z h y‖ := by
  have hbase := norm_sum_range_sq_le_add_two_norm_strictUpper z P hz
  rw [strictUpperCorrelation_eq_sum_positiveShift] at hbase
  calc
    ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
        P + 2 * ‖∑ h ∈ Finset.range P,
          ∑ y ∈ Finset.range (P - h - 1),
            InverseWeyl.positiveShiftCorrelation z h y‖ := hbase
    _ ≤ P + 2 * ∑ h ∈ Finset.range P,
        ‖∑ y ∈ Finset.range (P - h - 1),
          InverseWeyl.positiveShiftCorrelation z h y‖ := by
      gcongr
      exact norm_sum_le _ _

end FiniteWeyl

end Erdos387

/-! ### Upstream module `ErdosProblems/Erdos587/Analytic.lean` -/

namespace Erdos587

/-- The standard phase `e(x) = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Real.fourierChar x

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  change ((Real.fourierChar (x + y) : Circle) : ℂ) =
    ((Real.fourierChar x : Circle) : ℂ) * Real.fourierChar y
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x) := by
  change ((Real.fourierChar (-x) : Circle) : ℂ) =
    starRingEnd ℂ ((Real.fourierChar x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

lemma phase_sub (x y : ℝ) :
    phase (x - y) = phase x * starRingEnd ℂ (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

lemma phase_nat_mul (x : ℝ) (n : ℕ) : phase (n * x) = phase x ^ n := by
  change ((Real.fourierChar (n * x) : Circle) : ℂ) =
    ((Real.fourierChar x : Circle) : ℂ) ^ n
  rw [show (n : ℝ) * x = n • x by simp, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

/-- Differencing a quadratic phase produces a linear phase. -/
lemma quadratic_phase_correlation (α β : ℝ) (z h : ℕ) :
    phase (α * (z + h : ℕ) ^ 2 + β * (z + h : ℕ)) *
        starRingEnd ℂ (phase (α * (z : ℕ) ^ 2 + β * z)) =
      phase (2 * α * h * z + α * h ^ 2 + β * h) := by
  rw [← phase_sub]
  congr 1
  push_cast
  ring

/-- Distance from a real number to the nearest integer. -/
noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma nearestIntDist_nonneg (x : ℝ) : 0 ≤ nearestIntDist x :=
  abs_nonneg _

lemma fourierChar_intCast (n : ℤ) :
    ((Real.fourierChar (n : ℝ) : Circle) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  rw [show (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The Fourier character only depends on a real number modulo `ℤ`. -/
lemma fourierChar_sub_round (x : ℝ) :
    ((Real.fourierChar (x - (round x : ℝ)) : Circle) : ℂ) =
      Real.fourierChar x := by
  rw [AddChar.map_sub_eq_div, Circle.coe_div, fourierChar_intCast, div_one]

/-- The chord cut out by the Fourier character controls distance to the
nearest integer. -/
lemma four_mul_nearestIntDist_le_norm_fourierChar_sub_one (x : ℝ) :
    4 * nearestIntDist x ≤
      ‖((Real.fourierChar x : Circle) : ℂ) - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / 2 := by
    simpa [y] using (abs_sub_round x)
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin harg
  have hscale : 2 / Real.pi * |Real.pi * y| = 2 * |y| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  have hreal : 4 * |y| ≤ 2 * |Real.sin (Real.pi * y)| := by
    rw [hscale] at hsin
    nlinarith
  have hnorm :
      ‖((Real.fourierChar y : Circle) : ℂ) - 1‖ =
        2 * |Real.sin (Real.pi * y)| := by
    rw [Real.fourierChar_apply]
    rw [show (↑(2 * Real.pi * y) : ℂ) * Complex.I =
        Complex.I * (2 * Real.pi * y : ℝ) by push_cast; ring]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    norm_num [abs_mul]
    congr 2
    ring
  rw [← fourierChar_sub_round x]
  change 4 * |y| ≤ ‖((Real.fourierChar y : Circle) : ℂ) - 1‖
  rwa [hnorm]

/-- The geometric-sum estimate used after Weyl differencing.  This is the
normed-field form of the familiar `min(N, ‖ω‖⁻¹)` bound. -/
lemma norm_geom_sum_le_min (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, ζ ^ k‖ ≤
      min (N : ℝ) (2 / ‖ζ - 1‖) := by
  apply le_min
  · calc
      ‖∑ k ∈ Finset.range N, ζ ^ k‖
          ≤ ∑ k ∈ Finset.range N, ‖ζ ^ k‖ := norm_sum_le _ _
      _ = N := by simp [norm_pow, hζ]
  · rw [geom_sum_eq hζ1, norm_div]
    have hden : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1)
    rw [div_le_div_iff_of_pos_right hden]
    calc
      ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hζ]

/-- Geometric exponential sum bounded by the inverse distance of its
frequency to the nearest integer. -/
lemma norm_fourier_geom_sum_le_min (x : ℝ) (hx : nearestIntDist x ≠ 0) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, (((Real.fourierChar x : Circle) : ℂ) ^ k)‖ ≤
      min (N : ℝ) (1 / (2 * nearestIntDist x)) := by
  let ζ : ℂ := Real.fourierChar x
  have hζnorm : ‖ζ‖ = 1 := Circle.norm_coe _
  have hdistpos : 0 < nearestIntDist x :=
    (nearestIntDist_nonneg x).lt_of_ne' hx
  have hchord : 4 * nearestIntDist x ≤ ‖ζ - 1‖ := by
    exact four_mul_nearestIntDist_le_norm_fourierChar_sub_one x
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hchord
    nlinarith
  have hchordpos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1)
  refine (norm_geom_sum_le_min ζ hζnorm hζ1 N).trans ?_
  apply min_le_min le_rfl
  rw [div_le_div_iff₀ hchordpos (by positivity : 0 < 2 * nearestIntDist x)]
  nlinarith

/-- A finite quadratic exponential sum on `[0,N)`. -/
noncomputable def quadraticSum (α β : ℝ) (N : ℕ) : ℂ :=
  ∑ z ∈ Finset.range N, phase (α * (z : ℝ) ^ 2 + β * z)

/-- Exact autocorrelation formula for a quadratic phase over a truncated
range. -/
lemma quadratic_correlation_sum (α β : ℝ) (N h : ℕ) :
    (∑ z ∈ Finset.range (N - h),
        phase (α * (z + h : ℕ) ^ 2 + β * (z + h : ℕ)) *
          starRingEnd ℂ (phase (α * (z : ℕ) ^ 2 + β * z))) =
      phase (α * h ^ 2 + β * h) *
        ∑ z ∈ Finset.range (N - h), phase (2 * α * h) ^ z := by
  calc
    (∑ z ∈ Finset.range (N - h),
        phase (α * (z + h : ℕ) ^ 2 + β * (z + h : ℕ)) *
          starRingEnd ℂ (phase (α * (z : ℕ) ^ 2 + β * z))) =
        ∑ z ∈ Finset.range (N - h),
          phase (2 * α * h * z + α * h ^ 2 + β * h) := by
      apply Finset.sum_congr rfl
      intro z _
      exact quadratic_phase_correlation α β z h
    _ = ∑ z ∈ Finset.range (N - h),
          phase (α * h ^ 2 + β * h) * phase ((z : ℝ) * (2 * α * h)) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← phase_add]
      congr 1
      ring
    _ = phase (α * h ^ 2 + β * h) *
          ∑ z ∈ Finset.range (N - h), phase ((z : ℝ) * (2 * α * h)) := by
      rw [Finset.mul_sum]
    _ = phase (α * h ^ 2 + β * h) *
          ∑ z ∈ Finset.range (N - h), phase (2 * α * h) ^ z := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      exact phase_nat_mul (2 * α * h) z

/-- The autocorrelation is controlled by a geometric sum. -/
lemma norm_quadratic_correlation_sum_le (α β : ℝ) (N h : ℕ)
    (hfreq : nearestIntDist (2 * α * h) ≠ 0) :
    ‖∑ z ∈ Finset.range (N - h),
        phase (α * (z + h : ℕ) ^ 2 + β * (z + h : ℕ)) *
          starRingEnd ℂ (phase (α * (z : ℕ) ^ 2 + β * z))‖ ≤
      min ((N - h : ℕ) : ℝ) (1 / (2 * nearestIntDist (2 * α * h))) := by
  rw [quadratic_correlation_sum, norm_mul, norm_phase, one_mul]
  exact norm_fourier_geom_sum_le_min (2 * α * h) hfreq (N - h)

/-- The harmonic-sum estimate used after grouping correlation frequencies by
their residue modulo the denominator. -/
lemma sum_Icc_inv_natCast_le_one_add_log (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, ((r : ℝ)⁻¹)) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log n

/-- Scaled harmonic estimate in the exact form of the nonzero-residue term in
the quadratic Weyl bound. -/
lemma sum_Icc_natCast_div_le (q n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, (q : ℝ) / r) ≤
      q * (1 + Real.log n) := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_Icc_inv_natCast_le_one_add_log n)
    (Nat.cast_nonneg q)

/-- A set contained in `[1,X]` and lying in one residue class modulo `h`
has at most `X / h + 1` elements.  Mapping to the quotient by `h` gives a
short proof which remains useful when the residue class is specified only
implicitly. -/
lemma card_le_div_add_one_of_pairwise_modEq {s : Finset ℕ} {X h : ℕ}
    (hsX : s ⊆ Finset.Icc 1 X) (_hh : 0 < h)
    (hmod : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD h]) :
    s.card ≤ X / h + 1 := by
  let f : ℕ → ℕ := fun a ↦ a / h
  have hinj : Set.InjOn f s := by
    intro a ha b hb hab
    have hrem : a % h = b % h := hmod a ha b hb
    have hda : h * (a / h) + a % h = a := Nat.div_add_mod a h
    have hdb : h * (b / h) + b % h = b := Nat.div_add_mod b h
    dsimp [f] at hab
    calc
      a = h * (a / h) + a % h := hda.symm
      _ = h * (b / h) + b % h := by rw [hab, hrem]
      _ = b := hdb
  have himage : s.image f ⊆ Finset.range (X / h + 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [Finset.mem_range]
    have haX : a ≤ X := (Finset.mem_Icc.mp (hsX ha)).2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right haX)
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (X / h + 1)).card := Finset.card_le_card himage
    _ = X / h + 1 := Finset.card_range _

end Erdos587

/-! ### Upstream module `ErdosProblems/Erdos438/QuadraticWeyl.lean` -/

/-!
# A completed quadratic Weyl estimate for Erdős problem 438

This file isolates the analytic estimate used in the Khalfalah--Lodha--
Szemerédi shifting argument.  We use the explicit phase `e(x) = exp(2πix)`
and sums over the half-open interval `[0,L)`.
-/

section

open _root_.Filter
namespace QuadraticWeyl

/-- Dirichlet approximation with a reduced numerator and denominator. -/
theorem dirichletApproximationReduced (θ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (b : ℕ),
      1 ≤ b ∧ b ≤ Q ∧ Nat.Coprime a.natAbs b ∧
        |θ - (a : ℝ) / (b : ℝ)| ≤ 1 / ((b : ℝ) * (Q : ℝ)) := by
  obtain ⟨q, happrox, hden⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le θ (by omega : 0 < Q)
  refine ⟨q.num, q.den, q.den_pos, hden, q.reduced, ?_⟩
  have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast q.num_div_den.symm
  rw [hcast] at happrox
  refine happrox.trans ?_
  have hb : (0 : ℝ) < q.den := by positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  apply one_div_le_one_div_of_le (mul_pos hb hQr)
  nlinarith

theorem nearestIntDist_eq_circleNorm (x : ℝ) :
    Erdos587.nearestIntDist x = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]
  simp [Erdos587.nearestIntDist]

/-- Distance to the nearest integer is `1`-Lipschitz. -/
theorem nearestIntDist_le_add_abs_sub (x y : ℝ) :
    Erdos587.nearestIntDist x ≤
      |x - y| + Erdos587.nearestIntDist y := by
  rw [nearestIntDist_eq_circleNorm, nearestIntDist_eq_circleNorm]
  have htri :
      ‖(x : AddCircle (1 : ℝ))‖ ≤
        ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖ +
          ‖(y : AddCircle (1 : ℝ))‖ := by
    convert norm_add_le (((x - y : ℝ) : AddCircle (1 : ℝ)))
      ((y : ℝ) : AddCircle (1 : ℝ)) using 1
    all_goals simp
  refine htri.trans (add_le_add ?_ le_rfl)
  rw [AddCircle.norm_eq]
  simpa using (round_le (x - y) 0)

/-- Exact nearest-integer distance of a rational number with natural
numerator and positive denominator. -/
theorem nearestIntDist_nat_div (m b : ℕ) :
    Erdos587.nearestIntDist ((m : ℝ) / b) =
      (min (m % b) (b - m % b) : ℕ) / (b : ℝ) := by
  simpa [Erdos587.nearestIntDist] using
    (abs_sub_round_div_natCast_eq (α := ℝ) (m := m) (n := b))

/-- The quadratic exponential sum of length `L`. -/
noncomputable def squareExpSum (θ : ℝ) (L : ℕ) : ℂ :=
  Erdos587.quadraticSum θ 0 L

/-- Reversing the sign of the frequency conjugates the quadratic sum, so it
does not change its norm. -/
theorem norm_squareExpSum_neg (θ : ℝ) (L : ℕ) :
    ‖squareExpSum (-θ) L‖ = ‖squareExpSum θ L‖ := by
  have hconj : squareExpSum (-θ) L =
      starRingEnd ℂ (squareExpSum θ L) := by
    simp only [squareExpSum, Erdos587.quadraticSum, neg_mul, zero_mul,
      add_zero, map_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [← Erdos587.phase_neg]
  rw [hconj]
  exact norm_star _

/-- The usual geometric-sum majorant after one Weyl differencing step. -/
noncomputable def correlationMajorant (θ : ℝ) (L h : ℕ) : ℝ :=
  if Erdos587.nearestIntDist (2 * θ * h) = 0 then (L - h : ℕ)
  else min ((L - h : ℕ) : ℝ)
    (1 / (2 * Erdos587.nearestIntDist (2 * θ * h)))

/-- Every quadratic autocorrelation is bounded by `correlationMajorant`. -/
theorem norm_correlation_le_majorant (θ : ℝ) (L h : ℕ) :
    ‖∑ z ∈ Finset.range (L - h),
        Erdos587.phase (θ * (z + h : ℕ) ^ 2) *
          starRingEnd ℂ (Erdos587.phase (θ * (z : ℕ) ^ 2))‖ ≤
      correlationMajorant θ L h := by
  by_cases hf : Erdos587.nearestIntDist (2 * θ * h) = 0
  · rw [correlationMajorant, if_pos hf]
    calc
      ‖∑ z ∈ Finset.range (L - h),
          Erdos587.phase (θ * (z + h : ℕ) ^ 2) *
            starRingEnd ℂ (Erdos587.phase (θ * (z : ℕ) ^ 2))‖
          ≤ ∑ z ∈ Finset.range (L - h),
              ‖Erdos587.phase (θ * (z + h : ℕ) ^ 2) *
                starRingEnd ℂ (Erdos587.phase (θ * (z : ℕ) ^ 2))‖ :=
            norm_sum_le _ _
      _ = (L - h : ℕ) := by
        simp [Erdos587.norm_phase]
  · rw [correlationMajorant, if_neg hf]
    simpa using Erdos587.norm_quadratic_correlation_sum_le θ 0 L h hf

/-- One-step Weyl differencing, with all correlation sums replaced by their
explicit geometric majorants. -/
theorem norm_squareExpSum_sq_le (θ : ℝ) (L : ℕ) :
    ‖squareExpSum θ L‖ ^ 2 ≤
      L + 2 * ∑ h ∈ Finset.range L, correlationMajorant θ L (h + 1) := by
  have hweyl := Erdos387.FiniteWeyl.norm_sum_range_sq_le_sum_positiveShift
    (fun z : ℕ => Erdos587.phase (θ * (z : ℝ) ^ 2)) L
    (fun z _hz => Erdos587.norm_phase _)
  change ‖squareExpSum θ L‖ ^ 2 ≤ _
  rw [squareExpSum, Erdos587.quadraticSum]
  simp only [zero_mul, add_zero] at hweyl ⊢
  refine hweyl.trans ?_
  gcongr with h hh
  change
    ‖∑ y ∈ Finset.range (L - h - 1),
        Erdos587.phase (θ * ((y + h + 1 : ℕ) : ℝ) ^ 2) *
          starRingEnd ℂ (Erdos587.phase (θ * (y : ℝ) ^ 2))‖ ≤
      correlationMajorant θ L (h + 1)
  have hsub : L - h - 1 = L - (h + 1) := by omega
  rw [hsub]
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
    norm_correlation_le_majorant θ L (h + 1)

/-! ## Harmonic aggregation of rationally approximated correlations -/

/-- Integers in `[1,L]` whose twisted doubled residue is `r`. -/
def residueFiber (a b L r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun h => (2 * a * h) % b = r

private lemma div_gcd_two_pos {b : ℕ} (hb : 0 < b) :
    0 < b / b.gcd 2 := by
  exact Nat.div_pos (Nat.gcd_le_left 2 hb) (Nat.gcd_pos_of_pos_left 2 hb)

private lemma div_div_gcd_two_add_one_le (L b : ℕ) (hb : 0 < b) :
    L / (b / b.gcd 2) + 1 ≤ 2 * (L / b + 1) := by
  let k := b / b.gcd 2
  have hk : 0 < k := div_gcd_two_pos hb
  have hg : b.gcd 2 ≤ 2 := Nat.gcd_le_right b (by omega)
  have hgdvd : b.gcd 2 ∣ b := Nat.gcd_dvd_left b 2
  have hbk : b ≤ 2 * k := by
    have heq : b.gcd 2 * k = b := by
      dsimp [k]
      exact Nat.mul_div_cancel' hgdvd
    nlinarith
  have hlt : L < (L / b + 1) * b := by
    simpa [mul_comm] using Nat.lt_mul_div_succ L hb
  have hlt' : L < (2 * (L / b + 1)) * k := by
    calc
      L < (L / b + 1) * b := hlt
      _ ≤ (L / b + 1) * (2 * k) := Nat.mul_le_mul_left _ hbk
      _ = (2 * (L / b + 1)) * k := by ring
  have hdiv : L / k < 2 * (L / b + 1) :=
    (Nat.div_lt_iff_lt_mul hk).2 hlt'
  change L / k + 1 ≤ 2 * (L / b + 1)
  omega

theorem card_residueFiber_le (a b L r : ℕ) (hb : 0 < b)
    (ha : a.Coprime b) :
    (residueFiber a b L r).card ≤ 2 * (L / b + 1) := by
  let k := b / b.gcd 2
  have hk : 0 < k := div_gcd_two_pos hb
  have hpair : ∀ x ∈ residueFiber a b L r,
      ∀ y ∈ residueFiber a b L r, x ≡ y [MOD k] := by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hab : 2 * a * x ≡ 2 * a * y [MOD b] := hx'.trans hy'.symm
    have ha' : a * (2 * x) ≡ a * (2 * y) [MOD b] := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hab
    have hba : b.gcd a = 1 := by simpa [Nat.gcd_comm] using ha.gcd_eq_one
    have htwo : 2 * x ≡ 2 * y [MOD b] :=
      Nat.ModEq.cancel_left_of_coprime hba ha'
    exact Nat.ModEq.cancel_left_div_gcd hb htwo
  calc
    (residueFiber a b L r).card ≤ L / k + 1 :=
      Erdos587.card_le_div_add_one_of_pairwise_modEq
        (fun h hh => Finset.filter_subset _ _ hh) hk hpair
    _ ≤ 2 * (L / b + 1) := div_div_gcd_two_add_one_le L b hb

def residueDistance (a b h : ℕ) : ℕ :=
  min ((2 * a * h) % b) (b - (2 * a * h) % b)

def distanceFiber (a b L d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun h => residueDistance a b h = d

theorem distanceFiber_zero_subset_residueFiber_zero
    (a b L : ℕ) (hb : 0 < b) :
    distanceFiber a b L 0 ⊆ residueFiber a b L 0 := by
  intro h hh
  have hh' := Finset.mem_filter.mp hh
  apply Finset.mem_filter.mpr
  refine ⟨hh'.1, ?_⟩
  have hrlt : (2 * a * h) % b < b := Nat.mod_lt _ hb
  dsimp [residueDistance] at hh'
  omega

theorem distanceFiber_subset_union (a b L d : ℕ) (hb : 0 < b) :
    distanceFiber a b L d ⊆
      residueFiber a b L d ∪ residueFiber a b L (b - d) := by
  intro h hh
  have hh' := Finset.mem_filter.mp hh
  have hd := hh'.2
  let r := (2 * a * h) % b
  change min r (b - r) = d at hd
  by_cases hle : r ≤ b - r
  · have hre : r = d := by simpa [min_eq_left hle] using hd
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hh'.1, hre⟩
  · have hre : r = b - d := by
      have hd' : b - r = d := by
        simpa [min_eq_right (Nat.le_of_not_ge hle)] using hd
      have hrle : r ≤ b := Nat.le_of_lt (Nat.mod_lt _ hb)
      omega
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨hh'.1, hre⟩

theorem card_distanceFiber_zero_le (a b L : ℕ) (hb : 0 < b)
    (ha : a.Coprime b) :
    (distanceFiber a b L 0).card ≤ 2 * (L / b + 1) := by
  exact (Finset.card_le_card
    (distanceFiber_zero_subset_residueFiber_zero a b L hb)).trans
      (card_residueFiber_le a b L 0 hb ha)

theorem card_distanceFiber_le (a b L d : ℕ) (hb : 0 < b)
    (ha : a.Coprime b) :
    (distanceFiber a b L d).card ≤ 4 * (L / b + 1) := by
  calc
    (distanceFiber a b L d).card ≤
        (residueFiber a b L d ∪ residueFiber a b L (b - d)).card :=
      Finset.card_le_card (distanceFiber_subset_union a b L d hb)
    _ ≤ (residueFiber a b L d).card +
        (residueFiber a b L (b - d)).card := Finset.card_union_le _ _
    _ ≤ 2 * (L / b + 1) + 2 * (L / b + 1) :=
      Nat.add_le_add (card_residueFiber_le a b L d hb ha)
        (card_residueFiber_le a b L (b - d) hb ha)
    _ = 4 * (L / b + 1) := by ring

noncomputable def rationalMajorant (a b L h : ℕ) : ℝ :=
  if residueDistance a b h = 0 then L
  else (b : ℝ) / residueDistance a b h

private theorem residueDistance_le (a b h : ℕ) (hb : 0 < b) :
    residueDistance a b h ≤ b := by
  have hr := Nat.mod_lt (2 * a * h) hb
  simp only [residueDistance]
  omega

theorem sum_rationalMajorant_eq_fibers (a b L : ℕ) (hb : 0 < b) :
    (∑ h ∈ Finset.Icc 1 L, rationalMajorant a b L h) =
      ((distanceFiber a b L 0).card : ℝ) * L +
        ∑ d ∈ Finset.Icc 1 b,
          ((distanceFiber a b L d).card : ℝ) * ((b : ℝ) / d) := by
  let s := Finset.Icc 1 L
  let s0 := s.filter fun h => residueDistance a b h = 0
  let s1 := s.filter fun h => residueDistance a b h ≠ 0
  have hmaps : ∀ h ∈ s1, residueDistance a b h ∈ Finset.Icc 1 b := by
    intro h hh
    have hh' := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hh'.2, residueDistance_le a b h hb⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun h => rationalMajorant a b L h)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun h => residueDistance a b h = 0)
    (fun h => rationalMajorant a b L h)
  calc
    (∑ h ∈ Finset.Icc 1 L, rationalMajorant a b L h) =
        (∑ h ∈ s0, rationalMajorant a b L h) +
          ∑ h ∈ s1, rationalMajorant a b L h := by
      simpa [s, s0, s1] using hsplit.symm
    _ = ((s0.card : ℕ) : ℝ) * L +
          ∑ h ∈ s1, rationalMajorant a b L h := by
      congr 1
      calc
        (∑ h ∈ s0, rationalMajorant a b L h) =
            ∑ _h ∈ s0, (L : ℝ) := by
          apply Finset.sum_congr rfl
          intro h hh
          rw [rationalMajorant, if_pos (Finset.mem_filter.mp hh).2]
        _ = ((s0.card : ℕ) : ℝ) * L := by simp
    _ = ((s0.card : ℕ) : ℝ) * L +
          ∑ d ∈ Finset.Icc 1 b,
            ∑ h ∈ s1 with residueDistance a b h = d,
              rationalMajorant a b L h := by
      congr 1
      exact hfiber.symm
    _ = ((distanceFiber a b L 0).card : ℝ) * L +
          ∑ d ∈ Finset.Icc 1 b,
            ((distanceFiber a b L d).card : ℝ) * ((b : ℝ) / d) := by
      have hs0 : s0 = distanceFiber a b L 0 := by rfl
      rw [hs0]
      apply congrArg (fun x : ℝ =>
        ((distanceFiber a b L 0).card : ℝ) * L + x)
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
      have hset : (s1.filter fun h => residueDistance a b h = d) =
          distanceFiber a b L d := by
        ext h
        simp only [s1, s, distanceFiber, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hI, hn0⟩, heq⟩
          exact ⟨hI, heq⟩
        · rintro ⟨hI, heq⟩
          refine ⟨⟨hI, ?_⟩, heq⟩
          intro hz
          apply hd0
          exact heq.symm.trans hz
      rw [hset]
      calc
        (∑ h ∈ distanceFiber a b L d, rationalMajorant a b L h) =
            ∑ _h ∈ distanceFiber a b L d, ((b : ℝ) / d) := by
          apply Finset.sum_congr rfl
          intro h hh
          have heq := (Finset.mem_filter.mp hh).2
          rw [rationalMajorant, if_neg]
          · rw [heq]
          · intro hz
            exact hd0 (heq.symm.trans hz)
        _ = ((distanceFiber a b L d).card : ℝ) * ((b : ℝ) / d) := by
          simp

theorem sum_rationalMajorant_le (a b L : ℕ) (hb : 0 < b)
    (ha : a.Coprime b) :
    (∑ h ∈ Finset.Icc 1 L, rationalMajorant a b L h) ≤
      2 * ((L : ℝ) / b + 1) * L +
        4 * (L + b) * (1 + Real.log b) := by
  rw [sum_rationalMajorant_eq_fibers a b L hb]
  have hzero : ((distanceFiber a b L 0).card : ℝ) ≤
      2 * ((L : ℝ) / b + 1) := by
    calc
      ((distanceFiber a b L 0).card : ℝ) ≤
          (2 * (L / b + 1) : ℕ) := by
        exact_mod_cast card_distanceFiber_zero_le a b L hb ha
      _ ≤ 2 * ((L : ℝ) / b + 1) := by
        push_cast
        gcongr
        exact Nat.cast_div_le
  have hnonzero :
      (∑ d ∈ Finset.Icc 1 b,
          ((distanceFiber a b L d).card : ℝ) * ((b : ℝ) / d)) ≤
        4 * (L + b) * (1 + Real.log b) := by
    calc
      (∑ d ∈ Finset.Icc 1 b,
          ((distanceFiber a b L d).card : ℝ) * ((b : ℝ) / d)) ≤
          ∑ d ∈ Finset.Icc 1 b,
            (4 * (L / b + 1) : ℕ) * ((b : ℝ) / d) := by
        apply Finset.sum_le_sum
        intro d hd
        gcongr
        exact_mod_cast card_distanceFiber_le a b L d hb ha
      _ = (4 * (L / b + 1) : ℕ) *
          ∑ d ∈ Finset.Icc 1 b, ((b : ℝ) / d) := by
        rw [Finset.mul_sum]
      _ ≤ (4 * (L / b + 1) : ℕ) *
          (b * (1 + Real.log b)) := by
        gcongr
        exact Erdos587.sum_Icc_natCast_div_le b b
      _ ≤ 4 * (L + b) * (1 + Real.log b) := by
        have hlog : 0 ≤ 1 + Real.log (b : ℝ) := by
          have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
          have := Real.log_nonneg hb1
          linarith
        push_cast
        have hdiv : (L / b) * b ≤ L := Nat.div_mul_le_self L b
        have hdivR : ((L / b : ℕ) : ℝ) * b ≤ L := by exact_mod_cast hdiv
        nlinarith
  exact add_le_add (mul_le_mul_of_nonneg_right hzero (by positivity)) hnonzero

theorem correlationMajorant_le_length (θ : ℝ) (L h : ℕ) :
    correlationMajorant θ L h ≤ L := by
  rw [correlationMajorant]
  split_ifs
  · exact_mod_cast Nat.sub_le L h
  · exact (min_le_left _ _).trans (by exact_mod_cast Nat.sub_le L h)

theorem approximation_error_doubled
    (θ : ℝ) (a b Q L h : ℕ) (hb : 0 < b)
    (hh1 : 1 ≤ h) (hh : h ≤ L) (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q)) :
    |2 * θ * h - ((2 * a * h : ℕ) : ℝ) / b| ≤ 1 / (2 * b) := by
  have hL : 0 < L := lt_of_lt_of_le hh1 hh
  have hQpos : 0 < Q := lt_of_lt_of_le (by omega : 0 < 4 * L) hQ
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hhR : (h : ℝ) ≤ L := by exact_mod_cast hh
  have hQRle : (4 : ℝ) * L ≤ Q := by exact_mod_cast hQ
  have hid :
      2 * θ * (h : ℝ) - ((2 * a * h : ℕ) : ℝ) / b =
        (2 * h : ℝ) * (θ - (a : ℝ) / b) := by
    push_cast
    field_simp
  rw [hid, abs_mul]
  have h2h : |(2 * h : ℝ)| = 2 * h := by
    rw [abs_of_nonneg]
    positivity
  rw [h2h]
  calc
    (2 : ℝ) * h * |θ - (a : ℝ) / b| ≤
        2 * L * (1 / ((b : ℝ) * Q)) := by
      gcongr
    _ = (2 * L) / ((b : ℝ) * Q) := by ring
    _ ≤ 1 / (2 * b) := by
      rw [div_le_div_iff₀ (mul_pos hbR hQR) (by positivity : (0 : ℝ) < 2 * b)]
      nlinarith

/-- A reduced rational approximation controls every correlation majorant by
the corresponding rational residue-distance weight. -/
theorem correlationMajorant_le_rationalMajorant
    (θ : ℝ) (a b Q L h : ℕ) (hb : 0 < b)
    (hh1 : 1 ≤ h) (hhL : h ≤ L) (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q)) :
    correlationMajorant θ L h ≤ rationalMajorant a b L h := by
  by_cases hd0 : residueDistance a b h = 0
  · rw [rationalMajorant, if_pos hd0]
    exact correlationMajorant_le_length θ L h
  · rw [rationalMajorant, if_neg hd0]
    let d := residueDistance a b h
    let x : ℝ := 2 * θ * h
    let y : ℝ := ((2 * a * h : ℕ) : ℝ) / b
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have herr : |x - y| ≤ 1 / (2 * b) := by
      exact approximation_error_doubled θ a b Q L h hb hh1 hhL hQ happrox
    have hydist : Erdos587.nearestIntDist y = (d : ℝ) / b := by
      dsimp [y, d, residueDistance]
      exact nearestIntDist_nat_div (2 * a * h) b
    have hlip : Erdos587.nearestIntDist y ≤
        |x - y| + Erdos587.nearestIntDist x := by
      calc
        Erdos587.nearestIntDist y ≤
            |y - x| + Erdos587.nearestIntDist x :=
          nearestIntDist_le_add_abs_sub y x
        _ = |x - y| + Erdos587.nearestIntDist x := by
          rw [abs_sub_comm]
    rw [hydist] at hlip
    have herr' : |x - y| ≤ (d : ℝ) / (2 * b) := by
      calc
        |x - y| ≤ 1 / (2 * b) := herr
        _ ≤ (d : ℝ) / (2 * b) := by
          gcongr
          exact_mod_cast hdpos
    have hdist : (d : ℝ) / (2 * b) ≤
        Erdos587.nearestIntDist x := by
      have hratio : (d : ℝ) / b = 2 * ((d : ℝ) / (2 * b)) := by
        field_simp
      rw [hratio] at hlip
      nlinarith
    have hdistpos : 0 < Erdos587.nearestIntDist x :=
      lt_of_lt_of_le (div_pos hdR (by positivity)) hdist
    have hmul : (d : ℝ) ≤
        2 * b * Erdos587.nearestIntDist x := by
      have hm := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mp hdist
      simpa [mul_assoc, mul_comm, mul_left_comm] using hm
    rw [correlationMajorant, if_neg hdistpos.ne']
    refine (min_le_right _ _).trans ?_
    apply (div_le_div_iff₀ (by positivity :
      0 < 2 * Erdos587.nearestIntDist x) hdR).2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Harmonic aggregation of all geometric correlation majorants under a
Dirichlet approximation. -/
theorem sum_correlationMajorant_le
    (θ : ℝ) (a b Q L : ℕ) (hb : 0 < b) (ha : a.Coprime b)
    (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q)) :
    (∑ h ∈ Finset.Icc 1 L, correlationMajorant θ L h) ≤
      2 * ((L : ℝ) / b + 1) * L +
        4 * (L + b) * (1 + Real.log b) := by
  calc
    (∑ h ∈ Finset.Icc 1 L, correlationMajorant θ L h) ≤
        ∑ h ∈ Finset.Icc 1 L, rationalMajorant a b L h := by
      apply Finset.sum_le_sum
      intro h hh
      exact correlationMajorant_le_rationalMajorant θ a b Q L h hb
        (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2 hQ happrox
    _ ≤ _ := sum_rationalMajorant_le a b L hb ha

theorem sum_range_correlationMajorant_succ (θ : ℝ) (L : ℕ) :
    (∑ h ∈ Finset.range L, correlationMajorant θ L (h + 1)) =
      ∑ h ∈ Finset.Icc 1 L, correlationMajorant θ L h := by
  apply Finset.sum_bij (fun h _ => h + 1)
  · intro h hh
    exact Finset.mem_Icc.mpr ⟨by omega, by simpa using Finset.mem_range.mp hh⟩
  · intro h₁ hh₁ h₂ hh₂ heq
    omega
  · intro h hh
    have hI := Finset.mem_Icc.mp hh
    refine ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro h hh
    rfl

/-- The fully explicit completed quadratic Weyl inequality. -/
theorem norm_squareExpSum_sq_le_explicit
    (θ : ℝ) (a b Q L : ℕ) (hb : 0 < b) (ha : a.Coprime b)
    (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q)) :
    ‖squareExpSum θ L‖ ^ 2 ≤
      L + 4 * ((L : ℝ) / b + 1) * L +
        8 * (L + b) * (1 + Real.log b) := by
  calc
    ‖squareExpSum θ L‖ ^ 2 ≤
        L + 2 * ∑ h ∈ Finset.range L,
          correlationMajorant θ L (h + 1) := norm_squareExpSum_sq_le θ L
    _ = L + 2 * ∑ h ∈ Finset.Icc 1 L,
          correlationMajorant θ L h := by
      rw [sum_range_correlationMajorant_succ]
    _ ≤ L + 2 * (2 * ((L : ℝ) / b + 1) * L +
          4 * (L + b) * (1 + Real.log b)) := by
      gcongr
      exact sum_correlationMajorant_le θ a b Q L hb ha hQ happrox
    _ = L + 4 * ((L : ℝ) / b + 1) * L +
          8 * (L + b) * (1 + Real.log b) := by ring

theorem norm_squareExpSum_le_minor_of_growth_six
    (θ : ℝ) (a b Q L N P : ℕ) (hP : 0 < P) (hPb : P ≤ b)
    (ha : a.Coprime b) (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q))
    (hLsq : (L : ℝ) ^ 2 ≤ 5 * N)
    (hLsmall : (L : ℝ) ≤ (N : ℝ) / P)
    (hlogsmall :
      8 * ((L : ℝ) + b) * (1 + Real.log b) ≤ (N : ℝ) / P) :
    ‖squareExpSum θ L‖ ≤ 6 * Real.sqrt ((N : ℝ) / P) := by
  have hb : 0 < b := lt_of_lt_of_le hP hPb
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hPbR : (P : ℝ) ≤ b := by exact_mod_cast hPb
  have hX : 0 ≤ (N : ℝ) / P := by positivity
  have hquad : ((L : ℝ) / b) * L ≤ 5 * ((N : ℝ) / P) := by
    calc
      ((L : ℝ) / b) * L = (L : ℝ) ^ 2 / b := by ring
      _ ≤ (L : ℝ) ^ 2 / P := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) hPR hPbR
      _ ≤ (5 * (N : ℝ)) / P := by gcongr
      _ = 5 * ((N : ℝ) / P) := by ring
  have hsq := norm_squareExpSum_sq_le_explicit
    θ a b Q L hb ha hQ happrox
  have hsq' : ‖squareExpSum θ L‖ ^ 2 ≤
      26 * ((N : ℝ) / P) := by
    calc
      ‖squareExpSum θ L‖ ^ 2 ≤
          L + 4 * ((L : ℝ) / b + 1) * L +
            8 * (L + b) * (1 + Real.log b) := hsq
      _ ≤ 26 * ((N : ℝ) / P) := by nlinarith
  have hsqrt := Real.sq_sqrt hX
  have hnorm : 0 ≤ ‖squareExpSum θ L‖ := norm_nonneg _
  have hsqrtnonneg : 0 ≤ Real.sqrt ((N : ℝ) / P) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (‖squareExpSum θ L‖ -
    6 * Real.sqrt ((N : ℝ) / P))]

/-- Integer-numerator form of `norm_squareExpSum_le_minor_of_growth_six`.
This is convenient for Dirichlet approximation of a frequency of either
sign. -/
theorem norm_squareExpSum_le_minor_of_growth_six_int
    (θ : ℝ) (a : ℤ) (b Q L N P : ℕ) (hP : 0 < P) (hPb : P ≤ b)
    (ha : a.natAbs.Coprime b) (hQ : 4 * L ≤ Q)
    (happrox : |θ - (a : ℝ) / (b : ℝ)| ≤ 1 / ((b : ℝ) * Q))
    (hLsq : (L : ℝ) ^ 2 ≤ 5 * N)
    (hLsmall : (L : ℝ) ≤ (N : ℝ) / P)
    (hlogsmall :
      8 * ((L : ℝ) + b) * (1 + Real.log b) ≤ (N : ℝ) / P) :
    ‖squareExpSum θ L‖ ≤ 6 * Real.sqrt ((N : ℝ) / P) := by
  by_cases hanonneg : 0 ≤ a
  · have hacast : (a.natAbs : ℝ) = (a : ℝ) := by
      have hz : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hanonneg
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hz
    apply norm_squareExpSum_le_minor_of_growth_six
      θ a.natAbs b Q L N P hP hPb ha hQ
    · simpa only [hacast] using happrox
    · exact hLsq
    · exact hLsmall
    · exact hlogsmall
  · have haneg : a < 0 := lt_of_not_ge hanonneg
    have hacast : (a : ℝ) = -(a.natAbs : ℝ) := by
      have hz : (a.natAbs : ℤ) = -a :=
        Int.ofNat_natAbs_of_nonpos haneg.le
      have hz' : a = -(a.natAbs : ℤ) := by omega
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hz'
    have happrox_neg :
        |-θ - (a.natAbs : ℝ) / b| ≤ 1 / ((b : ℝ) * Q) := by
      rw [show -θ - (a.natAbs : ℝ) / b =
          -(θ - (a : ℝ) / b) by rw [hacast]; ring, abs_neg]
      exact happrox
    have hbound := norm_squareExpSum_le_minor_of_growth_six
      (-θ) a.natAbs b Q L N P hP hPb ha hQ happrox_neg
        hLsq hLsmall hlogsmall
    rw [norm_squareExpSum_neg] at hbound
    exact hbound

/-! ## The power-sized Dirichlet cutoff used in the shifting argument -/

/-- The number of square roots which occur in the no-wrap Fourier model. -/
def squareRootLength (N : ℕ) : ℕ := 2 * Nat.sqrt N + 2

/-- A power-sized Dirichlet cutoff.  The exponent `15/16` leaves enough
room both for the length `O(√N)` and for the logarithmic loss in the
completed Weyl inequality. -/
noncomputable def dirichletCutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ ((15 : ℝ) / 16)⌋₊

private lemma cast_squareRootLength_le (N : ℕ) :
    (squareRootLength N : ℝ) ≤ 2 * √(N : ℝ) + 2 := by
  simp only [squareRootLength, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Real.nat_sqrt_le_real_sqrt (a := N)]

private lemma cast_dirichletCutoff_le (N : ℕ) :
    (dirichletCutoff N : ℝ) ≤
      (N : ℝ) ^ ((15 : ℝ) / 16) := by
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)

private lemma four_squareRootLength_le_dirichletCutoff_of
    {N : ℕ} (hN : 1 ≤ N)
    (hpow : (16 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 16)) :
    4 * squareRootLength N ≤ dirichletCutoff N := by
  have hx : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrt_one : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  have hfactor :
      (N : ℝ) ^ ((15 : ℝ) / 16) =
        √(N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 16) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    norm_num
  apply Nat.le_floor
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hfactor]
  have hL := cast_squareRootLength_le N
  have hstep : 4 * (squareRootLength N : ℝ) ≤
      16 * √(N : ℝ) := by
    nlinarith
  calc
    4 * (squareRootLength N : ℝ) ≤ 16 * √(N : ℝ) := hstep
    _ = √(N : ℝ) * 16 := by ring
    _ ≤ √(N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 16) :=
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)

private lemma squareRootLength_sq_le_of
    {N : ℕ} (hsqrt : (9 : ℝ) ≤ √(N : ℝ)) :
    (squareRootLength N : ℝ) ^ 2 ≤ 5 * (N : ℝ) := by
  have hL := cast_squareRootLength_le N
  have hsquare := Real.sq_sqrt (Nat.cast_nonneg N)
  nlinarith [sq_nonneg ((squareRootLength N : ℝ) -
    (2 * √(N : ℝ) + 2))]

private lemma squareRootLength_le_div_of
    {P N : ℕ} (hP : 0 < P)
    (hsqrt : (3 : ℝ) * P + 2 ≤ √(N : ℝ)) :
    squareRootLength N ≤ N / P := by
  have hL := cast_squareRootLength_le N
  have hsquare := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmulR : (P * squareRootLength N : ℕ) ≤ N := by
    exact_mod_cast (show (P : ℝ) * (squareRootLength N : ℝ) ≤
        (N : ℝ) by nlinarith)
  exact (Nat.le_div_iff_mul_le hP).2
    (by simpa [Nat.mul_comm] using hmulR)

private lemma logarithmic_minor_bound_of
    {P N b : ℕ} (hP : 0 < P) (hN : 1 ≤ N)
    (hfour : 4 * squareRootLength N ≤ dirichletCutoff N)
    (hPb : P ≤ b) (hb : b ≤ dirichletCutoff N)
    (hmaster :
      16 * (P : ℝ) * (1 + Real.log (N : ℝ)) ≤
        (N : ℝ) ^ ((1 : ℝ) / 16)) :
    8 * ((squareRootLength N : ℝ) + b) *
        (1 + Real.log (b : ℝ)) ≤ (N : ℝ) / P := by
  have hx : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hxone : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hq0 : 0 ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    Real.rpow_nonneg hx.le _
  have hQq := cast_dirichletCutoff_le N
  have hbq : (b : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    (by exact_mod_cast hb : (b : ℝ) ≤ (dirichletCutoff N : ℝ)).trans hQq
  have hLq : (squareRootLength N : ℝ) ≤
      (N : ℝ) ^ ((15 : ℝ) / 16) := by
    have h4R : 4 * (squareRootLength N : ℝ) ≤
        (dirichletCutoff N : ℝ) := by exact_mod_cast hfour
    nlinarith
  have hq_le_x : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxone
        (by norm_num : (15 : ℝ) / 16 ≤ 1)
  have hbpos : 0 < b := lt_of_lt_of_le hP hPb
  have hbN : (b : ℝ) ≤ (N : ℝ) := hbq.trans hq_le_x
  have hlog : Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hbpos) hbN
  have hlogb0 : 0 ≤ Real.log (b : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hxone
  have hleft :
      8 * ((squareRootLength N : ℝ) + b) * (1 + Real.log (b : ℝ)) ≤
        16 * (N : ℝ) ^ ((15 : ℝ) / 16) *
          (1 + Real.log (N : ℝ)) := by
    have hsum : (squareRootLength N : ℝ) + b ≤
        2 * (N : ℝ) ^ ((15 : ℝ) / 16) := by linarith
    calc
      8 * ((squareRootLength N : ℝ) + b) *
          (1 + Real.log (b : ℝ)) ≤
          8 * (2 * (N : ℝ) ^ ((15 : ℝ) / 16)) *
            (1 + Real.log (b : ℝ)) := by
              gcongr
      _ ≤ 8 * (2 * (N : ℝ) ^ ((15 : ℝ) / 16)) *
            (1 + Real.log (N : ℝ)) := by
              gcongr
      _ = 16 * (N : ℝ) ^ ((15 : ℝ) / 16) *
            (1 + Real.log (N : ℝ)) := by ring
  have hfactor :
      (N : ℝ) ^ ((15 : ℝ) / 16) *
          (N : ℝ) ^ ((1 : ℝ) / 16) = (N : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hprod :
      (16 * (N : ℝ) ^ ((15 : ℝ) / 16) *
          (1 + Real.log (N : ℝ))) * (P : ℝ) ≤ (N : ℝ) := by
    calc
      (16 * (N : ℝ) ^ ((15 : ℝ) / 16) *
          (1 + Real.log (N : ℝ))) * (P : ℝ) =
          (N : ℝ) ^ ((15 : ℝ) / 16) *
            (16 * (P : ℝ) * (1 + Real.log (N : ℝ))) := by ring
      _ ≤ (N : ℝ) ^ ((15 : ℝ) / 16) *
            (N : ℝ) ^ ((1 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_left hmaster hq0
      _ = (N : ℝ) := hfactor
  exact hleft.trans ((le_div_iff₀ hp).2 hprod)

/-- All elementary growth estimates needed to specialize the completed Weyl
bound hold simultaneously and uniformly for denominators between `P` and
`dirichletCutoff N`. -/
theorem eventually_squareRootLength_growth (P : ℕ) (hP : 0 < P) :
    ∀ᶠ N : ℕ in atTop,
      4 * squareRootLength N ≤ dirichletCutoff N ∧
      (squareRootLength N : ℝ) ^ 2 ≤ 5 * (N : ℝ) ∧
      squareRootLength N ≤ N / P ∧
      ∀ b : ℕ, P ≤ b → b ≤ dirichletCutoff N →
        8 * ((squareRootLength N : ℝ) + b) *
            (1 + Real.log (b : ℝ)) ≤ (N : ℝ) / P := by
  have hpR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hpow7 : ∀ᶠ N : ℕ in atTop,
      (16 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 16) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (7 : ℝ) / 16)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hsqrt9 : ∀ᶠ N : ℕ in atTop, (9 : ℝ) ≤ √(N : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 9)
  have hsqrtP : ∀ᶠ N : ℕ in atTop,
      (3 : ℝ) * P + 2 ≤ √(N : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((3 : ℝ) * P + 2))
  have hsmallReal :=
    (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 16) (by norm_num)).bound
      (show 0 < (1 : ℝ) / (32 * P) by positivity)
  have hsmallNat := tendsto_natCast_atTop_atTop.eventually hsmallReal
  have hpowLarge : ∀ᶠ N : ℕ in atTop,
      32 * (P : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 16)).comp
      tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (32 * (P : ℝ)))
  filter_upwards [eventually_ge_atTop 1, hpow7, hsqrt9, hsqrtP,
      hsmallNat, hpowLarge] with N hN hpow7N hsqrt9N hsqrtPN hsmallN hpowLargeN
  have hxone : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hxone
  have hrpow0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by positivity
  have hlogsmall : Real.log (N : ℝ) ≤
      ((1 : ℝ) / (32 * P)) * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg hrpow0] using hsmallN
  have honeSmall : (1 : ℝ) ≤
      ((1 : ℝ) / (32 * P)) * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    calc
      (1 : ℝ) = ((1 : ℝ) / (32 * P)) * (32 * P) := by field_simp
      _ ≤ ((1 : ℝ) / (32 * P)) *
          (N : ℝ) ^ ((1 : ℝ) / 16) := by
        gcongr
  have hmaster :
      16 * (P : ℝ) * (1 + Real.log (N : ℝ)) ≤
        (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have := add_le_add honeSmall hlogsmall
    field_simp at this ⊢
    nlinarith
  have hfour := four_squareRootLength_le_dirichletCutoff_of hN hpow7N
  refine ⟨hfour, squareRootLength_sq_le_of hsqrt9N,
    squareRootLength_le_div_of hP hsqrtPN, ?_⟩
  intro b _ hbQ
  exact logarithmic_minor_bound_of hP hN hfour (by assumption) hbQ hmaster

/-- Signed-numerator version of `eventually_norm_squareExpSum_le_minor`.
It applies directly to Fourier frequencies of either sign. -/
theorem eventually_norm_squareExpSum_le_minor_int (P : ℕ) (hP : 0 < P) :
    ∀ᶠ N : ℕ in atTop, ∀ (θ : ℝ) (a : ℤ) (b : ℕ),
      P ≤ b → b ≤ dirichletCutoff N → a.natAbs.Coprime b →
      |θ - (a : ℝ) / (b : ℝ)| ≤
        1 / ((b : ℝ) * (dirichletCutoff N : ℝ)) →
      ‖squareExpSum θ (squareRootLength N)‖ ≤
        6 * Real.sqrt ((N : ℝ) / P) := by
  filter_upwards [eventually_squareRootLength_growth P hP] with N hN
  rintro θ a b hPb hbQ hab happ
  rcases hN with ⟨hfour, hLsq, hLdiv, hlog⟩
  have hLsmall : (squareRootLength N : ℝ) ≤ (N : ℝ) / P := by
    calc
      (squareRootLength N : ℝ) ≤ (N / P : ℕ) := by exact_mod_cast hLdiv
      _ ≤ (N : ℝ) / P := Nat.cast_div_le
  exact norm_squareExpSum_le_minor_of_growth_six_int
    θ a b (dirichletCutoff N) (squareRootLength N) N P hP hPb hab
    hfour happ hLsq hLsmall (hlog b hPb hbQ)

end QuadraticWeyl

end

/-! ### Upstream module `ErdosProblems/Erdos438/Shifting.lean` -/

/-!
# Erdős Problem 438: the KLS shifting count

This file isolates the count used in the harmonic-analytic shifting lemma
of Khalfalah--Lodha--Szemerédi.  The count is deliberately expressed using
ordered pairs of elements of the original set.  Thus diagonal pairs are
retained, exactly as required by the literal sumset `A + A` formulation of
Problem 438.
-/

section

open _root_.Filter
/-- The translation modulus in the KLS shifting argument.  Every positive
integer at most `P` divides its second factor. -/
def shiftModulus (C P : ℕ) : ℕ := C * Nat.lcmUpto P

theorem shiftModulus_pos {C P : ℕ} (hC : 0 < C) :
    0 < shiftModulus C P := by
  exact Nat.mul_pos hC (Nat.lcmUpto_pos P)

theorem dvd_shiftModulus {C P b : ℕ} (hb : b ∈ Finset.Icc 1 P) :
    b ∣ shiftModulus C P := by
  exact dvd_mul_of_dvd_right (Finset.dvd_lcm (f := id) hb) C

/-- Number of ordered pairs `(x,y) ∈ A × A` for which
`x + (y + d)` is a square.  A square has a unique natural square root, so
this is also the number of triples `(x,y,z)` occurring in the KLS paper. -/
def shiftedSquarePairCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  ((A.product A).filter fun p => IsSquare (p.1 + p.2 + d)).card

@[simp] theorem shiftedSquarePairCount_zero_of_squareSumFree
    {A : Finset ℕ} (hA : SquareSumFree A) :
    shiftedSquarePairCount A 0 = 0 := by
  rw [shiftedSquarePairCount, Finset.card_eq_zero]
  simp only [Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hp hsq
  have hp' := Finset.mem_product.mp hp
  exact hA x hp'.1 y hp'.2 (by simpa using hsq)

/-- The sum of the shifted square-pair counts over `0 ≤ j ≤ h`. -/
def totalShiftedSquarePairCount (A : Finset ℕ) (M h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (h + 1), shiftedSquarePairCount A (j * M)

theorem totalShiftedSquarePairCount_cast_le_of_pointwise
    {A : Finset ℕ} {M h : ℕ} {B : ℝ}
    (hB : ∀ j ≤ h, (shiftedSquarePairCount A (j * M) : ℝ) ≤ B) :
    (totalShiftedSquarePairCount A M h : ℝ) ≤ (h + 1 : ℕ) * B := by
  rw [totalShiftedSquarePairCount, Nat.cast_sum]
  calc
    (∑ j ∈ Finset.range (h + 1), (shiftedSquarePairCount A (j * M) : ℝ)) ≤
        ∑ _j ∈ Finset.range (h + 1), B := by
      apply Finset.sum_le_sum
      intro j hj
      exact hB j (by simpa using Finset.mem_range.mp hj)
    _ = (h + 1 : ℕ) * B := by simp

/-- A KLS-sized translation is eventually smaller than the ambient
interval.  This is the no-wrap estimate behind the choice of Fourier modulus
`4N`. -/
theorem eventually_shift_lt (η : ℝ) (hη : 0 < η) (M : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j : ℕ, (j : ℝ) ≤ (N : ℝ) ^ (1 - 2 * η) → j * M < N := by
  have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * η))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (mul_pos (by norm_num) hη)).comp
      tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop,
      (M : ℝ) < (N : ℝ) ^ (2 * η) :=
    hpow.eventually (eventually_gt_atTop (M : ℝ))
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with N hNM hN
  intro j hj
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbase : 0 < (N : ℝ) ^ (1 - 2 * η) :=
    Real.rpow_pos_of_pos hNreal _
  have hcast : (j * M : ℕ) < (N : ℝ) := by
    calc
      (j * M : ℕ) = (j : ℝ) * (M : ℝ) := by norm_num
      _ ≤ (N : ℝ) ^ (1 - 2 * η) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg M)
      _ < (N : ℝ) ^ (1 - 2 * η) * (N : ℝ) ^ (2 * η) :=
        mul_lt_mul_of_pos_left hNM hbase
      _ = (N : ℝ) := by
        rw [← Real.rpow_add hNreal]
        convert Real.rpow_one (N : ℝ) using 2; ring
  exact_mod_cast hcast

/-- A fixed constant times `N⁻η` is eventually smaller than the minor-arc
scale `P⁻¹/²`. -/
theorem eventually_const_mul_rpow_neg_le_inv_sqrt
    (η C : ℝ) (hη : 0 < η) (_ : 0 ≤ C) (P : ℕ) (hP : 0 < P) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (N : ℝ) ^ (-η) ≤ 1 / Real.sqrt (P : ℝ) := by
  have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop,
      C * Real.sqrt (P : ℝ) < (N : ℝ) ^ η :=
    hpow.eventually (eventually_gt_atTop (C * Real.sqrt (P : ℝ)))
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with N hlargeN hN
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpowPos : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hNreal _
  have hsqrtPos : 0 < Real.sqrt (P : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr hP)
  rw [Real.rpow_neg hNreal.le, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ hpowPos hsqrtPos).2 (by simpa using hlargeN.le)

theorem eventually_half_rpow_le_dirichletCutoff :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16) ≤
        QuadraticWeyl.dirichletCutoff N := by
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (15 : ℝ) / 16)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hlarge] with N hN
  have hfloor := Nat.sub_one_lt_floor
    ((N : ℝ) ^ ((15 : ℝ) / 16))
  change (1 / 2 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16) ≤
    (QuadraticWeyl.dirichletCutoff N : ℝ)
  rw [QuadraticWeyl.dirichletCutoff]
  exact le_of_lt (lt_of_le_of_lt (by nlinarith) hfloor)

/-- The shorter shift range used in the final residue-class assembly. -/
def klsShortShiftCutoff (M N : ℕ) : ℕ :=
  4 * Nat.sqrt (2 * N) + 2 * M + 4

/-- Number of square roots used in the no-wrap DFT. -/
def squareRootCutoff (N : ℕ) : ℕ := 2 * Nat.sqrt N + 2

theorem squareRootCutoff_cast_le_four_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (squareRootCutoff N : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
  have hsqrtNat : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hsqrtOne : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  simp only [squareRootCutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- A square Fourier modulus strictly larger than `3N`. -/
def shiftingFourierModulus (N : ℕ) : ℕ := squareRootCutoff N ^ 2

/-- Squares represented by roots below `squareRootCutoff N`. -/
def shiftingSquares (N : ℕ) : Finset ℕ :=
  (Finset.range (squareRootCutoff N)).image fun z => z ^ 2

theorem three_mul_lt_shiftingFourierModulus (N : ℕ) :
    3 * N < shiftingFourierModulus N := by
  have hsqrt := Nat.lt_succ_sqrt' N
  simp only [shiftingFourierModulus, squareRootCutoff]
  nlinarith [sq_nonneg (Nat.sqrt N + 1)]

theorem shifting_noWrap {N d : ℕ} (_ : 0 < N) (hd : d < N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∀ x ∈ A, ∀ y ∈ A, x + y + d < shiftingFourierModulus N := by
  intro x hx y hy
  have hxN := (Finset.mem_Icc.mp (hA hx)).2
  have hyN := (Finset.mem_Icc.mp (hA hy)).2
  have hsum : x + y + d < 3 * N := by omega
  exact hsum.trans (three_mul_lt_shiftingFourierModulus N)

/-- The roots chosen for the DFT enumerate exactly the squares below its
square modulus. -/
theorem shiftingSquares_eq_squaresBelow (N : ℕ) :
    shiftingSquares N = Fourier.squaresBelow (shiftingFourierModulus N) := by
  classical
  ext n
  constructor
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ⟨z, by simp [pow_two]⟩⟩
    have hzlt := Finset.mem_range.mp hz
    simp only [shiftingFourierModulus]
    exact Nat.pow_lt_pow_left hzlt (by norm_num)
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    rcases hn'.2 with ⟨z, hz⟩
    have hzpow : n = z ^ 2 := by simpa [pow_two] using hz
    have hzlt : z < squareRootCutoff N := by
      by_contra hnot
      have hle : squareRootCutoff N ≤ z := Nat.le_of_not_gt hnot
      have hp : squareRootCutoff N ^ 2 ≤ z ^ 2 :=
        Nat.pow_le_pow_left hle 2
      rw [← hzpow] at hp
      exact (Nat.not_lt_of_ge hp) (by
        simpa [shiftingFourierModulus] using Finset.mem_range.mp hn'.1)
    apply Finset.mem_image.mpr
    exact ⟨z, Finset.mem_range.mpr hzlt, hzpow.symm⟩

@[simp] theorem card_shiftingSquares (N : ℕ) :
    (shiftingSquares N).card = squareRootCutoff N := by
  calc
    (shiftingSquares N).card =
        (Finset.range (squareRootCutoff N)).card := by
      apply Finset.card_image_of_injective
      intro z w hzw
      nlinarith
    _ = squareRootCutoff N := Finset.card_range _

/-- The square-set Fourier coefficient is the quadratic exponential sum
estimated by `QuadraticWeyl`. -/
theorem coefficient_shiftingSquares_neg (N t : ℕ) :
    Fourier.coefficient (shiftingFourierModulus N) (shiftingSquares N)
        (-(t : ℤ)) =
      QuadraticWeyl.squareExpSum
        (-((t : ℝ) / shiftingFourierModulus N)) (squareRootCutoff N) := by
  classical
  rw [Fourier.coefficient, shiftingSquares, Finset.sum_image,
    QuadraticWeyl.squareExpSum, Erdos587.quadraticSum]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [Fourier.phase, Erdos587.phase, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  · intro z _hz w _hw hzw
    nlinarith

theorem norm_squareExpSum_neg (θ : ℝ) (L : ℕ) :
    ‖QuadraticWeyl.squareExpSum (-θ) L‖ =
      ‖QuadraticWeyl.squareExpSum θ L‖ := by
  have heq : QuadraticWeyl.squareExpSum (-θ) L =
      starRingEnd ℂ (QuadraticWeyl.squareExpSum θ L) := by
    rw [QuadraticWeyl.squareExpSum, QuadraticWeyl.squareExpSum,
      Erdos587.quadraticSum, Erdos587.quadraticSum, map_sum]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [zero_mul, add_zero]
    convert Erdos587.phase_neg (θ * (z : ℝ) ^ 2) using 1; ring_nf
  rw [heq, Complex.norm_conj]

theorem fourier_phase_nat_eq_phase (T t x : ℕ) :
    Fourier.phase T (t : ℤ) (x : ℤ) =
      Erdos587.phase (((t : ℝ) / T) * x) := by
  rw [Fourier.phase, Erdos587.phase, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- A translation divisible by the approximating denominator has almost
trivial phase; only the Dirichlet approximation error remains. -/
theorem norm_phase_mul_sub_one_le_of_approx
    (θ : ℝ) (a : ℤ) (b Q d : ℕ) (hb : 0 < b) (_ : 0 < Q)
    (hbd : b ∣ d)
    (happrox : |θ - (a : ℝ) / b| ≤ 1 / ((b : ℝ) * Q)) :
    ‖Erdos587.phase (θ * d) - 1‖ ≤
      2 * Real.pi * d / ((b : ℝ) * Q) := by
  obtain ⟨k, rfl⟩ := hbd
  have hsplit : θ * (b * k : ℕ) =
      ((a * k : ℤ) : ℝ) + (θ - (a : ℝ) / b) * (b * k : ℕ) := by
    have hbR : (b : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hbR]
    ring
  rw [hsplit, Erdos587.phase_add, Erdos587.phase]
  rw [Erdos587.fourierChar_intCast, one_mul, Erdos587.phase,
    Real.fourierChar_apply]
  calc
    ‖Complex.exp
          (↑(2 * Real.pi *
            ((θ - (a : ℝ) / b) * (b * k : ℕ))) * Complex.I) - 1‖ ≤
        ‖2 * Real.pi * ((θ - (a : ℝ) / b) * (b * k : ℕ))‖ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le
          (x := 2 * Real.pi *
            ((θ - (a : ℝ) / b) * (b * k : ℕ))))
    _ = 2 * Real.pi * (b * k : ℕ) * |θ - (a : ℝ) / b| := by
      have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
      have hpi : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
      have hbk : |((b * k : ℕ) : ℝ)| = (b * k : ℕ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, h2, hpi, hbk]
      ring
    _ ≤ 2 * Real.pi * (b * k : ℕ) *
        (1 / ((b : ℝ) * Q)) := by
      gcongr
    _ = 2 * Real.pi * (b * k : ℕ) / ((b : ℝ) * Q) := by ring

theorem eventually_klsShortShiftCutoff_le_rpow (M : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (klsShortShiftCutoff M N : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := by
  let D : ℝ := 4 * Real.sqrt 2 + 2 * M + 4
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 8))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop,
      D < (N : ℝ) ^ ((3 : ℝ) / 8) :=
    hpow.eventually (eventually_gt_atTop D)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with N hlargeN hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hhalfPos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hNreal) _
  have honeHalf : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hNreal (by norm_num)
  have hsqrtNat : (Nat.sqrt (2 * N) : ℝ) ≤
      Real.sqrt (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      (Nat.sqrt (2 * N) : ℝ) ≤ Real.sqrt ((2 * N : ℕ) : ℝ) :=
        Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt (2 : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Nat.cast_mul]
        exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
      _ = Real.sqrt (2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow (N : ℝ)]
  calc
    (klsShortShiftCutoff M N : ℝ) =
        4 * (Nat.sqrt (2 * N) : ℝ) + 2 * (M : ℝ) + 4 := by
      norm_num [klsShortShiftCutoff]
    _ ≤ 4 * (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 2)) +
        2 * (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) +
        4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := mul_le_mul_of_nonneg_left hsqrtNat (by norm_num : (0 : ℝ) ≤ 4)
      have hMterm : 2 * (M : ℝ) ≤
          2 * (M : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * M by positivity)
          (sub_nonneg.mpr honeHalf)]
      have h4term : (4 : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        nlinarith
      linarith
    _ = D * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [D]
      ring
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hlargeN.le hhalfPos.le
    _ = (N : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hNreal)]
      congr 1
      norm_num

/-- The form of the shifting estimate consumed by the final KLS assembly. -/
def KLSShortShiftingStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ C P : ℕ, 0 < C → 0 < P →
      ∀ᶠ N : ℕ in Filter.atTop,
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → SquareSumFree A →
          ∀ j ≤ klsShortShiftCutoff (shiftModulus C P) N,
            (shiftedSquarePairCount A (j * shiftModulus C P) : ℝ) ≤
              K * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ)

/-- The translated second copy of a finite set. -/
def translate (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.image fun y => y + d

/-- The square numbers in the no-wrap Fourier interval `[0,T)`. -/
def squareValuesBelow (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter IsSquare

@[simp] theorem mem_squareValuesBelow {T n : ℕ} :
    n ∈ squareValuesBelow T ↔ n < T ∧ IsSquare n := by
  simp [squareValuesBelow]

@[simp] theorem mem_translate {A : Finset ℕ} {d y : ℕ} :
    y ∈ translate A d ↔ ∃ x ∈ A, x + d = y := by
  simp [translate]

theorem card_translate (A : Finset ℕ) (d : ℕ) :
    (translate A d).card = A.card := by
  rw [translate, Finset.card_image_iff.mpr]
  exact fun _ _ _ _ h => Nat.add_right_cancel h

/-- Fourier translation is multiplication by the corresponding character.
This exact identity is the algebraic heart of the major-arc comparison. -/
theorem coefficient_translate (T : ℕ) (A : Finset ℕ) (d : ℕ) (t : ℤ) :
    Fourier.coefficient T (translate A d) t =
      Fourier.coefficient T A t * Fourier.phase T t d := by
  classical
  rw [Fourier.coefficient, translate, Finset.sum_image]
  · push_cast
    simp_rw [Fourier.phase_add_right]
    rw [Fourier.coefficient, Finset.sum_mul]
  · intro x _hx y _hy hxy
    exact Nat.add_right_cancel hxy

theorem norm_coefficient_le_card (T : ℕ) (S : Finset ℕ) (t : ℤ) :
    ‖Fourier.coefficient T S t‖ ≤ S.card := by
  calc
    ‖Fourier.coefficient T S t‖ ≤
        ∑ x ∈ S, ‖Fourier.phase T t (x : ℤ)‖ := by
      exact norm_sum_le _ _
    _ = S.card := by simp [Fourier.norm_phase]

/-- Counting with the translated set is equivalent to the ordered-pair
count above.  This is the finite-set version of the notation `A + jM` in
the source paper. -/
theorem shiftedSquarePairCount_eq_translated
    (A : Finset ℕ) (d : ℕ) :
    shiftedSquarePairCount A d =
      ((A.product (translate A d)).filter fun p => IsSquare (p.1 + p.2)).card := by
  classical
  rw [shiftedSquarePairCount]
  apply Finset.card_bij (fun p _hp => (p.1, p.2 + d))
  · rintro ⟨x, y⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hpProd := Finset.mem_product.mp hp'.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hpProd.1, ?_⟩, ?_⟩
    · exact mem_translate.mpr ⟨y, hpProd.2, rfl⟩
    · simpa [Nat.add_assoc] using hp'.2
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, Nat.add_right_cancel h.2⟩
  · rintro ⟨x, y⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hpProd := Finset.mem_product.mp hp'.1
    rcases mem_translate.mp hpProd.2 with ⟨y₀, hy₀, hy⟩
    refine ⟨(x, y₀), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hpProd.1, hy₀⟩, ?_⟩
      simpa [hy, Nat.add_assoc] using hp'.2
    · exact Prod.ext rfl hy

theorem shiftedSquarePairCount_eq_squareValuesBelow
    {A : Finset ℕ} {d T : ℕ}
    (hnoWrap : ∀ x ∈ A, ∀ y ∈ A, x + y + d < T) :
    shiftedSquarePairCount A d =
      ((A.product (translate A d)).filter fun p =>
        p.1 + p.2 ∈ squareValuesBelow T).card := by
  rw [shiftedSquarePairCount_eq_translated]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    rcases Finset.mem_product.mp hp.1 with ⟨hx, hy⟩
    rcases mem_translate.mp hy with ⟨y, hyA, hyEq⟩
    apply mem_squareValuesBelow.mpr
    refine ⟨?_, hp.2⟩
    rw [← hyEq]
    simpa [Nat.add_assoc] using hnoWrap p.1 hx y hyA
  · intro hp
    exact ⟨hp.1, (mem_squareValuesBelow.mp hp.2).2⟩

theorem squarePairCount_eq_shiftedSquarePairCount
    {A : Finset ℕ} {d T : ℕ}
    (hnoWrap : ∀ x ∈ A, ∀ y ∈ A, x + y + d < T) :
    Fourier.squarePairCount T A (translate A d) =
      (shiftedSquarePairCount A d : ℂ) := by
  classical
  rw [Fourier.squarePairCount, Fourier.pairSumCount]
  have hrewrite :
      (∑ x ∈ A, ∑ y ∈ translate A d,
          if x + y ∈ Fourier.squaresBelow T then (1 : ℂ) else 0) =
        ∑ p ∈ A.product (translate A d),
          if p.1 + p.2 ∈ Fourier.squaresBelow T then (1 : ℂ) else 0 := by
    exact (Finset.sum_product A (translate A d)
      (fun p => if p.1 + p.2 ∈ Fourier.squaresBelow T then (1 : ℂ) else 0)).symm
  rw [hrewrite, Finset.sum_boole]
  change (((A.product (translate A d)).filter fun p =>
      p.1 + p.2 ∈ squareValuesBelow T).card : ℂ) = _
  rw [← shiftedSquarePairCount_eq_squareValuesBelow hnoWrap]

/-- A finite, quantitative major/minor-arc splitting lemma.  It contains no
asymptotics: callers supply a pointwise square-coefficient bound on `U` and
a translation-phase bound on its complement. -/
theorem shiftedSquarePairCount_le_of_fourier_partition
    {N d : ℕ} (hN : 0 < N) (hd : d < N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hfree : SquareSumFree A)
    (U : Finset ℕ)
    (hU : U ⊆ Finset.range (shiftingFourierModulus N))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hminor : ∀ t ∈ U,
      ‖Fourier.coefficient (shiftingFourierModulus N) (shiftingSquares N)
        (-(t : ℤ))‖ ≤ B)
    (hmajor : ∀ t ∈ Finset.range (shiftingFourierModulus N), t ∉ U →
      ‖Fourier.phase (shiftingFourierModulus N) (t : ℤ) (d : ℤ) - 1‖ ≤ ε) :
    (shiftedSquarePairCount A d : ℝ) ≤
      2 * B * A.card + ε * squareRootCutoff N * A.card := by
  classical
  let T := shiftingFourierModulus N
  let L := squareRootCutoff N
  have hTpos : 0 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (Nat.zero_le _) (three_mul_lt_shiftingFourierModulus N)
  let : NeZero T := ⟨Nat.ne_of_gt hTpos⟩
  have hno := shifting_noWrap hN hd hA
  have hXY : ∀ x ∈ A, ∀ y ∈ translate A d, x + y < T := by
    intro x hx y hy
    rcases mem_translate.mp hy with ⟨y₀, hy₀, rfl⟩
    simpa [T, Nat.add_assoc] using hno x hx y₀ hy₀
  have htwoN : 2 * N < T := by
    have hthree := three_mul_lt_shiftingFourierModulus N
    dsimp [T]
    omega
  have hA_range : A ⊆ Finset.range T := by
    intro x hx
    have hxN := (Finset.mem_Icc.mp (hA hx)).2
    exact Finset.mem_range.mpr (by omega)
  have htranslate_range : translate A d ⊆ Finset.range T := by
    intro y hy
    rcases mem_translate.mp hy with ⟨x, hx, rfl⟩
    have hxN := (Finset.mem_Icc.mp (hA hx)).2
    exact Finset.mem_range.mpr (by omega)
  let F : ℕ → ℂ := fun t => Fourier.coefficient T A (t : ℤ)
  let G : ℕ → ℂ := fun t =>
    Fourier.coefficient T (translate A d) (t : ℤ)
  let H : ℕ → ℂ := fun t =>
    Fourier.coefficient T (Fourier.squaresBelow T) (-(t : ℤ))
  let D : ℕ → ℂ := fun t => F t * G t * H t
  let D₀ : ℕ → ℂ := fun t => F t * F t * H t
  have hdft : (T : ℂ) * (shiftedSquarePairCount A d : ℂ) =
      ∑ t ∈ Finset.range T, D t := by
    have h := Fourier.squarePairCount_eq_fourier T A (translate A d) hXY
    rw [squarePairCount_eq_shiftedSquarePairCount hno] at h
    simpa [F, G, H, D] using h
  have hno0 : ∀ x ∈ A, ∀ y ∈ A, x + y + 0 < T := by
    intro x hx y hy
    have hxN := (Finset.mem_Icc.mp (hA hx)).2
    have hyN := (Finset.mem_Icc.mp (hA hy)).2
    omega
  have hdft0 : (∑ t ∈ Finset.range T, D₀ t) = 0 := by
    have h := Fourier.squarePairCount_eq_fourier T A A
      (fun x hx y hy => by simpa using hno0 x hx y hy)
    have htranslate0 : translate A 0 = A := by
      ext x
      simp [translate]
    have hsquare0 := squarePairCount_eq_shiftedSquarePairCount hno0
    rw [htranslate0] at hsquare0
    rw [hsquare0,
      shiftedSquarePairCount_zero_of_squareSumFree hfree, Nat.cast_zero,
      mul_zero] at h
    simpa [F, H, D₀] using h.symm
  have hparsevalF : (∑ t ∈ Finset.range T, ‖F t‖ ^ 2) =
      (T : ℝ) * A.card := by
    simpa [F] using Fourier.parseval_coefficient T A hA_range
  have hparsevalG : (∑ t ∈ Finset.range T, ‖G t‖ ^ 2) =
      (T : ℝ) * A.card := by
    simpa [G, card_translate] using
      Fourier.parseval_coefficient T (translate A d) htranslate_range
  have hminorD : ‖∑ t ∈ U, D t‖ ≤ B * (T : ℝ) * A.card := by
    have hraw := Fourier.minorArc_cauchy_bound U F G H B hB
      (fun t ht => by
        simpa [H, T, shiftingSquares_eq_squaresBelow] using hminor t ht)
    refine hraw.trans ?_
    have hFU : (∑ t ∈ U, ‖F t‖ ^ 2) ≤ (T : ℝ) * A.card := by
      rw [← hparsevalF]
      exact Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun _ _ _ => sq_nonneg _)
    have hGU : (∑ t ∈ U, ‖G t‖ ^ 2) ≤ (T : ℝ) * A.card := by
      rw [← hparsevalG]
      exact Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun _ _ _ => sq_nonneg _)
    have hTC : 0 ≤ (T : ℝ) * A.card := by positivity
    calc
      B * Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖G t‖ ^ 2) ≤
          B * Real.sqrt ((T : ℝ) * A.card) *
            Real.sqrt ((T : ℝ) * A.card) := by gcongr
      _ = B * ((T : ℝ) * A.card) := by
        rw [mul_assoc, Real.mul_self_sqrt hTC]
      _ = B * (T : ℝ) * A.card := by ring
  have hminorD₀ : ‖∑ t ∈ U, D₀ t‖ ≤ B * (T : ℝ) * A.card := by
    have hraw := Fourier.minorArc_cauchy_bound U F F H B hB
      (fun t ht => by
        simpa [H, T, shiftingSquares_eq_squaresBelow] using hminor t ht)
    refine hraw.trans ?_
    have hFU : (∑ t ∈ U, ‖F t‖ ^ 2) ≤ (T : ℝ) * A.card := by
      rw [← hparsevalF]
      exact Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun _ _ _ => sq_nonneg _)
    have hTC : 0 ≤ (T : ℝ) * A.card := by positivity
    calc
      B * Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) *
          Real.sqrt (∑ t ∈ U, ‖F t‖ ^ 2) ≤
          B * Real.sqrt ((T : ℝ) * A.card) *
            Real.sqrt ((T : ℝ) * A.card) := by gcongr
      _ = B * ((T : ℝ) * A.card) := by
        rw [mul_assoc, Real.mul_self_sqrt hTC]
      _ = B * (T : ℝ) * A.card := by ring
  have hmajorDiff :
      ‖∑ t ∈ Finset.range T \ U, (D t - D₀ t)‖ ≤
        ε * L * ((T : ℝ) * A.card) := by
    calc
      ‖∑ t ∈ Finset.range T \ U, (D t - D₀ t)‖ ≤
          ∑ t ∈ Finset.range T \ U, ‖D t - D₀ t‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.range T \ U, ε * L * ‖F t‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro t ht
        have htRange := (Finset.mem_sdiff.mp ht).1
        have htNot := (Finset.mem_sdiff.mp ht).2
        have hphase := hmajor t (by simpa [T] using htRange) htNot
        have hHbound : ‖H t‖ ≤ L := by
          have hh := norm_coefficient_le_card T (shiftingSquares N) (-(t : ℤ))
          rw [card_shiftingSquares] at hh
          simpa [H, T, L, shiftingSquares_eq_squaresBelow] using hh
        dsimp [D, D₀, G]
        rw [coefficient_translate]
        have halg :
            F t * (F t * Fourier.phase T (t : ℤ) (d : ℤ)) * H t -
                F t * F t * H t =
              F t * F t * H t *
                (Fourier.phase T (t : ℤ) (d : ℤ) - 1) := by ring
        rw [halg, norm_mul, norm_mul, norm_mul]
        calc
          ‖F t‖ * ‖F t‖ * ‖H t‖ *
              ‖Fourier.phase T (t : ℤ) (d : ℤ) - 1‖ ≤
              ‖F t‖ * ‖F t‖ * L * ε := by gcongr
          _ = ε * L * ‖F t‖ ^ 2 := by ring
      _ ≤ ∑ t ∈ Finset.range T, ε * L * ‖F t‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
        intro t ht _
        positivity
      _ = ε * L * ((T : ℝ) * A.card) := by
        rw [← Finset.mul_sum, hparsevalF]
  have htotal :
      ‖∑ t ∈ Finset.range T, D t - ∑ t ∈ Finset.range T, D₀ t‖ ≤
        2 * B * (T : ℝ) * A.card + ε * L * ((T : ℝ) * A.card) := by
    have hsplitD := Finset.sum_sdiff hU (f := D)
    have hsplitD₀ := Finset.sum_sdiff hU (f := D₀)
    calc
      ‖∑ t ∈ Finset.range T, D t - ∑ t ∈ Finset.range T, D₀ t‖ =
          ‖((∑ t ∈ U, D t) - ∑ t ∈ U, D₀ t) +
            ∑ t ∈ Finset.range T \ U, (D t - D₀ t)‖ := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [← hsplitD, ← hsplitD₀]
        ring
      _ ≤ ‖(∑ t ∈ U, D t) - ∑ t ∈ U, D₀ t‖ +
          ‖∑ t ∈ Finset.range T \ U, (D t - D₀ t)‖ := norm_add_le _ _
      _ ≤ (B * (T : ℝ) * A.card + B * (T : ℝ) * A.card) +
          ε * L * ((T : ℝ) * A.card) :=
        add_le_add (norm_sub_le _ _ |>.trans (add_le_add hminorD hminorD₀))
          hmajorDiff
      _ = 2 * B * (T : ℝ) * A.card +
          ε * L * ((T : ℝ) * A.card) := by ring
  have hcount : (T : ℝ) * shiftedSquarePairCount A d ≤
      2 * B * (T : ℝ) * A.card + ε * L * ((T : ℝ) * A.card) := by
    have hnorm := htotal
    rw [hdft0, sub_zero, ← hdft, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast] at hnorm
    simpa using hnorm
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hTpos
  dsimp [L] at hcount ⊢
  nlinarith

/-- The unconditional short-range KLS shifting estimate.  The constant is
absolute; the dependence on the fixed modulus and denominator threshold is
confined to how far out the eventual statement starts. -/
theorem klsShortShiftingStatement : KLSShortShiftingStatement := by
  refine ⟨16, by norm_num, ?_⟩
  intro C P hC hP
  let M := shiftModulus C P
  have hMinor := QuadraticWeyl.eventually_norm_squareExpSum_le_minor_int P hP
  have hCut := eventually_klsShortShiftCutoff_le_rpow M
  have hShift := eventually_shift_lt ((1 : ℝ) / 16) (by norm_num) M
  have hQlower := eventually_half_rpow_le_dirichletCutoff
  have hPhase := eventually_const_mul_rpow_neg_le_inv_sqrt
    ((1 : ℝ) / 16) (4 * Real.pi * M) (by norm_num) (by positivity) P hP
  filter_upwards [hMinor, hCut, hShift, hQlower, hPhase,
      eventually_ge_atTop (1 : ℕ)] with N hMinorN hCutN hShiftN hQlowerN
        hPhaseN hN
  intro A hA hfree j hj
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hjReal : (j : ℝ) ≤
      (klsShortShiftCutoff M N : ℝ) := by exact_mod_cast hj
  have hjPow : (j : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
    hjReal.trans hCutN
  have hExponent : (1 : ℝ) - 2 * ((1 : ℝ) / 16) = (7 : ℝ) / 8 := by
    norm_num
  have hd : j * M < N := by
    apply hShiftN j
    simpa only [hExponent] using hjPow
  let T := shiftingFourierModulus N
  let Q := QuadraticWeyl.dirichletCutoff N
  have hQposR : (0 : ℝ) < Q := by
    have hpowpos : 0 < (1 / 2 : ℝ) *
        (N : ℝ) ^ ((15 : ℝ) / 16) := by positivity
    exact hpowpos.trans_le (by simpa [Q] using hQlowerN)
  have hQone : 1 ≤ Q := by
    exact_mod_cast (show (1 : ℝ) ≤ Q by
      have hQnat : (0 : ℕ) < Q := by exact_mod_cast hQposR
      exact_mod_cast hQnat)
  choose a b hb1 hbQ hcop happrox using fun t : ℕ =>
    QuadraticWeyl.dirichletApproximationReduced ((t : ℝ) / T) Q hQone
  let U := (Finset.range T).filter fun t => P ≤ b t
  have hU : U ⊆ Finset.range T := Finset.filter_subset _ _
  have hminorCoeff : ∀ t ∈ U,
      ‖Fourier.coefficient T (shiftingSquares N) (-(t : ℤ))‖ ≤
        6 * Real.sqrt ((N : ℝ) / P) := by
    intro t ht
    have hPt : P ≤ b t := (Finset.mem_filter.mp ht).2
    rw [show T = shiftingFourierModulus N by rfl,
      coefficient_shiftingSquares_neg, norm_squareExpSum_neg]
    simpa [Q, QuadraticWeyl.squareRootLength, squareRootCutoff] using
      hMinorN ((t : ℝ) / T) (a t) (b t) hPt (hbQ t) (hcop t) (happrox t)
  have hmajorPhase : ∀ t ∈ Finset.range T, t ∉ U →
      ‖Fourier.phase T (t : ℤ) ((j * M : ℕ) : ℤ) - 1‖ ≤
        1 / Real.sqrt (P : ℝ) := by
    intro t htRange htNot
    have hnotP : ¬P ≤ b t := by
      intro hPt
      exact htNot (Finset.mem_filter.mpr ⟨htRange, hPt⟩)
    have hbP : b t ≤ P := by omega
    have hbdM : b t ∣ M := by
      dsimp [M]
      apply dvd_shiftModulus
      exact Finset.mem_Icc.mpr ⟨hb1 t, hbP⟩
    have hbD : b t ∣ j * M := dvd_mul_of_dvd_right hbdM j
    have hphase0 := norm_phase_mul_sub_one_le_of_approx
      ((t : ℝ) / T) (a t) (b t) Q (j * M)
        (lt_of_lt_of_le Nat.zero_lt_one (hb1 t))
        (lt_of_lt_of_le Nat.zero_lt_one hQone) hbD (happrox t)
    rw [fourier_phase_nat_eq_phase]
    refine (hphase0.trans ?_).trans hPhaseN
    have hjM : ((j * M : ℕ) : ℝ) ≤
        (N : ℝ) ^ ((7 : ℝ) / 8) * M := by
      push_cast
      exact mul_le_mul_of_nonneg_right hjPow (Nat.cast_nonneg M)
    have hbReal : (1 : ℝ) ≤ b t := by exact_mod_cast hb1 t
    have hQhalf : (1 / 2 : ℝ) *
        (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (Q : ℝ) := by
      simpa [Q] using hQlowerN
    have hden : (1 / 2 : ℝ) *
        (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (b t : ℝ) * Q := by
      calc
        (1 / 2 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16) ≤ Q := hQhalf
        _ ≤ (b t : ℝ) * Q := by
          nlinarith [hQposR.le, mul_nonneg (sub_nonneg.mpr hbReal) hQposR.le]
    have hsmallDen : 0 < (1 / 2 : ℝ) *
        (N : ℝ) ^ ((15 : ℝ) / 16) := by positivity
    have hnum : 2 * Real.pi * (j * M : ℕ) ≤
        2 * Real.pi * ((N : ℝ) ^ ((7 : ℝ) / 8) * M) := by
      gcongr
    have hratio : (N : ℝ) ^ ((7 : ℝ) / 8) /
        (N : ℝ) ^ ((15 : ℝ) / 16) =
          (N : ℝ) ^ (-((1 : ℝ) / 16)) := by
      rw [← Real.rpow_sub hNreal]
      congr 1
      norm_num
    calc
      2 * Real.pi * (j * M : ℕ) / ((b t : ℝ) * Q) ≤
          (2 * Real.pi * ((N : ℝ) ^ ((7 : ℝ) / 8) * M)) /
            ((1 / 2 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 16)) := by
        exact div_le_div₀ (by positivity) hnum hsmallDen hden
      _ = 4 * Real.pi * M *
          ((N : ℝ) ^ ((7 : ℝ) / 8) /
            (N : ℝ) ^ ((15 : ℝ) / 16)) := by
        have hpowne : (N : ℝ) ^ ((15 : ℝ) / 16) ≠ 0 :=
          (Real.rpow_pos_of_pos hNreal _).ne'
        field_simp [hpowne]
        ring
      _ = 4 * Real.pi * M * (N : ℝ) ^ (-((1 : ℝ) / 16)) := by
        rw [hratio]
  have hfinite := shiftedSquarePairCount_le_of_fourier_partition
    hNpos hd hA hfree U hU
      (B := 6 * Real.sqrt ((N : ℝ) / P))
      (ε := 1 / Real.sqrt (P : ℝ)) (by positivity) (by positivity)
      hminorCoeff hmajorPhase
  have hcardNat : A.card ≤ N := by
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by rw [Nat.card_Icc]; omega
  have hcard : (A.card : ℝ) ≤ N := by exact_mod_cast hcardNat
  have hL := squareRootCutoff_cast_le_four_sqrt hN
  have hsqrtP : 0 < Real.sqrt (P : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr hP)
  have hsqrtDiv : Real.sqrt ((N : ℝ) / P) =
      Real.sqrt (N : ℝ) / Real.sqrt (P : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg N)]
  have hpow : (N : ℝ) ^ ((3 : ℝ) / 2) =
      (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hNreal, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hminorTerm :
      2 * (6 * Real.sqrt ((N : ℝ) / P)) * A.card ≤
        12 * Real.sqrt ((N : ℝ) / P) * N := by
    calc
      2 * (6 * Real.sqrt ((N : ℝ) / P)) * A.card =
          (12 * Real.sqrt ((N : ℝ) / P)) * A.card := by ring
      _ ≤ (12 * Real.sqrt ((N : ℝ) / P)) * N :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = 12 * Real.sqrt ((N : ℝ) / P) * N := by ring
  have hmajorTerm :
      (1 / Real.sqrt (P : ℝ)) * squareRootCutoff N * A.card ≤
        (1 / Real.sqrt (P : ℝ)) *
          (4 * Real.sqrt (N : ℝ)) * N := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hL (by positivity)) hcard
      (by positivity) (by positivity)
  calc
    (shiftedSquarePairCount A (j * M) : ℝ) ≤
        2 * (6 * Real.sqrt ((N : ℝ) / P)) * A.card +
          (1 / Real.sqrt (P : ℝ)) * squareRootCutoff N * A.card := hfinite
    _ ≤ 12 * Real.sqrt ((N : ℝ) / P) * N +
          (1 / Real.sqrt (P : ℝ)) *
            (4 * Real.sqrt (N : ℝ)) * N :=
      add_le_add hminorTerm hmajorTerm
    _ = 16 * (N : ℝ) ^ ((3 : ℝ) / 2) /
        Real.sqrt (P : ℝ) := by
      rw [hsqrtDiv, hpow]
      field_simp [ne_of_gt hsqrtP]
      ring
    _ = 16 * (N : ℝ) ^ ((3 : ℝ) / 2) /
        Real.sqrt (P : ℝ) := rfl

end

/-! ### Upstream module `ErdosProblems/Erdos438/SquareProgressions.lean` -/

/-!
# Squares in residue-class progressions

This file contains the finite counting facts used in the Khalfalah--Lodha--
Szemerédi argument for Erdős Problem 438.  The statements deliberately keep
all endpoint errors explicit.  In particular, no equidistribution assertion is
made about the individual quadratic-residue lifts: only their total root
multiplicity is used.
-/

/-- The canonical roots of `c` modulo `q`, represented by `Fin q`. -/
def squareRootsMod (q c : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun u => u.val * u.val % q = c % q

/-- The number of roots of `c` modulo `q`. -/
def rootMultiplicity (q c : ℕ) : ℕ :=
  (squareRootsMod q c).card

@[simp]
theorem mem_squareRootsMod {q c : ℕ} {u : Fin q} :
    u ∈ squareRootsMod q c ↔ u.val * u.val % q = c % q := by
  simp [squareRootsMod]

theorem rootMultiplicity_pos {q c : ℕ} {u : Fin q}
    (hu : u.val * u.val % q = c % q) :
    0 < rootMultiplicity q c := by
  rw [rootMultiplicity, Finset.card_pos]
  exact ⟨u, by simpa using hu⟩

/-- A square in `ZMod q` has positive root multiplicity in the canonical
natural-number model. -/
theorem rootMultiplicity_pos_of_isSquare_zmod {q c : ℕ} (hq : 0 < q)
    (hc : IsSquare (c : ZMod q)) :
    0 < rootMultiplicity q c := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨z, hz⟩ := hc
  let u : Fin q := ⟨z.val, ZMod.val_lt z⟩
  apply rootMultiplicity_pos (u := u)
  have hzval := congrArg ZMod.val hz
  simpa only [ZMod.val_natCast, ZMod.val_mul, u] using hzval.symm

/-- The members of a half-open interval belonging to one residue class. -/
def residueClassIco (q a H : ℕ) (u : Fin q) : Finset ℕ :=
  (Finset.Ico a (a + H * q)).filter fun z => z ≡ u.val [MOD q]

/-- Every residue occurs exactly `H` times in an interval of length `H*q`.

This is the endpoint-exact finite form of the elementary ``length divided by
the modulus'' estimate used in the paper.
-/
theorem card_residueClassIco {q a H : ℕ} (hq : 0 < q) (u : Fin q) :
    (residueClassIco q a H u).card = H := by
  have hs : residueClassIco q a H u =
      {x ∈ Finset.range (a + H * q) | x ≡ u.val [MOD q]} \
        {x ∈ Finset.range a | x ≡ u.val [MOD q]} := by
    ext x
    simp only [residueClassIco, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_sdiff, Finset.mem_range, not_and]
    constructor
    · rintro ⟨⟨hax, hxb⟩, hmod⟩
      exact ⟨⟨hxb, hmod⟩, fun hxa _ => (not_lt_of_ge hax) hxa⟩
    · rintro ⟨⟨hxb, hmod⟩, hnot⟩
      exact ⟨⟨not_lt.mp (fun hxa => hnot hxa hmod), hxb⟩, hmod⟩
  rw [hs, Finset.card_sdiff]
  have hinter :
      {x ∈ Finset.range a | x ≡ u.val [MOD q]} ∩
          {x ∈ Finset.range (a + H * q) | x ≡ u.val [MOD q]} =
        {x ∈ Finset.range a | x ≡ u.val [MOD q]} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · rintro ⟨hxa, hmod⟩
      exact ⟨⟨hxa, hmod⟩,
        ⟨hxa.trans_le (Nat.le_add_right _ _), hmod⟩⟩
  rw [hinter, ← Nat.count_eq_card_filter_range,
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hq,
    Nat.count_modEq_card _ hq]
  rw [Nat.add_mul_div_right _ _ hq, Nat.add_mul_mod_self_right]
  omega

/-- The roots of `c` in an interval consisting of `H` complete periods. -/
def squareRootsInIco (q c a H : ℕ) : Finset ℕ :=
  (squareRootsMod q c).biUnion (residueClassIco q a H)

theorem mem_squareRootsInIco {q c a H z : ℕ} (hq : 0 < q) :
    z ∈ squareRootsInIco q c a H ↔
      z ∈ Finset.Ico a (a + H * q) ∧ z * z % q = c % q := by
  constructor
  · intro hz
    rw [squareRootsInIco, Finset.mem_biUnion] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hzu' := Finset.mem_filter.mp hzu
    have hmod : z % q = u.val :=
      Nat.mod_eq_of_modEq hzu'.2 u.isLt
    refine ⟨hzu'.1, ?_⟩
    rw [Nat.mul_mod, hmod, mem_squareRootsMod.mp hu]
  · rintro ⟨hzIco, hzsq⟩
    let u : Fin q := ⟨z % q, Nat.mod_lt z hq⟩
    rw [squareRootsInIco, Finset.mem_biUnion]
    refine ⟨u, ?_, ?_⟩
    · rw [mem_squareRootsMod]
      simpa [u, Nat.mul_mod] using hzsq
    · simp only [residueClassIco, Finset.mem_filter]
      refine ⟨hzIco, ?_⟩
      simp [Nat.ModEq, u]

/-- The exact root count in `H` complete periods. -/
theorem card_squareRootsInIco {q c a H : ℕ} (hq : 0 < q) :
    (squareRootsInIco q c a H).card = rootMultiplicity q c * H := by
  have hpair : (squareRootsMod q c : Set (Fin q)).PairwiseDisjoint
      (residueClassIco q a H) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro u _ v _ huv
    obtain ⟨z, hz⟩ := huv
    have hzu' := Finset.mem_filter.mp (Finset.mem_inter.mp hz).1
    have hzv' := Finset.mem_filter.mp (Finset.mem_inter.mp hz).2
    have huMod : z % q = u.val := by
      exact Nat.mod_eq_of_modEq hzu'.2 u.isLt
    have hvMod : z % q = v.val := by
      exact Nat.mod_eq_of_modEq hzv'.2 v.isLt
    exact Fin.ext (huMod.symm.trans hvMod)
  rw [squareRootsInIco, Finset.card_biUnion hpair]
  calc
    ∑ u ∈ squareRootsMod q c, (residueClassIco q a H u).card =
        ∑ _u ∈ squareRootsMod q c, H := by
          apply Finset.sum_congr rfl
          intro u _
          exact card_residueClassIco hq u
    _ = (squareRootsMod q c).card * H := Finset.sum_const_nat (fun _ _ => rfl)
    _ = rootMultiplicity q c * H := by rw [rootMultiplicity]

/-- Square the roots occurring in a complete-period interval. -/
def squareValuesInIco (q c a H : ℕ) : Finset ℕ :=
  (squareRootsInIco q c a H).image fun z => z * z

/-- Squaring is injective on natural numbers, so root multiplicity is retained. -/
theorem card_squareValuesInIco {q c a H : ℕ} (hq : 0 < q) :
    (squareValuesInIco q c a H).card = rootMultiplicity q c * H := by
  rw [squareValuesInIco,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_self_inj.mp h),
    card_squareRootsInIco hq]

theorem mem_squareValuesInIco {q c a H n : ℕ} (hq : 0 < q) :
    n ∈ squareValuesInIco q c a H ↔
      ∃ z ∈ Finset.Ico a (a + H * q),
        z * z % q = c % q ∧ n = z * z := by
  simp only [squareValuesInIco, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_squareRootsInIco hq).mp hz |>.1,
      (mem_squareRootsInIco hq).mp hz |>.2, rfl⟩
  · rintro ⟨z, hzIco, hzmod, rfl⟩
    exact ⟨z, (mem_squareRootsInIco hq).mpr ⟨hzIco, hzmod⟩, rfl⟩

/-- Shift indices at which the translate of `x+y` is a square. -/
def shiftedSquareIndices (x y Q J : ℕ) : Finset ℕ :=
  (Finset.range (J + 1)).filter fun j => IsSquare (x + y + j * Q)

/-- Inject a complete block of square roots into square-valued shift indices.

The hypotheses are purely finite endpoint conditions.  Taking `H = 1` is the
particularly useful KLS application: one complete root period already retains
the full root multiplicity of the refined square residue.
-/
theorem rootMultiplicity_mul_le_card_shiftedSquareIndices
    {Q c x y a H J : ℕ} (hQ : 0 < Q)
    (hresidue : (x + y) % Q = c % Q) (hlower : x + y ≤ a * a)
    (hupper : (a + H * Q) * (a + H * Q) ≤ x + y + (J + 1) * Q) :
    rootMultiplicity Q c * H ≤ (shiftedSquareIndices x y Q J).card := by
  rw [← card_squareValuesInIco (a := a) hQ]
  let f : ℕ → ℕ := fun n => (n - (x + y)) / Q
  have hdata : ∀ n ∈ squareValuesInIco Q c a H,
      x + y ≤ n ∧ n % Q = c % Q ∧ IsSquare n ∧
        n < x + y + (J + 1) * Q := by
    intro n hn
    obtain ⟨z, hzIco, hzmod, rfl⟩ := (mem_squareValuesInIco hQ).mp hn
    have hzlo := (Finset.mem_Ico.mp hzIco).1
    have hzhi := (Finset.mem_Ico.mp hzIco).2
    exact ⟨hlower.trans (Nat.mul_le_mul hzlo hzlo), hzmod, IsSquare.mul_self z,
      (Nat.mul_self_lt_mul_self hzhi).trans_le hupper⟩
  have heq : ∀ n ∈ squareValuesInIco Q c a H,
      x + y + Q * f n = n := by
    intro n hn
    have hn := hdata n hn
    have hmodeq : x + y ≡ n [MOD Q] := by
      rw [Nat.ModEq, hresidue, hn.2.1]
    have hdvd : Q ∣ n - (x + y) :=
      (Nat.modEq_iff_dvd' hn.1).mp hmodeq
    dsimp only [f]
    rw [Nat.mul_div_cancel' hdvd, Nat.add_sub_of_le hn.1]
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    have hn' := hdata n hn
    have hnEq := heq n hn
    have hshift : f n < J + 1 := by
      have hmul : Q * f n < Q * (J + 1) := by
        have hnupper := hn'.2.2.2
        rw [← hnEq] at hnupper
        rw [Nat.mul_comm (J + 1) Q] at hnupper
        exact Nat.add_lt_add_iff_left.mp hnupper
      exact (Nat.mul_lt_mul_left hQ).mp hmul
    change f n ∈ shiftedSquareIndices x y Q J
    rw [shiftedSquareIndices, Finset.mem_filter, Finset.mem_range]
    refine ⟨hshift, ?_⟩
    rw [Nat.mul_comm, hnEq]
    exact hn'.2.2.1
  · intro n hn m hm hnm
    have hnEq := heq n hn
    have hmEq := heq m hm
    calc
      n = x + y + Q * f n := hnEq.symm
      _ = x + y + Q * f m := by rw [hnm]
      _ = m := hmEq

theorem rootMultiplicity_le_card_shiftedSquareIndices
    {Q c x y a J : ℕ} (hQ : 0 < Q)
    (hresidue : (x + y) % Q = c % Q) (hlower : x + y ≤ a * a)
    (hupper : (a + Q) * (a + Q) ≤ x + y + (J + 1) * Q) :
    rootMultiplicity Q c ≤ (shiftedSquareIndices x y Q J).card := by
  simpa using rootMultiplicity_mul_le_card_shiftedSquareIndices
    (Q := Q) (c := c) (x := x) (y := y) (a := a) (H := 1) (J := J)
    hQ hresidue hlower (by simpa using hupper)

/-- An explicit `O(√N+Q)` shift cutoff large enough to contain one complete
root period whenever `x,y ≤ N`. -/
def squareShiftCutoff (N Q : ℕ) : ℕ :=
  4 * Nat.sqrt (2 * N) + 2 * Q + 4

theorem one_root_period_endpoint_le
    {N Q x y : ℕ} (hQ : 0 < Q) (hx : x ≤ N) (hy : y ≤ N) :
    (Nat.sqrt (x + y) + 1 + Q) * (Nat.sqrt (x + y) + 1 + Q) ≤
      x + y + (squareShiftCutoff N Q + 1) * Q := by
  let a := Nat.sqrt (x + y)
  let s := Nat.sqrt (2 * N)
  have ht : x + y ≤ 2 * N := by omega
  have has : a ≤ s := Nat.sqrt_le_sqrt ht
  have ha2 : a * a ≤ x + y := Nat.sqrt_le (x + y)
  have hasQ : a * Q ≤ s * Q := Nat.mul_le_mul_right Q has
  have haQ : a ≤ a * Q := by nlinarith
  dsimp [a, s] at *
  dsimp [squareShiftCutoff]
  nlinarith

/-- One complete root period gives a direct lower bound on the number of
square-valued shifts up to the explicit cutoff. -/
theorem rootMultiplicity_le_card_shiftedSquareIndices_cutoff
    {N Q c x y : ℕ} (hQ : 0 < Q) (hx : x ≤ N) (hy : y ≤ N)
    (hresidue : (x + y) % Q = c % Q) :
    rootMultiplicity Q c ≤
      (shiftedSquareIndices x y Q (squareShiftCutoff N Q)).card := by
  apply rootMultiplicity_le_card_shiftedSquareIndices hQ hresidue
  · exact (Nat.lt_succ_sqrt (x + y)).le
  · exact one_root_period_endpoint_le hQ hx hy

/-! ## Root multiplicity after refining the modulus -/

/-- All roots modulo `q*r` whose reduction modulo `q` is a root of `c`. -/
def rootsAbove (q r c : ℕ) : Finset (Fin (q * r)) :=
  Finset.univ.filter fun x => x.val * x.val % q = c % q

@[simp]
theorem mem_rootsAbove {q r c : ℕ} {x : Fin (q * r)} :
    x ∈ rootsAbove q r c ↔ x.val * x.val % q = c % q := by
  simp [rootsAbove]

/-- The canonical equivalence `(j,u) ↦ u+qj` between a refined residue
and its coarse residue plus lift index. -/
def liftResidueEquiv (q r : ℕ) : Fin r × Fin q ≃ Fin (q * r) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm r q)).toEquiv

@[simp]
theorem liftResidueEquiv_val (q r : ℕ) (x : Fin r × Fin q) :
    (liftResidueEquiv q r x).val = x.2.val + q * x.1.val := by
  rfl

/-- Every coarse root has exactly `r` lifts modulo `q*r`. -/
theorem card_rootsAbove {q r c : ℕ} :
    (rootsAbove q r c).card = r * rootMultiplicity q c := by
  classical
  have hcard : (rootsAbove q r c).card =
      ((Finset.univ : Finset (Fin r)) ×ˢ squareRootsMod q c).card := by
    symm
    apply Finset.card_bij
        (fun x _ => liftResidueEquiv q r x)
    · intro x hx
      have hx' := Finset.mem_product.mp hx
      rw [mem_rootsAbove, liftResidueEquiv_val]
      have hmod : (x.2.val + q * x.1.val) % q = x.2.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
      calc
        (x.2.val + q * x.1.val) * (x.2.val + q * x.1.val) % q =
            ((x.2.val + q * x.1.val) % q) *
              ((x.2.val + q * x.1.val) % q) % q := Nat.mul_mod _ _ _
        _ = x.2.val * x.2.val % q := by rw [hmod]
        _ = c % q := mem_squareRootsMod.mp hx'.2
    · intro x _ y _ hxy
      exact (liftResidueEquiv q r).injective hxy
    · intro y hy
      let x := (liftResidueEquiv q r).symm y
      refine ⟨x, ?_, (liftResidueEquiv q r).apply_symm_apply y⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and]
      rw [mem_squareRootsMod]
      have hy' := mem_rootsAbove.mp hy
      have hval : y.val = x.2.val + q * x.1.val := by
        have hval' : (liftResidueEquiv q r x).val = y.val :=
          congrArg Fin.val ((liftResidueEquiv q r).apply_symm_apply y)
        rw [liftResidueEquiv_val] at hval'
        exact hval'.symm
      rw [hval] at hy'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt,
        Nat.mul_mod] using hy'
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    rootMultiplicity]

/-- The lift index of the quadratic residue represented by `x²` modulo
`q*r`. -/
def squareLiftIndex (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (x : Fin (q * r)) : Fin r :=
  ⟨(x.val * x.val % (q * r)) / q,
    (Nat.div_lt_iff_lt_mul hq).2 <| by
      simpa [Nat.mul_comm] using Nat.mod_lt (x.val * x.val) (Nat.mul_pos hq hr)⟩

/-- Root multiplicity in one particular quadratic-residue lift. -/
def liftedRootMultiplicity (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (w : Fin r) : ℕ :=
  ((rootsAbove q r c).filter fun x => squareLiftIndex q r hq hr x = w).card

/-- Root multiplicity is conserved in aggregate over all refined residue
classes.  This is the corrected replacement for an unjustified uniformity
claim about quadratic residues in the informal argument. -/
theorem sum_liftedRootMultiplicity {q r c : ℕ} (hq : 0 < q) (hr : 0 < r) :
    ∑ w : Fin r, liftedRootMultiplicity q r c hq hr w =
      r * rootMultiplicity q c := by
  rw [← card_rootsAbove]
  convert (Finset.sum_fiberwise (rootsAbove q r c)
    (squareLiftIndex q r hq hr) (fun _ => (1 : ℕ))) using 1 <;>
    simp [liftedRootMultiplicity]

/-- For a canonical coarse residue `c`, the square residue of a root in fiber
`w` is exactly `c+q*w`. -/
theorem square_mod_refinedMod_eq_add_mul_liftIndex
    {q r c : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : c < q)
    {x : Fin (q * r)} (hx : x ∈ rootsAbove q r c) :
    x.val * x.val % (q * r) =
      c + q * (squareLiftIndex q r hq hr x).val := by
  have hcoarse : (x.val * x.val % (q * r)) % q = c := by
    rw [Nat.mod_mod_of_dvd (x.val * x.val) (dvd_mul_right q r),
      mem_rootsAbove.mp hx, Nat.mod_eq_of_lt hc]
  have hdivmod := Nat.div_add_mod (x.val * x.val % (q * r)) q
  dsimp only [squareLiftIndex]
  omega

/-- The fiber multiplicity is exactly the ordinary root multiplicity of the
corresponding canonical residue modulo the refined modulus. -/
theorem liftedRootMultiplicity_eq_rootMultiplicity
    {q r c : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : c < q) (w : Fin r) :
    liftedRootMultiplicity q r c hq hr w =
      rootMultiplicity (q * r) (c + q * w.val) := by
  have hres : c + q * w.val < q * r := by
    have hw := w.isLt
    nlinarith
  rw [liftedRootMultiplicity, rootMultiplicity]
  congr 1
  ext x
  simp only [Finset.mem_filter, mem_rootsAbove, mem_squareRootsMod]
  constructor
  · rintro ⟨hxroot, hxindex⟩
    rw [Nat.mod_eq_of_lt hres]
    exact square_mod_refinedMod_eq_add_mul_liftIndex hq hr hc
      (mem_rootsAbove.mpr hxroot) |>.trans (by rw [hxindex])
  · intro hx
    have hxres : x.val * x.val % (q * r) = c + q * w.val := by
      simpa [Nat.mod_eq_of_lt hres] using hx
    have hxroot : x.val * x.val % q = c % q := by
      rw [← Nat.mod_mod_of_dvd (x.val * x.val) (dvd_mul_right q r), hxres,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    refine ⟨hxroot, Fin.ext ?_⟩
    dsimp only [squareLiftIndex]
    rw [hxres, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hc, zero_add]

/-! ## Compatible refined classes and the carry -/

/-- The unique partner of `u` in the congruence `u+v+κ=w (mod r)`. -/
def cyclicPartner {r : ℕ} (_ : 0 < r) (κ w u : Fin r) : Fin r :=
  w - u - κ

theorem cyclicPartner_involutive {r : ℕ} (hr : 0 < r) (κ w u : Fin r) :
    cyclicPartner hr κ w (cyclicPartner hr κ w u) = u := by
  let : NeZero r := ⟨hr.ne'⟩
  simp only [cyclicPartner]
  abel

/-- The admissible first indices `u`; their unique partners lie in `G₂`. -/
def compatibleIndices {r : ℕ} (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ w : Fin r) : Finset (Fin r) :=
  G₁.filter fun u => cyclicPartner hr κ w u ∈ G₂

/-- Preimage of a set under the cyclic partner involution. -/
def translatedPreimage {r : ℕ} (hr : 0 < r)
    (G : Finset (Fin r)) (κ w : Fin r) : Finset (Fin r) :=
  Finset.univ.filter fun u => cyclicPartner hr κ w u ∈ G

/-- Translation/reflection of a subset of `Fin r` has the same cardinality. -/
theorem card_translatedPreimage {r : ℕ} (hr : 0 < r)
    (G : Finset (Fin r)) (κ w : Fin r) :
    (translatedPreimage hr G κ w).card = G.card := by
  classical
  apply Finset.card_bij (fun u _ => cyclicPartner hr κ w u)
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u _ v _ huv
    have huv' := congrArg (cyclicPartner hr κ w) huv
    simpa only [cyclicPartner_involutive] using huv'
  · intro v hv
    refine ⟨cyclicPartner hr κ w v, ?_, ?_⟩
    · simp only [translatedPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [cyclicPartner_involutive] using hv
    · exact cyclicPartner_involutive hr κ w v

/-- Inclusion--exclusion lower bound for compatible refined-class pairs. -/
theorem card_add_card_le_add_card_compatibleIndices
    {r : ℕ} (hr : 0 < r) (G₁ G₂ : Finset (Fin r)) (κ w : Fin r) :
    G₁.card + G₂.card ≤
      r + (compatibleIndices hr G₁ G₂ κ w).card := by
  let T : Finset (Fin r) := translatedPreimage hr G₂ κ w
  have hT : T.card = G₂.card := card_translatedPreimage hr G₂ κ w
  have hcompat : compatibleIndices hr G₁ G₂ κ w = G₁ ∩ T := by
    ext u
    simp [compatibleIndices, translatedPreimage, T]
  have hunion : (G₁ ∪ T).card ≤ r := by
    simpa using (Finset.card_le_card (Finset.subset_univ (G₁ ∪ T)))
  have hinter := Finset.card_inter_add_card_union G₁ T
  rw [hcompat, ← hT]
  omega

/-- The numerical `7/8 + 7/8 - 1 = 3/4` form used in the KLS proof. -/
theorem three_mul_le_four_mul_card_compatibleIndices
    {r : ℕ} (hr : 0 < r) (G₁ G₂ : Finset (Fin r)) (κ w : Fin r)
    (h₁ : 7 * r ≤ 8 * G₁.card) (h₂ : 7 * r ≤ 8 * G₂.card) :
    3 * r ≤ 4 * (compatibleIndices hr G₁ G₂ κ w).card := by
  have hcompat := card_add_card_le_add_card_compatibleIndices hr G₁ G₂ κ w
  omega

/-- The aggregate root multiplicity, weighted by the number of compatible
refined-class pairs above each square-residue lift. -/
def weightedCompatibleRootCount
    (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r) : ℕ :=
  ∑ w : Fin r,
    (compatibleIndices hr G₁ G₂ κ w).card *
      liftedRootMultiplicity q r c hq hr w

/-- Aggregate `3/4` lower bound.  This is the finite weighted form needed to
combine compatibility with root-multiplicity conservation; it does not assume
that multiplicity is uniform over the refined quadratic residues. -/
theorem three_mul_mul_le_four_mul_weightedCompatibleRootCount
    {q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r)
    (h₁ : 7 * r ≤ 8 * G₁.card) (h₂ : 7 * r ≤ 8 * G₂.card) :
    (3 * r) * (r * rootMultiplicity q c) ≤
      4 * weightedCompatibleRootCount q r c hq hr G₁ G₂ κ := by
  have hsum :
      ∑ w : Fin r, (3 * r) * liftedRootMultiplicity q r c hq hr w ≤
        ∑ w : Fin r,
          (4 * (compatibleIndices hr G₁ G₂ κ w).card) *
            liftedRootMultiplicity q r c hq hr w := by
    apply Finset.sum_le_sum
    intro w _
    exact Nat.mul_le_mul_right _
      (three_mul_le_four_mul_card_compatibleIndices hr G₁ G₂ κ w h₁ h₂)
  have hleft :
      ∑ w : Fin r, (3 * r) * liftedRootMultiplicity q r c hq hr w =
        (3 * r) * (r * rootMultiplicity q c) := by
    rw [← Finset.mul_sum, sum_liftedRootMultiplicity hq hr]
  have hright :
      ∑ w : Fin r,
          (4 * (compatibleIndices hr G₁ G₂ κ w).card) *
            liftedRootMultiplicity q r c hq hr w =
        4 * weightedCompatibleRootCount q r c hq hr G₁ G₂ κ := by
    rw [weightedCompatibleRootCount, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rwa [hleft, hright] at hsum

/-- Carry from adding two canonical residues modulo `q`. -/
def residueCarry (q a b : ℕ) : ℕ := (a + b) / q

/-- Exact carry identity for addition of two refined residue classes. -/
theorem refinedResidue_add_eq
    {q a b u v : ℕ} (_ : 0 < q) :
    (a + q * u) + (b + q * v) =
      (a + b) % q + q * (u + v + residueCarry q a b) := by
  dsimp only [residueCarry]
  have hdivmod := Nat.div_add_mod (a + b) q
  calc
    (a + q * u) + (b + q * v) = (a + b) + q * (u + v) := by ring
    _ = (q * ((a + b) / q) + (a + b) % q) + q * (u + v) := by
      rw [hdivmod]
    _ = (a + b) % q + q * (u + v + (a + b) / q) := by ring

/-- Reducing the carry identity modulo `q*r` leaves precisely the cyclic
compatibility equation on the lift indices. -/
theorem refinedResidue_add_mod
    {q r a b : ℕ} (hq : 0 < q) (hr : 0 < r) (u v : Fin r) :
    ((a + q * u.val) + (b + q * v.val)) % (q * r) =
      (a + b) % q + q * ((u.val + v.val + residueCarry q a b) % r) := by
  rw [refinedResidue_add_eq hq]
  have hc : (a + b) % q < q := Nat.mod_lt _ hq
  have hw : (u.val + v.val + residueCarry q a b) % r < r := Nat.mod_lt _ hr
  have hsmall :
      (a + b) % q + q * ((u.val + v.val + residueCarry q a b) % r) < q * r := by
    nlinarith
  have hcqr : (a + b) % q < q * r := by nlinarith
  calc
    ((a + b) % q + q * (u.val + v.val + residueCarry q a b)) % (q * r) =
        (((a + b) % q) % (q * r) +
          (q * (u.val + v.val + residueCarry q a b)) % (q * r)) % (q * r) :=
      Nat.add_mod _ _ _
    _ = ((a + b) % q +
          q * ((u.val + v.val + residueCarry q a b) % r)) % (q * r) := by
      rw [Nat.mod_eq_of_lt hcqr, Nat.mul_mod_mul_left]
    _ = (a + b) % q +
          q * ((u.val + v.val + residueCarry q a b) % r) :=
      Nat.mod_eq_of_lt hsmall

/-! ### Upstream module `ErdosProblems/Erdos438/Upper.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026.
Released under Apache 2.0 license.
-/

/-!
# The Khalfalah--Lodha--Szemeredi upper bound for Erdos Problem 438

This file assembles the finite residue-density energy increment, the
Lagarias--Odlyzko--Shearer modular bound, the square-progression count, and
the KLS shifting estimate.  Its public result is the exact eventual upper
bound required to squeeze the extremal density to `11 / 32`.
-/

open _root_.Filter
noncomputable section

/-- The least multiple of `q` which is at least `N`.  The KLS argument pads
the ambient interval once to this endpoint, after all moduli have been
chosen. -/
def paddedEndpoint (q N : ℕ) : ℕ := q * (N ⌈/⌉ q)

theorem dvd_paddedEndpoint (q N : ℕ) : q ∣ paddedEndpoint q N := by
  exact dvd_mul_right q (N ⌈/⌉ q)

theorem le_paddedEndpoint {q N : ℕ} (hq : 0 < q) :
    N ≤ paddedEndpoint q N := by
  simpa [paddedEndpoint, nsmul_eq_mul] using
    (le_smul_ceilDiv (a := q) (b := N) hq)

/-- Padding adds fewer than one complete block. -/
theorem paddedEndpoint_lt_add {q N : ℕ} (hq : 0 < q) :
    paddedEndpoint q N < N + q := by
  rw [paddedEndpoint, Nat.ceilDiv_eq_add_pred_div]
  have hmul : q * ((N + q - 1) / q) ≤ N + q - 1 :=
    Nat.mul_div_le (N + q - 1) q
  have hone : N + q - 1 < N + q := by omega
  exact hmul.trans_lt hone

/-- The eventual epsilon-form of the KLS upper estimate. -/
def EventuallyUpper : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, admissible N A →
      (A.card : ℝ) / (N : ℝ) ≤ (11 : ℝ) / 32 + ε

/-- Converting a linear cardinality estimate to the normalized form. -/
theorem card_div_le_of_card_le_mul {N : ℕ} {A : Finset ℕ} {c : ℝ}
    (hN : 0 < N) (h : (A.card : ℝ) ≤ c * (N : ℝ)) :
    (A.card : ℝ) / (N : ℝ) ≤ c := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  simpa [mul_comm] using h

/-! ## Quantitative parameter tower -/

/-- Number of energy levels used for an internal reciprocal margin `1 / k`.
The deliberately generous constant leaves room for every strict inequality
in the bad-parent argument. -/
def klsLevelCount (k : ℕ) : ℕ := 8193 * k ^ 3

/-- Denominator threshold at one stage of the KLS tower. -/
def klsThreshold (K k q : ℕ) : ℕ :=
  (8193 * (K + 1) * (k + 1) ^ 2 * q ^ 2) ^ 2 + 1

theorem klsThreshold_sqrt_lower {K k q : ℕ} {C : ℝ}
    (hC : C ≤ K + 1) (hq : 0 < q) :
    320 * C * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 <
      Real.sqrt (klsThreshold K k q : ℝ) := by
  let S : ℕ := 8193 * (K + 1) * (k + 1) ^ 2 * q ^ 2
  have hSpos : (0 : ℝ) < S := by
    dsimp [S]
    positivity
  have hSsqrt : (S : ℝ) < Real.sqrt (klsThreshold K k q : ℝ) := by
    rw [Real.lt_sqrt hSpos.le]
    dsimp only [klsThreshold, S]
    push_cast
    nlinarith
  have hfactor : (0 : ℝ) < (K + 1) * (k + 1) ^ 2 * q ^ 2 := by positivity
  calc
    320 * C * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤
        320 * ((K : ℝ) + 1) * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      gcongr
    _ ≤ 320 * ((K : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
      gcongr
      nlinarith
    _ < 8193 * ((K : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
      have hconst : (320 : ℝ) < 8193 := by norm_num
      have := mul_lt_mul_of_pos_right hconst hfactor
      simpa only [mul_assoc] using this
    _ = (S : ℝ) := by
      dsimp [S]
      push_cast
      ring
    _ < Real.sqrt (klsThreshold K k q : ℝ) := hSsqrt

/-- The nested moduli.  At a successor stage every denominator at most the
chosen threshold divides the refinement factor. -/
def klsModulus (K k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => shiftModulus (klsModulus K k i) (klsThreshold K k (klsModulus K k i))

@[simp] theorem klsModulus_zero (K k : ℕ) : klsModulus K k 0 = 1 := rfl

@[simp] theorem klsModulus_succ (K k i : ℕ) :
    klsModulus K k (i + 1) =
      shiftModulus (klsModulus K k i) (klsThreshold K k (klsModulus K k i)) := rfl

theorem klsModulus_pos (K k i : ℕ) : 0 < klsModulus K k i := by
  induction i with
  | zero => simp
  | succ i ih => simpa using shiftModulus_pos ih

theorem klsModulus_dvd_succ (K k i : ℕ) :
    klsModulus K k i ∣ klsModulus K k (i + 1) := by
  simp only [klsModulus_succ, shiftModulus]
  exact dvd_mul_right _ _

theorem klsModulus_dvd_add (K k i d : ℕ) :
    klsModulus K k i ∣ klsModulus K k (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      exact ih.trans (by simpa [Nat.add_assoc] using klsModulus_dvd_succ K k (i + d))

theorem klsModulus_dvd_of_le (K k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    klsModulus K k i ∣ klsModulus K k j := by
  have hij' : i + (j - i) = j := Nat.add_sub_of_le hij
  simpa [hij'] using klsModulus_dvd_add K k i (j - i)

/-- The elementary telescoping pigeonhole used to select a level of small
energy increment.  This form keeps the proof independent of the particular
residue-density representation. -/
theorem exists_small_increment (L : ℕ) (hL : 0 < L) (e : ℕ → ℝ)
    (hspan : e L - e 0 ≤ (1 : ℝ) / 4) :
    ∃ i < L, e (i + 1) - e i ≤ (1 : ℝ) / (4 * L) := by
  have hconst :
      (∑ i ∈ Finset.range L, (1 : ℝ) / (4 * L)) = (1 : ℝ) / 4 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hL.ne']
  have hsum :
      (∑ i ∈ Finset.range L, (e (i + 1) - e i)) ≤
        ∑ i ∈ Finset.range L, (1 : ℝ) / (4 * L) := by
    rw [Finset.sum_range_sub, hconst]
    exact hspan
  obtain ⟨i, hi, hsmall⟩ :=
    Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr hL⟩ hsum
  exact ⟨i, Finset.mem_range.mp hi, hsmall⟩

/-! ## Residue-density profiles -/

/-- The part of `A` in a residue class modulo `q`. -/
def residueSlice (A : Finset ℕ) (q : ℕ) (j : Fin q) : Finset ℕ :=
  A.filter fun n ↦ n ≡ j.val [MOD q]

@[simp] theorem mem_residueSlice {A : Finset ℕ} {q : ℕ} {j : Fin q} {n : ℕ} :
    n ∈ residueSlice A q j ↔ n ∈ A ∧ n ≡ j.val [MOD q] := by
  simp [residueSlice]

/-- The residue classes partition `A`. -/
theorem sum_card_residueSlice {q : ℕ} (hq : 0 < q) (A : Finset ℕ) :
    ∑ j : Fin q, (residueSlice A q j).card = A.card := by
  have hslice : ∀ j : Fin q,
      residueSlice A q j =
        A.filter (fun n ↦ Energy.residueIndex q hq n = j) := by
    intro j
    apply Finset.ext
    intro n
    simp [residueSlice, Energy.residueIndex, Nat.ModEq, Fin.ext_iff,
      Nat.mod_eq_of_lt j.isLt]
  simpa [hslice, Energy.residueClassCard] using
    Energy.sum_residueClassCard A q hq

/-- Normalized density of one residue class. -/
def residueDensity (A : Finset ℕ) (N q : ℕ) (j : Fin q) : ℝ :=
  (q : ℝ) * (residueSlice A q j).card / (N : ℝ)

/-- The mean of the residue-density profile is the density of `A`. -/
theorem mean_residueDensity {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (A : Finset ℕ) :
    Energy.mean (residueDensity A N q) = (A.card : ℝ) / (N : ℝ) := by
  have hsum : (∑ j : Fin q, ((residueSlice A q j).card : ℝ)) = A.card := by
    exact_mod_cast sum_card_residueSlice hq A
  unfold Energy.mean residueDensity
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
  field_simp [hN.ne', hq.ne']

/-- A residue slice in a padded interval has the expected capacity. -/
theorem residueSlice_card_le_div {N q : ℕ} (_ : 0 < N) (hq : 0 < q)
    (hdiv : q ∣ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (j : Fin q) :
    (residueSlice A q j).card ≤ N / q := by
  have hsubset : residueSlice A q j ⊆ residueClassIco q 1 (N / q) j := by
    intro n hn
    have hnA := (mem_residueSlice.mp hn).1
    have hnIcc := Finset.mem_Icc.mp (hA hnA)
    have hNdiv : N / q * q = N := Nat.div_mul_cancel hdiv
    simp only [residueClassIco, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hnIcc.1, ?_⟩, (mem_residueSlice.mp hn).2⟩
    omega
  calc
    (residueSlice A q j).card ≤ (residueClassIco q 1 (N / q) j).card :=
      Finset.card_le_card hsubset
    _ = N / q := card_residueClassIco hq j

/-- After one-time padding, every residue density lies in `[0,1]`. -/
theorem residueDensity_isDensity {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (hdiv : q ∣ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    Energy.IsDensity (residueDensity A N q) := by
  intro j
  constructor
  · unfold residueDensity
    positivity
  · have hcard := residueSlice_card_le_div hN hq hdiv hA j
    have hqN : q ≤ N := Nat.le_of_dvd hN hdiv
    have hdivpos : 0 < N / q := Nat.div_pos hqN hq
    have hcancel : q * (N / q) = N := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
    unfold residueDensity
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast (Nat.mul_le_mul_left q hcard |>.trans_eq hcancel)

/-- Decomposition of a residue modulo a product into a coarse residue and a
lift index. -/
theorem mod_mul_decompose {n q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    n % (q * r) = n % q + q * ((n / q) % r) := by
  have hdecomp : n % q + q * (n / q) = n := Nat.mod_add_div n q
  calc
    n % (q * r) = (n % q + q * (n / q)) % (q * r) := by rw [hdecomp]
    _ = ((n % q) % (q * r) + (q * (n / q)) % (q * r)) % (q * r) := by
      rw [Nat.add_mod]
    _ = (n % q + q * ((n / q) % r)) % (q * r) := by
      have hlt : n % q < q * r := by
        have hmod := Nat.mod_lt n hq
        nlinarith
      rw [Nat.mod_eq_of_lt hlt, Nat.mul_mod_mul_left]
    _ = n % q + q * ((n / q) % r) := by
      rw [Nat.mod_eq_of_lt]
      have h₁ := Nat.mod_lt n hq
      have h₂ := Nat.mod_lt (n / q) hr
      nlinarith

/-- A residue modulo `q*r` is equivalently a coarse residue and its lift
index. -/
theorem modEq_refinedResidue_iff {n q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (j : Fin q) (k : Fin r) :
    n ≡ j.val + q * k.val [MOD q * r] ↔
      n ≡ j.val [MOD q] ∧ n / q ≡ k.val [MOD r] := by
  simp only [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt]
  have hrefined : j.val + q * k.val < q * r := by
    nlinarith [j.isLt, k.isLt]
  rw [Nat.mod_eq_of_lt hrefined, mod_mul_decompose hq hr]
  constructor
  · intro h
    have hcoarse : n % q = j.val := by
      have hm := congrArg (fun x : ℕ ↦ x % q) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt] using hm
    refine ⟨hcoarse, ?_⟩
    rw [hcoarse] at h
    have hmul : q * ((n / q) % r) = q * k.val := Nat.add_left_cancel h
    exact Nat.mul_left_cancel hq hmul
  · rintro ⟨hj, hk⟩
    rw [hj, hk]

/-- A child of a residue class, indexed without choosing representatives
modulo the product. -/
def refinedSlice (A : Finset ℕ) (q r : ℕ) (j : Fin q) (k : Fin r) : Finset ℕ :=
  (residueSlice A q j).filter fun n ↦ n / q ≡ k.val [MOD r]

@[simp] theorem mem_refinedSlice {A : Finset ℕ} {q r : ℕ}
    {j : Fin q} {k : Fin r} {n : ℕ} :
    n ∈ refinedSlice A q r j k ↔
      n ∈ A ∧ n ≡ j.val [MOD q] ∧ n / q ≡ k.val [MOD r] := by
  rw [refinedSlice, Finset.mem_filter, mem_residueSlice]
  tauto

/-- Children partition their parent class. -/
theorem sum_card_refinedSlice {q r : ℕ} (_ : 0 < q) (hr : 0 < r)
    (A : Finset ℕ) (j : Fin q) :
    ∑ k : Fin r, (refinedSlice A q r j k).card = (residueSlice A q j).card := by
  let f : ℕ → Fin r := fun n ↦ ⟨(n / q) % r, Nat.mod_lt _ hr⟩
  have hmap : ((residueSlice A q j : Finset ℕ) : Set ℕ).MapsTo f
      (Finset.univ : Finset (Fin r)) := by
    intro n hn
    exact Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise hmap
  calc
    ∑ k : Fin r, (refinedSlice A q r j k).card =
        ∑ k : Fin r,
          ((residueSlice A q j).filter (fun n ↦ f n = k)).card := by
      congr 1
      funext k
      congr 1
      apply Finset.ext
      intro n
      simp [refinedSlice, f, Nat.ModEq, Fin.ext_iff,
        Nat.mod_eq_of_lt k.isLt]
    _ = (residueSlice A q j).card := h.symm

/-- Normalized child density. -/
def refinedDensity (A : Finset ℕ) (N q r : ℕ) (j : Fin q) (k : Fin r) : ℝ :=
  ((q * r : ℕ) : ℝ) * (refinedSlice A q r j k).card / (N : ℝ)

/-- The residue-density profile is the mean of its child profiles. -/
theorem residueDensity_refines {N q r : ℕ} (hN : 0 < N)
    (hq : 0 < q) (hr : 0 < r) (A : Finset ℕ) :
    Energy.Refines (residueDensity A N q) (refinedDensity A N q r) := by
  intro j
  have hsum : (∑ k : Fin r, ((refinedSlice A q r j k).card : ℝ)) =
      (residueSlice A q j).card := by
    exact_mod_cast sum_card_refinedSlice hq hr A j
  unfold Energy.mean residueDensity refinedDensity
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
  field_simp [hN.ne', hq.ne', hr.ne']
  push_cast
  ring

/-- A child slice is the corresponding ordinary class modulo `q*r`. -/
theorem refinedSlice_eq_residueSlice {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A : Finset ℕ) (j : Fin q) (k : Fin r) :
    refinedSlice A q r j k =
      residueSlice A (q * r) (liftResidueEquiv q r (k, j)) := by
  ext n
  rw [mem_refinedSlice, mem_residueSlice, liftResidueEquiv_val]
  constructor
  · rintro ⟨hn, hj, hk⟩
    exact ⟨hn, (modEq_refinedResidue_iff hq hr j k).2 ⟨hj, hk⟩⟩
  · rintro ⟨hn, hmod⟩
    exact ⟨hn, (modEq_refinedResidue_iff hq hr j k).1 hmod⟩

theorem refinedDensity_eq_residueDensity {N q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A : Finset ℕ) (j : Fin q) (k : Fin r) :
    refinedDensity A N q r j k =
      residueDensity A N (q * r) (liftResidueEquiv q r (k, j)) := by
  simp [refinedDensity, residueDensity, refinedSlice_eq_residueSlice hq hr]

/-- Reindexing all children identifies their second moment with the energy
of the ordinary profile modulo the product. -/
theorem refinedEnergy_eq_energy_product {N q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A : Finset ℕ) :
    Energy.refinedEnergy (refinedDensity A N q r) =
      Energy.energy (residueDensity A N (q * r)) := by
  let e : Fin q × Fin r ≃ Fin (q * r) :=
    (Equiv.prodComm (Fin q) (Fin r)).trans (liftResidueEquiv q r)
  have hsum :
      (∑ j : Fin q, ∑ k : Fin r, (refinedDensity A N q r j k) ^ 2) =
        ∑ z : Fin (q * r), (residueDensity A N (q * r) z) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv e
    intro x
    rcases x with ⟨j, k⟩
    change (refinedDensity A N q r j k) ^ 2 =
      (residueDensity A N (q * r) (e (j, k))) ^ 2
    rw [refinedDensity_eq_residueDensity hq hr]
    rfl
  unfold Energy.refinedEnergy Energy.energy Energy.mean
  rw [← Finset.sum_div, hsum]
  field_simp [hq.ne', hr.ne']
  push_cast
  ring

/-! ## Good parents and dense children -/

/-- Children whose density differs from their parent by at least `δ/4`. -/
def deviatingChildren {q r : ℕ} (coarse : Fin q → ℝ)
    (fine : Fin q → Fin r → ℝ) (δ : ℝ) (j : Fin q) : Finset (Fin r) :=
  Finset.univ.filter fun u ↦ δ / 4 ≤ |fine j u - coarse j|

@[simp] theorem mem_deviatingChildren {q r : ℕ} {coarse : Fin q → ℝ}
    {fine : Fin q → Fin r → ℝ} {δ : ℝ} {j : Fin q} {u : Fin r} :
    u ∈ deviatingChildren coarse fine δ j ↔
      δ / 4 ≤ |fine j u - coarse j| := by
  simp [deviatingChildren]

/-- Parents with at least one eighth deviating children. -/
def badParents {q r : ℕ} (coarse : Fin q → ℝ)
    (fine : Fin q → Fin r → ℝ) (δ : ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun j ↦
    (r : ℝ) / 8 ≤ ((deviatingChildren coarse fine δ j).card : ℝ)

@[simp] theorem mem_badParents {q r : ℕ} {coarse : Fin q → ℝ}
    {fine : Fin q → Fin r → ℝ} {δ : ℝ} {j : Fin q} :
    j ∈ badParents coarse fine δ ↔
      (r : ℝ) / 8 ≤ ((deviatingChildren coarse fine δ j).card : ℝ) := by
  simp [badParents]

/-- Refined classes with density at least `δ/4`. -/
def denseChildren {q r : ℕ} (fine : Fin q → Fin r → ℝ)
    (δ : ℝ) (j : Fin q) : Finset (Fin r) :=
  Finset.univ.filter fun u ↦ δ / 4 ≤ fine j u

@[simp] theorem mem_denseChildren {q r : ℕ} {fine : Fin q → Fin r → ℝ}
    {δ : ℝ} {j : Fin q} {u : Fin r} :
    u ∈ denseChildren fine δ j ↔ δ / 4 ≤ fine j u := by
  simp [denseChildren]

theorem parentVariance_ge_of_mem_badParents {q r : ℕ} (hr : 0 < r)
    {coarse : Fin q → ℝ} {fine : Fin q → Fin r → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) {j : Fin q}
    (hj : j ∈ badParents coarse fine δ) :
    δ ^ 2 / 128 ≤ Energy.parentVariance coarse fine j := by
  apply Energy.parentVariance_ge_of_many_deviations hr hδ
    (deviatingChildren coarse fine δ j)
  · exact mem_badParents.mp hj
  · intro u hu
    exact mem_deviatingChildren.mp hu

/-- A good parent of density at least `δ/2` has at least seven eighths
dense children. -/
theorem seven_eighths_denseChildren {q r : ℕ} (_ : 0 < r)
    {coarse : Fin q → ℝ} {fine : Fin q → Fin r → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) {j : Fin q}
    (hjgood : j ∉ badParents coarse fine δ)
    (hjdense : δ / 2 ≤ coarse j) :
    7 * r ≤ 8 * (denseChildren fine δ j).card := by
  let E := deviatingChildren coarse fine δ j
  let G := denseChildren fine δ j
  have hE : ((E.card : ℕ) : ℝ) < (r : ℝ) / 8 := by
    have := not_le.mp (fun h ↦ hjgood (mem_badParents.mpr h))
    simpa [E] using this
  have hcomp : (Finset.univ \ G).card ≤ E.card := by
    apply Finset.card_le_card
    intro u hu
    have hu' := Finset.mem_sdiff.mp hu
    have hufine : fine j u < δ / 4 := by
      exact lt_of_not_ge (fun h ↦ hu'.2 (by simpa [G] using h))
    have hdev : δ / 4 ≤ |fine j u - coarse j| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    simpa [E] using hdev
  have hEnat : 8 * E.card < r := by
    exact_mod_cast (show (8 : ℝ) * E.card < r by nlinarith)
  have hGle : G.card ≤ r := by
    simpa [G] using Finset.card_le_card (Finset.subset_univ G)
  have hcompcard : (Finset.univ \ G).card = r - G.card := by
    simp [Finset.card_sdiff]
  rw [hcompcard] at hcomp
  simpa [G] using (show 7 * r ≤ 8 * G.card by omega)

/-! ## Root multiplicities force many short shifted square pairs -/

def childIndex (q r : ℕ) (hr : 0 < r) (n : ℕ) : Fin r :=
  ⟨(n / q) % r, Nat.mod_lt _ hr⟩

def selectedSlice (A : Finset ℕ) (q r : ℕ) (hr : 0 < r)
    (a : Fin q) (G : Finset (Fin r)) : Finset ℕ :=
  (residueSlice A q a).filter fun n ↦ childIndex q r hr n ∈ G

theorem sum_selectedSlice_eq_sum_refinedSlice
    {M : Type*} [AddCommMonoid M] (A : Finset ℕ) (q : ℕ)
    {r : ℕ} (hr : 0 < r) (a : Fin q) (G : Finset (Fin r)) (f : ℕ → M) :
    ∑ x ∈ selectedSlice A q r hr a G, f x =
      ∑ u ∈ G, ∑ x ∈ refinedSlice A q r a u, f x := by
  let S := selectedSlice A q r hr a G
  let idx := childIndex q r hr
  have houter :
      (∑ u ∈ G, ∑ x ∈ S.filter fun x ↦ idx x = u, f x) =
        ∑ u : Fin r, ∑ x ∈ S.filter fun x ↦ idx x = u, f x := by
    apply Finset.sum_subset (Finset.subset_univ G)
    intro u hu hnot
    have hempty : S.filter (fun x ↦ idx x = u) = ∅ := by
      ext x
      simp only [S, selectedSlice, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, hxG⟩, hxu⟩
        exact (hnot (hxu ▸ hxG)).elim
      · intro hx
        simp at hx
    simp [hempty]
  calc
    ∑ x ∈ selectedSlice A q r hr a G, f x =
        ∑ u : Fin r, ∑ x ∈ S.filter fun x ↦ idx x = u, f x := by
      symm
      exact Finset.sum_fiberwise S idx f
    _ = ∑ u ∈ G, ∑ x ∈ S.filter fun x ↦ idx x = u, f x := houter.symm
    _ = ∑ u ∈ G, ∑ x ∈ refinedSlice A q r a u, f x := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext x
      simp only [S, selectedSlice, refinedSlice, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, hxG⟩, hxu⟩
        refine ⟨hx, ?_⟩
        have := congrArg Fin.val hxu
        simpa [idx, childIndex, Nat.ModEq, Nat.mod_eq_of_lt u.isLt] using this
      · rintro ⟨hx, hxu⟩
        have hxu' : childIndex q r hr x = u := by
          apply Fin.ext
          simpa [childIndex, Nat.ModEq, Nat.mod_eq_of_lt u.isLt] using hxu
        exact ⟨⟨hx, hxu'.symm ▸ hu⟩, hxu'⟩

theorem totalShiftedSquarePairCount_eq_sum_pair_indices
    (A : Finset ℕ) (Q J : ℕ) :
    totalShiftedSquarePairCount A Q J =
      ∑ p ∈ A.product A, (shiftedSquareIndices p.1 p.2 Q J).card := by
  calc
    totalShiftedSquarePairCount A Q J =
        ∑ j ∈ Finset.range (J + 1), ∑ p ∈ A.product A,
          if IsSquare (p.1 + p.2 + j * Q) then 1 else 0 := by
      unfold totalShiftedSquarePairCount shiftedSquarePairCount
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.card_filter]
    _ = ∑ p ∈ A.product A, ∑ j ∈ Finset.range (J + 1),
          if IsSquare (p.1 + p.2 + j * Q) then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ p ∈ A.product A, (shiftedSquareIndices p.1 p.2 Q J).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [shiftedSquareIndices, Finset.card_filter]

def carryIndex (q r : ℕ) (hr : 0 < r) (a b : ℕ) : Fin r :=
  ⟨residueCarry q a b % r, Nat.mod_lt _ hr⟩

def sumIndex (r : ℕ) (hr : 0 < r) (k u v : Fin r) : Fin r :=
  ⟨(u.val + v.val + k.val) % r, Nat.mod_lt _ hr⟩

theorem sumIndex_cyclicPartner {r : ℕ} (hr : 0 < r)
    (k w u : Fin r) :
    sumIndex r hr k u (cyclicPartner hr k w u) = w := by
  let : NeZero r := ⟨hr.ne'⟩
  have hsum (v : Fin r) : sumIndex r hr k u v = u + v + k := by
    apply Fin.ext
    simp [sumIndex, Fin.add_def, Nat.add_mod,
      Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt,
      Nat.mod_eq_of_lt k.isLt]
  rw [hsum, cyclicPartner]
  abel

theorem liftedRootMultiplicity_le_pair_shiftCount
    {A : Finset ℕ} {N q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hA : A ⊆ Finset.Icc 1 N) (a b : Fin q) (hc : c = (a.val + b.val) % q)
    (u v : Fin r) {x y : ℕ}
    (hx : x ∈ refinedSlice A q r a u) (hy : y ∈ refinedSlice A q r b v) :
    liftedRootMultiplicity q r c hq hr
        (sumIndex r hr (carryIndex q r hr a.val b.val) u v) ≤
      (shiftedSquareIndices x y (q * r) (squareShiftCutoff N (q * r))).card := by
  have hx' := mem_refinedSlice.mp hx
  have hy' := mem_refinedSlice.mp hy
  have hxN := (Finset.mem_Icc.mp (hA hx'.1)).2
  have hyN := (Finset.mem_Icc.mp (hA hy'.1)).2
  have hxmod : x % q = a.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt] using hx'.2.1
  have hymod : y % q = b.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt b.isLt] using hy'.2.1
  have hxchild : (x / q) % r = u.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt u.isLt] using hx'.2.2
  have hychild : (y / q) % r = v.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt v.isLt] using hy'.2.2
  have hxyres : (x + y) % (q * r) =
      c + q * (sumIndex r hr (carryIndex q r hr a.val b.val) u v).val := by
    rw [Nat.add_mod, mod_mul_decompose (n := x) hq hr,
      mod_mul_decompose (n := y) hq hr,
      hxmod, hymod, hxchild, hychild]
    rw [refinedResidue_add_mod hq hr]
    subst c
    congr 2
    dsimp only [sumIndex, carryIndex]
    rw [Nat.add_mod (u.val + v.val) (residueCarry q a.val b.val) r,
      Nat.add_mod (u.val + v.val) (residueCarry q a.val b.val % r) r,
      Nat.mod_mod]
  have hclt : c < q := hc.trans_lt (Nat.mod_lt _ hq)
  rw [liftedRootMultiplicity_eq_rootMultiplicity hq hr hclt]
  have hsmall : c + q * (sumIndex r hr
      (carryIndex q r hr a.val b.val) u v).val < q * r := by
    nlinarith [(sumIndex r hr (carryIndex q r hr a.val b.val) u v).isLt]
  exact rootMultiplicity_le_card_shiftedSquareIndices_cutoff
    (Nat.mul_pos hq hr) hxN hyN (by simpa [Nat.mod_eq_of_lt hsmall] using hxyres)

theorem sum_selectedPair_shiftCount_le_total
    {A : Finset ℕ} {q r : ℕ} (hr : 0 < r)
    (a b : Fin q) (G₁ G₂ : Finset (Fin r)) (J : ℕ) :
    (∑ p ∈ (selectedSlice A q r hr a G₁).product
        (selectedSlice A q r hr b G₂),
      (shiftedSquareIndices p.1 p.2 (q * r) J).card) ≤
      totalShiftedSquarePairCount A (q * r) J := by
  rw [totalShiftedSquarePairCount_eq_sum_pair_indices]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    apply Finset.mem_product.mpr
    exact ⟨(Finset.mem_filter.mp hp'.1).1 |> Finset.mem_filter.mp |>.1,
      (Finset.mem_filter.mp hp'.2).1 |> Finset.mem_filter.mp |>.1⟩
  · intros
    exact Nat.zero_le _

theorem sum_selectedPair_eq_sum_refined
    {M : Type*} [AddCommMonoid M] (A : Finset ℕ) (q : ℕ)
    {r : ℕ} (hr : 0 < r) (a b : Fin q) (G₁ G₂ : Finset (Fin r))
    (F : ℕ → ℕ → M) :
    ∑ p ∈ (selectedSlice A q r hr a G₁).product
        (selectedSlice A q r hr b G₂), F p.1 p.2 =
      ∑ u ∈ G₁, ∑ x ∈ refinedSlice A q r a u,
        ∑ v ∈ G₂, ∑ y ∈ refinedSlice A q r b v, F x y := by
  let S₁ := selectedSlice A q r hr a G₁
  let S₂ := selectedSlice A q r hr b G₂
  have hprod :
      (∑ p ∈ S₁.product S₂, F p.1 p.2) =
        ∑ x ∈ S₁, ∑ y ∈ S₂, F x y := by
    exact Finset.sum_product S₁ S₂ (fun p ↦ F p.1 p.2)
  change (∑ p ∈ S₁.product S₂, F p.1 p.2) = _
  rw [hprod]
  dsimp only [S₁, S₂]
  rw [sum_selectedSlice_eq_sum_refinedSlice A q hr a G₁
    (fun x ↦ ∑ y ∈ selectedSlice A q r hr b G₂, F x y)]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro x hx
  exact sum_selectedSlice_eq_sum_refinedSlice A q hr b G₂ (F x)

theorem sum_liftedRoot_le_total
    {A : Finset ℕ} {N q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hA : A ⊆ Finset.Icc 1 N) (a b : Fin q) (hc : c = (a.val + b.val) % q)
    (G₁ G₂ : Finset (Fin r)) :
    (∑ u ∈ G₁, ∑ _ ∈ refinedSlice A q r a u,
      ∑ v ∈ G₂, ∑ _ ∈ refinedSlice A q r b v,
        liftedRootMultiplicity q r c hq hr
          (sumIndex r hr (carryIndex q r hr a.val b.val) u v)) ≤
      totalShiftedSquarePairCount A (q * r) (squareShiftCutoff N (q * r)) := by
  let J := squareShiftCutoff N (q * r)
  calc
    (∑ u ∈ G₁, ∑ x ∈ refinedSlice A q r a u,
      ∑ v ∈ G₂, ∑ y ∈ refinedSlice A q r b v,
        liftedRootMultiplicity q r c hq hr
          (sumIndex r hr (carryIndex q r hr a.val b.val) u v)) ≤
        ∑ u ∈ G₁, ∑ x ∈ refinedSlice A q r a u,
          ∑ v ∈ G₂, ∑ y ∈ refinedSlice A q r b v,
            (shiftedSquareIndices x y (q * r) J).card := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro y hy
      exact liftedRootMultiplicity_le_pair_shiftCount hq hr hA a b hc u v hx hy
    _ = ∑ p ∈ (selectedSlice A q r hr a G₁).product
          (selectedSlice A q r hr b G₂),
          (shiftedSquareIndices p.1 p.2 (q * r) J).card := by
      symm
      exact sum_selectedPair_eq_sum_refined A q hr a b G₁ G₂
        (fun x y ↦ (shiftedSquareIndices x y (q * r) J).card)
    _ ≤ totalShiftedSquarePairCount A (q * r) J :=
      sum_selectedPair_shiftCount_le_total hr a b G₁ G₂ J

def pairRootCount
    (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r) : ℕ :=
  ∑ u ∈ G₁, ∑ v ∈ G₂,
    liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v)

theorem cyclicPartner_sumIndex {r : ℕ} (hr : 0 < r)
    (κ u v : Fin r) : cyclicPartner hr κ (sumIndex r hr κ u v) u = v := by
  let : NeZero r := ⟨hr.ne'⟩
  have h : u + v + κ = sumIndex r hr κ u v := by
    apply Fin.ext
    simp [sumIndex, Fin.add_def, Nat.add_comm]
  have h' : cyclicPartner hr κ (u + v + κ) u = v := by
    simp only [cyclicPartner]
    abel
  rw [← h]
  exact h'

def pairFiber {r : ℕ} (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ w : Fin r) : Finset (Fin r × Fin r) :=
  (G₁.product G₂).filter fun p ↦ sumIndex r hr κ p.1 p.2 = w

theorem card_pairFiber {r : ℕ} (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ w : Fin r) :
    (pairFiber hr G₁ G₂ κ w).card =
      (compatibleIndices hr G₁ G₂ κ w).card := by
  symm
  apply Finset.card_bij (fun u _ ↦ (u, cyclicPartner hr κ w u))
  · intro u hu
    rw [pairFiber, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ?_, sumIndex_cyclicPartner hr κ w u⟩
    exact Finset.mem_filter.mp hu
  · intro u₁ hu₁ u₂ hu₂ h
    exact congrArg Prod.fst h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine ⟨p.1, ?_, ?_⟩
    · rw [compatibleIndices, Finset.mem_filter]
      refine ⟨(Finset.mem_product.mp hp'.1).1, ?_⟩
      have hcyc : cyclicPartner hr κ w p.1 = p.2 :=
        (congrArg (fun z ↦ cyclicPartner hr κ z p.1) hp'.2).symm.trans
          (cyclicPartner_sumIndex hr κ p.1 p.2)
      rw [hcyc]
      exact (Finset.mem_product.mp hp'.1).2
    · apply Prod.ext
      · rfl
      · exact (congrArg (fun z ↦ cyclicPartner hr κ z p.1) hp'.2).symm.trans
          (cyclicPartner_sumIndex hr κ p.1 p.2)

theorem pairRootCount_eq_weightedCompatibleRootCount
    {q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r) :
    pairRootCount q r c hq hr G₁ G₂ κ =
      weightedCompatibleRootCount q r c hq hr G₁ G₂ κ := by
  calc
    pairRootCount q r c hq hr G₁ G₂ κ =
        ∑ p ∈ G₁.product G₂,
          liftedRootMultiplicity q r c hq hr (sumIndex r hr κ p.1 p.2) := by
      rw [pairRootCount]
      symm
      exact Finset.sum_product G₁ G₂
        (fun p ↦ liftedRootMultiplicity q r c hq hr
          (sumIndex r hr κ p.1 p.2))
    _ = ∑ w : Fin r, ∑ p ∈ pairFiber hr G₁ G₂ κ w,
          liftedRootMultiplicity q r c hq hr (sumIndex r hr κ p.1 p.2) := by
      symm
      exact Finset.sum_fiberwise (G₁.product G₂)
        (fun p ↦ sumIndex r hr κ p.1 p.2)
        (fun p ↦ liftedRootMultiplicity q r c hq hr
          (sumIndex r hr κ p.1 p.2))
    _ = ∑ w : Fin r,
          (pairFiber hr G₁ G₂ κ w).card * liftedRootMultiplicity q r c hq hr w := by
      apply Finset.sum_congr rfl
      intro w hw
      calc
        (∑ p ∈ pairFiber hr G₁ G₂ κ w,
            liftedRootMultiplicity q r c hq hr (sumIndex r hr κ p.1 p.2)) =
            ∑ _p ∈ pairFiber hr G₁ G₂ κ w,
              liftedRootMultiplicity q r c hq hr w := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = (pairFiber hr G₁ G₂ κ w).card *
              liftedRootMultiplicity q r c hq hr w := by simp
    _ = weightedCompatibleRootCount q r c hq hr G₁ G₂ κ := by
      rw [weightedCompatibleRootCount]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_pairFiber]

def classWeightedRootCount
    (A : Finset ℕ) (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (a b : Fin q) (G₁ G₂ : Finset (Fin r)) (κ : Fin r) : ℕ :=
  ∑ u ∈ G₁, ∑ v ∈ G₂,
    (refinedSlice A q r a u).card * (refinedSlice A q r b v).card *
      liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v)

theorem sum_liftedRoot_eq_classWeightedRootCount
    {A : Finset ℕ} {q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (a b : Fin q) (G₁ G₂ : Finset (Fin r)) (κ : Fin r) :
    (∑ u ∈ G₁, ∑ _ ∈ refinedSlice A q r a u,
      ∑ v ∈ G₂, ∑ _ ∈ refinedSlice A q r b v,
        liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v)) =
      classWeightedRootCount A q r c hq hr a b G₁ G₂ κ := by
  rw [classWeightedRootCount]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_const, nsmul_eq_mul]
  ac_rfl

theorem classWeightedRootCount_le_total
    {A : Finset ℕ} {N q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hA : A ⊆ Finset.Icc 1 N) (a b : Fin q) (hc : c = (a.val + b.val) % q)
    (G₁ G₂ : Finset (Fin r)) :
    classWeightedRootCount A q r c hq hr a b G₁ G₂
        (carryIndex q r hr a.val b.val) ≤
      totalShiftedSquarePairCount A (q * r) (squareShiftCutoff N (q * r)) := by
  rw [← sum_liftedRoot_eq_classWeightedRootCount hq hr a b G₁ G₂]
  exact sum_liftedRoot_le_total hq hr hA a b hc G₁ G₂

theorem denseChild_card_bound
    {A : Finset ℕ} {N q r : ℕ} (hN : 0 < N) {a : Fin q} {δ : ℝ}
    {u : Fin r} (hu : u ∈ denseChildren (refinedDensity A N q r) δ a) :
    δ * (N : ℝ) ≤
      4 * ((q * r : ℕ) : ℝ) * ((refinedSlice A q r a u).card : ℝ) := by
  have hu' : δ / 4 ≤ refinedDensity A N q r a u := mem_denseChildren.mp hu
  unfold refinedDensity at hu'
  have hu'' : (δ / 4) * (N : ℝ) ≤
      ((q * r : ℕ) : ℝ) * ((refinedSlice A q r a u).card : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hu'
  nlinarith

def realPairRootCount
    (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r) : ℝ :=
  ∑ u ∈ G₁, ∑ v ∈ G₂,
    (liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v) : ℝ)

def realClassWeightedRootCount
    (A : Finset ℕ) (q r c : ℕ) (hq : 0 < q) (hr : 0 < r)
    (a b : Fin q) (G₁ G₂ : Finset (Fin r)) (κ : Fin r) : ℝ :=
  ∑ u ∈ G₁, ∑ v ∈ G₂,
    ((refinedSlice A q r a u).card : ℝ) * ((refinedSlice A q r b v).card : ℝ) *
      (liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v) : ℝ)

theorem realPairRootCount_eq_cast
    {q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (G₁ G₂ : Finset (Fin r)) (κ : Fin r) :
    realPairRootCount q r c hq hr G₁ G₂ κ =
      (pairRootCount q r c hq hr G₁ G₂ κ : ℝ) := by
  unfold realPairRootCount pairRootCount
  push_cast
  rfl

theorem realClassWeightedRootCount_eq_cast
    {A : Finset ℕ} {q r c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (a b : Fin q) (G₁ G₂ : Finset (Fin r)) (κ : Fin r) :
    realClassWeightedRootCount A q r c hq hr a b G₁ G₂ κ =
      (classWeightedRootCount A q r c hq hr a b G₁ G₂ κ : ℝ) := by
  unfold realClassWeightedRootCount classWeightedRootCount
  push_cast
  rfl

theorem dense_pairRootCount_le_classWeighted
    {A : Finset ℕ} {N q r c : ℕ} (hN : 0 < N) (hq : 0 < q) (hr : 0 < r)
    (a b : Fin q) (δ : ℝ) (hδ : 0 ≤ δ) :
    let G₁ := denseChildren (refinedDensity A N q r) δ a
    let G₂ := denseChildren (refinedDensity A N q r) δ b
    (δ * (N : ℝ)) ^ 2 *
        realPairRootCount q r c hq hr G₁ G₂
          (carryIndex q r hr a.val b.val) ≤
      16 * ((q * r : ℕ) : ℝ) ^ 2 *
        realClassWeightedRootCount A q r c hq hr a b G₁ G₂
          (carryIndex q r hr a.val b.val) := by
  dsimp only
  let G₁ := denseChildren (refinedDensity A N q r) δ a
  let G₂ := denseChildren (refinedDensity A N q r) δ b
  let κ := carryIndex q r hr a.val b.val
  have hD : 0 ≤ δ * (N : ℝ) := mul_nonneg hδ (by positivity)
  calc
    (δ * (N : ℝ)) ^ 2 * realPairRootCount q r c hq hr G₁ G₂ κ =
        ∑ u ∈ G₁, ∑ v ∈ G₂,
          (δ * (N : ℝ)) ^ 2 *
            (liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v) : ℝ) := by
      unfold realPairRootCount
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
    _ ≤ ∑ u ∈ G₁, ∑ v ∈ G₂,
          16 * ((q * r : ℕ) : ℝ) ^ 2 *
            (((refinedSlice A q r a u).card : ℝ) *
              ((refinedSlice A q r b v).card : ℝ) *
              (liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v) : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      have hu' := denseChild_card_bound hN (u := u) (a := a) (A := A)
        (q := q) (r := r) (N := N) (by simpa [G₁] using hu)
      have hv' := denseChild_card_bound hN (u := v) (a := b) (A := A)
        (q := q) (r := r) (N := N) (by simpa [G₂] using hv)
      have hprod := mul_le_mul hu' hv' hD (by positivity :
        0 ≤ 4 * ((q * r : ℕ) : ℝ) * ((refinedSlice A q r a u).card : ℝ))
      have hroot : 0 ≤
          (liftedRootMultiplicity q r c hq hr (sumIndex r hr κ u v) : ℝ) := by
        positivity
      have := mul_le_mul_of_nonneg_right hprod hroot
      nlinarith
    _ = 16 * ((q * r : ℕ) : ℝ) ^ 2 *
        realClassWeightedRootCount A q r c hq hr a b G₁ G₂ κ := by
      unfold realClassWeightedRootCount
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]

theorem global_dense_pair_lower_real
    {A : Finset ℕ} {N q r c : ℕ} (hN : 0 < N) (hq : 0 < q) (hr : 0 < r)
    (hA : A ⊆ Finset.Icc 1 N) (a b : Fin q)
    (hc : c = (a.val + b.val) % q) (hsq : IsSquare (c : ZMod q))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcard₁ : 7 * r ≤
      8 * (denseChildren (refinedDensity A N q r) δ a).card)
    (hcard₂ : 7 * r ≤
      8 * (denseChildren (refinedDensity A N q r) δ b).card) :
    3 * (δ * (N : ℝ)) ^ 2 ≤
      64 * (q : ℝ) ^ 2 *
        (totalShiftedSquarePairCount A (q * r)
          (squareShiftCutoff N (q * r)) : ℝ) := by
  let G₁ := denseChildren (refinedDensity A N q r) δ a
  let G₂ := denseChildren (refinedDensity A N q r) δ b
  let κ := carryIndex q r hr a.val b.val
  let RP := realPairRootCount q r c hq hr G₁ G₂ κ
  let RC := realClassWeightedRootCount A q r c hq hr a b G₁ G₂ κ
  let T := (totalShiftedSquarePairCount A (q * r)
    (squareShiftCutoff N (q * r)) : ℝ)
  have hroot : 1 ≤ rootMultiplicity q c :=
    rootMultiplicity_pos_of_isSquare_zmod hq hsq
  have hweighted := three_mul_mul_le_four_mul_weightedCompatibleRootCount
    (c := c) hq hr G₁ G₂ κ hcard₁ hcard₂
  have hpairNat : 3 * r * r ≤ 4 * pairRootCount q r c hq hr G₁ G₂ κ := by
    calc
      3 * r * r ≤ (3 * r) * (r * rootMultiplicity q c) := by
        apply Nat.mul_le_mul_left (3 * r)
        simpa using Nat.mul_le_mul_left r hroot
      _ ≤ 4 * weightedCompatibleRootCount q r c hq hr G₁ G₂ κ := hweighted
      _ = 4 * pairRootCount q r c hq hr G₁ G₂ κ := by
        rw [pairRootCount_eq_weightedCompatibleRootCount]
  have hpair : 3 * (r : ℝ) ^ 2 ≤ 4 * RP := by
    have hcast : ((3 * r * r : ℕ) : ℝ) ≤
        ((4 * pairRootCount q r c hq hr G₁ G₂ κ : ℕ) : ℝ) := by
      exact_mod_cast hpairNat
    change 3 * (r : ℝ) ^ 2 ≤
      4 * realPairRootCount q r c hq hr G₁ G₂ κ
    rw [realPairRootCount_eq_cast]
    push_cast at hcast
    nlinarith
  have hclass : (δ * (N : ℝ)) ^ 2 * RP ≤
      16 * ((q * r : ℕ) : ℝ) ^ 2 * RC := by
    exact dense_pairRootCount_le_classWeighted hN hq hr a b δ hδ
  have hRC : RC ≤ T := by
    change realClassWeightedRootCount A q r c hq hr a b G₁ G₂ κ ≤
      (totalShiftedSquarePairCount A (q * r) (squareShiftCutoff N (q * r)) : ℝ)
    rw [realClassWeightedRootCount_eq_cast]
    exact_mod_cast classWeightedRootCount_le_total hq hr hA a b hc G₁ G₂
  have hDsq : 0 ≤ (δ * (N : ℝ)) ^ 2 := sq_nonneg _
  have hlarge : 3 * (r : ℝ) ^ 2 * (δ * (N : ℝ)) ^ 2 ≤
      64 * ((q * r : ℕ) : ℝ) ^ 2 * T := by
    calc
      3 * (r : ℝ) ^ 2 * (δ * (N : ℝ)) ^ 2 =
          (δ * (N : ℝ)) ^ 2 * (3 * (r : ℝ) ^ 2) := by ring
      _ ≤ (δ * (N : ℝ)) ^ 2 * (4 * RP) :=
        mul_le_mul_of_nonneg_left hpair hDsq
      _ = 4 * ((δ * (N : ℝ)) ^ 2 * RP) := by ring
      _ ≤ 4 * (16 * ((q * r : ℕ) : ℝ) ^ 2 * RC) :=
        mul_le_mul_of_nonneg_left hclass (by norm_num)
      _ ≤ 4 * (16 * ((q * r : ℕ) : ℝ) ^ 2 * T) := by gcongr
      _ = 64 * ((q * r : ℕ) : ℝ) ^ 2 * T := by ring
  have hr2 : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hr)
  apply le_of_mul_le_mul_left (a := (r : ℝ) ^ 2) _ hr2
  calc
    (r : ℝ) ^ 2 * (3 * (δ * (N : ℝ)) ^ 2) =
        3 * (r : ℝ) ^ 2 * (δ * (N : ℝ)) ^ 2 := by ring
    _ ≤ 64 * ((q * r : ℕ) : ℝ) ^ 2 * T := hlarge
    _ = (r : ℝ) ^ 2 *
        (64 * (q : ℝ) ^ 2 *
          (totalShiftedSquarePairCount A (q * r)
            (squareShiftCutoff N (q * r)) : ℝ)) := by
      dsimp only [T]
      push_cast
      ring

/-! ## The LOS extraction step -/

/-- The sharp modular theorem converts a support of density greater than
`11/32` into a pair whose sum is a square.  This adapter is stated with the
LOS theorem as an argument so the finite combinatorial assembly remains
separately reusable. -/
theorem exists_square_pair_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m)
    {q : ℕ} (hq : 0 < q) (D : Finset (Fin q))
    (hD : (11 : ℝ) / 32 < (D.card : ℝ) / q) :
    ∃ a ∈ D, ∃ b ∈ D,
      IsSquare ((a.val : ZMod q) + (b.val : ZMod q)) := by
  let : NeZero q := ⟨hq.ne'⟩
  let f : Fin q → ZMod q := fun a ↦ (a.val : ZMod q)
  let B : Finset (ZMod q) := D.image f
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hval := congrArg ZMod.val hab
    simpa [f, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hval
  have hcard : B.card = D.card := by
    dsimp only [B]
    rw [Finset.card_image_iff.mpr hf.injOn]
  by_contra hnone
  push Not at hnone
  have hB : ∀ x ∈ B, ∀ y ∈ B, ¬ IsSquare (x + y) := by
    intro x hx y hy hsq
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact hnone a ha b hb hsq
  have hupper := hLOS q hq (B := B) hB
  rw [hcard] at hupper
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlowerR : (11 : ℝ) * q < 32 * D.card := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 32) hqR] at hD
    nlinarith
  have hlower : 11 * q < 32 * D.card := by exact_mod_cast hlowerR
  omega

/-! ## A short shifting range -/

theorem eventually_squareShiftCutoff_add_one_le (Q : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (squareShiftCutoff N Q + 1 : ℕ) ≤
        (15 : ℝ) * Real.sqrt (N : ℝ) := by
  filter_upwards [eventually_ge_atTop (max (Q ^ 2) 1)] with N hN
  have hQsq : Q * Q ≤ N := by
    have := (le_max_left (Q ^ 2) 1).trans hN
    simpa [pow_two] using this
  have hN1 : 1 ≤ N := (le_max_right (Q ^ 2) 1).trans hN
  have hQsqrtNat : Q ≤ Nat.sqrt N := Nat.le_sqrt.mpr hQsq
  have honeSqrtNat : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa using hN1)
  have hsqrtNat : (Nat.sqrt (2 * N) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    calc
      (Nat.sqrt (2 * N) : ℝ) ≤ Real.sqrt ((2 * N : ℕ) : ℝ) :=
        Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt (2 : ℝ) * Real.sqrt (N : ℝ) := by
        push_cast
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * Real.sqrt (N : ℝ) := by
        gcongr
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_nonneg (2 : ℝ)]
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc
      (Q : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hQsqrtNat
      _ ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have honeSqrt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc
      (1 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast honeSqrtNat
      _ ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  norm_num [squareShiftCutoff]
  nlinarith

/-! ## Energy along the modulus tower -/

def klsEnergy (K k : ℕ) (A : Finset ℕ) (N i : ℕ) : ℝ :=
  Energy.energy (residueDensity A N (klsModulus K k i))

theorem klsEnergy_step (K k : ℕ) (A : Finset ℕ) {N i : ℕ}
    (hN : 0 < N) :
    klsEnergy K k A N (i + 1) - klsEnergy K k A N i =
      Energy.mean (fun j ↦ Energy.parentVariance
        (residueDensity A N (klsModulus K k i))
        (refinedDensity A N (klsModulus K k i)
          (Nat.lcmUpto (klsThreshold K k (klsModulus K k i)))) j) := by
  let q := klsModulus K k i
  let r := Nat.lcmUpto (klsThreshold K k q)
  have hq : 0 < q := klsModulus_pos K k i
  have hr : 0 < r := Nat.lcmUpto_pos _
  have href : Energy.Refines (residueDensity A N q) (refinedDensity A N q r) :=
    residueDensity_refines hN hq hr A
  have hvar := Energy.refinedEnergy_sub_energy_eq_mean_variance hq hr href
  have hprod := refinedEnergy_eq_energy_product hq hr A (N := N)
  change Energy.energy (residueDensity A N (q * r)) -
      Energy.energy (residueDensity A N q) = _
  rw [← hprod, hvar]

/-- Every tower profile is a genuine density after padding by the final
modulus. -/
theorem klsResidueDensity_isDensity (K k L : ℕ) {N : ℕ} (hN : 0 < N)
    (hfinal : klsModulus K k L ∣ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) {i : ℕ} (hi : i ≤ L) :
    Energy.IsDensity (residueDensity A N (klsModulus K k i)) := by
  have hqi : 0 < klsModulus K k i := klsModulus_pos K k i
  have hdiv : klsModulus K k i ∣ N :=
    (klsModulus_dvd_of_le K k hi).trans hfinal
  exact residueDensity_isDensity hN hqi hdiv hA

theorem exists_kls_small_increment
    (K k : ℕ) (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfinal : klsModulus K k (klsLevelCount k) ∣ N) :
    ∃ i < klsLevelCount k,
      klsEnergy K k A N (i + 1) - klsEnergy K k A N i ≤
        (1 : ℝ) / (4 * klsLevelCount k) := by
  let L := klsLevelCount k
  let x₀ := residueDensity A N (klsModulus K k 0)
  let xL := residueDensity A N (klsModulus K k L)
  have hL : 0 < L := by dsimp [L, klsLevelCount]; positivity
  have hx₀ : Energy.IsDensity x₀ := by
    exact klsResidueDensity_isDensity K k L hN hfinal hA (i := 0) (by omega)
  have hxL : Energy.IsDensity xL := by
    exact klsResidueDensity_isDensity K k L hN hfinal hA (i := L) le_rfl
  let ρ := (A.card : ℝ) / (N : ℝ)
  have hmean₀ : Energy.mean x₀ = ρ := by
    exact mean_residueDensity hN (klsModulus_pos K k 0) A
  have hmeanL : Energy.mean xL = ρ := by
    exact mean_residueDensity hN (klsModulus_pos K k L) A
  have hρnonneg : 0 ≤ ρ := by
    rw [← hmean₀]
    exact Energy.mean_nonneg (klsModulus_pos K k 0) fun j ↦ (hx₀ j).1
  have hρle : ρ ≤ 1 := by
    rw [← hmean₀]
    calc
      Energy.mean x₀ ≤ Energy.mean (fun _ : Fin (klsModulus K k 0) ↦ (1 : ℝ)) :=
        Energy.mean_le_mean (klsModulus_pos K k 0) fun j ↦ (hx₀ j).2
      _ = 1 := Energy.mean_const (klsModulus_pos K k 0) 1
  have hspan : klsEnergy K k A N L - klsEnergy K k A N 0 ≤ (1 : ℝ) / 4 := by
    have hupper := (Energy.energy_bounds (klsModulus_pos K k L) hxL).2
    have hlower := (Energy.energy_bounds (klsModulus_pos K k 0) hx₀).1
    change Energy.energy xL - Energy.energy x₀ ≤ (1 : ℝ) / 4
    rw [hmeanL] at hupper
    rw [hmean₀] at hlower
    nlinarith [sq_nonneg (ρ - (1 : ℝ) / 2)]
  simpa only [L] using exists_small_increment L hL (klsEnergy K k A N) hspan

theorem kls_small_increment_lt {k : ℕ} (hk : 0 < k) :
    (1 : ℝ) / (4 * klsLevelCount k) <
      ((1 : ℝ) / k) ^ 3 / 8192 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp only [klsLevelCount]
  push_cast
  rw [div_pow]
  field_simp
  nlinarith

/-- The complete finite KLS extraction: at one level of the tower, the
energy increment is small; LOS supplies two dense good parents; root
multiplicity then gives the quantitative shifted-pair lower bound. -/
theorem exists_level_totalShifted_lower_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m)
    (K k : ℕ) (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfinal : klsModulus K k (klsLevelCount k) ∣ N)
    (hmass : (11 : ℝ) / 32 + (1 : ℝ) / k ≤
      (A.card : ℝ) / (N : ℝ)) :
    ∃ i < klsLevelCount k,
      let q := klsModulus K k i
      let r := Nat.lcmUpto (klsThreshold K k q)
      3 * (((1 : ℝ) / k) * (N : ℝ)) ^ 2 ≤
        64 * (q : ℝ) ^ 2 *
          (totalShiftedSquarePairCount A (q * r)
            (squareShiftCutoff N (q * r)) : ℝ) := by
  obtain ⟨i, hi, hinc⟩ := exists_kls_small_increment K k hk hN hA hfinal
  let q := klsModulus K k i
  let r := Nat.lcmUpto (klsThreshold K k q)
  let δ : ℝ := (1 : ℝ) / k
  let coarse := residueDensity A N q
  let fine := refinedDensity A N q r
  let B := badParents coarse fine δ
  let D := Energy.denseGoodSupport B δ coarse
  have hq : 0 < q := klsModulus_pos K k i
  have hr : 0 < r := Nat.lcmUpto_pos _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_one (by positivity)).2 this
  have hcoarse : Energy.IsDensity coarse := by
    exact klsResidueDensity_isDensity K k (klsLevelCount k) hN hfinal hA
      (i := i) hi.le
  have hglobal : Energy.mean (fun j ↦ Energy.parentVariance coarse fine j) ≤
      (1 : ℝ) / (4 * klsLevelCount k) := by
    rw [← klsEnergy_step K k A hN]
    exact hinc
  have hBvar : ∀ j ∈ B, δ ^ 2 / 128 ≤
      Energy.parentVariance coarse fine j := by
    intro j hj
    exact parentVariance_ge_of_mem_badParents hr hδ.le hj
  have hBcard : (B.card : ℝ) < δ * q / 2 := by
    apply Energy.badParents_card_lt_half hq
      (fun j ↦ Energy.parentVariance coarse fine j) B hδ
    · intro j
      exact Energy.parentVariance_nonneg hr coarse fine j
    · exact hBvar
    · exact hglobal
    · exact kls_small_increment_lt hk
  have hmean : (11 : ℝ) / 32 + δ ≤ Energy.mean coarse := by
    rw [mean_residueDensity hN hq A]
    exact hmass
  have hD : (11 : ℝ) / 32 < (D.card : ℝ) / q := by
    exact Energy.eleven_thirtytwo_lt_denseGoodSupport hq hcoarse B
      hδ hδ1 hmean hBcard
  obtain ⟨a, haD, b, hbD, habsq⟩ := exists_square_pair_of_los hLOS hq D hD
  let c := (a.val + b.val) % q
  have hcsq : IsSquare (c : ZMod q) := by
    simpa [c, Nat.cast_add] using habsq
  have haGood : a ∉ B ∧ δ / 2 ≤ coarse a := by
    simpa [D, Energy.denseGoodSupport] using haD
  have hbGood : b ∉ B ∧ δ / 2 ≤ coarse b := by
    simpa [D, Energy.denseGoodSupport] using hbD
  have haChildren : 7 * r ≤ 8 * (denseChildren fine δ a).card :=
    seven_eighths_denseChildren hr hδ.le haGood.1 haGood.2
  have hbChildren : 7 * r ≤ 8 * (denseChildren fine δ b).card :=
    seven_eighths_denseChildren hr hδ.le hbGood.1 hbGood.2
  refine ⟨i, hi, ?_⟩
  dsimp only
  exact global_dense_pair_lower_real hN hq hr hA a b rfl hcsq δ hδ.le
    haChildren hbChildren

/-- The finite contradiction, with the analytic shifting bounds supplied at
every possible small-increment level. -/
theorem kls_divisible_density_upper_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m)
    (Knat k : ℕ) (hk : 0 < k) {C : ℝ} (hC : 0 < C)
    (hCnat : C ≤ Knat + 1)
    {N : ℕ} (hN : 0 < N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N)
    (hfinal : klsModulus Knat k (klsLevelCount k) ∣ N)
    (hshift : ∀ i < klsLevelCount k,
      let q := klsModulus Knat k i
      let P := klsThreshold Knat k q
      let r := Nat.lcmUpto P
      ∀ j ≤ squareShiftCutoff N (q * r),
        (shiftedSquarePairCount A (j * (q * r)) : ℝ) ≤
          C * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ))
    (hcut : ∀ i < klsLevelCount k,
      let q := klsModulus Knat k i
      let r := Nat.lcmUpto (klsThreshold Knat k q)
      (squareShiftCutoff N (q * r) + 1 : ℕ) ≤
        (15 : ℝ) * Real.sqrt (N : ℝ)) :
    (A.card : ℝ) / (N : ℝ) ≤ (11 : ℝ) / 32 + (1 : ℝ) / k := by
  by_contra hnot
  have hmass : (11 : ℝ) / 32 + (1 : ℝ) / k ≤
      (A.card : ℝ) / (N : ℝ) := (not_le.mp hnot).le
  obtain ⟨i, hi, hlower⟩ :=
    exists_level_totalShifted_lower_of_los hLOS Knat k hk hN hA hfinal hmass
  let q := klsModulus Knat k i
  let P := klsThreshold Knat k q
  let r := Nat.lcmUpto P
  let J := squareShiftCutoff N (q * r)
  let T := (totalShiftedSquarePairCount A (q * r) J : ℝ)
  have hq : 0 < q := klsModulus_pos Knat k i
  have hP : 0 < P := by dsimp [P, klsThreshold]; positivity
  have hsqrtP : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hP)
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  have hpoint : ∀ j ≤ J,
      (shiftedSquarePairCount A (j * (q * r)) : ℝ) ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ) := by
    exact hshift i hi
  have htotal : T ≤ (J + 1 : ℕ) *
      (C * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ)) := by
    exact totalShiftedSquarePairCount_cast_le_of_pointwise hpoint
  have hpow : (N : ℝ) ^ ((3 : ℝ) / 2) =
      (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hTupper : T ≤ 15 * C * (N : ℝ) ^ 2 / Real.sqrt (P : ℝ) := by
    calc
      T ≤ (J + 1 : ℕ) *
          (C * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ)) := htotal
      _ ≤ (15 * Real.sqrt (N : ℝ)) *
          (C * (N : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (P : ℝ)) := by
        gcongr
        exact hcut i hi
      _ = 15 * C * (N : ℝ) ^ 2 / Real.sqrt (P : ℝ) := by
        rw [hpow, pow_two]
        field_simp [hsqrtP.ne']
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  change 3 * (((1 : ℝ) / k) * (N : ℝ)) ^ 2 ≤
      64 * (q : ℝ) ^ 2 * T at hlower
  have hcombine : 3 * (((1 : ℝ) / k) * (N : ℝ)) ^ 2 ≤
      64 * (q : ℝ) ^ 2 *
        (15 * C * (N : ℝ) ^ 2 / Real.sqrt (P : ℝ)) :=
    hlower.trans (mul_le_mul_of_nonneg_left hTupper (by positivity))
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hcancel : (3 : ℝ) / (k : ℝ) ^ 2 ≤
      (960 * C * (q : ℝ) ^ 2) / Real.sqrt (P : ℝ) := by
    apply le_of_mul_le_mul_left (a := (N : ℝ) ^ 2) _ hN2
    calc
      (N : ℝ) ^ 2 * (3 / (k : ℝ) ^ 2) =
          3 * (((1 : ℝ) / k) * (N : ℝ)) ^ 2 := by
        field_simp
      _ ≤ 64 * (q : ℝ) ^ 2 *
          (15 * C * (N : ℝ) ^ 2 / Real.sqrt (P : ℝ)) := hcombine
      _ = (N : ℝ) ^ 2 *
          ((960 * C * (q : ℝ) ^ 2) / Real.sqrt (P : ℝ)) := by ring
  have hrearrange : 3 * Real.sqrt (P : ℝ) ≤
      (960 * C * (q : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
    exact (div_le_div_iff₀ (sq_pos_of_pos hkR) hsqrtP).mp hcancel
  have hthreshold : 320 * C * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 <
      Real.sqrt (P : ℝ) := by
    exact klsThreshold_sqrt_lower hCnat hq
  nlinarith

/-- Eventual upper bound on endpoints divisible by one fixed terminal
modulus. -/
theorem eventually_divisible_density_upper_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m)
    (k : ℕ) (hk : 0 < k) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
        A ⊆ Finset.Icc 1 N → SquareSumFree A → Q ∣ N →
          (A.card : ℝ) / (N : ℝ) ≤
            (11 : ℝ) / 32 + (1 : ℝ) / k := by
  rcases klsShortShiftingStatement with ⟨C, hC, hshift⟩
  obtain ⟨Knat, hKnat⟩ := exists_nat_gt C
  let L := klsLevelCount k
  let Q := klsModulus Knat k L
  refine ⟨Q, klsModulus_pos Knat k L, ?_⟩
  let Good : ℕ → ℕ → Prop := fun i N ↦
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → SquareSumFree A →
      (∀ j ≤ squareShiftCutoff N
          (klsModulus Knat k i * Nat.lcmUpto
            (klsThreshold Knat k (klsModulus Knat k i))),
        (shiftedSquarePairCount A
          (j * (klsModulus Knat k i * Nat.lcmUpto
            (klsThreshold Knat k (klsModulus Knat k i)))) : ℝ) ≤
          C * (N : ℝ) ^ ((3 : ℝ) / 2) /
            Real.sqrt (klsThreshold Knat k (klsModulus Knat k i) : ℝ)) ∧
      ((squareShiftCutoff N
          (klsModulus Knat k i * Nat.lcmUpto
            (klsThreshold Knat k (klsModulus Knat k i))) + 1 : ℕ) ≤
        (15 : ℝ) * Real.sqrt (N : ℝ))
  have hlevel : ∀ i ∈ Finset.range L, ∀ᶠ N : ℕ in atTop, Good i N := by
    intro i hi
    let q := klsModulus Knat k i
    let P := klsThreshold Knat k q
    let r := Nat.lcmUpto P
    have hq : 0 < q := klsModulus_pos Knat k i
    have hP : 0 < P := by dsimp [P, klsThreshold]; positivity
    have hs := hshift q P hq hP
    have hc := eventually_squareShiftCutoff_add_one_le (q * r)
    filter_upwards [hs, hc] with N hsN hcN
    intro A hA hfree
    constructor
    · intro j hj
      have := hsN A hA hfree j
      simpa [Good, q, P, r, shiftModulus, klsShortShiftCutoff,
        squareShiftCutoff] using this hj
    · simpa [Good, q, P, r] using hcN
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.range L, Good i N :=
    (Finset.eventually_all (Finset.range L)).2 hlevel
  filter_upwards [hall, eventually_gt_atTop (0 : ℕ)] with N hallN hN
  intro A hA hfree hdiv
  apply kls_divisible_density_upper_of_los hLOS Knat k hk hC
    (show C ≤ (Knat : ℝ) + 1 by linarith) hN hA
  · simpa [Q, L] using hdiv
  · intro i hi
    exact (hallN i (Finset.mem_range.mpr hi) A hA hfree).1
  · intro i hi
    exact (hallN i (Finset.mem_range.mpr hi) A hA hfree).2

/-- One-time padding removes the divisibility restriction at the cost of one
additional reciprocal margin. -/
theorem eventually_density_upper_two_reciprocal_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → SquareSumFree A →
        (A.card : ℝ) / (N : ℝ) ≤
          (11 : ℝ) / 32 + (2 : ℝ) / k := by
  obtain ⟨Q, hQ, hdivisible⟩ := eventually_divisible_density_upper_of_los hLOS k hk
  have htend : Tendsto (paddedEndpoint Q) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ le_paddedEndpoint hQ) tendsto_id
  have hpadded : ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (paddedEndpoint Q N) → SquareSumFree A →
        Q ∣ paddedEndpoint Q N →
          (A.card : ℝ) / (paddedEndpoint Q N : ℝ) ≤
            (11 : ℝ) / 32 + (1 : ℝ) / k :=
    htend.eventually hdivisible
  filter_upwards [hpadded, eventually_ge_atTop (2 * Q * k),
    eventually_gt_atTop (0 : ℕ)] with N hpN hlarge hN
  intro A hA hfree
  let M := paddedEndpoint Q N
  let c : ℝ := (11 : ℝ) / 32 + (1 : ℝ) / k
  have hNM : N ≤ M := le_paddedEndpoint hQ
  have hM : 0 < M := hN.trans_le hNM
  have hAM : A ⊆ Finset.Icc 1 M := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans hNM⟩
  have hp : (A.card : ℝ) / (M : ℝ) ≤ c := by
    exact hpN A hAM hfree (dvd_paddedEndpoint Q N)
  have hcard : (A.card : ℝ) ≤ c * (M : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM)] at hp
    simpa [mul_comm] using hp
  have hMlt : (M : ℝ) < (N : ℝ) + Q := by
    exact_mod_cast paddedEndpoint_lt_add hQ (N := N)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc2 : c ≤ 2 := by
    dsimp [c]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hone : (1 : ℝ) / k ≤ 1 := (div_le_one hkR).2 hk1
    norm_num at hone ⊢
    linarith
  have hlargeR : (2 : ℝ) * Q * k ≤ N := by exact_mod_cast hlarge
  have herr : c * (Q : ℝ) ≤ (N : ℝ) / k := by
    rw [le_div_iff₀ hkR]
    calc
      c * (Q : ℝ) * (k : ℝ) ≤ 2 * Q * k := by gcongr
      _ ≤ N := hlargeR
  have hlinear : (A.card : ℝ) ≤
      ((11 : ℝ) / 32 + (2 : ℝ) / k) * (N : ℝ) := by
    calc
      (A.card : ℝ) ≤ c * (M : ℝ) := hcard
      _ ≤ c * ((N : ℝ) + Q) :=
        mul_le_mul_of_nonneg_left hMlt.le hc0
      _ ≤ ((11 : ℝ) / 32 + (2 : ℝ) / k) * (N : ℝ) := by
        calc
          c * ((N : ℝ) + Q) = c * (N : ℝ) + c * (Q : ℝ) := by ring
          _ ≤ c * (N : ℝ) + (N : ℝ) / k := by
            simpa only [add_comm] using add_le_add_left herr (c * (N : ℝ))
          _ = ((11 : ℝ) / 32 + (2 : ℝ) / k) * (N : ℝ) := by
            dsimp [c]
            ring
  exact card_div_le_of_card_le_mul hN hlinear

/-- Conditional final form, isolating the exact modular theorem consumed by
the KLS argument. -/
theorem kls_eventuallyUpper_of_los
    (hLOS : ∀ (m : ℕ), 1 ≤ m → ∀ B : Finset (ZMod m),
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsSquare (a + b)) →
        32 * B.card ≤ 11 * m) :
    EventuallyUpper := by
  intro ε hε
  obtain ⟨k, hklarge⟩ := exists_nat_gt ((2 : ℝ) / ε)
  have htwoeps : (0 : ℝ) < 2 / ε := by positivity
  have hk : 0 < k := by
    have : (0 : ℝ) < k := htwoeps.trans hklarge
    exact_mod_cast this
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmargin : (2 : ℝ) / k < ε := by
    rw [div_lt_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hklarge
    nlinarith
  have hbound := eventually_density_upper_two_reciprocal_of_los hLOS k hk
  filter_upwards [hbound] with N hN
  intro A hA
  exact (hN A hA.1 hA.2).trans (by linarith)

/-- The Khalfalah--Lodha--Szemeredi asymptotic upper bound: every sufficiently
large square-sum-free subset of `Icc 1 N` has density at most
`11 / 32 + ε`. -/
theorem kls_eventuallyUpper : EventuallyUpper := by
  apply kls_eventuallyUpper_of_los
  intro m hm B hB
  exact los_modular hm B hB

end

end

/-! ### Upstream module `ErdosProblems/Erdos438.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 438.
https://www.erdosproblems.com/forum/thread/438

Informal authors:
- A. Khalfalah
- S. Lodha
- Endre Szemerédi

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos438.md
-/
/-
Copyright 2026.
Released under Apache 2.0 license.
-/

/-!
# Erdős Problem 438

The largest cardinality of a set `A ⊆ {1, ..., N}` for which `A + A`
contains no square is `(11 / 32 + o(1)) N`.

The predicate `SquareSumFree` quantifies over all ordered pairs from `A`, so
the diagonal case is included.  The lower bound is the eleven-class Massias
construction modulo 32.  The upper bound is the
Khalfalah--Lodha--Szemerédi energy-and-shifting argument, whose modular input
is the sharp Lagarias--Odlyzko--Shearer theorem.
-/

open _root_.Filter

/-- Resolution of Erdős Problem 438: the extremal density of finite sets whose
pairwise sumset contains no square is exactly `11 / 32`. -/
theorem erdos_438 :
    Tendsto (fun N : ℕ ↦ (extremalSize N : ℝ) / (N : ℝ)) atTop
      (nhds ((11 : ℝ) / 32)) := by
  exact tendsto_extremalSize_density_of_eventually_upper kls_eventuallyUpper

end

#print axioms erdos_438
-- 'Erdos438.erdos_438' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos438
