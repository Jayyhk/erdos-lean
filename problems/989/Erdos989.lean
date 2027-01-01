import Mathlib

namespace Erdos989

/-
# Erdős Problem 989

If $A=\{z_1,z_2,\ldots \}\subset \mathbb{R}^2$ is an infinite sequence then let
\[f(r)=\max_C \left\lvert \lvert A\cap C\rvert-\pi r^2\right\rvert,\]
where the maximum is taken over all circles $C$ of radius $r$. Is $f(r)$ unbounded for every $A$?

The answer is **yes**, by a theorem of Beck. `erdos_989` proves it for infinite sets $A$ with
finitely many points in every disc: for every $M$ some closed disc has discrepancy larger than $M$.

Formalised by Tyler Wildberger and Anugya Sood in `TWildberger/jsp-000822-erdos989`
(`Solution.lean`); the 14 modules forming its import closure are flattened here in dependency order,
with the `module` and `public` keywords removed. The private definitions of the real operations,
which the module system hides upstream, are made irreducible at the top. The final theorem
`erdos_989` writes out upstream's `Erdos989Challenge.erdos_989`. No mathematical content is changed.

Declarations that `erdos_989` does not depend on have been removed.
-/
-- Lean's module system hides Mathlib's private definitions of the operations on `ℝ` from upstream's
-- files. This file is not a module, so they are made irreducible instead.
open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf

/-! ### Upstream module `Erdos989/Basic.lean` -/

/-!
# Foundational `ℝ ↔ ℝ≥0∞` Discrepancy Bridges & Theorem Reductions for Erdős #989 (`JSP-000822`)

Defines `Plane`, `IsLocallyFinitePointSet`, `diskDiscrepancyAt`, and `circleDiscrepancy` directly on
stock Mathlib (`0` dependency on `Challenge.lean`, as required by `lake comparator`) and proves
`sorry`-free bridge lemmas reducing all five challenge theorems to the two core analytical
milestones of Beck (1987, *Acta Mathematica* **159**, 1–49):
1. **`beck_1987_lower_bound`** (`Theorem 2A`: $\sup_{0 < r \le R} f_A(r) \ge c R^{1/4}$), from which
   **`erdos_989_unbounded`** follows automatically (`erdos_989_unbounded_of_beck_lower`).
2. **`beck_1987_upper_bound_explicit`** (`Theorem 2B`: global infinite locally-finite point set
   $A \subset \mathbb{R}^2$ with $||A \cap B(x, r)| - \pi r^2| \le C \sqrt{r \log r}$), from which
   **`beck_1987_upper_bound`** and **`jsp_000822_erdos_989_two_sided`** follow automatically
   (`beck_1987_upper_bound_of_explicit`).
-/

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A ⊆ ℝ²` is an infinite locally-finite planar point set if `A` is infinite and every closed
disk meets `A` in finitely many points. -/
def IsLocallyFinitePointSet (A : Set Plane) : Prop :=
  A.Infinite ∧ ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

/-! ### Upstream module `Erdos989/UnitCellPartition.lean` -/

/-!
# Unit-Cell Planar Partition & Selector Local-Finiteness Foundation (`Erdos989.UnitCellPartition`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves the `sorry`-free geometric base layer for Milestone B (`BLUEPRINT_ERDOS_989_BECK_1987.md` §3):
1. `unitCell (p : ℤ × ℤ)` partitions `Plane = EuclideanSpace ℝ (Fin 2)` into pairwise-disjoint
   half-open unit squares `[p.1, p.1 + 1) × [p.2, p.2 + 1)` via `cellOf x = (⌊x 0⌋, ⌊x 1⌋)`.
2. Every unit square has Euclidean diameter at most `√2` (`dist_le_sqrt_two_of_mem_unitCell`).
3. Any unit-cell point selector `f : ℤ × ℤ → Plane` (`∀ p, f p ∈ unitCell p`) is injective, and its
   range `A = Set.range f` is unconditionally an infinite locally-finite planar point set
   (`isLocallyFinitePointSet_range`), with `A ∩ closedBall x r` contained in the image of an
   explicit finite lattice box `latticeWindow x r : Finset (ℤ × ℤ)`.
-/

/-! ### Upstream module `Erdos989/LowerReduction.lean` -/

/-!
# Milestone A Reductions & Fixed-Scale Integrality Lower Bound (`Erdos989.LowerReduction`)

Implements Steps A1, A3, and the final `ℝ → ℝ≥0∞` reduction of the universal lower-bound blueprint
for Erdős Problem #989 (`JSP-000822`, Beck 1987 Theorem 2A):

1. `DiskFinite A`: local finiteness of all closed-disk intersections `A ∩ closedBall x r` (without
   requiring `A.Infinite`, since `beck_1987_lower_bound` quantifies over arbitrary `A : Set Plane`).
2. `runningSup_eq_top_eventually`: whenever `¬ DiskFinite A`, enlarging a witness disk radius to
   `max 1 r₀ > 0` forces `(⨆ r ∈ Set.Ioc 0 R, circleDiscrepancy A r) = ⊤` for all `R ≥ max 1 r₀`.
3. `natCast_sub_pi_div_sixteen_abs_ge` and `diskDiscrepancyAt_quarter_ge`: at fixed radius
   `a = 1 / 4` (area `π / 16 ∈ (0, 1/4)`), integrality of `#(A ∩ B(x, 1/4)) ∈ ℕ` forces
   `|(k : ℝ) - π / 16| ≥ π / 16` uniformly at *every* center `x ∈ ℝ²` and for *every* set `A`
   (empty, finite, clustered, or infinite).
4. `beck_1987_lower_bound_of_diskFinite`: reduces `beck_1987_lower_bound` strictly to `DiskFinite`
   point sets with finite real-valued `Set.ncard` witnesses.
-/

/-- Every closed disk in `ℝ²` meets `A` in finitely many points (does not require `A.Infinite`). -/
def DiskFinite (A : Set Plane) : Prop :=
  ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

/-- Fixed-scale integrality gap at radius `a = 1 / 4` (disk area `m = π / 16 < 1 / 4 < 1 / 2`):
for every natural number `k : ℕ`, `|(k : ℝ) - π / 16| ≥ π / 16`. -/
lemma natCast_sub_pi_div_sixteen_abs_ge (k : ℕ) :
    Real.pi / 16 ≤ |(k : ℝ) - Real.pi / 16| := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_sub, abs_neg]
    rw [abs_of_pos (by linarith)]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnonneg : 0 ≤ (k : ℝ) - Real.pi / 16 := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith

/-! ### Upstream module `Erdos989/RowSelector.lean` -/

/-!
# Horizontally Shifted Lattice-Row Selectors & Chord Slicing (`Erdos989.RowSelector`)

Implements Steps B1 and B2 of the global upper-bound blueprint for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2B):

1. `planePt` and `rowSelector u p = (p.1 + u p.2, p.2)`: defines horizontally shifted integer rows
   `A_u = {(i + u_j, j) : (i, j) ∈ ℤ²}` for any shift sequence `u : ℤ → [0, 1)`.
2. `rowSelector_isUnitCellSelector` & `rowSelector_isLocallyFinitePointSet`: connects directly to
   `Erdos989.UnitCellPartition`, discharging `A_u.Infinite` and local finiteness of all disk
   intersections `A_u ∩ closedBall x r` with zero duplication.
3. `halfChord`, `chordLen`, and `rowSelector_mem_closedBall_iff`: exact horizontal chord
   characterization `(i + u_j, j) ∈ closedBall x r ↔ 0 ≤ r ∧ (j - x₁)² ≤ r² ∧ |i + u_j - x₀| ≤ h_j`.
4. `shiftedIntervalCount`, `shiftedIntervalCount_sub_length_abs_le_one`, and
   `shiftedIntervalCount_add_int`: exact 1D row count `#{i ∈ ℤ : a ≤ i + θ ≤ b}` via integer
   intervals `Finset.Icc ⌈a - θ⌉ ⌊b - θ⌋`, proving uniform discrepancy `≤ 1` and exact horizontal
   integer-shift invariance.
-/

/-! ### Upstream module `Erdos989/FiniteRowProbability.lean` -/

/-!
# Finite Shift-Grid Probability & Multiscale Variance Slack (`Erdos989.FiniteRowProbability`)

Implements Steps B4 and the B5 variance-conditioning algebraic slack of the global upper-bound
blueprint for Erdős Problem #989 (`JSP-000822`, Beck 1987 Theorem 2B):

1. `gridShift M m = m / M ∈ [0, 1)` on `Fin M` (`M > 0`), giving a finite uniform probability space
   that avoids countably infinite product measures during multiscale block conditioning.
2. `shiftedIntervalCount_ oscillation ≤ 1`: proves via strict floor/ceiling bounds that for *every*
   real interval `[a, b]` (`a ≤ b`) and *any* two shifts `θ₁, θ₂ ∈ ℝ`,
   `|(shiftedIntervalCount a b θ₁ : ℝ) - (shiftedIntervalCount a b θ₂ : ℝ)| ≤ 1`.
3. `centeredGridVar`: exact finite-grid centering `X(m) = f(m) - 𝔼[f]` satisfying
   `∑_m X(m) = 0`, `|X(m)| ≤ 1` for row counts (`centeredRowError_abs_le_one`), and exact variance
   additivity across independent product blocks (`independentPair_secondMoment`).
4. `multiscale_variance_slack`: proves `(2 - L⁻¹) / (1 - (L ^ 4)⁻¹) ≤ 2 - (L ^ 4)⁻¹` for all
   `L ≥ 4`, supplying the exact inductive second-moment invariant across fourth-power block scales
   `P = L^4`.
-/

/-! ### Upstream module `Erdos989/ChordQuadrature.lean` -/

/-!
# Concave Chord Midpoint-Inequality & Second-Difference Telescoping (`Erdos989.ChordQuadrature`)

Implements Step B3's core algebraic and concavity machinery for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2B):

1. `chord_midpoint_concave`: zero-calculus Cauchy-Schwarz proof that the horizontal circle chord
   `t ↦ 2 √(r² - (t - y)²)` satisfies exact midpoint concavity
   `(f(u) + f(v)) / 2 ≤ f((u + v) / 2)` across its entire support `|u - y| ≤ r, |v - y| ≤ r`.
2. `chordLen_le_two_sqrt_two_mul_r_of_near_cap`: near the top and bottom caps of the disk
   (`r - 1 ≤ |j - y| ≤ r` with `1 ≤ r`), the chord length is bounded by `2 √(2 r) = O(√r)`.
3. `sum_second_diff_Ico_eq` and `sum_second_diff_le_endpoints`: exact telescoping of second
   differences `∑_{j ∈ [a, b)} (2 f(j) - f(j - 1) - f(j + 1)) = (f(a) - f(a - 1)) - (f(b) - f(b - 1))`
   and uniform endpoint bound `≤ f(a) + f(b - 1)` whenever `f ≥ 0`.
-/

/-! ### Upstream module `Erdos989/DiskFourierODE.lean` -/

/-!
# Zero-Bessel Disk Fourier ODE Energy & Dyadic Lower-Bound Calculus (`Erdos989.DiskFourierODE`)

Implements Step A4 of the universal lower-bound blueprint for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2A) completely without Bessel-function special-function libraries!

Any radial solution `F : ℝ → ℝ` to the 2D unit-disk Fourier differential equation
  `t * F''(t) + 3 * F'(t) + t * F(t) = 0`
(such as `F(t) = ∫_{-1}^1 2 √(1 - u²) cos(t u) du`) satisfies four exact algebraic/differential
identities proved `sorry`-free below:

1. **Monotone Energy Functional:** For `w(t) = t F'(t) + (3/2) F(t)` and
   `E(t) = t w(t)² + t (t² - 3/4) F(t)²`,
   `E'(t) = (3/2) F(t)² ≥ 0`, so `E(1) ≤ E(t)` for all `t ≥ 1`.
2. **Antitone Scaled Energy & Pointwise `t⁻³` Decay:** For `Q(t) = 4 t² E(t) / (4 t² - 3)`,
   `Q'(t) = -24 t² w(t)² / (4 t² - 3)² ≤ 0` on `[1, ∞)`, yielding `E(t) ≤ 4 E(1)` and
   `F(t)² ≤ 16 E(1) / t³` for all `t ≥ 1`.
3. **Virial Differential Identity & AM-GM Bound:** For `H(t) = t² F(t) w(t)`,
   `E(t) - H'(t) = 2 t (t² - 3/4) F(t)²` and `|H(t)| ≤ E(t) ≤ 4 E(1)` for all `t ≥ 1`.
4. **Dyadic Weighted `L²` Lower Estimate:** Integrating `E(t) - H'(t)` over `[T / 2, T]` (`T ≥ 32`)
   via the Fundamental Theorem of Calculus yields
   `(E(1) / 16) * T² ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2`.
-/

section

open _root_.Set _root_.intervalIntegral

/-- First- and second-derivative specification for any solution `F : ℝ → ℝ` of the 2D radial
unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`. -/
structure IsDiskRadialODESolution (F F' F'' : ℝ → ℝ) : Prop where
  hasDeriv_F : ∀ t : ℝ, HasDerivAt F (F' t) t
  hasDeriv_F' : ∀ t : ℝ, HasDerivAt F' (F'' t) t
  continuous_F : Continuous F
  continuous_F' : Continuous F'
  ode : ∀ t : ℝ, t * F'' t + 3 * F' t + t * F t = 0

/-- Auxiliary weighted radial derivative `w(t) = t F'(t) + (3 / 2) F(t)`. -/
noncomputable def diskAuxW (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * F' t + (3 / 2 : ℝ) * F t

/-- Lyapunov energy functional `E(t) = t w(t)² + t (t² - 3/4) F(t)²`. -/
noncomputable def diskEnergy (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (diskAuxW F F' t) ^ 2 + t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2

/-- Scaled upper-envelope quotient `Q(t) = 4 t² E(t) / (4 t² - 3)` for `t ≥ 1`. -/
noncomputable def diskScaledEnergy (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (4 * t ^ 2 * diskEnergy F F' t) / (4 * t ^ 2 - 3)

/-- Virial antiderivative functional `H(t) = t² F(t) w(t)` separating oscillatory energy. -/
noncomputable def diskVirialH (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * F t * diskAuxW F F' t

private lemma hasDerivAt_sq {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => (g x) ^ 2) (2 * g t * g') t := by
  have hmul : HasDerivAt (fun x : ℝ => g x * g x) (g' * g t + g t * g') t := hg.mul hg
  convert hmul using 1
  · ext x
    exact sq (g x)
  · ring

lemma hasDerivAt_diskAuxW {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskAuxW F F') (-t * F t - (1 / 2 : ℝ) * F' t) t := by
  unfold diskAuxW
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun x : ℝ => x * F' x) (1 * F' t + t * F'' t) t :=
    ht.mul (h.hasDeriv_F' t)
  have h2 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * F x) ((3 / 2 : ℝ) * F' t) t :=
    (h.hasDeriv_F t).const_mul (3 / 2 : ℝ)
  convert h1.add h2 using 1
  have hode := h.ode t
  linarith

/-- **Exact Energy Derivative Identity:** `E'(t) = (3 / 2) * F(t)²`. -/
theorem hasDerivAt_diskEnergy {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskEnergy F F') ((3 / 2 : ℝ) * (F t) ^ 2) t := by
  unfold diskEnergy
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hw : HasDerivAt (diskAuxW F F') (-t * F t - (1 / 2 : ℝ) * F' t) t :=
    hasDerivAt_diskAuxW h t
  have hw2 : HasDerivAt (fun x : ℝ => (diskAuxW F F' x) ^ 2)
      (2 * diskAuxW F F' t * (-t * F t - (1 / 2 : ℝ) * F' t)) t :=
    hasDerivAt_sq hw
  have hterm1 : HasDerivAt (fun x : ℝ => x * (diskAuxW F F' x) ^ 2)
      (1 * (diskAuxW F F' t) ^ 2 + t * (2 * diskAuxW F F' t * (-t * F t - (1 / 2 : ℝ) * F' t))) t :=
    ht.mul hw2
  have hpoly : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ))) (3 * t ^ 2 - (3 / 4 : ℝ)) t := by
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      convert hasDerivAt_sq ht using 1
      ring
    have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - (3 / 4 : ℝ)) (2 * t) t := hx2.sub_const _
    have hmul : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ)))
        (1 * (t ^ 2 - (3 / 4 : ℝ)) + t * (2 * t)) t := ht.mul hsub
    convert hmul using 1
    ring
  have hF2 : HasDerivAt (fun x : ℝ => (F x) ^ 2) (2 * F t * F' t) t :=
    hasDerivAt_sq (h.hasDeriv_F t)
  have hterm2 : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ)) * (F x) ^ 2)
      ((3 * t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 + t * (t ^ 2 - (3 / 4 : ℝ)) * (2 * F t * F' t)) t :=
    hpoly.mul hF2
  convert hterm1.add hterm2 using 1
  unfold diskAuxW
  ring

/-- `E(t)` is monotonically nondecreasing across `ℝ` (`t₁ ≤ t₂ → E(t₁) ≤ E(t₂)`), proved directly
via the Fundamental Theorem of Calculus `E(t₂) - E(t₁) = ∫ x in t₁..t₂, (3/2) F(x)² ≥ 0`. -/
theorem diskEnergy_mono {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') :
    Monotone (diskEnergy F F') := by
  intro a b hab
  have hint : IntervalIntegrable (fun x : ℝ => (3 / 2 : ℝ) * (F x) ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (h.continuous_F.pow 2)).intervalIntegrable a b
  have hftc : ∫ x in a..b, (3 / 2 : ℝ) * (F x) ^ 2 = diskEnergy F F' b - diskEnergy F F' a :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_diskEnergy h x) hint
  have hnonneg : 0 ≤ ∫ x in a..b, (3 / 2 : ℝ) * (F x) ^ 2 :=
    integral_nonneg hab (fun x _ => by positivity)
  linarith

/-- **Exact Scaled-Energy Derivative Identity:** For `4 t² ≠ 3` (in particular all `t ≥ 1`),
`Q'(t) = -24 t² w(t)² / (4 t² - 3)² ≤ 0`. -/
theorem hasDerivAt_diskScaledEnergy {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {t : ℝ} (ht_den : 4 * t ^ 2 - 3 ≠ 0) :
    HasDerivAt (diskScaledEnergy F F')
      (-(24 * t ^ 2 * (diskAuxW F F' t) ^ 2) / (4 * t ^ 2 - 3) ^ 2) t := by
  unfold diskScaledEnergy
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hasDerivAt_sq ht using 1
    ring
  have h4t2 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * t) t := by
    convert ht2.const_mul 4 using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ => 4 * x ^ 2 * diskEnergy F F' x)
      (8 * t * diskEnergy F F' t + 4 * t ^ 2 * ((3 / 2 : ℝ) * (F t) ^ 2)) t :=
    h4t2.mul (hasDerivAt_diskEnergy h t)
  have hden : HasDerivAt (fun x : ℝ => 4 * x ^ 2 - 3) (8 * t) t := h4t2.sub_const 3
  convert hnum.div hden ht_den using 1
  unfold diskEnergy
  congr 1
  ring

/-- Two-sided energy trapping on `[1, ∞)`: `E(1) ≤ E(t) ∧ E(t) ≤ 4 * E(1)`. -/
theorem diskEnergy_bounds_on_ge_one {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {t : ℝ} (ht : 1 ≤ t) :
    diskEnergy F F' 1 ≤ diskEnergy F F' t ∧ diskEnergy F F' t ≤ 4 * diskEnergy F F' 1 := by
  refine ⟨diskEnergy_mono h ht, ?_⟩
  have hcont_w : Continuous (diskAuxW F F') := by
    unfold diskAuxW
    exact (continuous_id.mul h.continuous_F').add (continuous_const.mul h.continuous_F)
  let dQ : ℝ → ℝ := fun x => -(24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2
  have hcont_dQ : ContinuousOn dQ (uIcc (1 : ℝ) t) := by
    rw [uIcc_of_le ht]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_id.pow 2)).mul (hcont_w.pow 2)).neg.continuousOn
    · exact (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).pow 2).continuousOn
    · intro x hx
      have hx1 : 1 ≤ x := hx.1
      have hpos : 0 < 4 * x ^ 2 - 3 := by nlinarith
      exact pow_ne_zero 2 (ne_of_gt hpos)
  have hint_dQ : IntervalIntegrable dQ MeasureTheory.volume (1 : ℝ) t :=
    hcont_dQ.intervalIntegrable
  have hderiv_dQ : ∀ x ∈ uIcc (1 : ℝ) t, HasDerivAt (diskScaledEnergy F F') (dQ x) x := by
    rw [uIcc_of_le ht]
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hden : 4 * x ^ 2 - 3 ≠ 0 := by nlinarith
    exact hasDerivAt_diskScaledEnergy h hden
  have hftc : ∫ x in (1 : ℝ)..t, dQ x = diskScaledEnergy F F' t - diskScaledEnergy F F' 1 :=
    integral_eq_sub_of_hasDerivAt hderiv_dQ hint_dQ
  have hnonpos : ∫ x in (1 : ℝ)..t, dQ x ≤ 0 := by
    have hneg_nonneg : 0 ≤ ∫ x in (1 : ℝ)..t, -dQ x := by
      refine integral_nonneg ht (fun x hx => ?_)
      dsimp [dQ]
      have hx1 : 1 ≤ x := hx.1
      have hnum_pos : 0 ≤ 24 * x ^ 2 * (diskAuxW F F' x) ^ 2 := by positivity
      have hden_pos : 0 < (4 * x ^ 2 - 3) ^ 2 := by
        have : 0 < 4 * x ^ 2 - 3 := by nlinarith
        positivity
      have : -(-(24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2) =
          (24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2 := by ring
      rw [this]
      exact div_nonneg hnum_pos (le_of_lt hden_pos)
    rw [integral_neg] at hneg_nonneg
    linarith
  have hQle : diskScaledEnergy F F' t ≤ diskScaledEnergy F F' 1 := by linarith
  unfold diskScaledEnergy at hQle
  have hden_pos : 0 < 4 * t ^ 2 - 3 := by nlinarith
  have hQ1 : (4 * (1 : ℝ) ^ 2 * diskEnergy F F' 1) / (4 * (1 : ℝ) ^ 2 - 3) = 4 * diskEnergy F F' 1 := by
    ring
  rw [hQ1, div_le_iff₀ hden_pos] at hQle
  have hE_nonneg : 0 ≤ diskEnergy F F' 1 := by
    unfold diskEnergy
    positivity
  have ht2_pos : 0 < 4 * t ^ 2 := by positivity
  have hmul : 4 * t ^ 2 * diskEnergy F F' t ≤ 4 * t ^ 2 * (4 * diskEnergy F F' 1) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul ht2_pos

/-- **Exact Virial Derivative Identity:** `H'(t) = t w(t)² - t (t² - 3/4) F(t)²`. -/
theorem hasDerivAt_diskVirialH {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskVirialH F F')
      (t * (diskAuxW F F' t) ^ 2 - t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2) t := by
  unfold diskVirialH
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hasDerivAt_sq ht using 1
    ring
  have ht2F : HasDerivAt (fun x : ℝ => x ^ 2 * F x) (2 * t * F t + t ^ 2 * F' t) t :=
    ht2.mul (h.hasDeriv_F t)
  have hw := hasDerivAt_diskAuxW h t
  have hmul : HasDerivAt (fun x : ℝ => x ^ 2 * F x * diskAuxW F F' x)
      ((2 * t * F t + t ^ 2 * F' t) * diskAuxW F F' t +
        t ^ 2 * F t * (-t * F t - (1 / 2 : ℝ) * F' t)) t :=
    ht2F.mul hw
  convert hmul using 1
  unfold diskAuxW
  ring

/-- AM-GM bound `|H(t)| ≤ E(t)` for all `t ≥ 1`. -/
theorem abs_diskVirialH_le_diskEnergy (F F' : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |diskVirialH F F' t| ≤ diskEnergy F F' t := by
  unfold diskVirialH diskEnergy
  have hsq : 0 ≤ (|diskAuxW F F' t| - (t / 2) * |F t|) ^ 2 := sq_nonneg _
  have hamgm : t * |F t| * |diskAuxW F F' t| ≤ (diskAuxW F F' t) ^ 2 + (t ^ 2 / 4) * (F t) ^ 2 := by
    have : (|diskAuxW F F' t| - (t / 2) * |F t|) ^ 2 =
        (diskAuxW F F' t) ^ 2 - t * |F t| * |diskAuxW F F' t| + (t ^ 2 / 4) * (F t) ^ 2 := by
      rw [sub_sq, sq_abs, mul_pow, sq_abs]
      ring
    linarith
  have habs_eq : |t ^ 2 * F t * diskAuxW F F' t| = t * (t * |F t| * |diskAuxW F F' t|) := by
    have ht0 : 0 ≤ t := by linarith
    have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
    rw [abs_mul, abs_mul, abs_of_nonneg ht20]
    ring
  rw [habs_eq]
  have hmul := mul_le_mul_of_nonneg_left hamgm (by linarith : 0 ≤ t)
  have hgap : (t ^ 3 / 4) * (F t) ^ 2 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 := by
    have : t ^ 3 / 4 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg (F t))
  nlinarith

/-- **Dyadic Weighted `L²` Lower Estimate:** For every `T ≥ 32`,
`(E(1) / 16) * T² ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2`. -/
theorem dyadic_weighted_integral_lower {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {T : ℝ} (hT : 32 ≤ T) :
    (diskEnergy F F' 1 / 16) * T ^ 2 ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
  set E1 : ℝ := diskEnergy F F' 1
  have hE1_nonneg : 0 ≤ E1 := by
    dsimp [E1, diskEnergy]
    positivity
  have hThalf_ge1 : 1 ≤ T / 2 := by linarith
  have hle_T : T / 2 ≤ T := by linarith
  let dH : ℝ → ℝ := fun t => t * (diskAuxW F F' t) ^ 2 - t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2
  have hcont_w : Continuous (diskAuxW F F') := by
    unfold diskAuxW
    exact (continuous_id.mul h.continuous_F').add (continuous_const.mul h.continuous_F)
  have hcont_E : Continuous (diskEnergy F F') := by
    unfold diskEnergy
    exact (continuous_id.mul (hcont_w.pow 2)).add
      ((continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).mul (h.continuous_F.pow 2))
  have hcont_dH : Continuous dH := by
    dsimp [dH]
    exact (continuous_id.mul (hcont_w.pow 2)).sub
      ((continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).mul (h.continuous_F.pow 2))
  have hcont_t4F2 : Continuous (fun t : ℝ => t ^ 4 * (F t) ^ 2) :=
    (continuous_id.pow 4).mul (h.continuous_F.pow 2)
  have hint_E : IntervalIntegrable (diskEnergy F F') MeasureTheory.volume (T / 2) T :=
    hcont_E.intervalIntegrable _ _
  have hint_dH : IntervalIntegrable dH MeasureTheory.volume (T / 2) T :=
    hcont_dH.intervalIntegrable _ _
  have hint_t4F2 : IntervalIntegrable (fun t : ℝ => t ^ 4 * (F t) ^ 2) MeasureTheory.volume (T / 2) T :=
    hcont_t4F2.intervalIntegrable _ _
  have hftc : ∫ t in (T / 2)..T, dH t = diskVirialH F F' T - diskVirialH F F' (T / 2) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_diskVirialH h x) hint_dH
  have hconst_int : ∫ _t in (T / 2)..T, E1 = (T - T / 2) * E1 := by
    simp
  have hE_lower : (T / 2) * E1 ≤ ∫ t in (T / 2)..T, diskEnergy F F' t := by
    have hpt : ∀ t ∈ Icc (T / 2) T, E1 ≤ diskEnergy F F' t := fun t ht =>
      (diskEnergy_bounds_on_ge_one h (le_trans hThalf_ge1 ht.1)).1
    have hmono := integral_mono_on hle_T (intervalIntegrable_const) hint_E hpt
    linarith
  have hpointwise_upper :
      ∀ t ∈ Icc (T / 2) T, diskEnergy F F' t - dH t ≤ (4 / T) * (t ^ 4 * (F t) ^ 2) := by
    intro t ht
    have hdiff : diskEnergy F F' t - dH t = 2 * t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 := by
      dsimp [diskEnergy, dH]
      ring
    rw [hdiff]
    have ht_ge : T / 2 ≤ t := ht.1
    have ht_pos : 0 < t := by linarith
    have hT_pos : 0 < T := by linarith
    have h1 : 2 * t * (t ^ 2 - (3 / 4 : ℝ)) ≤ 2 * t ^ 3 := by nlinarith
    have h2 : 2 * t ^ 3 ≤ (4 / T) * t ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT_pos]
      have : 2 * t ^ 3 * T ≤ 2 * t ^ 3 * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show 2 * t ^ 3 * (2 * t) = 4 * t ^ 4 by ring]
    have hcoef : 2 * t * (t ^ 2 - (3 / 4 : ℝ)) ≤ (4 / T) * t ^ 4 := le_trans h1 h2
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (F t))
    linarith [show (4 / T) * t ^ 4 * (F t) ^ 2 = (4 / T) * (t ^ 4 * (F t) ^ 2) by ring]
  have hint_sub := hint_E.sub hint_dH
  have hint_scaled := hint_t4F2.const_mul (4 / T)
  have hdiff_le := integral_mono_on hle_T hint_sub hint_scaled hpointwise_upper
  rw [integral_sub hint_E hint_dH, hftc, integral_const_mul] at hdiff_le
  have hHT : |diskVirialH F F' T| ≤ 4 * E1 :=
    le_trans (abs_diskVirialH_le_diskEnergy F F' (by linarith))
      (diskEnergy_bounds_on_ge_one h (by linarith)).2
  have hHT2 : |diskVirialH F F' (T / 2)| ≤ 4 * E1 :=
    le_trans (abs_diskVirialH_le_diskEnergy F F' hThalf_ge1)
      (diskEnergy_bounds_on_ge_one h hThalf_ge1).2
  have hH_bound : diskVirialH F F' T - diskVirialH F F' (T / 2) ≤ 8 * E1 := by
    have h1 := (abs_le.mp hHT).2
    have h2 := (abs_le.mp hHT2).1
    linarith
  have hT_quarter : (T / 4) * E1 ≤ (4 / T) * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
    have h32 : 8 * E1 ≤ (T / 4) * E1 :=
      mul_le_mul_of_nonneg_right (by linarith) hE1_nonneg
    linarith
  have hT_pos : 0 < T := by linarith
  have hmul_T := mul_le_mul_of_nonneg_left hT_quarter (le_of_lt hT_pos)
  have hcancel : T * ((4 / T) * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2) =
      4 * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
    field_simp [ne_of_gt hT_pos]
  rw [hcancel] at hmul_T
  linarith

end
/-! ### Upstream module `Erdos989/DiskFourier.lean` -/

/-!
# 2D Unit-Disk Radial Fourier Transform & Dyadic Lower-Bound Constant (`Erdos989.DiskFourier`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves Steps A4–A5 of the universal lower-bound blueprint for Erdős Problem #989 (`JSP-000822`):
1. `diskRadial t = ∫ u in (-1)..1, 2 * √(1 - u²) * cos(t u)` satisfies `diskRadial 0 = π` and solves
   the 2D radial unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`
   (`isDiskRadialODESolution_diskRadial`), completely without Bessel special-function libraries.
2. `diskEnergy diskRadial diskRadial' 1 > 0` and uniform dyadic radial `L²` lower bound
   `c_star * R² ≤ ∫ r in (R / 2)..R, r⁴ * (diskRadial (ω * r))²` across all frequencies `ω ∈ [0, 32]`
   and scales `R ≥ 64` (`exists_dyadic_radial_integral_lower`).
3. 2D unit-disk Fourier factorization (`disk_fourier_box_eq`): on any rectangle `[A₀, B₀] × [A₁, B₁]`
   containing `[-r, r]²` (`r > 0`), the iterated 1D `intervalIntegral` of `diskInd r z₀ z₁ * exp(-i⟨ω, z⟩)`
   equals `r² * diskRadial (r * √(ω₀² + ω₁²))`, proved purely via 1D Fundamental Theorem of Calculus
   rotation invariance without 2D Haar/Jacobian machinery.
-/

section

open _root_.Set _root_.Filter _root_.MeasureTheory _root_.intervalIntegral
open scoped _root_.Topology Interval

/-- 1D radial profile `F(t) = ∫_{-1}^1 2 √(1 - u²) cos(t u) du` of the 2D unit-disk Fourier transform. -/
noncomputable def diskRadial (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u)

/-- First derivative `F'(t) = ∫_{-1}^1 -2 u √(1 - u²) sin(t u) du`. -/
noncomputable def diskRadial' (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))

/-- Second derivative `F''(t) = ∫_{-1}^1 -2 u² √(1 - u²) cos(t u) du`. -/
noncomputable def diskRadial'' (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u))

/-- Closed disk indicator `(z₀, z₁) ↦ 1` if `z₀² + z₁² ≤ r²`, else `0`. -/
noncomputable def diskInd (r z₀ z₁ : ℝ) : ℝ :=
  if z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 then 1 else 0

/-- At zero frequency, `diskRadial 0 = π` (area of the unit disk). -/
theorem diskRadial_zero : diskRadial 0 = Real.pi := by
  unfold diskRadial
  simp only [zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const_mul,
    integral_sqrt_one_sub_sq]
  ring

private lemma intervalIntegrable_vol {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma sqrt_one_sub_sq_le_one (u : ℝ) : Real.sqrt (1 - u ^ 2) ≤ 1 := by
  have hle : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  simpa using Real.sqrt_le_sqrt hle

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc
    a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

private lemma two_mul_abs_mul_sqrt_le_one {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    2 * |u| * Real.sqrt (1 - u ^ 2) ≤ 1 := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq : 0 ≤ (|u| - Real.sqrt (1 - u ^ 2)) ^ 2 := sq_nonneg _
  have hexp : (|u| - Real.sqrt (1 - u ^ 2)) ^ 2 =
      u ^ 2 - 2 * |u| * Real.sqrt (1 - u ^ 2) + (1 - u ^ 2) := by
    rw [sub_sq, sq_abs, Real.sq_sqrt h1u]
  linarith

theorem hasDerivAt_diskRadial (t : ℝ) : HasDerivAt diskRadial (diskRadial' t) t := by
  unfold diskRadial diskRadial'
  let F : ℝ → ℝ → ℝ := fun x u => 2 * Real.sqrt (1 - u ^ 2) * Real.cos (x * u)
  let F' : ℝ → ℝ → ℝ := fun x u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (x * u))
  have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by
    dsimp [F]
    fun_prop
  have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by
    dsimp [F']
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun _ => (2 : ℝ)) univ_mem
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    ((hcontF t).intervalIntegrable _ _)
    (hcontF' t).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
  · refine ae_of_all _ fun u hu x _ => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    simp only [F', Real.norm_eq_abs, abs_neg, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hu_abs : |u| ≤ 1 := abs_le.mpr huIcc
    have hsq_abs : |Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_one_sub_sq_le_one u
    have hsin_abs : |Real.sin (x * u)| ≤ 1 := Real.abs_sin_le_one _
    rw [h2]
    have hmul1 : |u| * |Real.sqrt (1 - u ^ 2)| ≤ 1 :=
      mul_le_one_of_le_one hu_abs (abs_nonneg _) hsq_abs
    have hmul2 : (|u| * |Real.sqrt (1 - u ^ 2)|) * |Real.sin (x * u)| ≤ 1 :=
      mul_le_one_of_le_one hmul1 (abs_nonneg _) hsin_abs
    linarith
  · refine ae_of_all _ fun u _ x _ => ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun y : ℝ => y * u) u x := by
      simpa using (hasDerivAt_id x).mul_const u
    convert hlin.cos.const_mul (2 * Real.sqrt (1 - u ^ 2)) using 1
    ring

theorem hasDerivAt_diskRadial' (t : ℝ) : HasDerivAt diskRadial' (diskRadial'' t) t := by
  unfold diskRadial' diskRadial''
  let F : ℝ → ℝ → ℝ := fun x u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (x * u))
  let F' : ℝ → ℝ → ℝ := fun x u => -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (x * u))
  have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by
    dsimp [F]
    fun_prop
  have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by
    dsimp [F']
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun _ => (2 : ℝ)) univ_mem
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    ((hcontF t).intervalIntegrable _ _)
    (hcontF' t).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
  · refine ae_of_all _ fun u hu x _ => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    simp only [F', Real.norm_eq_abs, abs_neg, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hu2_abs : |u ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg u)]
      nlinarith [huIcc.1, huIcc.2]
    have hsq_abs : |Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_one_sub_sq_le_one u
    have hcos_abs : |Real.cos (x * u)| ≤ 1 := Real.abs_cos_le_one _
    rw [h2]
    have hmul1 : |u ^ 2| * |Real.sqrt (1 - u ^ 2)| ≤ 1 :=
      mul_le_one_of_le_one hu2_abs (abs_nonneg _) hsq_abs
    have hmul2 : (|u ^ 2| * |Real.sqrt (1 - u ^ 2)|) * |Real.cos (x * u)| ≤ 1 :=
      mul_le_one_of_le_one hmul1 (abs_nonneg _) hcos_abs
    linarith
  · refine ae_of_all _ fun u _ x _ => ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun y : ℝ => y * u) u x := by
      simpa using (hasDerivAt_id x).mul_const u
    convert (hlin.sin.const_mul (2 * u * Real.sqrt (1 - u ^ 2))).neg using 1
    ring

/-- `diskRadial` solves the 2D radial unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`. -/
theorem isDiskRadialODESolution_diskRadial :
    IsDiskRadialODESolution diskRadial diskRadial' diskRadial'' where
  hasDeriv_F := hasDerivAt_diskRadial
  hasDeriv_F' := hasDerivAt_diskRadial'
  continuous_F := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diskRadial t).continuousAt
  continuous_F' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diskRadial' t).continuousAt
  ode := by
    intro t
    unfold diskRadial diskRadial' diskRadial''
    let f0 : ℝ → ℝ := fun u => 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u)
    let f1 : ℝ → ℝ := fun u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))
    let f2 : ℝ → ℝ := fun u => -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u))
    have hf0 : IntervalIntegrable f0 volume (-1 : ℝ) 1 :=
      (by dsimp [f0]; fun_prop : Continuous f0).intervalIntegrable _ _
    have hf1 : IntervalIntegrable f1 volume (-1 : ℝ) 1 :=
      (by dsimp [f1]; fun_prop : Continuous f1).intervalIntegrable _ _
    have hf2 : IntervalIntegrable f2 volume (-1 : ℝ) 1 :=
      (by dsimp [f2]; fun_prop : Continuous f2).intervalIntegrable _ _
    change t * (∫ u in (-1 : ℝ)..1, f2 u) + 3 * (∫ u in (-1 : ℝ)..1, f1 u) +
        t * (∫ u in (-1 : ℝ)..1, f0 u) = 0
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf2.const_mul t) (hf1.const_mul 3),
      ← intervalIntegral.integral_add ((hf2.const_mul t).add (hf1.const_mul 3)) (hf0.const_mul t)]
    let ψ : ℝ → ℝ := fun u => 2 * (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) * Real.sin (t * u)
    let ψ' : ℝ → ℝ := fun u => t * f2 u + 3 * f1 u + t * f0 u
    have hψ_cont : Continuous ψ := by
      dsimp [ψ]
      fun_prop
    have hψ'_int : IntervalIntegrable ψ' volume (-1 : ℝ) 1 :=
      ((hf2.const_mul t).add (hf1.const_mul 3)).add (hf0.const_mul t)
    have hψ_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' u) u := by
      intro u hu
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1u)
      have hd_poly : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1
        ring
      have hd_2poly : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ 2)) (-4 * u) u := by
        convert hd_poly.const_mul 2 using 1
        ring
      have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
        hd_poly.sqrt (ne_of_gt h1u)
      have hd_prod1 : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
          (-6 * u * Real.sqrt (1 - u ^ 2)) u := by
        convert hd_2poly.mul hd_sqrt using 1
        have hsq_eq : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1u)
        field_simp [hsq_ne]
        rw [hsq_eq]
        ring
      have hd_sin : HasDerivAt (fun x : ℝ => Real.sin (t * x)) (Real.cos (t * u) * t) u := by
        have hlin : HasDerivAt (fun x : ℝ => t * x) t u := by
          simpa using (hasDerivAt_id u).const_mul t
        exact hlin.sin
      convert hd_prod1.mul hd_sin using 1
      dsimp [ψ', f0, f1, f2]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 : ℝ) ≤ 1) hψ_cont.continuousOn hψ_deriv hψ'_int
    dsimp [ψ'] at hftc
    rw [hftc]
    dsimp [ψ]
    norm_num

/-- Uniform derivative bound `|diskRadial' t| ≤ 2` across all `t ∈ ℝ`. -/
theorem abs_diskRadial'_le_two (t : ℝ) : |diskRadial' t| ≤ 2 := by
  unfold diskRadial'
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := (1 : ℝ)) (f := fun u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))) ?_
  · simpa [Real.norm_eq_abs] using (hle.trans (by norm_num))
  · intro u hu
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    rw [Real.norm_eq_abs, abs_neg]
    have h1 : |2 * u * Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact two_mul_abs_mul_sqrt_le_one huIcc
    rw [abs_mul]
    exact mul_le_one_of_le_one h1 (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Near the origin (`t ∈ [0, 1]`), `diskRadial t ≥ 1`. -/
theorem one_le_diskRadial {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 ≤ diskRadial t := by
  have hint : IntervalIntegrable diskRadial' volume 0 t :=
    isDiskRadialODESolution_diskRadial.continuous_F'.intervalIntegrable 0 t
  have hftc : ∫ s in (0 : ℝ)..t, diskRadial' s = diskRadial t - diskRadial 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_diskRadial s) hint
  have hlow : ∫ _s in (0 : ℝ)..t, (-2 : ℝ) ≤ ∫ s in (0 : ℝ)..t, diskRadial' s :=
    intervalIntegral.integral_mono_on ht0 (intervalIntegrable_const (μ := volume)) hint
      (fun s _ => (abs_le.mp (abs_diskRadial'_le_two s)).1)
  have hconst : ∫ _s in (0 : ℝ)..t, (-2 : ℝ) = -2 * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst, hftc, diskRadial_zero] at hlow
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith

/-- Strict positivity of the radial Lyapunov energy `diskEnergy diskRadial diskRadial' 1 > 0`. -/
theorem diskEnergy_diskRadial_one_pos : 0 < diskEnergy diskRadial diskRadial' 1 := by
  have h0 : diskEnergy diskRadial diskRadial' 0 = 0 := by
    unfold diskEnergy diskAuxW
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℝ) * (diskRadial t) ^ 2) volume 0 1 :=
    (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, (3 / 2 : ℝ) * (diskRadial t) ^ 2 =
      diskEnergy diskRadial diskRadial' 1 - diskEnergy diskRadial diskRadial' 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial t) hint
  have hlow : ∫ _t in (0 : ℝ)..1, (3 / 2 : ℝ) ≤
      ∫ t in (0 : ℝ)..1, (3 / 2 : ℝ) * (diskRadial t) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume)) hint ?_
    intro t ht
    have h1 : 1 ≤ diskRadial t := one_le_diskRadial ht.1 ht.2
    nlinarith
  have hconst : ∫ _t in (0 : ℝ)..1, (3 / 2 : ℝ) = (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private noncomputable def dyadicPsi (T : ℝ) : ℝ :=
  ∫ t in (T / 2)..T, t ^ 4 * (diskRadial t) ^ 2

private lemma continuous_dyadicPsi : Continuous dyadicPsi := by
  let g : ℝ → ℝ := fun t => t ^ 4 * (diskRadial t) ^ 2
  have hg : Continuous g :=
    (continuous_id.pow 4).mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)
  have hprim : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have heq : dyadicPsi = fun T : ℝ => (∫ t in (0 : ℝ)..T, g t) - (∫ t in (0 : ℝ)..(T / 2), g t) := by
    ext T
    dsimp [dyadicPsi, g]
    have h1 : IntervalIntegrable g volume 0 (T / 2) := hg.intervalIntegrable _ _
    have h2 : IntervalIntegrable g volume (T / 2) T := hg.intervalIntegrable _ _
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [heq]
  exact hprim.sub (hprim.comp (continuous_id.div_const 2))

private lemma dyadicPsi_pos {T : ℝ} (h1 : 1 ≤ T) : 0 < dyadicPsi T := by
  let g : ℝ → ℝ := fun t => t ^ 4 * (diskRadial t) ^ 2
  have hg_cont : Continuous g :=
    (continuous_id.pow 4).mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    positivity
  by_cases hT_small : T ≤ (3 / 2 : ℝ)
  · have ha : T / 2 ≤ (3 / 4 : ℝ) := by linarith
    have hb : (3 / 4 : ℝ) ≤ 1 := by norm_num
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vol hg_cont (T / 2) (3 / 4))
      (intervalIntegrable_vol hg_cont (3 / 4) T)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vol hg_cont (3 / 4) 1)
      (intervalIntegrable_vol hg_cont 1 T)
    have hnonneg1 : 0 ≤ ∫ t in (T / 2)..(3 / 4), g t :=
      intervalIntegral.integral_nonneg ha (fun t _ => hg_nonneg t)
    have hnonneg3 : 0 ≤ ∫ t in (1 : ℝ)..T, g t :=
      intervalIntegral.integral_nonneg h1 (fun t _ => hg_nonneg t)
    have hmid_pos : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 ≤ ∫ t in (3 / 4 : ℝ)..1, g t := by
      have hmono := intervalIntegral.integral_mono_on hb
        (intervalIntegrable_vol continuous_const (3 / 4) 1)
        (intervalIntegrable_vol hg_cont (3 / 4) 1) (f := fun _ => (3 / 4 : ℝ) ^ 4) fun t ht => by
          dsimp [g]
          have hd : 1 ≤ diskRadial t := one_le_diskRadial (by linarith [ht.1]) ht.2
          have hd2 : 1 ≤ (diskRadial t) ^ 2 := by nlinarith
          have ht4 : (3 / 4 : ℝ) ^ 4 ≤ t ^ 4 :=
            pow_le_pow_left₀ (by norm_num) ht.1 4
          calc
            (3 / 4 : ℝ) ^ 4 = (3 / 4 : ℝ) ^ 4 * 1 := by ring
            _ ≤ t ^ 4 * (diskRadial t) ^ 2 :=
              mul_le_mul ht4 hd2 zero_le_one (by positivity)
      have hconst : ∫ _t in (3 / 4 : ℝ)..1, ((3 / 4 : ℝ) ^ 4) =
          (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    change 0 < ∫ t in (T / 2)..T, g t
    have hpos_const : (0 : ℝ) < (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 := by norm_num
    linarith
  · push Not at hT_small
    set a : ℝ := max 1 (T / 2)
    have ha_ge1 : 1 ≤ a := le_max_left 1 (T / 2)
    have ha_ge_half : T / 2 ≤ a := le_max_right 1 (T / 2)
    have hab : a < T := max_lt (by linarith) (by linarith)
    by_contra hnot
    push Not at hnot
    have hsub_zero : ∫ t in a..T, g t ≤ 0 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_vol hg_cont (T / 2) a)
        (intervalIntegrable_vol hg_cont a T)
      have hleft : 0 ≤ ∫ t in (T / 2)..a, g t :=
        intervalIntegral.integral_nonneg ha_ge_half (fun t _ => hg_nonneg t)
      change ∫ t in (T / 2)..T, g t ≤ 0 at hnot
      linarith
    have hE_const : ∀ x ∈ Icc a T,
        diskEnergy diskRadial diskRadial' x = diskEnergy diskRadial diskRadial' a := by
      intro x hx
      have hftc : ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 =
          diskEnergy diskRadial diskRadial' x - diskEnergy diskRadial diskRadial' a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial t)
          (intervalIntegrable_vol
            (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)) a x)
      have hnonneg_E : 0 ≤ ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 (fun t _ => by positivity)
      have hle_g : ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 ≤
          (3 / 2 : ℝ) * ∫ t in a..x, g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hx.1
          (intervalIntegrable_vol
            (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)) a x)
          ((intervalIntegrable_vol hg_cont a x).const_mul (3 / 2)) ?_
        intro t ht
        dsimp [g]
        have ht1 : 1 ≤ t := le_trans ha_ge1 ht.1
        have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
        nlinarith [sq_nonneg (diskRadial t)]
      have hgx_le_gT : ∫ t in a..x, g t ≤ ∫ t in a..T, g t := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_vol hg_cont a x) (intervalIntegrable_vol hg_cont x T)
        have hright : 0 ≤ ∫ t in x..T, g t :=
          intervalIntegral.integral_nonneg hx.2 (fun t _ => hg_nonneg t)
        linarith
      linarith
    have hF_zero : ∀ x ∈ Ioo a T, diskRadial x = 0 := by
      intro x hx
      have hev : diskEnergy diskRadial diskRadial' =ᶠ[𝓝 x]
          fun _ => diskEnergy diskRadial diskRadial' a := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hE_const y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hd0 : HasDerivAt (diskEnergy diskRadial diskRadial') 0 x :=
        (hasDerivAt_const x (diskEnergy diskRadial diskRadial' a)).congr_of_eventuallyEq hev
      have huniq := (hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial x).unique hd0
      have hsq0 : (diskRadial x) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    let m : ℝ := (a + T) / 2
    have hm : m ∈ Ioo a T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_ge1 : 1 ≤ m := le_trans ha_ge1 (le_of_lt hm.1)
    have hFm : diskRadial m = 0 := hF_zero m hm
    have hevF : diskRadial =ᶠ[𝓝 m] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
      exact hF_zero y hy
    have hdF0 : HasDerivAt diskRadial 0 m :=
      (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq hevF
    have hF'm : diskRadial' m = 0 := (hasDerivAt_diskRadial m).unique hdF0
    have hEm0 : diskEnergy diskRadial diskRadial' m = 0 := by
      unfold diskEnergy diskAuxW
      rw [hFm, hF'm]
      ring
    have hE1_le : diskEnergy diskRadial diskRadial' 1 ≤ diskEnergy diskRadial diskRadial' m :=
      diskEnergy_mono isDiskRadialODESolution_diskRadial hm_ge1
    linarith [diskEnergy_diskRadial_one_pos]

/-- **Uniform Dyadic Radial Integral Lower Bound:** There exists an absolute constant `c_star > 0`
such that for every scale `R ≥ 64` and every frequency `ω ∈ [0, 32]`,
`c_star * R ^ 2 ≤ ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2`. -/
theorem exists_dyadic_radial_integral_lower :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ {R ω : ℝ}, 64 ≤ R → 0 ≤ ω → ω ≤ 32 →
        c_star * R ^ 2 ≤ ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2 := by
  have hne : (Icc (1 : ℝ) 32).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne continuous_dyadicPsi.continuousOn
  have hμ_pos : 0 < dyadicPsi T₀ := dyadicPsi_pos hT₀_mem.1
  have hE1_pos : 0 < diskEnergy diskRadial diskRadial' 1 := diskEnergy_diskRadial_one_pos
  let c_star : ℝ :=
    min 1 (min ((diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3)
      (dyadicPsi T₀ / (32 : ℝ) ^ 3))
  have hc_pos : 0 < c_star := by
    dsimp [c_star]
    positivity
  refine ⟨c_star, hc_pos, ?_⟩
  intro R ω hR hω0 hω32
  set T : ℝ := ω * R
  have hhalf_le : R / 2 ≤ R := by linarith
  have hint_r : IntervalIntegrable (fun r : ℝ => r ^ 4 * (diskRadial (ω * r)) ^ 2) volume (R / 2) R :=
    ((continuous_id.pow 4).mul
      ((isDiskRadialODESolution_diskRadial.continuous_F.comp
        (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
  by_cases hT1 : T ≤ 1
  · have hlow : ∫ _r in (R / 2)..R, ((R / 2) ^ 4) ≤
        ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2 := by
      refine intervalIntegral.integral_mono_on hhalf_le
        (intervalIntegrable_const (μ := volume) (c := (R / 2) ^ 4)) hint_r ?_
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hωr0 : 0 ≤ ω * r := mul_nonneg hω0 hr0
      have hωr1 : ω * r ≤ 1 := by
        have : ω * r ≤ ω * R := mul_le_mul_of_nonneg_left hr.2 hω0
        linarith
      have hd1 : 1 ≤ diskRadial (ω * r) := one_le_diskRadial hωr0 hωr1
      have hd2 : 1 ≤ (diskRadial (ω * r)) ^ 2 := by nlinarith
      have hr4 : (R / 2) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by linarith) hr.1 4
      calc
        (R / 2) ^ 4 = (R / 2) ^ 4 * 1 := by ring
        _ ≤ r ^ 4 * (diskRadial (ω * r)) ^ 2 :=
          mul_le_mul hr4 hd2 zero_le_one (by positivity)
    have hconst : ∫ _r in (R / 2)..R, ((R / 2) ^ 4) = R ^ 5 / 32 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst] at hlow
    have hc1 : c_star ≤ 1 := min_le_left _ _
    have hR3 : (32 : ℝ) ≤ R ^ 3 := by
      have : (64 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
      linarith
    have hR2_le : c_star * R ^ 2 ≤ R ^ 5 / 32 := by
      have h1 : c_star * R ^ 2 ≤ 1 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg R)
      have h2 : 32 * R ^ 2 ≤ R ^ 3 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hR3 (sq_nonneg R)
      linarith [show R ^ 3 * R ^ 2 = R ^ 5 by ring]
    exact le_trans hR2_le hlow
  · push Not at hT1
    have hω_pos : 0 < ω := by
      by_contra hle
      push Not at hle
      have hω_eq : ω = 0 := le_antisymm hle hω0
      have : T = 0 := by simp [T, hω_eq]
      linarith
    have hω5_pos : 0 < ω ^ 5 := pow_pos hω_pos 5
    have hscale : ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) = dyadicPsi T := by
      have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := R / 2) (b := R)
        (f := fun t : ℝ => t ^ 4 * (diskRadial t) ^ 2) ω
      have hend1 : ω * (R / 2) = T / 2 := by dsimp [T]; ring
      have hend2 : ω * R = T := rfl
      rw [hend1, hend2] at hcomp
      change _ = ∫ t in (T / 2)..T, t ^ 4 * (diskRadial t) ^ 2
      rw [← hcomp]
      have hpull : (∫ r in (R / 2)..R, (ω * r) ^ 4 * (diskRadial (ω * r)) ^ 2) =
          ω ^ 4 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ => ?_
        ring
      rw [hpull]
      ring
    by_cases hT32 : 32 ≤ T
    · have hdy := dyadic_weighted_integral_lower isDiskRadialODESolution_diskRadial hT32
      change (diskEnergy diskRadial diskRadial' 1 / 16) * T ^ 2 ≤ dyadicPsi T at hdy
      have hc2 : c_star ≤ (diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hω3_le : ω ^ 3 ≤ (32 : ℝ) ^ 3 := pow_le_pow_left₀ hω0 hω32 3
      have hmul_le : ω ^ 5 * (c_star * R ^ 2) ≤ (diskEnergy diskRadial diskRadial' 1 / 16) * T ^ 2 := by
        have h1 : c_star * (32 : ℝ) ^ 3 ≤ diskEnergy diskRadial diskRadial' 1 / 16 := by
          have := mul_le_mul_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ (32 : ℝ) ^ 3)
          linarith [show ((diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 =
            diskEnergy diskRadial diskRadial' 1 / 16 by ring]
        have h2 : c_star * ω ^ 3 ≤ c_star * (32 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hω3_le (le_of_lt hc_pos)
        have h3 : c_star * ω ^ 3 ≤ diskEnergy diskRadial diskRadial' 1 / 16 := le_trans h2 h1
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg T)
        linarith [show (c_star * ω ^ 3) * T ^ 2 = ω ^ 5 * (c_star * R ^ 2) by dsimp [T]; ring]
      have hfin : ω ^ 5 * (c_star * R ^ 2) ≤
          ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hfin hω5_pos
    · push Not at hT32
      have hT_mem : T ∈ Icc (1 : ℝ) 32 := ⟨le_of_lt hT1, le_of_lt hT32⟩
      have hpsi_ge : dyadicPsi T₀ ≤ dyadicPsi T := hT₀_min hT_mem
      have hc3 : c_star ≤ dyadicPsi T₀ / (32 : ℝ) ^ 3 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hω5R2_le : ω ^ 5 * R ^ 2 ≤ (32 : ℝ) ^ 3 := by
        have hR3 : (32 : ℝ) ^ 2 ≤ R ^ 3 := by
          have : (64 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
          linarith
        have hT5 : T ^ 5 ≤ (32 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (le_of_lt hT32) 5
        have hmul : (32 : ℝ) ^ 2 * (ω ^ 5 * R ^ 2) ≤ R ^ 3 * (ω ^ 5 * R ^ 2) :=
          mul_le_mul_of_nonneg_right hR3 (by positivity)
        have hid : R ^ 3 * (ω ^ 5 * R ^ 2) = T ^ 5 := by dsimp [T]; ring
        rw [hid] at hmul
        linarith [le_trans hmul hT5]
      have hmul_le : ω ^ 5 * (c_star * R ^ 2) ≤ dyadicPsi T₀ := by
        have h1 : c_star * (ω ^ 5 * R ^ 2) ≤ (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (ω ^ 5 * R ^ 2) :=
          mul_le_mul_of_nonneg_right hc3 (by positivity)
        have h2 : (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (ω ^ 5 * R ^ 2) ≤
            (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hω5R2_le (by positivity)
        linarith [show (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 = dyadicPsi T₀ by ring]
      have hfin : ω ^ 5 * (c_star * R ^ 2) ≤
          ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hfin hω5_pos

/-! ### Step 2: 2D Unit-Disk Fourier Factorization via 1D FTC Rotation Invariance -/

private lemma continuous_parametric_intervalIntegral {H E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (f : H × ℝ → E) (hf : Continuous f) :
    Continuous (fun x : H => ∫ t in a..b, f (x, t)) :=
  contDiff_zero.mp ((contDiff_zero.mpr hf).parametric_intervalIntegral)

private lemma intervalIntegrable_indicator_Icc {E : Type*}
    [NormedAddCommGroup E] {c d a b : ℝ} {g : ℝ → E} (hg : Continuous g) :
    IntervalIntegrable ((Icc c d).indicator g) volume a b := by
  have hint := intervalIntegrable_vol hg a b
  exact ⟨hint.1.indicator measurableSet_Icc, hint.2.indicator measurableSet_Icc⟩

private lemma integral_indicator_Icc_of_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A c d B : ℝ} (hAc : A ≤ c) (hcd : c ≤ d) (hdB : d ≤ B) {g : ℝ → E} (hg : Continuous g) :
    (∫ x in A..B, (Icc c d).indicator g x) = ∫ x in c..d, g x := by
  have h1 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := A) (b := c) hg
  have h2 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := c) (b := d) hg
  have h3 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := d) (b := B) hg
  have h23 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := c) (b := B) hg
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h23,
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3]
  have hleft : ∫ x in A..c, (Icc c d).indicator g x = 0 := by
    rw [intervalIntegral.integral_of_le hAc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem (fun (hmem : x ∈ Icc c d) => not_lt_of_ge hmem.1 hx.2) g
  have hmid : ∫ x in c..d, (Icc c d).indicator g x = ∫ x in c..d, g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hcd] at hx
    exact Set.indicator_of_mem hx g
  have hright : ∫ x in d..B, (Icc c d).indicator g x = 0 := by
    rw [intervalIntegral.integral_of_le hdB]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem (fun (hmem : x ∈ Icc c d) => not_lt_of_ge hmem.2 hx.1) g
  rw [hleft, hmid, hright, zero_add, add_zero]

private lemma integral_indicator_Icc_clamp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B c d : ℝ} (hAB : A ≤ B) (hcd : c ≤ d) {g : ℝ → E} (hg : Continuous g) :
    (∫ x in A..B, (Icc c d).indicator g x) =
      ∫ x in max A (min B c)..max A (min B d), g x := by
  by_cases hdA : d ≤ A
  · have hL : max A (min B c) = A :=
      max_eq_left (le_trans (min_le_right B c) (le_trans hcd hdA))
    have hR : max A (min B d) = A :=
      max_eq_left (le_trans (min_le_right B d) hdA)
    rw [hL, hR, intervalIntegral.integral_same, intervalIntegral.integral_of_le hAB]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem
      (fun (hmem : x ∈ Icc c d) => not_lt_of_ge (le_trans hmem.2 hdA) hx.1) g
  · push Not at hdA
    by_cases hBc : B ≤ c
    · have hL : max A (min B c) = B := by
        rw [min_eq_left hBc, max_eq_right hAB]
      have hR : max A (min B d) = B := by
        rw [min_eq_left (le_trans hBc hcd), max_eq_right hAB]
      rw [hL, hR, intervalIntegral.integral_same,
        intervalIntegral.integral_of_le hAB, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      exact Set.indicator_of_notMem
        (fun (hmem : x ∈ Icc c d) => not_lt_of_ge (le_trans hBc hmem.1) hx.2) g
    · push Not at hBc
      have hL_eq : max A (min B c) = max A c := by
        rw [min_eq_right (le_of_lt hBc)]
      have hR_eq : max A (min B d) = min B d :=
        max_eq_right (le_min hAB (le_of_lt hdA))
      rw [hL_eq, hR_eq]
      set L := max A c
      set R := min B d
      have hAL : A ≤ L := le_max_left A c
      have hLR : L ≤ R := max_le (le_min hAB (le_of_lt hdA)) (le_min (le_of_lt hBc) hcd)
      have hRB : R ≤ B := min_le_left B d
      have heq_ind : ∫ x in A..B, (Icc c d).indicator g x =
          ∫ x in A..B, (Icc L R).indicator g x := by
        rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hiff : x ∈ Icc c d ↔ x ∈ Icc L R := by
          simp only [mem_Icc, L, R, max_le_iff, le_min_iff]
          exact ⟨fun h => ⟨⟨le_of_lt hx.1, h.1⟩, ⟨le_of_lt hx.2, h.2⟩⟩,
            fun h => ⟨h.1.2, h.2.2⟩⟩
        by_cases hmem : x ∈ Icc c d
        · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem)]
        · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem)]
      rw [heq_ind]
      exact integral_indicator_Icc_of_sub hAL hLR hRB hg

theorem intervalIntegrable_diskInd_inner (r z₀ A₁ B₁ : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) volume A₁ B₁ := by
  by_cases hz : z₀ ^ 2 ≤ r ^ 2
  · set s : ℝ := Real.sqrt (r ^ 2 - z₀ ^ 2)
    have hs2 : s ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have heq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) = (Icc (-s) s).indicator g := by
      ext z₁
      unfold diskInd
      have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s) s := by
        rw [mem_Icc, ← abs_le]
        constructor
        · intro h
          have hsq : z₁ ^ 2 ≤ s ^ 2 := by linarith
          exact (abs_le_of_sq_le_sq' hsq hs0).2 |> fun _ => by
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
        · intro h
          have hsq : z₁ ^ 2 ≤ s ^ 2 := by
            have := mul_self_le_mul_self (abs_nonneg z₁) h
            simpa [← sq, sq_abs] using this
          linarith
      by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
      · simp [hm, indicator_of_mem (hiff.mp hm)]
      · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
    rw [heq]
    exact intervalIntegrable_indicator_Icc hg
  · have heq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) = fun _ => 0 := by
      ext z₁
      unfold diskInd
      have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
      simp [hgt]
    rw [heq]
    exact intervalIntegrable_const

/-- For any `r A₁ B₁ : ℝ` and continuous `g : ℝ × ℝ → ℂ`, the inner disk slice integral
`z₀ ↦ ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)` is continuous across all `z₀ ∈ ℝ`. -/
theorem continuous_integral_diskInd_mul (r A₁ B₁ : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    Continuous (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
  suffices hle_case : ∀ {a b : ℝ}, a ≤ b →
      Continuous (fun z₀ : ℝ => ∫ z₁ in a..b, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) by
    rcases le_total A₁ B₁ with hab | hba
    · exact hle_case hab
    · have hsym : (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          fun z₀ : ℝ => -(∫ z₁ in B₁..A₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
        ext z₀
        rw [intervalIntegral.integral_symm]
      rw [hsym]
      exact (hle_case hba).neg
  intro a b hab
  let s : ℝ → ℝ := fun z₀ => Real.sqrt (r ^ 2 - z₀ ^ 2)
  let cL : ℝ → ℝ := fun z₀ => max a (min b (-s z₀))
  let cR : ℝ → ℝ := fun z₀ => max a (min b (s z₀))
  have hs_cont : Continuous s := by
    dsimp [s]
    fun_prop
  have hcL_cont : Continuous cL :=
    continuous_const.max (continuous_const.min hs_cont.neg)
  have hcR_cont : Continuous cR :=
    continuous_const.max (continuous_const.min hs_cont)
  have heq : (fun z₀ : ℝ => ∫ z₁ in a..b, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
      fun z₀ : ℝ => (cR z₀ - cL z₀) •
        ∫ t in (0 : ℝ)..1, g (z₀, cL z₀ + (cR z₀ - cL z₀) * t) := by
    ext z₀
    have hpar := (intervalIntegral.smul_integral_comp_add_mul
      (a := (0 : ℝ)) (b := 1) (f := fun z₁ => g (z₀, z₁))
      (cR z₀ - cL z₀) (cL z₀)).symm
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hpar
    rw [← hpar]
    by_cases hz : z₀ ^ 2 ≤ r ^ 2
    · have hs0 : 0 ≤ s z₀ := Real.sqrt_nonneg _
      have hs2 : (s z₀) ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
      have hind_eq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          (Icc (-s z₀) (s z₀)).indicator (fun z₁ => g (z₀, z₁)) := by
        ext z₁
        unfold diskInd
        have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s z₀) (s z₀) := by
          rw [mem_Icc, ← abs_le]
          constructor
          · intro h
            have hsq : z₁ ^ 2 ≤ (s z₀) ^ 2 := by linarith
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
          · intro h
            have hsq : z₁ ^ 2 ≤ (s z₀) ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg z₁) h
              simpa [← sq, sq_abs] using this
            linarith
        by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
        · simp [hm, indicator_of_mem (hiff.mp hm)]
        · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
      rw [intervalIntegral.integral_congr fun z₁ _ => congrFun hind_eq z₁]
      exact integral_indicator_Icc_clamp hab (by linarith)
        (hg.comp (continuous_const.prodMk continuous_id))
    · have hs_zero : s z₀ = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      have hc_eq : cL z₀ = cR z₀ := by simp [cL, cR, hs_zero]
      rw [hc_eq, intervalIntegral.integral_same]
      have hzero_fn : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = fun _ => 0 := by
        ext z₁
        unfold diskInd
        have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
        simp [hgt]
      rw [hzero_fn, intervalIntegral.integral_zero]
  rw [heq]
  have hparam_cont : Continuous
      (fun p : ℝ × ℝ => g (p.1, cL p.1 + (cR p.1 - cL p.1) * p.2)) :=
    hg.comp (continuous_fst.prodMk
      ((hcL_cont.comp continuous_fst).add
        (((hcR_cont.sub hcL_cont).comp continuous_fst).mul continuous_snd)))
  exact (hcR_cont.sub hcL_cont).smul (continuous_parametric_intervalIntegral 0 1 _ hparam_cont)

theorem intervalIntegrable_diskInd_outer (r A₀ B₀ A₁ B₁ : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable
      (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) volume A₀ B₀ :=
  (continuous_integral_diskInd_mul r A₁ B₁ hg).intervalIntegrable A₀ B₀

private noncomputable def diskPhi (ρ θ u w : ℝ) : ℝ :=
  ρ * (u * Real.cos θ + Real.sqrt (1 - u ^ 2) * w * Real.sin θ)

private noncomputable def diskCosAngle (ρ θ : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1,
    ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ θ u w)

private lemma diskCosAngle_zero (ρ : ℝ) : diskCosAngle ρ 0 = diskRadial ρ := by
  unfold diskCosAngle diskRadial diskPhi
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma diskCosAngle_eq_diskRadial (ρ θ : ℝ) : diskCosAngle ρ θ = diskRadial ρ := by
  let A : ℝ → ℝ → ℝ → ℝ := fun τ u w =>
    -Real.sin (diskPhi ρ τ u w) *
      (ρ * (-u * Real.sqrt (1 - u ^ 2) * Real.sin τ + (1 - u ^ 2) * w * Real.cos τ))
  let innerG : ℝ → ℝ → ℝ := fun τ u =>
    ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ τ u w)
  let innerG' : ℝ → ℝ → ℝ := fun τ u =>
    ∫ w in (-1 : ℝ)..1, A τ u w
  have hcont_innerG : Continuous (Function.uncurry innerG) := by
    change Continuous (fun p : ℝ × ℝ =>
      ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - p.2 ^ 2) * Real.cos (diskPhi ρ p.1 p.2 w))
    refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
      (fun q : (ℝ × ℝ) × ℝ => Real.sqrt (1 - q.1.2 ^ 2) * Real.cos (diskPhi ρ q.1.1 q.1.2 q.2)) ?_
    dsimp [diskPhi]
    fun_prop
  have hcont_innerG' : Continuous (Function.uncurry innerG') := by
    change Continuous (fun p : ℝ × ℝ => ∫ w in (-1 : ℝ)..1, A p.1 p.2 w)
    refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
      (fun q : (ℝ × ℝ) × ℝ => A q.1.1 q.1.2 q.2) ?_
    dsimp [A, diskPhi]
    fun_prop
  have hderiv_inner : ∀ τ : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun x => innerG x u) (innerG' τ u) τ := by
    intro τ u hu
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_eq : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
      Real.mul_self_sqrt h1u
    let F : ℝ → ℝ → ℝ := fun x w => Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ x u w)
    let F' : ℝ → ℝ → ℝ := fun x w => A x u w
    have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by dsimp [F, diskPhi]; fun_prop
    have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by dsimp [F', A, diskPhi]; fun_prop
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := univ) (bound := fun _ => 2 * |ρ| + 1) univ_mem
      (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
      ((hcontF τ).intervalIntegrable _ _)
      (hcontF' τ).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
    · refine ae_of_all _ fun w hw x _ => ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
      have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
      simp only [F', A, Real.norm_eq_abs, abs_mul, abs_neg]
      have hsin1 : |Real.sin (diskPhi ρ x u w)| ≤ 1 := Real.abs_sin_le_one _
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
      have hsq1 : Real.sqrt (1 - u ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one u
      have h1u_le : |1 - u ^ 2| ≤ 1 := by
        rw [abs_of_nonneg h1u]
        nlinarith [sq_nonneg u]
      have hterm1 : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_one_of_le_one
          (mul_le_one_of_le_one hu_abs (Real.sqrt_nonneg _) hsq1)
          (abs_nonneg _) (Real.abs_sin_le_one _)
      have hterm2 : |(1 - u ^ 2) * w * Real.cos x| ≤ 1 := by
        rw [abs_mul, abs_mul]
        exact mul_le_one_of_le_one
          (mul_le_one_of_le_one h1u_le (abs_nonneg _) hw_abs)
          (abs_nonneg _) (Real.abs_cos_le_one _)
      have hsum : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hprod1 : |ρ| *
          |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 * |ρ| := by
        nlinarith [abs_nonneg ρ]
      have hprod2 : |Real.sin (diskPhi ρ x u w)| *
          (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) ≤
          2 * |ρ| := by
        calc
          |Real.sin (diskPhi ρ x u w)| *
              (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|)
            ≤ 1 * (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) :=
              mul_le_mul_of_nonneg_right hsin1 (by positivity)
          _ ≤ 2 * |ρ| := by linarith
      linarith
    · refine ae_of_all _ fun w _ x _ => ?_
      dsimp [F, F', A, diskPhi]
      have hd1 : HasDerivAt (fun y : ℝ => u * Real.cos y) (u * (-Real.sin x)) x :=
        (Real.hasDerivAt_cos x).const_mul u
      have hd2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - u ^ 2) * w * Real.sin y)
          (Real.sqrt (1 - u ^ 2) * w * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul (Real.sqrt (1 - u ^ 2) * w)
      have hd_phi : HasDerivAt
          (fun y : ℝ => ρ * (u * Real.cos y + Real.sqrt (1 - u ^ 2) * w * Real.sin y))
          (ρ * (u * (-Real.sin x) + Real.sqrt (1 - u ^ 2) * w * Real.cos x)) x :=
        (hd1.add hd2).const_mul ρ
      convert hd_phi.cos.const_mul (Real.sqrt (1 - u ^ 2)) using 1
      set sq := Real.sqrt (1 - u ^ 2)
      have h1u_eq : 1 - u ^ 2 = sq * sq := hsq_eq.symm
      rw [h1u_eq]
      ring
  have hderiv_G : ∀ τ : ℝ, HasDerivAt (diskCosAngle ρ) 0 τ := by
    intro τ
    have hd_outer : HasDerivAt (diskCosAngle ρ) (∫ u in (-1 : ℝ)..1, innerG' τ u) τ := by
      change HasDerivAt (fun x : ℝ => ∫ u in (-1 : ℝ)..1, innerG x u)
        (∫ u in (-1 : ℝ)..1, innerG' τ u) τ
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := innerG) (F' := innerG')
        (s := univ) (bound := fun _ => 4 * |ρ| + 2) univ_mem
        (Eventually.of_forall fun x =>
          (hcont_innerG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hcont_innerG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (hcont_innerG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        ?_ (intervalIntegrable_const (μ := volume)) ?_).2
      · refine ae_of_all _ fun u hu x _ => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
        have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [huIcc.1, huIcc.2]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
          (C := 2 * |ρ| + 1) (f := fun w => A x u w) ?_
        · have hlen : |(1 : ℝ) - -1| = 2 := by norm_num
          rw [hlen] at hle
          simpa [innerG', Real.norm_eq_abs] using (hle.trans (by linarith))
        · intro w hw
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
          have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
          simp only [A, Real.norm_eq_abs, abs_mul, abs_neg]
          have hsin1 : |Real.sin (diskPhi ρ x u w)| ≤ 1 := Real.abs_sin_le_one _
          have hu_abs : |u| ≤ 1 := abs_le.mpr huIcc
          have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
          have hsq1 : Real.sqrt (1 - u ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one u
          have h1u_le : |1 - u ^ 2| ≤ 1 := by
            rw [abs_of_nonneg h1u]
            nlinarith [sq_nonneg u]
          have hterm1 : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_one_of_le_one
              (mul_le_one_of_le_one hu_abs (Real.sqrt_nonneg _) hsq1)
              (abs_nonneg _) (Real.abs_sin_le_one _)
          have hterm2 : |(1 - u ^ 2) * w * Real.cos x| ≤ 1 := by
            rw [abs_mul, abs_mul]
            exact mul_le_one_of_le_one
              (mul_le_one_of_le_one h1u_le (abs_nonneg _) hw_abs)
              (abs_nonneg _) (Real.abs_cos_le_one _)
          have hsum : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 :=
            (abs_add_le _ _).trans (by linarith)
          have hprod1 : |ρ| *
              |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 * |ρ| := by
            nlinarith [abs_nonneg ρ]
          have hprod2 : |Real.sin (diskPhi ρ x u w)| *
              (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) ≤
              2 * |ρ| := by
            calc
              |Real.sin (diskPhi ρ x u w)| *
                  (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|)
                ≤ 1 * (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) :=
                  mul_le_mul_of_nonneg_right hsin1 (by positivity)
              _ ≤ 2 * |ρ| := by linarith
          linarith
      · refine ae_of_all _ fun u hu x _ => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        exact hderiv_inner x u ⟨le_of_lt hu.1, hu.2⟩
    suffices hzero : ∫ u in (-1 : ℝ)..1, innerG' τ u = 0 by
      rwa [hzero] at hd_outer
    let P : ℝ → ℝ → ℝ := fun u w => (1 - u ^ 2) * w * Real.cos (diskPhi ρ τ u w)
    let P_u : ℝ → ℝ → ℝ := fun u w =>
      -2 * u * w * Real.cos (diskPhi ρ τ u w) -
        ρ * (1 - u ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ u w) +
        ρ * u * Real.sqrt (1 - u ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ u w)
    let Q : ℝ → ℝ → ℝ := fun u w => u * (w ^ 2 - 1) * Real.cos (diskPhi ρ τ u w)
    let Q_w : ℝ → ℝ → ℝ := fun u w =>
      2 * u * w * Real.cos (diskPhi ρ τ u w) -
        u * (w ^ 2 - 1) * Real.sin (diskPhi ρ τ u w) * (ρ * Real.sqrt (1 - u ^ 2) * Real.sin τ)
    let H : ℝ → ℝ := fun u => ∫ w in (-1 : ℝ)..1, P u w
    have hH_cont : Continuous H := by
      refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ => P p.1 p.2) ?_
      dsimp [P, diskPhi]
      fun_prop
    have hG'_int : IntervalIntegrable (innerG' τ) volume (-1 : ℝ) 1 :=
      intervalIntegrable_vol (hcont_innerG'.comp (continuous_const.prodMk continuous_id)) _ _
    have hH_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt H (innerG' τ u) u := by
      intro u hu
      have hQw_zero : ∫ w in (-1 : ℝ)..1, Q_w u w = 0 := by
        have hQ_deriv : ∀ w ∈ uIcc (-1 : ℝ) 1, HasDerivAt (Q u) (Q_w u w) w := by
          intro w _
          dsimp [Q, Q_w, diskPhi]
          have hd_w2 : HasDerivAt (fun y : ℝ => u * (y ^ 2 - 1)) (2 * u * w) w := by
            convert ((hasDerivAt_pow 2 w).sub_const 1).const_mul u using 1
            ring
          have hd_lin : HasDerivAt
              (fun y : ℝ => ρ * (u * Real.cos τ + Real.sqrt (1 - u ^ 2) * y * Real.sin τ))
              (ρ * Real.sqrt (1 - u ^ 2) * Real.sin τ) w := by
            have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - u ^ 2) * y * Real.sin τ)
                (Real.sqrt (1 - u ^ 2) * Real.sin τ) w := by
              convert ((hasDerivAt_id' w).const_mul (Real.sqrt (1 - u ^ 2))).mul_const (Real.sin τ)
                using 1
              ring
            convert (h1.const_add (u * Real.cos τ)).const_mul ρ using 1
            ring
          convert hd_w2.mul hd_lin.cos using 1
          ring
        have hQw_int : IntervalIntegrable (Q_w u) volume (-1 : ℝ) 1 :=
          (by dsimp [Q_w, diskPhi]; fun_prop : Continuous (Q_w u)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hQw_int]
        dsimp [Q]
        ring
      have hPu_eq : innerG' τ u = ∫ w in (-1 : ℝ)..1, P_u u w := by
        have hPu_int : IntervalIntegrable (P_u u) volume (-1 : ℝ) 1 :=
          (by dsimp [P_u, diskPhi]; fun_prop : Continuous (P_u u)).intervalIntegrable _ _
        have hQw_int : IntervalIntegrable (Q_w u) volume (-1 : ℝ) 1 :=
          (by dsimp [Q_w, diskPhi]; fun_prop : Continuous (Q_w u)).intervalIntegrable _ _
        have hsum_eq : innerG' τ u = ∫ w in (-1 : ℝ)..1, (P_u u w + Q_w u w) := by
          dsimp [innerG']
          refine intervalIntegral.integral_congr fun w _ => ?_
          dsimp [A, P_u, Q_w]
          ring
        rw [hsum_eq, intervalIntegral.integral_add hPu_int hQw_int, hQw_zero, add_zero]
      rw [hPu_eq]
      have hcontP : ∀ x : ℝ, Continuous (fun w => P x w) := fun x => by
        dsimp [P, diskPhi]; fun_prop
      have hcontPu : Continuous (P_u u) := by dsimp [P_u, diskPhi]; fun_prop
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Ioo (-1 : ℝ) 1) (bound := fun _ => 2 + 2 * |ρ|) (Ioo_mem_nhds hu.1 hu.2)
        (Eventually.of_forall fun x => (hcontP x).aestronglyMeasurable)
        ((hcontP u).intervalIntegrable _ _)
        hcontPu.aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
      · refine ae_of_all _ fun w hw x hx => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
        have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
        have hxIcc : x ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hxIcc.1, hxIcc.2]
        simp only [P_u, Real.norm_eq_abs]
        have hx_abs : |x| ≤ 1 := abs_le.mpr hxIcc
        have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
        have hw2_abs : |w ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg w)]
          nlinarith [hwIcc.1, hwIcc.2]
        have h1x_le : |1 - x ^ 2| ≤ 1 := by
          rw [abs_of_nonneg h1x]
          nlinarith [sq_nonneg x]
        have hsq1 : Real.sqrt (1 - x ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one x
        have ht1 : |-2 * x * w * Real.cos (diskPhi ρ τ x w)| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          have hm : |x| * |w| * |Real.cos (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one (mul_le_one_of_le_one hx_abs (abs_nonneg _) hw_abs)
              (abs_nonneg _) (Real.abs_cos_le_one _)
          linarith
        have ht2 : |ρ * (1 - x ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ x w)| ≤ |ρ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have hm : |1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one
              (mul_le_one_of_le_one
                (mul_le_one_of_le_one h1x_le (abs_nonneg _) hw_abs)
                (abs_nonneg _) (Real.abs_cos_le_one _))
              (abs_nonneg _) (Real.abs_sin_le_one _)
          calc
            |ρ| * |1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)| =
                |ρ| * (|1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)|) := by ring
            _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg ρ)
            _ = |ρ| := mul_one _
        have ht3 :
            |ρ * x * Real.sqrt (1 - x ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ x w)| ≤
              |ρ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hm :
              |x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one
              (mul_le_one_of_le_one
                (mul_le_one_of_le_one
                  (mul_le_one_of_le_one hx_abs (Real.sqrt_nonneg _) hsq1)
                  (abs_nonneg _) hw2_abs)
                (abs_nonneg _) (Real.abs_sin_le_one _))
              (abs_nonneg _) (Real.abs_sin_le_one _)
          calc
            |ρ| * |x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)| =
              |ρ| * (|x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)|) := by ring
            _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg ρ)
            _ = |ρ| := mul_one _
        have hsub_add := (abs_add_le
          (-2 * x * w * Real.cos (diskPhi ρ τ x w) -
            ρ * (1 - x ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ x w))
          (ρ * x * Real.sqrt (1 - x ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ x w))).trans
          (add_le_add (abs_sub _ _) le_rfl)
        linarith
      · refine ae_of_all _ fun w _ x hx => ?_
        have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1x)
        have hsq_eq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt h1x)
        dsimp [P, P_u, diskPhi]
        have hd_poly : HasDerivAt (fun y : ℝ => (1 - y ^ 2) * w) (-2 * x * w) x := by
          convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).mul_const w using 1
          ring
        have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
            ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := by
          have hp : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
            convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
            ring
          exact hp.sqrt (ne_of_gt h1x)
        have hd_phi : HasDerivAt
            (fun y : ℝ => ρ * (y * Real.cos τ + Real.sqrt (1 - y ^ 2) * w * Real.sin τ))
            (ρ * (Real.cos τ + ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) * w * Real.sin τ)) x := by
          have h1 : HasDerivAt (fun y : ℝ => y * Real.cos τ) (Real.cos τ) x := by
            simpa using (hasDerivAt_id x).mul_const (Real.cos τ)
          have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2) * w * Real.sin τ)
              (((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) * w * Real.sin τ) x :=
            (hd_sqrt.mul_const w).mul_const (Real.sin τ)
          exact (h1.add h2).const_mul ρ
        convert hd_poly.mul hd_phi.cos using 1
        field_simp [hsq_ne]
        set sq := Real.sqrt (1 - x ^ 2)
        have h1x_eq : 1 - x ^ 2 = sq ^ 2 := hsq_eq.symm
        rw [h1x_eq]
        ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 : ℝ) ≤ 1) hH_cont.continuousOn hH_deriv hG'_int
    rw [hftc]
    dsimp [H, P]
    norm_num
  have hftc_θ : ∫ _s in (0 : ℝ)..θ, (0 : ℝ) = diskCosAngle ρ θ - diskCosAngle ρ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv_G s) (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_zero] at hftc_θ
  linarith [diskCosAngle_zero ρ]

private lemma exists_polar_coords (a b : ℝ) :
    ∃ θ : ℝ, Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ = b := by
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hρ : ρ = 0
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact ⟨0, by simp [hρ, ha], by simp [hρ, hb]⟩
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
    set s : ℝ := b / ρ
    set c : ℝ := a / ρ
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      field_simp [hρ]
      linarith
    have hs_le : -1 ≤ s ∧ s ≤ 1 := by
      rw [← abs_le]
      have hsq : s ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg c]
      simpa using Real.sqrt_le_sqrt hsq
    set φ : ℝ := Real.arcsin s
    have hsinφ : Real.sin φ = s := Real.sin_arcsin hs_le.1 hs_le.2
    have hcosφ : Real.cos φ = |c| := by
      rw [Real.cos_arcsin]
      have : 1 - s ^ 2 = c ^ 2 := by linarith
      rw [this, Real.sqrt_sq_eq_abs]
    by_cases hc : 0 ≤ c
    · refine ⟨φ, ?_, ?_⟩
      · rw [hcosφ, abs_of_nonneg hc]
        dsimp [c]
        field_simp [hρ]
      · rw [hsinφ]
        dsimp [s]
        field_simp [hρ]
    · push Not at hc
      refine ⟨Real.pi - φ, ?_, ?_⟩
      · rw [Real.cos_pi_sub, hcosφ, abs_of_neg hc, neg_neg]
        dsimp [c]
        field_simp [hρ]
      · rw [Real.sin_pi_sub, hsinφ]
        dsimp [s]
        field_simp [hρ]

private lemma unit_disk_sin_integral_zero (a b : ℝ) :
    (∫ u in (-1 : ℝ)..1,
      ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) = 0 := by
  let f : ℝ → ℝ := fun u =>
    ∫ w in (-1 : ℝ)..1,
      Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)
  have hf_inner : ∀ u : ℝ, f u =
      Real.sqrt (1 - u ^ 2) * Real.sin (a * u) *
        (∫ w in (-1 : ℝ)..1, Real.cos (b * Real.sqrt (1 - u ^ 2) * w)) := by
    intro u
    dsimp [f]
    have hexp : (fun w : ℝ =>
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) =
        fun w : ℝ =>
          (Real.sqrt (1 - u ^ 2) * Real.sin (a * u) *
            Real.cos (b * Real.sqrt (1 - u ^ 2) * w)) +
          (Real.sqrt (1 - u ^ 2) * Real.cos (a * u) *
            Real.sin (b * Real.sqrt (1 - u ^ 2) * w)) := by
      ext w
      rw [Real.sin_add]
      ring
    rw [hexp, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hodd_w : ∫ w in (-1 : ℝ)..1, Real.sin (b * Real.sqrt (1 - u ^ 2) * w) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := 1) (fun w : ℝ => Real.sin (b * Real.sqrt (1 - u ^ 2) * w))
      simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at hneg
      linarith
    rw [hodd_w, mul_zero, add_zero]
  have hf_odd : ∀ u : ℝ, f (-u) = -f u := by
    intro u
    rw [hf_inner (-u), hf_inner u]
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [hsq, mul_neg, Real.sin_neg]
    ring
  change ∫ u in (-1 : ℝ)..1, f u = 0
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at hneg
  have hcongr : ∫ u in (-1 : ℝ)..1, f (-u) = -(∫ u in (-1 : ℝ)..1, f u) := by
    have : (fun u : ℝ => f (-u)) = fun u : ℝ => -f u := funext hf_odd
    rw [this, intervalIntegral.integral_neg]
  linarith

/-- **2D Disk Fourier Transform Factorization:** On any box `[A₀, B₀] × [A₁, B₁]` containing
`[-r, r]²` (`r > 0`), the iterated 1D `intervalIntegral` of `diskInd r z₀ z₁ * exp(-i(ω₀ z₀ + ω₁ z₁))`
evaluates cleanly to `r² * diskRadial (r * √(ω₀² + ω₁²))`. -/
theorem disk_fourier_box_eq {r A₀ B₀ A₁ B₁ ω₀ ω₁ : ℝ}
    (hr : 0 < r) (hA₀ : A₀ ≤ -r) (hB₀ : r ≤ B₀) (hA₁ : A₁ ≤ -r) (hB₁ : r ≤ B₁) :
    (∫ z₀ in A₀..B₀, ∫ z₁ in A₁..B₁,
      (diskInd r z₀ z₁ : ℂ) * Complex.exp (-Complex.I * ((ω₀ * z₀ + ω₁ * z₁ : ℝ) : ℂ))) =
      ((r ^ 2 * diskRadial (r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2)) : ℝ) : ℂ) := by
  let g : ℝ × ℝ → ℂ := fun p => Complex.exp (-Complex.I * ((ω₀ * p.1 + ω₁ * p.2 : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  let inner_scaled : ℝ → ℂ := fun z₀ =>
    Real.sqrt (r ^ 2 - z₀ ^ 2) •
      ∫ w in (-1 : ℝ)..1, g (z₀, Real.sqrt (r ^ 2 - z₀ ^ 2) * w)
  have hinner_cont : Continuous inner_scaled := by
    have hs : Continuous (fun z₀ : ℝ => Real.sqrt (r ^ 2 - z₀ ^ 2)) := by fun_prop
    have hp : Continuous (fun p : ℝ × ℝ => g (p.1, Real.sqrt (r ^ 2 - p.1 ^ 2) * p.2)) :=
      hg_cont.comp (continuous_fst.prodMk ((hs.comp continuous_fst).mul continuous_snd))
    exact hs.smul (continuous_parametric_intervalIntegral (-1 : ℝ) 1 _ hp)
  have hslice : (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
      (Icc (-r) r).indicator inner_scaled := by
    ext z₀
    by_cases hz : z₀ ∈ Icc (-r) r
    · rw [indicator_of_mem hz]
      have hz2 : z₀ ^ 2 ≤ r ^ 2 := by
        have habs : |z₀| ≤ r := abs_le.mpr hz
        have := mul_self_le_mul_self (abs_nonneg z₀) habs
        simpa [← sq, sq_abs] using this
      set s : ℝ := Real.sqrt (r ^ 2 - z₀ ^ 2)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
      have hs_le_r : s ≤ r := by
        have : r ^ 2 - z₀ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg z₀]
        simpa [Real.sqrt_sq (le_of_lt hr)] using Real.sqrt_le_sqrt this
      have hind_eq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          (Icc (-s) s).indicator (fun z₁ => g (z₀, z₁)) := by
        ext z₁
        unfold diskInd
        have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s) s := by
          rw [mem_Icc, ← abs_le]
          constructor
          · intro h
            have hsq : z₁ ^ 2 ≤ s ^ 2 := by linarith
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
          · intro h
            have hsq : z₁ ^ 2 ≤ s ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg z₁) h
              simpa [← sq, sq_abs] using this
            linarith
        by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
        · simp [hm, indicator_of_mem (hiff.mp hm)]
        · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
      rw [intervalIntegral.integral_congr fun z₁ _ => congrFun hind_eq z₁,
        integral_indicator_Icc_of_sub (by linarith) (by linarith) (by linarith)
          (g := fun z₁ => g (z₀, z₁)) (by fun_prop)]
      have hsc := (intervalIntegral.smul_integral_comp_mul_left
        (a := (-1 : ℝ)) (b := 1) (fun z₁ => g (z₀, z₁)) s).symm
      simpa [inner_scaled, s] using hsc
    · rw [indicator_of_notMem hz]
      have hz2 : r ^ 2 < z₀ ^ 2 := by
        have habs : r < |z₀| := not_le.mp (fun h => hz (abs_le.mp h))
        have := mul_self_lt_mul_self (le_of_lt hr) habs
        simpa [← sq, sq_abs] using this
      have hzero : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = fun _ => 0 := by
        ext z₁
        unfold diskInd
        have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
        simp [hgt]
      rw [hzero, intervalIntegral.integral_zero]
  change (∫ z₀ in A₀..B₀, ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = _
  rw [intervalIntegral.integral_congr fun z₀ _ => congrFun hslice z₀,
    integral_indicator_Icc_of_sub hA₀ (by linarith) hB₀ hinner_cont]
  have hsc_outer := (intervalIntegral.smul_integral_comp_mul_left
    (a := (-1 : ℝ)) (b := 1) inner_scaled r).symm
  simp only [mul_neg, mul_one] at hsc_outer
  rw [hsc_outer]
  have hsqrt_scale : ∀ u : ℝ, Real.sqrt (r ^ 2 - (r * u) ^ 2) = r * Real.sqrt (1 - u ^ 2) := by
    intro u
    have : r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
  set a : ℝ := r * ω₀
  set b : ℝ := r * ω₁
  have hexp_euler : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (θ : ℂ)) =
        ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    have hid : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hid, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hinner_rewrite : ∀ u : ℝ, inner_scaled (r * u) =
      r • (((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
        Complex.I * ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) := by
    intro u
    dsimp [inner_scaled, g]
    rw [hsqrt_scale u, Complex.ofReal_mul, mul_assoc ((r : ℂ)),
      ← intervalIntegral.integral_const_mul]
    have hcongr : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((ω₀ * (r * u) + ω₁ * (r * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))) =
        (∫ w in (-1 : ℝ)..1,
          (((Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt (1 - u ^ 2) *
              Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      have harg : ω₀ * (r * u) + ω₁ * (r * Real.sqrt (1 - u ^ 2) * w) =
          a * u + b * Real.sqrt (1 - u ^ 2) * w := by dsimp [a, b]; ring
      rw [harg, hexp_euler]
      push_cast
      ring
    rw [hcongr]
    have hc_int : IntervalIntegrable
        (fun w : ℝ => Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_int : IntervalIntegrable
        (fun w : ℝ => Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc_c : IntervalIntegrable
        (fun w : ℝ => ((Real.sqrt (1 - u ^ 2) *
          Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_c : IntervalIntegrable
        (fun w : ℝ => Complex.I * ((Real.sqrt (1 - u ^ 2) *
          Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc_comm : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hc_int
    have hs_comm : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hs_int
    rw [intervalIntegral.integral_sub hc_c hs_c, intervalIntegral.integral_const_mul,
      hc_comm, hs_comm]
  have houter_congr : (∫ u in (-1 : ℝ)..1, inner_scaled (r * u)) =
      r • (((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
        Complex.I * ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) := by
    have hfun : (fun u : ℝ => inner_scaled (r * u)) = fun u : ℝ =>
        r • (((∫ w in (-1 : ℝ)..1,
            Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
          Complex.I * ((∫ w in (-1 : ℝ)..1,
            Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) :=
      funext hinner_rewrite
    rw [hfun, intervalIntegral.integral_smul]
    congr 1
    have hfc_cont : Continuous (fun u : ℝ => ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w)) :=
      continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ =>
          Real.sqrt (1 - p.1 ^ 2) * Real.cos (a * p.1 + b * Real.sqrt (1 - p.1 ^ 2) * p.2))
        (by fun_prop)
    have hfs_cont : Continuous (fun u : ℝ => ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) :=
      continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ =>
          Real.sqrt (1 - p.1 ^ 2) * Real.sin (a * p.1 + b * Real.sqrt (1 - p.1 ^ 2) * p.2))
        (by fun_prop)
    have hfc_int : IntervalIntegrable _ volume (-1 : ℝ) 1 := intervalIntegrable_vol hfc_cont (-1) 1
    have hfs_int : IntervalIntegrable _ volume (-1 : ℝ) 1 := intervalIntegrable_vol hfs_cont (-1) 1
    have hfc_c : IntervalIntegrable
        (fun u : ℝ => ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 :=
      (Complex.continuous_ofReal.comp hfc_cont).intervalIntegrable _ _
    have hfs_c : IntervalIntegrable
        (fun u : ℝ => Complex.I * ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 :=
      ((Complex.continuous_ofReal.comp hfs_cont).intervalIntegrable _ _).const_mul Complex.I
    have hfc_comm : (∫ u in (-1 : ℝ)..1,
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hfc_int
    have hfs_comm : (∫ u in (-1 : ℝ)..1,
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hfs_int
    rw [intervalIntegral.integral_sub hfc_c hfs_c, intervalIntegral.integral_const_mul,
      hfc_comm, hfs_comm]
  rw [houter_congr, unit_disk_sin_integral_zero a b]
  obtain ⟨θ, hθa, hθb⟩ := exists_polar_coords a b
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hcos_eq : (∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
      Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w)) =
      diskCosAngle ρ θ := by
    unfold diskCosAngle diskPhi
    refine intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun w _ => ?_
    congr 2
    calc
      a * u + b * Real.sqrt (1 - u ^ 2) * w =
          (ρ * Real.cos θ) * u + (ρ * Real.sin θ) * Real.sqrt (1 - u ^ 2) * w := by
        rw [hθa, hθb]
      _ = ρ * (u * Real.cos θ + Real.sqrt (1 - u ^ 2) * w * Real.sin θ) := by ring
  have hρ_eq : ρ = r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2) := by
    dsimp [ρ, a, b]
    have : (r * ω₀) ^ 2 + (r * ω₁) ^ 2 = r ^ 2 * (ω₀ ^ 2 + ω₁ ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
  rw [hcos_eq, diskCosAngle_eq_diskRadial, hρ_eq, Complex.real_smul]
  push_cast
  rw [Complex.real_smul]
  ring

end
/-! ### Upstream module `Erdos989/LowerBound.lean` -/

/-!
# Beck's (1987, Theorem 2A) Universal `R^(1/4)` Planar Circle Discrepancy Lower Bound

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves `Erdos989.beck_1987_lower_bound` unconditionally on stock Mathlib with zero custom axioms
and zero `L²(ℝ²)` Plancherel imports via a finite periodic Fourier box argument on `[-2L, 2L]²`
(`L = ⌈R⁶⌉₊`, mode grid `[-8L, 8L]²`):
1. **Discrete Cassels–Montgomery Fejér Lower Bound (`sum_norm_sq_phiMode_ge`):** Weighting the
   point-set Fourier coefficients `phiMode L P m` on `modeBox (8 * L_nat)` by 2D discrete Fejér
   tent weights yields `∑ m ∈ modeBox (8 * L_nat), ‖phiMode L P m‖² ≥ 16 L² + 2 #P ≥ 16 L²` for
   *every* finite set `P` regardless of cardinality or clustering.
2. **Finite-Sum Bessel Inequality (`bessel_boxInt_le`):** Elementary `L²([-2L, 2L]²)` expansion
   `0 ≤ ∬ ‖f - ∑_{m ∈ S} c_m e_m‖²` bounds `∑_{m ∈ S} ‖c_m‖² ≤ ∬ f²` for any bounded strongly
   measurable `f : ℝ → ℝ → ℝ`.
3. **9-Shift Periodic Disk Factorization & Frame Contradiction (`beck_1987_lower_bound`):** The
   9-shift periodic discrepancy `perDisc L r P` factors each mode cleanly as
   `c_m(perDisc L r P) = r² * diskRadial (omegaNorm L m * r) * phiMode L P m`, agrees verbatim with
   `#(A ∩ closedBall x r) - π r²` on the interior `[-(2L - 2R), 2L - 2R]²`, and is bounded by
   `10 π R² + 9 B` on the thin `32 L R` boundary frame. Integrating the finite mode sum over
   `r ∈ [R / 2, R]` against `exists_dyadic_radial_integral_lower` forces a contradiction at
   `L = ⌈R⁶⌉₊` whenever uniform discrepancy `< c R^(1/4)` is assumed.
-/

section

open _root_.Set _root_.Filter _root_.MeasureTheory _root_.intervalIntegral
private lemma intervalIntegrable_vol_v1 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private lemma intervalIntegrable_sum_finset {ι E : Type*}
    [NormedAddCommGroup E] {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i₀ s hi₀ ih =>
    have h1 := hf i₀ (Finset.mem_insert_self i₀ s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1
    ext x
    exact Finset.sum_insert hi₀

private lemma intervalIntegral_sum_finset {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h1 : IntervalIntegrable (f i₀) volume a b := hf i₀ (Finset.mem_insert_self i₀ s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_sum_finset s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcongr : (∫ x in a..b, ∑ i ∈ insert i₀ s, f i x) =
        ∫ x in a..b, (f i₀ x + ∑ i ∈ s, f i x) :=
      intervalIntegral.integral_congr fun x _ => Finset.sum_insert hi₀
    rw [hcongr, intervalIntegral.integral_add h1 h2,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re :=
  map_sum Complex.reCLM g s

private noncomputable def mkPlane (x₀ x₁ : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]

@[simp]
private lemma mkPlane_zero (x₀ x₁ : ℝ) : mkPlane x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma mkPlane_one (x₀ x₁ : ℝ) : mkPlane x₀ x₁ 1 = x₁ := rfl

private lemma mem_closedBall_iff_sq {y x : Plane} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.closedBall x r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  have hrad_nonneg : 0 ≤ (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by positivity
  have hsym : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by ring
  rw [hsym] at hrad_nonneg ⊢
  constructor
  · intro hle
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rwa [Real.mul_self_sqrt hrad_nonneg, ← sq] at hsq
  · intro hle
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt hle

/-! ### Part 1: Complex Circle Exponentials & Discrete Cassels–Montgomery Fejér Bound -/

private noncomputable def expI (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

private lemma expI_zero : expI 0 = 1 := by
  simp [expI]

private lemma expI_add (α β : ℝ) : expI (α + β) = expI α * expI β := by
  unfold expI
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma expI_euler (θ : ℝ) :
    expI θ = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  unfold expI
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma conj_expI (θ : ℝ) : (starRingEnd ℂ) (expI θ) = expI (-θ) := by
  rw [expI_euler θ, expI_euler (-θ), Real.cos_neg, Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  have hsq : ‖expI θ‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, expI_euler]
    have hre : (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I).re = Real.cos θ := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    have him : (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I).im = Real.sin θ := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hn : 0 ≤ ‖expI θ‖ := norm_nonneg _
  nlinarith

private lemma expI_two_pi_int (n : ℤ) : expI (2 * Real.pi * (n : ℝ)) = 1 := by
  rw [expI_euler]
  have harg : 2 * Real.pi * (n : ℝ) = 0 + (n : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_periodic.int_mul n 0, Real.sin_periodic.int_mul n 0,
    Real.cos_zero, Real.sin_zero]
  simp

private lemma continuous_expI_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : Continuous g) : Continuous (fun x => expI (g x)) := by
  unfold expI
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hg))

private lemma integral_expI_mode {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ x in (-2 * L)..(2 * L), expI (2 * Real.pi * (k : ℝ) * x / (4 * L))) =
      if k = 0 then ((4 * L : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, expI_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    set ω : ℝ := 2 * Real.pi * (k : ℝ) / (4 * L)
    have hω_ne : ω ≠ 0 := by
      dsimp [ω]
      have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have h4L : 4 * L ≠ 0 := by linarith
      exact div_ne_zero (mul_ne_zero (by positivity) hk_real) h4L
    have hc_ne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne)
    have hcongr : (fun x : ℝ => expI (2 * Real.pi * (k : ℝ) * x / (4 * L))) =
        fun x : ℝ => Complex.exp ((Complex.I * (ω : ℂ)) * (x : ℂ)) := by
      ext x
      unfold expI
      congr 1
      dsimp [ω]
      push_cast
      ring
    rw [hcongr, integral_exp_mul_complex hc_ne]
    have hend : Complex.exp ((Complex.I * (ω : ℂ)) * ((2 * L : ℝ) : ℂ)) =
        Complex.exp ((Complex.I * (ω : ℂ)) * ((-2 * L : ℝ) : ℂ)) := by
      have h1 : Complex.exp ((Complex.I * (ω : ℂ)) * ((2 * L : ℝ) : ℂ)) =
          expI (Real.pi * (k : ℝ)) := by
        unfold expI
        congr 1
        dsimp [ω]
        have h4L : (4 * L : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL)]
        ring
      have h2 : Complex.exp ((Complex.I * (ω : ℂ)) * ((-2 * L : ℝ) : ℂ)) =
          expI (-(Real.pi * (k : ℝ))) := by
        unfold expI
        congr 1
        dsimp [ω]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL)]
        ring
      have hsplit_eq : expI (Real.pi * (k : ℝ)) = expI (-(Real.pi * (k : ℝ))) := by
        conv_lhs =>
          rw [show Real.pi * (k : ℝ) = -(Real.pi * (k : ℝ)) + 2 * Real.pi * (k : ℝ) by ring]
        rw [expI_add, expI_two_pi_int k, mul_one]
      rw [h1, h2, hsplit_eq]
    rw [hend, sub_self, zero_div]

private lemma Icc_neg_succ_succ (N : ℕ) :
    Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-((N + 1 : ℕ) : ℤ))
        (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_symm_range (f : ℤ → ℂ) :
    ∀ N : ℕ,
      (∑ i ∈ Finset.range N, f ((i : ℤ) + 1)) + f 0 +
        (∑ i ∈ Finset.range N, f (-((i : ℤ) + 1))) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Icc_neg_succ_succ N]
    have hnot1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, ← sum_Icc_symm_range f N]
    have hp : ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hp]
    ring

private lemma sum_range_sub_eq_range (f : ℤ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, f ((N : ℤ) - (j : ℤ))) =
      ∑ i ∈ Finset.range N, f ((i : ℤ) + 1) := by
  rw [← Finset.sum_range_reflect (fun i => f ((i : ℤ) + 1)) N]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

private lemma sum_range_sub_eq_range_neg (f : ℤ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, f ((k : ℤ) - (N : ℤ))) =
      ∑ i ∈ Finset.range N, f (-((i : ℤ) + 1)) := by
  rw [← Finset.sum_range_reflect (fun i => f (-((i : ℤ) + 1))) N]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  omega

private lemma sum_range_sub_range_eq_fejer (f : ℤ → ℂ) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((k : ℤ) - (j : ℤ))) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have hsplit : (∑ x ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), f ((x : ℤ) - (j : ℤ))) =
        (∑ x ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((x : ℤ) - (j : ℤ))) +
          ∑ x ∈ Finset.range N, f ((x : ℤ) - (N : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_range_succ _ N
    rw [hsplit, Finset.sum_range_succ (fun j => f ((N : ℤ) - (j : ℤ))) N, sub_self,
      sum_range_sub_range_eq_fejer f N, sum_range_sub_eq_range f N,
      sum_range_sub_eq_range_neg f N]
    rw [Icc_neg_succ_succ N]
    have hnot1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hzero1 : (((N + 1 : ℕ) : ℝ) - |Int.cast (-Nat.cast (N + 1))|) = 0 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      ring
    have hzero2 : (((N + 1 : ℕ) : ℝ) - |Int.cast (Nat.cast (N + 1))|) = 0 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [hzero1, hzero2]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    have hstep_sum : (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((((N + 1 : ℕ) : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m) =
        (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m) +
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [hstep_sum, ← sum_Icc_symm_range f N]
    ring

private noncomputable def fejerW1 (N : ℕ) (m : ℤ) : ℝ :=
  1 - |(m : ℝ)| / (N : ℝ)

private noncomputable def fejerW2 (N : ℕ) (m : ℤ × ℤ) : ℝ :=
  fejerW1 N m.1 * fejerW1 N m.2

private def modeBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma fejerW1_bounds {N : ℕ} (hN : 1 ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    0 ≤ fejerW1 N m ∧ fejerW1 N m ≤ 1 := by
  rw [Finset.mem_Icc] at hm
  unfold fejerW1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have habs_le : |(m : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
  have hdiv_nonneg : 0 ≤ |(m : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) (le_of_lt hN_pos)
  have hdiv_le1 : |(m : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr habs_le
  exact ⟨by linarith, by linarith⟩

private lemma fejerW2_bounds {N : ℕ} (hN : 1 ≤ N) {m : ℤ × ℤ} (hm : m ∈ modeBox N) :
    0 ≤ fejerW2 N m ∧ fejerW2 N m ≤ 1 := by
  rw [modeBox, Finset.mem_product] at hm
  obtain ⟨h10, h11⟩ := fejerW1_bounds hN hm.1
  obtain ⟨h20, h21⟩ := fejerW1_bounds hN hm.2
  unfold fejerW2
  refine ⟨mul_nonneg h10 h20, ?_⟩
  calc
    fejerW1 N m.1 * fejerW1 N m.2 ≤ 1 * fejerW1 N m.2 :=
      mul_le_mul_of_nonneg_right h11 h20
    _ ≤ 1 := by linarith

private lemma fejerW2_zero {N : ℕ} : fejerW2 N (0, 0) = 1 := by
  unfold fejerW2 fejerW1
  simp

private lemma fejer1D_expI_eq {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fejerW1 N m : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ))) =
      ((‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * δ))‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hN))
  set S : ℂ := ∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * δ))
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * (starRingEnd ℂ) S := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hprod : S * (starRingEnd ℂ) S =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        expI (-(2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * δ)) := by
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_expI, neg_neg, ← expI_add]
    congr 1
    push_cast
    ring
  rw [hprod, sum_range_sub_range_eq_fejer (fun m => expI (-(2 * Real.pi * (m : ℝ) * δ))) N]
    at hnorm
  calc
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fejerW1 N m : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ)))
      = (((N : ℝ) : ℂ))⁻¹ *
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold fejerW1
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hNc]
    _ = (((N : ℝ) : ℂ))⁻¹ * ((‖S‖ ^ 2 : ℝ) : ℂ) := by rw [← hnorm]
    _ = ((‖S‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring

private noncomputable def xiCoord (L : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) / (4 * L)

private noncomputable def phiMode (L : ℝ) (P : Finset Plane) (m : ℤ × ℤ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) *
    ((∑ p ∈ P, expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1)))) -
      if m = (0, 0) then ((16 * L ^ 2 : ℝ) : ℂ) else 0)

/-- **Cassels–Montgomery Discrete Fejér Lower Bound:** For every `L_nat ≥ 1` (`L = (L_nat : ℝ)`,
`N = 8 * L_nat`) and *every* finite set `P : Finset Plane`,
`16 * L ^ 2 ≤ ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2`. -/
private theorem sum_norm_sq_phiMode_ge {L_nat : ℕ} (hL_nat : 1 ≤ L_nat) (P : Finset Plane) :
    let L : ℝ := (L_nat : ℝ)
    let N : ℕ := 8 * L_nat
    16 * L ^ 2 ≤ ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2 := by
  intro L N
  have hL_pos : 0 < L := by
    dsimp [L]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hL_nat)
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ modeBox N := by
    simp only [modeBox, Finset.mem_product, Finset.mem_Icc]
    omega
  let E : ℤ × ℤ → ℂ := fun m =>
    ∑ p ∈ P, expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1)))
  have hw_le : ∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2 ≤
      ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hwb := fejerW2_bounds hN1 hm
    calc
      fejerW2 N m * ‖phiMode L P m‖ ^ 2 ≤ 1 * ‖phiMode L P m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hwb.2 (sq_nonneg _)
      _ = ‖phiMode L P m‖ ^ 2 := one_mul _
  have hE0 : E (0, 0) = ((P.card : ℝ) : ℂ) := by
    dsimp [E, xiCoord]
    simp [expI_zero]
  have hphi_ne0 : ∀ m : ℤ × ℤ, m ≠ (0, 0) →
      ‖phiMode L P m‖ ^ 2 = (1 / (16 * L ^ 2)) * ‖E m‖ ^ 2 := by
    intro m hm
    unfold phiMode
    simp only [hm, ↓reduceIte, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 1 / (4 * L) by positivity)]
    change (1 / (4 * L) * ‖E m‖) ^ 2 = _
    ring
  have hphi_0 : ‖phiMode L P (0, 0)‖ ^ 2 =
      ((P.card : ℝ) - 16 * L ^ 2) ^ 2 / (16 * L ^ 2) := by
    unfold phiMode
    change ‖((1 / (4 * L) : ℝ) : ℂ) * (E (0, 0) - if ((0 : ℤ), (0 : ℤ)) = (0, 0) then
      ((16 * L ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 = _
    simp only [↓reduceIte, hE0]
    have hcast : (((P.card : ℝ) : ℂ) - ((16 * L ^ 2 : ℝ) : ℂ)) =
        ((((P.card : ℝ) - 16 * L ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [ne_of_gt hL_pos]
    ring
  have hE0_norm : ‖E (0, 0)‖ ^ 2 = (P.card : ℝ) ^ 2 := by
    rw [hE0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsplit_phi : (∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2) =
      (‖phiMode L P (0, 0)‖ ^ 2 - (1 / (16 * L ^ 2)) * ‖E (0, 0)‖ ^ 2) +
        (1 / (16 * L ^ 2)) * ∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0_mem,
      ← Finset.add_sum_erase (modeBox N) (fun m => fejerW2 N m * ‖E m‖ ^ 2) h0_mem,
      fejerW2_zero, one_mul, one_mul]
    have herase_eq : (∑ m ∈ (modeBox N).erase (0, 0), fejerW2 N m * ‖phiMode L P m‖ ^ 2) =
        (1 / (16 * L ^ 2)) * ∑ m ∈ (modeBox N).erase (0, 0), fejerW2 N m * ‖E m‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hphi_ne0 m (Finset.ne_of_mem_erase hm)]
      ring
    rw [herase_eq]
    ring
  have hsum_E_ge : (P.card : ℝ) * (N : ℝ) ^ 2 ≤ ∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2 := by
    have hEm_expand : ∀ m : ℤ × ℤ, ‖E m‖ ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          (expI (-(2 * Real.pi *
            ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
             (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      intro m
      rw [← Complex.normSq_eq_norm_sq]
      have hmc : ((Complex.normSq (E m) : ℝ) : ℂ) = E m * (starRingEnd ℂ) (E m) :=
        (Complex.mul_conj (E m)).symm
      have hre := congrArg Complex.re hmc
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      dsimp [E]
      rw [map_sum, Finset.sum_mul, complex_re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, complex_re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [conj_expI, neg_neg, ← expI_add]
      congr 2
      dsimp [xiCoord]
      ring
    have hswap : (∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P,
          ∑ m ∈ modeBox N,
            fejerW2 N m *
              (expI (-(2 * Real.pi *
                ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                 (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      simp_rw [hEm_expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    have hpair_eval : ∀ p q : Plane,
        (∑ m ∈ modeBox N,
          fejerW2 N m *
            (expI (-(2 * Real.pi *
              ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
               (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re) =
          (‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * ((p 0 - q 0) / (4 * L))))‖ ^ 2 /
            (N : ℝ)) *
          (‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * ((p 1 - q 1) / (4 * L))))‖ ^ 2 /
            (N : ℝ)) := by
      intro p q
      set δ₀ : ℝ := (p 0 - q 0) / (4 * L)
      set δ₁ : ℝ := (p 1 - q 1) / (4 * L)
      have h2d_c : (∑ m ∈ modeBox N,
            (fejerW2 N m : ℂ) * expI (-(2 * Real.pi * ((m.1 : ℝ) * δ₀ + (m.2 : ℝ) * δ₁)))) =
          ((∑ m₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (fejerW1 N m₁ : ℂ) * expI (-(2 * Real.pi * (m₁ : ℝ) * δ₀))) *
            (∑ m₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (fejerW1 N m₂ : ℂ) * expI (-(2 * Real.pi * (m₂ : ℝ) * δ₁)))) := by
        unfold modeBox
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        unfold fejerW2
        have hexp_split : expI (-(2 * Real.pi * ((m₁ : ℝ) * δ₀ + (m₂ : ℝ) * δ₁))) =
            expI (-(2 * Real.pi * (m₁ : ℝ) * δ₀)) * expI (-(2 * Real.pi * (m₂ : ℝ) * δ₁)) := by
          rw [← expI_add]
          congr 1
          ring
        rw [hexp_split]
        push_cast
        ring
      rw [fejer1D_expI_eq hN1 δ₀, fejer1D_expI_eq hN1 δ₁, ← Complex.ofReal_mul] at h2d_c
      have hre := congrArg Complex.re h2d_c
      simp only [Complex.ofReal_re] at hre
      rw [← hre, complex_re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Complex.mul_re]
    have hdiag_le : ∀ p ∈ P,
        (N : ℝ) ^ 2 ≤
          ∑ q ∈ P,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp]
      have hdiag : (∑ m ∈ modeBox N,
            fejerW2 N m *
              (expI (-(2 * Real.pi *
                ((m.1 : ℝ) * ((p 0 - p 0) / (4 * L)) +
                 (m.2 : ℝ) * ((p 1 - p 1) / (4 * L)))))).re) = (N : ℝ) ^ 2 := by
        rw [hpair_eval p p]
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hN1))
        simp only [sub_self, zero_div, mul_zero, neg_zero, expI_zero, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
        field_simp [hN_ne]
      have hoff : 0 ≤ ∑ q ∈ P.erase p,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
        refine Finset.sum_nonneg fun q _ => ?_
        rw [hpair_eval p q]
        positivity
      linarith
    calc
      (P.card : ℝ) * (N : ℝ) ^ 2 = ∑ _p ∈ P, (N : ℝ) ^ 2 := by
        simp
      _ ≤ ∑ p ∈ P, ∑ q ∈ P,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re :=
        Finset.sum_le_sum hdiag_le
  have hN_eq : (N : ℝ) = 8 * L := by
    dsimp [N, L]
    push_cast
    ring
  have hcomb : 16 * L ^ 2 ≤ ∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2 := by
    rw [hsplit_phi, hphi_0, hE0_norm]
    have hmul_E := mul_le_mul_of_nonneg_left hsum_E_ge (show 0 ≤ 1 / (16 * L ^ 2) by positivity)
    have halg : ((P.card : ℝ) - 16 * L ^ 2) ^ 2 / (16 * L ^ 2) -
        (1 / (16 * L ^ 2)) * (P.card : ℝ) ^ 2 +
        (1 / (16 * L ^ 2)) * ((P.card : ℝ) * (N : ℝ) ^ 2) =
        16 * L ^ 2 + 2 * (P.card : ℝ) := by
      rw [hN_eq]
      field_simp [ne_of_gt hL_pos]
      ring
    have hcard_nonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    linarith
  exact le_trans hcomb hw_le

/-! ### Part 2: 2D Box Integral `boxInt` & Elementary Finite-Sum Bessel Inequality -/

private def BoxNice {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ → E) : Prop :=
  StronglyMeasurable (Function.uncurry f) ∧ ∃ M : ℝ, ∀ x₀ x₁ : ℝ, ‖f x₀ x₁‖ ≤ M

private noncomputable def boxInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : ℝ → ℝ → E) : E :=
  ∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁

private lemma BoxNice.inner_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E} (hf : BoxNice f) (x₀ a b : ℝ) :
    IntervalIntegrable (f x₀) volume a b := by
  rcases hf with ⟨hsm, M, hM⟩
  have hm : StronglyMeasurable (f x₀) :=
    hsm.comp_measurable (measurable_const.prodMk measurable_id)
  exact (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => M) volume a b).mono_fun'
    hm.aestronglyMeasurable (ae_of_all _ fun x₁ => hM x₀ x₁)

private lemma BoxNice.outer_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : BoxNice f) (a b c d : ℝ) :
    IntervalIntegrable (fun x₀ : ℝ => ∫ x₁ in a..b, f x₀ x₁) volume c d := by
  rcases hf with ⟨hsm, M, hM⟩
  set B : ℝ := max M 0
  have hsm_out : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in a..b, f x₀ x₁) := by
    have h1 : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in Ioc a b, f x₀ x₁) :=
      hsm.integral_prod_right'
    have h2 : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in Ioc b a, f x₀ x₁) :=
      hsm.integral_prod_right'
    exact h1.sub h2
  refine (continuous_const.intervalIntegrable c d :
      IntervalIntegrable (fun _ => B * |b - a|) volume c d).mono_fun'
    hsm_out.aestronglyMeasurable (ae_of_all _ fun x₀ => ?_)
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x₁ _ =>
    (hM x₀ x₁).trans (le_max_left M 0)

private lemma boxNice_const {E : Type*} [NormedAddCommGroup E] (c : E) :
    BoxNice (fun _ _ => c) :=
  ⟨stronglyMeasurable_const, ‖c‖, fun _ _ => le_rfl⟩

private lemma BoxNice.add {E : Type*} [NormedAddCommGroup E] {f g : ℝ → ℝ → E}
    (hf : BoxNice f) (hg : BoxNice g) : BoxNice (fun x₀ x₁ => f x₀ x₁ + g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  exact ⟨hsmf.add hsmg, Mf + Mg, fun x₀ x₁ =>
    (norm_add_le _ _).trans (add_le_add (hMf x₀ x₁) (hMg x₀ x₁))⟩

private lemma BoxNice.sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ → ℝ → E}
    (hf : BoxNice f) (hg : BoxNice g) : BoxNice (fun x₀ x₁ => f x₀ x₁ - g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  exact ⟨hsmf.sub hsmg, Mf + Mg, fun x₀ x₁ =>
    (norm_sub_le _ _).trans (add_le_add (hMf x₀ x₁) (hMg x₀ x₁))⟩

private lemma BoxNice.const_mul_complex {f : ℝ → ℝ → ℂ} (c : ℂ) (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => c * f x₀ x₁) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨stronglyMeasurable_const.mul hsm, ‖c‖ * max M 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM x₀ x₁).trans (le_max_left M 0)) (norm_nonneg c)

private lemma BoxNice.mul_complex {f g : ℝ → ℝ → ℂ} (hf : BoxNice f) (hg : BoxNice g) :
    BoxNice (fun x₀ x₁ => f x₀ x₁ * g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  refine ⟨hsmf.mul hsmg, max Mf 0 * max Mg 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hMf x₀ x₁).trans (le_max_left Mf 0))
    ((hMg x₀ x₁).trans (le_max_left Mg 0)) (norm_nonneg _) (le_max_right Mf 0)

private lemma BoxNice.mul_real {f g : ℝ → ℝ → ℝ} (hf : BoxNice f) (hg : BoxNice g) :
    BoxNice (fun x₀ x₁ => f x₀ x₁ * g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  refine ⟨hsmf.mul hsmg, max Mf 0 * max Mg 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hMf x₀ x₁).trans (le_max_left Mf 0))
    ((hMg x₀ x₁).trans (le_max_left Mg 0)) (norm_nonneg _) (le_max_right Mf 0)

private lemma BoxNice.ofReal {f : ℝ → ℝ → ℝ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ)) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.continuous_ofReal.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  simpa only [Complex.norm_real] using hM x₀ x₁

private lemma BoxNice.re {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => (f x₀ x₁).re) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.continuous_re.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (f x₀ x₁)).trans (hM x₀ x₁)

private lemma BoxNice.conj {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => (starRingEnd ℂ) (f x₀ x₁)) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.conjCLE.continuous.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  simpa only [RCLike.norm_conj] using hM x₀ x₁

private lemma boxNice_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → ℝ → E} (hf : ∀ i ∈ s, BoxNice (f i)) :
    BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using boxNice_const (0 : E)
  | @insert a s ha ih =>
    have hfa : BoxNice (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := hfa.add hfs
    convert hadd using 1
    ext x₀ x₁
    exact Finset.sum_insert ha

private lemma boxNice_diskInd_shift (r a₀ a₁ : ℝ) :
    BoxNice (fun x₀ x₁ => diskInd r (x₀ + a₀) (x₁ + a₁)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 + a₀) ^ 2 + (q.2 + a₁) ^ 2 ≤ r ^ 2}
  have hclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hfun : Function.uncurry (fun x₀ x₁ => diskInd r (x₀ + a₀) (x₁ + a₁)) =
      S.indicator (fun _ => (1 : ℝ)) := by
    ext ⟨x₀, x₁⟩
    unfold diskInd
    by_cases h : (x₀ + a₀) ^ 2 + (x₁ + a₁) ^ 2 ≤ r ^ 2
    · simp [S, h]
    · simp [S, h]
  refine ⟨?_, 1, fun x₀ x₁ => ?_⟩
  · rw [hfun]
    exact stronglyMeasurable_const.indicator hclosed.measurableSet
  · dsimp only [diskInd]
    split_ifs <;> norm_num

private lemma boxInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) {f g : ℝ → ℝ → E} (hf : BoxNice f) (hg : BoxNice g) :
    boxInt L (fun x₀ x₁ => f x₀ x₁ + g x₀ x₁) = boxInt L f + boxInt L g := by
  unfold boxInt
  have hcongr : (fun x₀ : ℝ => ∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁ + g x₀ x₁)) =
      fun x₀ : ℝ => (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁) +
        (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) := by
    ext x₀
    exact intervalIntegral.integral_add (hf.inner_integrable x₀ _ _) (hg.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => congrFun hcongr x₀]
  exact intervalIntegral.integral_add (hf.outer_integrable _ _ _ _) (hg.outer_integrable _ _ _ _)

private lemma boxInt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) {f g : ℝ → ℝ → E} (hf : BoxNice f) (hg : BoxNice g) :
    boxInt L (fun x₀ x₁ => f x₀ x₁ - g x₀ x₁) = boxInt L f - boxInt L g := by
  unfold boxInt
  have hcongr : (fun x₀ : ℝ => ∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁ - g x₀ x₁)) =
      fun x₀ : ℝ => (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁) -
        (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) := by
    ext x₀
    exact intervalIntegral.integral_sub (hf.inner_integrable x₀ _ _) (hg.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => congrFun hcongr x₀]
  exact intervalIntegral.integral_sub (hf.outer_integrable _ _ _ _) (hg.outer_integrable _ _ _ _)

private lemma boxInt_const_mul_complex (L : ℝ) (c : ℂ) (f : ℝ → ℝ → ℂ) :
    boxInt L (fun x₀ x₁ => c * f x₀ x₁) = c * boxInt L f := by
  unfold boxInt
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boxInt_const_mul_real (L : ℝ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    boxInt L (fun x₀ x₁ => c * f x₀ x₁) = c * boxInt L f := by
  unfold boxInt
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boxInt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (s : Finset ι) {f : ι → ℝ → ℝ → E}
    (hf : ∀ i ∈ s, BoxNice (f i)) :
    boxInt L (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) = ∑ i ∈ s, boxInt L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold boxInt
    simp
  | @insert a s ha ih =>
    have hfa : BoxNice (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) :=
      boxNice_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcongr : boxInt L (fun x₀ x₁ => ∑ i ∈ insert a s, f i x₀ x₁) =
        boxInt L (fun x₀ x₁ => f a x₀ x₁ + ∑ i ∈ s, f i x₀ x₁) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => Finset.sum_insert ha
    rw [hcongr, boxInt_add L hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma boxInt_re (L : ℝ) {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    boxInt L (fun x₀ x₁ => (f x₀ x₁).re) = (boxInt L f).re := by
  unfold boxInt
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁).re) =
        (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁).re := fun x₀ =>
    Complex.reCLM.intervalIntegral_comp_comm (hf.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => hinner x₀]
  exact Complex.reCLM.intervalIntegral_comp_comm (hf.outer_integrable _ _ _ _)

private lemma boxInt_nonneg {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ∀ x₀ x₁ : ℝ, 0 ≤ f x₀ x₁) :
    0 ≤ boxInt L f := by
  unfold boxInt
  have hab : -2 * L ≤ 2 * L := by linarith
  refine intervalIntegral.integral_nonneg hab fun x₀ _ => ?_
  exact intervalIntegral.integral_nonneg hab fun x₁ _ => hf x₀ x₁

private noncomputable def basisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))

private noncomputable def conjBasisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) * expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))

private lemma conj_basisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) :
    (starRingEnd ℂ) (basisMode L m x₀ x₁) = conjBasisMode L m x₀ x₁ := by
  unfold basisMode conjBasisMode
  rw [map_mul, Complex.conj_ofReal, conj_expI]

private lemma boxNice_basisMode (L : ℝ) (m : ℤ × ℤ) : BoxNice (basisMode L m) := by
  refine ⟨?_, |1 / (4 * L)|, fun x₀ x₁ => ?_⟩
  · have hcont : Continuous (Function.uncurry (basisMode L m)) := by
      change Continuous (fun p : ℝ × ℝ =>
        ((1 / (4 * L) : ℝ) : ℂ) *
          expI (2 * Real.pi * (xiCoord L m.1 * p.1 + xiCoord L m.2 * p.2)))
      exact continuous_const.mul (continuous_expI_comp (by dsimp [xiCoord]; fun_prop))
    exact hcont.stronglyMeasurable
  · unfold basisMode
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expI, mul_one]

private lemma boxNice_conjBasisMode (L : ℝ) (m : ℤ × ℤ) : BoxNice (conjBasisMode L m) := by
  have h := (boxNice_basisMode L m).conj
  convert h using 1
  ext x₀ x₁
  exact (conj_basisMode L m x₀ x₁).symm

private noncomputable def fourierCoeff (L : ℝ) (f : ℝ → ℝ → ℝ) (m : ℤ × ℤ) : ℂ :=
  boxInt L (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)

private lemma boxInt_basisMode_mul_conj {L : ℝ} (hL : 0 < L) (m n : ℤ × ℤ) :
    boxInt L (fun x₀ x₁ => basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁) =
      if m = n then 1 else 0 := by
  unfold boxInt basisMode conjBasisMode
  have hprod : ∀ x₀ x₁ : ℝ,
      (((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))) *
        (((1 / (4 * L) : ℝ) : ℂ) *
          expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁)))) =
        ((1 / (16 * L ^ 2) : ℝ) : ℂ) *
          expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
          expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
    intro x₀ x₁
    have hexp : expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)) *
        expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁))) =
        expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
          expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
      rw [← expI_add, ← expI_add]
      congr 1
      dsimp [xiCoord]
      push_cast
      ring
    calc
      (((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))) *
          (((1 / (4 * L) : ℝ) : ℂ) *
            expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁))))
        = (((1 / (4 * L) : ℝ) : ℂ) * ((1 / (4 * L) : ℝ) : ℂ)) *
            (expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)) *
              expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁)))) := by ring
      _ = ((1 / (16 * L ^ 2) : ℝ) : ℂ) *
            expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
            expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
            rw [hexp]
            push_cast
            ring
  simp_rw [hprod, intervalIntegral.integral_const_mul, integral_expI_mode hL (m.2 - n.2),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_expI_mode hL (m.1 - n.1)]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
    push_cast
    field_simp [hLc]
    ring
  · simp only [hmn, ↓reduceIte]
    have hne : m.1 - n.1 ≠ 0 ∨ m.2 - n.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hmn
      ext
      · omega
      · omega
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

/-- **Elementary Finite-Sum Bessel Inequality on `[-2L, 2L]²`:** For any `0 < L`, any bounded
strongly measurable `f : ℝ → ℝ → ℝ`, and any finite mode set `S : Finset (ℤ × ℤ)`,
`∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 ≤ boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2)`. -/
private theorem bessel_boxInt_le {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ} (hf : BoxNice f)
    (S : Finset (ℤ × ℤ)) :
    (∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2) ≤ boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2) := by
  let P : ℝ → ℝ → ℂ := fun x₀ x₁ => ∑ m ∈ S, fourierCoeff L f m * basisMode L m x₀ x₁
  have hP_nice : BoxNice P :=
    boxNice_finset_sum S fun m _ => (boxNice_basisMode L m).const_mul_complex _
  have hf2_nice : BoxNice (fun x₀ x₁ => (f x₀ x₁) ^ 2) := by
    convert hf.mul_real hf using 1
    ext x₀ x₁
    exact sq (f x₀ x₁)
  have hcross_nice : BoxNice (fun x₀ x₁ =>
      (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) :=
    (hf.ofReal.mul_complex hP_nice.conj).re
  have hP2_nice : BoxNice (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) :=
    (hP_nice.mul_complex hP_nice.conj).re
  have hpt : ∀ x₀ x₁ : ℝ,
      ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2 =
        (f x₀ x₁) ^ 2 - 2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re +
          (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re := by
    intro x₀ x₁
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnonneg : 0 ≤ boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) :=
    boxInt_nonneg (le_of_lt hL) fun _ _ => sq_nonneg _
  have hexpand : boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) =
      boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2) -
        2 * boxInt L (fun x₀ x₁ => (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) +
        boxInt L (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) := by
    have hcongr : boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) =
        boxInt L (fun x₀ x₁ =>
          ((f x₀ x₁) ^ 2 - 2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) +
            (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) := by
      unfold boxInt
      exact intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => hpt x₀ x₁
    have h2cross : BoxNice (fun x₀ x₁ =>
        2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) :=
      (boxNice_const (2 : ℝ)).mul_real hcross_nice
    rw [hcongr, boxInt_add L (hf2_nice.sub h2cross) hP2_nice,
      boxInt_sub L hf2_nice h2cross, boxInt_const_mul_real]
  have hcross_eval : boxInt L (fun x₀ x₁ =>
      (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) =
      ∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 := by
    rw [boxInt_re L (hf.ofReal.mul_complex hP_nice.conj)]
    have hsum_eq : boxInt L (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)) =
        boxInt L (fun x₀ x₁ =>
          ∑ m ∈ S, (starRingEnd ℂ) (fourierCoeff L f m) *
            (((f x₀ x₁ : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      dsimp [P]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, conj_basisMode]
      ring
    rw [hsum_eq, boxInt_finset_sum L S fun m _ =>
      (hf.ofReal.mul_complex (boxNice_conjBasisMode L m)).const_mul_complex _]
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [boxInt_const_mul_complex]
    change ((starRingEnd ℂ) (fourierCoeff L f m) * fourierCoeff L f m).re = _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hP2_eval : boxInt L (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) =
      ∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 := by
    rw [boxInt_re L (hP_nice.mul_complex hP_nice.conj)]
    have hsum_eq : boxInt L (fun x₀ x₁ => P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)) =
        boxInt L (fun x₀ x₁ =>
          ∑ m ∈ S, ∑ n ∈ S,
            (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁)) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      dsimp [P]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, conj_basisMode]
      ring
    rw [hsum_eq, boxInt_finset_sum L S fun m _ =>
      boxNice_finset_sum S fun n _ =>
        ((boxNice_basisMode L m).mul_complex (boxNice_conjBasisMode L n)).const_mul_complex _]
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [boxInt_finset_sum L S fun n _ =>
      ((boxNice_basisMode L m).mul_complex (boxNice_conjBasisMode L n)).const_mul_complex _]
    have horth : (∑ n ∈ S, boxInt L (fun x₀ x₁ =>
          (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
            (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁))) =
        fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f m) := by
      calc
        (∑ n ∈ S, boxInt L (fun x₀ x₁ =>
            (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁)))
          = ∑ n ∈ S, (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (if m = n then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [boxInt_const_mul_complex, boxInt_basisMode_mul_conj hL m n]
        _ = fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f m) := by
            rw [← Finset.add_sum_erase _ _ hm]
            simp only [↓reduceIte, mul_one]
            have hzero : (∑ n ∈ S.erase m,
                (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
                  (if m = n then (1 : ℂ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              have hne : m ≠ n := (Finset.ne_of_mem_erase hn).symm
              simp [hne]
            rw [hzero, add_zero]
    rw [horth, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

/-! ### Part 3: Periodic 9-Shift Discrepancy, Factorization, Frame Split & `beck_1987_lower_bound` -/

private def shifts3 : Finset ℤ := {-1, 0, 1}

private lemma sum_shifts3 {E : Type*} [AddCommMonoid E] (g : ℤ → E) :
    ∑ k ∈ shifts3, g k = g (-1) + g 0 + g 1 := by
  unfold shifts3
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

private noncomputable def perKernel (L r u₀ u₁ : ℝ) : ℝ :=
  ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
    diskInd r (u₀ + 4 * L * (k₀ : ℝ)) (u₁ + 4 * L * (k₁ : ℝ))

private noncomputable def perDisc (L r : ℝ) (P : Finset Plane) (x₀ x₁ : ℝ) : ℝ :=
  (∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) - Real.pi * r ^ 2

private lemma boxNice_perKernel_shift (L r p₀ p₁ : ℝ) :
    BoxNice (fun x₀ x₁ => perKernel L r (x₀ - p₀) (x₁ - p₁)) := by
  unfold perKernel
  refine boxNice_finset_sum shifts3 fun k₀ _ =>
    boxNice_finset_sum shifts3 fun k₁ _ => ?_
  have h := boxNice_diskInd_shift r (-p₀ + 4 * L * (k₀ : ℝ)) (-p₁ + 4 * L * (k₁ : ℝ))
  convert h using 1
  ext x₀ x₁
  congr 1 <;> ring

private lemma boxNice_perDisc (L r : ℝ) (P : Finset Plane) :
    BoxNice (perDisc L r P) :=
  (boxNice_finset_sum P fun p _ => boxNice_perKernel_shift L r (p 0) (p 1)).sub
    (boxNice_const (Real.pi * r ^ 2))

private noncomputable def omegaNorm (L : ℝ) (m : ℤ × ℤ) : ℝ :=
  Real.sqrt ((2 * Real.pi * xiCoord L m.1) ^ 2 + (2 * Real.pi * xiCoord L m.2) ^ 2)

private lemma omegaNorm_nonneg (L : ℝ) (m : ℤ × ℤ) : 0 ≤ omegaNorm L m :=
  Real.sqrt_nonneg _

private lemma omegaNorm_zero (L : ℝ) : omegaNorm L (0, 0) = 0 := by
  unfold omegaNorm xiCoord
  simp

private lemma omegaNorm_le_thirty_two {L_nat : ℕ} (hL_nat : 1 ≤ L_nat)
    {m : ℤ × ℤ} (hm : m ∈ modeBox (8 * L_nat)) :
    omegaNorm (L_nat : ℝ) m ≤ 32 := by
  set L : ℝ := (L_nat : ℝ)
  have hL_pos : 0 < L := by
    dsimp [L]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hL_nat)
  rw [modeBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
  have h8L_cast : (((8 * L_nat : ℕ) : ℤ) : ℝ) = 8 * L := by
    dsimp [L]
    push_cast
    ring
  have hm1 : |(m.1 : ℝ)| ≤ 8 * L := by
    have h1 : (-(((8 * L_nat : ℕ) : ℤ)) : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast hm.1.1
    have h2 : (m.1 : ℝ) ≤ (((8 * L_nat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm.1.2
    rw [h8L_cast] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hm2 : |(m.2 : ℝ)| ≤ 8 * L := by
    have h1 : (-(((8 * L_nat : ℕ) : ℤ)) : ℝ) ≤ (m.2 : ℝ) := by exact_mod_cast hm.2.1
    have h2 : (m.2 : ℝ) ≤ (((8 * L_nat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm.2.2
    rw [h8L_cast] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hxi1 : |xiCoord L m.1| ≤ 2 := by
    unfold xiCoord
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * L), div_le_iff₀ (by linarith : 0 < 4 * L)]
    linarith
  have hxi2 : |xiCoord L m.2| ≤ 2 := by
    unfold xiCoord
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * L), div_le_iff₀ (by linarith : 0 < 4 * L)]
    linarith
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h1_le : |2 * Real.pi * xiCoord L m.1| ≤ 16 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [abs_nonneg (xiCoord L m.1), Real.pi_pos]
  have h2_le : |2 * Real.pi * xiCoord L m.2| ≤ 16 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [abs_nonneg (xiCoord L m.2), Real.pi_pos]
  have hsq1 : (2 * Real.pi * xiCoord L m.1) ^ 2 ≤ 256 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (2 * Real.pi * xiCoord L m.1)) h1_le
    rw [← sq, sq_abs] at hmul
    linarith
  have hsq2 : (2 * Real.pi * xiCoord L m.2) ^ 2 ≤ 256 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (2 * Real.pi * xiCoord L m.2)) h2_le
    rw [← sq, sq_abs] at hmul
    linarith
  unfold omegaNorm
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
  refine Real.sqrt_le_sqrt ?_
  linarith

private lemma boxInt_perKernel_expI {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    {p₀ p₁ : ℝ} (hp₀l : -2 * L ≤ p₀) (hp₀u : p₀ ≤ 2 * L)
    (hp₁l : -2 * L ≤ p₁) (hp₁u : p₁ ≤ 2 * L) (m : ℤ × ℤ) :
    boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) *
        expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) =
      expI (-(2 * Real.pi * (xiCoord L m.1 * p₀ + xiCoord L m.2 * p₁))) *
        ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hr hrL
  set ω₀ : ℝ := 2 * Real.pi * xiCoord L m.1
  set ω₁ : ℝ := 2 * Real.pi * xiCoord L m.2
  let g : ℝ × ℝ → ℂ := fun q => Complex.exp (-Complex.I * ((ω₀ * q.1 + ω₁ * q.2 : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_eq_expI : ∀ z₀ z₁ : ℝ, g (z₀, z₁) = expI (-(ω₀ * z₀ + ω₁ * z₁)) := by
    intro z₀ z₁
    unfold g expI
    congr 1
    push_cast
    ring
  have hsum_pull : boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) =
      ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
        boxInt L (fun x₀ x₁ =>
          (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
            expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
    have hnice : ∀ k₀ ∈ shifts3, ∀ k₁ ∈ shifts3,
        BoxNice (fun x₀ x₁ =>
          (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
            expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
      intro k₀ _ k₁ _
      have hd : BoxNice (fun x₀ x₁ =>
          diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ))) := by
        have h := boxNice_diskInd_shift r (-p₀ + 4 * L * (k₀ : ℝ)) (-p₁ + 4 * L * (k₁ : ℝ))
        convert h using 1
        ext x₀ x₁
        congr 1 <;> ring
      have he : BoxNice (fun x₀ x₁ => expI (-(ω₀ * x₀ + ω₁ * x₁))) :=
        ⟨(continuous_expI_comp (g := fun q : ℝ × ℝ => -(ω₀ * q.1 + ω₁ * q.2))
          (by fun_prop)).stronglyMeasurable, 1, fun x₀ x₁ => le_of_eq (norm_expI _)⟩
      exact hd.ofReal.mul_complex he
    have hcongr : boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) =
        boxInt L (fun x₀ x₁ =>
          ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
            (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
              expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
      unfold boxInt perKernel
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_mul _ _ _
    rw [hcongr, boxInt_finset_sum L shifts3 fun k₀ hk₀ =>
      boxNice_finset_sum shifts3 fun k₁ hk₁ => hnice k₀ hk₀ k₁ hk₁]
    refine Finset.sum_congr rfl fun k₀ hk₀ =>
      boxInt_finset_sum L shifts3 fun k₁ hk₁ => hnice k₀ hk₀ k₁ hk₁
  have hgoal_eq : boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) *
        expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) =
      boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
    unfold boxInt
    refine intervalIntegral.integral_congr fun x₀ _ =>
      intervalIntegral.integral_congr fun x₁ _ => ?_
    have harg : 2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁) =
        ω₀ * x₀ + ω₁ * x₁ := by
      dsimp [ω₀, ω₁]
      ring
    dsimp only
    rw [harg]
  have hp_omega : 2 * Real.pi * (xiCoord L m.1 * p₀ + xiCoord L m.2 * p₁) =
      ω₀ * p₀ + ω₁ * p₁ := by
    dsimp [ω₀, ω₁]
    ring
  rw [hgoal_eq, hp_omega, hsum_pull]
  have hterm_shift : ∀ k₀ k₁ : ℤ,
      boxInt L (fun x₀ x₁ =>
        (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
          expI (-(ω₀ * x₀ + ω₁ * x₁))) =
      expI (-(ω₀ * p₀ + ω₁ * p₁)) *
        (∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
            (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
    intro k₀ k₁
    have hphase : ∀ x₀ x₁ : ℝ,
        expI (-(ω₀ * x₀ + ω₁ * x₁)) =
          expI (-(ω₀ * p₀ + ω₁ * p₁)) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁)) := by
      intro x₀ x₁
      rw [hg_eq_expI, ← expI_add]
      have hdiff : -(ω₀ * p₀ + ω₁ * p₁) +
          (-(ω₀ * (x₀ + (4 * L * (k₀ : ℝ) - p₀)) + ω₁ * (x₁ + (4 * L * (k₁ : ℝ) - p₁)))) =
          -(ω₀ * x₀ + ω₁ * x₁) + 2 * Real.pi * ((-(m.1 * k₀ + m.2 * k₁) : ℤ) : ℝ) := by
        dsimp [ω₀, ω₁, xiCoord]
        have h4L : (4 * L : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp [h4L]
        ring
      rw [hdiff, expI_add, expI_two_pi_int, mul_one]
    unfold boxInt
    have hpull_const : (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L),
        (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
          expI (-(ω₀ * x₀ + ω₁ * x₁))) =
        expI (-(ω₀ * p₀ + ω₁ * p₁)) *
          (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L),
            (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) (x₁ + (4 * L * (k₁ : ℝ) - p₁)) : ℂ) *
              g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x₀ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x₁ _ => ?_
      rw [hphase x₀ x₁]
      have hsub0 : x₀ - p₀ + 4 * L * (k₀ : ℝ) = x₀ + (4 * L * (k₀ : ℝ) - p₀) := by ring
      have hsub1 : x₁ - p₁ + 4 * L * (k₁ : ℝ) = x₁ + (4 * L * (k₁ : ℝ) - p₁) := by ring
      rw [hsub0, hsub1]
      ring
    rw [hpull_const]
    congr 1
    have hinner_shift : ∀ x₀ : ℝ,
        (∫ x₁ in (-2 * L)..(2 * L),
          (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) (x₁ + (4 * L * (k₁ : ℝ) - p₁)) : ℂ) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁))) =
        (∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
          (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) z₁ : ℂ) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), z₁)) := by
      intro x₀
      have htr := intervalIntegral.integral_comp_add_right (a := -2 * L) (b := 2 * L)
        (fun z₁ : ℝ => (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) z₁ : ℂ) *
          g (x₀ + (4 * L * (k₀ : ℝ) - p₀), z₁)) (4 * L * (k₁ : ℝ) - p₁)
      have ha1 : -2 * L + (4 * L * (k₁ : ℝ) - p₁) = -2 * L + 4 * L * (k₁ : ℝ) - p₁ := by ring
      have hb1 : 2 * L + (4 * L * (k₁ : ℝ) - p₁) = 2 * L + 4 * L * (k₁ : ℝ) - p₁ := by ring
      rw [ha1, hb1] at htr
      exact htr
    simp_rw [hinner_shift]
    have htr0 := intervalIntegral.integral_comp_add_right (a := -2 * L) (b := 2 * L)
      (fun z₀ : ℝ => ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
        (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) (4 * L * (k₀ : ℝ) - p₀)
    have ha0 : -2 * L + (4 * L * (k₀ : ℝ) - p₀) = -2 * L + 4 * L * (k₀ : ℝ) - p₀ := by ring
    have hb0 : 2 * L + (4 * L * (k₀ : ℝ) - p₀) = 2 * L + 4 * L * (k₀ : ℝ) - p₀ := by ring
    rw [ha0, hb0] at htr0
    exact htr0
  simp_rw [hterm_shift, ← Finset.mul_sum]
  congr 1
  have hglue_inner : ∀ z₀ : ℝ,
      (∑ k₁ ∈ shifts3,
        ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
          (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
        ∫ z₁ in (-6 * L - p₁)..(6 * L - p₁), (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁) := by
    intro z₀
    rw [sum_shifts3]
    push_cast
    have e1 : -2 * L + 4 * L * (-1 : ℝ) - p₁ = -6 * L - p₁ := by ring
    have e2 : 2 * L + 4 * L * (-1 : ℝ) - p₁ = -2 * L - p₁ := by ring
    have e3 : -2 * L + 4 * L * (0 : ℝ) - p₁ = -2 * L - p₁ := by ring
    have e4 : 2 * L + 4 * L * (0 : ℝ) - p₁ = 2 * L - p₁ := by ring
    have e5 : -2 * L + 4 * L * (1 : ℝ) - p₁ = 2 * L - p₁ := by ring
    have e6 : 2 * L + 4 * L * (1 : ℝ) - p₁ = 6 * L - p₁ := by ring
    rw [e1, e2, e3, e4, e5, e6]
    have hg0 : Continuous (fun z₁ : ℝ => g (z₀, z₁)) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_diskInd_inner r z₀ (-6 * L - p₁) (-2 * L - p₁) hg0)
        (intervalIntegrable_diskInd_inner r z₀ (-2 * L - p₁) (2 * L - p₁) hg0),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_diskInd_inner r z₀ (-6 * L - p₁) (2 * L - p₁) hg0)
        (intervalIntegrable_diskInd_inner r z₀ (2 * L - p₁) (6 * L - p₁) hg0)]
  have hswap_inner : ∀ k₀ : ℤ,
      (∑ k₁ ∈ shifts3,
        ∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
            (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
        ∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-6 * L - p₁)..(6 * L - p₁), (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁) := by
    intro k₀
    rw [← intervalIntegral_sum_finset shifts3 fun k₁ _ =>
      intervalIntegrable_diskInd_outer r _ _ _ _ hg_cont]
    exact intervalIntegral.integral_congr fun z₀ _ => hglue_inner z₀
  simp_rw [hswap_inner]
  rw [sum_shifts3]
  push_cast
  have f1 : -2 * L + 4 * L * (-1 : ℝ) - p₀ = -6 * L - p₀ := by ring
  have f2 : 2 * L + 4 * L * (-1 : ℝ) - p₀ = -2 * L - p₀ := by ring
  have f3 : -2 * L + 4 * L * (0 : ℝ) - p₀ = -2 * L - p₀ := by ring
  have f4 : 2 * L + 4 * L * (0 : ℝ) - p₀ = 2 * L - p₀ := by ring
  have f5 : -2 * L + 4 * L * (1 : ℝ) - p₀ = 2 * L - p₀ := by ring
  have f6 : 2 * L + 4 * L * (1 : ℝ) - p₀ = 6 * L - p₀ := by ring
  rw [f1, f2, f3, f4, f5, f6,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_diskInd_outer r (-6 * L - p₀) (-2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)
      (intervalIntegrable_diskInd_outer r (-2 * L - p₀) (2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont),
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_diskInd_outer r (-6 * L - p₀) (2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)
      (intervalIntegrable_diskInd_outer r (2 * L - p₀) (6 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)]
  rw [disk_fourier_box_eq hr (by linarith) (by linarith) (by linarith) (by linarith)]
  have homega_eq : r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2) = omegaNorm L m * r := by
    unfold omegaNorm
    dsimp [ω₀, ω₁]
    ring
  rw [homega_eq]
  push_cast
  ring

/-- **Exact Periodic Discrepancy Fourier Factorization:** For `0 < r ≤ L` and any finite set
`P : Finset Plane` inside `[-2L, 2L]²`, every Fourier coefficient of `perDisc L r P` factors into
the radial disk multiplier times the `r`-independent point-set mode `phiMode L P m`. -/
private theorem fourierCoeff_perDisc_eq {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) {P : Finset Plane}
    (hP : ∀ p ∈ P, -2 * L ≤ p 0 ∧ p 0 ≤ 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 ≤ 2 * L) (m : ℤ × ℤ) :
    fourierCoeff L (perDisc L r P) m =
      ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) * phiMode L P m := by
  have hL_pos : 0 < L := lt_of_lt_of_le hr hrL
  unfold fourierCoeff perDisc
  have hsum_nice : BoxNice (fun x₀ x₁ =>
      ∑ p ∈ P, ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) :=
    boxNice_finset_sum P fun p _ =>
      (boxNice_perKernel_shift L r (p 0) (p 1)).ofReal.mul_complex (boxNice_conjBasisMode L m)
  have hconst_nice : BoxNice (fun x₀ x₁ =>
      ((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) :=
    (boxNice_conjBasisMode L m).const_mul_complex _
  have hcongr : boxInt L (fun x₀ x₁ =>
      (((∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) - Real.pi * r ^ 2 : ℝ) : ℂ) *
        conjBasisMode L m x₀ x₁) =
      boxInt L (fun x₀ x₁ =>
        (∑ p ∈ P, ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) -
          (((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)) := by
    unfold boxInt
    refine intervalIntegral.integral_congr fun x₀ _ =>
      intervalIntegral.integral_congr fun x₁ _ => ?_
    push_cast
    rw [sub_mul, Finset.sum_mul]
  rw [hcongr, boxInt_sub L hsum_nice hconst_nice,
    boxInt_finset_sum L P fun p _ =>
      (boxNice_perKernel_shift L r (p 0) (p 1)).ofReal.mul_complex (boxNice_conjBasisMode L m)]
  have hp_eval : ∀ p ∈ P,
      boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
        ((1 / (4 * L) : ℝ) : ℂ) *
          expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1))) *
          ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) := by
    intro p hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hP p hp
    have hpull : boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
        ((1 / (4 * L) : ℝ) : ℂ) *
          boxInt L (fun x₀ x₁ =>
            ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) *
              expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) := by
      rw [← boxInt_const_mul_complex]
      unfold boxInt conjBasisMode
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => by ring
    rw [hpull, boxInt_perKernel_expI hr hrL h0l h0u h1l h1u m, ← mul_assoc]
  have hconst_eval : boxInt L (fun x₀ x₁ =>
      ((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
      if m = (0, 0) then
        ((1 / (4 * L) : ℝ) : ℂ) * ((16 * L ^ 2 : ℝ) : ℂ) *
          ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ)
      else 0 := by
    have hone_conj : boxInt L (conjBasisMode L m) =
        if m = (0, 0) then ((4 * L : ℝ) : ℂ) else 0 := by
      have hbm := boxInt_basisMode_mul_conj hL_pos (0, 0) m
      have hbm0 : ∀ x₀ x₁ : ℝ,
          basisMode L (0, 0) x₀ x₁ * conjBasisMode L m x₀ x₁ =
            ((1 / (4 * L) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁ := by
        intro x₀ x₁
        unfold basisMode xiCoord
        simp [expI_zero]
      have hcongr0 : boxInt L (fun x₀ x₁ =>
          basisMode L (0, 0) x₀ x₁ * conjBasisMode L m x₀ x₁) =
          ((1 / (4 * L) : ℝ) : ℂ) * boxInt L (conjBasisMode L m) := by
        rw [← boxInt_const_mul_complex]
        unfold boxInt
        exact intervalIntegral.integral_congr fun x₀ _ =>
          intervalIntegral.integral_congr fun x₁ _ => hbm0 x₀ x₁
      rw [hcongr0] at hbm
      by_cases hm0 : m = (0, 0)
      · subst hm0
        simp only [↓reduceIte] at hbm ⊢
        have h4Lc : ((4 * L : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith)
        have hmul := congrArg (fun z : ℂ => ((4 * L : ℝ) : ℂ) * z) hbm
        push_cast at hmul ⊢
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)] at hmul
        linear_combination hmul
      · have h0m : ((0 : ℤ), (0 : ℤ)) ≠ m := Ne.symm hm0
        simp only [h0m, hm0, ↓reduceIte] at hbm ⊢
        have hinv_ne : ((1 / (4 * L) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        exact (mul_eq_zero.mp hbm).resolve_left hinv_ne
    rw [boxInt_const_mul_complex, hone_conj]
    by_cases hm0 : m = (0, 0)
    · subst hm0
      simp only [↓reduceIte, omegaNorm_zero, zero_mul, diskRadial_zero]
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
      push_cast
      field_simp [hLc]
      ring
    · simp [hm0]
  rw [Finset.sum_congr rfl hp_eval, hconst_eval]
  unfold phiMode
  by_cases hm0 : m = (0, 0)
  · simp only [hm0, ↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp only [hm0, ↓reduceIte, sub_zero]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring

private def torusBox (L : ℝ) : Set Plane :=
  {p : Plane | -2 * L ≤ p 0 ∧ p 0 < 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 < 2 * L}

private lemma torusBox_subset_closedBall {L : ℝ} :
    torusBox L ⊆ Metric.closedBall 0 (4 * L) := by
  intro p hp
  rcases hp with ⟨h0l, h0u, h1l, h1u⟩
  rw [mem_closedBall_iff_sq (by linarith)]
  simp only [PiLp.zero_apply, zero_sub, neg_sq]
  have hp0 : (p 0) ^ 2 ≤ (2 * L) ^ 2 := by nlinarith
  have hp1 : (p 1) ^ 2 ≤ (2 * L) ^ 2 := by nlinarith
  nlinarith

private lemma diskInd_eq_zero_of_fst_lt {r u v : ℝ} (hr : 0 < r) (hu : u < -r) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg v]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_fst_gt {r u v : ℝ} (hr : 0 < r) (hu : r < u) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg v]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_snd_lt {r u v : ℝ} (hr : 0 < r) (hv : v < -r) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg u]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_snd_gt {r u v : ℝ} (hr : 0 < r) (hv : r < v) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg u]
  simp only [hnot, ↓reduceIte]

private lemma perDisc_eq_on_interior {A : Set Plane} {L R r : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (_hRL : 2 * R ≤ L)
    (hfin : (A ∩ torusBox L).Finite)
    {x₀ x₁ : ℝ} (hx₀l : -(2 * L - 2 * R) ≤ x₀) (hx₀u : x₀ ≤ 2 * L - 2 * R)
    (hx₁l : -(2 * L - 2 * R) ≤ x₁) (hx₁u : x₁ ≤ 2 * L - 2 * R) :
    perDisc L r hfin.toFinset x₀ x₁ =
      ((A ∩ Metric.closedBall (mkPlane x₀ x₁) r).ncard : ℝ) - Real.pi * r ^ 2 := by
  classical
  unfold perDisc
  congr 1
  let P : Finset Plane := hfin.toFinset
  have hker_interior : ∀ p ∈ P,
      perKernel L r (x₀ - p 0) (x₁ - p 1) =
        if p ∈ Metric.closedBall (mkPlane x₀ x₁) r then 1 else 0 := by
    intro p hp
    have hp_mem : p ∈ A ∩ torusBox L := hfin.mem_toFinset.mp hp
    rcases hp_mem.2 with ⟨hp0l, hp0u, hp1l, hp1u⟩
    unfold perKernel
    rw [sum_shifts3]
    have hrow_m1 : ∑ k₁ ∈ shifts3,
        diskInd r (x₀ - p 0 + 4 * L * ((-1 : ℤ) : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k₁ _ =>
        diskInd_eq_zero_of_fst_lt hr0 (by push_cast; linarith)
    have hrow_p1 : ∑ k₁ ∈ shifts3,
        diskInd r (x₀ - p 0 + 4 * L * ((1 : ℤ) : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k₁ _ =>
        diskInd_eq_zero_of_fst_gt hr0 (by push_cast; linarith)
    have hcol_m1 : diskInd r (x₀ - p 0 + 4 * L * ((0 : ℤ) : ℝ))
        (x₁ - p 1 + 4 * L * ((-1 : ℤ) : ℝ)) = 0 :=
      diskInd_eq_zero_of_snd_lt hr0 (by push_cast; linarith)
    have hcol_p1 : diskInd r (x₀ - p 0 + 4 * L * ((0 : ℤ) : ℝ))
        (x₁ - p 1 + 4 * L * ((1 : ℤ) : ℝ)) = 0 :=
      diskInd_eq_zero_of_snd_gt hr0 (by push_cast; linarith)
    rw [hrow_m1, hrow_p1, zero_add, add_zero, sum_shifts3, hcol_m1, hcol_p1, zero_add, add_zero]
    unfold diskInd
    push_cast
    simp only [mul_zero, add_zero]
    rw [mem_closedBall_iff_sq (le_of_lt hr0), mkPlane_zero, mkPlane_one]
  rw [Finset.sum_congr rfl hker_interior]
  have hsum_card : (∑ p ∈ P, if p ∈ Metric.closedBall (mkPlane x₀ x₁) r then (1 : ℝ) else 0) =
      (((P.filter (fun p => p ∈ Metric.closedBall (mkPlane x₀ x₁) r)).card : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum_card]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hpA, _⟩, hpb⟩
    exact ⟨hpA, hpb⟩
  · rintro ⟨hpA, hpb⟩
    refine ⟨⟨hpA, ?_⟩, hpb⟩
    have hsq := (mem_closedBall_iff_sq (le_of_lt hr0)).mp hpb
    simp only [mkPlane_zero, mkPlane_one] at hsq
    have hd0 : |x₀ - p 0| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr0)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ - p 1)])
    have hd1 : |x₁ - p 1| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr0)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₀ - p 0)])
    obtain ⟨h0a, h0b⟩ := abs_le.mp hd0
    obtain ⟨h1a, h1b⟩ := abs_le.mp hd1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma abs_perDisc_le_on_box {A : Set Plane} (hA : DiskFinite A)
    {L R r B : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hfin : (A ∩ torusBox L).Finite)
    (hbd : ∀ y : Plane, |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B)
    (x₀ x₁ : ℝ) :
    |perDisc L r hfin.toFinset x₀ x₁| ≤ 10 * Real.pi * R ^ 2 + 9 * B := by
  let P : Finset Plane := hfin.toFinset
  have hsum_nonneg : 0 ≤ ∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1) := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k₀ _ =>
      Finset.sum_nonneg fun k₁ _ => ?_
    dsimp only [diskInd]
    split_ifs <;> norm_num
  have hsum_le : (∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) ≤
      9 * (Real.pi * R ^ 2 + B) := by
    unfold perKernel
    rw [Finset.sum_comm]
    have hshift_le : ∀ k₀ ∈ shifts3,
        (∑ x ∈ P, ∑ k₁ ∈ shifts3,
          diskInd r (x₀ - x 0 + 4 * L * (k₀ : ℝ)) (x₁ - x 1 + 4 * L * (k₁ : ℝ))) ≤
          3 * (Real.pi * R ^ 2 + B) := by
      intro k₀ _
      rw [Finset.sum_comm]
      have hsingle_le : ∀ k₁ ∈ shifts3,
          (∑ p ∈ P, diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ))) ≤
            Real.pi * R ^ 2 + B := by
        intro k₁ _
        classical
        let yk : Plane := mkPlane (x₀ + 4 * L * (k₀ : ℝ)) (x₁ + 4 * L * (k₁ : ℝ))
        have hdisk_iff : ∀ p : Plane,
            diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) =
              if p ∈ Metric.closedBall yk r then 1 else 0 := by
          intro p
          unfold diskInd
          rw [mem_closedBall_iff_sq (le_of_lt hr0)]
          have h0 : yk 0 - p 0 = x₀ - p 0 + 4 * L * (k₀ : ℝ) := by dsimp [yk]; ring
          have h1 : yk 1 - p 1 = x₁ - p 1 + 4 * L * (k₁ : ℝ) := by dsimp [yk]; ring
          rw [h0, h1]
        simp_rw [hdisk_iff, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : ((P.filter (fun p => p ∈ Metric.closedBall yk r) : Finset Plane) : Set Plane) ⊆
            A ∩ Metric.closedBall yk r := by
          intro p hp
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, P, Set.Finite.mem_toFinset,
            Set.mem_inter_iff] at hp
          exact ⟨hp.1.1, hp.2⟩
        have hncard_le : (P.filter (fun p => p ∈ Metric.closedBall yk r)).card ≤
            (A ∩ Metric.closedBall yk r).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (hA yk r)
        have hreal_le : (((P.filter (fun p => p ∈ Metric.closedBall yk r)).card : ℕ) : ℝ) ≤
            ((A ∩ Metric.closedBall yk r).ncard : ℝ) := by exact_mod_cast hncard_le
        have hyk_bd := (abs_le.mp (hbd yk)).2
        have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hr0) hrR 2
        have hpi_r : Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 :=
          mul_le_mul_of_nonneg_left hr2_le (le_of_lt Real.pi_pos)
        linarith
      calc
        (∑ k₁ ∈ shifts3, ∑ p ∈ P,
            diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)))
          ≤ ∑ _k₁ ∈ shifts3, (Real.pi * R ^ 2 + B) := Finset.sum_le_sum hsingle_le
        _ = 3 * (Real.pi * R ^ 2 + B) := by
            rw [sum_shifts3]
            ring
    calc
      (∑ k₀ ∈ shifts3, ∑ x ∈ P, ∑ k₁ ∈ shifts3,
          diskInd r (x₀ - x 0 + 4 * L * (k₀ : ℝ)) (x₁ - x 1 + 4 * L * (k₁ : ℝ)))
        ≤ ∑ _k₀ ∈ shifts3, (3 * (Real.pi * R ^ 2 + B)) := Finset.sum_le_sum hshift_le
      _ = 9 * (Real.pi * R ^ 2 + B) := by
          rw [sum_shifts3]
          ring
  unfold perDisc
  have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hr0) hrR 2
  have hpi_r0 : 0 ≤ Real.pi * r ^ 2 := by positivity
  have hpi_rR : Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 :=
    mul_le_mul_of_nonneg_left hr2_le (le_of_lt Real.pi_pos)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma boxInt_perDisc_sq_le {A : Set Plane} (hA : DiskFinite A)
    {L R r B : ℝ} (hr0 : 0 < r) (hrR : r ≤ R) (hRL : 2 * R ≤ L) (hB0 : 0 ≤ B)
    (hfin : (A ∩ torusBox L).Finite)
    (hbd : ∀ y : Plane, |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B) :
    boxInt L (fun x₀ x₁ => (perDisc L r hfin.toFinset x₀ x₁) ^ 2) ≤
      16 * L ^ 2 * B ^ 2 + 32 * L * R * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 := by
  let g : ℝ → ℝ → ℝ := fun x₀ x₁ => (perDisc L r hfin.toFinset x₀ x₁) ^ 2
  have hg_nice : BoxNice g := by
    have hd := boxNice_perDisc L r hfin.toFinset
    convert hd.mul_real hd using 1
    ext x₀ x₁
    exact sq _
  set M : ℝ := 10 * Real.pi * R ^ 2 + 9 * B
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hg_le_M2 : ∀ x₀ x₁ : ℝ, g x₀ x₁ ≤ M ^ 2 := by
    intro x₀ x₁
    dsimp [g]
    have habs := abs_perDisc_le_on_box hA hr0 hrR hfin hbd x₀ x₁
    have hmul := mul_self_le_mul_self (abs_nonneg _) habs
    simpa [← sq, sq_abs] using hmul
  set a : ℝ := 2 * L - 2 * R
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha_le : a ≤ 2 * L := by dsimp [a]; linarith
  have hna_le : -2 * L ≤ -a := by linarith
  have hna_a : -a ≤ a := by linarith
  have hinner_le_all : ∀ x₀ : ℝ,
      (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ 4 * L * M ^ 2 := by
    intro x₀
    have hmono := intervalIntegral.integral_mono_on (by linarith : -2 * L ≤ 2 * L)
      (hg_nice.inner_integrable x₀ (-2 * L) (2 * L))
      (intervalIntegrable_vol_v1 continuous_const (-2 * L) (2 * L))
      (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hinner_le_mid : ∀ x₀ ∈ Icc (-a) a,
      (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ 4 * L * B ^ 2 + 4 * R * M ^ 2 := by
    intro x₀ hx₀
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_nice.inner_integrable x₀ (-2 * L) (-a))
        (hg_nice.inner_integrable x₀ (-a) (2 * L)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_nice.inner_integrable x₀ (-a) a)
        (hg_nice.inner_integrable x₀ a (2 * L))]
    have h1 : (∫ x₁ in (-2 * L)..(-a), g x₀ x₁) ≤ 2 * R * M ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hna_le
        (hg_nice.inner_integrable x₀ (-2 * L) (-a))
        (intervalIntegrable_vol_v1 continuous_const (-2 * L) (-a))
        (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      dsimp [a] at hm
      linarith
    have h2 : (∫ x₁ in (-a)..a, g x₀ x₁) ≤ 4 * L * B ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hna_a
        (hg_nice.inner_integrable x₀ (-a) a)
        (intervalIntegrable_vol_v1 continuous_const (-a) a)
        (g := fun _ => B ^ 2) fun x₁ hx₁ => by
          dsimp [g]
          rw [perDisc_eq_on_interior hr0 hrR hRL hfin hx₀.1 hx₀.2 hx₁.1 hx₁.2]
          have hbd_xy := hbd (mkPlane x₀ x₁)
          have hmul := mul_self_le_mul_self (abs_nonneg _) hbd_xy
          simpa [← sq, sq_abs] using hmul
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2a_le : a - -a ≤ 4 * L := by dsimp [a]; linarith
      nlinarith [sq_nonneg B]
    have h3 : (∫ x₁ in a..(2 * L), g x₀ x₁) ≤ 2 * R * M ^ 2 := by
      have hm := intervalIntegral.integral_mono_on ha_le
        (hg_nice.inner_integrable x₀ a (2 * L))
        (intervalIntegrable_vol_v1 continuous_const a (2 * L))
        (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      dsimp [a] at hm
      linarith
    linarith
  change (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-2 * L) (-a))
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) (2 * L)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) a)
      (hg_nice.outer_integrable (-2 * L) (2 * L) a (2 * L))]
  have ho1 : (∫ x₀ in (-2 * L)..(-a), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      8 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hna_le
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-2 * L) (-a))
      (intervalIntegrable_vol_v1 continuous_const (-2 * L) (-a))
      (g := fun _ => 4 * L * M ^ 2) (fun x₀ _ => hinner_le_all x₀)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp [a] at hm
    linarith
  have ho2 : (∫ x₀ in (-a)..a, ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      16 * L ^ 2 * B ^ 2 + 16 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hna_a
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) a)
      (intervalIntegrable_vol_v1 continuous_const (-a) a)
      (g := fun _ => 4 * L * B ^ 2 + 4 * R * M ^ 2) hinner_le_mid
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have h2a_le : a - -a ≤ 4 * L := by dsimp [a]; linarith
    have hR0 : 0 ≤ R := by linarith
    have hL0 : 0 ≤ L := by linarith
    have hC_nonneg : 0 ≤ 4 * L * B ^ 2 + 4 * R * M ^ 2 := by positivity
    nlinarith
  have ho3 : (∫ x₀ in a..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      8 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on ha_le
      (hg_nice.outer_integrable (-2 * L) (2 * L) a (2 * L))
      (intervalIntegrable_vol_v1 continuous_const a (2 * L))
      (g := fun _ => 4 * L * M ^ 2) (fun x₀ _ => hinner_le_all x₀)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp [a] at hm
    linarith
  linarith

/-- **Sharp `√R` Disk-Finite Running-Radius Lower Bound (Beck 1987, Theorem 2A, All `R ≥ 1`):**
There exists an absolute constant `c > 0` such that for every `DiskFinite` planar set `A ⊆ ℝ²` and
every `R ≥ 1`, some closed disk of radius `r ∈ (0, R]` and center `x ∈ ℝ²` has discrepancy strictly
exceeding `c * √R`. -/
theorem beck_1987_lower_bound_sqrt_diskFinite :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane, DiskFinite A →
        ∀ R : ℝ, 1 ≤ R →
          ∃ r ∈ Set.Ioc (0 : ℝ) R, ∃ x : Plane,
            c * Real.sqrt R <
              |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
  obtain ⟨c_star, hc_star_pos, hradial⟩ := exists_dyadic_radial_integral_lower
  let c₁ : ℝ := min 1 (Real.sqrt (c_star / 16))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
  have hc₁_sq_le : 16 * c₁ ^ 2 ≤ c_star := by
    have hle : c₁ ≤ Real.sqrt (c_star / 16) := min_le_right _ _
    have hmul := mul_self_le_mul_self (le_of_lt hc₁_pos) hle
    rw [← sq, Real.mul_self_sqrt (by positivity)] at hmul
    linarith
  let R₀ : ℝ := max 64 (3000 / c_star + 1)
  have hR₀_ge64 : (64 : ℝ) ≤ R₀ := le_max_left _ _
  have hsqrtR₀_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr (by linarith)
  have hlarge : ∀ A : Set Plane, DiskFinite A → ∀ R : ℝ, R₀ ≤ R →
      ∃ r ∈ Set.Ioc (0 : ℝ) R, ∃ x : Plane,
        c₁ * Real.sqrt R <
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
    intro A hA R hR₀
    have hR64 : 64 ≤ R := le_trans (le_max_left _ _) hR₀
    have hR_large : 3000 / c_star + 1 ≤ R := le_trans (le_max_right _ _) hR₀
    by_contra hnot
    push Not at hnot
    set B : ℝ := c₁ * Real.sqrt R
    have hB_pos : 0 < B := by
      dsimp [B]
      exact mul_pos hc₁_pos (Real.sqrt_pos.mpr (by linarith))
    have hpt_bd : ∀ r ∈ Set.Ioc (0 : ℝ) R, ∀ y : Plane,
        |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B := hnot
    let L_nat : ℕ := ⌈R ^ 6⌉₊
    have hR6_ge1 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ (by linarith)
    have hL_ge_R6 : R ^ 6 ≤ (L_nat : ℝ) := Nat.le_ceil (R ^ 6)
    have hL_nat_ge1 : 1 ≤ L_nat := by
      have : (1 : ℝ) ≤ (L_nat : ℝ) := le_trans hR6_ge1 hL_ge_R6
      exact_mod_cast this
    set L : ℝ := (L_nat : ℝ)
    have hL_pos : 0 < L := by linarith
    have h2R_le_L : 2 * R ≤ L := by
      have hR5 : (2 : ℝ) ≤ R ^ 5 := by
        have : (64 : ℝ) ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) hR64 5
        linarith
      have hmul : 2 * R ≤ R ^ 5 * R := mul_le_mul_of_nonneg_right hR5 (by linarith)
      linarith [show R ^ 5 * R = R ^ 6 by ring]
    have hfin : (A ∩ torusBox L).Finite :=
      (hA 0 (4 * L)).subset (Set.inter_subset_inter_right A torusBox_subset_closedBall)
    let P : Finset Plane := hfin.toFinset
    have hP_box : ∀ p ∈ P, -2 * L ≤ p 0 ∧ p 0 ≤ 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 ≤ 2 * L := by
      intro p hp
      have hm : p ∈ A ∩ torusBox L := hfin.mem_toFinset.mp hp
      rcases hm.2 with ⟨h0l, h0u, h1l, h1u⟩
      exact ⟨h0l, le_of_lt h0u, h1l, le_of_lt h1u⟩
    let N : ℕ := 8 * L_nat
    set U : ℝ := 16 * L ^ 2 * B ^ 2 + 32 * L * R * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2
    have hmode_le_U : ∀ r ∈ Icc (R / 2) R,
        (∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) ≤ U := by
      intro r hr
      have hrIoc : r ∈ Ioc (0 : ℝ) R := ⟨by linarith [hr.1], hr.2⟩
      have hbessel := bessel_boxInt_le hL_pos (boxNice_perDisc L r P) (modeBox N)
      have hbox_le := boxInt_perDisc_sq_le hA hrIoc.1 hrIoc.2 h2R_le_L (le_of_lt hB_pos) hfin
        (fun y => hpt_bd r hrIoc y)
      have hcoeff_eq : (∑ m ∈ modeBox N, ‖fourierCoeff L (perDisc L r P) m‖ ^ 2) =
          ∑ m ∈ modeBox N,
            r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [fourierCoeff_perDisc_eq hrIoc.1 (le_trans hrIoc.2 (by linarith)) hP_box m,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hcoeff_eq] at hbessel
      exact le_trans hbessel hbox_le
    have hmode_cont : ∀ m : ℤ × ℤ,
        Continuous (fun r : ℝ =>
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) := fun m =>
      ((continuous_id.pow 4).mul
        ((isDiskRadialODESolution_diskRadial.continuous_F.comp
          (continuous_const.mul continuous_id)).pow 2)).mul continuous_const
    have hsum_cont : Continuous (fun r : ℝ =>
        ∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) :=
      continuous_sum_finset (modeBox N) fun m _ => hmode_cont m
    have hint_le : (∫ r in (R / 2)..R,
        ∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) ≤
        (R / 2) * U := by
      have hm := intervalIntegral.integral_mono_on (by linarith : R / 2 ≤ R)
        (intervalIntegrable_vol_v1 hsum_cont (R / 2) R)
        (intervalIntegrable_vol_v1 continuous_const (R / 2) R)
        (g := fun _ => U) hmode_le_U
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    rw [intervalIntegral_sum_finset (modeBox N) fun m _ =>
      intervalIntegrable_vol_v1 (hmode_cont m) (R / 2) R] at hint_le
    have hint_ge : 16 * c_star * L ^ 2 * R ^ 2 ≤
        ∑ m ∈ modeBox N,
          ∫ r in (R / 2)..R,
            r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
      have hterm_ge : ∀ m ∈ modeBox N,
          (c_star * R ^ 2) * ‖phiMode L P m‖ ^ 2 ≤
            ∫ r in (R / 2)..R,
              r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
        intro m hm
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          (hradial hR64 (omegaNorm_nonneg L m) (omegaNorm_le_thirty_two hL_nat_ge1 hm))
          (sq_nonneg _)
      calc
        16 * c_star * L ^ 2 * R ^ 2 = (c_star * R ^ 2) * (16 * L ^ 2) := by ring
        _ ≤ (c_star * R ^ 2) * (∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_phiMode_ge hL_nat_ge1 P) (by positivity)
        _ = ∑ m ∈ modeBox N, (c_star * R ^ 2) * ‖phiMode L P m‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ modeBox N,
              ∫ r in (R / 2)..R,
                r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hB2_eq : B ^ 2 = c₁ ^ 2 * R := by
      dsimp [B]
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ R)]
    have hRB2_le : 8 * L ^ 2 * R * B ^ 2 ≤ c_star * L ^ 2 * R ^ 2 := by
      rw [hB2_eq]
      have h1 : 8 * c₁ ^ 2 ≤ c_star := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L ^ 2 * R ^ 2 by positivity)
      linarith [show 8 * L ^ 2 * R * (c₁ ^ 2 * R) = (8 * c₁ ^ 2) * (L ^ 2 * R ^ 2) by ring]
    have hB_le_R2 : B ≤ R ^ 2 := by
      dsimp [B]
      have hsqrt_le : Real.sqrt R ≤ R := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R), Real.sqrt_nonneg R]
      have h1 : c₁ * Real.sqrt R ≤ 1 * R :=
        mul_le_mul hc₁_le1 hsqrt_le (Real.sqrt_nonneg R) zero_le_one
      nlinarith
    have hframe_le : 16 * L * R ^ 2 * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 ≤ 40000 * L ^ 2 := by
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have hM_le : 10 * Real.pi * R ^ 2 + 9 * B ≤ 50 * R ^ 2 := by
        have : 10 * Real.pi * R ^ 2 ≤ 40 * R ^ 2 := by nlinarith [sq_nonneg R]
        linarith
      have hM2_le : (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 ≤ (50 * R ^ 2) ^ 2 := by
        have hnonneg : 0 ≤ 10 * Real.pi * R ^ 2 + 9 * B := by positivity
        have hmul := mul_self_le_mul_self hnonneg hM_le
        simpa [← sq] using hmul
      have h1 := mul_le_mul_of_nonneg_left hM2_le (show 0 ≤ 16 * L * R ^ 2 by positivity)
      have hid : (16 * L * R ^ 2) * (50 * R ^ 2) ^ 2 = 40000 * L * R ^ 6 := by ring
      rw [hid] at h1
      have h2 : 40000 * L * R ^ 6 ≤ 40000 * L * L :=
        mul_le_mul_of_nonneg_left hL_ge_R6 (by positivity)
      linarith [show 40000 * L * L = 40000 * L ^ 2 by ring]
    have hRU_le : (R / 2) * U ≤ c_star * L ^ 2 * R ^ 2 + 40000 * L ^ 2 := by
      have hRU_eq : (R / 2) * U =
          8 * L ^ 2 * R * B ^ 2 + 16 * L * R ^ 2 * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 := by
        dsimp [U]
        ring
      linarith
    have hcomb : 16 * c_star * L ^ 2 * R ^ 2 ≤ c_star * L ^ 2 * R ^ 2 + 40000 * L ^ 2 :=
      le_trans hint_ge (le_trans hint_le hRU_le)
    have h15_le : 15 * c_star * R ^ 2 ≤ 40000 := by
      have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      have hmul : L ^ 2 * (15 * c_star * R ^ 2) ≤ L ^ 2 * 40000 := by linarith
      exact le_of_mul_le_mul_left hmul hL2_pos
    have hcR_ge : 3000 ≤ c_star * R := by
      have h1 : 3000 / c_star ≤ R := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_star_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc_star_pos)] at h2
    have h15_gt : 40000 < 15 * c_star * R ^ 2 := by
      have hmul := mul_le_mul hcR_ge hR64 (by norm_num) (by positivity)
      linarith [show c_star * R * R = c_star * R ^ 2 by ring]
    linarith
  let c : ℝ := min c₁ ((1 / 8) / Real.sqrt R₀)
  have hc_pos : 0 < c := lt_min hc₁_pos (by positivity)
  refine ⟨c, hc_pos, fun A hA R hR1 => ?_⟩
  by_cases hR : R₀ ≤ R
  · obtain ⟨r, hrIoc, x, hx⟩ := hlarge A hA R hR
    have hcle : c * Real.sqrt R ≤ c₁ * Real.sqrt R :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg R)
    exact ⟨r, hrIoc, x, lt_of_le_of_lt hcle hx⟩
  · have hR_le : R ≤ R₀ := le_of_not_ge hR
    have hrIoc : ((1 : ℝ) / 4) ∈ Set.Ioc (0 : ℝ) R := ⟨by norm_num, by linarith⟩
    have harea : Real.pi * ((1 : ℝ) / 4) ^ 2 = Real.pi / 16 := by ring
    have hdisc_ge : Real.pi / 16 ≤
        |((A ∩ Metric.closedBall (0 : Plane) (1 / 4)).ncard : ℝ) -
          Real.pi * ((1 : ℝ) / 4) ^ 2| := by
      rw [harea]
      exact natCast_sub_pi_div_sixteen_abs_ge _
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_le : Real.sqrt R ≤ Real.sqrt R₀ := Real.sqrt_le_sqrt hR_le
    have hc_le : c ≤ (1 / 8) / Real.sqrt R₀ := min_le_right _ _
    have hmul1 : c * Real.sqrt R ≤ ((1 / 8) / Real.sqrt R₀) * Real.sqrt R₀ :=
      mul_le_mul hc_le hsqrt_le (Real.sqrt_nonneg R) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hsqrtR₀_pos)] at hmul1
    exact ⟨1 / 4, hrIoc, 0, by linarith⟩

/-- **Exact `FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.lower`) Sharp `√r`
Lower Bound (Beck 1987, Theorem 2A):**
There exists `c > 0` such that for every infinite locally-finite planar set `A ⊆ ℝ²` and every
`r ≥ 1`, some closed disk of radius `ρ ∈ (0, r]` has discrepancy strictly greater than `c * √r`. -/
theorem erdos_989_variants_lower :
    ∃ c > (0 : ℝ), ∀ A : Set Plane, IsLocallyFinitePointSet A → ∀ r ≥ (1 : ℝ),
      ∃ ρ ∈ Set.Ioc (0 : ℝ) r, ∃ x : Plane,
        c * Real.sqrt r <
          |((A ∩ Metric.closedBall x ρ).ncard : ℝ) - Real.pi * ρ ^ 2| := by
  obtain ⟨c, hc, h⟩ := beck_1987_lower_bound_sqrt_diskFinite
  exact ⟨c, hc, fun A hA r hr => h A hA.2 r hr⟩

/-- **Exact `FormalConjectures/ErdosProblems/989.lean` (`erdos_989`) Main Unboundedness Theorem:**
For every infinite locally-finite planar set `A ⊆ ℝ²` and every `M : ℝ`, some closed disk of
positive radius `r > 0` has discrepancy strictly greater than `M`. -/
theorem erdos_989_formal_conjectures :
    ∀ A : Set Plane, IsLocallyFinitePointSet A → ∀ M : ℝ,
      ∃ r > (0 : ℝ), ∃ x : Plane,
        M < |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
  obtain ⟨c, hc_pos, hlow⟩ := erdos_989_variants_lower
  intro A hA M
  let K : ℝ := (max M 0 + 1) / c
  have hK_pos : 0 < K := by positivity
  let R : ℝ := max 1 (K ^ 2)
  have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
  obtain ⟨ρ, hρIoc, x, hx⟩ := hlow A hA R hR1
  have hK_le : K ≤ Real.sqrt R := by
    calc
      K = Real.sqrt (K ^ 2) := (Real.sqrt_sq (le_of_lt hK_pos)).symm
      _ ≤ Real.sqrt R := Real.sqrt_le_sqrt (le_max_right _ _)
  have hM_lt : M < c * Real.sqrt R := by
    have hmul : max M 0 + 1 ≤ c * Real.sqrt R := by
      have h1 := mul_le_mul_of_nonneg_left hK_le (le_of_lt hc_pos)
      dsimp [K] at h1
      rwa [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at h1
    linarith [le_max_left M 0]
  exact ⟨ρ, hρIoc.1, x, lt_trans hM_lt hx⟩

end
/-! ### Upstream module `Erdos989/ChordAreaApprox.lean` -/

/-!
# Exact Row-Sum Disk Decomposition & `O(√r)` Concave Secant Quadrature (`Erdos989.ChordAreaApprox`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 1 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `diskRowCount` and `ncard_range_rowSelector_inter_closedBall`: decomposes the exact lattice count
   `((Set.range (rowSelector u) ∩ Metric.closedBall x r).ncard : ℝ)` into horizontal 1D row counts,
   together with integer-periodicity, shift equivariance, and 2D triangle-inequality row monotonicity
   (`diskRowCount_le_of_ball_sandwich`).
2. `integral_chordProfile_eq_pi_mul_sq`: evaluates `∫ t in (y - r)..(y + r), chordProfile y r t = π r²`
   directly via the Fundamental Theorem of Calculus (`integral_eq_sub_of_hasDerivAt_of_le`).
3. `chordProfile_concave` & `abs_sum_chordLen_sub_pi_mul_sq_le`: zero-derivative secant/midpoint
   quadrature proving `|∑_{j ∈ [⌈y - r⌉, ⌊y + r⌋]} chordLen y r j - π r²| ≤ 20 √r` for all `r ≥ 2`.
-/

/-! ### Upstream module `Erdos989/MultiscaleBlocks.lean` -/

/-!
# Growing-Grid Multiscale Block Probability Law (`Erdos989.MultiscaleBlocks`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 2 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `abs_gridMean_shiftedIntervalCount_sub_le`: pure `Int.floor` proof of the exact `1 / M` (`≤ 2 / M`)
   discrete shift-grid expectation bias, eliminating linear bias across scales via growing grids
   `M_k = L_k^3` (`L_0 = 243`, `L_{k+1} = L_k^4`).
2. `subBlockEquiv`, `digitEquiv`, and `refineConfigEquiv`: odd-base symmetric sub-block tiling of
   `I_{k+1} = [-L_k^4, L_k^4)` into `L_k^3` disjoint translates of `I_k = [-L_k, L_k)` (`t = H_k`
   centered directly on `I_k`) together with exact coarse-to-fine grid refinement
   `Fin (L_k^3) × Fin (L_k^9) ≃ Fin (L_{k+1}^3)`.
3. `FinLaw` and `blockPackage : ∀ k : ℕ, BlockPackage k`: zero-measure-theory finite probability
   distributions carrying exact single-row uniformity (`Invariant I`), `(2 - L_k⁻¹)` centered
   second-moment control (`Invariant II`), ancestral sub-block discrepancy decomposition
   (`Invariant III`), and `(1 - L_k⁻⁴)⁻¹` shifted-refinement domination (`Invariant IV`) across all
   fourth-power scales `k : ℕ`.
-/

/-! ### 1. Exact `1 / M` (`≤ 2 / M`) Discrete Shift-Grid Expectation Bias -/

/-! ### 2. Fourth-Power Odd Scale Hierarchy, Symmetric Sub-Block Tiling & Digit Refinement -/

/-! ### 3. Zero-Measure-Theory Finite Probability Distributions (`FinLaw`) -/

/-! ### 3b. Direct Common-Shift Averaging & Equiv-Refinement Variance Preservation -/

/-! ### 4. Finite Band Net, Shift-Invariant `GoodBand_k`, and MGF Tail Bound -/

/-! ### 5. Inductive Multiscale Block Package (`k = 0, 1, 2, ...`) -/

/-! ### Upstream module `Erdos989/UpperBound.lean` -/

/-!
# Coherent Multiscale Limit & Beck's `O(√(r log r))` Upper Bound (`Erdos989.UpperBound`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 3 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `directProject` & `coherentChain`: constructs an infinite-fiber coherent tower of finite block
   configurations across all fourth-power scales `L_k` via `Finite.exists_infinite_fiber`, taking
   its monotone supremum `beckShiftRaw` / `[0, 1)`-normalized shift sequence `beckShift : ℤ → ℝ`.
2. `exists_goodBand_approx_on_translated_block`: transfers `BlockPackage.ancestral_good` from
   arbitrarily deep witnesses `rawWitness N` to `beckShiftRaw` within `2 / L_{m+1}^3` on every
   translated `2 L_{m+1}`-strip in `ℤ`.
3. `singleBlock_discrepancy_le`: sandwiches continuous disks `(x, r)` (`L_m ≤ r ≤ L_{m+1}`) between
   shrunk and expanded `(1 / P^6)`-net disks via the 2D Euclidean triangle inequality
   (`diskRowCount_le_of_ball_sandwich`), bounding single-block row count error by `150 √(r log r)`.
4. `beck_1987_upper_bound_explicit`: covers any disk of radius `r ≥ L_1` by `4` disjoint translated
   `2 L_{m+1}`-blocks and combines with `abs_sum_chordLen_sub_pi_mul_sq_le` (`O(√r)`), proving
   Beck's global infinite locally-finite planar point set `O(√(r log r))` upper bound unconditionally.
-/

/-! ### 1. Direct Multi-Step Central Projection & Coherent Infinite-Fiber Tower -/

/-! ### 2. Global Limit Shift Sequence `beckShift : ℤ → [0, 1)` & Block Ancestral Transfer -/

/-! ### 3. Single `L_{m+1}`-Block Continuous-to-Net Discrepancy Bound -/

/-! ### 4. Global 4-Block Covering & `beck_1987_upper_bound_explicit` -/

/-! ### Upstream module `Erdos989.lean` -/

/-!
# Erdős Problem #989 (`JSP-000822`) — Main Library Root

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).
-/

/-! ### Upstream module `Solution.lean` -/

/-!
# Proof of Erdős Problem #989 (`JSP-000822`) — Palomar Solution Module

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

The public definitions and theorem statements below match `Challenge.lean` verbatim (`0` dependency
on `Challenge`, as required by `lake comparator`). All ten exported challenge theorems — including
direct stock-Mathlib counterparts of all three theorems in `FormalConjectures/ErdosProblems/989.lean`
(`erdos_989`, `erdos_989.variants.lower` at sharp `c * √r`, and `erdos_989.variants.upper`) plus the
strengthened global-set uniform running-radius bound `erdos_989.variants.upper_global` and the
`ℝ≥0∞`-valued complete-lattice theorems — are proved unconditionally (`0` `sorry`s, `0` custom
axioms, `0` `native_decide`) via `Erdos989.LowerBound`, `Erdos989.UpperBound`, and `Erdos989.Basic`.
-/

namespace Erdos989Challenge

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A ⊆ ℝ²` is an infinite locally-finite (infinite discrete) planar point set if `A` is infinite
and every closed disk meets `A` in finitely many points. -/
def IsLocallyFinitePointSet (A : Set Plane) : Prop :=
  A.Infinite ∧ ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

/-- Alias matching `FormalConjectures/ErdosProblems/989.lean` (`Erdos989.IsInfiniteDiscrete`). -/
abbrev IsInfiniteDiscrete (A : Set Plane) : Prop :=
  IsLocallyFinitePointSet A

/-- Real-valued closed-disk discrepancy `||A ∩ B(x, r)| - π r²|` matching
`FormalConjectures/ErdosProblems/989.lean` (`Erdos989.discrepancy`). -/
noncomputable def discrepancy (A : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2|

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989`) Main Question:**
Discharged unconditionally via `Erdos989.erdos_989_formal_conjectures`. -/
theorem erdos_989 :
    ∀ A : Set Plane, IsInfiniteDiscrete A → ∀ M : ℝ,
      ∃ r > (0 : ℝ), ∃ x : Plane, M < discrepancy A x r :=
  Erdos989.erdos_989_formal_conjectures

end Erdos989Challenge

/-- Erdős Problem 989: for every infinite set `A` of points in the plane with finitely many points in
every disc, and every `M`, some closed disc of some radius `r > 0` has discrepancy `||A ∩ C| - π r²|`
larger than `M`. -/
theorem erdos_989 :
    ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A.Infinite →
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) →
      ∀ M : ℝ, ∃ r > (0 : ℝ), ∃ x : EuclideanSpace ℝ (Fin 2),
        M < |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| :=
  fun A hA hfin M => Erdos989Challenge.erdos_989 A ⟨hA, hfin⟩ M

#print axioms erdos_989
-- 'Erdos989.erdos_989' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos989
