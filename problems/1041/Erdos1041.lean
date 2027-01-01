import Mathlib

namespace Erdos1041

/-
# Erdős Problem 1041

Let $f(z)=\prod_{i=1}^n(z-z_i)\in \mathbb{C}[z]$ with $\lvert z_i\rvert < 1$ for all $i$. Must there
always exist a path of length less than $2$ in
\[\{ z: \lvert f(z)\rvert < 1\}\]
which connects two of the roots of $f$?

The answer is **no**: there is a counterexample of degree $7$, found by ani. `erdos_1041` proves it,
with length measured as the one-dimensional Hausdorff measure of the image of the path.

Formalised by Will Cook in `wcook04/plectis-erdos-lean`
(`verification/FC1041HausdorffCounterexample/lean/ErdosProblems/Erdos1041/Counterexample/HausdorffLength.lean`);
the 12 modules forming its import closure are flattened here in dependency order, with the `module`
and `public` keywords removed. Upstream uses Lean 4.29.1; the proof is compiled here with Lean
4.33.1. The final theorem `erdos_1041` is upstream's `erdos1041_hausdorff_negation`. A renamed
Mathlib class and five proof steps were adjusted for that version. No mathematical content is
changed.

Declarations that `erdos_1041` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/Defs.lean` -/

/-!
External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of the shared interface (constants, polynomials, target statement,
and the slice obligations S1-S5 consumed by S6) from
`ani_degree7_counterexample.tex`.

# Erdős problem #1041: one concrete degree-seven counterexample

Erdős, Herzog and Piranian (1958, Problem 5) asked whether a monic polynomial
with all zeros in the open unit disc must admit a path of length less than two
inside `{z : ‖p z‖ < 1}` joining two of its zeros.  The external paper answers
this negatively with a one-parameter family `f_s`.  This file fixes the single
parameter value `s = 10⁻⁶` and carries the resulting concrete objects.

## What this file is

This file supplies the shared constants, polynomials and proposition-level
interface.  Its three elementary value identities are proved here.  The
formalisation is cut into six proof slices; each slice proves its own
obligations in its own file, and `Assembly.lean` composes those checked results.
No admitted theorem is introduced here.

| slice | file | owns |
|---|---|---|
| S1 | `Algebra.lean` | the exact identities and rational inequalities of §3 |
| S2 | `Components.lean` | Lemma 2.1 part (i) only |
| S3 | `Bottleneck.lean` | Lemma 2.3 and Corollary 2.4 for an arbitrary polynomial |
| S4 | `InstanceCritical.lean` | the concrete root and critical-point data for `f` |
| S5 | `InstanceConnectivity.lean` | the two explicit paths inside `Ω(f)` |
| S7 | `InstanceBarriers.lean` | two explicit barriers in `{‖f‖ ≥ 1}` |
| S6 | `Assembly.lean` | `erdos1041_counterexample` from S1-S5 and S7 |

## Hard rules carried from `FORMALISATION_PLAN.md`

* every constant is an exact rational or Gaussian rational;
* no `Float`, no `native_decide`, no `decide` on a real-number fact;
* admitted axioms are `propext`, `Classical.choice`, `Quot.sound` only;
* a slice never reproves another slice's obligation and never alters its
  statement.

## Provenance

The mathematics is ani's.  We formalise; we did not discover.
-/

noncomputable section

open scoped ComplexConjugate _root_.ENNReal

namespace Counterexample

/-! ## §1  The exact constants

All of §1 is rational.  `s` is the single parameter value at which the whole
formalisation is carried out; `VERIFICATION_RECEIPT.md` records the verified
margins at exactly this `s`.
-/

/-- The parameter of the family, fixed once and for all at `10⁻⁶`.
The receipt checks that the claimed critical-point configuration holds here
(exactly one critical point inside the lemniscate). -/
def s : ℚ := 1 / 10 ^ 6

/-- `ε = s²= 10⁻¹²`, the scaling of the coordinate `z = ρ ε w`. -/
def ε : ℚ := s ^ 2

/-- `ρ = 1 - s¹⁶ = 1 - 10⁻⁹⁶`, the contraction that moves the seven zeros
strictly inside the unit disc. -/
def ρ : ℚ := 1 - s ^ 16

/-- `t = 417/40`, the shape parameter of the model polynomial (paper (3.1)). -/
def t : ℚ := 417 / 40

/-- `A = -5 + 12t - 3t² = -329507/1600` (paper (3.1)). -/
def A : ℚ := -5 + 12 * t - 3 * t ^ 2

/-- `B = -4 + 4t + 6t² = 551827/800` (paper (3.1)). -/
def B : ℚ := -4 + 4 * t + 6 * t ^ 2

/-- `C = t(-8 + 15t - 2t²) = -23013813/32000` (paper (3.1)). -/
def Cconst : ℚ := t * (-8 + 15 * t - 2 * t ^ 2)

theorem A_value : A = -329507 / 1600 := by
  unfold A t; norm_num

theorem B_value : B = 551827 / 800 := by
  unfold B t; norm_num

theorem Cconst_value : Cconst = -23013813 / 32000 := by
  unfold Cconst t; norm_num

/-- `a = A - i s`, a Gaussian rational (paper §1.1). -/
def a : ℂ := (A : ℂ) - (s : ℂ) * Complex.I

/-- `b = i B + (9/5) s`, a Gaussian rational (paper §1.1). -/
def b : ℂ := Complex.I * (B : ℂ) + (9 / 5 : ℚ) * (s : ℂ)

/-- `c = -C - (162/25) i s`, a Gaussian rational (paper §1.1). -/
def c : ℂ := -(Cconst : ℂ) - (162 / 25 : ℚ) * (s : ℂ) * Complex.I

/-! ## §2  The polynomials

`F` is the paper's `F_s` at `s = 10⁻⁶`, written out coefficient by coefficient.
`f z = ρ⁷ F (z / ρ)` is the monic degree-seven counterexample: the rescaling
multiplies the coefficient of `zᵏ` by `ρ^(7-k)`, which is how `f` is spelled
here.  Nothing is divided, so `f` is visibly a polynomial with Gaussian-rational
coefficients.
-/

/-- The paper's `F_s` at `s = 10⁻⁶` (paper (1.3)):
`F z = z⁷ - 1 + ε⁴(a z³ - conj a z⁴) + ε⁵(b z² - conj b z⁵) + ε⁶(c z - conj c z⁶)`. -/
def F : Polynomial ℂ :=
  Polynomial.X ^ 7
    + Polynomial.C (-(ε : ℂ) ^ 6 * conj c) * Polynomial.X ^ 6
    + Polynomial.C (-(ε : ℂ) ^ 5 * conj b) * Polynomial.X ^ 5
    + Polynomial.C (-(ε : ℂ) ^ 4 * conj a) * Polynomial.X ^ 4
    + Polynomial.C ((ε : ℂ) ^ 4 * a) * Polynomial.X ^ 3
    + Polynomial.C ((ε : ℂ) ^ 5 * b) * Polynomial.X ^ 2
    + Polynomial.C ((ε : ℂ) ^ 6 * c) * Polynomial.X
    + Polynomial.C (-1)

/-- The counterexample `f z = ρ⁷ F (z/ρ)` (paper (1.3)), monic of degree seven,
written with the coefficient of `zᵏ` scaled by `ρ^(7-k)`. -/
def f : Polynomial ℂ :=
  Polynomial.X ^ 7
    + Polynomial.C (-(ρ : ℂ) * (ε : ℂ) ^ 6 * conj c) * Polynomial.X ^ 6
    + Polynomial.C (-(ρ : ℂ) ^ 2 * (ε : ℂ) ^ 5 * conj b) * Polynomial.X ^ 5
    + Polynomial.C (-(ρ : ℂ) ^ 3 * (ε : ℂ) ^ 4 * conj a) * Polynomial.X ^ 4
    + Polynomial.C ((ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4 * a) * Polynomial.X ^ 3
    + Polynomial.C ((ρ : ℂ) ^ 5 * (ε : ℂ) ^ 5 * b) * Polynomial.X ^ 2
    + Polynomial.C ((ρ : ℂ) ^ 6 * (ε : ℂ) ^ 6 * c) * Polynomial.X
    + Polynomial.C (-(ρ : ℂ) ^ 7)

/-! ### The model polynomials of §3 and §4 -/

/-- `P w = -i S(-i w) = w⁷ + A w³ + i B w² - C w` (paper (3.2)). -/
def P : Polynomial ℂ :=
  Polynomial.X ^ 7 + Polynomial.C (A : ℂ) * Polynomial.X ^ 3
    + Polynomial.C (Complex.I * (B : ℂ)) * Polynomial.X ^ 2
    + Polynomial.C (-(Cconst : ℂ)) * Polynomial.X

/-- `G w = -i w³ + (9/5) w² - (162/25) i w` (paper (3.5)).  `Re G` is the
first-order displacement of the lemniscate condition at a critical point of
`P`, and it is positive at exactly one of the six. -/
def G : Polynomial ℂ :=
  Polynomial.C (-Complex.I) * Polynomial.X ^ 3
    + Polynomial.C ((9 / 5 : ℚ) : ℂ) * Polynomial.X ^ 2
    + Polynomial.C (-(162 / 25 : ℚ) * Complex.I) * Polynomial.X

/-- `E_s w = -conj a w⁴ - s⁴ conj b w⁵ - s⁸ conj c w⁶` (paper (4.1)). -/
def E : Polynomial ℂ :=
  Polynomial.C (-conj a) * Polynomial.X ^ 4
    + Polynomial.C (-(s : ℂ) ^ 4 * conj b) * Polynomial.X ^ 5
    + Polynomial.C (-(s : ℂ) ^ 8 * conj c) * Polynomial.X ^ 6

/-- `Q_s = P + s G + s² E_s` (paper (4.1)), the scaled model at `s = 10⁻⁶`.
It satisfies the exact scaling identity `F(ε w) = -1 + ε⁷ Q_s(w)` (paper (4.4)). -/
def Q : Polynomial ℂ :=
  P + Polynomial.C ((s : ℂ)) * G + Polynomial.C ((s : ℂ) ^ 2) * E

/-! ### The ray data of §3.2 -/

/-- The seventh roots of unity `u_j = e^{2πij/7}` (paper §3.2). -/
def u (j : ℕ) : ℂ := Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / 7)

/-! ## §3  Lemniscates, components, paths -/

/-- The strict lemniscate `Ω(p) = {z : ‖p z‖ < 1}` (paper §1). -/
def Omega (p : Polynomial ℂ) : Set ℂ := {z : ℂ | ‖p.eval z‖ < 1}

/-- Path length as total variation on `[0,1]`; `⊤` for non-rectifiable paths.
This is the paper's `length(γ)` for a path `γ : [0,1] → ℂ`, with the
convention of §1.3 that the length may be infinite. -/
def pathLength (γ : ℝ → ℂ) : ENNReal := eVariationOn γ (Set.Icc 0 1)

/-- The quadratic factor `𝒜(z) = (p(c+z) - p(c)) / z²` of Corollary 2.4, as a
polynomial by continuation at zero.  This is the correct object only when `c`
is a critical point of `p`, which is the only case in which it is used. -/
def shiftQuad (p : Polynomial ℂ) (cc : ℂ) : Polynomial ℂ :=
  (p.comp (Polynomial.X + Polynomial.C cc) - Polynomial.C (p.eval cc)) /ₘ
    (Polynomial.X ^ 2)

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/Components.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of Lemma 2.1 from `ani_degree7_counterexample.tex`. -/

/-
Integration: move the S2 declaration out of Defs before importing this module.
The supplied Defs is preserved under input/; see DEFS_DELTAS.md.
Repaired and compiled against Mathlib v4.29.1 (commit 5e932f97).
-/

noncomputable section

open _root_.Set _root_.Filter _root_.Topology

namespace Counterexample

/-- A proper local homeomorphism from a Hausdorff space is a covering map.
No surjectivity, local compactness, or separation assumption on the base is needed.
The fibre is allowed to be empty, as in Mathlib's definition of a covering map. -/
theorem s2_isCoveringMap_of_isProperMap_of_isLocalHomeomorph
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {g : E → X} (hproper : IsProperMap g) (hlocal : IsLocalHomeomorph g) :
    IsCoveringMap g := by
  classical
  intro x
  let F : Type _ := g ⁻¹' {x}
  have hfibre : IsCompact (g ⁻¹' {x}) :=
    hproper.isCompact_preimage isCompact_singleton
  choose e he_source he_eq using (fun a : F => hlocal a.val)
  -- Compactness and local injectivity make the fibre finite.
  obtain ⟨t, ht⟩ := hfibre.elim_finite_subcover
    (fun a : F => (e a).source) (fun a => (e a).open_source) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, he_source ⟨y, hy⟩⟩)
  have hall : ∀ a : F, a ∈ t := by
    intro a
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (ht a.property)
    have hab' : a = b := by
      apply Subtype.ext
      apply (e b).injOn hab (he_source b)
      rw [← he_eq b]
      exact (show g a.val = x from a.property).trans
        (show g b.val = x from b.property).symm
    exact hab'.symm ▸ hb
  have hfinite : (g ⁻¹' {x}).Finite := by
    have hset : g ⁻¹' {x} = Subtype.val '' (↑t : Set F) := by
      ext y
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, hall ⟨y, hy⟩, rfl⟩
      · rintro ⟨a, _, rfl⟩
        exact a.property
    rw [hset]
    exact t.finite_toSet.image Subtype.val
  letI : Fintype F := hfinite.fintype
  letI : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr (by
    intro a
    have hset : (Subtype.val : F → E) ⁻¹' (e a).source = {a} := by
      ext b
      constructor
      · intro hb
        apply Subtype.ext
        apply (e a).injOn hb (he_source a)
        rw [← he_eq a]
        exact (show g b.val = x from b.property).trans
          (show g a.val = x from a.property).symm
      · intro hb
        have hba : b = a := hb
        subst b
        exact he_source a
    rw [← hset]
    exact (e a).open_source.preimage continuous_subtype_val)
  -- Separate the finitely many inverse charts in the total space.
  obtain ⟨N, hN, hNdisjoint⟩ := hfinite.t2_separation
  let V : F → Set E := fun a => (e a).source ∩ N a.val
  have hVopen (a : F) : IsOpen (V a) :=
    (e a).open_source.inter (hN a.val).2
  have hVmem (a : F) : a.val ∈ V a := ⟨he_source a, (hN a.val).1⟩
  have hVdisjoint : ∀ a b : F, a ≠ b → Disjoint (V a) (V b) := by
    intro a b hab
    exact (hNdisjoint a.property b.property
      (fun h => hab (Subtype.ext h))).mono inter_subset_right inter_subset_right
  let W : Set X := (⋂ a : F, g '' V a) ∩ (g '' (⋃ a : F, V a)ᶜ)ᶜ
  have hWopen : IsOpen W :=
    (isOpen_iInter_of_finite (fun a => hlocal.isOpenMap _ (hVopen a))).inter
      (hproper.isClosedMap _ (isOpen_iUnion hVopen).isClosed_compl).isOpen_compl
  have hxW : x ∈ W := by
    constructor
    · apply mem_iInter.mpr
      intro a
      exact ⟨a.val, hVmem a, a.property⟩
    · rintro ⟨y, hy, hgy⟩
      exact hy (mem_iUnion.mpr ⟨⟨y, hgy⟩, hVmem ⟨y, hgy⟩⟩)
  have hWpreopen : IsOpen (g ⁻¹' W) := hWopen.preimage hproper.continuous
  have hcover : ∀ y : g ⁻¹' W, ∃ a : F, y.val ∈ V a := by
    intro y
    by_contra h
    apply y.property.2
    refine ⟨y.val, ?_, rfl⟩
    intro hmem
    obtain ⟨a, ha⟩ := mem_iUnion.mp hmem
    exact h ⟨a, ha⟩
  choose idx hidx using hcover
  have hidx_eq {y : g ⁻¹' W} {a : F} (hy : y.val ∈ V a) : idx y = a := by
    by_contra h
    exact (Set.disjoint_left.mp (hVdisjoint (idx y) a h)) (hidx y) hy
  -- Each inverse branch maps W to its designated chart, not merely to the fibre.
  have hinv (a : F) (w : W) :
      (e a).symm w.val ∈ V a ∧ g ((e a).symm w.val) = w.val := by
    obtain ⟨y, hy, hgy⟩ := mem_iInter.mp w.property.1 a
    have heq : (e a).symm w.val = y := by
      rw [← hgy, he_eq a]
      exact (e a).left_inv hy.1
    exact ⟨by rw [heq]; exact hy, by rw [heq]; exact hgy⟩
  have htarget (a : F) (w : W) : w.val ∈ (e a).target := by
    obtain ⟨y, hy, hgy⟩ := mem_iInter.mp w.property.1 a
    rw [← hgy, he_eq a]
    exact (e a).map_source hy.1
  have hidx_cont : Continuous idx := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hn : ∀ᶠ y' in 𝓝 y, y'.val ∈ V (idx y) :=
      ((hVopen (idx y)).preimage continuous_subtype_val).mem_nhds (hidx y)
    have heq : (fun _ : g ⁻¹' W => idx y) =ᶠ[𝓝 y] idx := by
      filter_upwards [hn] with y' hy'
      exact (hidx_eq hy').symm
    exact tendsto_const_nhds.congr' heq
  let H : (g ⁻¹' W) → W × F := fun y => (⟨g y.val, y.property⟩, idx y)
  have hHcont : Continuous H := by
    have hfirst : Continuous (fun y : g ⁻¹' W => (⟨g y.val, y.property⟩ : W)) :=
      (hproper.continuous.comp continuous_subtype_val).subtype_mk _
    exact hfirst.prodMk hidx_cont
  let inv : W × F → E := fun wa => (e wa.2).symm wa.1.val
  have hinv_cont : Continuous inv := by
    apply continuous_iff_continuousAt.mpr
    intro wa
    have hn : ∀ᶠ wb : W × F in 𝓝 wa, wb.2 = wa.2 :=
      (continuous_snd.tendsto wa) ((isOpen_discrete {wa.2}).mem_nhds rfl)
    have heq : (fun wb : W × F => (e wa.2).symm wb.1.val) =ᶠ[𝓝 wa] inv := by
      filter_upwards [hn] with wb hwb
      simp only [inv, hwb]
    have hfst : ContinuousAt (fun wb : W × F => (wb.1 : X)) wa :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have hb : Tendsto (fun wb : W × F => (e wa.2).symm wb.1.val)
        (𝓝 wa) (𝓝 (inv wa)) :=
      Filter.Tendsto.comp ((e wa.2).symm.continuousAt (htarget wa.2 wa.1)) hfst
    exact hb.congr' heq
  let G : W × F → (g ⁻¹' W) := fun wa =>
    ⟨inv wa, by
      change g ((e wa.2).symm wa.1.val) ∈ W
      rw [(hinv wa.2 wa.1).2]
      exact wa.1.property⟩
  have hGcont : Continuous G := hinv_cont.subtype_mk _
  have hleft : ∀ y, G (H y) = y := by
    intro y
    apply Subtype.ext
    change (e (idx y)).symm (g y.val) = y.val
    have hgy : g y.val = (e (idx y)) y.val := congrFun (he_eq (idx y)) y.val
    rw [hgy]
    exact (e (idx y)).left_inv (hidx y).1
  have hright : ∀ wa, H (G wa) = wa := by
    intro wa
    apply Prod.ext
    · apply Subtype.ext
      exact (hinv wa.2 wa.1).2
    · exact hidx_eq (hinv wa.2 wa.1).1
  let homeo : (g ⁻¹' W) ≃ₜ W × F :=
    { toFun := H
      invFun := G
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hHcont
      continuous_invFun := hGcont }
  exact ⟨inferInstance, W, hxW, hWopen, hWpreopen, homeo, fun _ => rfl⟩

/-- A connected covering of a simply connected, locally path connected base is
injective. Nonemptiness of the total space is not needed in the statement. -/
theorem s2_covering_injective
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {g : E → X} (hcover : IsCoveringMap g) : Function.Injective g := by
  intro a b hab
  obtain ⟨σ, hσ, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (g a) a rfl
  have hcomp : g ∘ (σ ∘ g) = g ∘ (id : E → E) := by
    funext e
    exact congrFun hσ.2 (g e)
  have hleft : (σ : X → E) ∘ g = (id : E → E) :=
    hcover.eq_of_comp_eq (σ.continuous.comp hcover.continuous)
      continuous_id hcomp a hσ.1
  calc
    a = σ (g a) := (congrFun hleft a).symm
    _ = σ (g b) := congrArg σ hab
    _ = b := congrFun hleft b

/-- The inclusion of a connected component into its ambient subspace is
closed. This avoids proving a separate formula for the component's frontier. -/
theorem s2_isClosedEmbedding_componentIn_inclusion
    {E : Type*} [TopologicalSpace E] {S : Set E} {z : E} (hz : z ∈ S) :
    IsClosedEmbedding (Set.inclusion (connectedComponentIn_subset S z)) := by
  let U : Set E := connectedComponentIn S z
  let ι : U → S := Set.inclusion (connectedComponentIn_subset S z)
  have hrange : Set.range ι = connectedComponent (⟨z, hz⟩ : S) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u.val ∈ connectedComponentIn S z := u.property
      rw [connectedComponentIn_eq_image hz] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      have heq : v = ι u := Subtype.ext hvu
      exact heq ▸ hv
    · intro hv
      have hvU : v.val ∈ U := by
        change v.val ∈ connectedComponentIn S z
        rw [connectedComponentIn_eq_image hz]
        exact ⟨v, hv, rfl⟩
      exact ⟨⟨v.val, hvU⟩, rfl⟩
  refine ⟨IsEmbedding.inclusion (connectedComponentIn_subset S z), ?_⟩
  change IsClosed (Set.range ι)
  rw [hrange]
  exact isClosed_connectedComponent

/-- Lemma 2.1 (i), minimal form: a component of `Ω(p)` containing two distinct
zeros of `p` contains a zero of `p'`.

This is the step that forces every "short" pair into the single distinguished
component: any component with two zeros has degree at least two, hence at least
one critical point.

Owner: slice S2. -/
theorem s2_two_zeros_gives_critical_point
    (p : Polynomial ℂ) (hp : 0 < p.natDegree) (z : ℂ) (hz : z ∈ Omega p)
    (w₁ w₂ : ℂ) (hw₁ : w₁ ∈ connectedComponentIn (Omega p) z)
    (hw₂ : w₂ ∈ connectedComponentIn (Omega p) z) (hne : w₁ ≠ w₂)
    (hr₁ : p.IsRoot w₁) (hr₂ : p.IsRoot w₂) :
    ∃ cc ∈ connectedComponentIn (Omega p) z, (Polynomial.derivative p).IsRoot cc := by
  classical
  by_contra hcrit
  have hderiv : ∀ u ∈ connectedComponentIn (Omega p) z,
      (Polynomial.derivative p).eval u ≠ 0 := by
    intro u hu hzero
    exact hcrit ⟨u, hu, hzero⟩
  let D : Set ℂ := {w : ℂ | ‖w‖ < 1}
  let U : Set ℂ := connectedComponentIn (Omega p) z
  have hDopen : IsOpen D := isOpen_lt continuous_norm continuous_const
  have hOopen : IsOpen (Omega p) := isOpen_lt p.continuous.norm continuous_const
  have hUopen : IsOpen U := hOopen.connectedComponentIn
  have hUsub : U ⊆ Omega p := connectedComponentIn_subset (Omega p) z
  let q : U → D := fun u => ⟨p.eval u.val, hUsub u.property⟩
  have hqcont : Continuous q :=
    (p.continuous.comp continuous_subtype_val).subtype_mk _
  -- The polynomial is proper; restrict its base to D and its domain to the
  -- relatively closed component. No assertion that U is closed in ℂ is used.
  have hpdegree : 0 < p.degree := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hp) (Polynomial.natDegree_le_of_degree_le h)
  have hpglobal : IsProperMap p.eval := p.isProperMap_eval hpdegree
  have hqproper : IsProperMap q := by
    have hpD := hpglobal.restrictPreimage D
    have hinc := (s2_isClosedEmbedding_componentIn_inclusion hz).isProperMap
    exact hpD.comp hinc
  -- Non-vanishing of p' supplies inverse-function charts on U.
  have hpLocal : IsLocalHomeomorphOn p.eval U := by
    intro u hu
    have hd := (p.hasStrictDerivAt u).hasStrictFDerivAt_equiv (hderiv u hu)
    exact ⟨hd.toOpenPartialHomeomorph p.eval,
      hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hUinc : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
    hUopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hscalar : IsLocalHomeomorph (fun u : U => p.eval u.val) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hpLocal.comp hUinc.isLocalHomeomorphOn (fun u _ => u.property))
  have hDinc : IsLocalHomeomorph (Subtype.val : D → ℂ) :=
    hDopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hqlocal : IsLocalHomeomorph q := hscalar.of_comp hDinc hqcont
  have hqcover : IsCoveringMap q :=
    s2_isCoveringMap_of_isProperMap_of_isLocalHomeomorph hqproper hqlocal
  -- Only the disc, not the lemniscate component, needs to be simply connected.
  have hDconvex : Convex ℝ D := by
    have hball : Convex ℝ (Metric.ball (0 : ℂ) (1 : ℝ)) := convex_ball _ _
    simpa only [D, Metric.ball, _root_.dist_zero_right] using hball
  have hDzero : (0 : ℂ) ∈ D := by simp [D]
  letI : ContractibleSpace D := hDconvex.contractibleSpace ⟨0, hDzero⟩
  letI : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  letI : LocallyPathConnectedSpace D := hDopen.locPathConnectedSpace
  letI : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr hz)
  have hqinj : Function.Injective q := s2_covering_injective hqcover
  have heq : q ⟨w₁, hw₁⟩ = q ⟨w₂, hw₂⟩ := by
    apply Subtype.ext
    change p.eval w₁ = p.eval w₂
    exact (show p.eval w₁ = 0 from hr₁).trans (show p.eval w₂ = 0 from hr₂).symm
  exact hne (congrArg Subtype.val (hqinj heq))

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/Bottleneck.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of Lemma 2.3 and Corollary 2.4 from `ani_degree7_counterexample.tex`. -/

/-!
This module owns slice S3 and declares `s3_bottleneck_length` at the interface
name and statement, with no `sorry`.

The proof isolates two topological hypotheses.  The covering hypothesis is
`s3_bottleneck_isCoveringMap`.  The
connectedness hypothesis is replaced by the sharper
`bottleneck_slit_preimage_near`: the holomorphic square root of `𝒜/â` supplies
the paper's quadratic coordinate `ψ`, its two branches `ψ = ±η` give two
preimages of each slit point next to `cc`, `hzeros` makes the covering
two-sheeted, and a third preimage anywhere in the component would produce a
third preimage of a nearby point of the slit disc.  So every slit preimage in
the component is one of the two local branches, hence inside the disk-criterion
radius.  Neither Rouché's theorem nor the argument principle is used; see
`bottleneck_ball_subset_image` and `bottleneck_sublevel_isPreconnected`.
-/

noncomputable section

open _root_.Topology

namespace Counterexample

/-! ### Two `ℝ`-on-`ℂ` scalar-action instances

`StarConvex ℝ (0 : ℂ)` elaborates its `SMul ℝ ℂ` to `Algebra.toSMul` (through
`NormedAlgebra ℝ ℂ`), and for that particular instance path Mathlib v4.29.1 does
not resolve `ContinuousSMul ℝ ℂ` or `NormSMulClass ℝ ℂ` by typeclass search.
Both are true and are proved here from `Complex.real_smul`, which rewrites the
action to multiplication by the real coercion.  They are `private`: nothing
outside this file needs them. -/

private instance instContinuousSMulRealComplex : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    have hfun : (fun p : ℝ × ℂ => p.1 • p.2) = fun p : ℝ × ℂ => (p.1 : ℂ) * p.2 := by
      funext p
      exact Complex.real_smul
    rw [hfun]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

private instance instNormSMulClassRealComplex : NormSMulClass ℝ ℂ where
  norm_smul r z := by
    rw [show r • z = (r : ℂ) * z from Complex.real_smul, norm_mul]
    simp

/-- The displacement parametrisation of the paper's radial slit. -/
def bottleneckSlit (v : ℂ) : Set ℂ :=
  {w | ∃ t : ℝ, 0 ≤ t ∧ t < 1 - ‖v‖ ∧
    w = v + (t : ℂ) * (v / (‖v‖ : ℂ))}

/-- The displacement parametrisation agrees with the radius parametrisation. -/
theorem bottleneckSlit_iff (v w : ℂ) (hv : v ≠ 0) :
    w ∈ bottleneckSlit v ↔
      ∃ r : ℝ, ‖v‖ ≤ r ∧ r < 1 ∧
        w = (r : ℂ) * (v / (‖v‖ : ℂ)) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnC : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hbase : (‖v‖ : ℂ) * (v / (‖v‖ : ℂ)) = v := by
    rw [mul_comm, div_mul_cancel₀ _ hnC]
  constructor
  · rintro ⟨t, ht, ht', hw⟩
    refine ⟨‖v‖ + t, by linarith, by linarith, ?_⟩
    rw [hw, Complex.ofReal_add, add_mul, hbase]
  · rintro ⟨r, hr, hr', hw⟩
    refine ⟨r - ‖v‖, sub_nonneg.mpr hr, by linarith, ?_⟩
    rw [hw, Complex.ofReal_sub, sub_mul, hbase]
    ring

/-- The initial point belongs to the slit when it lies in the unit disc. -/
theorem bottleneckSlit_self (v : ℂ) (hv : ‖v‖ < 1) :
    v ∈ bottleneckSlit v := by
  refine ⟨0, le_rfl, by linarith, ?_⟩
  simp

/-- Zero is not on the slit associated with a nonzero critical value. -/
theorem zero_not_mem_bottleneckSlit (v : ℂ) (hv : v ≠ 0) :
    (0 : ℂ) ∉ bottleneckSlit v := by
  intro hzero
  obtain ⟨r, hr, -, heq⟩ := (bottleneckSlit_iff v 0 hv).mp hzero
  have hrpos : 0 < r := (norm_pos_iff.mpr hv).trans_le hr
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hrpos)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnC : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  exact (mul_ne_zero hrC (div_ne_zero hv hnC)) heq.symm

/-- The distance along the slit is strictly smaller than its remaining radius. -/
theorem bottleneckSlit_norm_sub_lt (v w : ℂ) (hv : v ≠ 0)
    (hw : w ∈ bottleneckSlit v) : ‖w - v‖ < 1 - ‖v‖ := by
  obtain ⟨t, ht, ht', rfl⟩ := hw
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v / (‖v‖ : ℂ)‖ = 1 := by
    simp [hn]
  calc
    ‖v + (t : ℂ) * (v / (‖v‖ : ℂ)) - v‖ = |t| := by
      simp [div_self hn]
    _ = t := abs_of_nonneg ht
    _ < 1 - ‖v‖ := ht'

/-- A critical point makes the translated numerator divisible by `X^2`. -/
theorem bottleneck_shiftQuad_factorisation (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) :
    p.comp (Polynomial.X + Polynomial.C cc) - Polynomial.C (p.eval cc) =
      Polynomial.X ^ 2 * shiftQuad p cc := by
  let q : Polynomial ℂ :=
    p.comp (Polynomial.X + Polynomial.C cc) - Polynomial.C (p.eval cc)
  have hq0 : q.coeff 0 = 0 := by
    simp [q, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  have hqd : (Polynomial.derivative q).eval 0 = 0 := by
    have hc : (Polynomial.derivative p).eval cc = 0 := hcrit
    simpa [q, Polynomial.derivative_comp, Polynomial.derivative_X_add_C,
      Polynomial.eval_comp] using hc
  have hq1 : q.coeff 1 = 0 := by
    have hdc : (Polynomial.derivative q).coeff 0 = 0 := by
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using hqd
    simpa [Polynomial.coeff_derivative] using hdc
  have hdiv : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ q := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · exact hq0
    · exact hq1
  have hmod : q %ₘ (Polynomial.X ^ 2) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X.pow 2)).mpr hdiv
  have hidentity := Polynomial.modByMonic_add_div q (Polynomial.X ^ 2)
  rw [hmod, zero_add] at hidentity
  change q = Polynomial.X ^ 2 * (q /ₘ (Polynomial.X ^ 2))
  exact hidentity.symm

/-- Evaluation of the translated quadratic factor, including at zero. -/
theorem bottleneck_eval_shiftQuad (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) (z : ℂ) :
    p.eval (cc + z) = p.eval cc + z ^ 2 * (shiftQuad p cc).eval z := by
  have heval : p.eval (cc + z) - p.eval cc =
      z ^ 2 * (shiftQuad p cc).eval z := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, add_comm z cc] using
      congrArg (fun q : Polynomial ℂ => q.eval z)
        (bottleneck_shiftQuad_factorisation p cc hcrit)
  exact (sub_eq_iff_eq_add.mp heval).trans (add_comm _ _)

/-- The two endpoint distances through an intermediate point are bounded by variation. -/
theorem bottleneck_length_via_point (γ : ℝ → ℂ) (b₁ b₂ cc : ℂ)
    (hγ0 : γ 0 = b₁) (hγ1 : γ 1 = b₂)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ - 2 * ‖γ τ - cc‖) ≤ pathLength γ := by
  have hleft : ENNReal.ofReal ‖b₁ - γ τ‖ ≤ eVariationOn γ (Set.Icc 0 τ) := by
    simpa only [edist_dist, dist_eq_norm, hγ0] using
      eVariationOn.edist_le γ (show (0 : ℝ) ∈ Set.Icc 0 τ from ⟨le_rfl, hτ.1⟩)
        (show τ ∈ Set.Icc 0 τ from ⟨hτ.1, le_rfl⟩)
  have hright : ENNReal.ofReal ‖b₂ - γ τ‖ ≤ eVariationOn γ (Set.Icc τ 1) := by
    simpa only [edist_dist, dist_eq_norm, hγ1] using
      eVariationOn.edist_le γ (show (1 : ℝ) ∈ Set.Icc τ 1 from ⟨hτ.2, le_rfl⟩)
        (show τ ∈ Set.Icc τ 1 from ⟨le_rfl, hτ.2⟩)
  have hsplit : eVariationOn γ (Set.Icc 0 τ) + eVariationOn γ (Set.Icc τ 1) =
      pathLength γ := by
    simpa only [Set.univ_inter, pathLength] using
      eVariationOn.Icc_add_Icc γ (s := Set.univ) hτ.1 hτ.2 (Set.mem_univ τ)
  have hsum : ENNReal.ofReal (‖b₁ - γ τ‖ + ‖b₂ - γ τ‖) ≤ pathLength γ := by
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add hleft hright).trans_eq hsplit
  have htri₁ := norm_add_le (b₁ - γ τ) (γ τ - cc)
  have htri₂ := norm_add_le (b₂ - γ τ) (γ τ - cc)
  have heq₁ : b₁ - γ τ + (γ τ - cc) = b₁ - cc := by ring
  have heq₂ : b₂ - γ τ + (γ τ - cc) = b₂ - cc := by ring
  rw [heq₁] at htri₁
  rw [heq₂] at htri₂
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hsum

/-- The numerical finish, with no rectifiability or continuity assumption. -/
theorem bottleneck_length_of_near_point (γ : ℝ → ℂ) (b₁ b₂ cc : ℂ)
    (hγ0 : γ 0 = b₁) (hγ1 : γ 1 = b₂) (δ : ℝ) (aHat : ℂ)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hnear : ‖γ τ - cc‖ < 4 / 3 * Real.sqrt (δ / ‖aHat‖)) :
    ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ -
      8 / 3 * Real.sqrt (δ / ‖aHat‖)) ≤ pathLength γ := by
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (bottleneck_length_via_point γ b₁ b₂ cc hγ0 hγ1 τ hτ)

/-- A covering over a simply connected base is injective along a preconnected image. -/
theorem bottleneck_covering_fibre_eq_on_preconnected
    {E B T : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace B] [TopologicalSpace T]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (π : E → B) (hπ : IsCoveringMap π)
    (S : Set T) (hS : IsPreconnected S) (g : T → E) (hg : ContinuousOn g S)
    (a b : T) (ha : a ∈ S) (hb : b ∈ S) (hab : π (g a) = π (g b)) :
    g a = g b := by
  obtain ⟨σ, ⟨hσa, hσπ⟩, -⟩ :=
    hπ.existsUnique_continuousMap_lifts (ContinuousMap.id B) (π (g a)) (g a) rfl
  have hsection (y : B) : π (σ y) = y := congrFun hσπ y
  have hsecond : ContinuousOn (fun t => σ (π (g t))) S :=
    σ.continuous.comp_continuousOn (hπ.continuous.comp_continuousOn hg)
  have heq : S.EqOn g (fun t => σ (π (g t))) :=
    (T2Space.isSeparatedMap π).eqOn_of_comp_eqOn
      hπ.isLocalHomeomorph.isLocallyInjective hS hg hsecond
      (fun t _ => (hsection (π (g t))).symm) ha hσa.symm
  calc
    g a = σ (π (g a)) := hσa.symm
    _ = σ (π (g b)) := congrArg σ hab
    _ = g b := (heq hb).symm

/-- The slit disc, as a subtype suitable for covering-space lifting. -/
def bottleneckSlitBase (v : ℂ) : Set ℂ :=
  {w | ‖w‖ < 1 ∧ w ∉ bottleneckSlit v}

/-- A closed-ray description of slit membership inside the open disc. -/
theorem bottleneckSlit_iff_norm (v w : ℂ) (hv : v ≠ 0) :
    w ∈ bottleneckSlit v ↔
      ‖v‖ ≤ ‖w‖ ∧ ‖w‖ < 1 ∧
        w = (‖w‖ : ℂ) * (v / (‖v‖ : ℂ)) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v / (‖v‖ : ℂ)‖ = 1 := by simp [hn]
  rw [bottleneckSlit_iff v w hv]
  constructor
  · rintro ⟨r, hr, hrone, hw⟩
    have hrnonneg : 0 ≤ r := (norm_nonneg v).trans hr
    have hwNorm : ‖w‖ = r := by
      rw [hw]
      simp [abs_of_nonneg hrnonneg, div_self hn]
    exact ⟨hwNorm.symm ▸ hr, hwNorm.symm ▸ hrone, hwNorm.symm ▸ hw⟩
  · rintro ⟨hr, hrone, hw⟩
    exact ⟨‖w‖, hr, hrone, hw⟩

/-- The slit disc is open; the slit is relatively closed in the unit disc. -/
theorem bottleneckSlitBase_isOpen (v : ℂ) (hv : v ≠ 0) :
    IsOpen (bottleneckSlitBase v) := by
  let K : Set ℂ := {w | ‖v‖ ≤ ‖w‖ ∧
    w = (‖w‖ : ℂ) * (v / (‖v‖ : ℂ))}
  have hK : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_eq continuous_id (by fun_prop))
  have heq : bottleneckSlitBase v = {w : ℂ | ‖w‖ < 1} ∩ Kᶜ := by
    ext w
    change (‖w‖ < 1 ∧ w ∉ bottleneckSlit v) ↔
      ‖w‖ < 1 ∧ ¬(‖v‖ ≤ ‖w‖ ∧ w = (‖w‖ : ℂ) * (v / (‖v‖ : ℂ)))
    rw [bottleneckSlit_iff_norm v w hv]
    tauto
  rw [heq]
  exact (isOpen_lt continuous_norm continuous_const).inter hK.isOpen_compl

/-- Shrinking a point towards zero cannot introduce an intersection with the slit. -/
theorem bottleneckSlitBase_starConvex (v : ℂ) (hv : v ≠ 0) :
    StarConvex ℝ (0 : ℂ) (bottleneckSlitBase v) := by
  intro w hw a b ha hb hab
  have hbone : b ≤ 1 := by linarith
  have hnorm : ‖b • w‖ = b * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb]
  have hnormle : ‖b • w‖ ≤ ‖w‖ := by
    rw [hnorm]
    nlinarith [mul_le_mul_of_nonneg_right hbone (norm_nonneg w)]
  have hbw : b • w ∈ bottleneckSlitBase v := by
    refine ⟨hnormle.trans_lt hw.1, ?_⟩
    intro hslit
    have hbzero : b ≠ 0 := by
      intro hz
      subst b
      exact zero_not_mem_bottleneckSlit v hv (by simpa using hslit)
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hbzero
    have hsmul (z : ℂ) : b • z = (b : ℂ) * z := Complex.real_smul
    obtain ⟨hlower, -, hdir⟩ := (bottleneckSlit_iff_norm v (b • w) hv).mp hslit
    have hwdir : w = (‖w‖ : ℂ) * (v / (‖v‖ : ℂ)) := by
      apply mul_left_cancel₀ hbC
      calc
        (b : ℂ) * w = b • w := (hsmul w).symm
        _ = (‖b • w‖ : ℂ) * (v / (‖v‖ : ℂ)) := hdir
        _ = (b : ℂ) * ((‖w‖ : ℂ) * (v / (‖v‖ : ℂ))) := by
          rw [hnorm, Complex.ofReal_mul]
          ring
    exact hw.2 ((bottleneckSlit_iff_norm v w hv).mpr
      ⟨hlower.trans hnormle, hw.1, hwdir⟩)
  have hcollapse : a • (0 : ℂ) + b • w = b • w := by
    rw [show a • (0 : ℂ) = (a : ℂ) * 0 from Complex.real_smul, mul_zero, zero_add]
  rw [hcollapse]
  exact hbw

/-- Simple connectedness of the slit disc, derived from its explicit star-convexity. -/
theorem bottleneckSlitBase_simplyConnected (v : ℂ) (hv : v ≠ 0) :
    SimplyConnectedSpace (bottleneckSlitBase v) := by
  have hzero : (0 : ℂ) ∈ bottleneckSlitBase v :=
    ⟨by simp, zero_not_mem_bottleneckSlit v hv⟩
  letI : ContractibleSpace (bottleneckSlitBase v) :=
    (bottleneckSlitBase_starConvex v hv).contractibleSpace ⟨0, hzero⟩
  infer_instance

/-- Local path connectedness follows from openness in the complex plane. -/
theorem bottleneckSlitBase_locPathConnected (v : ℂ) (hv : v ≠ 0) :
    LocallyPathConnectedSpace (bottleneckSlitBase v) :=
  (bottleneckSlitBase_isOpen v hv).locPathConnectedSpace

/-- The component with the slit preimage removed. -/
def bottleneckSlitDomain (p : Polynomial ℂ) (cc : ℂ) : Set ℂ :=
  {z | z ∈ connectedComponentIn (Omega p) cc ∧
    p.eval z ∉ bottleneckSlit (p.eval cc)}

/-- The polynomial restriction used for L2. -/
def bottleneckSlitProjection (p : Polynomial ℂ) (cc : ℂ) :
    bottleneckSlitDomain p cc → bottleneckSlitBase (p.eval cc) :=
  fun z => ⟨p.eval z, ⟨connectedComponentIn_subset (Omega p) cc z.2.1, z.2.2⟩⟩

/-- A zero together with a nonzero value rules out a constant polynomial. -/
theorem bottleneck_natDegree_pos (p : Polynomial ℂ) (cc b : ℂ)
    (hv : p.eval cc ≠ 0) (hr : p.IsRoot b) : 0 < p.natDegree := by
  by_contra hnot
  have hdeg : p.natDegree = 0 := by omega
  have hpC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have heq : p.eval cc = p.eval b := by
    rw [hpC]
    simp only [Polynomial.eval_C]
  exact hv (heq.trans hr)

/-- The polynomial derivative does not vanish on the slit-complement domain. -/
theorem bottleneck_regular_on_slitDomain (p : Polynomial ℂ) (cc : ℂ)
    (hcc : cc ∈ Omega p)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (z : bottleneckSlitDomain p cc) :
    (Polynomial.derivative p).eval (z : ℂ) ≠ 0 := by
  intro hzero
  have heq : (z : ℂ) = cc := huniq z z.2.1 hzero
  apply z.2.2
  rw [heq]
  exact bottleneckSlit_self (p.eval cc) hcc

/-- L2, conditional only on the covering construction. -/
theorem bottleneck_path_meets_slit_of_covering
    (p : Polynomial ℂ) (cc : ℂ) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂) (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (γ : ℝ → ℂ) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : γ 0 = b₁) (hγ1 : γ 1 = b₂)
    (hγmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      γ τ ∈ connectedComponentIn (Omega p) cc) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ connectedComponentIn (Omega p) cc ∩
      (fun z => p.eval z) ⁻¹' bottleneckSlit (p.eval cc) := by
  letI : SimplyConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_simplyConnected (p.eval cc) hv
  letI : LocallyPathConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_locPathConnected (p.eval cc) hv
  by_contra hno
  have havoid (t : Set.Icc (0 : ℝ) 1) :
      p.eval (γ t) ∉ bottleneckSlit (p.eval cc) := by
    intro ht
    exact hno ⟨t, t.2, hγmem t t.2, ht⟩
  let g : Set.Icc (0 : ℝ) 1 → bottleneckSlitDomain p cc :=
    fun t => ⟨γ t, ⟨hγmem t t.2, havoid t⟩⟩
  have hg : Continuous g :=
    (continuousOn_iff_continuous_restrict.mp hcont).subtype_mk _
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hbase : bottleneckSlitProjection p cc (g t₀) =
      bottleneckSlitProjection p cc (g t₁) := by
    apply Subtype.ext
    change p.eval (γ 0) = p.eval (γ 1)
    rw [hγ0, hγ1]
    exact (show p.eval b₁ = 0 from hr₁).trans (show p.eval b₂ = 0 from hr₂).symm
  have heq := bottleneck_covering_fibre_eq_on_preconnected
    (bottleneckSlitProjection p cc) hcover Set.univ isPreconnected_univ
    g hg.continuousOn t₀ t₁ (Set.mem_univ _) (Set.mem_univ _) hbase
  have hend : γ 0 = γ 1 := congrArg Subtype.val heq
  exact hne (hγ0.symm.trans (hend.trans hγ1))

/-! ## Two complex-analysis tools

Mathlib v4.29.1 has neither Rouché's theorem nor the argument principle, and
`DiffContOnCl.ball_subset_image_closedBall` loses a factor of two that the
constants of Corollary 2.4 cannot afford.  Both tools are proved here instead
from the open mapping theorem and the maximum modulus principle. -/

/-- If `‖f z - f c‖ ≥ ε` on the sphere of radius `r` about `c`, then the image of
the *open* ball under `f` contains the whole ball of radius `ε` about `f c` — no
factor of two lost.  The image of the closed ball is compact, the image of the
open ball is open, and they differ only inside the image of the sphere, which
misses `ball (f c) ε`; connectedness of that ball then forces it into the image
of the open ball. -/
theorem bottleneck_ball_subset_image (f : ℂ → ℂ) (c : ℂ) (r ε : ℝ) (hr : 0 < r)
    (hcont : ContinuousOn f (Metric.closedBall c r))
    (himg : IsOpen (f '' Metric.ball c r))
    (hsphere : ∀ z ∈ Metric.sphere c r, ε ≤ ‖f z - f c‖) :
    Metric.ball (f c) ε ⊆ f '' Metric.ball c r := by
  have hclosed : IsClosed (f '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn hcont).isClosed
  -- inside `ball (f c) ε` the two images agree
  have himage : ∀ y ∈ Metric.ball (f c) ε,
      y ∈ f '' Metric.closedBall c r → y ∈ f '' Metric.ball c r := by
    rintro y hy ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hz) with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exfalso
      have hzs : z ∈ Metric.sphere c r := Metric.mem_sphere.mpr heq
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact absurd (hsphere z hzs) (not_le.mpr hy)
  intro w hw
  by_contra hwnot
  have hεpos : 0 < ε := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hw)
  have hconn : IsPreconnected (Metric.ball (f c) ε) :=
    (convex_ball (f c) ε).isPreconnected
  have hcover : Metric.ball (f c) ε ⊆
      (f '' Metric.ball c r) ∪ (f '' Metric.closedBall c r)ᶜ := by
    intro y hy
    by_cases hy' : y ∈ f '' Metric.closedBall c r
    · exact Or.inl (himage y hy hy')
    · exact Or.inr hy'
  have h1 : (Metric.ball (f c) ε ∩ f '' Metric.ball c r).Nonempty :=
    ⟨f c, Metric.mem_ball_self hεpos, ⟨c, Metric.mem_ball_self hr, rfl⟩⟩
  have h2 : (Metric.ball (f c) ε ∩ (f '' Metric.closedBall c r)ᶜ).Nonempty :=
    ⟨w, hw, fun hmem => hwnot (himage w hw hmem)⟩
  obtain ⟨y, -, hy1, hy2⟩ :=
    hconn _ _ himg hclosed.isOpen_compl hcover h1 h2
  exact hy2 (Set.image_mono Metric.ball_subset_closedBall hy1)

/-- A component-free minimum-modulus argument.  If `f` is holomorphic on an open
set `V` and vanishes there only at `c`, then each sublevel set `‖f‖ < m` whose
closure stays inside `V` is preconnected: a piece not containing `c` would have
`f` nonvanishing on its closure, and the maximum modulus principle applied to
`f⁻¹` would put the minimum of `‖f‖` on its frontier, where `‖f‖ ≥ m`. -/
theorem bottleneck_sublevel_isPreconnected (f : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hdiff : DifferentiableOn ℂ f V) (c : ℂ) (hc : c ∈ V) (m : ℝ) (hm : ‖f c‖ < m)
    (hzero : ∀ z ∈ V, f z = 0 → z = c)
    (hbdd : Bornology.IsBounded {z | z ∈ V ∧ ‖f z‖ < m})
    (hcl : closure {z | z ∈ V ∧ ‖f z‖ < m} ⊆ V) :
    IsPreconnected {z | z ∈ V ∧ ‖f z‖ < m} := by
  set Y : Set ℂ := {z | z ∈ V ∧ ‖f z‖ < m} with hYdef
  have hfcont : ContinuousOn f V := hdiff.continuousOn
  have hYopen : IsOpen Y :=
    hfcont.isOpen_inter_preimage hV (isOpen_lt continuous_norm continuous_const)
  have hcY : c ∈ Y := ⟨hc, hm⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → Y ⊆ u ∪ v → c ∈ u →
      Y ∩ (u ∩ v) = ∅ → (Y ∩ v).Nonempty → False := by
    intro u v hu hv hsub hcu hempty hne
    have hmeet : ∀ x : ℂ, x ∈ Y → x ∈ u → x ∈ v → False := by
      intro x hxY hxu hxv
      exact Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxY, hxu, hxv⟩
    set Y₁ : Set ℂ := Y ∩ v with hY₁def
    have hY₁open : IsOpen Y₁ := hYopen.inter hv
    have hY₁sub : Y₁ ⊆ Y := Set.inter_subset_left
    have hclY₁ : ∀ w, w ∈ closure Y₁ → w ∈ Y → w ∈ Y₁ := by
      intro w hwc hwY
      by_contra hwn
      have hwu : u ∈ nhds w := by
        rcases hsub hwY with hwu | hwv
        · exact hu.mem_nhds hwu
        · exact absurd ⟨hwY, hwv⟩ hwn
      obtain ⟨x, hxu, hxY, hxv⟩ := mem_closure_iff_nhds.mp hwc u hwu
      exact hmeet x hxY hxu hxv
    have hcnot : c ∉ closure Y₁ := by
      intro hcc
      obtain ⟨x, hxu, hxY, hxv⟩ := mem_closure_iff_nhds.mp hcc u (hu.mem_nhds hcu)
      exact hmeet x hxY hxu hxv
    have hclsub : closure Y₁ ⊆ V :=
      (closure_mono hY₁sub).trans hcl
    have hfne : ∀ w ∈ closure Y₁, f w ≠ 0 := by
      intro w hw hw0
      exact hcnot ((hzero w (hclsub hw) hw0) ▸ hw)
    have hdc : DiffContOnCl ℂ (fun w => (f w)⁻¹) Y₁ := by
      refine ⟨(hdiff.mono (fun z hz => (hY₁sub hz).1)).inv
        (fun w hw => hfne w (subset_closure hw)), ?_⟩
      exact (hfcont.mono hclsub).inv₀ hfne
    obtain ⟨z, hzf, hzmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (hbdd.subset hY₁sub) hne hdc
    rw [hY₁open.frontier_eq] at hzf
    obtain ⟨hzcl, hznotY₁⟩ := hzf
    have hzV : z ∈ V := hclsub hzcl
    have hzm : m ≤ ‖f z‖ := by
      by_contra hlt
      exact hznotY₁ (hclY₁ z hzcl ⟨hzV, lt_of_not_ge hlt⟩)
    obtain ⟨x, hxY, hxv⟩ := hne
    have hxcl : x ∈ closure Y₁ := subset_closure ⟨hxY, hxv⟩
    have hmax : ‖(f x)⁻¹‖ ≤ ‖(f z)⁻¹‖ := hzmax hxcl
    rw [norm_inv, norm_inv] at hmax
    have hxpos : 0 < ‖f x‖ := norm_pos_iff.mpr (hfne x hxcl)
    have hzpos : 0 < ‖f z‖ := norm_pos_iff.mpr (hfne z hzcl)
    have : ‖f z‖ ≤ ‖f x‖ := (inv_le_inv₀ hxpos hzpos).mp hmax
    exact absurd hxY.2 (not_lt.mpr (hzm.trans this))
  intro u v hu hv hsub h1 h2
  by_contra hcon
  have hempty : Y ∩ (u ∩ v) = ∅ := Set.not_nonempty_iff_eq_empty.mp hcon
  rcases hsub hcY with hcu | hcv
  · exact absurd (key u v hu hv hsub hcu hempty h2) not_false
  · refine absurd (key v u hv hu (fun z hz => (hsub hz).symm) hcv ?_ h1) not_false
    rw [Set.inter_comm u v] at hempty
    exact hempty

/-! ## The quadratic coordinate `ψ` of Corollary 2.4

The paper's inverse quadratic coordinate `χ` is built from the holomorphic
square root of `𝒜(z)/â`, which exists because the disk criterion `hdisk` puts
that quotient in `closedBall 1 (1/4)`, well inside `Complex.slitPlane`. -/

/-- The normalised quadratic factor `𝒜(z)/â`. -/
def bottleneckQuot (p : Polynomial ℂ) (cc aHat z : ℂ) : ℂ :=
  (shiftQuad p cc).eval z / aHat

/-- The paper's quadratic coordinate `ψ(z) = z √(𝒜(z)/â)`.  It satisfies
`p (cc + z) - p cc = â ψ(z)²`, and on the disk-criterion radius it is comparable
to `z`, so it separates the two branches of `p` at the critical point. -/
def bottleneckPsi (p : Polynomial ℂ) (cc aHat z : ℂ) : ℂ :=
  z * Complex.sqrt (bottleneckQuot p cc aHat z)

/-- The open set on which `ψ` is holomorphic. -/
def bottleneckPsiDomain (p : Polynomial ℂ) (cc aHat : ℂ) : Set ℂ :=
  bottleneckQuot p cc aHat ⁻¹' Complex.slitPlane

theorem bottleneckQuot_continuous (p : Polynomial ℂ) (cc aHat : ℂ) :
    Continuous (bottleneckQuot p cc aHat) :=
  (Polynomial.continuous _).div_const aHat

theorem bottleneckPsiDomain_isOpen (p : Polynomial ℂ) (cc aHat : ℂ) :
    IsOpen (bottleneckPsiDomain p cc aHat) :=
  Complex.isOpen_slitPlane.preimage (bottleneckQuot_continuous p cc aHat)

theorem bottleneck_sqrt_sq (w : ℂ) : Complex.sqrt w ^ 2 = w := by
  have := Complex.cpow_nat_inv_pow w (n := 2) (by norm_num)
  simpa [Complex.sqrt] using this

/-- The disk criterion bounds the normalised quadratic factor between `3/4` and
`5/4` in modulus. -/
theorem bottleneck_quot_norm_bounds (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (z : ℂ) (hz : ‖z‖ ≤ h) :
    3 / 4 ≤ ‖bottleneckQuot p cc aHat z‖ ∧ ‖bottleneckQuot p cc aHat z‖ ≤ 5 / 4 := by
  have hd : ‖bottleneckQuot p cc aHat z - 1‖ ≤ 1 / 4 := hdisk z hz
  have h1 : ‖bottleneckQuot p cc aHat z‖ - 1 ≤ ‖bottleneckQuot p cc aHat z - 1‖ := by
    simpa using norm_sub_norm_le (bottleneckQuot p cc aHat z) (1 : ℂ)
  have h2 : 1 - ‖bottleneckQuot p cc aHat z‖ ≤ ‖bottleneckQuot p cc aHat z - 1‖ := by
    have hx := norm_sub_norm_le (1 : ℂ) (bottleneckQuot p cc aHat z)
    rw [norm_sub_rev] at hx
    simpa using hx
  exact ⟨by linarith, by linarith⟩

/-- The normalised quadratic factor stays in the slit plane, so it has a
holomorphic square root. -/
theorem bottleneck_quot_mem_slitPlane (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (z : ℂ) (hz : ‖z‖ ≤ h) :
    bottleneckQuot p cc aHat z ∈ Complex.slitPlane := by
  have hd : ‖bottleneckQuot p cc aHat z - 1‖ ≤ 1 / 4 := hdisk z hz
  have hre : |(bottleneckQuot p cc aHat z - 1).re| ≤ ‖bottleneckQuot p cc aHat z - 1‖ :=
    Complex.abs_re_le_norm _
  have hsub : (bottleneckQuot p cc aHat z - 1).re = (bottleneckQuot p cc aHat z).re - 1 := by
    simp
  rw [hsub] at hre
  have hbounds := abs_le.mp hre
  exact Or.inl (by linarith [hbounds.1])

theorem bottleneck_closedBall_subset_psiDomain (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4) :
    Metric.closedBall (0 : ℂ) h ⊆ bottleneckPsiDomain p cc aHat := by
  intro z hz
  exact bottleneck_quot_mem_slitPlane p cc aHat h hdisk z
    (by simpa [Metric.mem_closedBall, _root_.dist_zero_right] using hz)

/-- Paper (2.6): the exact quadratic normal form of `p` at the critical point. -/
theorem bottleneck_psi_sq (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) (aHat : ℂ) (haHat : aHat ≠ 0) (z : ℂ) :
    p.eval (cc + z) - p.eval cc = aHat * bottleneckPsi p cc aHat z ^ 2 := by
  have hsq : Complex.sqrt (bottleneckQuot p cc aHat z) ^ 2 = bottleneckQuot p cc aHat z :=
    bottleneck_sqrt_sq _
  rw [bottleneck_eval_shiftQuad p cc hcrit z]
  unfold bottleneckPsi
  rw [mul_pow, hsq]
  unfold bottleneckQuot
  field_simp
  ring

theorem bottleneck_sqrt_norm_bounds (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (z : ℂ) (hz : ‖z‖ ≤ h) :
    4 / 5 ≤ ‖Complex.sqrt (bottleneckQuot p cc aHat z)‖ ∧
      ‖Complex.sqrt (bottleneckQuot p cc aHat z)‖ ≤ 9 / 8 := by
  obtain ⟨hlo, hhi⟩ := bottleneck_quot_norm_bounds p cc aHat h hdisk z hz
  have hsq : ‖Complex.sqrt (bottleneckQuot p cc aHat z)‖ ^ 2 =
      ‖bottleneckQuot p cc aHat z‖ := by
    rw [← norm_pow, bottleneck_sqrt_sq]
  have hnn : 0 ≤ ‖Complex.sqrt (bottleneckQuot p cc aHat z)‖ := norm_nonneg _
  constructor
  · nlinarith
  · nlinarith

theorem bottleneck_psi_norm_lower (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (z : ℂ) (hz : ‖z‖ ≤ h) : 4 / 5 * ‖z‖ ≤ ‖bottleneckPsi p cc aHat z‖ := by
  have hb := (bottleneck_sqrt_norm_bounds p cc aHat h hdisk z hz).1
  have hnorm : ‖bottleneckPsi p cc aHat z‖ =
      ‖z‖ * ‖Complex.sqrt (bottleneckQuot p cc aHat z)‖ := by
    unfold bottleneckPsi; rw [norm_mul]
  rw [hnorm]
  nlinarith [norm_nonneg z]

theorem bottleneck_psi_differentiableOn (p : Polynomial ℂ) (cc aHat : ℂ) :
    DifferentiableOn ℂ (bottleneckPsi p cc aHat) (bottleneckPsiDomain p cc aHat) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hq : DifferentiableAt ℂ (bottleneckQuot p cc aHat) z :=
    (((Polynomial.differentiable _).div_const aHat)).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w => Complex.sqrt (bottleneckQuot p cc aHat w)) z :=
    (Complex.differentiableAt_sqrt hz).comp z hq
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  exact hid.mul h2

/-- No factor of two lost: `ψ` maps the open `h`-disc onto a set containing the
disc of radius `(4/5) h`. -/
theorem bottleneck_psi_image (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ) (hh : 0 < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4) :
    Metric.ball (0 : ℂ) (4 / 5 * h) ⊆ bottleneckPsi p cc aHat '' Metric.ball 0 h := by
  have hsub := bottleneck_closedBall_subset_psiDomain p cc aHat h hdisk
  have hdiffOn := bottleneck_psi_differentiableOn p cc aHat
  have hcont : ContinuousOn (bottleneckPsi p cc aHat) (Metric.closedBall 0 h) :=
    hdiffOn.continuousOn.mono hsub
  have hzero : bottleneckPsi p cc aHat 0 = 0 := by simp [bottleneckPsi]
  have hAn : AnalyticOnNhd ℂ (bottleneckPsi p cc aHat) (Metric.ball (0 : ℂ) h) := by
    have hall := hdiffOn.analyticOnNhd (bottleneckPsiDomain_isOpen p cc aHat)
    exact fun x hx => hall x (hsub (Metric.ball_subset_closedBall hx))
  -- `ψ` is not constant on the disc: it vanishes only at the origin
  have hz₁norm : ‖((h / 2 : ℝ) : ℂ)‖ = h / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < h / 2 by linarith)]
  have hz₁ : ((h / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) h := by
    rw [Metric.mem_ball, _root_.dist_zero_right, hz₁norm]
    linarith
  have himg : IsOpen (bottleneckPsi p cc aHat '' Metric.ball 0 h) := by
    rcases hAn.is_constant_or_isOpen (convex_ball (0 : ℂ) h).isPreconnected with ⟨w, hw⟩ | hopen
    · exfalso
      have h0 : bottleneckPsi p cc aHat 0 = w := hw 0 (Metric.mem_ball_self hh)
      have h1 : bottleneckPsi p cc aHat ((h / 2 : ℝ) : ℂ) = w := hw _ hz₁
      have hlow := bottleneck_psi_norm_lower p cc aHat h hdisk ((h / 2 : ℝ) : ℂ)
        (by rw [hz₁norm]; linarith)
      rw [hz₁norm, h1, ← h0, hzero] at hlow
      simp at hlow
      linarith
    · exact hopen _ (subset_refl _) Metric.isOpen_ball
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) h,
      4 / 5 * h ≤ ‖bottleneckPsi p cc aHat z - bottleneckPsi p cc aHat 0‖ := by
    intro z hz
    have hzn : ‖z‖ = h := by simpa [Metric.mem_sphere, _root_.dist_zero_right] using hz
    rw [hzero, sub_zero]
    have hlow := bottleneck_psi_norm_lower p cc aHat h hdisk z (le_of_eq hzn)
    rwa [hzn] at hlow
  have hmain := bottleneck_ball_subset_image (bottleneckPsi p cc aHat) 0 h (4 / 5 * h)
    hh hcont himg hsphere
  rwa [hzero] at hmain

/-- The two branches: every small value `η` and its negative are attained by `ψ`
inside the `h`-disc, giving two distinct preimages of `p cc + â η²` under `p`. -/
theorem bottleneck_two_preimages (p : Polynomial ℂ) (cc aHat : ℂ) (h : ℝ) (hh : 0 < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (η : ℂ) (hη : ‖η‖ < 4 / 5 * h) :
    ∃ zp ∈ Metric.ball (0 : ℂ) h, ∃ zm ∈ Metric.ball (0 : ℂ) h,
      bottleneckPsi p cc aHat zp = η ∧ bottleneckPsi p cc aHat zm = -η := by
  have himg := bottleneck_psi_image p cc aHat h hh hdisk
  obtain ⟨zp, hzp, hvp⟩ := himg (by simpa [Metric.mem_ball, _root_.dist_zero_right] using hη)
  obtain ⟨zm, hzm, hvm⟩ :=
    himg (show -η ∈ Metric.ball (0 : ℂ) (4 / 5 * h) by
      simpa [Metric.mem_ball, _root_.dist_zero_right] using hη)
  exact ⟨zp, hzp, zm, hzm, hvp, hvm⟩

/-! ## The two local preimages lie in the distinguished component

Both preimages produced by `bottleneck_two_preimages` sit inside the sublevel
set `‖ψ‖ < s`, on which `‖p - p cc‖ = ‖â‖ ‖ψ‖² < δ`, so that sublevel set lies
inside the lemniscate.  It is preconnected by the minimum-modulus tool, and it
contains `0`; so its translate by `cc` is a preconnected subset of `Ω(p)`
through `cc`, hence inside the component. -/

/-- The sublevel set of `‖ψ‖` that joins the two local preimages to `cc`. -/
def bottleneckNear (p : Polynomial ℂ) (cc aHat : ℂ) (h s : ℝ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) h ∧ ‖bottleneckPsi p cc aHat z‖ < s}

theorem bottleneckNear_isPreconnected (p : Polynomial ℂ) (cc aHat : ℂ) (h s : ℝ)
    (hh : 0 < h) (hs : 0 < s) (hsh : 5 / 4 * s < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4) :
    IsPreconnected (bottleneckNear p cc aHat h s) := by
  have hballsub : Metric.ball (0 : ℂ) h ⊆ bottleneckPsiDomain p cc aHat :=
    Metric.ball_subset_closedBall.trans
      (bottleneck_closedBall_subset_psiDomain p cc aHat h hdisk)
  have hdiff : DifferentiableOn ℂ (bottleneckPsi p cc aHat) (Metric.ball (0 : ℂ) h) :=
    (bottleneck_psi_differentiableOn p cc aHat).mono hballsub
  have hlow : ∀ z ∈ Metric.ball (0 : ℂ) h, 4 / 5 * ‖z‖ ≤ ‖bottleneckPsi p cc aHat z‖ := by
    intro z hz
    exact bottleneck_psi_norm_lower p cc aHat h hdisk z
      (le_of_lt (by simpa [Metric.mem_ball, _root_.dist_zero_right] using hz))
  have hsub : bottleneckNear p cc aHat h s ⊆ Metric.closedBall (0 : ℂ) (5 / 4 * s) := by
    intro z hz
    have h1 := hlow z hz.1
    have h2 := hz.2
    rw [Metric.mem_closedBall, _root_.dist_zero_right]
    linarith
  unfold bottleneckNear
  refine bottleneck_sublevel_isPreconnected (bottleneckPsi p cc aHat)
    (Metric.ball (0 : ℂ) h) Metric.isOpen_ball hdiff 0 (Metric.mem_ball_self hh) s ?_ ?_ ?_ ?_
  · simpa [bottleneckPsi] using hs
  · intro z hz hz0
    have hl := hlow z hz
    rw [hz0, norm_zero] at hl
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg z])
  · exact Metric.isBounded_closedBall.subset hsub
  · exact (closure_minimal hsub Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hsh)

theorem bottleneckNear_shift_subset (p : Polynomial ℂ) (cc aHat : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) (haHat : aHat ≠ 0)
    (h s δ : ℝ) (hh : 0 < h) (hs : 0 < s) (hsh : 5 / 4 * s < h)
    (hsδ : ‖aHat‖ * s ^ 2 ≤ δ) (hδ : δ = 1 - ‖p.eval cc‖)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4) :
    (fun z => cc + z) '' bottleneckNear p cc aHat h s ⊆
      connectedComponentIn (Omega p) cc := by
  have hpre := bottleneckNear_isPreconnected p cc aHat h s hh hs hsh hdisk
  have himgpre : IsPreconnected ((fun z => cc + z) '' bottleneckNear p cc aHat h s) :=
    hpre.image _ (by fun_prop)
  have hmem : cc ∈ (fun z => cc + z) '' bottleneckNear p cc aHat h s :=
    ⟨0, ⟨Metric.mem_ball_self hh, by simpa [bottleneckPsi] using hs⟩, by simp⟩
  refine himgpre.subset_connectedComponentIn hmem ?_
  rintro _ ⟨z, hz, rfl⟩
  have hval : p.eval (cc + z) - p.eval cc = aHat * bottleneckPsi p cc aHat z ^ 2 :=
    bottleneck_psi_sq p cc hcrit aHat haHat z
  have hnorm : ‖p.eval (cc + z) - p.eval cc‖ = ‖aHat‖ * ‖bottleneckPsi p cc aHat z‖ ^ 2 := by
    rw [hval, norm_mul, norm_pow]
  have htri : ‖p.eval (cc + z)‖ ≤ ‖p.eval cc‖ + ‖p.eval (cc + z) - p.eval cc‖ := by
    simpa using norm_add_le (p.eval cc) (p.eval (cc + z) - p.eval cc)
  have hpos : 0 < ‖aHat‖ := norm_pos_iff.mpr haHat
  have hlt : ‖aHat‖ * ‖bottleneckPsi p cc aHat z‖ ^ 2 < δ := by
    have h1 := hz.2
    have hnn := norm_nonneg (bottleneckPsi p cc aHat z)
    have hsq : ‖bottleneckPsi p cc aHat z‖ ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr h1)
        (show (0 : ℝ) < s + ‖bottleneckPsi p cc aHat z‖ by linarith)]
    have := mul_lt_mul_of_pos_left hsq hpos
    linarith
  show ‖p.eval (cc + z)‖ < 1
  rw [hnorm] at htri
  linarith

/-! ## The covering hypothesis, discharged

`hcover` in `bottleneck_length_of_covering_and_preconnected` is the statement
that `p` restricted to the slit complement inside the distinguished component is
a covering map over the slit disc.  `PROOF.md` §2 gives the argument: the
restriction is proper (a polynomial is a proper map, the component is relatively
closed in the lemniscate) and a local homeomorphism (`huniq` puts the only
critical point at `cc`, whose value `p cc` is removed with the slit), and a
proper local homeomorphism out of a Hausdorff space is a covering map, which is
slice S2's `s2_isCoveringMap_of_isProperMap_of_isLocalHomeomorph`. -/

/-- The slit-complement domain sits inside the preimage of the slit disc. -/
theorem bottleneckSlitDomain_subset (p : Polynomial ℂ) (cc : ℂ) :
    bottleneckSlitDomain p cc ⊆
      (fun z => p.eval z) ⁻¹' bottleneckSlitBase (p.eval cc) := by
  rintro z ⟨hU, hJ⟩
  exact ⟨connectedComponentIn_subset (Omega p) cc hU, hJ⟩

/-- The slit-complement domain is exactly the part of that preimage lying in the
distinguished component. -/
theorem bottleneckSlitDomain_eq (p : Polynomial ℂ) (cc : ℂ) :
    bottleneckSlitDomain p cc =
      connectedComponentIn (Omega p) cc ∩
        (fun z => p.eval z) ⁻¹' bottleneckSlitBase (p.eval cc) := by
  ext z
  constructor
  · rintro ⟨hU, hJ⟩
    exact ⟨hU, connectedComponentIn_subset (Omega p) cc hU, hJ⟩
  · rintro ⟨hU, -, hJ⟩
    exact ⟨hU, hJ⟩

/-- The slit-complement domain is open. -/
theorem bottleneckSlitDomain_isOpen (p : Polynomial ℂ) (cc : ℂ)
    (hv : p.eval cc ≠ 0) : IsOpen (bottleneckSlitDomain p cc) := by
  have hOopen : IsOpen (Omega p) :=
    isOpen_lt p.continuous.norm continuous_const
  rw [bottleneckSlitDomain_eq]
  exact hOopen.connectedComponentIn.inter
    ((bottleneckSlitBase_isOpen (p.eval cc) hv).preimage p.continuous)

/-- The inclusion of the slit-complement domain into the preimage of the slit
disc is a closed embedding: the component is relatively closed in the
lemniscate, and the preimage of the slit disc is contained in the lemniscate. -/
theorem bottleneck_isClosedEmbedding_slitDomain (p : Polynomial ℂ) (cc : ℂ)
    (hcc : cc ∈ Omega p) :
    IsClosedEmbedding (Set.inclusion (bottleneckSlitDomain_subset p cc)) := by
  refine ⟨IsEmbedding.inclusion (bottleneckSlitDomain_subset p cc), ?_⟩
  have hcomp : Continuous (fun x :
      ((fun z => p.eval z) ⁻¹' bottleneckSlitBase (p.eval cc)) =>
        (⟨(x : ℂ), x.2.1⟩ : Omega p)) :=
    continuous_subtype_val.subtype_mk _
  have hUclosed : IsClosed
      {y : Omega p | (y : ℂ) ∈ connectedComponentIn (Omega p) cc} := by
    have := (s2_isClosedEmbedding_componentIn_inclusion hcc).isClosed_range
    rwa [Set.range_inclusion] at this
  have hset : Set.range (Set.inclusion (bottleneckSlitDomain_subset p cc)) =
      (fun x : ((fun z => p.eval z) ⁻¹' bottleneckSlitBase (p.eval cc)) =>
        (⟨(x : ℂ), x.2.1⟩ : Omega p)) ⁻¹'
        {y : Omega p | (y : ℂ) ∈ connectedComponentIn (Omega p) cc} := by
    rw [Set.range_inclusion]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.2⟩⟩
  rw [hset]
  exact hUclosed.preimage hcomp

/-- The restriction of `p` to the slit complement is a proper map. -/
theorem bottleneck_isProperMap_projection (p : Polynomial ℂ) (cc : ℂ)
    (hcc : cc ∈ Omega p) (hdeg : 0 < p.natDegree) :
    IsProperMap (bottleneckSlitProjection p cc) := by
  have hpdegree : 0 < p.degree := by
    apply lt_of_not_ge
    intro hle
    exact (not_le_of_gt hdeg) (Polynomial.natDegree_le_of_degree_le hle)
  have hglobal : IsProperMap p.eval := p.isProperMap_eval hpdegree
  exact (hglobal.restrictPreimage (bottleneckSlitBase (p.eval cc))).comp
    (bottleneck_isClosedEmbedding_slitDomain p cc hcc).isProperMap

/-- The restriction of `p` to the slit complement is a local homeomorphism:
`huniq` confines the critical points of `p` in the component to `cc`, and `cc`
itself is removed because its value lies on the slit. -/
theorem bottleneck_isLocalHomeomorph_projection (p : Polynomial ℂ) (cc : ℂ)
    (hcc : cc ∈ Omega p) (hv : p.eval cc ≠ 0)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc) :
    IsLocalHomeomorph (bottleneckSlitProjection p cc) := by
  have hderiv : ∀ u ∈ bottleneckSlitDomain p cc,
      (Polynomial.derivative p).eval u ≠ 0 := by
    intro u hu
    exact bottleneck_regular_on_slitDomain p cc hcc huniq ⟨u, hu⟩
  have hpLocal : IsLocalHomeomorphOn p.eval (bottleneckSlitDomain p cc) := by
    intro u hu
    have hd := (p.hasStrictDerivAt u).hasStrictFDerivAt_equiv (hderiv u hu)
    exact ⟨hd.toOpenPartialHomeomorph p.eval,
      hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hDomInc : IsLocalHomeomorph
      (Subtype.val : bottleneckSlitDomain p cc → ℂ) :=
    (bottleneckSlitDomain_isOpen p cc hv).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hscalar : IsLocalHomeomorph
      (fun z : bottleneckSlitDomain p cc => p.eval (z : ℂ)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hpLocal.comp hDomInc.isLocalHomeomorphOn (fun z _ => z.property))
  have hBaseInc : IsLocalHomeomorph
      (Subtype.val : bottleneckSlitBase (p.eval cc) → ℂ) :=
    (bottleneckSlitBase_isOpen (p.eval cc) hv).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcont : Continuous (bottleneckSlitProjection p cc) :=
    (p.continuous.comp continuous_subtype_val).subtype_mk _
  exact hscalar.of_comp hBaseInc hcont

/-- The covering hypothesis of Lemma 2.3, discharged from the hypotheses of
`s3_bottleneck_length`. -/
theorem s3_bottleneck_isCoveringMap (p : Polynomial ℂ) (cc : ℂ)
    (hcc : cc ∈ Omega p) (hv : p.eval cc ≠ 0) (hdeg : 0 < p.natDegree)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc) :
    IsCoveringMap (bottleneckSlitProjection p cc) :=
  s2_isCoveringMap_of_isProperMap_of_isLocalHomeomorph
    (bottleneck_isProperMap_projection p cc hcc hdeg)
    (bottleneck_isLocalHomeomorph_projection p cc hcc hv huniq)

/-! ## The fibres over the slit have at most two points

`hzeros` pins the fibre of the covering over `0` to `{b₁, b₂}`, so the covering
over the simply connected slit disc has exactly two sheets: the sections through
`b₁` and through `b₂`.  Points of the slit itself are limits of the slit disc,
so a third preimage there would produce a third preimage of a nearby point of
the slit disc through its inverse chart. -/

/-- Exactly two sheets: any three points of the slit complement with the same
image contain a repetition. -/
theorem bottleneck_fibre_le_two (p : Polynomial ℂ) (cc : ℂ) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (b₁ b₂ : ℂ)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (e₁ e₂ e₃ : bottleneckSlitDomain p cc)
    (h12 : bottleneckSlitProjection p cc e₁ = bottleneckSlitProjection p cc e₂)
    (h13 : bottleneckSlitProjection p cc e₁ = bottleneckSlitProjection p cc e₃) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  letI : SimplyConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_simplyConnected (p.eval cc) hv
  letI : LocallyPathConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_locPathConnected (p.eval cc) hv
  have hzeroBase : (0 : ℂ) ∈ bottleneckSlitBase (p.eval cc) :=
    ⟨by simp, zero_not_mem_bottleneckSlit (p.eval cc) hv⟩
  have hslit₁ : p.eval b₁ ∉ bottleneckSlit (p.eval cc) := by
    rw [show p.eval b₁ = 0 from hr₁]
    exact zero_not_mem_bottleneckSlit (p.eval cc) hv
  have hslit₂ : p.eval b₂ ∉ bottleneckSlit (p.eval cc) := by
    rw [show p.eval b₂ = 0 from hr₂]
    exact zero_not_mem_bottleneckSlit (p.eval cc) hv
  have hB₁ : b₁ ∈ bottleneckSlitDomain p cc := ⟨hb₁, hslit₁⟩
  have hB₂ : b₂ ∈ bottleneckSlitDomain p cc := ⟨hb₂, hslit₂⟩
  have hπB₁ : bottleneckSlitProjection p cc ⟨b₁, hB₁⟩ = ⟨0, hzeroBase⟩ :=
    Subtype.ext (show p.eval b₁ = 0 from hr₁)
  have hπB₂ : bottleneckSlitProjection p cc ⟨b₂, hB₂⟩ = ⟨0, hzeroBase⟩ :=
    Subtype.ext (show p.eval b₂ = 0 from hr₂)
  obtain ⟨σ₁, ⟨hσ₁0, hσ₁π⟩, hσ₁u⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id (bottleneckSlitBase (p.eval cc))) ⟨0, hzeroBase⟩ ⟨b₁, hB₁⟩ hπB₁
  obtain ⟨σ₂, ⟨hσ₂0, hσ₂π⟩, hσ₂u⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id (bottleneckSlitBase (p.eval cc))) ⟨0, hzeroBase⟩ ⟨b₂, hB₂⟩ hπB₂
  have key : ∀ e : bottleneckSlitDomain p cc,
      e = σ₁ (bottleneckSlitProjection p cc e) ∨
      e = σ₂ (bottleneckSlitProjection p cc e) := by
    intro e
    obtain ⟨σ, ⟨hσ0, hσπ⟩, -⟩ := hcover.existsUnique_continuousMap_lifts
      (ContinuousMap.id (bottleneckSlitBase (p.eval cc)))
      (bottleneckSlitProjection p cc e) e rfl
    have hsec : bottleneckSlitProjection p cc (σ ⟨0, hzeroBase⟩) = ⟨0, hzeroBase⟩ :=
      congrFun hσπ ⟨0, hzeroBase⟩
    have hroot : p.IsRoot ((σ ⟨0, hzeroBase⟩ : bottleneckSlitDomain p cc) : ℂ) :=
      congrArg Subtype.val hsec
    have hmem : ((σ ⟨0, hzeroBase⟩ : bottleneckSlitDomain p cc) : ℂ) ∈
        connectedComponentIn (Omega p) cc := (σ ⟨0, hzeroBase⟩).2.1
    rcases hzeros _ hmem hroot with hb | hb
    · exact Or.inl (by rw [← hσ₁u σ ⟨Subtype.ext hb, hσπ⟩]; exact hσ0.symm)
    · exact Or.inr (by rw [← hσ₂u σ ⟨Subtype.ext hb, hσπ⟩]; exact hσ0.symm)
  have h23 : bottleneckSlitProjection p cc e₂ = bottleneckSlitProjection p cc e₃ :=
    h12.symm.trans h13
  have same : ∀ (σ : ContinuousMap (bottleneckSlitBase (p.eval cc))
        (bottleneckSlitDomain p cc)) (a b : bottleneckSlitDomain p cc),
      a = σ (bottleneckSlitProjection p cc a) →
      b = σ (bottleneckSlitProjection p cc b) →
      bottleneckSlitProjection p cc a = bottleneckSlitProjection p cc b → a = b := by
    intro σ a b ha hb hab
    rw [ha, hb, hab]
  rcases key e₁ with k1 | k1 <;> rcases key e₂ with k2 | k2 <;> rcases key e₃ with k3 | k3
  · exact Or.inl (same σ₁ e₁ e₂ k1 k2 h12)
  · exact Or.inl (same σ₁ e₁ e₂ k1 k2 h12)
  · exact Or.inr (Or.inl (same σ₁ e₁ e₃ k1 k3 h13))
  · exact Or.inr (Or.inr (same σ₂ e₂ e₃ k2 k3 h23))
  · exact Or.inr (Or.inr (same σ₁ e₂ e₃ k2 k3 h23))
  · exact Or.inr (Or.inl (same σ₂ e₁ e₃ k1 k3 h13))
  · exact Or.inl (same σ₂ e₁ e₂ k1 k2 h12)
  · exact Or.inl (same σ₂ e₁ e₂ k1 k2 h12)

/-- Every point of the slit is a limit of the slit disc: perturb it by a small
imaginary multiple of the slit direction. -/
theorem bottleneckSlit_mem_closure_base (v : ℂ) (hv : v ≠ 0) (ξ : ℂ)
    (hξ : ξ ∈ bottleneckSlit v) : ξ ∈ closure (bottleneckSlitBase v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v / (‖v‖ : ℂ)‖ = 1 := by simp [hn]
  obtain ⟨r, hr, hrone, hxi⟩ := (bottleneckSlit_iff v ξ hv).mp hξ
  have hrnonneg : 0 ≤ r := (norm_nonneg v).trans hr
  have hu0 : v / (‖v‖ : ℂ) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hunit
    norm_num at hunit
  rw [Metric.mem_closure_iff]
  intro ε hε
  set τ : ℝ := min (ε / 2) ((1 - r) / 2) with hτdef
  have hτpos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτε : τ ≤ ε / 2 := min_le_left _ _
  have hτr : τ ≤ (1 - r) / 2 := min_le_right _ _
  refine ⟨(((r : ℂ) + (τ : ℂ) * Complex.I) * (v / (‖v‖ : ℂ))), ⟨?_, ?_⟩, ?_⟩
  · -- inside the unit disc
    have hbound : ‖(r : ℂ) + (τ : ℂ) * Complex.I‖ ≤ r + τ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrnonneg, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hτpos.le]
    rw [norm_mul, hunit, mul_one]
    linarith
  · -- off the slit
    intro hmem
    obtain ⟨ρ, -, -, hρ⟩ := (bottleneckSlit_iff v _ hv).mp hmem
    have hcancel : (r : ℂ) + (τ : ℂ) * Complex.I = (ρ : ℂ) :=
      mul_right_cancel₀ hu0 hρ
    have him := congrArg Complex.im hcancel
    simp at him
    exact absurd him hτpos.ne'
  · -- close to `ξ`
    have hdiff : ξ - ((r : ℂ) + (τ : ℂ) * Complex.I) * (v / (‖v‖ : ℂ)) =
        (-(τ : ℂ) * Complex.I) * (v / (‖v‖ : ℂ)) := by
      rw [hxi]; ring
    rw [dist_eq_norm, hdiff, norm_mul, hunit, mul_one, norm_mul, Complex.norm_I,
      mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτpos.le]
    linarith

/-- A point of the slit has at most two preimages in the distinguished
component. -/
theorem bottleneck_no_three_preimages (p : Polynomial ℂ) (cc : ℂ) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (b₁ b₂ : ℂ)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (ξ : ℂ) (hξ : ξ ∈ bottleneckSlit (p.eval cc)) (hξv : ξ ≠ p.eval cc)
    (w₁ w₂ w₃ : ℂ)
    (hw₁ : w₁ ∈ connectedComponentIn (Omega p) cc)
    (hw₂ : w₂ ∈ connectedComponentIn (Omega p) cc)
    (hw₃ : w₃ ∈ connectedComponentIn (Omega p) cc)
    (hp₁ : p.eval w₁ = ξ) (hp₂ : p.eval w₂ = ξ) (hp₃ : p.eval w₃ = ξ)
    (n12 : w₁ ≠ w₂) (n13 : w₁ ≠ w₃) (n23 : w₂ ≠ w₃) : False := by
  have hOopen : IsOpen (Omega p) := isOpen_lt p.continuous.norm continuous_const
  have hUopen : IsOpen (connectedComponentIn (Omega p) cc) := hOopen.connectedComponentIn
  have hreg : ∀ w ∈ connectedComponentIn (Omega p) cc, p.eval w = ξ →
      (Polynomial.derivative p).eval w ≠ 0 := by
    intro w hw hpw hzero
    rw [huniq w hw hzero] at hpw
    exact hξv hpw.symm
  have hloc : ∀ w : ℂ, (Polynomial.derivative p).eval w ≠ 0 →
      ∃ e : OpenPartialHomeomorph ℂ ℂ, w ∈ e.source ∧ p.eval = ⇑e := by
    intro w hw
    have hd := (p.hasStrictDerivAt w).hasStrictFDerivAt_equiv hw
    exact ⟨hd.toOpenPartialHomeomorph p.eval, hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  obtain ⟨c₁, hc₁, he₁⟩ := hloc w₁ (hreg w₁ hw₁ hp₁)
  obtain ⟨c₂, hc₂, he₂⟩ := hloc w₂ (hreg w₂ hw₂ hp₂)
  obtain ⟨c₃, hc₃, he₃⟩ := hloc w₃ (hreg w₃ hw₃ hp₃)
  have d12 : 0 < dist w₁ w₂ := dist_pos.mpr n12
  have d13 : 0 < dist w₁ w₃ := dist_pos.mpr n13
  have d23 : 0 < dist w₂ w₃ := dist_pos.mpr n23
  set r : ℝ := min (dist w₁ w₂) (min (dist w₁ w₃) (dist w₂ w₃)) / 3 with hrdef
  have hrpos : 0 < r := by
    have := lt_min d12 (lt_min d13 d23)
    simp only [hrdef]
    linarith
  have hr12 : 3 * r ≤ dist w₁ w₂ := by
    simp only [hrdef]
    have := min_le_left (dist w₁ w₂) (min (dist w₁ w₃) (dist w₂ w₃))
    linarith
  have hr13 : 3 * r ≤ dist w₁ w₃ := by
    simp only [hrdef]
    have h1 := min_le_right (dist w₁ w₂) (min (dist w₁ w₃) (dist w₂ w₃))
    have h2 := min_le_left (dist w₁ w₃) (dist w₂ w₃)
    linarith
  have hr23 : 3 * r ≤ dist w₂ w₃ := by
    simp only [hrdef]
    have h1 := min_le_right (dist w₁ w₂) (min (dist w₁ w₃) (dist w₂ w₃))
    have h2 := min_le_right (dist w₁ w₃) (dist w₂ w₃)
    linarith
  -- the three separated inverse charts
  set V₁ : Set ℂ := c₁.source ∩ connectedComponentIn (Omega p) cc ∩ Metric.ball w₁ r with hV₁
  set V₂ : Set ℂ := c₂.source ∩ connectedComponentIn (Omega p) cc ∩ Metric.ball w₂ r with hV₂
  set V₃ : Set ℂ := c₃.source ∩ connectedComponentIn (Omega p) cc ∩ Metric.ball w₃ r with hV₃
  have hV₁open : IsOpen V₁ := (c₁.open_source.inter hUopen).inter Metric.isOpen_ball
  have hV₂open : IsOpen V₂ := (c₂.open_source.inter hUopen).inter Metric.isOpen_ball
  have hV₃open : IsOpen V₃ := (c₃.open_source.inter hUopen).inter Metric.isOpen_ball
  have hw₁V : w₁ ∈ V₁ := ⟨⟨hc₁, hw₁⟩, Metric.mem_ball_self hrpos⟩
  have hw₂V : w₂ ∈ V₂ := ⟨⟨hc₂, hw₂⟩, Metric.mem_ball_self hrpos⟩
  have hw₃V : w₃ ∈ V₃ := ⟨⟨hc₃, hw₃⟩, Metric.mem_ball_self hrpos⟩
  have himg₁ : IsOpen (c₁ '' V₁) :=
    c₁.isOpen_image_of_subset_source hV₁open (fun x hx => hx.1.1)
  have himg₂ : IsOpen (c₂ '' V₂) :=
    c₂.isOpen_image_of_subset_source hV₂open (fun x hx => hx.1.1)
  have himg₃ : IsOpen (c₃ '' V₃) :=
    c₃.isOpen_image_of_subset_source hV₃open (fun x hx => hx.1.1)
  have hξ₁ : ξ ∈ c₁ '' V₁ := ⟨w₁, hw₁V, (congrFun he₁ w₁).symm.trans hp₁⟩
  have hξ₂ : ξ ∈ c₂ '' V₂ := ⟨w₂, hw₂V, (congrFun he₂ w₂).symm.trans hp₂⟩
  have hξ₃ : ξ ∈ c₃ '' V₃ := ⟨w₃, hw₃V, (congrFun he₃ w₃).symm.trans hp₃⟩
  have hTopen : IsOpen ((c₁ '' V₁) ∩ (c₂ '' V₂) ∩ (c₃ '' V₃)) :=
    (himg₁.inter himg₂).inter himg₃
  have hξT : ξ ∈ (c₁ '' V₁) ∩ (c₂ '' V₂) ∩ (c₃ '' V₃) := ⟨⟨hξ₁, hξ₂⟩, hξ₃⟩
  obtain ⟨ξ', ⟨⟨hξ'₁, hξ'₂⟩, hξ'₃⟩, hξ'base⟩ :=
    mem_closure_iff.mp (bottleneckSlit_mem_closure_base (p.eval cc) hv ξ hξ) _ hTopen hξT
  obtain ⟨y₁, hy₁V, hy₁⟩ := hξ'₁
  obtain ⟨y₂, hy₂V, hy₂⟩ := hξ'₂
  obtain ⟨y₃, hy₃V, hy₃⟩ := hξ'₃
  have hpy₁ : p.eval y₁ = ξ' := (congrFun he₁ y₁).trans hy₁
  have hpy₂ : p.eval y₂ = ξ' := (congrFun he₂ y₂).trans hy₂
  have hpy₃ : p.eval y₃ = ξ' := (congrFun he₃ y₃).trans hy₃
  have hdom : ∀ y : ℂ, y ∈ connectedComponentIn (Omega p) cc → p.eval y = ξ' →
      y ∈ bottleneckSlitDomain p cc := by
    intro y hy hpy
    exact ⟨hy, by rw [hpy]; exact hξ'base.2⟩
  have hD₁ := hdom y₁ hy₁V.1.2 hpy₁
  have hD₂ := hdom y₂ hy₂V.1.2 hpy₂
  have hD₃ := hdom y₃ hy₃V.1.2 hpy₃
  have hproj₁₂ : bottleneckSlitProjection p cc ⟨y₁, hD₁⟩ =
      bottleneckSlitProjection p cc ⟨y₂, hD₂⟩ := Subtype.ext (hpy₁.trans hpy₂.symm)
  have hproj₁₃ : bottleneckSlitProjection p cc ⟨y₁, hD₁⟩ =
      bottleneckSlitProjection p cc ⟨y₃, hD₃⟩ := Subtype.ext (hpy₁.trans hpy₃.symm)
  -- the three lifts are distinct because the charts were separated
  have hsep : ∀ (a b u v : ℂ) (ra : ℝ), 3 * ra ≤ dist u v →
      a ∈ Metric.ball u ra → b ∈ Metric.ball v ra → 0 < ra → a ≠ b := by
    intro a b u v ra hd ha hb hra hab
    subst hab
    have h1 : dist u a < ra := by
      rw [dist_comm]
      exact Metric.mem_ball.mp ha
    have h2 : dist a v < ra := Metric.mem_ball.mp hb
    have := dist_triangle u a v
    linarith
  have n₁₂ : y₁ ≠ y₂ := hsep y₁ y₂ w₁ w₂ r hr12 hy₁V.2 hy₂V.2 hrpos
  have n₁₃ : y₁ ≠ y₃ := hsep y₁ y₃ w₁ w₃ r hr13 hy₁V.2 hy₃V.2 hrpos
  have n₂₃ : y₂ ≠ y₃ := hsep y₂ y₃ w₂ w₃ r hr23 hy₂V.2 hy₃V.2 hrpos
  rcases bottleneck_fibre_le_two p cc hv hcover b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros
    ⟨y₁, hD₁⟩ ⟨y₂, hD₂⟩ ⟨y₃, hD₃⟩ hproj₁₂ hproj₁₃ with hq | hq | hq
  · exact n₁₂ (congrArg Subtype.val hq)
  · exact n₁₃ (congrArg Subtype.val hq)
  · exact n₂₃ (congrArg Subtype.val hq)

/-- The two branches of `ψ` over a value `η ≠ 0` give two distinct preimages of
`p cc + â η²` inside the component, both within `(5/4)‖η‖` of `cc`. -/
theorem bottleneck_two_local_preimages (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc)
    (aHat : ℂ) (haHat : aHat ≠ 0) (h s δ : ℝ) (hh : 0 < h) (hs : 0 < s)
    (hsh : 5 / 4 * s < h) (hsδ : ‖aHat‖ * s ^ 2 ≤ δ) (hδ : δ = 1 - ‖p.eval cc‖)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (η : ℂ) (hη : η ≠ 0) (hηs : ‖η‖ < s) :
    ∃ x₁ ∈ connectedComponentIn (Omega p) cc, ∃ x₂ ∈ connectedComponentIn (Omega p) cc,
      x₁ ≠ x₂ ∧ p.eval x₁ = p.eval cc + aHat * η ^ 2 ∧
        p.eval x₂ = p.eval cc + aHat * η ^ 2 ∧
        ‖x₁ - cc‖ ≤ 5 / 4 * ‖η‖ ∧ ‖x₂ - cc‖ ≤ 5 / 4 * ‖η‖ := by
  have hηh : ‖η‖ < 4 / 5 * h := by linarith
  obtain ⟨zp, hzp, zm, hzm, hvp, hvm⟩ :=
    bottleneck_two_preimages p cc aHat h hh hdisk η hηh
  have hzpnorm : ‖zp‖ ≤ h :=
    le_of_lt (by simpa [Metric.mem_ball, _root_.dist_zero_right] using hzp)
  have hzmnorm : ‖zm‖ ≤ h :=
    le_of_lt (by simpa [Metric.mem_ball, _root_.dist_zero_right] using hzm)
  have hlowp := bottleneck_psi_norm_lower p cc aHat h hdisk zp hzpnorm
  rw [hvp] at hlowp
  have hlowm := bottleneck_psi_norm_lower p cc aHat h hdisk zm hzmnorm
  rw [hvm, norm_neg] at hlowm
  have hnear : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) h → ‖bottleneckPsi p cc aHat w‖ < s →
      cc + w ∈ connectedComponentIn (Omega p) cc := by
    intro w hw hpsi
    exact bottleneckNear_shift_subset p cc aHat hcrit haHat h s δ hh hs hsh hsδ hδ hdisk
      ⟨w, ⟨hw, hpsi⟩, rfl⟩
  have hmem₁ := hnear zp hzp (by rw [hvp]; exact hηs)
  have hmem₂ := hnear zm hzm (by rw [hvm, norm_neg]; exact hηs)
  have hevp : p.eval (cc + zp) = p.eval cc + aHat * η ^ 2 := by
    have hx := bottleneck_psi_sq p cc hcrit aHat haHat zp
    rw [hvp] at hx
    exact sub_eq_iff_eq_add'.mp hx
  have hevm : p.eval (cc + zm) = p.eval cc + aHat * η ^ 2 := by
    have hx := bottleneck_psi_sq p cc hcrit aHat haHat zm
    rw [hvm] at hx
    have hx2 : p.eval (cc + zm) - p.eval cc = aHat * η ^ 2 := by rw [hx]; ring
    exact sub_eq_iff_eq_add'.mp hx2
  refine ⟨cc + zp, hmem₁, cc + zm, hmem₂, ?_, hevp, hevm, ?_, ?_⟩
  · intro hEq
    have hzz : zp = zm := add_left_cancel hEq
    rw [hzz, hvm] at hvp
    refine hη ?_
    have h2 : (2 : ℂ) * η = 0 := by linear_combination -hvp
    simpa using h2
  · rw [add_sub_cancel_left]; linarith
  · rw [add_sub_cancel_left]; linarith

/-- Paper Lemma 2.3, step one: the fibre of `p` over the critical value inside
the component is the single point `cc`.  A second preimage would be regular, and
its inverse chart would give a third preimage of a nearby slit point, which the
two-sheet count forbids. -/
theorem bottleneck_critical_fibre_singleton (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (aHat : ℂ) (haHat : aHat ≠ 0) (h s δ : ℝ) (hh : 0 < h) (hs : 0 < s)
    (hsh : 5 / 4 * s < h) (hsδ : ‖aHat‖ * s ^ 2 ≤ δ) (hδ : δ = 1 - ‖p.eval cc‖)
    (hδpos : 0 < δ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (b₁ b₂ : ℂ)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (z : ℂ) (hz : z ∈ connectedComponentIn (Omega p) cc) (hpz : p.eval z = p.eval cc) :
    z = cc := by
  by_contra hne
  have hApos : 0 < ‖aHat‖ := norm_pos_iff.mpr haHat
  have hOopen : IsOpen (Omega p) := isOpen_lt p.continuous.norm continuous_const
  have hUopen : IsOpen (connectedComponentIn (Omega p) cc) := hOopen.connectedComponentIn
  have hreg : (Polynomial.derivative p).eval z ≠ 0 := fun hzero => hne (huniq z hz hzero)
  obtain ⟨c₀, hc₀, he₀⟩ : ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ p.eval = ⇑e := by
    have hd := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hreg
    exact ⟨hd.toOpenPartialHomeomorph p.eval, hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hρpos : 0 < ‖z - cc‖ / 3 := by
    have : 0 < ‖z - cc‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  set ρ : ℝ := ‖z - cc‖ / 3 with hρdef
  set V : Set ℂ := c₀.source ∩ connectedComponentIn (Omega p) cc ∩ Metric.ball z ρ with hVdef
  have hVopen : IsOpen V := (c₀.open_source.inter hUopen).inter Metric.isOpen_ball
  have hzV : z ∈ V := ⟨⟨hc₀, hz⟩, Metric.mem_ball_self hρpos⟩
  have hWopen : IsOpen (c₀ '' V) :=
    c₀.isOpen_image_of_subset_source hVopen (fun x hx => hx.1.1)
  have hvW : p.eval cc ∈ c₀ '' V := ⟨z, hzV, (congrFun he₀ z).symm.trans hpz⟩
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hWopen _ hvW
  set ν : ℝ := min s (4 * ρ / 5) with hνdef
  have hνpos : 0 < ν := lt_min hs (by linarith)
  set t' : ℝ := min (min (ε / 2) (δ / 2)) (ν ^ 2 * ‖aHat‖ / 2) with ht'def
  have ht'pos : 0 < t' :=
    lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have ht'ε : t' ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht'δ : t' ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht'ν : t' ≤ ν ^ 2 * ‖aHat‖ / 2 := min_le_right _ _
  have hn : ‖p.eval cc‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖p.eval cc / (‖p.eval cc‖ : ℂ)‖ = 1 := by simp [hn]
  set u : ℂ := p.eval cc / (‖p.eval cc‖ : ℂ) with hudef
  set ξ' : ℂ := p.eval cc + (t' : ℂ) * u with hξ'def
  have hξ'slit : ξ' ∈ bottleneckSlit (p.eval cc) :=
    ⟨t', ht'pos.le, by rw [← hδ]; linarith, rfl⟩
  have hdistξ' : ‖ξ' - p.eval cc‖ = t' := by
    rw [hξ'def, add_sub_cancel_left, norm_mul, hunit, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht'pos]
  have hξ'v : ξ' ≠ p.eval cc := by
    intro hEq
    rw [hEq, sub_self, norm_zero] at hdistξ'
    exact ht'pos.ne hdistξ'
  -- the value `η` of the two branches
  set η : ℂ := Complex.sqrt (((t' : ℂ) * u) / aHat) with hηdef
  have hη2 : aHat * η ^ 2 = (t' : ℂ) * u := by
    rw [hηdef, bottleneck_sqrt_sq, mul_div_cancel₀ _ haHat]
  have hηnormsq : ‖η‖ ^ 2 = t' / ‖aHat‖ := by
    have : ‖η‖ ^ 2 = ‖η ^ 2‖ := (norm_pow η 2).symm
    rw [this, hηdef, bottleneck_sqrt_sq, norm_div, norm_mul, hunit, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht'pos]
  have hηlt : ‖η‖ < ν := by
    have hsq : ‖η‖ ^ 2 < ν ^ 2 := by
      rw [hηnormsq]
      rw [div_lt_iff₀ hApos]
      nlinarith
    nlinarith [norm_nonneg η, hνpos]
  have hηne : η ≠ 0 := by
    intro hzero
    rw [hzero] at hη2
    simp at hη2
    rcases hη2 with hcase | hcase
    · exact ht'pos.ne' hcase
    · rw [hcase, norm_zero] at hunit; norm_num at hunit
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12, hp1, hp2, hb1, hb2⟩ :=
    bottleneck_two_local_preimages p cc hcrit aHat haHat h s δ hh hs hsh hsδ hδ hdisk
      η hηne (lt_of_lt_of_le hηlt (min_le_left _ _))
  rw [hη2, ← hξ'def] at hp1 hp2
  -- the third preimage, next to `z`
  have hξ'W : ξ' ∈ c₀ '' V := by
    refine hεsub ?_
    rw [Metric.mem_ball, dist_eq_norm, hdistξ']
    linarith
  obtain ⟨y, hyV, hy⟩ := hξ'W
  have hpy : p.eval y = ξ' := (congrFun he₀ y).trans hy
  have hxρ : ∀ x : ℂ, ‖x - cc‖ ≤ 5 / 4 * ‖η‖ → ‖x - cc‖ < ρ := by
    intro x hx
    have h1 : ‖η‖ < 4 * ρ / 5 := lt_of_lt_of_le hηlt (min_le_right _ _)
    linarith
  have hyfar : ρ < ‖y - cc‖ := by
    have hyz : ‖y - z‖ < ρ := by
      have hb := Metric.mem_ball.mp hyV.2
      rwa [dist_eq_norm] at hb
    have htri : ‖z - cc‖ ≤ ‖z - y‖ + ‖y - cc‖ := by
      simpa using norm_add_le (z - y) (y - cc)
    rw [norm_sub_rev z y] at htri
    have h3 : ‖z - cc‖ = 3 * ρ := by rw [hρdef]; ring
    rw [h3] at htri
    linarith
  have hy₁ : y ≠ x₁ := fun hEq => absurd (hEq ▸ hyfar) (not_lt.mpr (hxρ x₁ hb1).le)
  have hy₂ : y ≠ x₂ := fun hEq => absurd (hEq ▸ hyfar) (not_lt.mpr (hxρ x₂ hb2).le)
  exact bottleneck_no_three_preimages p cc hv hcover b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros huniq
    ξ' hξ'slit hξ'v x₁ x₂ y hx₁ hx₂ hyV.1.2 hp1 hp2 hpy hne12
    (fun hEq => hy₁ hEq.symm) (fun hEq => hy₂ hEq.symm)

/-- Paper Lemma 2.3: **every** preimage of the slit inside the component lies in
the small disc about `cc`.  This replaces the connectedness route: the two
branches at `cc` already exhaust the fibre, by the two-sheet count. -/
theorem bottleneck_slit_preimage_near (p : Polynomial ℂ) (cc : ℂ)
    (hcrit : (Polynomial.derivative p).IsRoot cc) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (aHat : ℂ) (haHat : aHat ≠ 0) (h : ℝ) (hh : 0 < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (δ : ℝ) (hδ : δ = 1 - ‖p.eval cc‖) (hδpos : 0 < δ)
    (hδsmall : δ < ‖aHat‖ * h ^ 2 / 4)
    (b₁ b₂ : ℂ)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (z : ℂ) (hz : z ∈ connectedComponentIn (Omega p) cc)
    (hslit : p.eval z ∈ bottleneckSlit (p.eval cc)) :
    ‖z - cc‖ < 4 / 3 * Real.sqrt (δ / ‖aHat‖) := by
  have hApos : 0 < ‖aHat‖ := norm_pos_iff.mpr haHat
  have hdivpos : 0 < δ / ‖aHat‖ := div_pos hδpos hApos
  set s : ℝ := Real.sqrt (δ / ‖aHat‖) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.mpr hdivpos
  have hs2 : s ^ 2 = δ / ‖aHat‖ := Real.sq_sqrt hdivpos.le
  have hAs2 : ‖aHat‖ * s ^ 2 = δ := by
    rw [hs2, mul_div_cancel₀ _ (ne_of_gt hApos)]
  have hshalf : s < h / 2 := by
    have hlt : s ^ 2 < (h / 2) ^ 2 := by
      rw [hs2, div_lt_iff₀ hApos]
      nlinarith
    nlinarith [hspos, (by linarith : (0 : ℝ) < h / 2)]
  have hsh : 5 / 4 * s < h := by linarith
  by_cases hξv : p.eval z = p.eval cc
  · have hzc : z = cc :=
      bottleneck_critical_fibre_singleton p cc hcrit hv hcover aHat haHat h s δ hh hspos
        hsh (le_of_eq hAs2) hδ hδpos hdisk b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros huniq z hz hξv
    rw [hzc, sub_self, norm_zero]
    positivity
  · have ht : ‖p.eval z - p.eval cc‖ < δ := by
      have hx := bottleneckSlit_norm_sub_lt (p.eval cc) (p.eval z) hv hslit
      rw [← hδ] at hx
      exact hx
    set η : ℂ := Complex.sqrt ((p.eval z - p.eval cc) / aHat) with hηdef
    have hη2 : aHat * η ^ 2 = p.eval z - p.eval cc := by
      rw [hηdef, bottleneck_sqrt_sq, mul_div_cancel₀ _ haHat]
    have hηnormsq : ‖η‖ ^ 2 = ‖p.eval z - p.eval cc‖ / ‖aHat‖ := by
      have hx : ‖η‖ ^ 2 = ‖η ^ 2‖ := (norm_pow η 2).symm
      rw [hx, hηdef, bottleneck_sqrt_sq, norm_div]
    have hηnorm2 : ‖aHat‖ * ‖η‖ ^ 2 = ‖p.eval z - p.eval cc‖ := by
      rw [hηnormsq, mul_div_cancel₀ _ (ne_of_gt hApos)]
    have hηs : ‖η‖ < s := by
      have hmul : ‖aHat‖ * ‖η‖ ^ 2 < ‖aHat‖ * s ^ 2 := by rw [hηnorm2, hAs2]; exact ht
      have hsq : ‖η‖ ^ 2 < s ^ 2 := by nlinarith
      nlinarith [norm_nonneg η, hspos]
    have hηne : η ≠ 0 := by
      intro hzero
      rw [hzero] at hη2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hη2
      exact hξv (sub_eq_zero.mp hη2.symm)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12, hp1, hp2, hbb1, hbb2⟩ :=
      bottleneck_two_local_preimages p cc hcrit aHat haHat h s δ hh hspos hsh
        (le_of_eq hAs2) hδ hdisk η hηne hηs
    rw [hη2] at hp1 hp2
    have hp1' : p.eval x₁ = p.eval z := by rw [hp1]; ring
    have hp2' : p.eval x₂ = p.eval z := by rw [hp2]; ring
    have hcase : z = x₁ ∨ z = x₂ := by
      by_contra hcon
      push_neg at hcon
      exact bottleneck_no_three_preimages p cc hv hcover b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros
        huniq (p.eval z) hslit (fun hEq => hξv hEq) x₁ x₂ z hx₁ hx₂ hz hp1' hp2' rfl
        hne12 (fun hEq => hcon.1 hEq.symm) (fun hEq => hcon.2 hEq.symm)
    rcases hcase with hEq | hEq
    · rw [hEq]; linarith
    · rw [hEq]; linarith

/-! ## Lemma 2.3 and Corollary 2.4

Both topological inputs of the conditional reduction are now discharged: the
covering by `s3_bottleneck_isCoveringMap`, and the localisation of the slit
preimage by `bottleneck_slit_preimage_near`, which replaces preconnectedness of
the whole slit preimage by the sharper statement that the two branches at `cc`
already exhaust each slit fibre. -/

/-- Corollary 2.4 (the disk criterion) combined with Lemma 2.3, in the single
form S6 consumes: under the disk criterion at the critical point `cc` with
comparison coefficient `aHat` and radius `h`, every path inside the component
joining the two zeros has length at least
`‖b₁ - cc‖ + ‖b₂ - cc‖ - (8/3)√(δ/‖aHat‖)`.

Owner: slice S3. -/
theorem s3_bottleneck_length
    (p : Polynomial ℂ) (cc : ℂ) (hcc : cc ∈ Omega p)
    (hcrit : (Polynomial.derivative p).IsRoot cc)
    (hv : p.eval cc ≠ 0)
    (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (hsimple : Polynomial.rootMultiplicity cc (Polynomial.derivative p) = 1)
    (aHat : ℂ) (haHat : aHat ≠ 0) (h : ℝ) (hh : 0 < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (δ : ℝ) (hδ : δ = 1 - ‖p.eval cc‖) (hδpos : 0 < δ)
    (hδsmall : δ < ‖aHat‖ * h ^ 2 / 4)
    (γ : ℝ → ℂ) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : γ 0 = b₁) (hγ1 : γ 1 = b₂)
    (hγmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ connectedComponentIn (Omega p) cc) :
    ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ - 8 / 3 * Real.sqrt (δ / ‖aHat‖))
      ≤ pathLength γ := by
  have hdeg := bottleneck_natDegree_pos p cc b₁ hv hr₁
  have hcover := s3_bottleneck_isCoveringMap p cc hcc hv hdeg huniq
  obtain ⟨τ, hτ, hmeet⟩ := bottleneck_path_meets_slit_of_covering p cc hv hcover
    b₁ b₂ hne hr₁ hr₂ γ hcont hγ0 hγ1 hγmem
  exact bottleneck_length_of_near_point γ b₁ b₂ cc hγ0 hγ1 δ aHat τ hτ
    (bottleneck_slit_preimage_near p cc hcrit hv hcover aHat haHat h hh hdisk δ hδ
      hδpos hδsmall b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros huniq (γ τ) hmeet.1 hmeet.2)

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/InstanceCritical.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of the concrete critical configuration of `ani_degree7_counterexample.tex`
at `s = 10^-6`. -/

/-
Slice S4.  Helper development lives in `Erdos1041.Counterexample.S4Proofs`; the
obligations are re-exported at the interface names
`Erdos1041.Counterexample.s4_f_monic_degree`, `s4_roots_on_circle`,
`s4_roots_nodup` at the end of the file.

The root argument follows a Cayley-transform route.  With
`chi x = (1 + i x)/(1 - i x)` one has the
exact Gaussian-rational identity `(1 - i x)^7 F(chi x) = 2 i H(x)` for an
explicit degree-seven *real* polynomial `H`, and seven exact rational sign
changes of `H` produce seven distinct roots of `F` of modulus exactly one.
-/

noncomputable section
open scoped ComplexConjugate _root_.NNReal
namespace Counterexample

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-! ## §A  Trigonometric anchors for the seventh roots of unity

Public, because slices S5 and S7 need the same enclosures.  Everything is
derived from one Chebyshev relation, `8c³ + 4c² − 4c − 1 = 0` for
`c = cos(2π/7)`, together with `Real.pi_gt_d6` / `Real.pi_lt_d6`.  This is the
only place in slice S4 where `Real.pi` enters; every other estimate is exact
rational arithmetic. -/

theorem two_pi_div_seven_lb : (8975977 / 10 ^ 7 : ℝ) < 2 * Real.pi / 7 := by
  have h := Real.pi_gt_d6
  norm_num at h ⊢
  linarith

theorem two_pi_div_seven_ub : 2 * Real.pi / 7 < (8975980 / 10 ^ 7 : ℝ) := by
  have h := Real.pi_lt_d6
  norm_num at h ⊢
  linarith

theorem two_pi_div_seven_pos : 0 < 2 * Real.pi / 7 := by
  have := two_pi_div_seven_lb; linarith

theorem two_pi_div_seven_lt_pi : 2 * Real.pi / 7 < Real.pi := by
  have := Real.pi_pos; linarith

/-- A crude enclosure of `cos(2π/7)`, wide but enough to isolate the relevant
root of the Chebyshev cubic. -/
theorem cos_two_pi_div_seven_crude :
    (5630 / 10000 : ℝ) < Real.cos (2 * Real.pi / 7) ∧
      Real.cos (2 * Real.pi / 7) < (6312 / 10000 : ℝ) := by
  have hlb := two_pi_div_seven_lb
  have hub := two_pi_div_seven_ub
  have hpos := two_pi_div_seven_pos
  have habs : |2 * Real.pi / 7| ≤ 1 := by
    rw [abs_of_pos hpos]; linarith
  have hb := Real.cos_bound habs
  rw [abs_of_pos hpos] at hb
  rw [abs_le] at hb
  have h2u : (2 * Real.pi / 7) ^ 2 < 8056822 / 10 ^ 7 := by nlinarith
  have h2l : (8056816 / 10 ^ 7 : ℝ) < (2 * Real.pi / 7) ^ 2 := by nlinarith
  have h4u : (2 * Real.pi / 7) ^ 4 < 6492000 / 10 ^ 7 := by nlinarith
  constructor
  · nlinarith [hb.1]
  · nlinarith [hb.2]

/-- The Chebyshev relation: `cos(4θ) = cos(3θ)` at `θ = 2π/7` because
`4θ = 2π − 3θ`. -/
theorem cos_two_pi_div_seven_cubic :
    8 * Real.cos (2 * Real.pi / 7) ^ 3 + 4 * Real.cos (2 * Real.pi / 7) ^ 2
      - 4 * Real.cos (2 * Real.pi / 7) - 1 = 0 := by
  have hsym : Real.cos (4 * (2 * Real.pi / 7)) = Real.cos (3 * (2 * Real.pi / 7)) := by
    have he : (4 : ℝ) * (2 * Real.pi / 7) = 2 * Real.pi - 3 * (2 * Real.pi / 7) := by ring
    rw [he, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  have h3 := Real.cos_three_mul (2 * Real.pi / 7)
  have h4 : Real.cos (4 * (2 * Real.pi / 7))
      = 8 * Real.cos (2 * Real.pi / 7) ^ 4 - 8 * Real.cos (2 * Real.pi / 7) ^ 2 + 1 := by
    have e : (4 : ℝ) * (2 * Real.pi / 7) = 2 * (2 * (2 * Real.pi / 7)) := by ring
    rw [e, Real.cos_two_mul, Real.cos_two_mul]
    ring
  rw [h4, h3] at hsym
  have hkey : (Real.cos (2 * Real.pi / 7) - 1) *
      (8 * Real.cos (2 * Real.pi / 7) ^ 3 + 4 * Real.cos (2 * Real.pi / 7) ^ 2
        - 4 * Real.cos (2 * Real.pi / 7) - 1) = 0 := by
    linear_combination hsym
  have hne : Real.cos (2 * Real.pi / 7) - 1 ≠ 0 := by
    have h := cos_two_pi_div_seven_crude.2
    intro hz
    rw [sub_eq_zero] at hz
    rw [hz] at h
    norm_num at h
  exact (mul_eq_zero.mp hkey).resolve_left hne

/-- `cos(2π/7) ∈ (0.6234, 0.6236)`. -/
theorem cos_two_pi_div_seven_bounds :
    (6234 / 10000 : ℝ) < Real.cos (2 * Real.pi / 7) ∧
      Real.cos (2 * Real.pi / 7) < (6236 / 10000 : ℝ) := by
  obtain ⟨h1, h2⟩ := cos_two_pi_div_seven_crude
  have hg := cos_two_pi_div_seven_cubic
  have hq : ∀ a : ℝ, 56 / 100 ≤ a → a ≤ 64 / 100 →
      0 < 8 * (Real.cos (2 * Real.pi / 7) ^ 2 + Real.cos (2 * Real.pi / 7) * a + a ^ 2)
        + 4 * (Real.cos (2 * Real.pi / 7) + a) - 4 := by
    intro a ha1 ha2
    nlinarith [h1, h2, ha1, ha2,
      mul_pos (show (0:ℝ) < Real.cos (2 * Real.pi / 7) by linarith)
        (show (0:ℝ) < a by linarith)]
  constructor
  · by_contra hcon
    push_neg at hcon
    have hq' := hq (6234 / 10000) (by norm_num) (by norm_num)
    have hid : (0 : ℝ) - (8 * (6234 / 10000 : ℝ) ^ 3 + 4 * (6234 / 10000 : ℝ) ^ 2
          - 4 * (6234 / 10000 : ℝ) - 1)
        = (Real.cos (2 * Real.pi / 7) - 6234 / 10000) *
          (8 * (Real.cos (2 * Real.pi / 7) ^ 2
              + Real.cos (2 * Real.pi / 7) * (6234 / 10000) + (6234 / 10000 : ℝ) ^ 2)
            + 4 * (Real.cos (2 * Real.pi / 7) + 6234 / 10000) - 4) := by
      linear_combination (-1 : ℝ) * hg
    nlinarith [hid, hq', hcon]
  · by_contra hcon
    push_neg at hcon
    have hq' := hq (6236 / 10000) (by norm_num) (by norm_num)
    have hid : (0 : ℝ) - (8 * (6236 / 10000 : ℝ) ^ 3 + 4 * (6236 / 10000 : ℝ) ^ 2
          - 4 * (6236 / 10000 : ℝ) - 1)
        = (Real.cos (2 * Real.pi / 7) - 6236 / 10000) *
          (8 * (Real.cos (2 * Real.pi / 7) ^ 2
              + Real.cos (2 * Real.pi / 7) * (6236 / 10000) + (6236 / 10000 : ℝ) ^ 2)
            + 4 * (Real.cos (2 * Real.pi / 7) + 6236 / 10000) - 4) := by
      linear_combination (-1 : ℝ) * hg
    nlinarith [hid, hq', hcon]

/-- `sin(2π/7) ∈ (0.7817, 0.7820)`. -/
theorem sin_two_pi_div_seven_bounds :
    (7817 / 10000 : ℝ) < Real.sin (2 * Real.pi / 7) ∧
      Real.sin (2 * Real.pi / 7) < (7820 / 10000 : ℝ) := by
  obtain ⟨hc1, hc2⟩ := cos_two_pi_div_seven_bounds
  have hsq : Real.sin (2 * Real.pi / 7) ^ 2 = 1 - Real.cos (2 * Real.pi / 7) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 7)
    linarith
  have hpos : 0 < Real.sin (2 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi two_pi_div_seven_pos two_pi_div_seven_lt_pi
  constructor <;> nlinarith [hsq, hpos, hc1, hc2]

/-! ### The seventh roots of unity as powers of `u 1` -/

theorem u_succ (j : ℕ) : u (j + 1) = u 1 * u j := by
  unfold u
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem u_zero : u 0 = 1 := by
  unfold u
  norm_num

theorem u_one_eq : u 1
    = ((Real.cos (2 * Real.pi / 7) : ℝ) : ℂ)
      + ((Real.sin (2 * Real.pi / 7) : ℝ) : ℂ) * Complex.I := by
  unfold u
  have h : (2 * (Real.pi : ℂ) * ((1 : ℕ) : ℂ) * Complex.I / 7)
      = (((2 * Real.pi / 7 : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem u_one_re : (u 1).re = Real.cos (2 * Real.pi / 7) := by
  rw [u_one_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem u_one_im : (u 1).im = Real.sin (2 * Real.pi / 7) := by
  rw [u_one_eq]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem u_step_re (j : ℕ) :
    (u (j + 1)).re = (u 1).re * (u j).re - (u 1).im * (u j).im := by
  rw [u_succ]; exact Complex.mul_re _ _

theorem u_step_im (j : ℕ) :
    (u (j + 1)).im = (u 1).re * (u j).im + (u 1).im * (u j).re := by
  rw [u_succ]; exact Complex.mul_im _ _

/-! ### Rational enclosures of `Re u j`, `Im u j` for `j = 0,…,6`

Obtained by six steps of interval multiplication from `u 1`; the widest box is
`j = 6`, at `6·10⁻³`.  Every row is verified against
`INSTANCE_CERTIFICATES.md` §1. -/

theorem u_bounds_0 :
    ((1 : ℝ) ≤ (u 0).re ∧ (u 0).re ≤ 1) ∧ ((0 : ℝ) ≤ (u 0).im ∧ (u 0).im ≤ 0) := by
  rw [u_zero]; norm_num

theorem u_bounds_1 :
    ((6234 / 10000 : ℝ) ≤ (u 1).re ∧ (u 1).re ≤ 6236 / 10000) ∧
      ((7817 / 10000 : ℝ) ≤ (u 1).im ∧ (u 1).im ≤ 7820 / 10000) := by
  rw [u_one_re, u_one_im]
  obtain ⟨c1, c2⟩ := cos_two_pi_div_seven_bounds
  obtain ⟨s1, s2⟩ := sin_two_pi_div_seven_bounds
  exact ⟨⟨c1.le, c2.le⟩, ⟨s1.le, s2.le⟩⟩

theorem u_bounds_2 :
    ((-2229 / 10000 : ℝ) ≤ (u 2).re ∧ (u 2).re ≤ -2221 / 10000) ∧
      ((9746 / 10000 : ℝ) ≤ (u 2).im ∧ (u 2).im ≤ 9754 / 10000) := by
  have hre : (u 2).re = (u 1).re * (u 1).re - (u 1).im * (u 1).im := u_step_re 1
  have him : (u 2).im = (u 1).re * (u 1).im + (u 1).im * (u 1).re := u_step_im 1
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a1, a2, b1, b2]

theorem u_bounds_3 :
    ((-9018 / 10000 : ℝ) ≤ (u 3).re ∧ (u 3).re ≤ -9003 / 10000) ∧
      ((4332 / 10000 : ℝ) ≤ (u 3).im ∧ (u 3).im ≤ 4347 / 10000) := by
  have hre : (u 3).re = (u 1).re * (u 2).re - (u 1).im * (u 2).im := u_step_re 2
  have him : (u 3).im = (u 1).re * (u 2).im + (u 1).im * (u 2).re := u_step_im 2
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := u_bounds_2
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a1, a2, b1, b2, c1, c2, d1, d2]

theorem u_bounds_4 :
    ((-9023 / 10000 : ℝ) ≤ (u 4).re ∧ (u 4).re ≤ -8998 / 10000) ∧
      ((-4352 / 10000 : ℝ) ≤ (u 4).im ∧ (u 4).im ≤ -4326 / 10000) := by
  have hre : (u 4).re = (u 1).re * (u 3).re - (u 1).im * (u 3).im := u_step_re 3
  have him : (u 4).im = (u 1).re * (u 3).im + (u 1).im * (u 3).re := u_step_im 3
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := u_bounds_3
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a1, a2, b1, b2, c1, c2, d1, d2]

theorem u_bounds_5 :
    ((-2246 / 10000 : ℝ) ≤ (u 5).re ∧ (u 5).re ≤ -2206 / 10000) ∧
      ((-9770 / 10000 : ℝ) ≤ (u 5).im ∧ (u 5).im ≤ -9730 / 10000) := by
  have hre : (u 5).re = (u 1).re * (u 4).re - (u 1).im * (u 4).im := u_step_re 4
  have him : (u 5).im = (u 1).re * (u 4).im + (u 1).im * (u 4).re := u_step_im 4
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := u_bounds_4
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a1, a2, b1, b2, c1, c2, d1, d2]

theorem u_bounds_6 :
    ((6205 / 10000 : ℝ) ≤ (u 6).re ∧ (u 6).re ≤ 6265 / 10000) ∧
      ((-7849 / 10000 : ℝ) ≤ (u 6).im ∧ (u 6).im ≤ -7790 / 10000) := by
  have hre : (u 6).re = (u 1).re * (u 5).re - (u 1).im * (u 5).im := u_step_re 5
  have him : (u 6).im = (u 1).re * (u 5).im + (u 1).im * (u 5).re := u_step_im 5
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := u_bounds_5
  rw [hre, him]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a1, a2, b1, b2, c1, c2, d1, d2]

/-! ### The two anchors named in the interface statement -/

theorem exp_six_pi_div_seven : Complex.exp (6 * Real.pi * Complex.I / 7) = u 3 := by
  unfold u
  congr 1
  push_cast
  ring

theorem exp_neg_two_pi_div_seven : Complex.exp (-2 * Real.pi * Complex.I / 7) = u 6 := by
  unfold u
  have e : (2 * (Real.pi : ℂ) * ((6 : ℕ) : ℂ) * Complex.I / 7)
      = -2 * (Real.pi : ℂ) * Complex.I / 7 + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### Separation of the seven anchors

`‖u i - u j‖ ≥ 2 sin(π/7) > 0.867` for `i ≠ j`; only the crude bound `1/5` is
needed, and only against `u 3` and `u 6`. -/

theorem norm_sub_ge_of_box {z w : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) : d ≤ ‖z - w‖ := by
  have hn : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  nlinarith [hn, h, norm_nonneg (z - w), hd]

theorem u_sep_three (k : ℕ) (hk : k < 7) (hne : k ≠ 3) : (1 / 5 : ℝ) ≤ ‖u k - u 3‖ := by
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ := u_bounds_3
  interval_cases k
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_0; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_2; nlinarith)
  · exact absurd rfl hne
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_4; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_5; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_6; nlinarith)

theorem u_sep_six (k : ℕ) (hk : k < 7) (hne : k ≠ 6) : (1 / 5 : ℝ) ≤ ‖u k - u 6‖ := by
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ := u_bounds_6
  interval_cases k
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_0; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_1; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_2; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_3; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_4; nlinarith)
  · exact norm_sub_ge_of_box (by norm_num)
      (by obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u_bounds_5; nlinarith)
  · exact absurd rfl hne

namespace S4Proofs

/-! ## Basic facts about the constants -/

theorem rho_pos : 0 < (ρ : ℝ) := by
  norm_num [ρ, s]

theorem rho_lt_one : (ρ : ℝ) < 1 := by
  norm_num [ρ, s]

theorem rho_ne_zero : (ρ : ℂ) ≠ 0 := by
  norm_num [ρ, s]

theorem eps_pos : 0 < (ε : ℝ) := by
  norm_num [ε, s]

theorem eps_ne_zero : (ε : ℂ) ≠ 0 := by
  norm_num [ε, s]

/-! ## The first obligation: `f` is monic of degree seven -/

theorem s4_f_monic_degree' : f.Monic ∧ f.natDegree = 7 := by
  constructor
  · unfold f
    monicity!
  · unfold f
    compute_degree!

/-! ## Exact scaling identities -/

/-- Exact rescaling, without introducing a reciprocal polynomial. -/
theorem f_eval_scale (z : ℂ) :
    f.eval ((ρ : ℂ) * z) = (ρ : ℂ) ^ 7 * F.eval z := by
  simp only [f, F, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- `F` written out in the paper's form (paper (1.3)). -/
theorem F_eval (z : ℂ) :
    F.eval z = z ^ 7 - 1
      + (ε : ℂ) ^ 4 * (a * z ^ 3 - conj a * z ^ 4)
      + (ε : ℂ) ^ 5 * (b * z ^ 2 - conj b * z ^ 5)
      + (ε : ℂ) ^ 6 * (c * z - conj c * z ^ 6) := by
  simp only [F, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem conj_a : conj a = (A : ℂ) + (s : ℂ) * Complex.I := by
  simp only [a, map_sub, map_mul, map_ratCast, Complex.conj_I]
  ring

theorem conj_b : conj b = -(Complex.I * (B : ℂ)) + ((9 / 5 : ℚ) : ℂ) * (s : ℂ) := by
  simp only [b, map_add, map_mul, map_ratCast, Complex.conj_I]
  ring

theorem conj_c : conj c = -(Cconst : ℂ) + ((162 / 25 : ℚ) : ℂ) * (s : ℂ) * Complex.I := by
  simp only [c, map_sub, map_neg, map_mul, map_ratCast, Complex.conj_I]
  ring

/-- Explicit evaluation of the scaled model; no numerical approximation. -/
theorem Q_eval_expanded (w : ℂ) :
    Q.eval w = w ^ 7 + a * w ^ 3 + b * w ^ 2 + c * w
      - (s : ℂ) ^ 2 * conj a * w ^ 4
      - (s : ℂ) ^ 6 * conj b * w ^ 5
      - (s : ℂ) ^ 10 * conj c * w ^ 6 := by
  simp only [Q, P, G, E, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, a, b, c]
  push_cast
  ring

/-- The first exact scaling identity, paper (4.4). -/
theorem F_eval_eps (w : ℂ) :
    F.eval ((ε : ℂ) * w) = -1 + (ε : ℂ) ^ 7 * Q.eval w := by
  rw [Q_eval_expanded, F_eval]
  simp only [ε]
  push_cast
  ring

/-- Physical evaluation expressed entirely through the scaled model. -/
theorem f_eval_rho_eps (w : ℂ) :
    f.eval ((ρ : ℂ) * (ε : ℂ) * w) =
      (ρ : ℂ) ^ 7 * (-1 + (ε : ℂ) ^ 7 * Q.eval w) := by
  rw [mul_assoc, f_eval_scale, F_eval_eps]

/-! ## A Cayley-transform replacement for the nested root disks

Write `chi x = (1 + i x)/(1 - i x)`.  The real polynomial `H` below satisfies
`(1 - i x)^7 F(chi x) = 2 i H(x)`.  Seven rational sign changes give seven
distinct unit-modulus roots directly.  This avoids a root-counting contour
theorem and avoids approximate-to-exact reflection arguments.
-/

def cayley (x : ℝ) : ℂ :=
  (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)

def cayleyH (x : ℝ) : ℝ :=
    7 * x - 35 * x ^ 3 + 21 * x ^ 5 - x ^ 7
      - (ε : ℝ) ^ 4 * (1 + x ^ 2) ^ 3 * ((s : ℝ) + (A : ℝ) * x)
      + (ε : ℝ) ^ 5 * (1 + x ^ 2) ^ 2 *
          ((B : ℝ) * (1 - 3 * x ^ 2) + (9 / 5 : ℝ) * (s : ℝ) * (x ^ 3 - 3 * x))
      + (ε : ℝ) ^ 6 * (1 + x ^ 2) *
          ((Cconst : ℝ) * (5 * x - 10 * x ^ 3 + x ^ 5)
            - (162 / 25 : ℝ) * (s : ℝ) * (1 - 10 * x ^ 2 + 5 * x ^ 4))

def bracketLo : Fin 7 → ℝ :=
  ![-1 / 10000, 4815 / 10000, 12539 / 10000, 43812 / 10000,
    -43813 / 10000, -12540 / 10000, -4816 / 10000]

def bracketHi : Fin 7 → ℝ :=
  ![1 / 10000, 4816 / 10000, 12540 / 10000, 43813 / 10000,
    -43812 / 10000, -12539 / 10000, -4815 / 10000]

theorem cayley_den_ne_zero (x : ℝ) : (1 - (x : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

theorem cayley_norm (x : ℝ) : ‖cayley x‖ = 1 := by
  have heq : ‖1 + (x : ℂ) * Complex.I‖ = ‖1 - (x : ℂ) * Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply]
  unfold cayley
  rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr (cayley_den_ne_zero x))]

theorem cayley_injective : Function.Injective cayley := by
  intro x y h
  have hc := (div_eq_div_iff (cayley_den_ne_zero x) (cayley_den_ne_zero y)).mp h
  have hi := congrArg Complex.im hc
  norm_num at hi
  linarith

/-- The exact Gaussian-rational identity behind the whole root argument.
Proved by clearing the nonvanishing Cayley denominator; no approximation. -/
theorem cayley_identity (x : ℝ) :
    (1 - (x : ℂ) * Complex.I) ^ 7 * F.eval (cayley x) =
      2 * Complex.I * (cayleyH x : ℂ) := by
  have hden := cayley_den_ne_zero x
  rw [F_eval, conj_a, conj_b, conj_c]
  unfold cayley cayleyH a b c
  push_cast
  field_simp
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, pow_succ] <;> ring

theorem cayleyH_continuous : Continuous cayleyH := by
  unfold cayleyH
  fun_prop

/-- Seven exact sign changes, not floating-point approximations. -/
theorem cayley_signs (j : Fin 7) :
    bracketLo j < bracketHi j ∧
      ((cayleyH (bracketLo j) < 0 ∧ 0 < cayleyH (bracketHi j)) ∨
       (cayleyH (bracketHi j) < 0 ∧ 0 < cayleyH (bracketLo j))) := by
  fin_cases j <;>
    norm_num [bracketLo, bracketHi, cayleyH, ε, s, A, B, Cconst, t]

theorem exists_cayley_root (j : Fin 7) :
    ∃ x : ℝ, x ∈ Set.Ioo (bracketLo j) (bracketHi j) ∧ cayleyH x = 0 := by
  rcases cayley_signs j with ⟨hab, hs⟩
  rcases hs with hs | hs
  · exact intermediate_value_Ioo hab.le cayleyH_continuous.continuousOn hs
  · exact intermediate_value_Ioo' hab.le cayleyH_continuous.continuousOn hs

def realRoot (j : Fin 7) : ℝ := Classical.choose (exists_cayley_root j)

theorem realRoot_mem (j : Fin 7) :
    realRoot j ∈ Set.Ioo (bracketLo j) (bracketHi j) :=
  (Classical.choose_spec (exists_cayley_root j)).1

theorem realRoot_zero (j : Fin 7) : cayleyH (realRoot j) = 0 :=
  (Classical.choose_spec (exists_cayley_root j)).2

theorem realRoot_injective : Function.Injective realRoot := by
  intro i j hij
  by_contra hne
  have hi := realRoot_mem i
  have hj := realRoot_mem j
  fin_cases i <;> fin_cases j <;>
    norm_num [Set.mem_Ioo, bracketLo, bracketHi] at * <;> linarith

/-- The seven physical roots constructed from the seven real brackets. -/
def physicalRoot (j : Fin 7) : ℂ := (ρ : ℂ) * cayley (realRoot j)

theorem cayley_realRoot_isRoot (j : Fin 7) : F.IsRoot (cayley (realRoot j)) := by
  have h := cayley_identity (realRoot j)
  rw [realRoot_zero] at h
  simp only [Complex.ofReal_zero, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (cayley_den_ne_zero _))

theorem physicalRoot_isRoot (j : Fin 7) : f.IsRoot (physicalRoot j) := by
  have h : f.eval ((ρ : ℂ) * cayley (realRoot j)) = 0 := by
    rw [f_eval_scale, cayley_realRoot_isRoot, mul_zero]
  exact h

theorem physicalRoot_norm (j : Fin 7) : ‖physicalRoot j‖ = (ρ : ℝ) := by
  simp [physicalRoot, cayley_norm, Complex.norm_ratCast, abs_of_pos rho_pos]

theorem physicalRoot_injective : Function.Injective physicalRoot := by
  intro i j h
  apply realRoot_injective
  apply cayley_injective
  exact mul_left_cancel₀ rho_ne_zero h

/-- The seven roots as a multiset (no `DecidableEq ℂ` needed). -/
def rootMul : Multiset ℂ := Multiset.map physicalRoot Finset.univ.val

theorem rootMul_nodup : rootMul.Nodup :=
  Multiset.Nodup.map physicalRoot_injective Finset.univ.nodup

theorem rootMul_card : Multiset.card rootMul = 7 := by
  simp [rootMul]

theorem f_ne_zero : f ≠ 0 := s4_f_monic_degree'.1.ne_zero

/-- All multiplicities are exhausted by the seven distinct constructed roots. -/
theorem f_roots_eq : f.roots = rootMul := by
  have hsub : rootMul ⊆ f.roots := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (Polynomial.mem_roots f_ne_zero).mpr (physicalRoot_isRoot j)
  have hle : rootMul ≤ f.roots := (Multiset.le_iff_subset rootMul_nodup).mpr hsub
  obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hle
  have hdeg := Polynomial.card_roots' f
  rw [s4_f_monic_degree'.2, hm, Multiset.card_add, rootMul_card] at hdeg
  have hm0 : Multiset.card m = 0 := by omega
  have hmz : m = 0 := Multiset.card_eq_zero.mp hm0
  rw [hm, hmz, add_zero]

/-- The second obligation. -/
theorem s4_roots_on_circle' : ∀ z, f.IsRoot z → ‖z‖ = (ρ : ℝ) := by
  intro z hz
  have hm : z ∈ rootMul := by
    rw [← f_roots_eq]
    exact (Polynomial.mem_roots f_ne_zero).mpr hz
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hm
  exact physicalRoot_norm j

/-- The third obligation. -/
theorem s4_roots_nodup' : f.roots.Nodup := by
  rw [f_roots_eq]
  exact rootMul_nodup

/-- Every root of `f` is one of the seven constructed ones. -/
theorem exists_index_of_isRoot {z : ℂ} (hz : f.IsRoot z) : ∃ j : Fin 7, z = physicalRoot j := by
  have hm : z ∈ rootMul := by
    rw [← f_roots_eq]
    exact (Polynomial.mem_roots f_ne_zero).mpr hz
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j, hj.symm⟩

/-! ## The constructed roots sit next to the seventh roots of unity

`cayley x - w = ((1 + ix) - w(1 - ix)) / (1 - ix)`, so the whole estimate is a
rational computation in `x`, `Re w`, `Im w` with no division and no
trigonometry beyond the anchor enclosures of §A.  The uniform deviation budget
`1/100` covers every one of the seven cases (worst case `8·10⁻³`, at `j = 4`). -/

theorem norm_cayley_sub_lt {x : ℝ} {w : ℂ}
    (hA : |1 - w.re - w.im * x| ≤ 1 / 100)
    (hB : |x + w.re * x - w.im| ≤ 1 / 100) :
    ‖cayley x - w‖ < 1 / 10 := by
  have hden := cayley_den_ne_zero x
  have hrw : cayley x - w
      = ((1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I))
        / (1 - (x : ℂ) * Complex.I) := by
    rw [cayley]; field_simp
  have hd2 : ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hn2 : ‖(1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I)‖ ^ 2
      = (1 - w.re - w.im * x) ^ 2 + (x + w.re * x - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hdpos : 0 < ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ := norm_pos_iff.mpr hden
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hAsq : (1 - w.re - w.im * x) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    nlinarith [hA'.1, hA'.2]
  have hBsq : (x + w.re * x - w.im) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    nlinarith [hB'.1, hB'.2]
  rw [hrw, norm_div, div_lt_iff₀ hdpos]
  nlinarith [hn2, hd2, hAsq, hBsq, hdpos, sq_nonneg x,
    norm_nonneg ((1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I))]

theorem cayley_near_u_0 : ‖cayley (realRoot 0) - u 0‖ < 1 / 10 := by
  have hx1 : (-1 / 10000 : ℝ) < realRoot 0 := (realRoot_mem 0).1
  have hx2 : realRoot 0 < (1 / 10000 : ℝ) := (realRoot_mem 0).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_0
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_1 : ‖cayley (realRoot 1) - u 1‖ < 1 / 10 := by
  have hx1 : (4815 / 10000 : ℝ) < realRoot 1 := (realRoot_mem 1).1
  have hx2 : realRoot 1 < (4816 / 10000 : ℝ) := (realRoot_mem 1).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_1
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_2 : ‖cayley (realRoot 2) - u 2‖ < 1 / 10 := by
  have hx1 : (12539 / 10000 : ℝ) < realRoot 2 := (realRoot_mem 2).1
  have hx2 : realRoot 2 < (12540 / 10000 : ℝ) := (realRoot_mem 2).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_2
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_3 : ‖cayley (realRoot 3) - u 3‖ < 1 / 10 := by
  have hx1 : (43812 / 10000 : ℝ) < realRoot 3 := (realRoot_mem 3).1
  have hx2 : realRoot 3 < (43813 / 10000 : ℝ) := (realRoot_mem 3).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_3
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_4 : ‖cayley (realRoot 4) - u 4‖ < 1 / 10 := by
  have hx1 : (-43813 / 10000 : ℝ) < realRoot 4 := (realRoot_mem 4).1
  have hx2 : realRoot 4 < (-43812 / 10000 : ℝ) := (realRoot_mem 4).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_4
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_5 : ‖cayley (realRoot 5) - u 5‖ < 1 / 10 := by
  have hx1 : (-12540 / 10000 : ℝ) < realRoot 5 := (realRoot_mem 5).1
  have hx2 : realRoot 5 < (-12539 / 10000 : ℝ) := (realRoot_mem 5).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_5
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u_6 : ‖cayley (realRoot 6) - u 6‖ < 1 / 10 := by
  have hx1 : (-4816 / 10000 : ℝ) < realRoot 6 := (realRoot_mem 6).1
  have hx2 : realRoot 6 < (-4815 / 10000 : ℝ) := (realRoot_mem 6).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_6
  exact norm_cayley_sub_lt (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)

theorem cayley_near_u (j : Fin 7) : ‖cayley (realRoot j) - u (j : ℕ)‖ < 1 / 10 := by
  fin_cases j
  · exact cayley_near_u_0
  · exact cayley_near_u_1
  · exact cayley_near_u_2
  · exact cayley_near_u_3
  · exact cayley_near_u_4
  · exact cayley_near_u_5
  · exact cayley_near_u_6

/-- Each constructed root of `f` lies within `ρ/10` of `ρ u_j`. -/
theorem physicalRoot_near (j : Fin 7) :
    ‖physicalRoot j - (ρ : ℂ) * u (j : ℕ)‖ < (ρ : ℝ) / 10 := by
  have h : physicalRoot j - (ρ : ℂ) * u (j : ℕ)
      = (ρ : ℂ) * (cayley (realRoot j) - u (j : ℕ)) := by
    unfold physicalRoot; ring
  rw [h, norm_mul, Complex.norm_ratCast, abs_of_pos rho_pos]
  nlinarith [rho_pos, cayley_near_u j, norm_nonneg (cayley (realRoot j) - u (j : ℕ))]

/-! ## The `shiftQuad` bridge

`shiftQuad p cc` is defined by division by the monic `X ^ 2`.  At a critical
point the constant and linear coefficients of `p.comp (X + C cc) - C (p.eval cc)`
both vanish, so the division is exact and the defining identity holds. -/

theorem shiftQuad_spec (p : Polynomial ℂ) (cc : ℂ)
    (hcc : (Polynomial.derivative p).eval cc = 0) (z : ℂ) :
    (shiftQuad p cc).eval z * z ^ 2 = p.eval (cc + z) - p.eval cc := by
  set g : Polynomial ℂ := p.comp (Polynomial.X + Polynomial.C cc) - Polynomial.C (p.eval cc)
    with hg
  have hgeval : ∀ y : ℂ, g.eval y = p.eval (cc + y) - p.eval cc := by
    intro y
    simp [hg, Polynomial.eval_comp, add_comm]
  have hc0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hgeval]
    simp
  have hderiv : Polynomial.derivative g
      = (Polynomial.derivative p).comp (Polynomial.X + Polynomial.C cc) := by
    simp [hg, Polynomial.derivative_comp]
  have hc1 : g.coeff 1 = 0 := by
    have h0 : (Polynomial.derivative g).coeff 0 = g.coeff 1 := by
      simp [Polynomial.coeff_derivative]
    have h1 : (Polynomial.derivative g).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hderiv]
      simp [Polynomial.eval_comp, hcc]
    rw [← h0, h1]
  have hdvd : (Polynomial.X ^ 2 : Polynomial ℂ) ∣ g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · exact hc0
    · exact hc1
  have hmonic : (Polynomial.X ^ 2 : Polynomial ℂ).Monic := Polynomial.monic_X_pow 2
  have hmod : g %ₘ (Polynomial.X ^ 2) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
  have hmul : (Polynomial.X ^ 2 : Polynomial ℂ) * (g /ₘ (Polynomial.X ^ 2)) = g := by
    have h := Polynomial.modByMonic_add_div g (Polynomial.X ^ 2 : Polynomial ℂ)
    rw [hmod, zero_add] at h
    exact h
  have : (shiftQuad p cc) = g /ₘ (Polynomial.X ^ 2) := rfl
  rw [this]
  have := congrArg (fun q : Polynomial ℂ => q.eval z) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [hgeval] at this
  linear_combination this

/-! ## Transport of the critical points from `Q` to `f`

`f'(ρεw) = ρ⁶ε⁶ Q'(w)` (paper (4.4)), so `w ↦ ρεw` is a bijection carrying the
zeros of `Q'` onto the zeros of `f'`, degree for degree. -/

theorem derivative_Q_eval (w : ℂ) :
    (Polynomial.derivative Q).eval w
      = 7 * w ^ 6 + 3 * a * w ^ 2 + 2 * b * w + c
        - 4 * (s : ℂ) ^ 2 * conj a * w ^ 3
        - 5 * (s : ℂ) ^ 6 * conj b * w ^ 4
        - 6 * (s : ℂ) ^ 10 * conj c * w ^ 5 := by
  simp only [Q, P, G, E, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, a, b, c]
  push_cast
  ring

/-- Paper (4.4), differentiated form. -/
theorem derivative_f_eval_rho_eps (w : ℂ) :
    (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * w)
      = (ρ : ℂ) ^ 6 * (ε : ℂ) ^ 6 * (Polynomial.derivative Q).eval w := by
  rw [derivative_Q_eval]
  simp only [f, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, a, b, c, ε]
  push_cast
  ring

theorem derivative_f_natDegree : (Polynomial.derivative f).natDegree = 6 := by
  have hd : (Polynomial.derivative f).degree = ((f.natDegree - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_derivative_eq f (by rw [s4_f_monic_degree'.2]; norm_num)
  rw [s4_f_monic_degree'.2] at hd
  have : (Polynomial.derivative f).degree = (6 : ℕ) := by simpa using hd
  exact Polynomial.natDegree_eq_of_degree_eq_some this

/-- Once a polynomial's zeros are known to be simple, every multiplicity is one.
This is the shape in which `rootMultiplicity zs (derivative f) = 1` will be
discharged, once the six critical points are localised. -/
theorem rootMultiplicity_eq_one_of_nodup {p : Polynomial ℂ} (hp : p ≠ 0)
    (hnd : p.roots.Nodup) {z : ℂ} (hz : p.IsRoot z) :
    Polynomial.rootMultiplicity z p = 1 := by
  have hmem : z ∈ p.roots := (Polynomial.mem_roots hp).mpr hz
  rw [← Polynomial.count_roots]
  exact Multiset.count_eq_one_of_mem hnd hmem

/-! ## A Newton contraction bridge for the critical-point localisation -/

/-- A Newton map on a nonempty complete set gives a unique zero.

For the S4 critical disks, use `p z = (Polynomial.derivative Q).eval z` and
`d = (Polynomial.derivative (Polynomial.derivative Q)).eval centre`.  Finite
Taylor inequalities provide `hmap` and `hlip`. -/
theorem exists_unique_zero_of_newton_contraction
    (p : ℂ → ℂ) (S : Set ℂ) (hcomplete : IsComplete S)
    (x₀ : ℂ) (hx₀ : x₀ ∈ S) (d : ℂ) (hd : d ≠ 0)
    (hmap : ∀ z ∈ S, z - p z / d ∈ S)
    (hlip : ∀ x ∈ S, ∀ y ∈ S,
      ‖(x - p x / d) - (y - p y / d)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃! z : ℂ, z ∈ S ∧ p z = 0 := by
  let step : ℂ → ℂ := fun z => z - p z / d
  have hmaps : Set.MapsTo step S S := hmap
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict step S S) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      have := hlip x.val x.property y.val y.property
      change dist (step x.val) (step y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
      simpa [step, dist_eq_norm] using this
  obtain ⟨z, hz, hfixed, _, _⟩ :=
    hc.exists_fixedPoint' hcomplete hmaps hx₀ (edist_ne_top _ _)
  have hzroot : p z = 0 := by
    have hf : z - p z / d = z := hfixed
    have hdiv : p z / d = 0 := by linear_combination -hf
    exact (div_eq_zero_iff.mp hdiv).resolve_right hd
  refine ⟨z, ⟨hz, hzroot⟩, ?_⟩
  intro w hw
  have hdist := hlip w hw.1 z hz
  simp only [hw.2, hzroot, zero_div, sub_zero] at hdist
  have hn : ‖w - z‖ = 0 := by nlinarith [norm_nonneg (w - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-! ## Exact arithmetic budgets for the critical package

These are the rational margin checks of `INSTANCE_CERTIFICATES.md`, restated as
exact rational inequalities. -/

/-! ## The lemniscate defect `H_s` in the scaled coordinate -/

/-- `K₀ = (ρ⁻¹⁴ - 1)/(2ε⁷)` (paper (4.5)), written without a reciprocal. -/
def K0 : ℝ := (1 - (ρ : ℝ) ^ 14) / (2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7)

/-- `H_s(w) = K₀ + Re Q_s(w) - (ε⁷/2)|Q_s(w)|²` (paper (4.6)). -/
def Hs (w : ℂ) : ℝ :=
  K0 + (Q.eval w).re - ((ε : ℝ) ^ 7 / 2) * Complex.normSq (Q.eval w)

theorem normSq_rho_pow : Complex.normSq ((ρ : ℂ) ^ 7) = (ρ : ℝ) ^ 14 := by
  rw [map_pow]
  simp only [Complex.normSq_apply, Complex.ratCast_re, Complex.ratCast_im]
  ring

/-- Paper (4.6): `1 - |f(ρεw)|² = 2 ρ¹⁴ ε⁷ H_s(w)`.  Exact identity; this is the
bridge that turns the rational sign certificates for `H_s` into membership of
`Ω(f)`. -/
theorem one_sub_normSq_f_rho_eps (w : ℂ) :
    1 - Complex.normSq (f.eval ((ρ : ℂ) * (ε : ℂ) * w))
      = 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs w := by
  have he : ((ε : ℂ)) ^ 7 = ((((ε : ℝ)) ^ 7 : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.normSq (-1 + ((((ε : ℝ)) ^ 7 : ℝ) : ℂ) * Q.eval w)
      = 1 - 2 * (ε : ℝ) ^ 7 * (Q.eval w).re
        + ((ε : ℝ) ^ 7) ^ 2 * Complex.normSq (Q.eval w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [f_eval_rho_eps, Complex.normSq_mul, normSq_rho_pow, he, h2]
  have hr : ((ρ : ℝ)) ≠ 0 := ne_of_gt rho_pos
  have hepsr : ((ε : ℝ)) ≠ 0 := ne_of_gt eps_pos
  unfold Hs K0
  field_simp
  ring

/-- The physical form of the defect identity, at `z = ρεw`. -/
theorem one_sub_sq_norm_f_rho_eps (w : ℂ) :
    1 - ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ ^ 2
      = 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs w := by
  rw [← Complex.normSq_eq_norm_sq]
  exact one_sub_normSq_f_rho_eps w

end S4Proofs

/-! ## Root-localisation conjuncts of `s4_instance_critical`

Public: S7 consumes these directly.  The witnesses are
`b₃ = S4Proofs.physicalRoot 3` and `b₆ = S4Proofs.physicalRoot 6`. -/

/-- Conjunct: every zero of `f` lies within `ρ/10` of some `ρ u_j`. -/
theorem s4_roots_near_seventh_roots :
    ∀ w, f.IsRoot w → ∃ j : Fin 7, ‖w - (ρ : ℂ) * u (j : ℕ)‖ < (ρ : ℝ) / 10 := by
  intro w hw
  obtain ⟨j, rfl⟩ := S4Proofs.exists_index_of_isRoot hw
  exact ⟨j, S4Proofs.physicalRoot_near j⟩

private theorem unique_near_aux (j : Fin 7) (k : ℕ)
    (hsep : (1 / 5 : ℝ) ≤ ‖u (j : ℕ) - u k‖)
    (hnear : ‖S4Proofs.physicalRoot j - (ρ : ℂ) * u k‖ < (ρ : ℝ) / 10) : False := by
  have h1 := S4Proofs.physicalRoot_near j
  have e : (ρ : ℂ) * (u (j : ℕ) - u k)
      = (S4Proofs.physicalRoot j - (ρ : ℂ) * u k)
        - (S4Proofs.physicalRoot j - (ρ : ℂ) * u (j : ℕ)) := by ring
  have hlt : ‖(ρ : ℂ) * (u (j : ℕ) - u k)‖ < (ρ : ℝ) / 5 := by
    rw [e]
    have htri := norm_sub_le (S4Proofs.physicalRoot j - (ρ : ℂ) * u k)
      (S4Proofs.physicalRoot j - (ρ : ℂ) * u (j : ℕ))
    linarith
  rw [norm_mul, Complex.norm_ratCast, abs_of_pos S4Proofs.rho_pos] at hlt
  nlinarith [S4Proofs.rho_pos, hsep, hlt]

/-- Conjunct: the disk of radius `ρ/10` about `ρ e^{6πi/7}` holds exactly one
zero of `f`, namely `b₃`. -/
theorem s4_root_unique_near_u3 :
    ∀ w, f.IsRoot w →
      ‖w - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
      w = S4Proofs.physicalRoot 3 := by
  intro w hw hnear
  rw [exp_six_pi_div_seven] at hnear
  obtain ⟨j, rfl⟩ := S4Proofs.exists_index_of_isRoot hw
  have hj : (j : ℕ) = 3 := by
    by_contra hne
    exact unique_near_aux j 3 (u_sep_three (j : ℕ) j.isLt hne) hnear
  have hje : j = 3 := by
    apply Fin.ext
    simpa using hj
  rw [hje]

/-- Conjunct: the disk of radius `ρ/10` about `ρ e^{-2πi/7}` holds exactly one
zero of `f`, namely `b₆`. -/
theorem s4_root_unique_near_u6 :
    ∀ w, f.IsRoot w →
      ‖w - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
      w = S4Proofs.physicalRoot 6 := by
  intro w hw hnear
  rw [exp_neg_two_pi_div_seven] at hnear
  obtain ⟨j, rfl⟩ := S4Proofs.exists_index_of_isRoot hw
  have hj : (j : ℕ) = 6 := by
    by_contra hne
    exact unique_near_aux j 6 (u_sep_six (j : ℕ) j.isLt hne) hnear
  have hje : j = 6 := by
    apply Fin.ext
    simpa using hj
  rw [hje]

/-- Conjunct: `b₃` is a zero of `f`, localised at `ρ e^{6πi/7}`. -/
theorem s4_b3_isRoot : f.IsRoot (S4Proofs.physicalRoot 3) :=
  S4Proofs.physicalRoot_isRoot 3

/-- Conjunct: `b₆` is a zero of `f`, localised at `ρ e^{-2πi/7}`. -/
theorem s4_b6_isRoot : f.IsRoot (S4Proofs.physicalRoot 6) :=
  S4Proofs.physicalRoot_isRoot 6

theorem s4_b3_ne_b6 : S4Proofs.physicalRoot 3 ≠ S4Proofs.physicalRoot 6 := by
  intro h
  have := S4Proofs.physicalRoot_injective h
  exact absurd this (by decide)

theorem s4_b3_near :
    ‖S4Proofs.physicalRoot 3 - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖
      < (ρ : ℝ) / 10 := by
  rw [exp_six_pi_div_seven]
  exact S4Proofs.physicalRoot_near 3

theorem s4_b6_near :
    ‖S4Proofs.physicalRoot 6 - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖
      < (ρ : ℝ) / 10 := by
  rw [exp_neg_two_pi_div_seven]
  exact S4Proofs.physicalRoot_near 6

/-! ## The S4 obligations at their interface names -/

/-- `f` is monic of degree seven.  Owner: slice S4. -/
theorem s4_f_monic_degree : f.Monic ∧ f.natDegree = 7 :=
  S4Proofs.s4_f_monic_degree'

/-- Every zero of `f` has modulus exactly `ρ`.  Owner: slice S4. -/
theorem s4_roots_on_circle : ∀ z, f.IsRoot z → ‖z‖ = (ρ : ℝ) :=
  S4Proofs.s4_roots_on_circle'

/-- The seven zeros of `f` are simple.  Owner: slice S4. -/
theorem s4_roots_nodup : f.roots.Nodup :=
  S4Proofs.s4_roots_nodup'

end Counterexample
namespace Counterexample.S4Proofs

/-! ### The constants as rational-cast Gaussian rationals

Every constant is kept in the shape `((x : ℚ) : ℂ) + ((y : ℚ) : ℂ) * I`, so that
`re` and `im` are read off by `Complex.ratCast_re` / `Complex.ratCast_im`.  No
complex division ever appears, hence no `starRingEnd` residue for `ring` to
choke on. -/

theorem s_rat : (s : ℚ) = 1 / 1000000 := by norm_num [s]

theorem a_Q : a = ((-329507 / 1600 : ℚ) : ℂ) + ((-1 / 1000000 : ℚ) : ℂ) * Complex.I := by
  unfold a; rw [A_value, s_rat] <;> push_cast <;> ring

theorem b_Q : b = ((9 / 5000000 : ℚ) : ℂ) + ((551827 / 800 : ℚ) : ℂ) * Complex.I := by
  unfold b; rw [B_value, s_rat] <;> push_cast <;> ring

theorem c_Q : c = ((23013813 / 32000 : ℚ) : ℂ) + ((-81 / 12500000 : ℚ) : ℂ) * Complex.I := by
  unfold c; rw [Cconst_value, s_rat] <;> push_cast <;> ring

theorem conj_a_Q :
    conj a = ((-329507 / 1600 : ℚ) : ℂ) + ((1 / 1000000 : ℚ) : ℂ) * Complex.I := by
  rw [conj_a, A_value, s_rat] <;> push_cast <;> ring

theorem conj_b_Q :
    conj b = ((9 / 5000000 : ℚ) : ℂ) + ((-551827 / 800 : ℚ) : ℂ) * Complex.I := by
  rw [conj_b, B_value, s_rat] <;> push_cast <;> ring

theorem conj_c_Q :
    conj c = ((23013813 / 32000 : ℚ) : ℂ) + ((81 / 12500000 : ℚ) : ℂ) * Complex.I := by
  rw [conj_c, Cconst_value, s_rat] <;> push_cast <;> ring

/-! ### Taylor coefficients of `Q'` at an arbitrary point

`Q'(w) = qp₀ + qp₁w + … + qp₆w⁶`; `qpTj v` is the `j`-th Taylor coefficient of
`Q'` at `v`.  The expansion lemma is the binomial theorem, so `ring` proves it
with `a`, `b`, `c`, their conjugates, `v` and `t` all atoms: no numeral and no
`I² = -1` is involved. -/

def qp0 : ℂ := c
def qp1 : ℂ := 2 * b
def qp2 : ℂ := 3 * a
def qp3 : ℂ := -4 * (s : ℂ) ^ 2 * conj a
def qp4 : ℂ := -5 * (s : ℂ) ^ 6 * conj b
def qp5 : ℂ := -6 * (s : ℂ) ^ 10 * conj c
def qp6 : ℂ := 7

theorem derivative_Q_eval' (w : ℂ) :
    (Polynomial.derivative Q).eval w
      = qp0 + qp1 * w + qp2 * w ^ 2 + qp3 * w ^ 3 + qp4 * w ^ 4 + qp5 * w ^ 5
        + qp6 * w ^ 6 := by
  rw [derivative_Q_eval]
  unfold qp0 qp1 qp2 qp3 qp4 qp5 qp6
  ring

def qpT0 (v : ℂ) : ℂ :=
  qp0 + qp1 * v + qp2 * v ^ 2 + qp3 * v ^ 3 + qp4 * v ^ 4 + qp5 * v ^ 5 + qp6 * v ^ 6
def qpT1 (v : ℂ) : ℂ :=
  qp1 + 2 * qp2 * v + 3 * qp3 * v ^ 2 + 4 * qp4 * v ^ 3 + 5 * qp5 * v ^ 4 + 6 * qp6 * v ^ 5
def qpT2 (v : ℂ) : ℂ :=
  qp2 + 3 * qp3 * v + 6 * qp4 * v ^ 2 + 10 * qp5 * v ^ 3 + 15 * qp6 * v ^ 4
def qpT3 (v : ℂ) : ℂ := qp3 + 4 * qp4 * v + 10 * qp5 * v ^ 2 + 20 * qp6 * v ^ 3
def qpT4 (v : ℂ) : ℂ := qp4 + 5 * qp5 * v + 15 * qp6 * v ^ 2
def qpT5 (v : ℂ) : ℂ := qp5 + 6 * qp6 * v
def qpT6 : ℂ := qp6

theorem Qp_taylor (v t : ℂ) :
    (Polynomial.derivative Q).eval (v + t)
      = qpT0 v + qpT1 v * t + qpT2 v * t ^ 2 + qpT3 v * t ^ 3 + qpT4 v * t ^ 4
        + qpT5 v * t ^ 5 + qpT6 * t ^ 6 := by
  rw [derivative_Q_eval']
  unfold qpT0 qpT1 qpT2 qpT3 qpT4 qpT5 qpT6
  ring

/-! ### Norm bounds through `normSq`; `Real.sqrt` never appears -/

theorem norm_le_of_normSq_le {z : ℂ} {n : ℝ} (hn : 0 ≤ n)
    (h : Complex.normSq z ≤ n ^ 2) : ‖z‖ ≤ n := by
  have h2 : ‖z‖ ^ 2 ≤ n ^ 2 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z, hn, h2]

theorem le_norm_of_le_normSq {z : ℂ} {m : ℝ} (hm : 0 ≤ m)
    (h : m ^ 2 ≤ Complex.normSq z) : m ≤ ‖z‖ := by
  have h2 : m ^ 2 ≤ ‖z‖ ^ 2 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z, hm, h2]

/-! ### The abstract disk localisation

A degree-six Taylor datum on a closed disk, with a residual bound and a
contraction bound, pins exactly one zero inside the disk.  This is the only
analytic step; every instance of it below supplies nothing but exact rational
inequalities. -/

theorem norm_pow_sub_pow_le (n : ℕ) {x y : ℂ} {rr : ℝ} (hx : ‖x‖ ≤ rr) (hy : ‖y‖ ≤ rr) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1) * rr ^ n * ‖x - y‖ := by
  have hr0 : (0 : ℝ) ≤ rr := le_trans (norm_nonneg x) hx
  induction n with
  | zero => simp
  | succ m ih =>
    have hfac : x ^ (m + 2) - y ^ (m + 2)
        = x * (x ^ (m + 1) - y ^ (m + 1)) + y ^ (m + 1) * (x - y) := by ring
    have hy' : ‖y ^ (m + 1)‖ ≤ rr ^ (m + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg y) hy _
    calc ‖x ^ (m + 2) - y ^ (m + 2)‖
        ≤ ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ + ‖y ^ (m + 1) * (x - y)‖ := by
          rw [hfac]; exact norm_add_le _ _
      _ = ‖x‖ * ‖x ^ (m + 1) - y ^ (m + 1)‖ + ‖y ^ (m + 1)‖ * ‖x - y‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ rr * ((m + 1) * rr ^ m * ‖x - y‖) + rr ^ (m + 1) * ‖x - y‖ := by
          have h1 : ‖x‖ * ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤ rr * ((m + 1) * rr ^ m * ‖x - y‖) := by
            apply mul_le_mul hx ih (norm_nonneg _) hr0
          have h2 : ‖y ^ (m + 1)‖ * ‖x - y‖ ≤ rr ^ (m + 1) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hy' (norm_nonneg _)
          linarith
      _ = (↑(m + 1) + 1) * rr ^ (m + 1) * ‖x - y‖ := by push_cast; ring

theorem newton_disk
    (p : ℂ → ℂ) {v d0 d1 d2 d3 d4 d5 d6 : ℂ} {rr n0 n2 n3 n4 n5 n6 m1 : ℝ}
    (hr : 0 < rr)
    (hexp : ∀ t : ℂ, p (v + t)
      = d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3 + d4 * t ^ 4 + d5 * t ^ 5 + d6 * t ^ 6)
    (hn0 : ‖d0‖ ≤ n0) (hn2 : ‖d2‖ ≤ n2) (hn3 : ‖d3‖ ≤ n3) (hn4 : ‖d4‖ ≤ n4)
    (hn5 : ‖d5‖ ≤ n5) (hn6 : ‖d6‖ ≤ n6)
    (hm1 : m1 ≤ ‖d1‖) (hm1pos : 0 < m1)
    (hmapb : n0 + n2 * rr ^ 2 + n3 * rr ^ 3 + n4 * rr ^ 4 + n5 * rr ^ 5 + n6 * rr ^ 6
      ≤ m1 * rr)
    (hlipb : 2 * n2 * rr + 3 * n3 * rr ^ 2 + 4 * n4 * rr ^ 3 + 5 * n5 * rr ^ 4
      + 6 * n6 * rr ^ 5 ≤ m1 / 2) :
    ∃! z : ℂ, z ∈ Metric.closedBall v rr ∧ p z = 0 := by
  have hd1 : d1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hm1
    linarith
  have hd1n : 0 < ‖d1‖ := lt_of_lt_of_le hm1pos hm1
  refine exists_unique_zero_of_newton_contraction p (Metric.closedBall v rr)
    (Metric.isClosed_closedBall.isComplete) v (Metric.mem_closedBall_self hr.le) d1 hd1
    ?_ ?_
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hzv : z = v + (z - v) := by ring
    have hpz := hexp (z - v)
    rw [← hzv] at hpz
    have hrew : z - p z / d1 - v
        = -((d0 + d2 * (z - v) ^ 2 + d3 * (z - v) ^ 3 + d4 * (z - v) ^ 4
            + d5 * (z - v) ^ 5 + d6 * (z - v) ^ 6) / d1) := by
      rw [hpz]; field_simp; ring
    rw [hrew, norm_neg, norm_div, div_le_iff₀ hd1n]
    have hb : ∀ (dd : ℂ) (nn : ℝ) (k : ℕ), ‖dd‖ ≤ nn → ‖dd * (z - v) ^ k‖ ≤ nn * rr ^ k := by
      intro dd nn k hdd
      rw [norm_mul, norm_pow]
      exact mul_le_mul hdd (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity)
        (le_trans (norm_nonneg _) hdd)
    have t2 := hb d2 n2 2 hn2
    have t3 := hb d3 n3 3 hn3
    have t4 := hb d4 n4 4 hn4
    have t5 := hb d5 n5 5 hn5
    have t6 := hb d6 n6 6 hn6
    have htri : ‖d0 + d2 * (z - v) ^ 2 + d3 * (z - v) ^ 3 + d4 * (z - v) ^ 4
        + d5 * (z - v) ^ 5 + d6 * (z - v) ^ 6‖
        ≤ ‖d0‖ + ‖d2 * (z - v) ^ 2‖ + ‖d3 * (z - v) ^ 3‖ + ‖d4 * (z - v) ^ 4‖
          + ‖d5 * (z - v) ^ 5‖ + ‖d6 * (z - v) ^ 6‖ := by
      refine le_trans (norm_add_le _ _) ?_
      gcongr
      refine le_trans (norm_add_le _ _) ?_
      gcongr
      refine le_trans (norm_add_le _ _) ?_
      gcongr
      refine le_trans (norm_add_le _ _) ?_
      gcongr
      exact norm_add_le _ _
    nlinarith [htri, hn0, t2, t3, t4, t5, t6, hmapb, hm1, hr]
  · intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    have hpx := hexp (x - v)
    have hpy := hexp (y - v)
    rw [show v + (x - v) = x by ring] at hpx
    rw [show v + (y - v) = y by ring] at hpy
    have hrew : x - p x / d1 - (y - p y / d1)
        = -((d2 * ((x - v) ^ 2 - (y - v) ^ 2) + d3 * ((x - v) ^ 3 - (y - v) ^ 3)
            + d4 * ((x - v) ^ 4 - (y - v) ^ 4) + d5 * ((x - v) ^ 5 - (y - v) ^ 5)
            + d6 * ((x - v) ^ 6 - (y - v) ^ 6)) / d1) := by
      rw [hpx, hpy]; field_simp; ring
    have hxy : (x - v) - (y - v) = x - y := by ring
    have hb : ∀ (dd : ℂ) (nn : ℝ) (k : ℕ), ‖dd‖ ≤ nn →
        ‖dd * ((x - v) ^ (k + 1) - (y - v) ^ (k + 1))‖
          ≤ nn * ((k + 1) * rr ^ k) * ‖x - y‖ := by
      intro dd nn k hdd
      rw [norm_mul]
      have h1 := norm_pow_sub_pow_le k hx hy
      rw [hxy] at h1
      have hnn : 0 ≤ nn := le_trans (norm_nonneg _) hdd
      calc ‖dd‖ * ‖(x - v) ^ (k + 1) - (y - v) ^ (k + 1)‖
          ≤ nn * ((k + 1) * rr ^ k * ‖x - y‖) :=
            mul_le_mul hdd h1 (norm_nonneg _) hnn
        _ = nn * ((k + 1) * rr ^ k) * ‖x - y‖ := by ring
    have t2 := hb d2 n2 1 hn2
    have t3 := hb d3 n3 2 hn3
    have t4 := hb d4 n4 3 hn4
    have t5 := hb d5 n5 4 hn5
    have t6 := hb d6 n6 5 hn6
    norm_num at t2 t3 t4 t5 t6
    rw [hrew, norm_neg, norm_div, div_le_iff₀ hd1n]
    have htri : ‖d2 * ((x - v) ^ 2 - (y - v) ^ 2) + d3 * ((x - v) ^ 3 - (y - v) ^ 3)
        + d4 * ((x - v) ^ 4 - (y - v) ^ 4) + d5 * ((x - v) ^ 5 - (y - v) ^ 5)
        + d6 * ((x - v) ^ 6 - (y - v) ^ 6)‖
        ≤ ‖d2 * ((x - v) ^ 2 - (y - v) ^ 2)‖ + ‖d3 * ((x - v) ^ 3 - (y - v) ^ 3)‖
          + ‖d4 * ((x - v) ^ 4 - (y - v) ^ 4)‖ + ‖d5 * ((x - v) ^ 5 - (y - v) ^ 5)‖
          + ‖d6 * ((x - v) ^ 6 - (y - v) ^ 6)‖ := by
      exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _)
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    simp only [norm_mul] at htri
    have hstep := le_trans htri
      (add_le_add (add_le_add (add_le_add (add_le_add t2 t3) t4) t5) t6)
    have p1 := mul_le_mul_of_nonneg_right hlipb (norm_nonneg (x - y))
    have p2 := mul_le_mul_of_nonneg_right hm1 (norm_nonneg (x - y))
    nlinarith [hstep, p1, p2, norm_nonneg (x - y)]

/-! ### `qp₀ … qp₆` as explicit Gaussian-rational numerals -/

theorem qp0_Q : qp0 = (((23013813 / 32000 : ℚ) : ℂ) + (((-81 / 12500000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp0
  rw [c_Q] <;> push_cast <;> ring

theorem qp1_Q : qp1 = (((9 / 2500000 : ℚ) : ℂ) + (((551827 / 400 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp1
  rw [b_Q] <;> push_cast <;> ring

theorem qp2_Q : qp2 = (((-988521 / 1600 : ℚ) : ℂ) + (((-3 / 1000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp2
  rw [a_Q] <;> push_cast <;> ring

theorem qp3_Q : qp3 = (((329507 / 400000000000000 : ℚ) : ℂ) + (((-1 / 250000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp3
  rw [conj_a_Q, s_rat] <;> push_cast <;> ring

theorem qp4_Q : qp4 = (((-9 / 1000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((551827 / 160000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp4
  rw [conj_b_Q, s_rat] <;> push_cast <;> ring

theorem qp5_Q : qp5 = (((-69041439 / 16000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-243 / 6250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp5
  rw [conj_c_Q, s_rat] <;> push_cast <;> ring

theorem qp6_Q : qp6 = (((7 : ℚ) : ℂ) + (((0 : ℚ) : ℂ)) * Complex.I) := by
  unfold qp6
  push_cast <;> ring

/-! ### Taylor coefficients of `Q` itself, for the `H_s` sign certificates -/

def qq0 : ℂ := 0
def qq1 : ℂ := c
def qq2 : ℂ := b
def qq3 : ℂ := a
def qq4 : ℂ := -(s : ℂ) ^ 2 * conj a
def qq5 : ℂ := -(s : ℂ) ^ 6 * conj b
def qq6 : ℂ := -(s : ℂ) ^ 10 * conj c
def qq7 : ℂ := 1

theorem Q_eval'' (w : ℂ) :
    Q.eval w = qq0 + qq1 * w + qq2 * w ^ 2 + qq3 * w ^ 3 + qq4 * w ^ 4 + qq5 * w ^ 5
      + qq6 * w ^ 6 + qq7 * w ^ 7 := by
  rw [Q_eval_expanded]
  unfold qq0 qq1 qq2 qq3 qq4 qq5 qq6 qq7
  ring

def qT0 (v : ℂ) : ℂ :=
  qq0 + qq1 * v + qq2 * v ^ 2 + qq3 * v ^ 3 + qq4 * v ^ 4 + qq5 * v ^ 5 + qq6 * v ^ 6
    + qq7 * v ^ 7
def qT1 (v : ℂ) : ℂ :=
  qq1 + 2 * qq2 * v + 3 * qq3 * v ^ 2 + 4 * qq4 * v ^ 3 + 5 * qq5 * v ^ 4 + 6 * qq6 * v ^ 5
    + 7 * qq7 * v ^ 6
def qT2 (v : ℂ) : ℂ :=
  qq2 + 3 * qq3 * v + 6 * qq4 * v ^ 2 + 10 * qq5 * v ^ 3 + 15 * qq6 * v ^ 4 + 21 * qq7 * v ^ 5
def qT3 (v : ℂ) : ℂ :=
  qq3 + 4 * qq4 * v + 10 * qq5 * v ^ 2 + 20 * qq6 * v ^ 3 + 35 * qq7 * v ^ 4
def qT4 (v : ℂ) : ℂ := qq4 + 5 * qq5 * v + 15 * qq6 * v ^ 2 + 35 * qq7 * v ^ 3
def qT5 (v : ℂ) : ℂ := qq5 + 6 * qq6 * v + 21 * qq7 * v ^ 2
def qT6 (v : ℂ) : ℂ := qq6 + 7 * qq7 * v
def qT7 : ℂ := qq7

theorem Q_taylor (v t : ℂ) :
    Q.eval (v + t) = qT0 v + qT1 v * t + qT2 v * t ^ 2 + qT3 v * t ^ 3 + qT4 v * t ^ 4
      + qT5 v * t ^ 5 + qT6 v * t ^ 6 + qT7 * t ^ 7 := by
  rw [Q_eval'']
  unfold qT0 qT1 qT2 qT3 qT4 qT5 qT6 qT7
  ring

theorem qT7_bound : ‖qT7‖ ≤ (1 : ℝ) := by
  unfold qT7 qq7
  simp

/-- The excursion of `Q` over a closed disk, from its Taylor data. -/
theorem Q_var_on_disk {v : ℂ} {rr g1 g2 g3 g4 g5 g6 g7 : ℝ} (hr : 0 ≤ rr)
    (h1 : ‖qT1 v‖ ≤ g1) (h2 : ‖qT2 v‖ ≤ g2) (h3 : ‖qT3 v‖ ≤ g3) (h4 : ‖qT4 v‖ ≤ g4)
    (h5 : ‖qT5 v‖ ≤ g5) (h6 : ‖qT6 v‖ ≤ g6) (h7 : ‖qT7‖ ≤ g7) :
    ∀ w : ℂ, ‖w - v‖ ≤ rr →
      ‖Q.eval w - qT0 v‖
        ≤ g1 * rr + g2 * rr ^ 2 + g3 * rr ^ 3 + g4 * rr ^ 4 + g5 * rr ^ 5 + g6 * rr ^ 6
          + g7 * rr ^ 7 := by
  intro w hw
  have hq := Q_taylor v (w - v)
  rw [show v + (w - v) = w by ring] at hq
  have hrew : Q.eval w - qT0 v
      = qT1 v * (w - v) + qT2 v * (w - v) ^ 2 + qT3 v * (w - v) ^ 3 + qT4 v * (w - v) ^ 4
        + qT5 v * (w - v) ^ 5 + qT6 v * (w - v) ^ 6 + qT7 * (w - v) ^ 7 := by
    rw [hq]; ring
  have hb : ∀ (dd : ℂ) (nn : ℝ) (k : ℕ), ‖dd‖ ≤ nn → ‖dd * (w - v) ^ k‖ ≤ nn * rr ^ k := by
    intro dd nn k hdd
    rw [norm_mul, norm_pow]
    exact mul_le_mul hdd (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity)
      (le_trans (norm_nonneg _) hdd)
  have t1 := hb (qT1 v) g1 1 h1
  have t2 := hb (qT2 v) g2 2 h2
  have t3 := hb (qT3 v) g3 3 h3
  have t4 := hb (qT4 v) g4 4 h4
  have t5 := hb (qT5 v) g5 5 h5
  have t6 := hb (qT6 v) g6 6 h6
  have t7 := hb qT7 g7 7 h7
  rw [hrew]
  set X1 := qT1 v * (w - v)
  set X2 := qT2 v * (w - v) ^ 2
  set X3 := qT3 v * (w - v) ^ 3
  set X4 := qT4 v * (w - v) ^ 4
  set X5 := qT5 v * (w - v) ^ 5
  set X6 := qT6 v * (w - v) ^ 6
  set X7 := qT7 * (w - v) ^ 7
  have H2 : ‖X1 + X2‖ ≤ ‖X1‖ + ‖X2‖ := norm_add_le _ _
  have H3 : ‖X1 + X2 + X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ :=
    le_trans (norm_add_le _ _) (add_le_add H2 le_rfl)
  have H4 : ‖X1 + X2 + X3 + X4‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ + ‖X4‖ :=
    le_trans (norm_add_le _ _) (add_le_add H3 le_rfl)
  have H5 : ‖X1 + X2 + X3 + X4 + X5‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ + ‖X4‖ + ‖X5‖ :=
    le_trans (norm_add_le _ _) (add_le_add H4 le_rfl)
  have H6 : ‖X1 + X2 + X3 + X4 + X5 + X6‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ + ‖X4‖ + ‖X5‖ + ‖X6‖ :=
    le_trans (norm_add_le _ _) (add_le_add H5 le_rfl)
  have H7 : ‖X1 + X2 + X3 + X4 + X5 + X6 + X7‖
      ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ + ‖X4‖ + ‖X5‖ + ‖X6‖ + ‖X7‖ :=
    le_trans (norm_add_le _ _) (add_le_add H6 le_rfl)
  simp only [pow_one] at t1
  linarith [H7, t1, t2, t3, t4, t5, t6, t7]

/-! ### `K₀` is between `0` and `10⁻¹¹` -/

theorem rho_pow14_le_one : (ρ : ℝ) ^ 14 ≤ 1 :=
  pow_le_one₀ rho_pos.le rho_lt_one.le

theorem rho_pow14_ge : (9 : ℝ) / 10 ≤ (ρ : ℝ) ^ 14 := by
  have hb : (1 : ℝ) + 14 * (-(1 / 10 ^ 96)) ≤ (1 + -(1 / 10 ^ 96)) ^ 14 := by
    apply one_add_mul_le_pow
    norm_num
  have he : (1 : ℝ) + -(1 / 10 ^ 96) = (ρ : ℝ) := by
    unfold ρ s; push_cast; ring
  rw [he] at hb
  nlinarith [hb]

theorem eps_pow7_pos : (0 : ℝ) < (ε : ℝ) ^ 7 := pow_pos eps_pos 7

theorem K0_denom_pos : (0 : ℝ) < 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 := by
  have h1 : (0 : ℝ) < (ρ : ℝ) ^ 14 := pow_pos rho_pos 14
  nlinarith [h1, eps_pow7_pos]

theorem K0_nonneg : 0 ≤ K0 := by
  unfold K0
  exact div_nonneg (by linarith [rho_pow14_le_one]) K0_denom_pos.le

theorem K0_le : K0 ≤ 1 / 10 ^ 11 := by
  unfold K0
  have h1 : (1 : ℝ) - (ρ : ℝ) ^ 14 ≤ 14 / 10 ^ 96 := by
    have hb : (1 : ℝ) + 14 * (-(1 / 10 ^ 96)) ≤ (1 + -(1 / 10 ^ 96)) ^ 14 := by
      apply one_add_mul_le_pow; norm_num
    have he : (1 : ℝ) + -(1 / 10 ^ 96) = (ρ : ℝ) := by unfold ρ s; push_cast; ring
    rw [he] at hb
    linarith
  have h2 : (9 : ℝ) / 10 ≤ (ρ : ℝ) ^ 14 := rho_pow14_ge
  have he7 : ((ε : ℝ)) ^ 7 = 1 / 10 ^ 84 := by unfold ε s; push_cast; norm_num
  rw [div_le_iff₀ K0_denom_pos, he7]
  nlinarith [h1, h2]

/-- The negative-sign certificate on a whole critical disk. -/
theorem Hs_neg_on_disk {v : ℂ} {rr var reHi : ℝ}
    (hvar : ∀ w : ℂ, ‖w - v‖ ≤ rr → ‖Q.eval w - qT0 v‖ ≤ var)
    (hre : (qT0 v).re ≤ reHi)
    (hneg : reHi + var + 1 / 10 ^ 11 < 0) :
    ∀ w : ℂ, ‖w - v‖ ≤ rr → Hs w < 0 := by
  intro w hw
  have hv := hvar w hw
  have hrele : (Q.eval w).re - (qT0 v).re ≤ var := by
    have := Complex.abs_re_le_norm (Q.eval w - qT0 v)
    simp only [Complex.sub_re] at this
    calc (Q.eval w).re - (qT0 v).re ≤ |(Q.eval w).re - (qT0 v).re| := le_abs_self _
      _ ≤ ‖Q.eval w - qT0 v‖ := this
      _ ≤ var := hv
  have hquad : 0 ≤ ((ε : ℝ) ^ 7 / 2) * Complex.normSq (Q.eval w) :=
    mul_nonneg (by linarith [eps_pow7_pos]) (Complex.normSq_nonneg _)
  unfold Hs
  linarith [K0_le, hrele, hre, hneg, hquad]

/-- The positive-sign certificate on the interior critical disk. -/
theorem Hs_pos_on_disk {v : ℂ} {rr var reLo absHi : ℝ} (habs : 0 ≤ absHi)
    (hvar : ∀ w : ℂ, ‖w - v‖ ≤ rr → ‖Q.eval w - qT0 v‖ ≤ var)
    (hre : reLo ≤ (qT0 v).re)
    (hnorm : ∀ w : ℂ, ‖w - v‖ ≤ rr → ‖Q.eval w‖ ≤ absHi)
    (hpos : 0 < reLo - var - absHi ^ 2 / 10 ^ 80) :
    ∀ w : ℂ, ‖w - v‖ ≤ rr → 0 < Hs w := by
  intro w hw
  have hv := hvar w hw
  have hn := hnorm w hw
  have hrege : (qT0 v).re - (Q.eval w).re ≤ var := by
    have := Complex.abs_re_le_norm (qT0 v - Q.eval w)
    simp only [Complex.sub_re] at this
    calc (qT0 v).re - (Q.eval w).re ≤ |(qT0 v).re - (Q.eval w).re| := le_abs_self _
      _ ≤ ‖qT0 v - Q.eval w‖ := this
      _ = ‖Q.eval w - qT0 v‖ := by rw [← norm_neg]; ring_nf
      _ ≤ var := hv
  have hns : Complex.normSq (Q.eval w) ≤ absHi ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have he7 : ((ε : ℝ)) ^ 7 = 1 / 10 ^ 84 := by unfold ε s; push_cast; norm_num
  have hquad : ((ε : ℝ) ^ 7 / 2) * Complex.normSq (Q.eval w) ≤ absHi ^ 2 / 10 ^ 80 := by
    rw [he7]
    nlinarith [hns, Complex.normSq_nonneg (Q.eval w)]
  unfold Hs
  linarith [K0_nonneg, hrege, hre, hpos, hquad]

/-! ### `qq₀ … qq₇` as explicit Gaussian-rational numerals -/

theorem qq0_Q : qq0 = (((0 : ℚ) : ℂ) + (((0 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq0
  push_cast <;> ring

theorem qq1_Q : qq1 = (((23013813 / 32000 : ℚ) : ℂ) + (((-81 / 12500000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq1
  rw [c_Q] <;> push_cast <;> ring

theorem qq2_Q : qq2 = (((9 / 5000000 : ℚ) : ℂ) + (((551827 / 800 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq2
  rw [b_Q] <;> push_cast <;> ring

theorem qq3_Q : qq3 = (((-329507 / 1600 : ℚ) : ℂ) + (((-1 / 1000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq3
  rw [a_Q] <;> push_cast <;> ring

theorem qq4_Q : qq4 = (((329507 / 1600000000000000 : ℚ) : ℂ) + (((-1 / 1000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq4
  rw [conj_a_Q, s_rat] <;> push_cast <;> ring

theorem qq5_Q : qq5 = (((-9 / 5000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((551827 / 800000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq5
  rw [conj_b_Q, s_rat] <;> push_cast <;> ring

theorem qq6_Q : qq6 = (((-23013813 / 32000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-81 / 12500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq6
  rw [conj_c_Q, s_rat] <;> push_cast <;> ring

theorem qq7_Q : qq7 = (((1 : ℚ) : ℂ) + (((0 : ℚ) : ℂ)) * Complex.I) := by
  unfold qq7
  push_cast <;> ring

theorem qpT6_bound : ‖qpT6‖ ≤ (7 : ℝ) := by
  unfold qpT6
  rw [qp6_Q]
  apply norm_le_of_normSq_le (by norm_num)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im]
  push_cast
  norm_num

/-! ### Centre 0: the critical point near `+3.18983-0.50000 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 9.525e-11 against the radius,
contraction ≤ 2.057e-06 against `1/2`. -/

def vc0 : ℂ := (((15949137893 / 5000000000 : ℚ) : ℂ) + (((-4999999979 / 10000000000 : ℚ) : ℂ)) * Complex.I)

theorem vc0_p2 : vc0 ^ 2 = (((198499999665942783471 / 20000000000000000000 : ℚ) : ℂ) + (((-79745689130068104247 / 25000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 2 = vc0 ^ 1 * vc0 := by ring
  rw [hs]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc0_p3 : vc0 ^ 3 = (((15032062444211514848128961211389 / 500000000000000000000000000000 : ℚ) : ℂ) + (((-15137499909268208878783023188113 / 1000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 3 = vc0 ^ 2 * vc0 := by ring
  rw [hs, vc0_p2]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc0_p4 : vc0 ^ 4 = (((883306247727210733585620292143044419203881 / 10000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-15829519265678895752052017655043376501337 / 250000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 4 = vc0 ^ 3 * vc0 := by ring
  rw [hs, vc0_p3]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc0_p5 : vc0 ^ 5 = (((12505021226830210354606678811685869687691313480324273 / 50000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-24613906063943647314412641438549781458306649145753779 / 100000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 5 = vc0 ^ 4 * vc0 := by ring
  rw [hs, vc0_p4]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc0_p6 : vc0 ^ 6 = (((134941540360720403149205355799054764942496515791919405357747303 / 200000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-227547843885365856204262660608742721908300340732250729305018957 / 250000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 6 = vc0 ^ 5 * vc0 := by ring
  rw [hs, vc0_p5]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc0_p7 : vc0 ^ 7 = (((8485527744238124234368877719557862752117086643012980473670714717790059089 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-32407074009909443743700849551828982709266736460616262767276652229812833993 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc0 ^ 7 = vc0 ^ 6 * vc0 := by ring
  rw [hs, vc0_p6]
  unfold vc0
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc0_bound : ‖qpT0 vc0‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc0_p6, vc0_p5, vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc0_bound : ‖qpT2 vc0‖ ≤ (2728815463 / 250000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc0_bound : ‖qpT3 vc0‖ ≤ (4712399811 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc0_p3, vc0_p2]
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc0_bound : ‖qpT4 vc0‖ ≤ (547312499 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc0_p2]
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc0_bound : ‖qpT5 vc0‖ ≤ (33902157 / 250000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc0_lower : (5306414501 / 500000 : ℝ) ≤ ‖qpT1 vc0‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc0_p5, vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc0`. -/
theorem crit_loc_0 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc0 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc0 t)
    qpT0_vc0_bound qpT2_vc0_bound qpT3_vc0_bound qpT4_vc0_bound qpT5_vc0_bound
    qpT6_bound qpT1_vc0_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc0_bound : ‖qT1 vc0‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc0_p6, vc0_p5, vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc0_bound : ‖qT2 vc0‖ ≤ (2653207251 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc0_p5, vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc0_bound : ‖qT3 vc0‖ ≤ (1819210309 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc0_bound : ‖qT4 vc0‖ ≤ (1178099953 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc0_p3, vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc0_bound : ‖qT5 vc0‖ ≤ (8757 / 40 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc0_bound : ‖qT6 vc0‖ ≤ (11300719 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc0_re_hi : (qT0 vc0).re ≤ (-24715449 / 50000000000000 : ℝ) := by
  unfold qT0
  rw [vc0_p7, vc0_p6, vc0_p5, vc0_p4, vc0_p3, vc0_p2]
  unfold vc0
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc0 : ∀ w : ℂ, ‖w - vc0‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc0‖ ≤ (5307418140421796100171925022601439 / 1000000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc0) (by norm_num)
    qT1_vc0_bound qT2_vc0_bound qT3_vc0_bound qT4_vc0_bound qT5_vc0_bound
    qT6_vc0_bound qT7_bound w hw) (by norm_num)

/-- `H_s < 0` on the whole disk about `vc0`: this critical value lies outside
the lemniscate.  Margin `4.8899e-07`. -/
theorem Hs_neg_vc0 : ∀ w : ℂ, ‖w - vc0‖ ≤ (1 / 1000000 : ℝ) → Hs w < 0 :=
  Hs_neg_on_disk Q_var_vc0 qT0_vc0_re_hi (by norm_num)

/-! ### Centre 1: the critical point near `-3.18983-0.50000 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 9.525e-11 against the radius,
contraction ≤ 2.057e-06 against `1/2`. -/

def vc1 : ℂ := (((-6379655169 / 2000000000 : ℚ) : ℂ) + (((-5000000021 / 10000000000 : ℚ) : ℂ)) * Complex.I)

theorem vc1_p2 : vc1 ^ 2 = (((31015625052303451987 / 3125000000000000000 : ℚ) : ℂ) + (((31898275978972758549 / 10000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 2 = vc1 ^ 1 * vc1 := by ring
  rw [hs]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc1_p3 : vc1 ^ 3 = (((-3006412502390370216903098003319 / 100000000000000000000000000000 : ℚ) : ℂ) + (((-7568750045391578536216879612157 / 500000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 3 = vc1 ^ 2 * vc1 := by ring
  rw [hs, vc1_p2]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc1_p4 : vc1 ^ 4 = (((220826563069811055808964980701675732896239 / 2500000000000000000000000000000000000000 : ℚ) : ℂ) + (((989344967578716910505605223348565286863 / 15625000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 4 = vc1 ^ 3 * vc1 := by ring
  rw [hs, vc1_p3]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc1_p5 : vc1 ^ 5 = (((-250100425812678017230243263215578736069007720847491 / 1000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-6153476609056572105506692888783902476071989986698619 / 25000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 5 = vc1 ^ 4 * vc1 := by ring
  rw [hs, vc1_p4]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc1_p6 : vc1 ^ 6 = (((5271153941050411655522736984469585705197486842021741957287543 / 7812500000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((22754784763932923793702130020795388297412765021595585818749083 / 25000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 6 = vc1 ^ 5 * vc1 := by ring
  rw [hs, vc1_p5]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc1_p7 : vc1 ^ 7 = (((-424276387488356581112633572628260170755459534206569885263845697514425529 / 250000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-4050884323022818707879129360850140894271366136723211827906450849522615123 / 1250000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc1 ^ 7 = vc1 ^ 6 * vc1 := by ring
  rw [hs, vc1_p6]
  unfold vc1
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc1_bound : ‖qpT0 vc1‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc1_p6, vc1_p5, vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc1_bound : ‖qpT2 vc1‖ ≤ (10915261941 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc1_bound : ‖qpT3 vc1‖ ≤ (4712399839 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc1_p3, vc1_p2]
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc1_bound : ‖qpT4 vc1‖ ≤ (1094625003 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc1_p2]
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc1_bound : ‖qpT5 vc1‖ ≤ (135608629 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc1_lower : (5306414559 / 500000 : ℝ) ≤ ‖qpT1 vc1‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc1_p5, vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc1`. -/
theorem crit_loc_1 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc1 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc1 t)
    qpT0_vc1_bound qpT2_vc1_bound qpT3_vc1_bound qpT4_vc1_bound qpT5_vc1_bound
    qpT6_bound qpT1_vc1_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc1_bound : ‖qT1 vc1‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc1_p6, vc1_p5, vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc1_bound : ‖qT2 vc1‖ ≤ (33165091 / 6250 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc1_p5, vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc1_bound : ‖qT3 vc1‖ ≤ (3638420647 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc1_bound : ‖qT4 vc1‖ ≤ (29452499 / 25000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc1_p3, vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc1_bound : ‖qT5 vc1‖ ≤ (218925001 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc1_bound : ‖qT6 vc1‖ ≤ (22601439 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc1_re_hi : (qT0 vc1).re ≤ (-24715453 / 50000000000000 : ℝ) := by
  unfold qT0
  rw [vc1_p7, vc1_p6, vc1_p5, vc1_p4, vc1_p3, vc1_p2]
  unfold vc1
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc1 : ∀ w : ℂ, ‖w - vc1‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc1‖ ≤ (33171363740136406876118281397509 / 6250000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc1) (by norm_num)
    qT1_vc1_bound qT2_vc1_bound qT3_vc1_bound qT4_vc1_bound qT5_vc1_bound
    qT6_vc1_bound qT7_bound w hw) (by norm_num)

/-- `H_s < 0` on the whole disk about `vc1`: this critical value lies outside
the lemniscate.  Margin `4.8899e-07`. -/
theorem Hs_neg_vc1 : ∀ w : ℂ, ‖w - vc1‖ ≤ (1 / 1000000 : ℝ) → Hs w < 0 :=
  Hs_neg_on_disk Q_var_vc1 qT0_vc1_re_hi (by norm_num)

/-! ### Centre 2: the critical point near `+0.00000+0.82325 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 2.646e-09 against the radius,
contraction ≤ 3.012e-06 against `1/2`. -/

def vc2 : ℂ := (((39 / 10000000000 : ℚ) : ℂ) + (((4116237331 / 5000000000 : ℚ) : ℂ)) * Complex.I)

theorem vc2_p2 : vc2 ^ 2 = (((-67773639060472012723 / 100000000000000000000 : ℚ) : ℂ) + (((160533255909 / 25000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 2 = vc2 ^ 1 * vc2 := by ring
  rw [hs]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc2_p3 : vc2 ^ 3 = (((-7929515770075225607229 / 1000000000000000000000000000000 : ℚ) : ℂ) + (((-278972383158434652729525601411 / 500000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 3 = vc2 ^ 2 * vc2 := by ring
  rw [hs, vc2_p2]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc2_p4 : vc2 ^ 4 = (((4593266151499137311106062272858939214233 / 10000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-10879922943178951944793662930207 / 1250000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 4 = vc2 ^ 3 * vc2 := by ring
  rw [hs, vc2_p3]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc2_p5 : vc2 ^ 5 = (((895686899542331856070972051770281044675359 / 100000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((18906973604019448917001755292036170302874264019831 / 50000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 5 = vc2 ^ 4 * vc2 := by ring
  rw [hs, vc2_p4]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc2_p6 : vc2 ^ 6 = (((-311302362260385834197051500751481978043948469589353203705243 / 1000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((2212115911670275854256461300671953057133243894200119 / 250000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 6 = vc2 ^ 5 * vc2 := by ring
  rw [hs, vc2_p5]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc2_p7 : vc2 ^ 7 = (((-84985544897085351808551898559569465611325465181459528644043589 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-1281394404764685540640438687241308039594241596751675440842945009417151 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc2 ^ 7 = vc2 ^ 6 * vc2 := by ring
  rw [hs, vc2_p6]
  unfold vc2
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc2_bound : ‖qpT0 vc2‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc2_bound : ‖qpT2 vc2‖ ≤ (569596331 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc2_bound : ‖qpT3 vc2‖ ≤ (19528067 / 250000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc2_p3, vc2_p2]
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc2_bound : ‖qpT4 vc2‖ ≤ (35581161 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc2_p2]
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc2_bound : ‖qpT5 vc2‖ ≤ (17288197 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc2_lower : (378202597 / 1000000 : ℝ) ≤ ‖qpT1 vc2‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc2`. -/
theorem crit_loc_2 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc2 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc2 t)
    qpT0_vc2_bound qpT2_vc2_bound qpT3_vc2_bound qpT4_vc2_bound qpT5_vc2_bound
    qpT6_bound qpT1_vc2_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc2_bound : ‖qT1 vc2‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc2_bound : ‖qT2 vc2‖ ≤ (189101299 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc2_bound : ‖qT3 vc2‖ ≤ (47466361 / 250000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc2_bound : ‖qT4 vc2‖ ≤ (19528067 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc2_bound : ‖qT5 vc2‖ ≤ (2846493 / 200000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc2_bound : ‖qT6 vc2‖ ≤ (5762733 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc2_abs : ‖qT0 vc2‖ ≤ (5980521 / 25000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT0
  rw [vc2_p7, vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc2_re_hi : (qT0 vc2).re ≤ (355686791 / 100000000000000 : ℝ) := by
  unfold qT0
  rw [vc2_p7, vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc2_re_lo : (35568679 / 10000000000000 : ℝ) ≤ (qT0 vc2).re := by
  unfold qT0
  rw [vc2_p7, vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc2 : ∀ w : ℂ, ‖w - vc2‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc2‖ ≤ (95050744432731764040616235381367 / 500000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc2) (by norm_num)
    qT1_vc2_bound qT2_vc2_bound qT3_vc2_bound qT4_vc2_bound qT5_vc2_bound
    qT6_vc2_bound qT7_bound w hw) (by norm_num)

theorem Q_abs_vc2 : ∀ w : ℂ, ‖w - vc2‖ ≤ (1 / 1000000 : ℝ) → ‖Q.eval w‖ ≤ (119610420000095050744432731764040616235381367 / 500000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  have h1 := Q_var_vc2 w hw
  have h2 : ‖Q.eval w‖ ≤ ‖Q.eval w - qT0 vc2‖ + ‖qT0 vc2‖ := by
    calc ‖Q.eval w‖ = ‖(Q.eval w - qT0 vc2) + qT0 vc2‖ := by ring_nf
      _ ≤ ‖Q.eval w - qT0 vc2‖ + ‖qT0 vc2‖ := norm_add_le _ _
  linarith [qT0_vc2_abs]

/-- `H_s > 0` on the whole disk about `vc2`: this is the interior critical
point `q_s`.  Margin `3.5567e-06`. -/
theorem Hs_pos_vc2 : ∀ w : ℂ, ‖w - vc2‖ ≤ (1 / 1000000 : ℝ) → 0 < Hs w :=
  Hs_pos_on_disk (by norm_num) Q_var_vc2 qT0_vc2_re_lo Q_abs_vc2 (by norm_num)

/-! ### Centre 3: the critical point near `+0.00000+1.80786 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 2.315e-08 against the radius,
contraction ≤ 2.331e-05 against `1/2`. -/

def vc3 : ℂ := (((1137 / 5000000000 : ℚ) : ℂ) + (((9039295429 / 5000000000 : ℚ) : ℂ)) * Complex.I)

theorem vc3_p2 : vc3 ^ 2 = (((-10213607731592375159 / 3125000000000000000 : ℚ) : ℂ) + (((10277678902773 / 12500000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 2 = vc3 ^ 1 * vc3 := by ring
  rw [hs]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc3_p3 : vc3 ^ 3 = (((-139354463889847836547749 / 62500000000000000000000000000 : ℚ) : ℂ) + (((-369295270727116376943094939943 / 62500000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 3 = vc3 ^ 2 * vc3 := by ring
  rw [hs, vc3_p2]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc3_p4 : vc3 ^ 4 = (((1669084526317391063213658163374817314967 / 156250000000000000000000000000000000000 : ℚ) : ℂ) + (((-104972180704186151812244101415907 / 19531250000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 4 = vc3 ^ 3 * vc3 := by ring
  rw [hs, vc3_p3]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc3_p5 : vc3 ^ 5 = (((9488745532114968704806074709045331871030303 / 781250000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((15087348129354468413956985009325637196544777295771 / 781250000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 5 = vc3 ^ 4 * vc3 := by ring
  rw [hs, vc3_p4]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc3_p6 : vc3 ^ 6 = (((-17047374622674344793917029959750173772036924432643552484531 / 488281250000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((51462944469233519951250346702254611414031823606838307 / 1953125000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 6 = vc3 ^ 5 * vc3 := by ring
  rw [hs, vc3_p5]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc3_p7 : vc3 ^ 7 = (((-542720218487546308151652214037299123264253021909490678306845691 / 9765625000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-616385022012704705237035105169518627393915772679675375255529670880137 / 9765625000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc3 ^ 7 = vc3 ^ 6 * vc3 := by ring
  rw [hs, vc3_p6]
  unfold vc3
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc3_bound : ‖qpT0 vc3‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc3_p6, vc3_p5, vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc3_bound : ‖qpT2 vc3‖ ≤ (503799177 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc3_bound : ‖qpT3 vc3‖ ≤ (827221407 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc3_p3, vc3_p2]
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc3_bound : ‖qpT4 vc3‖ ≤ (17158861 / 50000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc3_p2]
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc3_bound : ‖qpT5 vc3‖ ≤ (37965041 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc3_lower : (43220003 / 1000000 : ℝ) ≤ ‖qpT1 vc3‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc3_p5, vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc3`. -/
theorem crit_loc_3 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc3 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc3 t)
    qpT0_vc3_bound qpT2_vc3_bound qpT3_vc3_bound qpT4_vc3_bound qpT5_vc3_bound
    qpT6_bound qpT1_vc3_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc3_bound : ‖qT1 vc3‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc3_p6, vc3_p5, vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc3_bound : ‖qT2 vc3‖ ≤ (10805001 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc3_p5, vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc3_bound : ‖qT3 vc3‖ ≤ (167933059 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc3_bound : ‖qT4 vc3‖ ≤ (25850669 / 125000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc3_p3, vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc3_bound : ‖qT5 vc3‖ ≤ (17158861 / 250000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc3_bound : ‖qT6 vc3‖ ≤ (6327507 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc3_re_hi : (qT0 vc3).re ≤ (-186589 / 2500000000000 : ℝ) := by
  unfold qT0
  rw [vc3_p7, vc3_p6, vc3_p5, vc3_p4, vc3_p3, vc3_p2]
  unfold vc3
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc3 : ∀ w : ℂ, ‖w - vc3‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc3‖ ≤ (4522033986653161084127091331003 / 200000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc3) (by norm_num)
    qT1_vc3_bound qT2_vc3_bound qT3_vc3_bound qT4_vc3_bound qT5_vc3_bound
    qT6_vc3_bound qT7_bound w hw) (by norm_num)

/-- `H_s < 0` on the whole disk about `vc3`: this critical value lies outside
the lemniscate.  Margin `7.4603e-08`. -/
theorem Hs_neg_vc3 : ∀ w : ℂ, ‖w - vc3‖ ≤ (1 / 1000000 : ℝ) → Hs w < 0 :=
  Hs_neg_on_disk Q_var_vc3 qT0_vc3_re_hi (by norm_num)

/-! ### Centre 4: the critical point near `-0.00000+1.88386 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 2.072e-08 against the radius,
contraction ≤ 2.917e-05 against `1/2`. -/

def vc4 : ℂ := (((-453 / 2000000000 : ℚ) : ℂ) + (((3767718291 / 2000000000 : ℚ) : ℂ)) * Complex.I)

theorem vc4_p2 : vc4 ^ 2 = (((-887231320020984717 / 250000000000000000 : ℚ) : ℂ) + (((-1706776385823 / 2000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 2 = vc4 ^ 1 * vc4 := by ring
  rw [hs]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc4_p3 : vc4 ^ 3 = (((9645978911268238802901 / 4000000000000000000000000000 : ℚ) : ℂ) + (((-26742701382328335806876091357 / 4000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 3 = vc4 ^ 2 * vc4 := by ring
  rw [hs, vc4_p2]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc4_p4 : vc4 ^ 4 = (((50379482574472542679355244232089098367 / 4000000000000000000000000000000000000 : ℚ) : ℂ) + (((1514305465774385795798778467091 / 250000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 4 = vc4 ^ 3 * vc4 := by ring
  rw [hs, vc4_p3]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc4_p5 : vc4 ^ 5 = (((-114109528031186907307694303011787597743947 / 8000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((189815697986944993044268969031766395512714655229 / 8000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 5 = vc4 ^ 4 * vc4 := by ring
  rw [hs, vc4_p4]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc4_p6 : vc4 ^ 6 = (((-44698254826518302367972614979730526430820686861767755353 / 1000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-257959533564283105475987616732699348897039592626657 / 8000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 6 = vc4 ^ 5 * vc4 := by ring
  rw [hs, vc4_p5]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc4_p7 : vc4 ^ 7 = (((1133905328439280208585693561539832422428460918077690658482459 / 16000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-1347283458285099461755927652123069767085316471437075724564630218163 / 16000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc4 ^ 7 = vc4 ^ 6 * vc4 := by ring
  rw [hs, vc4_p6]
  unfold vc4
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc4_bound : ‖qpT0 vc4‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc4_p6, vc4_p5, vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc4_bound : ‖qpT2 vc4‖ ≤ (704635793 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc4_bound : ‖qpT3 vc4‖ ≤ (935994549 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc4_p3, vc4_p2]
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc4_bound : ‖qpT4 vc4‖ ≤ (74527431 / 200000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc4_p2]
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc4_bound : ‖qpT5 vc4‖ ≤ (15824417 / 200000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc4_lower : (24153503 / 500000 : ℝ) ≤ ‖qpT1 vc4‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc4_p5, vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc4`. -/
theorem crit_loc_4 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc4 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc4 t)
    qpT0_vc4_bound qpT2_vc4_bound qpT3_vc4_bound qpT4_vc4_bound qpT5_vc4_bound
    qpT6_bound qpT1_vc4_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc4_bound : ‖qT1 vc4‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc4_p6, vc4_p5, vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc4_bound : ‖qT2 vc4‖ ≤ (754797 / 31250 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc4_p5, vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc4_bound : ‖qT3 vc4‖ ≤ (117439299 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc4_bound : ‖qT4 vc4‖ ≤ (116999319 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc4_p3, vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc4_bound : ‖qT5 vc4‖ ≤ (74527431 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc4_bound : ‖qT6 vc4‖ ≤ (2637403 / 200000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc4_re_hi : (qT0 vc4).re ≤ (-86373977 / 100000000000000 : ℝ) := by
  unfold qT0
  rw [vc4_p7, vc4_p6, vc4_p5, vc4_p4, vc4_p3, vc4_p2]
  unfold vc4
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc4 : ∀ w : ℂ, ‖w - vc4‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc4‖ ≤ (3144217359853999839065930523377 / 125000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc4) (by norm_num)
    qT1_vc4_bound qT2_vc4_bound qT3_vc4_bound qT4_vc4_bound qT5_vc4_bound
    qT6_vc4_bound qT7_bound w hw) (by norm_num)

/-- `H_s < 0` on the whole disk about `vc4`: this critical value lies outside
the lemniscate.  Margin `8.6370e-07`. -/
theorem Hs_neg_vc4 : ∀ w : ℂ, ‖w - vc4‖ ≤ (1 / 1000000 : ℝ) → Hs w < 0 :=
  Hs_neg_on_disk Q_var_vc4 qT0_vc4_re_hi (by norm_num)

/-! ### Centre 5: the critical point near `+0.00000-3.51497 i`

Rounded to denominator `10^10`; disk radius `10^-6` in the scaled coordinate.
Exact margins: residual/`|Q''|` ≤ 6.040e-11 against the radius,
contraction ≤ 1.833e-06 against `1/2`. -/

def vc5 : ℂ := (((11 / 10000000000 : ℚ) : ℂ) + (((-2196853561 / 625000000 : ℚ) : ℂ)) * Complex.I)

theorem vc5_p2 : vc5 ^ 2 = (((-247099677106093092891 / 20000000000000000000 : ℚ) : ℂ) + (((-24165389171 / 3125000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 2 = vc5 ^ 1 * vc5 := by ring
  rw [hs]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc5_p3 : vc5 ^ 3 = (((-40771446722505360329677 / 1000000000000000000000000000000 : ℚ) : ℂ) + (((2714209027862353929043847112493 / 62500000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 3 = vc5 ^ 2 * vc5 := by ring
  rw [hs, vc5_p2]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc5_p4 : vc5 ^ 4 = (((1526456260648386673948267200732713583592241 / 10000000000000000000000000000000000000000 : ℚ) : ℂ) + (((5971259861297178645066068483361 / 31250000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 4 = vc5 ^ 3 * vc5 := by ring
  rw [hs, vc5_p3]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc5_p5 : vc5 ^ 5 = (((83955094335661267100043663063120237763942171 / 100000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-3353400871916152432254519560223784343393150746480781 / 6250000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 5 = vc5 ^ 4 * vc5 := by ring
  rw [hs, vc5_p4]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc5_p6 : vc5 ^ 6 = (((-377186849122790623263217003237700071473883591330440409164377643 / 200000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((-110662228773233030336651389809080744940103846985354761 / 31250000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 6 = vc5 ^ 5 * vc5 := by ring
  rw [hs, vc5_p5]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem vc5_p7 : vc5 ^ 7 = (((-145216936912274390098558476051124713996061929918476991938231577917 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ) + (((4143121363288861532431469536381322989930447854768957314173015663188878873 / 625000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℂ)) * Complex.I) := by
  have hs : vc5 ^ 7 = vc5 ^ 6 * vc5 := by ring
  rw [hs, vc5_p6]
  unfold vc5
  rw [Complex.ext_iff]
  constructor <;>
    (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; push_cast; norm_num)

theorem qpT0_vc5_bound : ‖qpT0 vc5‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT0
  rw [vc5_p6, vc5_p5, vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT2_vc5_bound : ‖qpT2 vc5‖ ≤ (1926245639 / 125000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT2
  rw [vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT3_vc5_bound : ‖qpT3 vc5‖ ≤ (6079828223 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT3
  rw [vc5_p3, vc5_p2]
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT4_vc5_bound : ‖qpT4 vc5‖ ≤ (259454661 / 200000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT4
  rw [vc5_p2]
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT5_vc5_bound : ‖qpT5 vc5‖ ≤ (1845357 / 12500 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qpT5
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qpT1_vc5_lower : (16812014601 / 1000000 : ℝ) ≤ ‖qpT1 vc5‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qpT1
  rw [vc5_p5, vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qp0_Q, qp1_Q, qp2_Q, qp3_Q, qp4_Q, qp5_Q, qp6_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

/-- Exactly one critical point of `Q_s` in the disk of radius `10⁻⁶` about `vc5`. -/
theorem crit_loc_5 :
    ∃! z : ℂ, z ∈ Metric.closedBall vc5 ((1 / 1000000 : ℝ)) ∧ (Polynomial.derivative Q).eval z = 0 :=
  newton_disk (fun z => (Polynomial.derivative Q).eval z) (by norm_num)
    (fun t => Qp_taylor vc5 t)
    qpT0_vc5_bound qpT2_vc5_bound qpT3_vc5_bound qpT4_vc5_bound qpT5_vc5_bound
    qpT6_bound qpT1_vc5_lower (by norm_num) (by norm_num) (by norm_num)

theorem qT1_vc5_bound : ‖qT1 vc5‖ ≤ (1 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT1
  rw [vc5_p6, vc5_p5, vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT2_vc5_bound : ‖qT2 vc5‖ ≤ (8406007301 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT2
  rw [vc5_p5, vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT3_vc5_bound : ‖qT3 vc5‖ ≤ (2568327519 / 500000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT3
  rw [vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT4_vc5_bound : ‖qT4 vc5‖ ≤ (23749329 / 15625 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT4
  rw [vc5_p3, vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT5_vc5_bound : ‖qT5 vc5‖ ≤ (259454661 / 1000000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT5
  rw [vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT6_vc5_bound : ‖qT6 vc5‖ ≤ (615119 / 25000 : ℝ) := by
  apply norm_le_of_normSq_le (by norm_num)
  unfold qT6
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem qT0_vc5_re_hi : (qT0 vc5).re ≤ (-19464601 / 12500000000000 : ℝ) := by
  unfold qT0
  rw [vc5_p7, vc5_p6, vc5_p5, vc5_p4, vc5_p3, vc5_p2]
  unfold vc5
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem Q_var_vc5 : ∀ w : ℂ, ‖w - vc5‖ ≤ (1 / 1000000 : ℝ) →
    ‖Q.eval w - qT0 vc5‖ ≤ (8407012437656557957315454685604761 / 1000000000000000000000000000000000000000000 : ℝ) := by
  intro w hw
  refine le_trans (Q_var_on_disk (v := vc5) (by norm_num)
    qT1_vc5_bound qT2_vc5_bound qT3_vc5_bound qT4_vc5_bound qT5_vc5_bound
    qT6_vc5_bound qT7_bound w hw) (by norm_num)

/-- `H_s < 0` on the whole disk about `vc5`: this critical value lies outside
the lemniscate.  Margin `1.5488e-06`. -/
theorem Hs_neg_vc5 : ∀ w : ℂ, ‖w - vc5‖ ≤ (1 / 1000000 : ℝ) → Hs w < 0 :=
  Hs_neg_on_disk Q_var_vc5 qT0_vc5_re_hi (by norm_num)

end Counterexample.S4Proofs
/-! ## Assembly of `s4_instance_critical`

Hand-authored; regenerate with
`./repo-python formal_math/erdos1041_external_counterexample/emit_s4_assembly.py`. -/

noncomputable section
namespace Counterexample.S4Proofs

set_option maxHeartbeats 4000000

/-! ### The six disks are pairwise disjoint

The centres are more than `2·10⁻⁶` apart (in fact more than `0.07`), so the six
closed disks of radius `10⁻⁶` are disjoint and the six localised zeros are
distinct. -/

theorem lt_norm_of_lt_normSq {z : ℂ} {m : ℝ} (hm : 0 ≤ m)
    (h : m ^ 2 < Complex.normSq z) : m < ‖z‖ := by
  have h2 : m ^ 2 < ‖z‖ ^ 2 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z, hm, h2]

theorem sep_01 : (2 / 10 ^ 6 : ℝ) < ‖vc0 - vc1‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc0 vc1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_02 : (2 / 10 ^ 6 : ℝ) < ‖vc0 - vc2‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc0 vc2
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_03 : (2 / 10 ^ 6 : ℝ) < ‖vc0 - vc3‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc0 vc3
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_04 : (2 / 10 ^ 6 : ℝ) < ‖vc0 - vc4‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc0 vc4
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_05 : (2 / 10 ^ 6 : ℝ) < ‖vc0 - vc5‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc0 vc5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_12 : (2 / 10 ^ 6 : ℝ) < ‖vc1 - vc2‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc1 vc2
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_13 : (2 / 10 ^ 6 : ℝ) < ‖vc1 - vc3‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc1 vc3
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_14 : (2 / 10 ^ 6 : ℝ) < ‖vc1 - vc4‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc1 vc4
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_15 : (2 / 10 ^ 6 : ℝ) < ‖vc1 - vc5‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc1 vc5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_23 : (2 / 10 ^ 6 : ℝ) < ‖vc2 - vc3‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc2 vc3
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_24 : (2 / 10 ^ 6 : ℝ) < ‖vc2 - vc4‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc2 vc4
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_25 : (2 / 10 ^ 6 : ℝ) < ‖vc2 - vc5‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc2 vc5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_34 : (2 / 10 ^ 6 : ℝ) < ‖vc3 - vc4‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc3 vc4
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_35 : (2 / 10 ^ 6 : ℝ) < ‖vc3 - vc5‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc3 vc5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

theorem sep_45 : (2 / 10 ^ 6 : ℝ) < ‖vc4 - vc5‖ := by
  apply lt_norm_of_lt_normSq (by norm_num)
  unfold vc4 vc5
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.I_re, Complex.I_im]
  push_cast
  norm_num

/-! ### The six critical points, extracted from the localisation certificates -/

noncomputable def zc0 : ℂ := crit_loc_0.choose

theorem zc0_mem : ‖zc0 - vc0‖ ≤ 1 / 1000000 := by
  have h := crit_loc_0.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc0_root : (Polynomial.derivative Q).eval zc0 = 0 :=
  crit_loc_0.choose_spec.1.2

noncomputable def zc1 : ℂ := crit_loc_1.choose

theorem zc1_mem : ‖zc1 - vc1‖ ≤ 1 / 1000000 := by
  have h := crit_loc_1.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc1_root : (Polynomial.derivative Q).eval zc1 = 0 :=
  crit_loc_1.choose_spec.1.2

noncomputable def zc2 : ℂ := crit_loc_2.choose

theorem zc2_mem : ‖zc2 - vc2‖ ≤ 1 / 1000000 := by
  have h := crit_loc_2.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc2_root : (Polynomial.derivative Q).eval zc2 = 0 :=
  crit_loc_2.choose_spec.1.2

noncomputable def zc3 : ℂ := crit_loc_3.choose

theorem zc3_mem : ‖zc3 - vc3‖ ≤ 1 / 1000000 := by
  have h := crit_loc_3.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc3_root : (Polynomial.derivative Q).eval zc3 = 0 :=
  crit_loc_3.choose_spec.1.2

noncomputable def zc4 : ℂ := crit_loc_4.choose

theorem zc4_mem : ‖zc4 - vc4‖ ≤ 1 / 1000000 := by
  have h := crit_loc_4.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc4_root : (Polynomial.derivative Q).eval zc4 = 0 :=
  crit_loc_4.choose_spec.1.2

noncomputable def zc5 : ℂ := crit_loc_5.choose

theorem zc5_mem : ‖zc5 - vc5‖ ≤ 1 / 1000000 := by
  have h := crit_loc_5.choose_spec.1.1
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  exact h

theorem zc5_root : (Polynomial.derivative Q).eval zc5 = 0 :=
  crit_loc_5.choose_spec.1.2

/-! ### The six critical points of `f`, and their distinctness -/

theorem rho_eps_ne_zero : ((ρ : ℂ) * (ε : ℂ)) ≠ 0 := mul_ne_zero rho_ne_zero eps_ne_zero

theorem ne_of_disks {v1 v2 z1 z2 : ℂ} {rr : ℝ}
    (h1 : ‖z1 - v1‖ ≤ rr) (h2 : ‖z2 - v2‖ ≤ rr) (hsep : 2 * rr < ‖v1 - v2‖) : z1 ≠ z2 := by
  intro h
  subst h
  have hcalc : ‖v1 - v2‖ ≤ 2 * rr := by
    have he : v1 - v2 = (z1 - v2) - (z1 - v1) := by ring
    rw [he]
    calc ‖(z1 - v2) - (z1 - v1)‖ ≤ ‖z1 - v2‖ + ‖z1 - v1‖ := norm_sub_le _ _
      _ ≤ rr + rr := by linarith
      _ = 2 * rr := by ring
  linarith

def cf0 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc0

theorem cf0_root : (Polynomial.derivative f).IsRoot cf0 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc0) = 0 := by
    rw [derivative_f_eval_rho_eps, zc0_root, mul_zero]
  exact h

def cf1 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc1

theorem cf1_root : (Polynomial.derivative f).IsRoot cf1 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc1) = 0 := by
    rw [derivative_f_eval_rho_eps, zc1_root, mul_zero]
  exact h

def cf2 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc2

theorem cf2_root : (Polynomial.derivative f).IsRoot cf2 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc2) = 0 := by
    rw [derivative_f_eval_rho_eps, zc2_root, mul_zero]
  exact h

def cf3 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc3

theorem cf3_root : (Polynomial.derivative f).IsRoot cf3 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc3) = 0 := by
    rw [derivative_f_eval_rho_eps, zc3_root, mul_zero]
  exact h

def cf4 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc4

theorem cf4_root : (Polynomial.derivative f).IsRoot cf4 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc4) = 0 := by
    rw [derivative_f_eval_rho_eps, zc4_root, mul_zero]
  exact h

def cf5 : ℂ := (ρ : ℂ) * (ε : ℂ) * zc5

theorem cf5_root : (Polynomial.derivative f).IsRoot cf5 := by
  have h : (Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * zc5) = 0 := by
    rw [derivative_f_eval_rho_eps, zc5_root, mul_zero]
  exact h

theorem cfne01 : cf0 ≠ cf1 := by
  intro h
  exact ne_of_disks zc0_mem zc1_mem (by have hs := sep_01; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne02 : cf0 ≠ cf2 := by
  intro h
  exact ne_of_disks zc0_mem zc2_mem (by have hs := sep_02; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne03 : cf0 ≠ cf3 := by
  intro h
  exact ne_of_disks zc0_mem zc3_mem (by have hs := sep_03; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne04 : cf0 ≠ cf4 := by
  intro h
  exact ne_of_disks zc0_mem zc4_mem (by have hs := sep_04; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne05 : cf0 ≠ cf5 := by
  intro h
  exact ne_of_disks zc0_mem zc5_mem (by have hs := sep_05; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne12 : cf1 ≠ cf2 := by
  intro h
  exact ne_of_disks zc1_mem zc2_mem (by have hs := sep_12; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne13 : cf1 ≠ cf3 := by
  intro h
  exact ne_of_disks zc1_mem zc3_mem (by have hs := sep_13; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne14 : cf1 ≠ cf4 := by
  intro h
  exact ne_of_disks zc1_mem zc4_mem (by have hs := sep_14; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne15 : cf1 ≠ cf5 := by
  intro h
  exact ne_of_disks zc1_mem zc5_mem (by have hs := sep_15; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne23 : cf2 ≠ cf3 := by
  intro h
  exact ne_of_disks zc2_mem zc3_mem (by have hs := sep_23; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne24 : cf2 ≠ cf4 := by
  intro h
  exact ne_of_disks zc2_mem zc4_mem (by have hs := sep_24; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne25 : cf2 ≠ cf5 := by
  intro h
  exact ne_of_disks zc2_mem zc5_mem (by have hs := sep_25; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne34 : cf3 ≠ cf4 := by
  intro h
  exact ne_of_disks zc3_mem zc4_mem (by have hs := sep_34; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne35 : cf3 ≠ cf5 := by
  intro h
  exact ne_of_disks zc3_mem zc5_mem (by have hs := sep_35; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

theorem cfne45 : cf4 ≠ cf5 := by
  intro h
  exact ne_of_disks zc4_mem zc5_mem (by have hs := sep_45; linarith)
    (mul_left_cancel₀ rho_eps_ne_zero h)

/-- The six critical points of `f` as a multiset. -/
def critMul : Multiset ℂ := {cf0, cf1, cf2, cf3, cf4, cf5}

theorem critMul_card : Multiset.card critMul = 6 := by decide +kernel

theorem critMul_nodup : critMul.Nodup := by
  simp only [critMul, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.nodup_singleton, not_or]
  refine ⟨⟨cfne01, cfne02, cfne03, cfne04, cfne05⟩, ⟨cfne12, cfne13, cfne14, cfne15⟩,
    ⟨cfne23, cfne24, cfne25⟩, ⟨cfne34, cfne35⟩, cfne45, ?_⟩
  trivial

theorem critMul_root : ∀ z ∈ critMul, (Polynomial.derivative f).IsRoot z := by
  intro z hz
  simp only [critMul, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hz
  rcases hz with h | h | h | h | h | h <;> subst h
  · exact cf0_root
  · exact cf1_root
  · exact cf2_root
  · exact cf3_root
  · exact cf4_root
  · exact cf5_root

/-! ### Exhaustion of `derivative f` -/

theorem derivative_f_ne_zero : Polynomial.derivative f ≠ 0 := by
  intro h
  have hd := derivative_f_natDegree
  rw [h] at hd
  simp at hd

theorem derivative_f_roots_eq : (Polynomial.derivative f).roots = critMul := by
  have hsub : critMul ⊆ (Polynomial.derivative f).roots := by
    intro z hz
    exact (Polynomial.mem_roots derivative_f_ne_zero).mpr (critMul_root z hz)
  have hle : critMul ≤ (Polynomial.derivative f).roots :=
    (Multiset.le_iff_subset critMul_nodup).mpr hsub
  obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hle
  have hdeg := Polynomial.card_roots' (Polynomial.derivative f)
  rw [derivative_f_natDegree, hm, Multiset.card_add, critMul_card] at hdeg
  have hm0 : Multiset.card m = 0 := by omega
  rw [hm, Multiset.card_eq_zero.mp hm0, add_zero]

theorem derivative_f_roots_nodup : (Polynomial.derivative f).roots.Nodup := by
  rw [derivative_f_roots_eq]; exact critMul_nodup

theorem exists_crit_index {z : ℂ} (hz : (Polynomial.derivative f).IsRoot z) :
    z = cf0 ∨ z = cf1 ∨ z = cf2 ∨ z = cf3 ∨ z = cf4 ∨ z = cf5 := by
  have hm : z ∈ critMul := by
    rw [← derivative_f_roots_eq]
    exact (Polynomial.mem_roots derivative_f_ne_zero).mpr hz
  simpa only [critMul, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] using hm

/-! ### `H_s` decides membership of `Ω(f)` -/

theorem mem_omega_of_Hs_pos {w : ℂ} (h : 0 < Hs w) :
    ((ρ : ℂ) * (ε : ℂ) * w) ∈ Omega f := by
  have hid := one_sub_sq_norm_f_rho_eps w
  have h1 : (0 : ℝ) < (ρ : ℝ) ^ 14 := pow_pos rho_pos 14
  have h2 : (0 : ℝ) < (ε : ℝ) ^ 7 := pow_pos eps_pos 7
  have hpos : 0 < 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs w := by positivity
  have hlt : ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ ^ 2 < 1 := by linarith [hid, hpos]
  have hn := norm_nonneg (f.eval ((ρ : ℂ) * (ε : ℂ) * w))
  show ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ < 1
  nlinarith [hlt, hn]

theorem not_mem_omega_of_Hs_neg {w : ℂ} (h : Hs w < 0) :
    ((ρ : ℂ) * (ε : ℂ) * w) ∉ Omega f := by
  have hid := one_sub_sq_norm_f_rho_eps w
  have h1 : (0 : ℝ) < (ρ : ℝ) ^ 14 := pow_pos rho_pos 14
  have h2 : (0 : ℝ) < (ε : ℝ) ^ 7 := pow_pos eps_pos 7
  have hpp : (0 : ℝ) < 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 :=
    mul_pos (by linarith : (0 : ℝ) < 2 * (ρ : ℝ) ^ 14) h2
  have hneg : 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs w < 0 := mul_neg_of_pos_of_neg hpp h
  have hgt : 1 < ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ ^ 2 := by linarith [hid, hneg]
  have hn := norm_nonneg (f.eval ((ρ : ℂ) * (ε : ℂ) * w))
  intro hmem
  have hm2 : ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ < 1 := hmem
  nlinarith [hgt, hn, hm2]

/-! ### An upper bound for `H_s` on a disk -/

theorem Hs_le_on_disk {v : ℂ} {rr var reHi : ℝ}
    (hvar : ∀ w : ℂ, ‖w - v‖ ≤ rr → ‖Q.eval w - qT0 v‖ ≤ var)
    (hre : (qT0 v).re ≤ reHi) :
    ∀ w : ℂ, ‖w - v‖ ≤ rr → Hs w ≤ reHi + var + 1 / 10 ^ 11 := by
  intro w hw
  have hv := hvar w hw
  have hrele : (Q.eval w).re - (qT0 v).re ≤ var := by
    have hb := Complex.abs_re_le_norm (Q.eval w - qT0 v)
    simp only [Complex.sub_re] at hb
    calc (Q.eval w).re - (qT0 v).re ≤ |(Q.eval w).re - (qT0 v).re| := le_abs_self _
      _ ≤ ‖Q.eval w - qT0 v‖ := hb
      _ ≤ var := hv
  have hquad : 0 ≤ ((ε : ℝ) ^ 7 / 2) * Complex.normSq (Q.eval w) :=
    mul_nonneg (by linarith [eps_pow7_pos]) (Complex.normSq_nonneg _)
  unfold Hs
  linarith [K0_le, hrele, hre, hquad]

/-! ### The interior critical point and its data -/

def zs : ℂ := (ρ : ℂ) * (ε : ℂ) * zc2

theorem zs_crit : (Polynomial.derivative f).IsRoot zs := cf2_root

theorem Hs_zc2_pos : 0 < Hs zc2 := Hs_pos_vc2 zc2 zc2_mem

theorem Hs_zc2_le : Hs zc2 ≤ 3558 / 10 ^ 9 := by
  have h := Hs_le_on_disk Q_var_vc2 qT0_vc2_re_hi zc2 zc2_mem
  norm_num at h ⊢
  linarith

theorem zs_mem_omega : zs ∈ Omega f := mem_omega_of_Hs_pos Hs_zc2_pos

theorem norm_f_zs_lt_one : ‖f.eval ((ρ : ℂ) * (ε : ℂ) * zc2)‖ < 1 := zs_mem_omega

theorem norm_f_zs_pos : 0 < ‖f.eval zs‖ := by
  have hid := one_sub_sq_norm_f_rho_eps zc2
  have hr14 : (ρ : ℝ) ^ 14 ≤ 1 := rho_pow14_le_one
  have hr14p : (0 : ℝ) < (ρ : ℝ) ^ 14 := pow_pos rho_pos 14
  have he7 : ((ε : ℝ)) ^ 7 = 1 / 10 ^ 84 := by unfold ε s; push_cast; norm_num
  have hsmall : 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs zc2 < 1 := by
    rw [he7]
    nlinarith [Hs_zc2_le, Hs_zc2_pos, hr14, hr14p]
  have hn := norm_nonneg (f.eval ((ρ : ℂ) * (ε : ℂ) * zc2))
  have hsq : 0 < ‖f.eval ((ρ : ℂ) * (ε : ℂ) * zc2)‖ ^ 2 := by linarith [hid, hsmall]
  unfold zs
  nlinarith [hsq, hn]

theorem delta_pos : 0 < 1 - ‖f.eval zs‖ := by
  have hlt := norm_f_zs_lt_one
  unfold zs
  linarith

theorem delta_le : 1 - ‖f.eval zs‖ ≤ (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 * (36 / 5 / 10 ^ 6) := by
  have hid := one_sub_sq_norm_f_rho_eps zc2
  have hn := norm_nonneg (f.eval ((ρ : ℂ) * (ε : ℂ) * zc2))
  have hlt := norm_f_zs_lt_one
  have hstep : 1 - ‖f.eval ((ρ : ℂ) * (ε : ℂ) * zc2)‖
      ≤ 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs zc2 := by
    nlinarith [hid, hn, hlt]
  have hr7 : (0 : ℝ) < (ρ : ℝ) ^ 7 := pow_pos rho_pos 7
  have hr7le : (ρ : ℝ) ^ 7 ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
  have he7 : (0 : ℝ) < (ε : ℝ) ^ 7 := pow_pos eps_pos 7
  have hp : (ρ : ℝ) ^ 7 * Hs zc2 ≤ 3558 / 10 ^ 9 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (ρ : ℝ) ^ 7) Hs_zc2_pos.le,
      Hs_zc2_le]
  have h14 : (ρ : ℝ) ^ 14 = (ρ : ℝ) ^ 7 * (ρ : ℝ) ^ 7 := by ring
  have hfin : 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hs zc2
      ≤ (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 * (36 / 5 / 10 ^ 6) := by
    rw [h14]
    nlinarith [hp, mul_pos hr7 he7, he7, hr7]
  unfold zs
  linarith [hstep, hfin]

/-! ### `zs` is localised at `ρε·(823247/10⁶)i` -/

theorem zs_loc : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
    < (ρ : ℝ) * (ε : ℝ) / 1000 := by
  have hrw : zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I
      = (ρ : ℂ) * (ε : ℂ) * (zc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I) := by
    unfold zs; ring
  have h2 : ‖vc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖ ≤ 5 / 10 ^ 7 := by
    apply norm_le_of_normSq_le (by norm_num)
    unfold vc2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re,
      Complex.ratCast_im, Complex.I_re, Complex.I_im]
    push_cast
    norm_num
  have hc : ‖zc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖ < 1 / 1000 := by
    have he : zc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I
        = (zc2 - vc2) + (vc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I) := by ring
    rw [he]
    calc ‖(zc2 - vc2) + (vc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I)‖
        ≤ ‖zc2 - vc2‖ + ‖vc2 - (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖ :=
          norm_add_le _ _
      _ < 1 / 1000 := by linarith [zc2_mem, h2]
  rw [hrw, norm_mul, norm_mul, Complex.norm_ratCast, Complex.norm_ratCast,
    abs_of_pos rho_pos, abs_of_pos eps_pos]
  have hp : (0 : ℝ) < (ρ : ℝ) * (ε : ℝ) := mul_pos rho_pos eps_pos
  have hkey := mul_lt_mul_of_pos_left hc hp
  linarith [hkey]

/-! ### Simplicity and global uniqueness -/

theorem zs_simple : Polynomial.rootMultiplicity zs (Polynomial.derivative f) = 1 :=
  rootMultiplicity_eq_one_of_nodup derivative_f_ne_zero derivative_f_roots_nodup zs_crit

theorem crit_unique : ∀ c' ∈ Omega f, (Polynomial.derivative f).IsRoot c' → c' = zs := by
  intro c' hmem hroot
  rcases exists_crit_index hroot with h | h | h | h | h | h <;> subst h
  · exact absurd hmem (not_mem_omega_of_Hs_neg (Hs_neg_vc0 zc0 zc0_mem))
  · exact absurd hmem (not_mem_omega_of_Hs_neg (Hs_neg_vc1 zc1 zc1_mem))
  · rfl
  · exact absurd hmem (not_mem_omega_of_Hs_neg (Hs_neg_vc3 zc3 zc3_mem))
  · exact absurd hmem (not_mem_omega_of_Hs_neg (Hs_neg_vc4 zc4 zc4_mem))
  · exact absurd hmem (not_mem_omega_of_Hs_neg (Hs_neg_vc5 zc5 zc5_mem))

/-! ### The two remaining certificates

Both are exact-rational estimates verified in `instance_certificates_coarse.py`,
and both are now formalised: `s4_projection` below (Cauchy-Schwarz plus the
tightened Cayley enclosures) and `s4_disk_package` (the explicit identification
of `shiftQuad f zs`). -/

/-! ### Step 4: the disk criterion at `zs`

`shiftQuad f zs` is defined by division, so its coefficients are not writable.
It is identified with an explicit polynomial `Apoly` by `shiftQuad_spec`,
`Polynomial.funext` and cancellation of `X²`.  The Taylor data is transported
from `vc2` to `zc2` by the shift identity
`qTj (v + τ) = Σ_{m ≥ j} C(m,j) · qTm v · τ^{m-j}`, a `ring` identity with
`v` and `τ` atoms. -/

theorem qT1_eq_derivative (v : ℂ) : qT1 v = (Polynomial.derivative Q).eval v := by
  rw [derivative_Q_eval']
  unfold qT1 qq1 qq2 qq3 qq4 qq5 qq6 qq7 qp0 qp1 qp2 qp3 qp4 qp5 qp6
  ring

theorem qT1_zc2 : qT1 zc2 = 0 := by rw [qT1_eq_derivative]; exact zc2_root

theorem qT_shift2 (v τ : ℂ) : qT2 (v + τ)
    = qT2 v + (3 * qT3 v) * τ + (6 * qT4 v) * τ ^ 2 + (10 * qT5 v) * τ ^ 3
      + (15 * qT6 v) * τ ^ 4 + (21 * qT7) * τ ^ 5 := by
  unfold qT2 qT3 qT4 qT5 qT6 qT7; ring

theorem qT_shift3 (v τ : ℂ) : qT3 (v + τ)
    = qT3 v + (4 * qT4 v) * τ + (10 * qT5 v) * τ ^ 2 + (20 * qT6 v) * τ ^ 3
      + (35 * qT7) * τ ^ 4 := by
  unfold qT3 qT4 qT5 qT6 qT7; ring

theorem qT_shift4 (v τ : ℂ) : qT4 (v + τ)
    = qT4 v + (5 * qT5 v) * τ + (15 * qT6 v) * τ ^ 2 + (35 * qT7) * τ ^ 3 := by
  unfold qT4 qT5 qT6 qT7; ring

theorem qT_shift5 (v τ : ℂ) : qT5 (v + τ)
    = qT5 v + (6 * qT6 v) * τ + (21 * qT7) * τ ^ 2 := by
  unfold qT5 qT6 qT7; ring

theorem qT_shift6 (v τ : ℂ) : qT6 (v + τ) = qT6 v + (7 * qT7) * τ := by
  unfold qT6 qT7; ring

/-- A lower bound for `|Q''(vc2)/2|`; the generated block carries only upper bounds. -/
theorem qT2_vc2_lower : (94550649 / 500000 : ℝ) ≤ ‖qT2 vc2‖ := by
  apply le_norm_of_le_normSq (by norm_num)
  unfold qT2
  rw [vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num

theorem tau_exists : ∃ τ : ℂ, ‖τ‖ ≤ 1 / 1000000 ∧ zc2 = vc2 + τ :=
  ⟨zc2 - vc2, zc2_mem, by ring⟩

theorem norm_shift_bound {τ : ℂ} (hτ : ‖τ‖ ≤ 1 / 1000000) {d : ℂ} {n : ℝ}
    (hd : ‖d‖ ≤ n) (k : ℕ) : ‖d * τ ^ k‖ ≤ n * (1 / 1000000 : ℝ) ^ k := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hτ k) (by positivity)
    (le_trans (norm_nonneg _) hd)

theorem norm_const_mul {c : ℂ} {d : ℂ} {m n : ℝ} (hc : ‖c‖ = m) (hm : 0 ≤ m)
    (hd : ‖d‖ ≤ n) : ‖c * d‖ ≤ m * n := by
  rw [norm_mul, hc]
  exact mul_le_mul_of_nonneg_left hd hm

/-! #### Taylor bounds at `zc2` -/

theorem qT2_zc2_lower : (23637591 / 125000 : ℝ) ≤ ‖qT2 zc2‖ := by
  obtain ⟨τ, hτ, hzc⟩ := tau_exists
  rw [hzc, qT_shift2]
  have b3 : ‖(3 : ℂ) * qT3 vc2‖ ≤ 3 * (47466361 / 250000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT3_vc2_bound
  have b4 : ‖(6 : ℂ) * qT4 vc2‖ ≤ 6 * (19528067 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT4_vc2_bound
  have b5 : ‖(10 : ℂ) * qT5 vc2‖ ≤ 10 * (2846493 / 200000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT5_vc2_bound
  have b6 : ‖(15 : ℂ) * qT6 vc2‖ ≤ 15 * (5762733 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT6_vc2_bound
  have b7 : ‖(21 : ℂ) * qT7‖ ≤ 21 * (1 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT7_bound
  have t3 := norm_shift_bound hτ b3 1
  have t4 := norm_shift_bound hτ b4 2
  have t5 := norm_shift_bound hτ b5 3
  have t6 := norm_shift_bound hτ b6 4
  have t7 := norm_shift_bound hτ b7 5
  have htri : ‖qT2 vc2 + (3 * qT3 vc2) * τ + (6 * qT4 vc2) * τ ^ 2 + (10 * qT5 vc2) * τ ^ 3
      + (15 * qT6 vc2) * τ ^ 4 + (21 * qT7) * τ ^ 5‖
      ≥ ‖qT2 vc2‖ - (‖(3 * qT3 vc2) * τ‖ + ‖(6 * qT4 vc2) * τ ^ 2‖
        + ‖(10 * qT5 vc2) * τ ^ 3‖ + ‖(15 * qT6 vc2) * τ ^ 4‖ + ‖(21 * qT7) * τ ^ 5‖) := by
    have hsplit : qT2 vc2 + (3 * qT3 vc2) * τ + (6 * qT4 vc2) * τ ^ 2 + (10 * qT5 vc2) * τ ^ 3
        + (15 * qT6 vc2) * τ ^ 4 + (21 * qT7) * τ ^ 5
        = qT2 vc2 + ((3 * qT3 vc2) * τ + (6 * qT4 vc2) * τ ^ 2 + (10 * qT5 vc2) * τ ^ 3
          + (15 * qT6 vc2) * τ ^ 4 + (21 * qT7) * τ ^ 5) := by ring
    rw [hsplit]
    have hrest : ‖(3 * qT3 vc2) * τ + (6 * qT4 vc2) * τ ^ 2 + (10 * qT5 vc2) * τ ^ 3
        + (15 * qT6 vc2) * τ ^ 4 + (21 * qT7) * τ ^ 5‖
        ≤ ‖(3 * qT3 vc2) * τ‖ + ‖(6 * qT4 vc2) * τ ^ 2‖ + ‖(10 * qT5 vc2) * τ ^ 3‖
          + ‖(15 * qT6 vc2) * τ ^ 4‖ + ‖(21 * qT7) * τ ^ 5‖ :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _)
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    have := norm_sub_norm_le (qT2 vc2)
      (-((3 * qT3 vc2) * τ + (6 * qT4 vc2) * τ ^ 2 + (10 * qT5 vc2) * τ ^ 3
        + (15 * qT6 vc2) * τ ^ 4 + (21 * qT7) * τ ^ 5))
    simp only [sub_neg_eq_add, norm_neg] at this
    linarith [this, hrest]
  norm_num [norm_mul, norm_pow] at htri t3 t4 t5 t6 t7
  linarith [htri, qT2_vc2_lower, t3, t4, t5, t6, t7]

theorem qT3_zc2_bound : ‖qT3 zc2‖ ≤ (189865523 / 1000000 : ℝ) := by
  obtain ⟨τ, hτ, hzc⟩ := tau_exists
  rw [hzc, qT_shift3]
  have b4 : ‖(4 : ℂ) * qT4 vc2‖ ≤ 4 * (19528067 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT4_vc2_bound
  have b5 : ‖(10 : ℂ) * qT5 vc2‖ ≤ 10 * (2846493 / 200000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT5_vc2_bound
  have b6 : ‖(20 : ℂ) * qT6 vc2‖ ≤ 20 * (5762733 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT6_vc2_bound
  have b7 : ‖(35 : ℂ) * qT7‖ ≤ 35 * (1 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT7_bound
  have t4 := norm_shift_bound hτ b4 1
  have t5 := norm_shift_bound hτ b5 2
  have t6 := norm_shift_bound hτ b6 3
  have t7 := norm_shift_bound hτ b7 4
  have htri : ‖qT3 vc2 + (4 * qT4 vc2) * τ + (10 * qT5 vc2) * τ ^ 2 + (20 * qT6 vc2) * τ ^ 3
      + (35 * qT7) * τ ^ 4‖
      ≤ ‖qT3 vc2‖ + ‖(4 * qT4 vc2) * τ‖ + ‖(10 * qT5 vc2) * τ ^ 2‖
        + ‖(20 * qT6 vc2) * τ ^ 3‖ + ‖(35 * qT7) * τ ^ 4‖ :=
    le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  norm_num [norm_mul, norm_pow] at htri t4 t5 t6 t7
  linarith [htri, qT3_vc2_bound, t4, t5, t6, t7]

theorem qT4_zc2_bound : ‖qT4 zc2‖ ≤ (19528139 / 1000000 : ℝ) := by
  obtain ⟨τ, hτ, hzc⟩ := tau_exists
  rw [hzc, qT_shift4]
  have b5 : ‖(5 : ℂ) * qT5 vc2‖ ≤ 5 * (2846493 / 200000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT5_vc2_bound
  have b6 : ‖(15 : ℂ) * qT6 vc2‖ ≤ 15 * (5762733 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT6_vc2_bound
  have b7 : ‖(35 : ℂ) * qT7‖ ≤ 35 * (1 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT7_bound
  have t5 := norm_shift_bound hτ b5 1
  have t6 := norm_shift_bound hτ b6 2
  have t7 := norm_shift_bound hτ b7 3
  have htri : ‖qT4 vc2 + (5 * qT5 vc2) * τ + (15 * qT6 vc2) * τ ^ 2 + (35 * qT7) * τ ^ 3‖
      ≤ ‖qT4 vc2‖ + ‖(5 * qT5 vc2) * τ‖ + ‖(15 * qT6 vc2) * τ ^ 2‖ + ‖(35 * qT7) * τ ^ 3‖ :=
    le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  norm_num [norm_mul, norm_pow] at htri t5 t6 t7
  linarith [htri, qT4_vc2_bound, t5, t6, t7]

theorem qT5_zc2_bound : ‖qT5 zc2‖ ≤ (5693 / 400 : ℝ) := by
  obtain ⟨τ, hτ, hzc⟩ := tau_exists
  rw [hzc, qT_shift5]
  have b6 : ‖(6 : ℂ) * qT6 vc2‖ ≤ 6 * (5762733 / 1000000 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT6_vc2_bound
  have b7 : ‖(21 : ℂ) * qT7‖ ≤ 21 * (1 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT7_bound
  have t6 := norm_shift_bound hτ b6 1
  have t7 := norm_shift_bound hτ b7 2
  have htri : ‖qT5 vc2 + (6 * qT6 vc2) * τ + (21 * qT7) * τ ^ 2‖
      ≤ ‖qT5 vc2‖ + ‖(6 * qT6 vc2) * τ‖ + ‖(21 * qT7) * τ ^ 2‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  norm_num [norm_mul, norm_pow] at htri t6 t7
  linarith [htri, qT5_vc2_bound, t6, t7]

theorem qT6_zc2_bound : ‖qT6 zc2‖ ≤ (288137 / 50000 : ℝ) := by
  obtain ⟨τ, hτ, hzc⟩ := tau_exists
  rw [hzc, qT_shift6]
  have b7 : ‖(7 : ℂ) * qT7‖ ≤ 7 * (1 : ℝ) :=
    norm_const_mul (by norm_num) (by norm_num) qT7_bound
  have t7 := norm_shift_bound hτ b7 1
  have htri : ‖qT6 vc2 + (7 * qT7) * τ‖ ≤ ‖qT6 vc2‖ + ‖(7 * qT7) * τ‖ := norm_add_le _ _
  norm_num [norm_mul, norm_pow] at htri t7
  linarith [htri, qT6_vc2_bound, t7]

/-! #### The explicit comparison polynomial -/

def Apoly : Polynomial ℂ :=
  Polynomial.C (qT2 zc2 * (ρ : ℂ) ^ 5 * (ε : ℂ) ^ 5)
    + Polynomial.C (qT3 zc2 * (ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4) * Polynomial.X
    + Polynomial.C (qT4 zc2 * (ρ : ℂ) ^ 3 * (ε : ℂ) ^ 3) * Polynomial.X ^ 2
    + Polynomial.C (qT5 zc2 * (ρ : ℂ) ^ 2 * (ε : ℂ) ^ 2) * Polynomial.X ^ 3
    + Polynomial.C (qT6 zc2 * (ρ : ℂ) * (ε : ℂ)) * Polynomial.X ^ 4
    + Polynomial.C qT7 * Polynomial.X ^ 5

theorem Apoly_eval (z : ℂ) : Apoly.eval z
    = qT2 zc2 * (ρ : ℂ) ^ 5 * (ε : ℂ) ^ 5
      + qT3 zc2 * (ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4 * z
      + qT4 zc2 * (ρ : ℂ) ^ 3 * (ε : ℂ) ^ 3 * z ^ 2
      + qT5 zc2 * (ρ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * z ^ 3
      + qT6 zc2 * (ρ : ℂ) * (ε : ℂ) * z ^ 4
      + qT7 * z ^ 5 := by
  simp only [Apoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  try ring

theorem Q_eval_zc2 : Q.eval zc2 = qT0 zc2 := by
  have h := Q_taylor zc2 0
  simpa using h

theorem f_shift_scaled (t : ℂ) :
    f.eval (zs + (ρ : ℂ) * (ε : ℂ) * t) - f.eval zs
      = Apoly.eval ((ρ : ℂ) * (ε : ℂ) * t) * ((ρ : ℂ) * (ε : ℂ) * t) ^ 2 := by
  have h1 : zs + (ρ : ℂ) * (ε : ℂ) * t = (ρ : ℂ) * (ε : ℂ) * (zc2 + t) := by
    unfold zs; ring
  have h2 : zs = (ρ : ℂ) * (ε : ℂ) * zc2 := rfl
  rw [h1, f_eval_rho_eps, h2, f_eval_rho_eps, Q_taylor zc2 t, Q_eval_zc2, qT1_zc2,
    Apoly_eval]
  ring

theorem f_shift (z : ℂ) :
    f.eval (zs + z) - f.eval zs = Apoly.eval z * z ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, z = (ρ : ℂ) * (ε : ℂ) * t := by
    refine ⟨z / ((ρ : ℂ) * (ε : ℂ)), ?_⟩
    rw [mul_comm ((ρ : ℂ) * (ε : ℂ)) (z / ((ρ : ℂ) * (ε : ℂ))),
      div_mul_cancel₀ z rho_eps_ne_zero]
  exact f_shift_scaled t

theorem shiftQuad_eq : shiftQuad f zs = Apoly := by
  have hmul : (shiftQuad f zs) * Polynomial.X ^ 2 = Apoly * Polynomial.X ^ 2 := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [shiftQuad_spec f zs zs_crit z, f_shift z]
  exact mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hmul

/-! #### The comparison coefficient and the disk bound -/

def aHat : ℂ := qT2 zc2 * (ρ : ℂ) ^ 5 * (ε : ℂ) ^ 5

theorem aHat_norm : ‖aHat‖ = ‖qT2 zc2‖ * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 := by
  unfold aHat
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ratCast, Complex.norm_ratCast,
    abs_of_pos rho_pos, abs_of_pos eps_pos]

theorem aHat_lower : 180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ := by
  rw [aHat_norm]
  have h1 : (0 : ℝ) < (ρ : ℝ) ^ 5 := pow_pos rho_pos 5
  have h2 : (0 : ℝ) < (ε : ℝ) ^ 5 := pow_pos eps_pos 5
  nlinarith [qT2_zc2_lower, h1, h2, mul_pos h1 h2]

theorem aHat_ne_zero : aHat ≠ 0 := by
  intro h
  have h1 : (0 : ℝ) < (ρ : ℝ) ^ 5 := pow_pos rho_pos 5
  have h2 : (0 : ℝ) < (ε : ℝ) ^ 5 := pow_pos eps_pos 5
  have := aHat_lower
  rw [h, norm_zero] at this
  nlinarith [this, mul_pos h1 h2]

theorem term_bound {n : ℝ} (hn : 0 ≤ n) {m k : ℕ} (hmk : m + k = 5) {Z : ℝ}
    (hZ : 0 ≤ Z) (hz : Z ≤ (ρ : ℝ) * (ε : ℝ) / 10) :
    n * (ρ : ℝ) ^ m * (ε : ℝ) ^ m * Z ^ k ≤ n * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ k := by
  have h1 : Z ^ k ≤ ((ρ : ℝ) * (ε : ℝ) / 10) ^ k := pow_le_pow_left₀ hZ hz k
  have h2 : ((ρ : ℝ) * (ε : ℝ) / 10) ^ k = (ρ : ℝ) ^ k * (ε : ℝ) ^ k / 10 ^ k := by
    rw [div_pow, mul_pow]
  have h3 : (0 : ℝ) ≤ n * (ρ : ℝ) ^ m * (ε : ℝ) ^ m :=
    mul_nonneg (mul_nonneg hn (pow_pos rho_pos m).le) (pow_pos eps_pos m).le
  calc n * (ρ : ℝ) ^ m * (ε : ℝ) ^ m * Z ^ k
      ≤ n * (ρ : ℝ) ^ m * (ε : ℝ) ^ m * ((ρ : ℝ) ^ k * (ε : ℝ) ^ k / 10 ^ k) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 h3
    _ = n * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ k := by
        rw [← hmk]; ring

theorem disk_bound (z : ℂ) (hz : ‖z‖ ≤ (ρ : ℝ) * (ε : ℝ) / 10) :
    ‖(shiftQuad f zs).eval z / aHat - 1‖ ≤ 1 / 4 := by
  have hr : (0 : ℝ) < (ρ : ℝ) := rho_pos
  have he : (0 : ℝ) < (ε : ℝ) := eps_pos
  have hzn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hrw : (shiftQuad f zs).eval z / aHat - 1 = (Apoly.eval z - aHat) / aHat := by
    rw [shiftQuad_eq, sub_div, div_self aHat_ne_zero]
  have hnum : Apoly.eval z - aHat
      = qT3 zc2 * (ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4 * z
        + qT4 zc2 * (ρ : ℂ) ^ 3 * (ε : ℂ) ^ 3 * z ^ 2
        + qT5 zc2 * (ρ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * z ^ 3
        + qT6 zc2 * (ρ : ℂ) * (ε : ℂ) * z ^ 4
        + qT7 * z ^ 5 := by
    rw [Apoly_eval]; unfold aHat; ring
  have hb : ∀ (d : ℂ) (n : ℝ) (m k : ℕ), ‖d‖ ≤ n →
      ‖d * (ρ : ℂ) ^ m * (ε : ℂ) ^ m * z ^ k‖ ≤ n * (ρ : ℝ) ^ m * (ε : ℝ) ^ m * ‖z‖ ^ k := by
    intro d n m k hd
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      Complex.norm_ratCast, Complex.norm_ratCast, abs_of_pos rho_pos, abs_of_pos eps_pos]
    have hn : 0 ≤ n := le_trans (norm_nonneg _) hd
    have := mul_le_mul_of_nonneg_right hd (le_of_lt (pow_pos rho_pos m))
    have h2 := mul_le_mul_of_nonneg_right this (le_of_lt (pow_pos eps_pos m))
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hzn k)
  have t3 := hb (qT3 zc2) (189865523 / 1000000) 4 1 qT3_zc2_bound
  have t4 := hb (qT4 zc2) (19528139 / 1000000) 3 2 qT4_zc2_bound
  have t5 := hb (qT5 zc2) (5693 / 400) 2 3 qT5_zc2_bound
  have t6 := hb (qT6 zc2) (288137 / 50000) 1 4 qT6_zc2_bound
  simp only [pow_one] at t3 t6
  have t7 : ‖qT7 * z ^ 5‖ ≤ 1 * ‖z‖ ^ 5 := by
    rw [norm_mul, norm_pow]
    have : ‖qT7‖ ≤ (1 : ℝ) := qT7_bound
    nlinarith [this, pow_nonneg hzn 5]
  have htri : ‖qT3 zc2 * (ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4 * z
      + qT4 zc2 * (ρ : ℂ) ^ 3 * (ε : ℂ) ^ 3 * z ^ 2
      + qT5 zc2 * (ρ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * z ^ 3
      + qT6 zc2 * (ρ : ℂ) * (ε : ℂ) * z ^ 4 + qT7 * z ^ 5‖
      ≤ ‖qT3 zc2 * (ρ : ℂ) ^ 4 * (ε : ℂ) ^ 4 * z‖
        + ‖qT4 zc2 * (ρ : ℂ) ^ 3 * (ε : ℂ) ^ 3 * z ^ 2‖
        + ‖qT5 zc2 * (ρ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * z ^ 3‖
        + ‖qT6 zc2 * (ρ : ℂ) * (ε : ℂ) * z ^ 4‖ + ‖qT7 * z ^ 5‖ :=
    le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hz1 : ‖z‖ ≤ (ρ : ℝ) * (ε : ℝ) / 10 := hz
  have hpow : ∀ k : ℕ, ‖z‖ ^ k ≤ ((ρ : ℝ) * (ε : ℝ) / 10) ^ k := fun k =>
    pow_le_pow_left₀ hzn hz1 k
  have hkey : ‖Apoly.eval z - aHat‖ ≤ (19196653 / 1000000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 := by
    rw [hnum]
    have s3 := term_bound (n := 189865523 / 1000000) (by norm_num) (m := 4) (k := 1)
      (by norm_num) hzn hz1
    have s4 := term_bound (n := 19528139 / 1000000) (by norm_num) (m := 3) (k := 2)
      (by norm_num) hzn hz1
    have s5 := term_bound (n := 5693 / 400) (by norm_num) (m := 2) (k := 3)
      (by norm_num) hzn hz1
    have s6 := term_bound (n := 288137 / 50000) (by norm_num) (m := 1) (k := 4)
      (by norm_num) hzn hz1
    have s7 := term_bound (n := 1) (by norm_num) (m := 0) (k := 5)
      (by norm_num) hzn hz1
    simp only [pow_one, pow_zero, mul_one, one_mul] at s3 s4 s5 s6 s7
    have hp5 : (0 : ℝ) < (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 :=
      mul_pos (pow_pos rho_pos 5) (pow_pos eps_pos 5)
    have hnum5 : (189865523 / 1000000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ 1
        + (19528139 / 1000000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ 2
        + (5693 / 400 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ 3
        + (288137 / 50000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ 4
        + (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 / 10 ^ 5
        ≤ (19196653 / 1000000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 := by
      nlinarith [hp5]
    linarith [htri, t3, t4, t5, t6, t7, s3, s4, s5, s6, s7, hnum5]
  have hq : (19196653 / 1000000 : ℝ) * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ / 4 := by
    rw [aHat_norm]
    have hp5 : (0 : ℝ) < (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 :=
      mul_pos (pow_pos rho_pos 5) (pow_pos eps_pos 5)
    nlinarith [qT2_zc2_lower, hp5]
  have hanz : (0 : ℝ) < ‖aHat‖ := norm_pos_iff.mpr aHat_ne_zero
  rw [hrw, norm_div, div_le_iff₀ hanz]
  linarith [hkey, hq]

theorem slit_lt : 1 - ‖f.eval zs‖ < ‖aHat‖ * ((ρ : ℝ) * (ε : ℝ) / 10) ^ 2 / 4 := by
  have hd := delta_le
  have hp7 : (0 : ℝ) < (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 :=
    mul_pos (pow_pos rho_pos 7) (pow_pos eps_pos 7)
  have ha : 180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ := aHat_lower
  have hkey : (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 * (36 / 5 / 10 ^ 6)
      < (180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5) * ((ρ : ℝ) * (ε : ℝ) / 10) ^ 2 / 4 := by
    nlinarith [hp7]
  have hmono : (180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5) * ((ρ : ℝ) * (ε : ℝ) / 10) ^ 2 / 4
      ≤ ‖aHat‖ * ((ρ : ℝ) * (ε : ℝ) / 10) ^ 2 / 4 := by
    have hsq : (0 : ℝ) ≤ ((ρ : ℝ) * (ε : ℝ) / 10) ^ 2 := sq_nonneg _
    nlinarith [ha, hsq]
  linarith [hd, hkey, hmono]

theorem s4_disk_package :
    ∃ (aHat : ℂ) (hh : ℝ), aHat ≠ 0 ∧ 0 < hh ∧
      180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ ∧
      (∀ z : ℂ, ‖z‖ ≤ hh → ‖(shiftQuad f zs).eval z / aHat - 1‖ ≤ 1 / 4) ∧
      1 - ‖f.eval zs‖ < ‖aHat‖ * hh ^ 2 / 4 :=
  ⟨aHat, (ρ : ℝ) * (ε : ℝ) / 10, aHat_ne_zero,
    by have := rho_pos; have := eps_pos; positivity, aHat_lower, disk_bound, slit_lt⟩

/-! ### Step 5: the projection bound

`‖ζ‖ = 1` gives `‖ζ − εq‖ ≥ 1 − ε·Re(ζ·conj q)` by Cauchy–Schwarz, so the sum of
the two distances is at least `2 − ε(R₃+R₆)`.  The certificate is
`R₃ + R₆ ≤ −0.2735` against the demanded `−0.143`. -/

theorem norm_cayley_sub_le {x : ℝ} {w : ℂ} {M D T : ℝ} (hT : 0 ≤ T)
    (hA : |1 - w.re - w.im * x| ≤ M) (hB : |x + w.re * x - w.im| ≤ M)
    (hD : 0 < D) (hx : D ≤ 1 + x ^ 2) (hfin : 2 * M ^ 2 ≤ T ^ 2 * D) :
    ‖cayley x - w‖ ≤ T := by
  have hden := cayley_den_ne_zero x
  have hrw : cayley x - w
      = ((1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I))
        / (1 - (x : ℂ) * Complex.I) := by
    rw [cayley]; field_simp
  have hd2 : ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hn2 : ‖(1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I)‖ ^ 2
      = (1 - w.re - w.im * x) ^ 2 + (x + w.re * x - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hdpos : 0 < ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ := norm_pos_iff.mpr hden
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hAsq : (1 - w.re - w.im * x) ^ 2 ≤ M ^ 2 := by nlinarith [hA'.1, hA'.2]
  have hBsq : (x + w.re * x - w.im) ^ 2 ≤ M ^ 2 := by nlinarith [hB'.1, hB'.2]
  have hscale : T ^ 2 * D ≤ T ^ 2 * (1 + x ^ 2) :=
    mul_le_mul_of_nonneg_left hx (sq_nonneg T)
  rw [hrw, norm_div, div_le_iff₀ hdpos]
  have hkey : ‖(1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I)‖ ^ 2
      ≤ (T * ‖(1 : ℂ) - (x : ℂ) * Complex.I‖) ^ 2 := by
    have h1 : (T * ‖(1 : ℂ) - (x : ℂ) * Complex.I‖) ^ 2
        = T ^ 2 * ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ ^ 2 := by ring
    rw [h1, hd2, hn2]
    linarith [hAsq, hBsq, hfin, hscale]
  nlinarith [hkey, norm_nonneg ((1 + (x : ℂ) * Complex.I) - w * (1 - (x : ℂ) * Complex.I)),
    mul_nonneg hT hdpos.le]

theorem cayley3_near : ‖cayley (realRoot 3) - u 3‖ ≤ 1 / 500 := by
  have hx1 : (43812 / 10000 : ℝ) < realRoot 3 := (realRoot_mem 3).1
  have hx2 : realRoot 3 < (43813 / 10000 : ℝ) := (realRoot_mem 3).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_3
  refine norm_cayley_sub_le (M := 1 / 200) (D := 20) (by norm_num)
    (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)
    (by norm_num) (by nlinarith) (by norm_num)

theorem cayley6_near : ‖cayley (realRoot 6) - u 6‖ ≤ 1 / 100 := by
  have hx1 : (-4816 / 10000 : ℝ) < realRoot 6 := (realRoot_mem 6).1
  have hx2 : realRoot 6 < (-4815 / 10000 : ℝ) := (realRoot_mem 6).2
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_6
  refine norm_cayley_sub_le (M := 1 / 200) (D := 123 / 100) (by norm_num)
    (by rw [abs_le]; constructor <;> nlinarith)
    (by rw [abs_le]; constructor <;> nlinarith)
    (by norm_num) (by nlinarith) (by norm_num)

theorem re_le_of_norm_le {z w : ℂ} {T : ℝ} (h : ‖z - w‖ ≤ T) :
    |z.re - w.re| ≤ T ∧ |z.im - w.im| ≤ T := by
  constructor
  · have hb := Complex.abs_re_le_norm (z - w)
    simp only [Complex.sub_re] at hb
    linarith
  · have hb := Complex.abs_im_le_norm (z - w)
    simp only [Complex.sub_im] at hb
    linarith

/-! #### Componentwise enclosures -/

theorem zc2_comp : |zc2.re - vc2.re| ≤ 1 / 1000000 ∧ |zc2.im - vc2.im| ≤ 1 / 1000000 :=
  re_le_of_norm_le zc2_mem

theorem vc2_re_small : |vc2.re| ≤ 1 / 100000 := by
  rw [abs_le]
  unfold vc2
  constructor <;>
    (simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im]; push_cast; norm_num)

theorem vc2_im_bounds : (8232 / 10000 : ℝ) ≤ vc2.im ∧ vc2.im ≤ 8233 / 10000 := by
  unfold vc2
  constructor <;>
    (simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im]; push_cast; norm_num)

/-! #### The projection certificate -/

theorem proj_R_bound :
    (cayley (realRoot 3)).re * zc2.re + (cayley (realRoot 3)).im * zc2.im
      + ((cayley (realRoot 6)).re * zc2.re + (cayley (realRoot 6)).im * zc2.im)
      ≤ -(143 / 1000) := by
  obtain ⟨h3re, h3im⟩ := re_le_of_norm_le cayley3_near
  obtain ⟨h6re, h6im⟩ := re_le_of_norm_le cayley6_near
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_3
  obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩ := u_bounds_6
  obtain ⟨q1, q2⟩ := zc2_comp
  have hv1 := vc2_re_small
  obtain ⟨hv2, hv3⟩ := vc2_im_bounds
  rw [abs_le] at h3re h3im h6re h6im q1 q2 hv1
  nlinarith [h3re.1, h3re.2, h3im.1, h3im.2, h6re.1, h6re.2, h6im.1, h6im.2,
    q1.1, q1.2, q2.1, q2.2, hv1.1, hv1.2, r1, r2, i1, i2, s1, s2, t1, t2, hv2, hv3]

theorem proj_R3_le_one :
    (cayley (realRoot 3)).re * zc2.re + (cayley (realRoot 3)).im * zc2.im ≤ 1 := by
  obtain ⟨h3re, h3im⟩ := re_le_of_norm_le cayley3_near
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := u_bounds_3
  obtain ⟨q1, q2⟩ := zc2_comp
  have hv1 := vc2_re_small
  obtain ⟨hv2, hv3⟩ := vc2_im_bounds
  rw [abs_le] at h3re h3im q1 q2 hv1
  nlinarith [h3re.1, h3re.2, h3im.1, h3im.2, q1.1, q1.2, q2.1, q2.2,
    hv1.1, hv1.2, r1, r2, i1, i2, hv2, hv3]

theorem proj_R6_le_one :
    (cayley (realRoot 6)).re * zc2.re + (cayley (realRoot 6)).im * zc2.im ≤ 1 := by
  obtain ⟨h6re, h6im⟩ := re_le_of_norm_le cayley6_near
  obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩ := u_bounds_6
  obtain ⟨q1, q2⟩ := zc2_comp
  have hv1 := vc2_re_small
  obtain ⟨hv2, hv3⟩ := vc2_im_bounds
  rw [abs_le] at h6re h6im q1 q2 hv1
  nlinarith [h6re.1, h6re.2, h6im.1, h6im.2, q1.1, q1.2, q2.1, q2.2,
    hv1.1, hv1.2, s1, s2, t1, t2, hv2, hv3]

theorem one_sub_eps_re_le_norm {ζ q : ℂ} (hz : ‖ζ‖ = 1) {e : ℝ} (he : 0 ≤ e)
    (hle : e * (ζ.re * q.re + ζ.im * q.im) ≤ 1) :
    1 - e * (ζ.re * q.re + ζ.im * q.im) ≤ ‖ζ - ((e : ℝ) : ℂ) * q‖ := by
  have hns : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have hz2 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    rw [← hns]; simp only [Complex.normSq_apply]; ring
  have hq2 : Complex.normSq q = q.re ^ 2 + q.im ^ 2 := by
    simp only [Complex.normSq_apply]; ring
  have hcs : (ζ.re * q.re + ζ.im * q.im) ^ 2 ≤ Complex.normSq q := by
    rw [hq2]
    nlinarith [sq_nonneg (ζ.re * q.im - ζ.im * q.re), hz2]
  have hexp : Complex.normSq (ζ - ((e : ℝ) : ℂ) * q)
      = Complex.normSq ζ - 2 * e * (ζ.re * q.re + ζ.im * q.im)
        + e ^ 2 * Complex.normSq q := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  apply le_norm_of_le_normSq (by linarith)
  rw [hexp, hns]
  nlinarith [hcs, sq_nonneg e, mul_le_mul_of_nonneg_left hcs (sq_nonneg e)]

theorem eps_cast : (((ε : ℝ)) : ℂ) = ((ε : ℚ) : ℂ) := by push_cast; ring

theorem s4_projection :
    (ρ : ℝ) * (2 + (ε : ℝ) * (143 / 1000))
      ≤ ‖physicalRoot 3 - zs‖ + ‖physicalRoot 6 - zs‖ := by
  have hRb := proj_R_bound
  have he : (0 : ℝ) ≤ (ε : ℝ) := eps_pos.le
  have heps1 : ((ε : ℝ)) ≤ 1 := by unfold ε s; norm_num
  have hle3 : (ε : ℝ) * ((cayley (realRoot 3)).re * zc2.re
      + (cayley (realRoot 3)).im * zc2.im) ≤ 1 := by
    nlinarith [proj_R3_le_one, he, heps1]
  have hle6 : (ε : ℝ) * ((cayley (realRoot 6)).re * zc2.re
      + (cayley (realRoot 6)).im * zc2.im) ≤ 1 := by
    nlinarith [proj_R6_le_one, he, heps1]
  have hb3 := one_sub_eps_re_le_norm (cayley_norm (realRoot 3)) he hle3
  have hb6 := one_sub_eps_re_le_norm (cayley_norm (realRoot 6)) he hle6
  have hp3 : physicalRoot 3 - zs
      = (ρ : ℂ) * (cayley (realRoot 3) - (((ε : ℝ)) : ℂ) * zc2) := by
    unfold physicalRoot zs
    rw [eps_cast]; ring
  have hp6 : physicalRoot 6 - zs
      = (ρ : ℂ) * (cayley (realRoot 6) - (((ε : ℝ)) : ℂ) * zc2) := by
    unfold physicalRoot zs
    rw [eps_cast]; ring
  have hmul : (ε : ℝ) * (143 / 1000)
      ≤ -((ε : ℝ) * (((cayley (realRoot 3)).re * zc2.re + (cayley (realRoot 3)).im * zc2.im)
        + ((cayley (realRoot 6)).re * zc2.re + (cayley (realRoot 6)).im * zc2.im))) := by
    nlinarith [mul_nonneg he (by linarith [hRb] :
      (0 : ℝ) ≤ -(143 / 1000) - (((cayley (realRoot 3)).re * zc2.re
        + (cayley (realRoot 3)).im * zc2.im)
        + ((cayley (realRoot 6)).re * zc2.re + (cayley (realRoot 6)).im * zc2.im)))]
  have hsum : 2 + (ε : ℝ) * (143 / 1000)
      ≤ ‖cayley (realRoot 3) - (((ε : ℝ)) : ℂ) * zc2‖
        + ‖cayley (realRoot 6) - (((ε : ℝ)) : ℂ) * zc2‖ := by
    linarith [hb3, hb6, hmul]
  rw [hp3, hp6, norm_mul, norm_mul, Complex.norm_ratCast, abs_of_pos rho_pos]
  have hfin := mul_le_mul_of_nonneg_left hsum rho_pos.le
  linarith [hfin]

end Counterexample.S4Proofs
namespace Counterexample

/-- Paper §4.1 and §5.1: the concrete critical-point package at `s = 10⁻⁶`.
Owner: slice S4.  Statement verbatim from the shared interface. -/
theorem s4_instance_critical :
    ∃ (zs b₃ b₆ aHat : ℂ) (h : ℝ),
      zs ∈ Omega f ∧
      (Polynomial.derivative f).IsRoot zs ∧
      Polynomial.rootMultiplicity zs (Polynomial.derivative f) = 1 ∧
      (∀ c' ∈ Omega f, (Polynomial.derivative f).IsRoot c' → c' = zs) ∧
      0 < ‖f.eval zs‖ ∧
      0 < 1 - ‖f.eval zs‖ ∧
      1 - ‖f.eval zs‖ ≤ (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 * (36 / 5 / 10 ^ 6) ∧
      aHat ≠ 0 ∧ 0 < h ∧
      180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ ∧
      (∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad f zs).eval z / aHat - 1‖ ≤ 1 / 4) ∧
      1 - ‖f.eval zs‖ < ‖aHat‖ * h ^ 2 / 4 ∧
      ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
        < (ρ : ℝ) * (ε : ℝ) / 1000 ∧
      f.IsRoot b₃ ∧ f.IsRoot b₆ ∧ b₃ ≠ b₆ ∧
      ‖b₃ - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 ∧
      ‖b₆ - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 ∧
      (∀ w, f.IsRoot w → ∃ j : Fin 7, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10) ∧
      (∀ w, f.IsRoot w →
        ‖w - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
        w = b₃) ∧
      (∀ w, f.IsRoot w →
        ‖w - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
        w = b₆) ∧
      (ρ : ℝ) * (2 + (ε : ℝ) * (143 / 1000)) ≤ ‖b₃ - zs‖ + ‖b₆ - zs‖ := by
  obtain ⟨aHat, hh, haHat, hhpos, haLo, hdisk, hslit⟩ := S4Proofs.s4_disk_package
  exact ⟨S4Proofs.zs, S4Proofs.physicalRoot 3, S4Proofs.physicalRoot 6, aHat, hh,
    S4Proofs.zs_mem_omega, S4Proofs.zs_crit, S4Proofs.zs_simple, S4Proofs.crit_unique,
    S4Proofs.norm_f_zs_pos, S4Proofs.delta_pos, S4Proofs.delta_le,
    haHat, hhpos, haLo, hdisk, hslit, S4Proofs.zs_loc,
    s4_b3_isRoot, s4_b6_isRoot, s4_b3_ne_b6, s4_b3_near, s4_b6_near,
    s4_roots_near_seventh_roots, s4_root_unique_near_u3, s4_root_unique_near_u6,
    S4Proofs.s4_projection⟩

end Counterexample
end
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/InstanceConnectivity.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of the connections to the roots (§4.2) of `ani_degree7_counterexample.tex`
at `s = 10^-6`. -/

/-!
Slice S5 of the Erdős #1041 formalisation: the two explicit paths inside `Ω(f)` of §4.2,
delivered as `Erdos1041.Counterexample.s5_roots_connected_to_critical`.

The 109 supplied subdivisions of the two rational-centre polylines are replaced by four
whole-segment degree-fourteen Bernstein certificates with positive integer coefficients
(`P3a`, `P3b`, `P6a`, `P6b`).  On top of that the file carries the three endpoint joins:

* `joined_zs_wq` — the straight segment from the interior critical point to the rational
  centre `wq`, inside the certified positive disc of radius `10⁻⁸`.  The `10⁻⁸`
  localisation is obtained from the coarse `ρε/1000` localisation by an exact Taylor
  sharpening of `Q'` about `wq` (`delta_small`);
* `endpoint3` / `endpoint6` — the positive-sector bridge from the rational endpoints
  `m₃`, `m₆` to `8ζⱼ`, followed by the physical radial segment down to the roots.

The localisation of the interior critical point is read off slice S4's `s4_instance_critical`.
-/

noncomputable section
namespace Counterexample.InstanceConnectivity

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def scale (w : ℂ) : ℂ := (ρ : ℂ) * (ε : ℂ) * w

def affine (w₀ w₁ : ℂ) (τ : ℝ) : ℂ := w₀ + (τ : ℂ) * (w₁ - w₀)

/-- The exact rational lower lemniscate function. -/
def Hlo (w : ℂ) : ℝ :=
  7 * (ε : ℝ) + (Q.eval w).re - (ε : ℝ) ^ 7 / 2 * Complex.normSq (Q.eval w)

theorem rho_pos : 0 < (ρ : ℝ) := by
  norm_num [ρ, s]

theorem epsilon_pos : 0 < (ε : ℝ) := by
  norm_num [ε, s]

theorem f_eval_scale (z : ℂ) :
    f.eval ((ρ : ℂ) * z) = (ρ : ℂ) ^ 7 * F.eval z := by
  simp only [f, F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem F_eval_scaled (w : ℂ) :
    F.eval ((ε : ℂ) * w) = -1 + (ε : ℂ) ^ 7 * Q.eval w := by
  norm_num [F, Q, P, G, E, a, b, c, ε, s, A, B, Cconst, t] <;> ring

theorem f_eval_scaled (w : ℂ) :
    f.eval (scale w) = (ρ : ℂ) ^ 7 * (-1 + (ε : ℂ) ^ 7 * Q.eval w) := by
  change f.eval ((ρ : ℂ) * (ε : ℂ) * w) = _
  rw [mul_assoc, f_eval_scale, F_eval_scaled]

theorem normSq_perturbation (r : ℝ) (z : ℂ) :
    Complex.normSq (-1 + (r : ℂ) * z) =
      1 - 2 * r * z.re + r ^ 2 * Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- The nonnegative contraction allowance, checked as a rational inequality. -/
theorem contraction_budget :
    0 ≤ 1 - (ρ : ℝ) ^ 14 - 14 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 8 := by
  norm_num [ρ, ε, s]

theorem energy_identity (w : ℂ) :
    1 - ‖f.eval (scale w)‖ ^ 2 =
      (1 - (ρ : ℝ) ^ 14 - 14 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 8) +
        2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hlo w := by
  have hc : (ε : ℂ) ^ 7 = (((ε : ℝ) ^ 7 : ℝ) : ℂ) := by
    norm_cast
  rw [f_eval_scaled, norm_mul, norm_pow, Complex.norm_ratCast,
    abs_of_pos rho_pos, mul_pow, Complex.sq_norm, hc, normSq_perturbation]
  dsimp [Hlo]
  ring

theorem Hlo_pos_mem (w : ℂ) (hw : 0 < Hlo w) : scale w ∈ Omega f := by
  have hp : 0 < 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 := by
    have := rho_pos
    have := epsilon_pos
    positivity
  have he := energy_identity w
  have hb := contraction_budget
  have hprod : 0 < 2 * (ρ : ℝ) ^ 14 * (ε : ℝ) ^ 7 * Hlo w := mul_pos hp hw
  have hdef : 0 < 1 - ‖f.eval (scale w)‖ ^ 2 := by linarith
  change ‖f.eval (scale w)‖ < 1
  have hn := norm_nonneg (f.eval (scale w))
  nlinarith only [hdef, hn]

def wq : ℂ :=
  (39226583259917038484346953200647 / 10000000000000000000000000000000000000000) + (8232474661944848953672917849472800078083 / 10000000000000000000000000000000000000000) * Complex.I

def x3 : ℂ :=
  (-59999999960773416740082961515653046799353 / 10000000000000000000000000000000000000000) + (38232474661944848953672917849472800078083 / 10000000000000000000000000000000000000000) * Complex.I

def m3 : ℂ :=
  (-720775094321935300989 / 100000000000000000000) + (347106991294046496381 / 100000000000000000000) * Complex.I

def x6 : ℂ :=
  (50000000039226583259917038484346953200647 / 10000000000000000000000000000000000000000) + (-41767525338055151046327082150527199921917 / 10000000000000000000000000000000000000000) * Complex.I

def m6 : ℂ :=
  (24939592074349341221 / 5000000000000000000) + (-625465185974423846967 / 100000000000000000000) * Complex.I

def qRe (x y : ℝ) : ℝ :=
  (1) * x ^ 7
    + (-23013813 / 32000000000000000000000000000000000000000000000000000000000000000) * x ^ 6
    + (-21) * x ^ 5 * y ^ 2
    + (243 / 6250000000000000000000000000000000000000000000000000000000000000000) * x ^ 5 * y
    + (-9 / 5000000000000000000000000000000000000000000) * x ^ 5
    + (69041439 / 6400000000000000000000000000000000000000000000000000000000000000) * x ^ 4 * y ^ 2
    + (-551827 / 160000000000000000000000000000000000000) * x ^ 4 * y
    + (329507 / 1600000000000000) * x ^ 4
    + (35) * x ^ 3 * y ^ 4
    + (-81 / 625000000000000000000000000000000000000000000000000000000000000000) * x ^ 3 * y ^ 3
    + (9 / 500000000000000000000000000000000000000000) * x ^ 3 * y ^ 2
    + (1 / 250000000000000000) * x ^ 3 * y
    + (-329507 / 1600) * x ^ 3
    + (-69041439 / 6400000000000000000000000000000000000000000000000000000000000000) * x ^ 2 * y ^ 4
    + (551827 / 80000000000000000000000000000000000000) * x ^ 2 * y ^ 3
    + (-988521 / 800000000000000) * x ^ 2 * y ^ 2
    + (3 / 1000000) * x ^ 2 * y
    + (9 / 5000000) * x ^ 2
    + (-7) * x * y ^ 6
    + (243 / 6250000000000000000000000000000000000000000000000000000000000000000) * x * y ^ 5
    + (-9 / 1000000000000000000000000000000000000000000) * x * y ^ 4
    + (-1 / 250000000000000000) * x * y ^ 3
    + (988521 / 1600) * x * y ^ 2
    + (-551827 / 400) * x * y
    + (23013813 / 32000) * x
    + (23013813 / 32000000000000000000000000000000000000000000000000000000000000000) * y ^ 6
    + (-551827 / 800000000000000000000000000000000000000) * y ^ 5
    + (329507 / 1600000000000000) * y ^ 4
    + (-1 / 1000000) * y ^ 3
    + (-9 / 5000000) * y ^ 2
    + (81 / 12500000) * y

def qIm (x y : ℝ) : ℝ :=
  (7) * x ^ 6 * y
    + (-81 / 12500000000000000000000000000000000000000000000000000000000000000000) * x ^ 6
    + (-69041439 / 16000000000000000000000000000000000000000000000000000000000000000) * x ^ 5 * y
    + (551827 / 800000000000000000000000000000000000000) * x ^ 5
    + (-35) * x ^ 4 * y ^ 3
    + (243 / 2500000000000000000000000000000000000000000000000000000000000000000) * x ^ 4 * y ^ 2
    + (-9 / 1000000000000000000000000000000000000000000) * x ^ 4 * y
    + (-1 / 1000000000000000000) * x ^ 4
    + (23013813 / 1600000000000000000000000000000000000000000000000000000000000000) * x ^ 3 * y ^ 3
    + (-551827 / 80000000000000000000000000000000000000) * x ^ 3 * y ^ 2
    + (329507 / 400000000000000) * x ^ 3 * y
    + (-1 / 1000000) * x ^ 3
    + (21) * x ^ 2 * y ^ 5
    + (-243 / 2500000000000000000000000000000000000000000000000000000000000000000) * x ^ 2 * y ^ 4
    + (9 / 500000000000000000000000000000000000000000) * x ^ 2 * y ^ 3
    + (3 / 500000000000000000) * x ^ 2 * y ^ 2
    + (-988521 / 1600) * x ^ 2 * y
    + (551827 / 800) * x ^ 2
    + (-69041439 / 16000000000000000000000000000000000000000000000000000000000000000) * x * y ^ 5
    + (551827 / 160000000000000000000000000000000000000) * x * y ^ 4
    + (-329507 / 400000000000000) * x * y ^ 3
    + (3 / 1000000) * x * y ^ 2
    + (9 / 2500000) * x * y
    + (-81 / 12500000) * x
    + (-1) * y ^ 7
    + (81 / 12500000000000000000000000000000000000000000000000000000000000000000) * y ^ 6
    + (-9 / 5000000000000000000000000000000000000000000) * y ^ 5
    + (-1 / 1000000000000000000) * y ^ 4
    + (329507 / 1600) * y ^ 3
    + (-551827 / 800) * y ^ 2
    + (23013813 / 32000) * y

theorem Q_re (w : ℂ) : (Q.eval w).re = qRe w.re w.im := by
  norm_num [Q, P, G, E, a, b, c, A, B, Cconst, t, s, qRe, pow_succ,
    Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;> ring

theorem Q_im (w : ℂ) : (Q.eval w).im = qIm w.re w.im := by
  norm_num [Q, P, G, E, a, b, c, A, B, Cconst, t, s, qIm, pow_succ,
    Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;> ring

def Hxy (x y : ℝ) : ℝ :=
  7 / 10 ^ 12 + qRe x y - (1 / (2 * 10 ^ 84)) * ((qRe x y) ^ 2 + (qIm x y) ^ 2)

theorem Hlo_eq_Hxy (w : ℂ) : Hlo w = Hxy w.re w.im := by
  simp only [Hlo, Hxy, Complex.normSq_apply, Q_re, Q_im]
  norm_num [ε, s] <;> ring

theorem Hlo_affine (w₀ w₁ : ℂ) (τ : ℝ) :
    Hlo (affine w₀ w₁ τ) =
      Hxy (w₀.re + τ * (w₁.re - w₀.re)) (w₀.im + τ * (w₁.im - w₀.im)) := by
  rw [Hlo_eq_Hxy]
  simp [affine, Complex.mul_re, Complex.mul_im]

/-! ### P3a: one segment, replacing the original subdivision. -/

def P3a_denominator : ℕ :=
  312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P3a_rhs (τ : ℝ) : ℝ :=
  17773408170879296322270815201228873784855604231135306145400216929432609111244043625894326404825011845938272863648869899110622951281654292468435901742650977966045982202533286504996792587697232302695772109763545057178652880675447087768064165085268574524424226381182004565315105997212365210380870557534889832798322488899436559125226310005148697132929806971779087768356215199963002033750208334077351644628834243813602986167550912318666369455049247938427493642474122458665745968893285708720000639682402052554693973491649123413491403623207073051164311439836776092560942935520686162521908515359969847254814193194914048045287517477824437971599511795042895105679202349002079117748193498392680734596471 * (1 - τ) ^ 14
    + 248827714392310148511791412817206426508555817601434475777168800879601647406125300070755447921385140951280986265496731704931261523252297861687107738985277156297321520327158866022332458368601320676207144423509699812207787623728772953421834513965549992125458429017878601093493135651671846884125860051699165480799530090005452076515533316715214363516323032181226100190630859698754914577963660116912151273221771663223846652592284525568926947179559686397439284273277499822706641102360902519627828007493060153411518179231360419096280610065038947289020128152445228649143049158410353962368758553479500538060524957348927647695349809542476432654411737688434237453088832886029107648474708977497530284350594 * τ * (1 - τ) ^ 13
    + 2127389627833258079471116926830144742281057475358325451822079259592209905192934243372139038969171901883817839946436307326464329272158442889046219129809092118368586112154369322704691756694249875536176139231159848466713563526095726753534771826462251992332422939916723331667446575800111599954737498147060346628392002235856215770313809190313213948364444734850478303495467891991971580513487628207502627194229477544728653529319704108657238935277461609416999346839933954567623727198800825736793403133710826248301445776950279329308776018409594754697200583625194146747925562813916651369113111469822304298419637310097220340320927342918383433570169769091797016600741632273347413759189199715085608353733946848278861 * τ ^ 2 * (1 - τ) ^ 12
    + 28732655000807433531843822235659873993504541240593050901740863210832658777241921544236624381120904412006926512247710968303450112555469879059472364846582891905698265617564307048619935282139552537718909786051952771102805572832588506563223449758586803355743190435986607488668672827409842539828295388894272659218009468678968618673794800808115066609439704153272873923902836142667919862376167241621024397242287664178589568310933457950227969851683167493813215401457387837127823309248486337845319283388904900315944413308302298488556100243451290596821978504200543303705957263913907412930278506731079184000663630153198063733583485083267972420456970903719670952906642884406469655036756798860342433414935787393115444 * τ ^ 3 * (1 - τ) ^ 11
    + 163788189081110868658641764041295515801441004860371468562526645868867110380712913467921025324130998362936654553482026328320251581874615905233798869003288899415765924037588020424858328818272797976822180786987609928634358195984693569682560346669958227128374409411044801523051443440406658512019657830785881068317814893598620084525927041947869564064027191497029431687394497222508446682092463098159169528384626613935992684752273660338164919380972853999404166538806433036516759392446757544632237885260492435588536801922111833139614527122349135449908596327387443555725165282335890732720752601586633462731411206002003289021921476430871630543241472510448423058378377909228761551351081196865941691891073415331067471 * τ ^ 4 * (1 - τ) ^ 10
    + 484542028811043959235776776765758963611680857527849290373616306250357882931406432440740863255948075297726988196783845205455413143407235367350614835892098904941669961225166545828988244277648269170337218624613643313586324956412205941734501526470534324457376989110138591123028613335250086402718217120750749887243366023966060880344491067985098731299785655585590501560990489919947492169793572421858869722625698809912519395832459646780450206369528149041451615282921944929258560978745780176061423465856815455175674257718815203753349327303750371564418986877168826011522514380325390525896103283293084934942749359306390530014461756255512673860452550071335501992526975772679463102702162393731883383782146830662134942 * τ ^ 5 * (1 - τ) ^ 9
    + 736004147065023365064559528617261125427507721338749785931126903526774756833577584877238070601645056276388013191114681073070592117490283446474710025836776692498501654138718389047624803713730750407804587860601806929599861352189242799368157272615494766796534486457822504300003864449224552046321865021838141512051975851542978701696728774771990979671742917297993038115660828364651826681716358284504839623938695358333669685352976725246708905328399687840767377904716673685548329739651981035018998123446481778995839822872673219376741178050954253807610496249025494245697157336206005097921530914820584310665146211624611809669848367208923129951633232682661236802445793590352104654053243590597825075673220245993202413 * τ ^ 6 * (1 - τ) ^ 8
    + 492214888667405939443440748739743800978861660981029672487822431745012245438924826802604300797702240035123030949366539500951825947586846141472663842742689883521944565969916849506928144131850404732012406131317612569993135588941148224020585566519589759655635336343150220351752353775380620995228461717275458511838575699760178686153381456869255300612767996457896300574746892955600329107627636678841368510373433902436761670271993956617231809926615277471887854992282388546492868247804673825984746040191636735191862820475865645698459734781875027263001798709231295191101526723013095193823345883603166986225485869715529041154550431736659713271528731723793394989829855453354302461775135532111800086483680281135088472 * τ ^ 7 * (1 - τ) ^ 7
    + 452177410574316151227484760020852569436833306879202897215017619653832726578536720232683985442325233444143590949401059248117834047831323002864312604298960729772207851825832118055832259785151389254008121768749296100169249659791233720448466800510981466362931327582077833160906226458181346903497980761769884154863681135416523827691185858212677522970981662594680616355591291049137505356086524332088134973973506585015021592449473112949195736791753251295798763522124548156460939718703784308556066222629505528051054857599224527899959388890652395340965087769007193096631989948254473548066886998686187809260585812089014099042842416065231368273542047833977204429756453453017924654053243590597825075673220245993202413 * τ ^ 8 * (1 - τ) ^ 6
    + 2225518029906327862902313028355082661521297533678755587526496102956761031904300337077477914529805632739829791041090265923588036708195060069776187544448157238421103774449898062423798672484838207591456064239138806267102267553746664264334499974765683087233187511271487036731635999616657676518044699361102124555850603869708240582654163512988300512545423789111013903745044968118434707292686706172181721894903488957323568602550399730902216699443480931720540476293148914645795228062525034760293958594762324846909584206956167936449606448140211763897498700021942140399166534847690052685024633893447222933070002159925593582511787154730590324956330970273090125495607855589567223102702162393731883383782146830662134942 * τ ^ 9 * (1 - τ) ^ 5
    + 5137654007531836767875366407513124661733030385048602838919391874066273511164772328143041919965361984739603550639791908107547791778605265396705543050667726750456263596910386125750205167789052549179167861455182604676140689673555031448011827663086530373930023142537066026129024843594820397383121393815989835786444195718355904126474073161702924214725478712123110533631701171286668932822936356924172002212334915594115257394476187855168392102984809398881935236915380761299473325218447457864802938467334872890718631642519231784326765084062441684227143703416964574246121818530317767634068887015452236961326850806466405578394915525287179868865150287661764390685689037771894581551351081196865941691891073415331067471 * τ ^ 10 * (1 - τ) ^ 4
    + 6007884987363498732342114796631709229968924764487317412621446124119640011760481323158188456054610794189612556977671099634381033060690808776232329081283361156417241241866985117610606333637173332920406470601533414061733307842224813928566327987889363040418174902405225506128661826984812900502035842710390323510231323029646005875511561903153916717883251086558883801772116369336182007364035431641580918640788452829468606216195799100310447192979319441432617165002340028719397485832324062740719055787496236227916260617300480486860964032256996820349854976425642062600639652441816263435306310241332583910592391921287453719187156357256023481909867305522539534044936053726911109655036756798860342433414935787393115444 * τ ^ 11 * (1 - τ) ^ 3
    + 3911579439715680892324045013423847183379242300784548919260258413244924295667164581013842594028119163675035217214396715643170011628779879074648721092165781667783489133784060393637023375349872660455393841148709865678948430393473266815850121743165437502854879696880903775242441868609364703923740787166980124568007397509732257716060239629358557519577228728959921952596468061501616558920692721158966912456788541980805317140147590018890136252098216389859693477224444321855859329955346131408525445864908520811115139999161534709104311086494300710400908736678893072081493424732487961167089369334782792531358334728289552112669562449896904480149010899337473004232859932520556047413759189199715085608353733946848278861 * τ ^ 12 * (1 - τ) ^ 2
    + 1364596319264660045384035959383335940900672752625011152621481763866655975620542539429755353511788060092852212696550538610832095255864341358731733134601829166316648651196227309603458541431515097535506876051945615685178220185965760737151061573405345146761612985838015116180034428920111943586167161410115709027836307079992688504523938724333116181431469340793651761897066930078418996023969758950128021900808299353942589066230878915891261383150572634905362809197937029583833565126824517765777235952250710036404784016388664360701690723356968271469514880825245991125315530484432559284799179900189378646626079209641959889695055054888431244587777688045278634608382438709136048832886029107648474708977497530284350594 * τ ^ 13 * (1 - τ)
    + 200158325418173723916177972420268791052222311706445631405830355698626964486890429127346608605618959488677222114682515849360756606252056962378839586281594081316952339695350051322275869611907803004486080363512212879050505016358646656998584806799891343165535711012772448519322898928353478205020715094691455705398892336518003683243969206470859802431023981119106486008766616247098484420950153592657577095909980707141240306104053975417004839815020819156381625156234034064110027183041683514542726774043951758564416420397426402981666036739828560366319332212765743075746843201331835812766201399598106065854743278939246427921337091318106612082330758739023618084352876601079259202349002079117748193498392680734596471 * τ ^ 14

theorem P3a_certificate (τ : ℝ) :
    (P3a_denominator : ℝ) * (Hlo (affine wq x3 τ) - (7 / 2000000)) = P3a_rhs τ := by
  rw [Hlo_affine]
  norm_num [P3a_denominator, P3a_rhs, Hxy, qRe, qIm, wq, x3] <;> ring

theorem P3a_rhs_nonneg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P3a_rhs τ := by
  have h₀ : 0 ≤ τ := hτ.1
  have h₁ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  dsimp [P3a_rhs]
  positivity

theorem P3a_lower (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (7 / 2000000) ≤ Hlo (affine wq x3 τ) := by
  have h : 0 ≤ (P3a_denominator : ℝ) * (Hlo (affine wq x3 τ) - (7 / 2000000)) := by
    rw [P3a_certificate]
    exact P3a_rhs_nonneg τ hτ
  norm_num [P3a_denominator] at h
  nlinarith only [h]

theorem P3a_positive (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Hlo (affine wq x3 τ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (7 / 2000000)) (P3a_lower τ hτ)

/-! ### P3b: one segment, replacing the original subdivision. -/

def P3b_denominator : ℕ :=
  312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P3b_rhs (τ : ℝ) : ℝ :=
  158325419267473916177972420268791052222311706445631405830355698626964486890429127346608605618959488677222114682515849360756606252056962378839586281594081316952339695350051322275869611907803004486080363512212879050505016358646656998584806799891343165535711012772448519322898928353478205020715094691455705398892336518003683243969206470859802431023981119106486008766616247098484420950153592657577095909980707141240306104053975417004839815020819156381625156234034064110027183041683514542726774043951758564416420397426402981666036739828560366319332212765743075746843201331835812766201399598106065854743278939246427921337091318106612082330758739023618084352876601079259202349002079117748193498392680734596471 * (1 - τ) ^ 14
    + 367944651219158467814945524859099177831145136408110841068006263700576156043245809874677794536998992404999994216400310047001074032458678352302879787513593034487150594059954740329383470085130033924291552840432647255716908354984721200770446333525559999350970141236148433422931506331355326635662833883744149839382055487332761972156126792486248198505552213498627539086985984430954618068743084873418321009967937120183582857080002078626179470641816990450561750220141904017360652596767311254464910560830078417043202482235419120993614250113919164941086127346325697948448438480213302663623188660281896375667897935922561209601064020536267891121547319584321006658280525927867121442151226504355172386996785361469192942 * τ * (1 - τ) ^ 13
    + 4892597922698409568156217679976389797571833459117677579755720554303460039860798621865893699033236474808988068985961397372082675192858344973814081218097773346333071906310487940425709094900764214025669693421249131691027255570306538590190225423034990879183563011374311696086599971367810214191511868671656657952863784815376380701311917541292433995978285215201697798257325316831104984971238435419407858003915991731210516958143447707279103832093696740663406860016196411859416017786831622249506265665471528283140780886669133608719591680279329907595510754821378656305862114094870482774972802210729640798635560889065205469519713500454900596766534208764055747869921286609972407530741649951357100193498392680734596471 * τ ^ 2 * (1 - τ) ^ 12
    + 30060721820303208436591263919436515679534668036770660264043541332653165486039811557175720857669285956341360382916396449713273372447863538620759991924020549884974455351365849812052015023066747732755976278075241485836941455544181862706064890996549841458319136957388221698796386346542471632203602087294441901031254701787438602848651597651469961321082133096629452159604619625026561501956610132061863065596298003563958650470628924516676930513366249202645480678396633821474745431326939527689428162332363243184452115716765274725099557727881187687274920634189304641810419594817743664455061590777975339655018284637012901816399591493927583320821681643600149592152003556766724885290939425526119676000000000000000000000 * τ ^ 3 * (1 - τ) ^ 11
    + 112821841531629495963141860924222076755200903385451274314727152057616394058937566701068897208715711242990376218135100965153417363578942225328719848847399460878261618453973186863635579767924115547577002459825804719223989553669877851845527318657944194035966900835578425499577632062088688565111916699211159247346929007333641387575713149986341840220999548787351419248336757647630428017896703920383868418736789672265745058945381070232553730200372810617774716627675574576913732349905880595434945082064073940767222580991942604604355584033334004716991748809356254132600750534514261605658981284454757458805655122458627441764956215566136726160811518834759357283056009919483540340000000000000000000000000000000000000000 * τ ^ 4 * (1 - τ) ^ 10
    + 288485795204148924810698182849659721947148908993091748451994379124177852111805877835262179079255008856226106196481202665722100034241709879701649189492978994022189210883117130070988276559378824872231823946604902770942846672145076079325772085266991104960636985750089227860540143439338813993822785514459747488611156438567979551956570518863207575230846788337110367975470307746003585720881797433840031503116233078267627977190186193081449460955329495696335248794342399960405239158781984216833211289794925412023862561951006130984627489428361860959192258444624576883477029311744066951891610223509538491463676147859358087901105753233291699479300957958554200000000000000000000000000000000000000000000000000000000000000 * τ ^ 5 * (1 - τ) ^ 9
    + 530641705370735120892922858577698656950844163500996823469368085150920272782761779241824559017935540355840035642443458155538054024199406847811717420141798500813304169780996788839395601544193491351939778618473358671036091444266788767190866428595373327617572029864327077192902403231127747073211266759722763558111966845243995196209582194001321490146833323145991086866237111234053568344774265161502947157872180426325915720893352566554953425614422429982890406897362456400900910346663476887739439533453000617262850148304344468053711820922909721141494512666351438305832550050723356843325553733256783743123067954905636066044198325312326500000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 6 * (1 - τ) ^ 8
    + 722315705464859818690845483561374512003941789783133038769715178512257540022618871016239121851277301929729274395996023653690952688729130429044356617595821536822804417959337091147147798616127329061171788072855133526487721325896863213737747120510684275557670607323946534925194379930896694541958918417239831317635840417500898197574088844334286678772524686292957754692543467466482745836570572874099430789603425277384169897979580966868172754704617568782691968588706088816389055778531760617828230198036159814908014323834860442285308858497093996730507004724964690122564635368997991163822735487989971127295595468956000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 7 * (1 - τ) ^ 7
    + 736672834044518441001917774000472794989338563714132408575346273548109254390899873166667990455485474645449084662881235667933902751754658563900579751132787457335506088986537076475255921734837864358352332042294533091658367579772068463296007155677385556335760587027255553813423883103032404781382773954427966139123626481583684547123257884474607471894210948775311957122541751533460259817599228888556849743062828200317592012300879790593750732507786660767575676113873945921499552369561191289003235130922180317320424063050613806233305400374786288966009624128041306157271017621434004795996048617180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 8 * (1 - τ) ^ 6
    + 562892835681464295048123365465283137620132817011204676730985103904291965564245637534319400040478782774357246201991882526274953080485572251694494862236010991103445927462652186101963980747713414987873834638096017412487540323675818083114931775074543816984170888758559430252565320483925586167033865239681431968847429862492111312680365795134920674767537061406498874061929221317934243436116841724690337196256653746713629487536444888044515705209214433211729377895901122308355497252891041292174398027835826769735158658306444760372708288771059257972207454567508895834525242040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 9 * (1 - τ) ^ 5
    + 318249627980108036710403528206318620342406777253423327449261799098300682448303559379083367838269427545334060795100280214479645652316402044698275168143134890956986067487510588395034377618907001636939649216183627535203500329271315862830786315197497924228794733738483524681907112229920821365071247171688763241982891811034348185852042989068070708755916044315518702676909710706503953718564017758450866826979461387787504339191121226391417224153558627962932837426753148123785401726792279095442043306787548635080046711866834827857196610686203290410183714650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 10 * (1 - τ) ^ 4
    + 129404734981815715368423750159204584553865325052063152403780209432941584710235347901248835916936774086392716404700525698668270206341889142768169844123703706534381836873945605981375639810556634468646682639205127285101920600686689038593452447075905927617984591280712087273493165964373284437184735146044004900604314216265552607761138266320322430922414882896946864809220608004634262958475980249470352466801319827148211698012157168317958987874408311347788792365700069168055825286520499685078369729012181461054391403178660356417871800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 11 * (1 - τ) ^ 3
    + 35833618419694496522385785635832288160608928854754175730106082851572770654773609084844407348311670977596088715288238030068548838904456020626631092365869857936931942870894411014009194580530300418021676923983117179270406358382042517686553825538399189386111358865407142470098711792458753977010613049842908529343877775425949300424278531019791857452487494490268760312765727062077462550738934747133056846602690946209524428919811689608561521415915824804130001474354344665161100246266144298672067635366481380016347400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 12 * (1 - τ) ^ 2
    + 6056504004046343763206606419627806330352799934033261247718631188971876789257293437808536330496613364574584143016631647807485283865440158587736760369286601718762195430525178815828441430549008627026147163074608918638586890426621313243032833120051744674218786303054714014216736109977799739739713374426022682772438676957416814323775290370534913176699014496769886522374676953865800651518064460414671488315542277106788005910330973205718671051646035679306769871637392708424864217981916950612400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 13 * (1 - τ)
    + 471858213054196452859394902504281525784061467122515959334106142473099500222008467446009690407272425227338478333935714156944554451593119268704190845563015034056660224716688948554350149453192108647731371275014415997980437297900063416831688052442826150260706489667922547056793876705294968024199419823750819194482991279321819089642060937243064533552094871858621623103456926544228861697468780345188539681674412951607534803117114214482400396949872042991725656768703774111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 14

theorem P3b_certificate (τ : ℝ) :
    (P3b_denominator : ℝ) * (Hlo (affine x3 m3 τ) - (640000)) = P3b_rhs τ := by
  rw [Hlo_affine]
  norm_num [P3b_denominator, P3b_rhs, Hxy, qRe, qIm, x3, m3] <;> ring

theorem P3b_rhs_nonneg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P3b_rhs τ := by
  have h₀ : 0 ≤ τ := hτ.1
  have h₁ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  dsimp [P3b_rhs]
  positivity

theorem P3b_lower (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (640000) ≤ Hlo (affine x3 m3 τ) := by
  have h : 0 ≤ (P3b_denominator : ℝ) * (Hlo (affine x3 m3 τ) - (640000)) := by
    rw [P3b_certificate]
    exact P3b_rhs_nonneg τ hτ
  norm_num [P3b_denominator] at h
  nlinarith only [h]

theorem P3b_positive (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Hlo (affine x3 m3 τ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (640000)) (P3b_lower τ hτ)

/-! ### P6a: one segment, replacing the original subdivision. -/

def P6a_denominator : ℕ :=
  312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P6a_rhs (τ : ℝ) : ℝ :=
  17773408170879296322270815201228873784855604231135306145400216929432609111244043625894326404825011845938272863648869899110622951281654292468435901742650977966045982202533286504996792587697232302695772109763545057178652880675447087768064165085268574524424226381182004565315105997212365210380870557534889832798322488899436559125226310005148697132929806971779087768356215199963002033750208334077351644628834243813602986167550912318666369455049247938427493642474122458665745968893285708720000639682402052554693973491649123413491403623207073051164311439836776092560942935520686162521908515359969847254814193194914048045287517477824437971599511795042895105679202349002079117748193498392680734596471 * (1 - τ) ^ 14
    + 248827714392310148511791412817205665558545053756511061432808270490207914244605692154277820884831561060141636439548979143807958635268638314960091306304402951717400917995808534883510471466430163774279878879505331904086230874989282454541418160430562058385332868909638073503179206154248958503854563422763834295587724051470544983292440681101670348380362552916900914848942486285378123267906221735262267863421841344103711471823692938852119650812644907304588515394937956013195817737836526842300510428974905583721764243296492049381783457691224696129099411715293396846492157309829139892133651124954807745891009259162207841883762098079133764448916479449770559886308832886029107648474708977497530284350594 * τ * (1 - τ) ^ 13
    + 2954707791963445223691612267033383448523378051302443015446366214320450325654030113148900024826954738954648997002192328181605601046321525786288224543209493214747184684291163662238450985642779457309438748349549057691073562158411667724983131486458679562350934703022513358536999430692675085197146791758238202943724093337658923069115139632062022180846563568636233323000428716560998319642200961780940442615276446851613333225590504128077457821686837663092724783495643410355999918823677899948709594957125069249685650897499635365970169521219540138330800469531498290553643379235521761523481306925904605270064986751900414208663170857367743184546715082420358659498113823905207413759189199715085608353733946848278861 * τ ^ 2 * (1 - τ) ^ 12
    + 50289731159720289476928425968870984639476894611602745953651855536303302695725525658180770039226895155768436376530032479731916985952582530933057201995936659468302514913565847013708835187008476399183460349043510179503842057035524387728994033809660999278990702348593633326579378162074255353854624659283466969534687458958458666490947623765526682471427277644095537614765749866439119199327036743401680422401446567091560374866823884577998733194144095258645642067554059241559875382753815532337467839712456624308918017194631907568511446410257654294560890208184068745276976350090470852053737534682405175085333861244058614612254552109964130926316242783691040810290876034197629655036756798860342433414935787393115444 * τ ^ 3 * (1 - τ) ^ 11
    + 358176328758630851361703404958556881693648194366477830294817815326577520308667678398314311911866262870059059589847300885770146699147542044985748965389555905090472713606587310444594583079790881672075717216711177704987471358358118348652347350664851675919927638956865652003899286529485574477576283604360995458110168591389636578814139225280234233638100198087560724033842037886252334968395261228709301917595694265750019464320389447936044426887878785156105799414088457123104888781532457679249166988052469236794731267866325913507142102652977044859103194269652825020803575450893996224196273784862546775976128546281977063695313277308757545064725469403676779202120566125129681551351081196865941691891073415331067471 * τ ^ 4 * (1 - τ) ^ 10
    + 1521459350652559573651963290498681147704668255234139134499443299174827768714376907852152414113281861948920178135738762669997133865521109134857779031870770440509300980843571092129286792416417012958951713170324086461475987480392818740974593520179216246869537137981603582812033196279974413635367471593648881415381872018580422537671228162471050855010174439560261555299883000066417963569493975401470319619071788710972349347289065066945724768905282636770483475811133705999874710404239437475963406158018660894814776347261859900290018498399732910627393987059458965265722045677843968194557639639285496582890192275706704353660269312900227460164162542304406392351882446312431763102702162393731883383782146830662134942 * τ ^ 5 * (1 - τ) ^ 9
    + 4185317917295903489665617390867632724733832378483419741613323301988524055817124930104011081120741626388786904713325878200336682553712614970560006457534093082869629109917920245454653263861068195410226807052669614344415041839669464569485853275819436458960488302263345497837042492631914382967825397060884754632082693891438020203631001380684635693824641579796346623380350354646093804103230343148641179706734886189864274857539281986306475697526585809596448030271231663595247236451463126362538158071339861131071605836652182816165089560846110392083818136878537766225737903989185197119311365224151656333674712679405859588764492467179409745298311218702188839449285640561906244654053243590597825075673220245993202413 * τ ^ 6 * (1 - τ) ^ 8
    + 7630995954072148497981299139910180417319817930949478551308258588837716530528736480696096423514415218029762837382304408713736754057921959208282816295516887065520318108365204718880343230403236923292400172030476460819573819128251050482143007109529382523259400792234617517981219251068693041629736741652974762068022584101208727190448509562786314655426422447014901773966844015962578384315128683907399252716287835203685537694369261154306387414883815424758481546885374044589525686002070771290650570040215140373685806035041959727503259242972555693366350172568383669271498349004144737013872748457437571092510466784438103275323663229043975200400432713083163531852282984748759822461775135532111800086483680281135088472 * τ ^ 7 * (1 - τ) ^ 7
    + 9317332206112432340848945146539821283565190147097493247081042111093687343252084804863762831689021266865810894731428119498067963288933043560693444889693866786650737802425181404414854057225937023185968270021113266454385273545010069245814318563092514301493109882146945580158349259863352290891095205613053377653312670318337863384004564690672359520596512463810911059991338204099137015851420006070757769575801130793993989314821341999315088716864718132664814776415364027038288455822279680702930033351411756802508592869575468685359228948629790872094089872265911561627738345293777217327443444737246899991151125684492498861921542544052546855402446029193347341292209582748423444654053243590597825075673220245993202413 * τ ^ 8 * (1 - τ) ^ 6
    + 7693711009842155245320867584409636510310028968382797395855628909405398106605428892287980608704489700275926543785244845223207447026085459569959619969334441084061877286848024793563495482299326276756428236766238073490981455890538591289316268948062117552831472199338479717047175643755066011257462986108313409341828014107022167091551613866163346665806936425702643786434873650051951818599658291447253270334356400667955806652137702541813186317037527340447895361226047260581992584833493103436052591539560570006854394071278034974093206363707420179483280933336396399893303730895549224114900567323412488126192076282488890051203002748731076940303008956292617728142447702561121363102702162393731883383782146830662134942 * τ ^ 9 * (1 - τ) ^ 5
    + 4441056208092182536682556899723004526175908102035058366596746846556473913388997181014424358649084657610697673011972686231999834231493648930739347587897322578421614281589205262955915205092057636914795740035874596390990579973089720871267850375081172653451890418920396101450330208755511958674895688051226505587919509103860775213036673574953921346292301126670543811742059502980138559257522367427055953237563440518115180307044517927743315082281312563990147183144832895393718370575030628924919527558848785980145654994359866279123285520295550782553757527844571368605966210378651141051328663297957790433452541551368616336852363354181894655168860279894835281045044508311646881551351081196865941691891073415331067471 * τ ^ 10 * (1 - τ) ^ 4
    + 1997507901275335458846014645731372173682763212491560957044911016114296515280365236179378978227856738233665390112770463511744193513583141461587519201701670188397039458891779460579789959908162173567224531383544139461739048359371769297383849558312959206509982625528799530172517529391802552022809023804599071515062810592943057059111425298549517883050142776336934026004456951627806276870730908353581625835686108071466724765607265199297363770410934612197340158365501735708122830590035252868783510407343989888260732966706153386349309964601339030376252578445284770924879184518830654545996845783455856645376928045528489777355066710593909396431351302415767890188678241942812029655036756798860342433414935787393115444 * τ ^ 11 * (1 - τ) ^ 3
    + 810853142124375302127688607774963259523153363622045657547810821447961372961016371371220404985178389070151182716532734875282787081874538397175279388949001784636165218990136103942214725448708811528370602621927810641310792752554197886974834510283993199917167851122201339610918570050062636008189153710286377361572030854999443525805887491367486874943065762724561216153662300400684359157255074803395283392891337064322635765694381339012460913056841356702448434034843031658180810941223425176800291077901894071549503395387507113920538575181880184541879214098320595252900161890460884498664846384667608189736188169340785152565791970383600638654870171217444374090244165670347207413759189199715085608353733946848278861 * τ ^ 12 * (1 - τ) ^ 2
    + 265315842574405201007482356870488890163274922827874583213536089210482567390925888729741183533502146085090626856469091464112072194973350935335203055487617113066612424714849622010509700344399637736983383638315586749519289650921160280447455542334629610059700761613601827361904096194967308032612494866835450797290603574570193665306727937864199082821116967541957031173487927272652950355282838743687101955264059327767722225428380276938287718056064628435614044062407914432082821054897364615462692381024955264042554208165348317838832352704384258489284108680964961473347042722886756224897477692705986620564854472223838960955862909292880604338754233358607196251279810900767908832886029107648474708977497530284350594 * τ ^ 13 * (1 - τ)
    + 43589279401067354680573812110407585277390597633429771175767871406767543215574588773469351400581785679153655438162895406466398297074590746699866225922764575544646215337425398238456990113723686221303654572767426675782951322517839466068295341166312523499494484416780032924880733660495927927221504447378266904045003944382417783781642057433423347481849160793481474616003587946060027523241896077686978623267058186260781024153285027923142570075278705376760876013529163356015209610691278544633294964497461270436700134440304840471687834594129202420211942095225155650602945407895784178185250148897009655968684941887083810167919972502295024370867416070818122826114212923512479202349002079117748193498392680734596471 * τ ^ 14

theorem P6a_certificate (τ : ℝ) :
    (P6a_denominator : ℝ) * (Hlo (affine wq x6 τ) - (7 / 2000000)) = P6a_rhs τ := by
  rw [Hlo_affine]
  norm_num [P6a_denominator, P6a_rhs, Hxy, qRe, qIm, wq, x6] <;> ring

theorem P6a_rhs_nonneg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P6a_rhs τ := by
  have h₀ : 0 ≤ τ := hτ.1
  have h₁ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  dsimp [P6a_rhs]
  positivity

theorem P6a_lower (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (7 / 2000000) ≤ Hlo (affine wq x6 τ) := by
  have h : 0 ≤ (P6a_denominator : ℝ) * (Hlo (affine wq x6 τ) - (7 / 2000000)) := by
    rw [P6a_certificate]
    exact P6a_rhs_nonneg τ hτ
  norm_num [P6a_denominator] at h
  nlinarith only [h]

theorem P6a_positive (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Hlo (affine wq x6 τ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (7 / 2000000)) (P6a_lower τ hτ)

/-! ### P6b: one segment, replacing the original subdivision. -/

def P6b_denominator : ℕ :=
  312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P6b_rhs (τ : ℝ) : ℝ :=
  151779402161104680573812110407585277390597633429771175767871406767543215574588773469351400581785679153655438162895406466398297074590746699866225922764575544646215337425398238456990113723686221303654572767426675782951322517839466068295341166312523499494484416780032924880733660495927927221504447378266904045003944382417783781642057433423347481849160793481474616003587946060027523241896077686978623267058186260781024153285027923142570075278705376760876013529163356015209610691278544633294964497461270436700134440304840471687834594129202420211942095225155650602945407895784178185250148897009655968684941887083810167919972502295024370867416070818122826114212923512479202349002079117748193498392680734596471 * (1 - τ) ^ 14
    + 323079256693927611254256258866764438657386238968176624294409444245310429264830352181656275676926959911925461310615327476867886662011380910536377286547543013501852109341163530848299473944883751349118943351757687988801170425734691889747174830435393183233665086518983983133324293132882969029540615652386407826013541423059442193735787387833587652318572335449203839952697272559074536000059832232215543954168438075071811312942999073711484347480339473824873587263335120056613315477244175992189115726664596250146718698910972697785105426750350335457180185696228549139874183694746491627364634171186699379769567094795686624576553890709456558944922820590981363521091820005798976057869481377943780986996785361469192942 * τ * (1 - τ) ^ 13
    + 4502795937260905261383239986797815320754248095591227027859290187632414899965675191336017294669040484151896943601414818345233246712727519671006496256868549067141600176522648355345083582835487621522318802829480818331685560776636594317310694671859547898842586949742258444619085007929140093021448696340647026495818559186836250861175351439648156026110628889192432898542910175561007186774680928853513936202645976154618197589936096024504745554008874396685970053794995625732709720953812193881496500746276528632947494523753622084594614203374440852271174072077929730506460396154291155930053047367765358813257125426301496411286186333812107369000711719268413254418542310272200696762178159698534317393498392680734596471 * τ ^ 2 * (1 - τ) ^ 12
    + 28947639254680080730436403849371431369799673728345738444125764485699333443641042238480253463506062661183486708917886278373434875689636791524144247731080297894255579026374552620226020043154338036283125748986965257166658779931159102976031073737307392109143171305656663827706498597077346627142006293246754146146017651965670092729528530867660133970798710848281437187724695420492279911438491167292481698431086465247023124002468670711657021340627343547974180960938535776791738917775360317286430175561291782563078482751296047791803447966864760761041485578962928559855857762176558809655246742563594539069517909204763417547639452162589915885284349077734355659583066297147118779906657680399708284600000000000000000000 * τ ^ 3 * (1 - τ) ^ 11
    + 113459233132074944714811001420004949075008317273471259524591536693149384531824702774657397570715665423260297750223726792256818556945670977541850633235864271648976178256916292784265801764524493471178311555623430253447593852354257425964894825838210928966420309374909313057253722507361554072148991016364961225415169694550955692438378257861234817749795368488647060378457747738796739865241621449515924992211193629163918750035760531646290878838923699409507707645741400090371770509306156591812998781913837852831818658475699329896630968498198274320640955376815880276757146221806276323938027389330011876000616537318480553632381590337229707829138301570640506696059501593957204580000000000000000000000000000000000000000 * τ ^ 4 * (1 - τ) ^ 10
    + 302378802396209437688046182033966207459859076520113398543511881248280651712049263459798922160567617662196120875820042058929720465951833326238484950800928594716487540339559392314661302830111400598924524465574861353978880904927744708445468919037621877063201634125997739483989952667249753678323440283364301583052505094464221614851120611611097056212538336143505045611908112336690964125824966039899664161732730990767848541347265812697023319764649048018630033432374763309727673210522736898576776852069290204259260946016824451156902883205921779710381316950766300538854909629582961045428038127459249283216650063103041291812663702462935676639864411927130635000000000000000000000000000000000000000000000000000000000000 * τ ^ 5 * (1 - τ) ^ 9
    + 578566574250558309126940778981176739773294024219087297365395056795532270719094815831369595423768078794786409373531711410609002956769774907000686027551231066537869506034977877736375589860036360546043329085076893695193771266608454266593786813157801535342477942895269460143836379776946016006489319230481242592193243489590204831705352858649290042254873581046328890580038487966329597225971453071254338559035996920272164013021503367476382804397801396116034050214601592044121596985396595840370689171380104664371317391433752206674240795832023380359405423736101953961616854474818554954753086714048000810283537126270388708589809419658411125000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 6 * (1 - τ) ^ 8
    + 817614016404460920139678510943884160455630631007112150307045880219550880439673105519845047004811151382657345075665803751965494959526455114889752580736060379758412776318011752935182089657189940485034868810435172785874678058352440073176453417873887863858579102612899478611311391813894735721919089417190386470643709582039304931994456618323145675597786985732195430870221774458750669119913602542822898569500404374721558682107862439075259428906364854912682752912700731196978672026774866577656063475126719888742973369129734405626483605703097536921869686065964062610567465670682540030757191629707556856063218410610710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 7 * (1 - τ) ^ 7
    + 863988579936658980609022170842596265032192382721540575301529638067327022807963474943203253207598641935682546546449564494949201874174430401015408311466444830957554326323318298437306216304558348688465463301139655529519418608067919562744354128005766192295967900435368501470706923491625376235685010879104441949331056944036034157262907116747020851962659262809434379915990777623808681766323176465902761181229421473499998003540991413045803425021263343504730174734255934122028022991827407114690413165018624731231762577026238526155523377642505621339599685453711433259127917094182692987234258805981000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 8 * (1 - τ) ^ 6
    + 682668846164518156708309797559191269252423828951849862843344693757898243049970124404462642081839506986524998307055361587893904425405618620151363669074144840186430134642045945977762632249802868269780763129835094261326367479658332024234955380229188502692627270147080045595042390398600804276106848005358038937696455944176455389205152251414106566316355507637621358730650203350605033516889125866025481612025765908191698924843546219896372789917424820063074266867602742772907976258808824659550044508417172953872749458396928749450703422435703046981378545445824977114136303276550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 9 * (1 - τ) ^ 5
    + 398322755031280911913466733584161385824123503621898239375717812258556409301437953564257027982479605904060991093931617600982946283832524559979042259514671004494316757212925211648706895076886830416752472705182564089105861720951534619994898683245490964441044382421235778730601551444486058940094909803315171024921159455426851939876570544766614263642514848188029565843876757944421327781953872997119101872942312796238779298919212463489697400494819452066011440446815807475806612570839106175710402091226679574323816940479027458706739006741759537686789818653125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 10 * (1 - τ) ^ 4
    + 166809525118764581219906734575569351280278424593587917119591929266307270505301507108619892834672899418269948812707194856989305323202630579201026967099850224428722723297123669865392903909339952060747749196092213526480879211500856151794402924547089851161844809364152526425896769616901625461909388570293196375852266083683309732831729706795809814037022997707065196699556721540643359685614260589323072756076572569134474869804970460551552152712616764792105064492316118157165188984250019852295893524103932280966196905413911071204261741875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 11 * (1 - τ) ^ 3
    + 47475465806833428183367766722221322157245114182421111297854703581548833940230392548489269270137095645677721985797494524057365006299220051615938077080919513514167724248658219949106899481569804170619607460048746083605613529529509357943543612563630624139513167119966027638275194572755522533346176272814962044284012667198872760073051321630119543302712829639380627289134823305870749755547898807415190060639252895530625866691912675760811752115837485480488546711005501429555463212942076123869104279028746114530159862500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 12 * (1 - τ) ^ 2
    + 8229828128223572087958471953345603582065394793844223589968456870644418697200637622694728025634863641220891401782371146083655487862530314640956754285388717156306778345575477640278202309419658406083582233800779136198436773346796594371460821867619752858045456817812801145123244374826680050503409497026312918390397190273060459379127185417362041007563785236733421033644646578655982720436829803093684322381646794638890341511714974564162279014249079127289081064061114975698284073668854154880826875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 13 * (1 - τ)
    + 656180849481035271918091825125903070819435122178327807759209837473004533367921263997107374084521378026270064074505460844137747369700806048782852781301439445047359827248581074188872750366639586219454825960949637737917727120379277588075759512498211948833929167116848285160420854921228652434271974790874825852160202334959081188932713916059260461050560727550438463935034517206990228683922871091737691295032500514982653143354634781335712236859703911202217426609443571269234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * τ ^ 14

theorem P6b_certificate (τ : ℝ) :
    (P6b_denominator : ℝ) * (Hlo (affine x6 m6 τ) - (139000)) = P6b_rhs τ := by
  rw [Hlo_affine]
  norm_num [P6b_denominator, P6b_rhs, Hxy, qRe, qIm, x6, m6] <;> ring

theorem P6b_rhs_nonneg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P6b_rhs τ := by
  have h₀ : 0 ≤ τ := hτ.1
  have h₁ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  dsimp [P6b_rhs]
  positivity

theorem P6b_lower (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (139000) ≤ Hlo (affine x6 m6 τ) := by
  have h : 0 ≤ (P6b_denominator : ℝ) * (Hlo (affine x6 m6 τ) - (139000)) := by
    rw [P6b_certificate]
    exact P6b_rhs_nonneg τ hτ
  norm_num [P6b_denominator] at h
  nlinarith only [h]

theorem P6b_positive (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < Hlo (affine x6 m6 τ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < (139000)) (P6b_lower τ hτ)

/-- Turn a uniformly positive affine segment into a path in the physical plane. -/
theorem joinedIn_of_Hlo_affine_pos (w₀ w₁ : ℂ)
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < Hlo (affine w₀ w₁ τ)) :
    JoinedIn (Omega f) (scale w₀) (scale w₁) := by
  apply JoinedIn.ofLine (f := fun τ : ℝ => scale (affine w₀ w₁ τ))
  · exact (show Continuous (fun τ : ℝ => scale (affine w₀ w₁ τ)) from by
      dsimp [scale, affine]
      fun_prop).continuousOn
  · norm_num [scale, affine] <;> ring
  · norm_num [scale, affine] <;> ring
  · rintro _ ⟨τ, hτ, rfl⟩
    exact Hlo_pos_mem _ (h τ hτ)

/-- Both entire rational-centre polylines, without any S4 or S5 admission. -/
theorem scaled_polylines :
    JoinedIn (Omega f) (scale wq) (scale m3) ∧
      JoinedIn (Omega f) (scale wq) (scale m6) := by
  constructor
  · exact (joinedIn_of_Hlo_affine_pos wq x3 P3a_positive).trans
      (joinedIn_of_Hlo_affine_pos x3 m3 P3b_positive)
  · exact (joinedIn_of_Hlo_affine_pos wq x6 P6a_positive).trans
      (joinedIn_of_Hlo_affine_pos x6 m6 P6b_positive)

/-- The relative connected-component bridge, using the confirmed Mathlib API. -/
theorem mem_component_of_joined {x y : ℂ} (h : JoinedIn (Omega f) x y) :
    y ∈ connectedComponentIn (Omega f) x := by
  rcases h with ⟨γ, hγ⟩
  have hc := (isConnected_range γ.continuous).isPreconnected
  apply hc.subset_connectedComponentIn
    (show x ∈ Set.range γ from ⟨0, γ.source⟩)
    (show Set.range γ ⊆ Omega f from ?_)
    (show y ∈ Set.range γ from ⟨1, γ.target⟩)
  rintro _ ⟨τ, rfl⟩
  exact hγ τ

/-- Conditional assembly only: these THREE endpoint hypotheses remain to be
provided. This statement deliberately does not use the mandated theorem's name. -/
theorem s5_of_endpoint_joins (zs b₃ b₆ : ℂ)
    (hstart : JoinedIn (Omega f) zs (scale wq))
    (hend₃ : JoinedIn (Omega f) (scale m3) b₃)
    (hend₆ : JoinedIn (Omega f) (scale m6) b₆) :
    b₃ ∈ connectedComponentIn (Omega f) zs ∧
      b₆ ∈ connectedComponentIn (Omega f) zs := by
  exact ⟨mem_component_of_joined ((hstart.trans scaled_polylines.1).trans hend₃),
    mem_component_of_joined ((hstart.trans scaled_polylines.2).trans hend₆)⟩

/-! ### The coefficients of `Q` -/

def p1 : ℂ := 23013813 / 32000 - (81 / 12500000) * Complex.I
def p2 : ℂ := 9 / 5000000 + (551827 / 800) * Complex.I
def p3 : ℂ := -329507 / 1600 - (1 / 10 ^ 6) * Complex.I
def p4 : ℂ := 329507 / (16 * 10 ^ 14) - (1 / 10 ^ 18) * Complex.I
def p5 : ℂ := -9 / (5 * 10 ^ 42) + (551827 / (8 * 10 ^ 38)) * Complex.I
def p6 : ℂ := -23013813 / (32 * 10 ^ 63) - (81 / (125 * 10 ^ 65)) * Complex.I

theorem Q_eval (w : ℂ) :
    Q.eval w = w ^ 7 + p6 * w ^ 6 + p5 * w ^ 5 + p4 * w ^ 4 + p3 * w ^ 3 + p2 * w ^ 2 + p1 * w := by
  simp only [Q, P, G, E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  norm_num [a, b, c, A, B, Cconst, t, s, p1, p2, p3, p4, p5, p6, Complex.conj_ofNat]
  ring

theorem F_eval (z : ℂ) :
    F.eval z = z ^ 7 - 1
      + (ε : ℂ) ^ 6 * p1 * z + (ε : ℂ) ^ 5 * p2 * z ^ 2 + (ε : ℂ) ^ 4 * p3 * z ^ 3
      + (ε : ℂ) ^ 3 * p4 * z ^ 4 + (ε : ℂ) ^ 2 * p5 * z ^ 5 + (ε : ℂ) * p6 * z ^ 6 := by
  simp only [F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  norm_num [a, b, c, A, B, Cconst, t, s, ε, p1, p2, p3, p4, p5, p6, Complex.conj_ofNat]
  ring

/-! ### Norm helpers -/

theorem norm_le_of_normSq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : Complex.normSq z ≤ r ^ 2) :
    ‖z‖ ≤ r := by
  nlinarith [Complex.sq_norm z, norm_nonneg z]

theorem normSq_le_of_norm_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) : Complex.normSq z ≤ r ^ 2 := by
  nlinarith [Complex.sq_norm z, norm_nonneg z]

theorem norm_p1 : ‖p1‖ ≤ 720 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p1, Complex.normSq_apply])

theorem norm_p2 : ‖p2‖ ≤ 690 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p2, Complex.normSq_apply])

theorem norm_p3 : ‖p3‖ ≤ 206 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p3, Complex.normSq_apply])

theorem norm_p4 : ‖p4‖ ≤ 1 / 10 ^ 9 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p4, Complex.normSq_apply])

theorem norm_p5 : ‖p5‖ ≤ 1 / 10 ^ 30 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p5, Complex.normSq_apply])

theorem norm_p6 : ‖p6‖ ≤ 1 / 10 ^ 55 :=
  norm_le_of_normSq_le (by norm_num) (by norm_num [p6, Complex.normSq_apply])

/-! ### The positive sector -/

/-- The sector estimate of §4: if `x` sits within `1/10` of a unit seventh root of unity
and has modulus at most `101/100`, then `Hlo (8x) > 0`. -/
theorem Hlo_sector_pos (x u : ℂ) (hu : ‖u‖ = 1) (hu7 : u ^ 7 = 1)
    (hxu : ‖x - u‖ ≤ 1 / 10) (hx : ‖x‖ ≤ 101 / 100) :
    0 < Hlo (8 * x) := by
  have hn0 : (0:ℝ) ≤ ‖x‖ := norm_nonneg x
  have hpow : ∀ k : ℕ, ‖x‖ ^ k ≤ (101 / 100 : ℝ) ^ k := fun k => pow_le_pow_left₀ hn0 hx k
  -- the telescoping factorisation
  have hfac : x ^ 7 - 1 = (x - u) *
      (x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2 + x ^ 3 * u ^ 3 + x ^ 2 * u ^ 4 + x * u ^ 5 + u ^ 6) := by
    have h1 : (1 : ℂ) = u ^ 7 := hu7.symm
    rw [h1]; ring
  have e6 : ‖x ^ 6‖ = ‖x‖ ^ 6 := norm_pow x 6
  have e5 : ‖x ^ 5 * u‖ = ‖x‖ ^ 5 := by rw [norm_mul, norm_pow, hu, mul_one]
  have e4 : ‖x ^ 4 * u ^ 2‖ = ‖x‖ ^ 4 := by rw [norm_mul, norm_pow, norm_pow, hu, one_pow, mul_one]
  have e3 : ‖x ^ 3 * u ^ 3‖ = ‖x‖ ^ 3 := by rw [norm_mul, norm_pow, norm_pow, hu, one_pow, mul_one]
  have e2 : ‖x ^ 2 * u ^ 4‖ = ‖x‖ ^ 2 := by rw [norm_mul, norm_pow, norm_pow, hu, one_pow, mul_one]
  have e1 : ‖x * u ^ 5‖ = ‖x‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
  have e0 : ‖u ^ 6‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hsum : ‖x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2 + x ^ 3 * u ^ 3 + x ^ 2 * u ^ 4 + x * u ^ 5
      + u ^ 6‖ ≤ 7214 / 1000 := by
    have t1 := norm_add_le (x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2 + x ^ 3 * u ^ 3 + x ^ 2 * u ^ 4
      + x * u ^ 5) (u ^ 6)
    have t2 := norm_add_le (x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2 + x ^ 3 * u ^ 3 + x ^ 2 * u ^ 4)
      (x * u ^ 5)
    have t3 := norm_add_le (x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2 + x ^ 3 * u ^ 3) (x ^ 2 * u ^ 4)
    have t4 := norm_add_le (x ^ 6 + x ^ 5 * u + x ^ 4 * u ^ 2) (x ^ 3 * u ^ 3)
    have t5 := norm_add_le (x ^ 6 + x ^ 5 * u) (x ^ 4 * u ^ 2)
    have t6 := norm_add_le (x ^ 6) (x ^ 5 * u)
    have b6 := hpow 6; have b5 := hpow 5; have b4 := hpow 4
    have b3 := hpow 3; have b2 := hpow 2; have b1 := hpow 1
    have hb1 : ‖x‖ ^ 1 = ‖x‖ := pow_one _
    have : ((101:ℝ)/100) ^ 6 + (101/100:ℝ) ^ 5 + (101/100:ℝ) ^ 4 + (101/100:ℝ) ^ 3
        + (101/100:ℝ) ^ 2 + (101/100:ℝ) ^ 1 + 1 ≤ 7214 / 1000 := by norm_num
    linarith
  have hx7 : ‖x ^ 7 - 1‖ ≤ 7214 / 10000 := by
    rw [hfac, norm_mul]
    have := mul_le_mul hxu hsum (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 10)
    linarith
  have hre7 : (2786 / 10000 : ℝ) ≤ (x ^ 7).re := by
    have h1 : |(x ^ 7 - 1).re| ≤ ‖x ^ 7 - 1‖ := Complex.abs_re_le_norm _
    have h2 : (x ^ 7 - 1).re = (x ^ 7).re - 1 := by simp
    rw [h2, abs_le] at h1
    linarith [h1.1, h1.2]
  -- the low-order tail
  have htk : ∀ (z : ℂ) (k : ℕ) (U : ℝ), ‖z‖ ≤ U → 0 ≤ U →
      ‖z * (8 * x) ^ k‖ ≤ U * 8 ^ k * (101 / 100 : ℝ) ^ k := by
    intro z k U hU hU0
    rw [norm_mul, norm_pow, norm_mul]
    have : ‖(8:ℂ)‖ = 8 := by simp
    rw [this, mul_pow]
    have h1 : ‖x‖ ^ k ≤ (101/100:ℝ) ^ k := hpow k
    have h2 : (0:ℝ) ≤ (8:ℝ) ^ k := by positivity
    calc ‖z‖ * (8 ^ k * ‖x‖ ^ k) ≤ U * (8 ^ k * (101/100:ℝ) ^ k) := by
          apply mul_le_mul hU (by nlinarith) (by positivity) hU0
      _ = U * 8 ^ k * (101/100:ℝ) ^ k := by ring
  have k1 := htk p1 1 720 norm_p1 (by norm_num)
  have k2 := htk p2 2 690 norm_p2 (by norm_num)
  have k3 := htk p3 3 206 norm_p3 (by norm_num)
  have k4 := htk p4 4 (1/10^9) norm_p4 (by norm_num)
  have k5 := htk p5 5 (1/10^30) norm_p5 (by norm_num)
  have k6 := htk p6 6 (1/10^55) norm_p6 (by norm_num)
  have htail : ‖p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4 + p3 * (8*x) ^ 3
      + p2 * (8*x) ^ 2 + p1 * (8*x)‖ ≤ 159534 := by
    have t1 := norm_add_le (p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4 + p3 * (8*x) ^ 3
      + p2 * (8*x) ^ 2) (p1 * (8*x))
    have t2 := norm_add_le (p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4 + p3 * (8*x) ^ 3)
      (p2 * (8*x) ^ 2)
    have t3 := norm_add_le (p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4) (p3 * (8*x) ^ 3)
    have t4 := norm_add_le (p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5) (p4 * (8*x) ^ 4)
    have t5 := norm_add_le (p6 * (8*x) ^ 6) (p5 * (8*x) ^ 5)
    have hp1 : ‖p1 * (8 * x)‖ ≤ 720 * 8 ^ 1 * (101/100:ℝ) ^ 1 := by
      simpa using k1
    have hnum : (720:ℝ) * 8 ^ 1 * (101/100:ℝ) ^ 1 + 690 * 8 ^ 2 * (101/100:ℝ) ^ 2
        + 206 * 8 ^ 3 * (101/100:ℝ) ^ 3 + (1/10^9 : ℝ) * 8 ^ 4 * (101/100:ℝ) ^ 4
        + (1/10^30 : ℝ) * 8 ^ 5 * (101/100:ℝ) ^ 5
        + (1/10^55 : ℝ) * 8 ^ 6 * (101/100:ℝ) ^ 6 ≤ 159534 := by norm_num
    linarith
  -- assemble
  have hQ : Q.eval (8 * x) = (8 * x) ^ 7 + (p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4
      + p3 * (8*x) ^ 3 + p2 * (8*x) ^ 2 + p1 * (8*x)) := by
    rw [Q_eval]; ring
  set T : ℂ := p6 * (8*x) ^ 6 + p5 * (8*x) ^ 5 + p4 * (8*x) ^ 4 + p3 * (8*x) ^ 3
    + p2 * (8*x) ^ 2 + p1 * (8*x) with hT
  have hbig : ((8 * x) ^ 7).re = 8 ^ 7 * (x ^ 7).re := by
    have h : (8 * x) ^ 7 = (((8:ℝ) ^ 7 : ℝ) : ℂ) * x ^ 7 := by push_cast; ring
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hReQ : (424732 : ℝ) ≤ (Q.eval (8 * x)).re := by
    have h1 : (Q.eval (8 * x)).re = ((8 * x) ^ 7).re + T.re := by rw [hQ]; simp
    have h2 : |T.re| ≤ ‖T‖ := Complex.abs_re_le_norm _
    rw [abs_le] at h2
    rw [h1, hbig]
    nlinarith [h2.1, htail, hre7]
  have hnormQ : ‖Q.eval (8 * x)‖ ≤ 2410000 := by
    have h1 : ‖Q.eval (8 * x)‖ ≤ ‖(8 * x) ^ 7‖ + ‖T‖ := by rw [hQ]; exact norm_add_le _ _
    have h2 : ‖(8 * x) ^ 7‖ = 8 ^ 7 * ‖x‖ ^ 7 := by
      rw [norm_pow, norm_mul]
      have : ‖(8:ℂ)‖ = 8 := by simp
      rw [this, mul_pow]
    have h3 : ‖x‖ ^ 7 ≤ (101/100:ℝ) ^ 7 := hpow 7
    have h4 : (8:ℝ) ^ 7 * (101/100:ℝ) ^ 7 + 159534 ≤ 2410000 := by norm_num
    nlinarith [htail]
  have hnsq : Complex.normSq (Q.eval (8 * x)) ≤ 2410000 ^ 2 := normSq_le_of_norm_le hnormQ
  have hHdef : Hlo (8 * x) = 7 * (ε:ℝ) + (Q.eval (8 * x)).re
      - (ε:ℝ) ^ 7 / 2 * Complex.normSq (Q.eval (8 * x)) := rfl
  have heps : (ε:ℝ) = 1 / 10 ^ 12 := by norm_num [ε, s]
  have hnsq0 : (0:ℝ) ≤ Complex.normSq (Q.eval (8 * x)) := Complex.normSq_nonneg _
  rw [hHdef, heps]
  nlinarith [hReQ, hnsq, hnsq0]

/-! ### The two unit seventh roots of unity and the rational anchors -/

def u3 : ℂ := Complex.exp (6 * (Real.pi : ℂ) * Complex.I / 7)
def u6 : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 7)

theorem u3_eq : u3 = Complex.exp (((6 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
  unfold u3; congr 1; push_cast; ring

theorem u6_eq : u6 = Complex.exp (((-2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
  unfold u6; congr 1; push_cast; ring

theorem u3_norm : ‖u3‖ = 1 := by rw [u3_eq]; exact Complex.norm_exp_ofReal_mul_I _
theorem u6_norm : ‖u6‖ = 1 := by rw [u6_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem u3_re : u3.re = Real.cos (6 * Real.pi / 7) := by
  rw [u3_eq]; exact Complex.exp_ofReal_mul_I_re _
theorem u3_im : u3.im = Real.sin (6 * Real.pi / 7) := by
  rw [u3_eq]; exact Complex.exp_ofReal_mul_I_im _
theorem u6_re : u6.re = Real.cos (-2 * Real.pi / 7) := by
  rw [u6_eq]; exact Complex.exp_ofReal_mul_I_re _
theorem u6_im : u6.im = Real.sin (-2 * Real.pi / 7) := by
  rw [u6_eq]; exact Complex.exp_ofReal_mul_I_im _

theorem u3_pow7 : u3 ^ 7 = 1 := by
  have h : u3 ^ (7 : ℕ) = Complex.exp ((7 : ℕ) * (6 * (Real.pi : ℂ) * Complex.I / 7)) :=
    (Complex.exp_nat_mul _ 7).symm
  rw [h]
  exact Complex.exp_eq_one_iff.mpr ⟨3, by push_cast; ring⟩

theorem u6_pow7 : u6 ^ 7 = 1 := by
  have h : u6 ^ (7 : ℕ) = Complex.exp ((7 : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I / 7)) :=
    (Complex.exp_nat_mul _ 7).symm
  rw [h]
  exact Complex.exp_eq_one_iff.mpr ⟨-1, by push_cast; ring⟩

/-! ### Rational Taylor enclosures for `cos` and `sin` on `[0,1]` -/

theorem cos_enclosure {x lo hi : ℝ} (h0 : 0 ≤ lo) (hlo : lo ≤ x) (hhi : x ≤ hi) (h1 : hi ≤ 1) :
    1 - hi ^ 2 / 2 - hi ^ 4 * (5 / 96) ≤ Real.cos x ∧
      Real.cos x ≤ 1 - lo ^ 2 / 2 + hi ^ 4 * (5 / 96) := by
  have hx0 : 0 ≤ x := le_trans h0 hlo
  have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.cos_bound hx1
  have hax : |x| = x := abs_of_nonneg hx0
  rw [hax, abs_le] at hb
  have h2 : x ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hx0 hhi 2
  have h2' : lo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hlo 2
  have h4 : x ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hx0 hhi 4
  exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

theorem sin_enclosure {x lo hi : ℝ} (h0 : 0 ≤ lo) (hlo : lo ≤ x) (hhi : x ≤ hi) (h1 : hi ≤ 1) :
    lo - hi ^ 3 / 6 - hi ^ 4 * (5 / 96) ≤ Real.sin x ∧
      Real.sin x ≤ hi - lo ^ 3 / 6 + hi ^ 4 * (5 / 96) := by
  have hx0 : 0 ≤ x := le_trans h0 hlo
  have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := (Real.sin_bound hx1).trans (show |x| ^ 5 / 100 ≤ |x| ^ 4 * (5 / 96) by
    have h54 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (show 4 ≤ 5 by norm_num)
    have h40 := pow_nonneg (abs_nonneg x) 4
    linarith)
  have hax : |x| = x := abs_of_nonneg hx0
  rw [hax, abs_le] at hb
  have h3 : x ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hx0 hhi 3
  have h3' : lo ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h0 hlo 3
  have h4 : x ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hx0 hhi 4
  exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

theorem pi_div7_lo : (3141592 / 7000000 : ℝ) ≤ Real.pi / 7 := by
  have h := Real.pi_gt_d6
  norm_num at h ⊢
  linarith

theorem pi_div7_hi : Real.pi / 7 ≤ 3141593 / 7000000 := by
  have h := Real.pi_lt_d6
  norm_num at h ⊢
  linarith

theorem two_pi_div7_lo : (3141592 / 3500000 : ℝ) ≤ 2 * Real.pi / 7 := by
  have h := Real.pi_gt_d6
  norm_num at h ⊢
  linarith

theorem two_pi_div7_hi : 2 * Real.pi / 7 ≤ 3141593 / 3500000 := by
  have h := Real.pi_lt_d6
  norm_num at h ⊢
  linarith

theorem cos_6pi7 : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
  have h : 6 * Real.pi / 7 = Real.pi - Real.pi / 7 := by ring
  rw [h, Real.cos_pi_sub]

theorem sin_6pi7 : Real.sin (6 * Real.pi / 7) = Real.sin (Real.pi / 7) := by
  have h : 6 * Real.pi / 7 = Real.pi - Real.pi / 7 := by ring
  rw [h, Real.sin_pi_sub]

theorem cos_neg2pi7 : Real.cos (-2 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
  have h : -2 * Real.pi / 7 = -(2 * Real.pi / 7) := by ring
  rw [h, Real.cos_neg]

theorem sin_neg2pi7 : Real.sin (-2 * Real.pi / 7) = -Real.sin (2 * Real.pi / 7) := by
  have h : -2 * Real.pi / 7 = -(2 * Real.pi / 7) := by ring
  rw [h, Real.sin_neg]

/-! ### The two rational anchors -/

theorem anchor3 : ‖m3 / 8 - u3‖ ≤ 1 / 10 := by
  obtain ⟨hc1, hc2⟩ := cos_enclosure (lo := (3141592 / 7000000 : ℝ)) (hi := 3141593 / 7000000)
    (by norm_num) pi_div7_lo pi_div7_hi (by norm_num)
  obtain ⟨hs1, hs2⟩ := sin_enclosure (lo := (3141592 / 7000000 : ℝ)) (hi := 3141593 / 7000000)
    (by norm_num) pi_div7_lo pi_div7_hi (by norm_num)
  refine norm_le_of_normSq_le (by norm_num) ?_
  have hmr : (m3 / 8).re = -720775094321935300989 / (8 * 10 ^ 20) := by
    norm_num [m3, Complex.div_re, Complex.normSq_apply]
  have hmi : (m3 / 8).im = 347106991294046496381 / (8 * 10 ^ 20) := by
    norm_num [m3, Complex.div_im, Complex.normSq_apply]
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, u3_re, u3_im, cos_6pi7, sin_6pi7,
    hmr, hmi]
  norm_num at hc1 hc2 hs1 hs2 ⊢
  nlinarith [hc1, hc2, hs1, hs2]

theorem anchor6 : ‖m6 / 8 - u6‖ ≤ 1 / 10 := by
  obtain ⟨hc1, hc2⟩ := cos_enclosure (lo := (3141592 / 3500000 : ℝ)) (hi := 3141593 / 3500000)
    (by norm_num) two_pi_div7_lo two_pi_div7_hi (by norm_num)
  obtain ⟨hs1, hs2⟩ := sin_enclosure (lo := (3141592 / 3500000 : ℝ)) (hi := 3141593 / 3500000)
    (by norm_num) two_pi_div7_lo two_pi_div7_hi (by norm_num)
  refine norm_le_of_normSq_le (by norm_num) ?_
  have hmr : (m6 / 8).re = 498791841486986824420 / (8 * 10 ^ 20) := by
    norm_num [m6, Complex.div_re, Complex.normSq_apply]
  have hmi : (m6 / 8).im = -625465185974423846967 / (8 * 10 ^ 20) := by
    norm_num [m6, Complex.div_im, Complex.normSq_apply]
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, u6_re, u6_im, cos_neg2pi7,
    sin_neg2pi7, hmr, hmi]
  norm_num at hc1 hc2 hs1 hs2 ⊢
  nlinarith [hc1, hc2, hs1, hs2]

theorem norm_m3_div8 : ‖m3 / 8‖ ≤ 101 / 100 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [m3, Complex.normSq_apply, Complex.div_re, Complex.div_im])

theorem norm_m6_div8 : ‖m6 / 8‖ ≤ 101 / 100 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [m6, Complex.normSq_apply, Complex.div_re, Complex.div_im])

/-! ### Roots of `F` have modulus at most `101/100` -/

theorem rho_lt_one : (ρ : ℝ) < 1 := by norm_num [ρ, s]
theorem rho_ne_zeroC : ((ρ : ℚ) : ℂ) ≠ 0 := by
  have h : (ρ : ℚ) ≠ 0 := by norm_num [ρ, s]
  exact_mod_cast h
theorem eps_normC : ‖((ε : ℚ) : ℂ)‖ = (ε : ℝ) := by
  rw [Complex.norm_ratCast, abs_of_pos epsilon_pos]

theorem F_root_eq (z : ℂ) (hz : F.eval z = 0) :
    z ^ 7 = 1 - ((ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2 + (ε:ℂ) ^ 4 * p3 * z ^ 3
      + (ε:ℂ) ^ 3 * p4 * z ^ 4 + (ε:ℂ) ^ 2 * p5 * z ^ 5 + (ε:ℂ) * p6 * z ^ 6) := by
  have h := F_eval z
  rw [hz] at h
  linear_combination -h

theorem root_norm_le (z : ℂ) (hz : F.eval z = 0) : ‖z‖ ≤ 101 / 100 := by
  by_contra hcon
  push_neg at hcon
  have hr1 : (1 : ℝ) ≤ ‖z‖ := by linarith
  have hr0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hpk : ∀ k : ℕ, k ≤ 6 → ‖z‖ ^ k ≤ ‖z‖ ^ 6 := fun k hk => pow_le_pow_right₀ hr1 hk
  have key := F_root_eq z hz
  have hterm : ∀ (j : ℕ) (pk : ℂ) (U : ℝ) (k : ℕ), ‖pk‖ ≤ U → 0 ≤ U → k ≤ 6 →
      (ε:ℝ) ^ j * U ≤ 1 / 10 ^ 45 → ‖(ε:ℂ) ^ j * pk * z ^ k‖ ≤ (1 / 10 ^ 45) * ‖z‖ ^ 6 := by
    intro j pk U k hU hU0 hk hnum
    rw [norm_mul, norm_mul, norm_pow, eps_normC, norm_pow]
    have h1 : (ε:ℝ) ^ j * ‖pk‖ ≤ (ε:ℝ) ^ j * U := by
      have : (0:ℝ) ≤ (ε:ℝ) ^ j := pow_nonneg (le_of_lt epsilon_pos) j
      nlinarith
    have h2 : ‖z‖ ^ k ≤ ‖z‖ ^ 6 := hpk k hk
    have h3 : (0:ℝ) ≤ ‖z‖ ^ k := by positivity
    have h4 : (0:ℝ) ≤ (ε:ℝ) ^ j * ‖pk‖ := mul_nonneg (pow_nonneg (le_of_lt epsilon_pos) j) (norm_nonneg pk)
    nlinarith [norm_nonneg pk]
  have heps : (ε:ℝ) = 1 / 10 ^ 12 := by norm_num [ε, s]
  have b1 := hterm 6 p1 720 1 norm_p1 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have b2 := hterm 5 p2 690 2 norm_p2 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have b3 := hterm 4 p3 206 3 norm_p3 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have b4 := hterm 3 p4 (1/10^9) 4 norm_p4 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have b5 := hterm 2 p5 (1/10^30) 5 norm_p5 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have b6 := hterm 1 p6 (1/10^55) 6 norm_p6 (by norm_num) (by norm_num) (by rw [heps]; norm_num)
  have hb6 : ‖(ε:ℂ) * p6 * z ^ 6‖ ≤ (1 / 10 ^ 45) * ‖z‖ ^ 6 := by simpa using b6
  have t1 := norm_add_le ((ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2 + (ε:ℂ) ^ 4 * p3 * z ^ 3
    + (ε:ℂ) ^ 3 * p4 * z ^ 4 + (ε:ℂ) ^ 2 * p5 * z ^ 5) ((ε:ℂ) * p6 * z ^ 6)
  have t2 := norm_add_le ((ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2 + (ε:ℂ) ^ 4 * p3 * z ^ 3
    + (ε:ℂ) ^ 3 * p4 * z ^ 4) ((ε:ℂ) ^ 2 * p5 * z ^ 5)
  have t3 := norm_add_le ((ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2 + (ε:ℂ) ^ 4 * p3 * z ^ 3)
    ((ε:ℂ) ^ 3 * p4 * z ^ 4)
  have t4 := norm_add_le ((ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2) ((ε:ℂ) ^ 4 * p3 * z ^ 3)
  have t5 := norm_add_le ((ε:ℂ) ^ 6 * p1 * z) ((ε:ℂ) ^ 5 * p2 * z ^ 2)
  have hb1 : ‖(ε:ℂ) ^ 6 * p1 * z‖ ≤ (1 / 10 ^ 45) * ‖z‖ ^ 6 := by simpa using b1
  have hsum : ‖(ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2 + (ε:ℂ) ^ 4 * p3 * z ^ 3
      + (ε:ℂ) ^ 3 * p4 * z ^ 4 + (ε:ℂ) ^ 2 * p5 * z ^ 5 + (ε:ℂ) * p6 * z ^ 6‖
      ≤ 6 * (1 / 10 ^ 45) * ‖z‖ ^ 6 := by linarith
  have hz7 : ‖z‖ ^ 7 ≤ 1 + 6 * (1 / 10 ^ 45) * ‖z‖ ^ 6 := by
    have h1 : ‖z ^ 7‖ = ‖z‖ ^ 7 := norm_pow z 7
    have h2 : ‖z ^ 7‖ ≤ ‖(1:ℂ)‖ + ‖(ε:ℂ) ^ 6 * p1 * z + (ε:ℂ) ^ 5 * p2 * z ^ 2
        + (ε:ℂ) ^ 4 * p3 * z ^ 3 + (ε:ℂ) ^ 3 * p4 * z ^ 4 + (ε:ℂ) ^ 2 * p5 * z ^ 5
        + (ε:ℂ) * p6 * z ^ 6‖ := by
      rw [key]
      exact norm_sub_le _ _
    rw [h1] at h2
    simp only [norm_one] at h2
    linarith
  have hr6 : (101/100:ℝ) ^ 6 ≤ ‖z‖ ^ 6 := pow_le_pow_left₀ (by norm_num) (le_of_lt hcon) 6
  nlinarith [hz7, hr6, hcon]

/-! ### Generic affine path in the physical plane -/

theorem joinedIn_affine_of_mem (z₀ z₁ : ℂ)
    (h : ∀ τ ∈ Set.Icc (0:ℝ) 1, z₀ + (τ : ℂ) * (z₁ - z₀) ∈ Omega f) :
    JoinedIn (Omega f) z₀ z₁ := by
  apply JoinedIn.ofLine (f := fun τ : ℝ => z₀ + (τ : ℂ) * (z₁ - z₀))
  · exact (show Continuous (fun τ : ℝ => z₀ + (τ : ℂ) * (z₁ - z₀)) from by fun_prop).continuousOn
  · norm_num
  · push_cast; ring
  · rintro _ ⟨τ, hτ, rfl⟩
    exact h τ hτ

/-! ### The scaled root direction -/

theorem F_eval_of_root {bj : ℂ} (hroot : f.IsRoot bj) : F.eval (bj / (ρ : ℂ)) = 0 := by
  have hρ0 : ((ρ:ℚ):ℂ) ≠ 0 := rho_ne_zeroC
  have h := f_eval_scale (bj / (ρ : ℂ))
  have hb : (ρ:ℂ) * (bj / (ρ:ℂ)) = bj := by field_simp
  rw [hb, show f.eval bj = 0 from hroot] at h
  rcases mul_eq_zero.mp h.symm with h3 | h3
  · exact absurd h3 (pow_ne_zero 7 hρ0)
  · exact h3

theorem zeta_norm_le {bj : ℂ} (hroot : f.IsRoot bj) : ‖bj / (ρ : ℂ)‖ ≤ 101 / 100 :=
  root_norm_le _ (F_eval_of_root hroot)

/-! ### The sector bridge -/

theorem bridge_sector (bj mj uj : ℂ)
    (hmu : ‖mj / 8 - uj‖ ≤ 1 / 10) (hmn : ‖mj / 8‖ ≤ 101 / 100)
    (hu : ‖uj‖ = 1) (hu7 : uj ^ 7 = 1)
    (hroot : f.IsRoot bj)
    (hnear : ‖bj - (ρ : ℂ) * uj‖ < (ρ : ℝ) / 10) :
    JoinedIn (Omega f) (scale mj) (8 * (ε : ℂ) * bj) := by
  have hρ0 : ((ρ:ℚ):ℂ) ≠ 0 := rho_ne_zeroC
  have hrp : (0:ℝ) < (ρ:ℝ) := rho_pos
  have hzn : ‖bj / (ρ:ℂ)‖ ≤ 101 / 100 := zeta_norm_le hroot
  have hzu : ‖bj / (ρ:ℂ) - uj‖ ≤ 1 / 10 := by
    have he : bj / (ρ:ℂ) - uj = (bj - (ρ:ℂ) * uj) / (ρ:ℂ) := by field_simp
    rw [he, norm_div, Complex.norm_ratCast, abs_of_pos hrp, div_le_iff₀ hrp]
    linarith [hnear]
  have hpath : JoinedIn (Omega f) (scale mj) (scale (8 * (bj / (ρ:ℂ)))) := by
    apply joinedIn_of_Hlo_affine_pos
    intro τ hτ
    have hx : affine mj (8 * (bj / (ρ:ℂ))) τ
        = 8 * (((1 - τ : ℝ) : ℂ) * (mj / 8) + ((τ : ℝ) : ℂ) * (bj / (ρ:ℂ))) := by
      simp only [affine]; push_cast; ring
    rw [hx]
    have n1 : ‖(((1 - τ : ℝ)) : ℂ)‖ = 1 - τ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
    have n2 : ‖((τ : ℝ) : ℂ)‖ = τ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    refine Hlo_sector_pos _ uj hu hu7 ?_ ?_
    · have hsp : ((1 - τ : ℝ) : ℂ) * (mj / 8) + ((τ : ℝ) : ℂ) * (bj / (ρ:ℂ)) - uj
          = ((1 - τ : ℝ) : ℂ) * (mj / 8 - uj) + ((τ : ℝ) : ℂ) * (bj / (ρ:ℂ) - uj) := by
        push_cast; ring
      rw [hsp]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, n1, n2]
      nlinarith [hmu, hzu, hτ.1, hτ.2, norm_nonneg (mj / 8 - uj), norm_nonneg (bj / (ρ:ℂ) - uj)]
    · refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, n1, n2]
      nlinarith [hmn, hzn, hτ.1, hτ.2, norm_nonneg (mj / 8), norm_nonneg (bj / (ρ:ℂ))]
  have hend : scale (8 * (bj / (ρ:ℂ))) = 8 * (ε : ℂ) * bj := by
    simp only [scale]; field_simp
  rwa [hend] at hpath

/-! ### The radial bridge -/

theorem bridge_radial (bj : ℂ) (hroot : f.IsRoot bj) :
    JoinedIn (Omega f) (8 * (ε : ℂ) * bj) bj := by
  have hρ0 : ((ρ:ℚ):ℂ) ≠ 0 := rho_ne_zeroC
  have hrp : (0:ℝ) < (ρ:ℝ) := rho_pos
  have hep : (0:ℝ) < (ε:ℝ) := epsilon_pos
  have heps : (ε:ℝ) = 1 / 10 ^ 12 := by norm_num [ε, s]
  have hFz : F.eval (bj / (ρ:ℂ)) = 0 := F_eval_of_root hroot
  have hzn : ‖bj / (ρ:ℂ)‖ ≤ 101 / 100 := zeta_norm_le hroot
  have hz7 := F_root_eq _ hFz
  apply joinedIn_affine_of_mem
  intro τ hτ
  set v : ℝ := 8 * (ε:ℝ) + τ * (1 - 8 * (ε:ℝ)) with hvdef
  have hvlo : 8 * (ε:ℝ) ≤ v := by rw [heps] at *; nlinarith [hτ.1, hτ.2]
  have hvhi : v ≤ 1 := by rw [heps] at *; nlinarith [hτ.1, hτ.2]
  have hv0 : (0:ℝ) < v := by rw [heps] at *; nlinarith [hτ.1, hτ.2]
  have hpt : 8 * (ε:ℂ) * bj + (τ:ℂ) * (bj - 8 * (ε:ℂ) * bj) = ((v : ℝ) : ℂ) * bj := by
    rw [hvdef]; push_cast; ring
  rw [hpt]
  -- transport to the model polynomial
  have hfv : f.eval (((v:ℝ):ℂ) * bj) = (ρ:ℂ) ^ 7 * F.eval (((v:ℝ):ℂ) * (bj / (ρ:ℂ))) := by
    rw [← f_eval_scale]; congr 1; field_simp
  have hid : F.eval (((v:ℝ):ℂ) * (bj / (ρ:ℂ))) = (((v:ℝ):ℂ) ^ 7 - 1)
      + ((ε:ℂ) ^ 6 * p1 * (bj / (ρ:ℂ)) * (((v:ℝ):ℂ) - ((v:ℝ):ℂ) ^ 7)
        + (ε:ℂ) ^ 5 * p2 * (bj / (ρ:ℂ)) ^ 2 * (((v:ℝ):ℂ) ^ 2 - ((v:ℝ):ℂ) ^ 7)
        + (ε:ℂ) ^ 4 * p3 * (bj / (ρ:ℂ)) ^ 3 * (((v:ℝ):ℂ) ^ 3 - ((v:ℝ):ℂ) ^ 7)
        + (ε:ℂ) ^ 3 * p4 * (bj / (ρ:ℂ)) ^ 4 * (((v:ℝ):ℂ) ^ 4 - ((v:ℝ):ℂ) ^ 7)
        + (ε:ℂ) ^ 2 * p5 * (bj / (ρ:ℂ)) ^ 5 * (((v:ℝ):ℂ) ^ 5 - ((v:ℝ):ℂ) ^ 7)
        + (ε:ℂ) * p6 * (bj / (ρ:ℂ)) ^ 6 * (((v:ℝ):ℂ) ^ 6 - ((v:ℝ):ℂ) ^ 7)) := by
    rw [F_eval]
    linear_combination (((v:ℝ):ℂ)) ^ 7 * hz7
  have hvC : ∀ k : ℕ, k ≤ 7 → ‖((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7‖ ≤ v ^ k := by
    intro k hk
    have h : ((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7 = (((v ^ k - v ^ 7 : ℝ)) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : v ^ 7 ≤ v ^ k := pow_le_pow_of_le_one (le_of_lt hv0) hvhi hk
    have h2 : (0:ℝ) ≤ v ^ 7 := by positivity
    constructor <;> nlinarith
  have hepsv : ∀ j k : ℕ, j + k = 7 → (ε:ℝ) ^ j * v ^ k ≤ v ^ 7 / 8 ^ j := by
    intro j k hjk
    have h80 : (0:ℝ) ≤ 8 * (ε:ℝ) := by linarith
    have h1 : (8 * (ε:ℝ)) ^ j ≤ v ^ j := pow_le_pow_left₀ h80 hvlo j
    have h2 : (8 * (ε:ℝ)) ^ j = 8 ^ j * (ε:ℝ) ^ j := mul_pow 8 _ j
    have h3 : (0:ℝ) < v ^ k := by positivity
    have h4 : v ^ 7 = v ^ j * v ^ k := by rw [← pow_add, hjk]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (8:ℝ) ^ j), h4]
    nlinarith [h1, h2, h3]
  have hT : ∀ (j k : ℕ) (pk : ℂ) (U : ℝ), ‖pk‖ ≤ U → 0 ≤ U → k ≤ 6 → j + k = 7 →
      ‖(ε:ℂ) ^ j * pk * (bj / (ρ:ℂ)) ^ k * (((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7)‖
        ≤ U * (107 / 100 : ℝ) * (v ^ 7 / 8 ^ j) := by
    intro j k pk U hU hU0 hk hjk
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, eps_normC]
    have c1 : ‖bj / (ρ:ℂ)‖ ^ k ≤ (107 / 100 : ℝ) := by
      calc ‖bj / (ρ:ℂ)‖ ^ k ≤ (101/100:ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hzn k
        _ ≤ (101/100:ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hk
        _ ≤ 107 / 100 := by norm_num
    have c2 : ‖((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7‖ ≤ v ^ k := hvC k (by omega)
    have c3 : (ε:ℝ) ^ j * v ^ k ≤ v ^ 7 / 8 ^ j := hepsv j k hjk
    have c4 : (0:ℝ) ≤ (ε:ℝ) ^ j := pow_nonneg (le_of_lt hep) j
    have c5 : (0:ℝ) ≤ ‖bj / (ρ:ℂ)‖ ^ k := by positivity
    have c6 : (0:ℝ) ≤ ‖((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7‖ := norm_nonneg _
    have c7 : (0:ℝ) ≤ v ^ k := by positivity
    have c8 : (0:ℝ) ≤ ‖pk‖ := norm_nonneg pk
    calc (ε:ℝ) ^ j * ‖pk‖ * ‖bj / (ρ:ℂ)‖ ^ k * ‖((v:ℝ):ℂ) ^ k - ((v:ℝ):ℂ) ^ 7‖
        ≤ (ε:ℝ) ^ j * U * (107/100 : ℝ) * v ^ k := by
          apply mul_le_mul (mul_le_mul (by nlinarith) c1 c5 (by nlinarith)) c2 c6 (by nlinarith)
      _ = U * (107/100 : ℝ) * ((ε:ℝ) ^ j * v ^ k) := by ring
      _ ≤ U * (107/100 : ℝ) * (v ^ 7 / 8 ^ j) := by nlinarith
  have d1 := hT 6 1 p1 720 norm_p1 (by norm_num) (by norm_num) (by norm_num)
  have d2 := hT 5 2 p2 690 norm_p2 (by norm_num) (by norm_num) (by norm_num)
  have d3 := hT 4 3 p3 206 norm_p3 (by norm_num) (by norm_num) (by norm_num)
  have d4 := hT 3 4 p4 (1/10^9) norm_p4 (by norm_num) (by norm_num) (by norm_num)
  have d5 := hT 2 5 p5 (1/10^30) norm_p5 (by norm_num) (by norm_num) (by norm_num)
  have d6 := hT 1 6 p6 (1/10^55) norm_p6 (by norm_num) (by norm_num) (by norm_num)
  have hd6 : ‖(ε:ℂ) * p6 * (bj / (ρ:ℂ)) ^ 6 * (((v:ℝ):ℂ) ^ 6 - ((v:ℝ):ℂ) ^ 7)‖
      ≤ (1/10^55 : ℝ) * (107/100) * (v ^ 7 / 8 ^ 1) := by simpa using d6
  have hd1 : ‖(ε:ℂ) ^ 6 * p1 * (bj / (ρ:ℂ)) * (((v:ℝ):ℂ) - ((v:ℝ):ℂ) ^ 7)‖
      ≤ (720:ℝ) * (107/100) * (v ^ 7 / 8 ^ 6) := by simpa using d1
  set S1 := (ε:ℂ) ^ 6 * p1 * (bj / (ρ:ℂ)) * (((v:ℝ):ℂ) - ((v:ℝ):ℂ) ^ 7) with hS1
  set S2 := (ε:ℂ) ^ 5 * p2 * (bj / (ρ:ℂ)) ^ 2 * (((v:ℝ):ℂ) ^ 2 - ((v:ℝ):ℂ) ^ 7) with hS2
  set S3 := (ε:ℂ) ^ 4 * p3 * (bj / (ρ:ℂ)) ^ 3 * (((v:ℝ):ℂ) ^ 3 - ((v:ℝ):ℂ) ^ 7) with hS3
  set S4 := (ε:ℂ) ^ 3 * p4 * (bj / (ρ:ℂ)) ^ 4 * (((v:ℝ):ℂ) ^ 4 - ((v:ℝ):ℂ) ^ 7) with hS4
  set S5 := (ε:ℂ) ^ 2 * p5 * (bj / (ρ:ℂ)) ^ 5 * (((v:ℝ):ℂ) ^ 5 - ((v:ℝ):ℂ) ^ 7) with hS5
  set S6 := (ε:ℂ) * p6 * (bj / (ρ:ℂ)) ^ 6 * (((v:ℝ):ℂ) ^ 6 - ((v:ℝ):ℂ) ^ 7) with hS6
  have t1 := norm_add_le (S1 + S2 + S3 + S4 + S5) S6
  have t2 := norm_add_le (S1 + S2 + S3 + S4) S5
  have t3 := norm_add_le (S1 + S2 + S3) S4
  have t4 := norm_add_le (S1 + S2) S3
  have t5 := norm_add_le S1 S2
  have hv7 : (0:ℝ) < v ^ 7 := by positivity
  have hnum : (720:ℝ) * (107/100) * (v ^ 7 / 8 ^ 6) + 690 * (107/100) * (v ^ 7 / 8 ^ 5)
      + 206 * (107/100) * (v ^ 7 / 8 ^ 4) + (1/10^9 : ℝ) * (107/100) * (v ^ 7 / 8 ^ 3)
      + (1/10^30 : ℝ) * (107/100) * (v ^ 7 / 8 ^ 2)
      + (1/10^55 : ℝ) * (107/100) * (v ^ 7 / 8 ^ 1) ≤ (793/10000 : ℝ) * v ^ 7 := by
    nlinarith [hv7]
  have hStail : ‖S1 + S2 + S3 + S4 + S5 + S6‖ ≤ (793/10000 : ℝ) * v ^ 7 := by linarith
  have hv7le : v ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt hv0) hvhi
  have hlead : ‖((v:ℝ):ℂ) ^ 7 - 1‖ = 1 - v ^ 7 := by
    have h : ((v:ℝ):ℂ) ^ 7 - 1 = (((v ^ 7 - 1 : ℝ)) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hFbound : ‖F.eval (((v:ℝ):ℂ) * (bj / (ρ:ℂ)))‖ ≤ 1 - (9207/10000 : ℝ) * v ^ 7 := by
    rw [hid]
    refine le_trans (norm_add_le _ _) ?_
    rw [hlead]
    linarith
  show ‖f.eval (((v:ℝ):ℂ) * bj)‖ < 1
  rw [hfv, norm_mul, norm_pow, Complex.norm_ratCast, abs_of_pos hrp]
  have hr7 : (ρ:ℝ) ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt hrp) (le_of_lt rho_lt_one)
  have hr7p : (0:ℝ) < (ρ:ℝ) ^ 7 := by positivity
  have hFn : (0:ℝ) ≤ ‖F.eval (((v:ℝ):ℂ) * (bj / (ρ:ℂ)))‖ := norm_nonneg _
  have hcle : (9207/10000 : ℝ) * v ^ 7 ≤ 9207 / 10000 := by nlinarith [hv7le]
  have step1 : (ρ:ℝ) ^ 7 * ‖F.eval (((v:ℝ):ℂ) * (bj / (ρ:ℂ)))‖
      ≤ (ρ:ℝ) ^ 7 * (1 - (9207/10000 : ℝ) * v ^ 7) :=
    mul_le_mul_of_nonneg_left hFbound (le_of_lt hr7p)
  have hprod : (0:ℝ) ≤ (1 - (ρ:ℝ) ^ 7) * (1 - (9207/10000 : ℝ) * v ^ 7) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [step1, hprod, hv7]

/-! ### §3: the critical point reaches the rational centre `wq` -/

theorem eps_ne_zeroC : ((ε : ℚ) : ℂ) ≠ 0 := by
  have h : (ε : ℚ) ≠ 0 := by norm_num [ε, s]
  exact_mod_cast h

/-- `Q'` written out. -/
def Qd (w : ℂ) : ℂ :=
  7 * w ^ 6 + 6 * p6 * w ^ 5 + 5 * p5 * w ^ 4 + 4 * p4 * w ^ 3 + 3 * p3 * w ^ 2 + 2 * p2 * w + p1

theorem Q_hasDerivAt (w : ℂ) : HasDerivAt (fun z : ℂ => Q.eval z) (Qd w) w := by
  have hfun : (fun z : ℂ => Q.eval z)
      = fun z : ℂ => z ^ 7 + p6 * z ^ 6 + p5 * z ^ 5 + p4 * z ^ 4 + p3 * z ^ 3 + p2 * z ^ 2
        + p1 * z := by
    funext z; exact Q_eval z
  rw [hfun]
  have e7 := hasDerivAt_pow 7 w
  have e6 := (hasDerivAt_pow 6 w).const_mul p6
  have e5 := (hasDerivAt_pow 5 w).const_mul p5
  have e4 := (hasDerivAt_pow 4 w).const_mul p4
  have e3 := (hasDerivAt_pow 3 w).const_mul p3
  have e2 := (hasDerivAt_pow 2 w).const_mul p2
  have e1 := (hasDerivAt_pow 1 w).const_mul p1
  have hall := ((((((e7.add e6).add e5).add e4).add e3).add e2).add e1)
  have hsimp : (fun z : ℂ => z ^ 7 + p6 * z ^ 6 + p5 * z ^ 5 + p4 * z ^ 4 + p3 * z ^ 3
      + p2 * z ^ 2 + p1 * z)
      = fun z : ℂ => z ^ 7 + p6 * z ^ 6 + p5 * z ^ 5 + p4 * z ^ 4 + p3 * z ^ 3 + p2 * z ^ 2
        + p1 * z ^ 1 := by
    funext z; ring
  rw [hsimp]
  refine hall.congr_deriv ?_
  simp only [Qd]
  push_cast
  ring

theorem Qd_zero (zs : ℂ) (hcrit : (Polynomial.derivative f).IsRoot zs) :
    Qd (zs / ((ρ : ℂ) * (ε : ℂ))) = 0 := by
  have hcne : ((ρ : ℂ) * (ε : ℂ)) ≠ 0 := mul_ne_zero rho_ne_zeroC eps_ne_zeroC
  have hcw : (ρ : ℂ) * (ε : ℂ) * (zs / ((ρ : ℂ) * (ε : ℂ))) = zs := by
    field_simp
    rw [mul_comm ((ρ : ℂ) * (ε : ℂ)) zs, mul_div_assoc, div_self hcne, mul_one]
  have hlin : HasDerivAt (fun w : ℂ => (ρ : ℂ) * (ε : ℂ) * w) ((ρ : ℂ) * (ε : ℂ))
      (zs / ((ρ : ℂ) * (ε : ℂ))) := by
    simpa using (hasDerivAt_id (zs / ((ρ : ℂ) * (ε : ℂ)))).const_mul ((ρ : ℂ) * (ε : ℂ))
  have h1 : HasDerivAt (fun w : ℂ => f.eval ((ρ : ℂ) * (ε : ℂ) * w))
      ((Polynomial.derivative f).eval ((ρ : ℂ) * (ε : ℂ) * (zs / ((ρ : ℂ) * (ε : ℂ))))
        * ((ρ : ℂ) * (ε : ℂ))) (zs / ((ρ : ℂ) * (ε : ℂ))) :=
    (Polynomial.hasDerivAt f _).comp _ hlin
  rw [hcw, show (Polynomial.derivative f).eval zs = 0 from hcrit, zero_mul] at h1
  have h2 : HasDerivAt (fun w : ℂ => (ρ : ℂ) ^ 7 * (-1 + (ε : ℂ) ^ 7 * Q.eval w))
      ((ρ : ℂ) ^ 7 * ((ε : ℂ) ^ 7 * Qd (zs / ((ρ : ℂ) * (ε : ℂ)))))
      (zs / ((ρ : ℂ) * (ε : ℂ))) := by
    have hb := ((Q_hasDerivAt (zs / ((ρ : ℂ) * (ε : ℂ)))).const_mul ((ε : ℂ) ^ 7)).const_add (-1)
    simpa using hb.const_mul ((ρ : ℂ) ^ 7)
  have hfun : (fun w : ℂ => f.eval ((ρ : ℂ) * (ε : ℂ) * w))
      = fun w : ℂ => (ρ : ℂ) ^ 7 * (-1 + (ε : ℂ) ^ 7 * Q.eval w) := by
    funext w
    exact f_eval_scaled w
  rw [hfun] at h1
  have heq := h1.unique h2
  rcases mul_eq_zero.mp heq.symm with h | h
  · exact absurd h (pow_ne_zero 7 rho_ne_zeroC)
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_ne_zero 7 eps_ne_zeroC)
    · exact h'

/-! ### Taylor coefficients of `Q` about `wq` -/

def hc0 : ℂ := wq ^ 7 + p6 * wq ^ 6 + p5 * wq ^ 5 + p4 * wq ^ 4 + p3 * wq ^ 3 + p2 * wq ^ 2 + p1 * wq
def hc1 : ℂ := 7 * wq ^ 6 + 6 * p6 * wq ^ 5 + 5 * p5 * wq ^ 4 + 4 * p4 * wq ^ 3 + 3 * p3 * wq ^ 2
  + 2 * p2 * wq + p1
def hc2 : ℂ := 21 * wq ^ 5 + 15 * p6 * wq ^ 4 + 10 * p5 * wq ^ 3 + 6 * p4 * wq ^ 2 + 3 * p3 * wq + p2
def hc3 : ℂ := 35 * wq ^ 4 + 20 * p6 * wq ^ 3 + 10 * p5 * wq ^ 2 + 4 * p4 * wq + p3
def hc4 : ℂ := 35 * wq ^ 3 + 15 * p6 * wq ^ 2 + 5 * p5 * wq + p4
def hc5 : ℂ := 21 * wq ^ 2 + 6 * p6 * wq + p5
def hc6 : ℂ := 7 * wq + p6

theorem Q_taylor (δ : ℂ) :
    Q.eval (wq + δ) = hc0 + hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3 + hc4 * δ ^ 4 + hc5 * δ ^ 5
      + hc6 * δ ^ 6 + δ ^ 7 := by
  rw [Q_eval]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  ring

theorem Qd_taylor (δ : ℂ) :
    Qd (wq + δ) = hc1 + 2 * hc2 * δ + 3 * hc3 * δ ^ 2 + 4 * hc4 * δ ^ 3 + 5 * hc5 * δ ^ 4
      + 6 * hc6 * δ ^ 5 + 7 * δ ^ 6 := by
  simp only [Qd, hc1, hc2, hc3, hc4, hc5, hc6]
  ring

theorem norm_ge_of_le_normSq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 ≤ Complex.normSq z) :
    r ≤ ‖z‖ := by
  nlinarith [Complex.sq_norm z, norm_nonneg z]

theorem norm_hc6 : ‖hc6‖ ≤ 6 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc6, wq, p6, Complex.normSq_apply, pow_succ, Complex.mul_re, Complex.mul_im])

theorem norm_hc5 : ‖hc5‖ ≤ 15 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc5, wq, p5, p6, Complex.normSq_apply, pow_succ, Complex.mul_re,
      Complex.mul_im])

theorem norm_hc4 : ‖hc4‖ ≤ 20 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc4, wq, p4, p5, p6, Complex.normSq_apply, pow_succ, Complex.mul_re,
      Complex.mul_im])

theorem norm_hc3 : ‖hc3‖ ≤ 190 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc3, wq, p3, p4, p5, p6, Complex.normSq_apply, pow_succ, Complex.mul_re,
      Complex.mul_im])

theorem norm_hc2 : ‖hc2‖ ≤ 190 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc2, wq, p2, p3, p4, p5, p6, Complex.normSq_apply, pow_succ, Complex.mul_re,
      Complex.mul_im])

theorem norm_hc2_ge : (189 : ℝ) ≤ ‖hc2‖ :=
  norm_ge_of_le_normSq (by norm_num)
    (by norm_num [hc2, wq, p2, p3, p4, p5, p6, Complex.normSq_apply, pow_succ, Complex.mul_re,
      Complex.mul_im])

theorem norm_hc1 : ‖hc1‖ ≤ 1 / 10 ^ 38 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc1, wq, p1, p2, p3, p4, p5, p6, Complex.normSq_apply, pow_succ,
      Complex.mul_re, Complex.mul_im])

theorem norm_hc0 : ‖hc0‖ ≤ 240 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [hc0, wq, p1, p2, p3, p4, p5, p6, Complex.normSq_apply, pow_succ,
      Complex.mul_re, Complex.mul_im])

theorem re_hc0 : (355 / 10 ^ 8 : ℝ) ≤ hc0.re := by
  norm_num [hc0, wq, p1, p2, p3, p4, p5, p6, pow_succ, Complex.mul_re, Complex.mul_im]

/-! ### Positivity on the closed disc of radius `10⁻⁸` about `wq` -/

theorem Hlo_disc_pos (δ : ℂ) (hδ : ‖δ‖ ≤ 1 / 10 ^ 8) : 0 < Hlo (wq + δ) := by
  have hd0 : (0:ℝ) ≤ ‖δ‖ := norm_nonneg δ
  have hdk : ∀ k : ℕ, ‖δ‖ ^ k ≤ (1 / 10 ^ 8 : ℝ) ^ k := fun k => pow_le_pow_left₀ hd0 hδ k
  have hmul : ∀ (z : ℂ) (U : ℝ) (k : ℕ), ‖z‖ ≤ U → 0 ≤ U →
      ‖z * δ ^ k‖ ≤ U * (1 / 10 ^ 8 : ℝ) ^ k := by
    intro z U k hU hU0
    rw [norm_mul, norm_pow]
    exact mul_le_mul hU (hdk k) (by positivity) hU0
  have m1 := hmul hc1 (1/10^38) 1 norm_hc1 (by norm_num)
  have m2 := hmul hc2 190 2 norm_hc2 (by norm_num)
  have m3' := hmul hc3 190 3 norm_hc3 (by norm_num)
  have m4 := hmul hc4 20 4 norm_hc4 (by norm_num)
  have m5 := hmul hc5 15 5 norm_hc5 (by norm_num)
  have m6 := hmul hc6 6 6 norm_hc6 (by norm_num)
  have m7 : ‖δ ^ 7‖ ≤ (1/10^8 : ℝ) ^ 7 := by rw [norm_pow]; exact hdk 7
  have hm1 : ‖hc1 * δ‖ ≤ (1/10^38 : ℝ) * (1/10^8 : ℝ) ^ 1 := by simpa using m1
  set T : ℂ := hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3 + hc4 * δ ^ 4 + hc5 * δ ^ 5 + hc6 * δ ^ 6
    + δ ^ 7 with hT
  have t1 := norm_add_le (hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3 + hc4 * δ ^ 4 + hc5 * δ ^ 5
    + hc6 * δ ^ 6) (δ ^ 7)
  have t2 := norm_add_le (hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3 + hc4 * δ ^ 4 + hc5 * δ ^ 5)
    (hc6 * δ ^ 6)
  have t3 := norm_add_le (hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3 + hc4 * δ ^ 4) (hc5 * δ ^ 5)
  have t4 := norm_add_le (hc1 * δ + hc2 * δ ^ 2 + hc3 * δ ^ 3) (hc4 * δ ^ 4)
  have t5 := norm_add_le (hc1 * δ + hc2 * δ ^ 2) (hc3 * δ ^ 3)
  have t6 := norm_add_le (hc1 * δ) (hc2 * δ ^ 2)
  have hnum : (1/10^38 : ℝ) * (1/10^8 : ℝ) ^ 1 + 190 * (1/10^8 : ℝ) ^ 2
      + 190 * (1/10^8 : ℝ) ^ 3 + 20 * (1/10^8 : ℝ) ^ 4 + 15 * (1/10^8 : ℝ) ^ 5
      + 6 * (1/10^8 : ℝ) ^ 6 + (1/10^8 : ℝ) ^ 7 ≤ 2 / 10 ^ 14 := by norm_num
  have hTb : ‖T‖ ≤ 2 / 10 ^ 14 := by rw [hT]; linarith
  have hQt : Q.eval (wq + δ) = hc0 + T := by rw [Q_taylor, hT]; ring
  have hreQ : (354 / 10 ^ 8 : ℝ) ≤ (Q.eval (wq + δ)).re := by
    have h1 : |T.re| ≤ ‖T‖ := Complex.abs_re_le_norm _
    rw [abs_le] at h1
    rw [hQt, Complex.add_re]
    linarith [re_hc0, h1.1, hTb]
  have hnQ : ‖Q.eval (wq + δ)‖ ≤ 241 := by
    rw [hQt]
    refine le_trans (norm_add_le _ _) ?_
    linarith [norm_hc0, hTb]
  have hnsq : Complex.normSq (Q.eval (wq + δ)) ≤ 241 ^ 2 := normSq_le_of_norm_le hnQ
  have hnsq0 : (0:ℝ) ≤ Complex.normSq (Q.eval (wq + δ)) := Complex.normSq_nonneg _
  have hHdef : Hlo (wq + δ) = 7 * (ε:ℝ) + (Q.eval (wq + δ)).re
      - (ε:ℝ) ^ 7 / 2 * Complex.normSq (Q.eval (wq + δ)) := rfl
  have heps : (ε:ℝ) = 1 / 10 ^ 12 := by norm_num [ε, s]
  rw [hHdef, heps]
  nlinarith [hreQ, hnsq, hnsq0]

/-! ### The Taylor sharpening of the critical-point localisation -/

theorem delta_small (w : ℂ) (hQd : Qd w = 0) (hw : ‖w - wq‖ ≤ 1 / 500) :
    ‖w - wq‖ ≤ 1 / 10 ^ 8 := by
  have hwe : w = wq + (w - wq) := by ring
  rw [hwe, Qd_taylor] at hQd
  have hd0 : (0:ℝ) ≤ ‖w - wq‖ := norm_nonneg _
  have key : 2 * hc2 * (w - wq) = -(hc1 + 3 * hc3 * (w - wq) ^ 2 + 4 * hc4 * (w - wq) ^ 3
      + 5 * hc5 * (w - wq) ^ 4 + 6 * hc6 * (w - wq) ^ 5 + 7 * (w - wq) ^ 6) := by
    linear_combination hQd
  have hlhs : ‖2 * hc2 * (w - wq)‖ = 2 * ‖hc2‖ * ‖w - wq‖ := by
    rw [norm_mul, norm_mul]
    norm_num
  have hd2 : ‖w - wq‖ ^ 2 ≤ (1/500 : ℝ) * ‖w - wq‖ := by nlinarith
  have hd3 : ‖w - wq‖ ^ 3 ≤ (1/500 : ℝ) ^ 2 * ‖w - wq‖ := by nlinarith [hd2, sq_nonneg ‖w - wq‖]
  have hd4 : ‖w - wq‖ ^ 4 ≤ (1/500 : ℝ) ^ 3 * ‖w - wq‖ := by
    nlinarith [hd3, pow_nonneg hd0 3]
  have hd5 : ‖w - wq‖ ^ 5 ≤ (1/500 : ℝ) ^ 4 * ‖w - wq‖ := by
    nlinarith [hd4, pow_nonneg hd0 4]
  have hd6 : ‖w - wq‖ ^ 6 ≤ (1/500 : ℝ) ^ 5 * ‖w - wq‖ := by
    nlinarith [hd5, pow_nonneg hd0 5]
  have hmul : ∀ (z : ℂ) (U r : ℝ) (k : ℕ), ‖z‖ ≤ U → 0 ≤ U →
      ‖w - wq‖ ^ k ≤ r * ‖w - wq‖ → 0 ≤ r →
      ‖z * (w - wq) ^ k‖ ≤ U * (r * ‖w - wq‖) := by
    intro z U r k hU hU0 hr hr0
    rw [norm_mul, norm_pow]
    exact mul_le_mul hU hr (by positivity) hU0
  have c3 : ‖3 * hc3 * (w - wq) ^ 2‖ ≤ 570 * ((1/500:ℝ) * ‖w - wq‖) := by
    have h : ‖(3:ℂ) * hc3‖ ≤ 570 := by
      rw [norm_mul]; norm_num; linarith [norm_hc3]
    simpa [mul_assoc] using hmul ((3:ℂ) * hc3) 570 (1/500) 2 h (by norm_num) hd2 (by norm_num)
  have c4 : ‖4 * hc4 * (w - wq) ^ 3‖ ≤ 80 * ((1/500:ℝ) ^ 2 * ‖w - wq‖) := by
    have h : ‖(4:ℂ) * hc4‖ ≤ 80 := by
      rw [norm_mul]; norm_num; linarith [norm_hc4]
    simpa [mul_assoc] using hmul ((4:ℂ) * hc4) 80 ((1/500)^2) 3 h (by norm_num) hd3 (by norm_num)
  have c5 : ‖5 * hc5 * (w - wq) ^ 4‖ ≤ 75 * ((1/500:ℝ) ^ 3 * ‖w - wq‖) := by
    have h : ‖(5:ℂ) * hc5‖ ≤ 75 := by
      rw [norm_mul]; norm_num; linarith [norm_hc5]
    simpa [mul_assoc] using hmul ((5:ℂ) * hc5) 75 ((1/500)^3) 4 h (by norm_num) hd4 (by norm_num)
  have c6 : ‖6 * hc6 * (w - wq) ^ 5‖ ≤ 36 * ((1/500:ℝ) ^ 4 * ‖w - wq‖) := by
    have h : ‖(6:ℂ) * hc6‖ ≤ 36 := by
      rw [norm_mul]; norm_num; linarith [norm_hc6]
    simpa [mul_assoc] using hmul ((6:ℂ) * hc6) 36 ((1/500)^4) 5 h (by norm_num) hd5 (by norm_num)
  have c7 : ‖(7:ℂ) * (w - wq) ^ 6‖ ≤ 7 * ((1/500:ℝ) ^ 5 * ‖w - wq‖) := by
    rw [norm_mul, norm_pow]
    have h7 : ‖(7:ℂ)‖ = 7 := by norm_num
    rw [h7]
    nlinarith [hd6, hd0]
  have t1 := norm_add_le (hc1 + 3 * hc3 * (w - wq) ^ 2 + 4 * hc4 * (w - wq) ^ 3
    + 5 * hc5 * (w - wq) ^ 4 + 6 * hc6 * (w - wq) ^ 5) ((7:ℂ) * (w - wq) ^ 6)
  have t2 := norm_add_le (hc1 + 3 * hc3 * (w - wq) ^ 2 + 4 * hc4 * (w - wq) ^ 3
    + 5 * hc5 * (w - wq) ^ 4) (6 * hc6 * (w - wq) ^ 5)
  have t3 := norm_add_le (hc1 + 3 * hc3 * (w - wq) ^ 2 + 4 * hc4 * (w - wq) ^ 3)
    (5 * hc5 * (w - wq) ^ 4)
  have t4 := norm_add_le (hc1 + 3 * hc3 * (w - wq) ^ 2) (4 * hc4 * (w - wq) ^ 3)
  have t5 := norm_add_le hc1 (3 * hc3 * (w - wq) ^ 2)
  have hkey : ‖2 * hc2 * (w - wq)‖ = ‖hc1 + 3 * hc3 * (w - wq) ^ 2 + 4 * hc4 * (w - wq) ^ 3
      + 5 * hc5 * (w - wq) ^ 4 + 6 * hc6 * (w - wq) ^ 5 + 7 * (w - wq) ^ 6‖ := by
    rw [key, norm_neg]
  have hbig : (378:ℝ) * ‖w - wq‖ ≤ 1 / 10 ^ 38 + (1141/1000 : ℝ) * ‖w - wq‖ := by
    have hL : (378:ℝ) * ‖w - wq‖ ≤ ‖2 * hc2 * (w - wq)‖ := by
      rw [hlhs]
      nlinarith [norm_hc2_ge, hd0]
    have hnum : (570:ℝ) * ((1/500:ℝ) * ‖w - wq‖) + 80 * ((1/500:ℝ) ^ 2 * ‖w - wq‖)
        + 75 * ((1/500:ℝ) ^ 3 * ‖w - wq‖) + 36 * ((1/500:ℝ) ^ 4 * ‖w - wq‖)
        + 7 * ((1/500:ℝ) ^ 5 * ‖w - wq‖) ≤ (1141/1000 : ℝ) * ‖w - wq‖ := by
      nlinarith [hd0]
    rw [hkey] at hL
    linarith [norm_hc1]
  linarith

theorem wbar_near_wq :
    ‖(((823247 / 1000000 : ℚ)) : ℂ) * Complex.I - wq‖ ≤ 1 / 10 ^ 6 :=
  norm_le_of_normSq_le (by norm_num)
    (by norm_num [wq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im])

theorem w_near_wq (zs : ℂ)
    (hloc : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000) :
    ‖zs / ((ρ : ℂ) * (ε : ℂ)) - wq‖ ≤ 1 / 500 := by
  have hrp : (0:ℝ) < (ρ:ℝ) := rho_pos
  have hep : (0:ℝ) < (ε:ℝ) := epsilon_pos
  have hcne : ((ρ : ℂ) * (ε : ℂ)) ≠ 0 := mul_ne_zero rho_ne_zeroC eps_ne_zeroC
  have hcn : ‖((ρ : ℂ) * (ε : ℂ))‖ = (ρ:ℝ) * (ε:ℝ) := by
    rw [norm_mul, Complex.norm_ratCast, Complex.norm_ratCast, abs_of_pos hrp, abs_of_pos hep]
  have hsplit : zs / ((ρ : ℂ) * (ε : ℂ)) - wq
      = (zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I)
          / ((ρ : ℂ) * (ε : ℂ))
        + ((((823247 / 1000000 : ℚ)) : ℂ) * Complex.I - wq) := by
    have h : ((ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I)
        / ((ρ : ℂ) * (ε : ℂ)) = (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I := by
      rw [show ((ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I)
          = ((((823247 / 1000000 : ℚ)) : ℂ) * Complex.I) * ((ρ : ℂ) * (ε : ℂ)) from by ring,
        mul_div_assoc, div_self hcne, mul_one]
    rw [sub_div, h]
    ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, hcn]
  have h1 : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I‖
      / ((ρ:ℝ) * (ε:ℝ)) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hloc]
  linarith [wbar_near_wq]

theorem joined_zs_wq (zs : ℂ)
    (hcrit : (Polynomial.derivative f).IsRoot zs)
    (hloc : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000) :
    JoinedIn (Omega f) zs (scale wq) := by
  have hcne : ((ρ : ℂ) * (ε : ℂ)) ≠ 0 := mul_ne_zero rho_ne_zeroC eps_ne_zeroC
  have hsw : scale (zs / ((ρ : ℂ) * (ε : ℂ))) = zs := by
    simp only [scale]
    field_simp
    rw [mul_comm ((ρ : ℂ) * (ε : ℂ)) zs, mul_div_assoc, div_self hcne, mul_one]
  rw [← hsw]
  have hsmall := delta_small _ (Qd_zero zs hcrit) (w_near_wq zs hloc)
  apply joinedIn_of_Hlo_affine_pos
  intro τ hτ
  have haff : affine (zs / ((ρ : ℂ) * (ε : ℂ))) wq τ
      = wq + (((1 - τ : ℝ)) : ℂ) * (zs / ((ρ : ℂ) * (ε : ℂ)) - wq) := by
    simp only [affine]; push_cast; ring
  rw [haff]
  apply Hlo_disc_pos
  rw [norm_mul]
  have n1 : ‖(((1 - τ : ℝ)) : ℂ)‖ = 1 - τ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
  rw [n1]
  nlinarith [hsmall, hτ.1, hτ.2, norm_nonneg (zs / ((ρ : ℂ) * (ε : ℂ)) - wq)]

/-! ### The two endpoint joins -/

theorem endpoint3 (b₃ : ℂ) (hr₃ : f.IsRoot b₃)
    (hnear₃ : ‖b₃ - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10) :
    JoinedIn (Omega f) (scale m3) b₃ :=
  (bridge_sector b₃ m3 u3 anchor3 norm_m3_div8 u3_norm u3_pow7 hr₃ hnear₃).trans
    (bridge_radial b₃ hr₃)

theorem endpoint6 (b₆ : ℂ) (hr₆ : f.IsRoot b₆)
    (hnear₆ : ‖b₆ - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10) :
    JoinedIn (Omega f) (scale m6) b₆ :=
  (bridge_sector b₆ m6 u6 anchor6 norm_m6_div8 u6_norm u6_pow7 hr₆ hnear₆).trans
    (bridge_radial b₆ hr₆)

end Counterexample.InstanceConnectivity
namespace Counterexample

/-- Owned by slice S4: the uniqueness and localisation conjuncts of `s4_instance_critical`
give this immediately (apply global uniqueness to `zs`, then read off the localisation of the
distinguished critical point). S5 consumes it; it is not S5's to prove. -/
theorem s4_zs_localisation (zs : ℂ) (hzs : zs ∈ Omega f)
    (hcrit : (Polynomial.derivative f).IsRoot zs) :
    ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ)) : ℂ) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000 := by
  obtain ⟨zs', _, _, _, _, _, _, _, huniq, _, _, _, _, _, _, _, _, hloc, _⟩ := s4_instance_critical
  have hzs' : zs = zs' := huniq zs hzs hcrit
  rw [hzs']
  exact hloc

theorem s5_roots_connected_to_critical
    (zs b₃ b₆ : ℂ) (hzs : zs ∈ Omega f)
    (hcrit : (Polynomial.derivative f).IsRoot zs)
    (hr₃ : f.IsRoot b₃) (hr₆ : f.IsRoot b₆)
    (hnear₃ : ‖b₃ - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10)
    (hnear₆ : ‖b₆ - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10) :
    b₃ ∈ connectedComponentIn (Omega f) zs ∧ b₆ ∈ connectedComponentIn (Omega f) zs :=
  InstanceConnectivity.s5_of_endpoint_joins zs b₃ b₆
    (InstanceConnectivity.joined_zs_wq zs hcrit (s4_zs_localisation zs hzs hcrit))
    (InstanceConnectivity.endpoint3 b₃ hr₃ hnear₃)
    (InstanceConnectivity.endpoint6 b₆ hr₆ hnear₆)

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/BarrierAlgebra.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

/-!
The namespace `S7Proof` keeps the barrier lemmas separate from the shared
definitions in `Defs.lean`.  These lemmas are consumed by
`InstanceBarriers.lean` and belong to the successfully checked counterexample
dependency chain.
-/
noncomputable section

open scoped ComplexConjugate

namespace Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def scaleR : ℝ := (ρ : ℝ) * (ε : ℝ)
def rootScale : ℝ := 1 / (ε : ℝ)
def K_hi : ℝ := 7 / 10 ^ 12 + 1 / 10 ^ 105

theorem rho_pos : 0 < (ρ : ℝ) := by norm_num [ρ, s]
theorem eps_pos : 0 < (ε : ℝ) := by norm_num [ε, s]
theorem scale_pos : 0 < scaleR := mul_pos rho_pos eps_pos

theorem scale_cast : (scaleR : ℂ) = (ρ : ℂ) * (ε : ℂ) := by
  unfold scaleR
  push_cast <;> rfl

theorem scale_ne : (scaleR : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt scale_pos)

theorem rootScale_ge : (100 : ℝ) ≤ rootScale := by
  norm_num [rootScale, ε, s]

theorem scale_rootScale : scaleR * rootScale = (ρ : ℝ) := by
  unfold scaleR rootScale
  field_simp [ne_of_gt eps_pos] <;> ring

theorem f_eval_scaled (w : ℂ) :
    f.eval ((ρ : ℂ) * (ε : ℂ) * w) =
      (ρ : ℂ) ^ 7 * (-1 + (ε : ℂ) ^ 7 * Q.eval w) := by
  simp only [f, Q, P, G, E, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  unfold a b c ε
  push_cast <;> ring

theorem f_re_scaled (w : ℂ) :
    (f.eval ((ρ : ℂ) * (ε : ℂ) * w)).re =
      (ρ : ℝ) ^ 7 * (-1 + (ε : ℝ) ^ 7 * (Q.eval w).re) := by
  rw [f_eval_scaled]
  have hr : (ρ : ℂ) = ((ρ : ℝ) : ℂ) := by norm_cast
  have he : (ε : ℂ) = ((ε : ℝ) : ℂ) := by norm_cast
  rw [hr, he, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  ring

theorem real_threshold :
    (ρ : ℝ) ^ 7 * (-1 + (ε : ℝ) ^ 7 * (-K_hi)) ≤ -1 := by
  norm_num [ρ, ε, s, K_hi]

/-- A stronger sufficient condition than the squared-norm condition: here the
real part of the scaled polynomial is already at most -1. -/
theorem norm_ge_one_of_Q_re (w : ℂ) (hw : K_hi + (Q.eval w).re ≤ 0) :
    1 ≤ ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ := by
  have hq : (Q.eval w).re ≤ -K_hi := by linarith
  have he : 0 ≤ (ε : ℝ) ^ 7 := pow_nonneg eps_pos.le 7
  have hr : 0 ≤ (ρ : ℝ) ^ 7 := pow_nonneg rho_pos.le 7
  have hf : (f.eval ((ρ : ℂ) * (ε : ℂ) * w)).re ≤ -1 := by
    rw [f_re_scaled]
    have h1 : (ε : ℝ) ^ 7 * (Q.eval w).re ≤ (ε : ℝ) ^ 7 * (-K_hi) :=
      mul_le_mul_of_nonneg_left hq he
    have h2 : (ρ : ℝ) ^ 7 * (-1 + (ε : ℝ) ^ 7 * (Q.eval w).re)
        ≤ (ρ : ℝ) ^ 7 * (-1 + (ε : ℝ) ^ 7 * (-K_hi)) := by
      refine mul_le_mul_of_nonneg_left ?_ hr
      linarith
    linarith [real_threshold]
  have habs := Complex.abs_re_le_norm (f.eval ((ρ : ℂ) * (ε : ℂ) * w))
  rw [abs_of_nonpos (by linarith : (f.eval ((ρ : ℂ) * (ε : ℂ) * w)).re ≤ 0)] at habs
  linarith

def Hpoly (x y : ℝ) : ℝ :=
  1 * x ^ 7
    + (-23013813 / 32000000000000000000000000000000000000000000000000000000000000000) * x ^ 6
    + (-21) * x ^ 5 * y ^ 2
    + (243 / 6250000000000000000000000000000000000000000000000000000000000000000) * x ^ 5 * y
    + (-9 / 5000000000000000000000000000000000000000000) * x ^ 5
    + (69041439 / 6400000000000000000000000000000000000000000000000000000000000000) * x ^ 4 * y ^ 2
    + (-551827 / 160000000000000000000000000000000000000) * x ^ 4 * y
    + (329507 / 1600000000000000) * x ^ 4
    + 35 * x ^ 3 * y ^ 4
    + (-81 / 625000000000000000000000000000000000000000000000000000000000000000) * x ^ 3 * y ^ 3
    + (9 / 500000000000000000000000000000000000000000) * x ^ 3 * y ^ 2
    + (1 / 250000000000000000) * x ^ 3 * y
    + (-329507 / 1600) * x ^ 3
    + (-69041439 / 6400000000000000000000000000000000000000000000000000000000000000) * x ^ 2 * y ^ 4
    + (551827 / 80000000000000000000000000000000000000) * x ^ 2 * y ^ 3
    + (-988521 / 800000000000000) * x ^ 2 * y ^ 2
    + (3 / 1000000) * x ^ 2 * y
    + (9 / 5000000) * x ^ 2
    + (-7) * x * y ^ 6
    + (243 / 6250000000000000000000000000000000000000000000000000000000000000000) * x * y ^ 5
    + (-9 / 1000000000000000000000000000000000000000000) * x * y ^ 4
    + (-1 / 250000000000000000) * x * y ^ 3
    + (988521 / 1600) * x * y ^ 2
    + (-551827 / 400) * x * y
    + (23013813 / 32000) * x
    + (23013813 / 32000000000000000000000000000000000000000000000000000000000000000) * y ^ 6
    + (-551827 / 800000000000000000000000000000000000000) * y ^ 5
    + (329507 / 1600000000000000) * y ^ 4
    + (-1 / 1000000) * y ^ 3
    + (-9 / 5000000) * y ^ 2
    + (81 / 12500000) * y
    + (7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

theorem conj_a : conj a = (A : ℂ) + (s : ℂ) * Complex.I := by
  simp only [a, map_sub, map_mul, map_ratCast, Complex.conj_I]
  ring

theorem conj_b : conj b = -(Complex.I * (B : ℂ)) + ((9 / 5 : ℚ) : ℂ) * (s : ℂ) := by
  simp only [b, map_add, map_mul, map_ratCast, Complex.conj_I]
  ring

theorem conj_c : conj c = -(Cconst : ℂ) + ((162 / 25 : ℚ) : ℂ) * (s : ℂ) * Complex.I := by
  simp only [c, map_sub, map_neg, map_mul, map_ratCast, Complex.conj_I]
  ring

theorem Hpoly_eq (w : ℂ) : Hpoly w.re w.im = K_hi + (Q.eval w).re := by
  simp only [Q, P, G, E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, conj_a, conj_b, conj_c]
  norm_num [Hpoly, K_hi, a, b, c, A, B, Cconst, t, s, pow_succ,
    Complex.mul_re, Complex.mul_im]
  all_goals ring

theorem norm_ge_one_of_Hpoly (w : ℂ) (hw : Hpoly w.re w.im ≤ 0) :
    1 ≤ ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ := by
  apply norm_ge_one_of_Q_re
  simpa only [Hpoly_eq] using hw

def xi (z : ℂ) : ℝ := -5 * z.re + 4 * z.im
def eta (z : ℂ) : ℝ := 4 * z.re + 5 * z.im

theorem continuous_xi : Continuous xi := by unfold xi; fun_prop
theorem continuous_eta : Continuous eta := by unfold eta; fun_prop

theorem xi_sub (z w : ℂ) : xi (z - w) = xi z - xi w := by
  simp only [xi, Complex.sub_re, Complex.sub_im]
  ring

theorem eta_sub (z w : ℂ) : eta (z - w) = eta z - eta w := by
  simp only [eta, Complex.sub_re, Complex.sub_im]
  ring

theorem xi_real_mul (r : ℝ) (z : ℂ) : xi ((r : ℂ) * z) = r * xi z := by
  simp only [xi, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem eta_real_mul (r : ℝ) (z : ℂ) : eta ((r : ℂ) * z) = r * eta z := by
  simp only [eta, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem re_from_coordinates (z : ℂ) : z.re = (-5 * xi z + 4 * eta z) / 41 := by
  unfold xi eta
  ring

theorem im_from_coordinates (z : ℂ) : z.im = (4 * xi z + 5 * eta z) / 41 := by
  unfold xi eta
  ring

theorem abs_xi_le (z : ℂ) : |xi z| ≤ 9 * ‖z‖ := by
  have h1 := abs_le.mp (Complex.abs_re_le_norm z)
  have h2 := abs_le.mp (Complex.abs_im_le_norm z)
  rw [abs_le]
  unfold xi
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_eta_le (z : ℂ) : |eta z| ≤ 9 * ‖z‖ := by
  have h1 := abs_le.mp (Complex.abs_re_le_norm z)
  have h2 := abs_le.mp (Complex.abs_im_le_norm z)
  rw [abs_le]
  unfold eta
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem norm_div_sub (z a : ℂ) (k : ℝ) (hk : 0 < k) :
    ‖z / (k : ℂ) - a‖ = ‖z - (k : ℂ) * a‖ / k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hid : z / (k : ℂ) - a = (z - (k : ℂ) * a) / (k : ℂ) := by
    field_simp [hk']
    <;> ring
  rw [hid, norm_div]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]

end Counterexample.S7Proof
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/BarrierCertificates.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

noncomputable section
namespace Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem cert_g1_01_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-25) + ((-11 / 2) - (-25)) * r) ((125 / 4) + ((61 / 10) - (125 / 4)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-25) + ((-11 / 2) - (-25)) * r) ((125 / 4) + ((61 / 10) - (125 / 4)) * r) = -((
      164401906390677567802891262023925781181092407447879791259767445585952452382445335388183593749999999999999999999999999 * (1 - r) ^ 7
      + 235659396324495879252499551110839843542581765487857818603519514683105976106829643249511718749999999999999999999999993 * r * (1 - r) ^ 6
      + 144304839920034110278122964243652343513870579984451976318362413376586710561939239501953124999999999999999999999999979 * r ^ 2 * (1 - r) ^ 5
      + 48948843777284975929556156609575781118749428673152907958985583326316537387223779296874999999999999999999999999999965 * r ^ 3 * (1 - r) ^ 4
      + 9938728816462879549808867669042999960191564121065792093125271682698272736348218749999999999999999999999999999999965 * r ^ 4 * (1 - r) ^ 3
      + 1208481847794385574980041626041499993240494990324034389550034964210218546065368688749999999999999999999999999999979 * r ^ 5 * (1 - r) ^ 2
      + 81481153208220097901757962553999999394853179790815546600002395763318043997296953399999999999999999999999999999993 * r ^ 6 * (1 - r)
      + 2348449496126948251602552717999999977715581853614265800000067368021684611299358399999999999999999999999999999999 * r ^ 7) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_12_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-11 / 2) + ((-2749999886297 / 1000000000000) - (-11 / 2)) * r) ((61 / 10) + ((7907859085841 / 2000000000000) - (61 / 10)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-11 / 2) + ((-2749999886297 / 1000000000000) - (-11 / 2)) * r) ((61 / 10) + ((7907859085841 / 2000000000000) - (61 / 10)) * r) = -((
      15030076775212468810256337395199999857379723863131301120000431155338781512315893759999999999999999999999999999993600000000000000000000000000000000000 * (1 - r) ^ 7
      + 65155908651170700144196604207937115146409714579644844453871723286703008520643648477140605207039999999999999999955200000000000000000000000000000000000 * r * (1 - r) ^ 6
      + 119251266304024918855450803706736188154624035532639748654490838432039619390992512109404240667138016799455999999865600000000000000000000000000000000000 * r ^ 2 * (1 - r) ^ 5
      + 119669088803540648495829428883450159916836592636661947590694771439147758572413796877705819688998373837795233876962240000000000000000000000000000000000 * r ^ 3 * (1 - r) ^ 4
      + 71214288318807452038210783123681675258453059083098849106683115659381519310160519264965070742284584455114373774416726138050904000000000000000000000000 * r ^ 4 * (1 - r) ^ 3
      + 25161909732893560323315410921629359806417981851962988893698723449438406260948028886367377226531238822068252263252606723321806219870263572400000000000 * r ^ 5 * (1 - r) ^ 2
      + 4892535400356203146732179165386178676983682279305162955704670685335234980902108099210933408660731368895880308281504419371604479898106748973892685299 * r ^ 6 * (1 - r)
      + 404221730716940134814604372814196108513053695964177151597216888483583732259810723692826485613719963602767942387383834100702260027843176573892685299 * r ^ 7) / 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_12_1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-2749999886297 / 1000000000000) + ((-2749999658891 / 2000000000000) - (-2749999886297 / 1000000000000)) * r) ((7907859085841 / 2000000000000) + ((11523577257523 / 4000000000000) - (7907859085841 / 2000000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-2749999886297 / 1000000000000) + ((-2749999658891 / 2000000000000) - (-2749999886297 / 1000000000000)) * r) ((7907859085841 / 2000000000000) + ((11523577257523 / 4000000000000) - (7907859085841 / 2000000000000)) * r) = -((
      25870190765884168628134679860108550944835436541707337702221880862949358864627886316340895079278077670577148312792565382444944641781963300729131859136 * (1 - r) ^ 7
      + 115075870230385269899984405238782067257294250750161831290780287130240748689725347146829529255276411736391887419313795095780575381971198690491318591360 * r * (1 - r) ^ 6
      + 215906874111737426593542598504979330074861589787192597486218288588824032029028958056236506426098356845848765206417149114650443631467239413370386978064 * r ^ 2 * (1 - r) ^ 5
      + 221692913232135643219818605464319383918842429410371148304297225431395833342371636214324851131605029436650192899576010574185761904970754694824600737520 * r ^ 3 * (1 - r) ^ 4
      + 134675981313788944398854647862487685825348190199195949763880810983836326420940774265791868829984047890548809891667658628704799289125930628334851044820 * r ^ 4 * (1 - r) ^ 3
      + 48455144018516959036242289864135168160468497778819885237904179022950278787568402528471264355877260358766535186573999443046106421710389202589520885024 * r ^ 5 * (1 - r) ^ 2
      + 9570890042507127238272099060738328359510018922282151085079950073760407383017224236285075645051233023756434187427642007918188278100836874638837914855 * r ^ 6 * (1 - r)
      + 801489812840197826511697218490670383318478514054619330910928490622064823896582850691893132703013898922542092841210020705932131823627629167767582971 * r ^ 7) / 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_12_2 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-2749999658891 / 2000000000000) + ((-2749999204079 / 4000000000000) - (-2749999658891 / 2000000000000)) * r) ((11523577257523 / 4000000000000) + ((18755013600887 / 8000000000000) - (11523577257523 / 4000000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-2749999658891 / 2000000000000) + ((-2749999204079 / 4000000000000) - (-2749999658891 / 2000000000000)) * r) ((11523577257523 / 4000000000000) + ((18755013600887 / 8000000000000) - (11523577257523 / 4000000000000)) * r) = -((
      51295348021772660896748621983402904532382624899495637178299423399812148729381302444281160492992889531042693941837441325179656436712168266737125310144 * (1 - r) ^ 7
      + 232332672868384867791153360882103990085696955931675355649585543337694525401952500103829764534785883315742392391608589661004367686250986812297002481152 * r * (1 - r) ^ 6
      + 442571166082976927328884497049311362183689541345027507978088998765331161755400400897723277213195085240178805757842195423038245288975157948776185586448 * r ^ 2 * (1 - r) ^ 5
      + 459911170875921680252801586988392162270311342053017600237728304324912938140246285333047158644852270125063042713233052121097952529960311182441677061680 * r ^ 3 * (1 - r) ^ 4
      + 281948382325227012756388162035942044117221265705174558953651347095275184358999466819249600344513830623940051940511125317494687739708127094047566211700 * r ^ 4 * (1 - r) ^ 3
      + 102172704619658437641365353153755006443870542157688683006700062777307879886634960403062720944600842397992998317605851534367793131458745132139223096008 * r ^ 5 * (1 - r) ^ 2
      + 20315461385923487164127062973010706377595633549264361033461440387246544168334530498612067442817516136881041230918516562101421819436886578817558272599 * r ^ 6 * (1 - r)
      + 1714549981915304022704529266122555668694435858095150312733143990669096056255517752758057316805325693244159448661785311343897937162296761500532742051 * r ^ 7) / 26214400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_12_3 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-2749999204079 / 4000000000000) + ((113703 / 500000000000) - (-2749999204079 / 4000000000000)) * r) ((18755013600887 / 8000000000000) + ((1807859085841 / 1000000000000) - (18755013600887 / 8000000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-2749999204079 / 4000000000000) + ((113703 / 500000000000) - (-2749999204079 / 4000000000000)) * r) ((18755013600887 / 8000000000000) + ((1807859085841 / 1000000000000) - (18755013600887 / 8000000000000)) * r) = -((
      1714549981915304022704529266122555668694435858095150312733143990669096056255517752758057316805325693244159448661785311343897937162296761500532742051 * (1 - r) ^ 7
      + 3688238360890769153736346752705072984126468464067743344802575482120800619242718040000734992457043568537191050346477796713149300835268082189900116115 * r * (1 - r) ^ 6
      + 2409366469462129579021055831921206083055551646508976874746873346553418592084085651394726242438006987929897234173618942038158019849034152373274157104 * r ^ 2 * (1 - r) ^ 5
      + 924975652233260166909785635281224900188183182492696670943174830357860158823278066909611237934819251492103005736283476389356814109222718440336166720 * r ^ 3 * (1 - r) ^ 4
      + 906465185255390310516730197974221140945615370154858653250211470273383303214028668140500232955127369025254197015235372207529571629433545119083141120 * r ^ 4 * (1 - r) ^ 3
      + 417908165227243210785941630620946874220351480477681222580587872634382804307549870105272572628985383703323438032986751858591762701914272014152617984 * r ^ 5 * (1 - r) ^ 2
      + 13694591273274504100668907429983388205155302288983068779568180388362312040625752871680408021365401895273185570213546252740358787375593881600 * r ^ 6 * (1 - r)
      + 1956344215961231626786342821828198454390890954632804184870435230515961068735013808383019867832095281008077170842033903734718173724095021056 * r ^ 7) / 26214400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_23_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((113703 / 500000000000) + ((637965515723 / 200000000000) - (113703 / 500000000000)) * r) ((1807859085841 / 1000000000000) + ((-19999999917 / 40000000000) - (1807859085841 / 1000000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((113703 / 500000000000) + ((637965515723 / 200000000000) - (113703 / 500000000000)) * r) ((1807859085841 / 1000000000000) + ((-19999999917 / 40000000000) - (1807859085841 / 1000000000000)) * r) = -((
      7462860931248594767709132468521875207484782999545304049951306268752903246822409852535323592499142765075977977150092711390373892685299 * (1 - r) ^ 7
      + 52236819483731946005030216318355335258905078470330929908800101718411553252042326928177009682421954520499745137414763839650260354498429 * r * (1 - r) ^ 6
      + 31817090347135007974935546561730968909461615451526280296953409846465806540595763817049309768824749132231844995016475122247766939577824241478130 * r ^ 2 * (1 - r) ^ 5
      + 469974580660157525238449167080806487985458572013876530531160840563322344543812693250548486459017816720998133757208279469575861480353728807210000 * r ^ 3 * (1 - r) ^ 4
      + 4514506351254549670260370724426336731409266676259430004973577275179237824766184532881859445432118217505777951726318221690949063327860944349832500 * r ^ 4 * (1 - r) ^ 3
      + 4548906983469753421202518707933497781395892008580659529317421643453346300746709473471876481212414239137310471502652804862538315245348871607462500 * r ^ 5 * (1 - r) ^ 2
      + 347992776645967935087599677529932153009712395709696915158618740036091178072089342767001426322902474766009063981131933180272006607675000 * r ^ 6 * (1 - r)
      + 49430198888722687739502562869151183718737692164890058731830604399726471851405513220870651012680854472058909301949915593748288322500000 * r ^ 7) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g1_34_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((637965515723 / 200000000000) + (32 - (637965515723 / 200000000000)) * r) ((-19999999917 / 40000000000) + ((-16) - (-19999999917 / 40000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((637965515723 / 200000000000) + (32 - (637965515723 / 200000000000)) * r) ((-19999999917 / 40000000000) + ((-16) - (-19999999917 / 40000000000)) * r) = -((
      19772079555489075095801025147660473487495076865956023492732241759890588740562205288348260405072341788823563720779966237499315329 * (1 - r) ^ 7
      + 132736044808276555282335930038159859925307005852818740658926243909438290633932310632209977226077096176421934218004073917499315329 * r * (1 - r) ^ 6
      + 71569128218893926248543680373079934335844144462033345696881379811403799756819455012798490824980114818892979197890406690497224107680000000000 * r ^ 2 * (1 - r) ^ 5
      + 3085725870186542563846208418196785345703967079485353656109963001545639694714212181574957159182014155333812390442702808320000000000000000000000 * r ^ 3 * (1 - r) ^ 4
      + 52885794228334602254958848026726594617125911438646407944552706144750218973744311866646031733016797102231740415998600000000000000000000000000000 * r ^ 4 * (1 - r) ^ 3
      + 447676836187353159126775218602347787818494541073414989720765026397251742333053592604192042694554419199999999999999160000000000000000000000000000 * r ^ 5 * (1 - r) ^ 2
      + 1856713014013726942060367209138188713613498739834194172055843438515468901200405053034201087999999999999999999999999720000000000000000000000000000 * r ^ 6 * (1 - r)
      + 2985040579660434870249664514559999998813803273009496063999943531747357466873036799999999999999999999999999999999999960000000000000000000000000000 * r ^ 7) / 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g2_01_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-44) + ((-3189827584479 / 1000000000000) - (-44)) * r) (0 + ((-20000000083 / 40000000000) - 0) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-44) + ((-3189827584479 / 1000000000000) - (-44)) * r) (0 + ((-20000000083 / 40000000000) - 0) * r) = -((
      39907537294413577288759384999999999999999999962893849600000652325977153487999999999999999999999999999999999999999999875000000000000000000000000000000 * (1 - r) ^ 7
      + 20243870751041530872305079881618934760792069998284537559261108840439843161660462744987071999999999999999999999999999125000000000000000000000000000000 * r * (1 - r) ^ 6
      + 4281564669663911771501320277521625044337892529816905005765225360625921075031065685502816766336381759999999999999997375000000000000000000000000000000 * r ^ 2 * (1 - r) ^ 5
      + 481343149663100599972161306328868613983942807175068630671303283938989920658839312230539117287131386042970838319995625000000000000000000000000000000 * r ^ 3 * (1 - r) ^ 4
      + 28718802385038152410894995801925165658965862596399256385644552939708759392006835279047000221247833750449262408325998086370000000000000000000000000 * r ^ 4 * (1 - r) ^ 3
      + 704295078844236496319486030800367422521100700557487034336370265721484349216225371279906763760830687358798433869627856372031676980585000000000000 * r ^ 5 * (1 - r) ^ 2
      + 405484116237376866146058514396648950729225045843283744402279628496452784289231047260059323573571905678173361560244319786231305462347 * r ^ 6 * (1 - r)
      + 61787757755991422876482638252104345541728771332921783940352523727440186199060784637079443199226364548403359528567339201231305462347 * r ^ 7) / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g2_12_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-3189827584479 / 1000000000000) + ((1069 / 1000000000000) - (-3189827584479 / 1000000000000)) * r) ((-20000000083 / 40000000000) + ((-702993139511 / 200000000000) - (-20000000083 / 40000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((-3189827584479 / 1000000000000) + ((1069 / 1000000000000) - (-3189827584479 / 1000000000000)) * r) ((-20000000083 / 40000000000) + ((-702993139511 / 200000000000) - (-20000000083 / 40000000000)) * r) = -((
      308938788779957114382413191260521727708643856664608919701762618637200930995303923185397215996131822742016797642836696006156527311735 * (1 - r) ^ 7
      + 2169982783448660874627019165932301768831352534444285257899314292670266102873027439219299801344914069237305793443805623461986641181234 * r * (1 - r) ^ 6
      + 52357582766565403483006297949608049091556344766931319544869855942912783523387819436332885373659251970215575460055432770802831810731904199112779 * r ^ 2 * (1 - r) ^ 5
      + 270622285308558218942901652633384032807898098467340660216351589971613599517151653063791633931414448634852905743963089114630302086492564215457470 * r ^ 3 * (1 - r) ^ 4
      + 330200662926888530666961293544550073537474912920797336352773427927721791774419225944086991292209642518387544274244570902524118796254610575010925 * r ^ 4 * (1 - r) ^ 3
      + 101053034749238367594023803196044564687697749035391470523141346360416480887492557332747642643453666323961985011748457913047986317230662324259670 * r ^ 5 * (1 - r) ^ 2
      + 6805113337113199653649057808956341306212883826011133372758300105543702492253468670494011486217268644584147502451861058383068703764561 * r ^ 6 * (1 - r)
      + 973225680352273090522692575958093173317955000684703779583401758076097324334425245460888430656715376677315152299554334190526824301626 * r ^ 7) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_g2_23_0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((1069 / 1000000000000) + (10 - (1069 / 1000000000000)) * r) ((-702993139511 / 200000000000) + ((-45) - (-702993139511 / 200000000000)) * r) ≤ 0 := by
  have ht : 0 ≤ 1 - r := by linarith
  have hid : Hpoly ((1069 / 1000000000000) + (10 - (1069 / 1000000000000)) * r) ((-702993139511 / 200000000000) + ((-45) - (-702993139511 / 200000000000)) * r) = -((
      486612840176136545261346287979046586658977500342351889791700879038048662167212622730444215328357688338657576149777167095263412150813 * (1 - r) ^ 7
      + 3469992487047479517960600233752988957433484512912593845959549454780290019919170886286497206795860577628493488902359992151638412150813 * r * (1 - r) ^ 6
      + 2179521886096807175711089565975841654609702956753477088422906981070115375590918268523861253489871894485623460429869877211190082825056375000000000 * r ^ 2 * (1 - r) ^ 5
      + 92169512108654613288513657222840234625840045870400094651851774935779395929660537611459003900262780827540910785659330041298437500000000000000000000 * r ^ 3 * (1 - r) ^ 4
      + 1624550664641592532108201757153459625377065451950668294264804121609110730804674304986939385554657402486046754828114062500000000000000000000000000000 * r ^ 4 * (1 - r) ^ 3
      + 14962506024685505401116222125508059238247413362053920572873426015328124927955224891860868541532120937499999999999993437500000000000000000000000000000 * r ^ 5 * (1 - r) ^ 2
      + 71307498698332838158669622393307151976855276706519998620765034393685611480852059640605253906249999999999999999999997812500000000000000000000000000000 * r ^ 6 * (1 - r)
      + 138116026789282100865483668164062499979381259084708593749999448122911600289208984374999999999999999999999999999999999687500000000000000000000000000000 * r ^ 7) / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_tail_A (r : ℝ) (hr0 : 0 ≤ r) :
    Hpoly ((-25) + ((-29) - (-25)) * r) ((125 / 4) + ((145 / 4) - (125 / 4)) * r) ≤ 0 := by
  have hid : Hpoly ((-25) + ((-29) - (-25)) * r) ((125 / 4) + ((145 / 4) - (125 / 4)) * r) = -((
      164401906390677567802891262023925781181092407447879791259767445585952452382445335388183593749999999999999999999999999
      + 184123386020263428718854887695312499944873925958303833007814247762514354287147521972656250000000000000000000000000000 * r
      + 88377539280058089518525173046874999982359656306657226562500699105005741714859008789062500000000000000000000000000000 * r ^ 2
      + 23567156756579267820642685124999999997177545009065156250000149142401224899169921875000000000000000000000000000000000 * r ^ 3
      + 3770737304687500312825707404999999999774203600725212500000017897088146987900390625000000000000000000000000000000000 * r ^ 4
      + 361990781249999999999999999999999999992774515223206800000001145413641407225625000000000000000000000000000000000000 * r ^ 5
      + 19306175000000000000000000000000000000000000000000000000000030544363770859350000000000000000000000000000000000000 * r ^ 6
      + 441284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * r ^ 7) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_tail_B (r : ℝ) (hr0 : 0 ≤ r) :
    Hpoly (32 + (34 - 32) * r) ((-16) + ((-17) - (-16)) * r) ≤ 0 := by
  have hid : Hpoly (32 + (34 - 32) * r) ((-16) + ((-17) - (-16)) * r) = -((
      74626014491510871756241612863999999970345081825237401599998588293683936671825919999999999999999999999999999999999999
      + 32648688932044992799062153215999999990732838070386687999999470610131476251934720000000000000000000000000000000000000 * r
      + 6121603699285524814287076863999999998841604758798335999999917282833043164364800000000000000000000000000000000000000 * r ^ 2
      + 637665691883761092261961535999999999927600297424895999999993106902753597030400000000000000000000000000000000000000 * r ^ 3
      + 39854080000000001441593148999999999997737509294527999999999676886066574860800000000000000000000000000000000000000 * r ^ 4
      + 1494527999999999999999999999999999999971718866181599999999991922151664371520000000000000000000000000000000000000 * r ^ 5
      + 31135999999999999999999999999999999999999999999999999999999915855746503870000000000000000000000000000000000000 * r ^ 6
      + 278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * r ^ 7) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_tail_C (r : ℝ) (hr0 : 0 ≤ r) :
    Hpoly ((-44) + ((-45) - (-44)) * r) (0 + (0 - 0) * r) ≤ 0 := by
  have hid : Hpoly ((-44) + ((-45) - (-44)) * r) (0 + (0 - 0) * r) = -((
      319260298355308618310075079999999999999999999703150796800005218607817227903999999999999999999999999999999999999999999
      + 50793001600771427678189279999999999999999999966267136000000711628338712896000000000000000000000000000000000000000000 * r
      + 3463213519672495807779179999999999999999999998466688000000040433428335960000000000000000000000000000000000000000000 * r ^ 2
      + 131183154058124963754229999999999999999999999965152000000001225255404120000000000000000000000000000000000000000000 * r ^ 3
      + 2981439999999999794058124999999999999999999999604000000000020885035297500000000000000000000000000000000000000000 * r ^ 4
      + 40655999999999999999999999999999999999999999998200000000000189863957250000000000000000000000000000000000000000 * r ^ 5
      + 308000000000000000000000000000000000000000000000000000000000719181656250000000000000000000000000000000000000 * r ^ 6
      + 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * r ^ 7) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem cert_tail_D (r : ℝ) (hr0 : 0 ≤ r) :
    Hpoly (10 + (12 - 10) * r) ((-45) + ((-54) - (-45)) * r) ≤ 0 := by
  have hid : Hpoly (10 + (12 - 10) * r) ((-45) + ((-54) - (-45)) * r) = -((
      441971285725702722769547738124999999934020029071067499999998233993317120925468749999999999999999999999999999999999999
      + 618770273473222329755643790499999999934020029071067499999997880791980545110562500000000000000000000000000000000000000 * r
      + 371265242314531930480693137149999999973608011628426999999998940395990272555281250000000000000000000000000000000000000 * r ^ 2
      + 123755482809783109917425751619999999994721602325685399999999717438930739348075000000000000000000000000000000000000000 * r ^ 3
      + 24751116249999999045871287580999999999472160232568539999999957615839610902211250000000000000000000000000000000000000 * r ^ 4
      + 2970133949999999999999999999999999999978886409302741599999996609267168872176900000000000000000000000000000000000000 * r ^ 5
      + 198008929999999999999999999999999999999999999999999999999999886975572295739230000000000000000000000000000000000000 * r ^ 6
      + 5657398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * r ^ 7) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold Hpoly
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

theorem segment_g1_01 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-25) + ((-11 / 2) - (-25)) * r) ((125 / 4) + ((61 / 10) - (125 / 4)) * r) ≤ 0 := by
  exact cert_g1_01_0 r hr0 hr1

theorem segment_g1_12 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * r) ((61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * r) ≤ 0 := by
  by_cases h0 : r ≤ (1 / 2)
  · have ht0 : 0 ≤ (r - 0) / (1 / 2) := by norm_num; linarith
    have ht1 : ((r - 0) / (1 / 2)) ≤ 1 := by norm_num; linarith
    have hx : (-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * r = (-11 / 2) + ((-2749999886297 / 1000000000000) - (-11 / 2)) * ((r - 0) / (1 / 2)) := by ring
    have hy : (61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * r = (61 / 10) + ((7907859085841 / 2000000000000) - (61 / 10)) * ((r - 0) / (1 / 2)) := by ring
    rw [hx, hy]
    exact cert_g1_12_0 ((r - 0) / (1 / 2)) ht0 ht1
  ·
    by_cases h1 : r ≤ (3 / 4)
    · have ht0 : 0 ≤ (r - (1 / 2)) / (1 / 4) := by norm_num; linarith
      have ht1 : ((r - (1 / 2)) / (1 / 4)) ≤ 1 := by norm_num; linarith
      have hx : (-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * r = (-2749999886297 / 1000000000000) + ((-2749999658891 / 2000000000000) - (-2749999886297 / 1000000000000)) * ((r - (1 / 2)) / (1 / 4)) := by ring
      have hy : (61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * r = (7907859085841 / 2000000000000) + ((11523577257523 / 4000000000000) - (7907859085841 / 2000000000000)) * ((r - (1 / 2)) / (1 / 4)) := by ring
      rw [hx, hy]
      exact cert_g1_12_1 ((r - (1 / 2)) / (1 / 4)) ht0 ht1
    ·
      by_cases h2 : r ≤ (7 / 8)
      · have ht0 : 0 ≤ (r - (3 / 4)) / (1 / 8) := by norm_num; linarith
        have ht1 : ((r - (3 / 4)) / (1 / 8)) ≤ 1 := by norm_num; linarith
        have hx : (-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * r = (-2749999658891 / 2000000000000) + ((-2749999204079 / 4000000000000) - (-2749999658891 / 2000000000000)) * ((r - (3 / 4)) / (1 / 8)) := by ring
        have hy : (61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * r = (11523577257523 / 4000000000000) + ((18755013600887 / 8000000000000) - (11523577257523 / 4000000000000)) * ((r - (3 / 4)) / (1 / 8)) := by ring
        rw [hx, hy]
        exact cert_g1_12_2 ((r - (3 / 4)) / (1 / 8)) ht0 ht1
      ·
        have ht0 : 0 ≤ (r - (7 / 8)) / (1 / 8) := by norm_num; linarith
        have ht1 : ((r - (7 / 8)) / (1 / 8)) ≤ 1 := by norm_num; linarith
        have hx : (-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * r = (-2749999204079 / 4000000000000) + ((113703 / 500000000000) - (-2749999204079 / 4000000000000)) * ((r - (7 / 8)) / (1 / 8)) := by ring
        have hy : (61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * r = (18755013600887 / 8000000000000) + ((1807859085841 / 1000000000000) - (18755013600887 / 8000000000000)) * ((r - (7 / 8)) / (1 / 8)) := by ring
        rw [hx, hy]
        exact cert_g1_12_3 ((r - (7 / 8)) / (1 / 8)) ht0 ht1

theorem segment_g1_23 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((113703 / 500000000000) + ((637965515723 / 200000000000) - (113703 / 500000000000)) * r) ((1807859085841 / 1000000000000) + ((-19999999917 / 40000000000) - (1807859085841 / 1000000000000)) * r) ≤ 0 := by
  exact cert_g1_23_0 r hr0 hr1

theorem segment_g1_34 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((637965515723 / 200000000000) + (32 - (637965515723 / 200000000000)) * r) ((-19999999917 / 40000000000) + ((-16) - (-19999999917 / 40000000000)) * r) ≤ 0 := by
  exact cert_g1_34_0 r hr0 hr1

theorem segment_g2_01 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-44) + ((-3189827584479 / 1000000000000) - (-44)) * r) (0 + ((-20000000083 / 40000000000) - 0) * r) ≤ 0 := by
  exact cert_g2_01_0 r hr0 hr1

theorem segment_g2_12 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((-3189827584479 / 1000000000000) + ((1069 / 1000000000000) - (-3189827584479 / 1000000000000)) * r) ((-20000000083 / 40000000000) + ((-702993139511 / 200000000000) - (-20000000083 / 40000000000)) * r) ≤ 0 := by
  exact cert_g2_12_0 r hr0 hr1

theorem segment_g2_23 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Hpoly ((1069 / 1000000000000) + (10 - (1069 / 1000000000000)) * r) ((-702993139511 / 200000000000) + ((-45) - (-702993139511 / 200000000000)) * r) ≤ 0 := by
  exact cert_g2_23_0 r hr0 hr1

end Counterexample.S7Proof
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/BarrierGraphs.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

noncomputable section
namespace Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def l1_01 (x : ℝ) : ℝ := (955 / 3962) * x + (-31775 / 7924)
def l1_12 (x : ℝ) : ℝ := (-539296338829 / 44668564793666) * x + (4076722807313861 / 446685647936660)
def l1_23 (x : ℝ) : ℝ := (-1220013986006 / 25180573091109) * x + (47287422848540256709986673 / 5036114618221800000000000)
def l1_34 (x : ℝ) : ℝ := (-7548137935033 / 41210172423045) * x + (287305378858768 / 41210172423045)
def l2_01 (x : ℝ) : ℝ := (160740689651709 / 206050862085905) * x + (180400000748660 / 41210172417181)
def l2_12 (x : ℝ) : ℝ := (-578879533802 / 7002250177415) * x + (22984875809240463303357391 / 1400450035483000000000000)
def l2_23 (x : ℝ) : ℝ := (-167425171516501 / 215940137204435) * x + (288227186805049 / 43188027440887)

def phi1 (x : ℝ) : ℝ :=
  max (-(3 / 14 : ℝ) * x)
    (max (l1_34 x) (max (l1_23 x) (max (l1_12 x) (min (l1_01 x) ((9 / 40 : ℝ) * x)))))

def phi2 (x : ℝ) : ℝ :=
  max (-(37 / 46 : ℝ) * x)
    (max (l2_23 x) (max (l2_12 x) (max (l2_01 x) ((4 / 5 : ℝ) * x))))

theorem continuous_phi1 : Continuous phi1 := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  fun_prop

theorem continuous_phi2 : Continuous phi2 := by
  unfold phi2 l2_01 l2_12 l2_23
  fun_prop

def G1 (z : ℂ) : ℝ := eta z - phi1 (xi z)
def G2 (z : ℂ) : ℝ := -eta z - phi2 (xi z)

theorem continuous_G1 : Continuous G1 :=
  continuous_eta.sub (continuous_phi1.comp continuous_xi)

theorem continuous_G2 : Continuous G2 :=
  continuous_eta.neg.sub (continuous_phi2.comp continuous_xi)

theorem affine_le_abs (m b L C x : ℝ)
    (hm0 : -L ≤ m) (hm1 : m ≤ L) (hb : b ≤ C) :
    m * x + b ≤ L * |x| + C := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h := mul_le_mul_of_nonneg_right hm1 hx
    nlinarith
  · rw [abs_of_nonpos hx]
    have h := mul_le_mul_of_nonpos_right hm0 hx
    nlinarith

theorem l1_01_upper (x : ℝ) : l1_01 x ≤ (1 / 4) * |x| + 12 := by
  unfold l1_01
  apply affine_le_abs <;> norm_num

theorem l1_12_upper (x : ℝ) : l1_12 x ≤ (1 / 4) * |x| + 12 := by
  unfold l1_12
  apply affine_le_abs <;> norm_num

theorem l1_23_upper (x : ℝ) : l1_23 x ≤ (1 / 4) * |x| + 12 := by
  unfold l1_23
  apply affine_le_abs <;> norm_num

theorem l1_34_upper (x : ℝ) : l1_34 x ≤ (1 / 4) * |x| + 12 := by
  unfold l1_34
  apply affine_le_abs <;> norm_num

theorem l2_01_upper (x : ℝ) : l2_01 x ≤ 1 * |x| + 18 := by
  unfold l2_01
  apply affine_le_abs <;> norm_num

theorem l2_12_upper (x : ℝ) : l2_12 x ≤ 1 * |x| + 18 := by
  unfold l2_12
  apply affine_le_abs <;> norm_num

theorem l2_23_upper (x : ℝ) : l2_23 x ≤ 1 * |x| + 18 := by
  unfold l2_23
  apply affine_le_abs <;> norm_num

theorem phi1_upper (x : ℝ) : phi1 x ≤ (1 / 4 : ℝ) * |x| + 12 := by
  unfold phi1
  refine max_le ?_ (max_le (l1_34_upper x)
    (max_le (l1_23_upper x) (max_le (l1_12_upper x) ?_)))
  · simpa using (affine_le_abs (-(3 / 14)) 0 (1 / 4) 12 x
      (by norm_num) (by norm_num) (by norm_num))
  · exact (min_le_left _ _).trans (l1_01_upper x)

theorem phi2_upper (x : ℝ) : phi2 x ≤ |x| + 18 := by
  unfold phi2
  refine max_le ?_ (max_le (by simpa using l2_23_upper x)
    (max_le (by simpa using l2_12_upper x) (max_le (by simpa using l2_01_upper x) ?_)))
  · simpa using (affine_le_abs (-(37 / 46)) 0 1 18 x
      (by norm_num) (by norm_num) (by norm_num))
  · simpa using (affine_le_abs (4 / 5) 0 1 18 x
      (by norm_num) (by norm_num) (by norm_num))

theorem phi1_region_0 (x : ℝ) (hlo : 250 ≤ x) :
    phi1 x = (9 / 40) * x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi1_region_1 (x : ℝ) (hlo : (519 / 10) ≤ x) (hhi : x ≤ 250) :
    phi1 x = l1_01 x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi1_region_2 (x : ℝ) (hlo : (3615717603167 / 500000000000) ≤ x) (hhi : x ≤ (519 / 10)) :
    phi1 x = l1_12 x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi1_region_3 (x : ℝ) (hlo : (-717965515391 / 40000000000) ≤ x) (hhi : x ≤ (3615717603167 / 500000000000)) :
    phi1 x = l1_23 x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi1_region_4 (x : ℝ) (hlo : (-224) ≤ x) (hhi : x ≤ (-717965515391 / 40000000000)) :
    phi1 x = l1_34 x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi1_region_5 (x : ℝ) (hhi : x ≤ (-224)) :
    phi1 x = (-3 / 14) * x := by
  unfold phi1 l1_01 l1_12 l1_23 l1_34
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi2_region_0 (x : ℝ) (hlo : 220 ≤ x) :
    phi2 x = (4 / 5) * x := by
  unfold phi2 l2_01 l2_12 l2_23
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi2_region_1 (x : ℝ) (hlo : (2789827582819 / 200000000000) ≤ x) (hhi : x ≤ 220) :
    phi2 x = l2_01 x := by
  unfold phi2 l2_01 l2_12 l2_23
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi2_region_2 (x : ℝ) (hlo : (-2811972559113 / 200000000000) ≤ x) (hhi : x ≤ (2789827582819 / 200000000000)) :
    phi2 x = l2_12 x := by
  unfold phi2 l2_01 l2_12 l2_23
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi2_region_3 (x : ℝ) (hlo : (-230) ≤ x) (hhi : x ≤ (-2811972559113 / 200000000000)) :
    phi2 x = l2_23 x := by
  unfold phi2 l2_01 l2_12 l2_23
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem phi2_region_4 (x : ℝ) (hhi : x ≤ (-230)) :
    phi2 x = (-37 / 46) * x := by
  unfold phi2 l2_01 l2_12 l2_23
  simp only [max_def, min_def]
  split_ifs <;> linarith

def Hcoord (x e : ℝ) : ℝ :=
  Hpoly ((-5 * x + 4 * e) / 41) ((4 * x + 5 * e) / 41)

theorem graph1_nonpos (x : ℝ) : Hcoord x (phi1 x) ≤ 0 := by
  by_cases h0 : 250 ≤ x
  ·
    rw [phi1_region_0 x h0]
    have hr : 0 ≤ (x / 40 - (25 / 4)) := by linarith
    have hx : (-5 * x + 4 * (((9 / 40) * x))) / 41 = (-25) + ((-29) - (-25)) * (x / 40 - (25 / 4)) := by ring
    have hy : (4 * x + 5 * (((9 / 40) * x))) / 41 = (125 / 4) + ((145 / 4) - (125 / 4)) * (x / 40 - (25 / 4)) := by ring
    unfold Hcoord
    rw [hx, hy]
    exact cert_tail_A (x / 40 - (25 / 4)) hr
  ·
    by_cases h1 : (519 / 10) ≤ x
    ·
      have hxhi : x ≤ 250 := by linarith
      rw [phi1_region_1 x h1 hxhi]
      unfold l1_01
      have hr0 : 0 ≤ ((250 - x) / (1981 / 10)) := by norm_num; linarith
      have hr1 : ((250 - x) / (1981 / 10)) ≤ 1 := by norm_num; linarith
      have hx : (-5 * x + 4 * (((955 / 3962) * x + (-31775 / 7924)))) / 41 = (-25) + ((-11 / 2) - (-25)) * ((250 - x) / (1981 / 10)) := by ring
      have hy : (4 * x + 5 * (((955 / 3962) * x + (-31775 / 7924)))) / 41 = (125 / 4) + ((61 / 10) - (125 / 4)) * ((250 - x) / (1981 / 10)) := by ring
      unfold Hcoord
      rw [hx, hy]
      exact segment_g1_01 ((250 - x) / (1981 / 10)) hr0 hr1
    ·
      by_cases h2 : (3615717603167 / 500000000000) ≤ x
      ·
        have hxhi : x ≤ (519 / 10) := by linarith
        rw [phi1_region_2 x h2 hxhi]
        unfold l1_12
        have hr0 : 0 ≤ (((519 / 10) - x) / (22334282396833 / 500000000000)) := by norm_num; linarith
        have hr1 : (((519 / 10) - x) / (22334282396833 / 500000000000)) ≤ 1 := by norm_num; linarith
        have hx : (-5 * x + 4 * (((-539296338829 / 44668564793666) * x + (4076722807313861 / 446685647936660)))) / 41 = (-11 / 2) + ((113703 / 500000000000) - (-11 / 2)) * (((519 / 10) - x) / (22334282396833 / 500000000000)) := by ring
        have hy : (4 * x + 5 * (((-539296338829 / 44668564793666) * x + (4076722807313861 / 446685647936660)))) / 41 = (61 / 10) + ((1807859085841 / 1000000000000) - (61 / 10)) * (((519 / 10) - x) / (22334282396833 / 500000000000)) := by ring
        unfold Hcoord
        rw [hx, hy]
        exact segment_g1_12 (((519 / 10) - x) / (22334282396833 / 500000000000)) hr0 hr1
      ·
        by_cases h3 : (-717965515391 / 40000000000) ≤ x
        ·
          have hxhi : x ≤ (3615717603167 / 500000000000) := by linarith
          rw [phi1_region_3 x h3 hxhi]
          unfold l1_23
          have hr0 : 0 ≤ (((3615717603167 / 500000000000) - x) / (25180573091109 / 1000000000000)) := by norm_num; linarith
          have hr1 : (((3615717603167 / 500000000000) - x) / (25180573091109 / 1000000000000)) ≤ 1 := by norm_num; linarith
          have hx : (-5 * x + 4 * (((-1220013986006 / 25180573091109) * x + (47287422848540256709986673 / 5036114618221800000000000)))) / 41 = (113703 / 500000000000) + ((637965515723 / 200000000000) - (113703 / 500000000000)) * (((3615717603167 / 500000000000) - x) / (25180573091109 / 1000000000000)) := by ring
          have hy : (4 * x + 5 * (((-1220013986006 / 25180573091109) * x + (47287422848540256709986673 / 5036114618221800000000000)))) / 41 = (1807859085841 / 1000000000000) + ((-19999999917 / 40000000000) - (1807859085841 / 1000000000000)) * (((3615717603167 / 500000000000) - x) / (25180573091109 / 1000000000000)) := by ring
          unfold Hcoord
          rw [hx, hy]
          exact segment_g1_23 (((3615717603167 / 500000000000) - x) / (25180573091109 / 1000000000000)) hr0 hr1
        ·
          by_cases h4 : (-224) ≤ x
          ·
            have hxhi : x ≤ (-717965515391 / 40000000000) := by linarith
            rw [phi1_region_4 x h4 hxhi]
            unfold l1_34
            have hr0 : 0 ≤ (((-717965515391 / 40000000000) - x) / (8242034484609 / 40000000000)) := by norm_num; linarith
            have hr1 : (((-717965515391 / 40000000000) - x) / (8242034484609 / 40000000000)) ≤ 1 := by norm_num; linarith
            have hx : (-5 * x + 4 * (((-7548137935033 / 41210172423045) * x + (287305378858768 / 41210172423045)))) / 41 = (637965515723 / 200000000000) + (32 - (637965515723 / 200000000000)) * (((-717965515391 / 40000000000) - x) / (8242034484609 / 40000000000)) := by ring
            have hy : (4 * x + 5 * (((-7548137935033 / 41210172423045) * x + (287305378858768 / 41210172423045)))) / 41 = (-19999999917 / 40000000000) + ((-16) - (-19999999917 / 40000000000)) * (((-717965515391 / 40000000000) - x) / (8242034484609 / 40000000000)) := by ring
            unfold Hcoord
            rw [hx, hy]
            exact segment_g1_34 (((-717965515391 / 40000000000) - x) / (8242034484609 / 40000000000)) hr0 hr1
          ·
            have hxlo : x ≤ (-224) := by linarith
            rw [phi1_region_5 x hxlo]
            have hr : 0 ≤ (x / (-14) - 16) := by linarith
            have hx : (-5 * x + 4 * (((-3 / 14) * x))) / 41 = 32 + (34 - 32) * (x / (-14) - 16) := by ring
            have hy : (4 * x + 5 * (((-3 / 14) * x))) / 41 = (-16) + ((-17) - (-16)) * (x / (-14) - 16) := by ring
            unfold Hcoord
            rw [hx, hy]
            exact cert_tail_B (x / (-14) - 16) hr

theorem graph2_nonpos (x : ℝ) : Hcoord x (-phi2 x) ≤ 0 := by
  by_cases h0 : 220 ≤ x
  ·
    rw [phi2_region_0 x h0]
    have hr : 0 ≤ (x / 5 - 44) := by linarith
    have hx : (-5 * x + 4 * (-((4 / 5) * x))) / 41 = (-44) + ((-45) - (-44)) * (x / 5 - 44) := by ring
    have hy : (4 * x + 5 * (-((4 / 5) * x))) / 41 = 0 + (0 - 0) * (x / 5 - 44) := by ring
    unfold Hcoord
    rw [hx, hy]
    exact cert_tail_C (x / 5 - 44) hr
  ·
    by_cases h1 : (2789827582819 / 200000000000) ≤ x
    ·
      have hxhi : x ≤ 220 := by linarith
      rw [phi2_region_1 x h1 hxhi]
      unfold l2_01
      have hr0 : 0 ≤ ((220 - x) / (41210172417181 / 200000000000)) := by norm_num; linarith
      have hr1 : ((220 - x) / (41210172417181 / 200000000000)) ≤ 1 := by norm_num; linarith
      have hx : (-5 * x + 4 * (-((160740689651709 / 206050862085905) * x + (180400000748660 / 41210172417181)))) / 41 = (-44) + ((-3189827584479 / 1000000000000) - (-44)) * ((220 - x) / (41210172417181 / 200000000000)) := by ring
      have hy : (4 * x + 5 * (-((160740689651709 / 206050862085905) * x + (180400000748660 / 41210172417181)))) / 41 = 0 + ((-20000000083 / 40000000000) - 0) * ((220 - x) / (41210172417181 / 200000000000)) := by ring
      unfold Hcoord
      rw [hx, hy]
      exact segment_g2_01 ((220 - x) / (41210172417181 / 200000000000)) hr0 hr1
    ·
      by_cases h2 : (-2811972559113 / 200000000000) ≤ x
      ·
        have hxhi : x ≤ (2789827582819 / 200000000000) := by linarith
        rw [phi2_region_2 x h2 hxhi]
        unfold l2_12
        have hr0 : 0 ≤ (((2789827582819 / 200000000000) - x) / (1400450035483 / 50000000000)) := by norm_num; linarith
        have hr1 : (((2789827582819 / 200000000000) - x) / (1400450035483 / 50000000000)) ≤ 1 := by norm_num; linarith
        have hx : (-5 * x + 4 * (-((-578879533802 / 7002250177415) * x + (22984875809240463303357391 / 1400450035483000000000000)))) / 41 = (-3189827584479 / 1000000000000) + ((1069 / 1000000000000) - (-3189827584479 / 1000000000000)) * (((2789827582819 / 200000000000) - x) / (1400450035483 / 50000000000)) := by ring
        have hy : (4 * x + 5 * (-((-578879533802 / 7002250177415) * x + (22984875809240463303357391 / 1400450035483000000000000)))) / 41 = (-20000000083 / 40000000000) + ((-702993139511 / 200000000000) - (-20000000083 / 40000000000)) * (((2789827582819 / 200000000000) - x) / (1400450035483 / 50000000000)) := by ring
        unfold Hcoord
        rw [hx, hy]
        exact segment_g2_12 (((2789827582819 / 200000000000) - x) / (1400450035483 / 50000000000)) hr0 hr1
      ·
        by_cases h3 : (-230) ≤ x
        ·
          have hxhi : x ≤ (-2811972559113 / 200000000000) := by linarith
          rw [phi2_region_3 x h3 hxhi]
          unfold l2_23
          have hr0 : 0 ≤ (((-2811972559113 / 200000000000) - x) / (43188027440887 / 200000000000)) := by norm_num; linarith
          have hr1 : (((-2811972559113 / 200000000000) - x) / (43188027440887 / 200000000000)) ≤ 1 := by norm_num; linarith
          have hx : (-5 * x + 4 * (-((-167425171516501 / 215940137204435) * x + (288227186805049 / 43188027440887)))) / 41 = (1069 / 1000000000000) + (10 - (1069 / 1000000000000)) * (((-2811972559113 / 200000000000) - x) / (43188027440887 / 200000000000)) := by ring
          have hy : (4 * x + 5 * (-((-167425171516501 / 215940137204435) * x + (288227186805049 / 43188027440887)))) / 41 = (-702993139511 / 200000000000) + ((-45) - (-702993139511 / 200000000000)) * (((-2811972559113 / 200000000000) - x) / (43188027440887 / 200000000000)) := by ring
          unfold Hcoord
          rw [hx, hy]
          exact segment_g2_23 (((-2811972559113 / 200000000000) - x) / (43188027440887 / 200000000000)) hr0 hr1
        ·
          have hxlo : x ≤ (-230) := by linarith
          rw [phi2_region_4 x hxlo]
          have hr : 0 ≤ (x / (-46) - 5) := by linarith
          have hx : (-5 * x + 4 * (-((-37 / 46) * x))) / 41 = 10 + (12 - 10) * (x / (-46) - 5) := by ring
          have hy : (4 * x + 5 * (-((-37 / 46) * x))) / 41 = (-45) + ((-54) - (-45)) * (x / (-46) - 5) := by ring
          unfold Hcoord
          rw [hx, hy]
          exact cert_tail_D (x / (-46) - 5) hr

theorem G1_zero_norm (w : ℂ) (hw : G1 w = 0) :
    1 ≤ ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ := by
  have he : eta w = phi1 (xi w) := sub_eq_zero.mp hw
  apply norm_ge_one_of_Hpoly
  have h := graph1_nonpos (xi w)
  unfold Hcoord at h
  rw [← he, ← re_from_coordinates w, ← im_from_coordinates w] at h
  exact h

theorem G2_zero_norm (w : ℂ) (hw : G2 w = 0) :
    1 ≤ ‖f.eval ((ρ : ℂ) * (ε : ℂ) * w)‖ := by
  have he : eta w = -phi2 (xi w) := by unfold G2 at hw; linarith
  apply norm_ge_one_of_Hpoly
  have h := graph2_nonpos (xi w)
  unfold Hcoord at h
  rw [← he, ← re_from_coordinates w, ← im_from_coordinates w] at h
  exact h

end Counterexample.S7Proof
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/BarrierSigns.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

noncomputable section
namespace Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def centre : ℂ := ((823247 / 1000000 : ℝ) : ℂ) * Complex.I

theorem near_coordinates (w : ℂ) (hw : ‖w - centre‖ < 1 / 1000) :
    3 < xi w ∧ xi w < 4 ∧ 3 < eta w ∧ eta w < 5 := by
  have hx := (Complex.abs_re_le_norm (w - centre)).trans_lt hw
  have hy := (Complex.abs_im_le_norm (w - centre)).trans_lt hw
  norm_num [centre, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] at hx hy
  obtain ⟨hx0, hx1⟩ := abs_lt.mp hx
  obtain ⟨hy0, hy1⟩ := abs_lt.mp hy
  unfold xi eta
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem G1_negative_near (w : ℂ) (hw : ‖w - centre‖ < 1 / 1000) : G1 w < 0 := by
  obtain ⟨hx0, hx1, he0, he1⟩ := near_coordinates w hw
  have hp : l1_23 (xi w) ≤ phi1 (xi w) := by
    unfold phi1
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hl : 9 < l1_23 (xi w) := by unfold l1_23; linarith
  unfold G1
  linarith

theorem G2_negative_near (w : ℂ) (hw : ‖w - centre‖ < 1 / 1000) : G2 w < 0 := by
  obtain ⟨hx0, hx1, he0, he1⟩ := near_coordinates w hw
  have hp : l2_12 (xi w) ≤ phi2 (xi w) := by
    unfold phi2
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hl : 16 < l2_12 (xi w) := by unfold l2_12; linarith
  unfold G2
  linarith

/-- Only coarse Taylor brackets are required; no algebraic minimal polynomial
or floating-point approximation to a trigonometric value is used. -/
theorem trig_small (x : ℝ) (hlo : 3 / 14 ≤ x) (hhi : x ≤ 1 / 4) :
    1 / 5 ≤ Real.sin x ∧ Real.sin x ≤ 1 / 4 ∧
      31 / 32 ≤ Real.cos x ∧ Real.cos x ≤ 1 := by
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs := Real.sin_gt_sub_cube hx
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := pow_le_pow_left₀ hx.le hhi 2
  have h3 := pow_le_pow_left₀ hx.le hhi 3
  norm_num at h2 h3
  exact ⟨by linarith, (Real.sin_le hx.le).trans hhi,
    by linarith, Real.cos_le_one x⟩

theorem trig_medium (x : ℝ) (hlo : 3 / 7 ≤ x) (hhi : x ≤ 1 / 2) :
    1 / 3 ≤ Real.sin x ∧ Real.sin x ≤ 1 / 2 ∧
      7 / 8 ≤ Real.cos x ∧ Real.cos x ≤ 1 := by
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs := Real.sin_gt_sub_cube hx
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := pow_le_pow_left₀ hx.le hhi 2
  have h3 := pow_le_pow_left₀ hx.le hhi 3
  norm_num at h2 h3
  exact ⟨by linarith, (Real.sin_le hx.le).trans hhi,
    by linarith, Real.cos_le_one x⟩

theorem trig_large (x : ℝ) (hlo : 6 / 7 ≤ x) (hhi : x ≤ 1) :
    1 / 2 ≤ Real.sin x ∧ 1 / 2 ≤ Real.cos x := by
  have hx : 0 < x := by linarith
  have hs := Real.sin_gt_sub_cube hx
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  have h3 : x ^ 3 ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem pi_coarse : (3 : ℝ) < Real.pi ∧ Real.pi < 7 / 2 := by
  exact ⟨Real.pi_gt_three, by linarith [Real.pi_lt_d2]⟩

theorem u_form (j : ℕ) :
    u j = Complex.exp ((((2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ)) * Complex.I) := by
  unfold u
  congr 1
  push_cast
  <;> ring

theorem u_re (j : ℕ) : (u j).re = Real.cos (2 * Real.pi * (j : ℝ) / 7) := by
  rw [u_form]
  exact Complex.exp_ofReal_mul_I_re _

theorem u_im (j : ℕ) : (u j).im = Real.sin (2 * Real.pi * (j : ℝ) / 7) := by
  rw [u_form]
  exact Complex.exp_ofReal_mul_I_im _

theorem norm_u (j : ℕ) : ‖u j‖ = 1 := by
  rw [u_form]
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem u2_re : (u 2).re = -Real.sin (Real.pi / 14) := by
  rw [u_re]
  have h : 2 * Real.pi * (2 : ℝ) / 7 = Real.pi / 2 + Real.pi / 14 := by ring
  norm_num only
  rw [h]
  simp [Real.cos_add]

theorem u2_im : (u 2).im = Real.cos (Real.pi / 14) := by
  rw [u_im]
  have h : 2 * Real.pi * (2 : ℝ) / 7 = Real.pi / 2 + Real.pi / 14 := by ring
  norm_num only
  rw [h]
  simp [Real.sin_add]

theorem u4_re : (u 4).re = -Real.cos (Real.pi / 7) := by
  rw [u_re]
  have h : 2 * Real.pi * (4 : ℝ) / 7 = Real.pi + Real.pi / 7 := by ring
  norm_num only
  rw [h]
  simp [Real.cos_add]

theorem u4_im : (u 4).im = -Real.sin (Real.pi / 7) := by
  rw [u_im]
  have h : 2 * Real.pi * (4 : ℝ) / 7 = Real.pi + Real.pi / 7 := by ring
  norm_num only
  rw [h]
  simp [Real.sin_add]

theorem u5_re : (u 5).re = -Real.sin (Real.pi / 14) := by
  rw [u_re]
  have h : 2 * Real.pi * (5 : ℝ) / 7 = Real.pi + (Real.pi / 2 - Real.pi / 14) := by ring
  norm_num only
  rw [h]
  simp [Real.cos_add, Real.cos_sub]

theorem u5_im : (u 5).im = -Real.cos (Real.pi / 14) := by
  rw [u_im]
  have h : 2 * Real.pi * (5 : ℝ) / 7 = Real.pi + (Real.pi / 2 - Real.pi / 14) := by ring
  norm_num only
  rw [h]
  simp [Real.sin_add, Real.sin_sub]

theorem centre1_margin (j : ℕ) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    3 / 2 ≤ eta (u j) - (1 / 4 : ℝ) * |xi (u j)| := by
  rcases hj with rfl | rfl | rfl
  · norm_num [eta, xi, u]
  · obtain ⟨hp0, hp1⟩ := pi_coarse
    obtain ⟨hs, hc⟩ := trig_large (2 * Real.pi / 7) (by linarith) (by linarith)
    have he : 9 / 2 ≤ eta (u 1) := by
      unfold eta
      rw [u_re, u_im]
      norm_num only [mul_one]
      linarith
    have hx := abs_xi_le (u 1)
    rw [norm_u] at hx
    linarith
  · obtain ⟨hp0, hp1⟩ := pi_coarse
    obtain ⟨hs0, hs1, hc0, hc1⟩ := trig_small (Real.pi / 14) (by linarith) (by linarith)
    have he : 123 / 32 ≤ eta (u 2) := by
      unfold eta
      rw [u2_re, u2_im]
      linarith
    have hx := abs_xi_le (u 2)
    rw [norm_u] at hx
    linarith

theorem centre2_margin (j : ℕ) (hj : j = 4 ∨ j = 5) :
    2 ≤ -eta (u j) - |xi (u j)| := by
  rcases hj with rfl | rfl
  · obtain ⟨hp0, hp1⟩ := pi_coarse
    obtain ⟨hs0, hs1, hc0, hc1⟩ := trig_medium (Real.pi / 7) (by linarith) (by linarith)
    have hx : 0 ≤ xi (u 4) := by
      unfold xi
      rw [u4_re, u4_im]
      linarith
    rw [abs_of_nonneg hx]
    unfold eta xi
    rw [u4_re, u4_im]
    linarith
  · obtain ⟨hp0, hp1⟩ := pi_coarse
    obtain ⟨hs0, hs1, hc0, hc1⟩ := trig_small (Real.pi / 14) (by linarith) (by linarith)
    have hx : xi (u 5) ≤ 0 := by
      unfold xi
      rw [u5_re, u5_im]
      linarith
    rw [abs_of_nonpos hx]
    unfold eta xi
    rw [u5_re, u5_im]
    linarith

theorem disk_coordinate_errors (R : ℝ) (hR : 0 < R) (v w : ℂ)
    (hd : ‖w - (R : ℂ) * v‖ < R / 10) :
    |xi w - R * xi v| < 9 * R / 10 ∧
      |eta w - R * eta v| < 9 * R / 10 ∧
      |xi w| < R * |xi v| + 9 * R / 10 := by
  have hx0 := abs_xi_le (w - (R : ℂ) * v)
  have he0 := abs_eta_le (w - (R : ℂ) * v)
  rw [xi_sub, xi_real_mul] at hx0
  rw [eta_sub, eta_real_mul] at he0
  have hx : |xi w - R * xi v| < 9 * R / 10 := by linarith
  have he : |eta w - R * eta v| < 9 * R / 10 := by linarith
  have hh : |xi w| ≤ |xi w - R * xi v| + |R * xi v| := by
    calc
      |xi w| = |(xi w - R * xi v) + R * xi v| := by congr 1; ring
      _ ≤ |xi w - R * xi v| + |R * xi v| := abs_add_le _ _
  rw [abs_mul, abs_of_pos hR] at hh
  exact ⟨hx, he, by linarith⟩

theorem G1_positive_disk (R : ℝ) (hR : 100 ≤ R) (v w : ℂ)
    (hc : 3 / 2 ≤ eta v - (1 / 4 : ℝ) * |xi v|)
    (hd : ‖w - (R : ℂ) * v‖ < R / 10) : 0 < G1 w := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hx, he, ha⟩ := disk_coordinate_errors R hR0 v w hd
  obtain ⟨he0, he1⟩ := abs_lt.mp he
  have hp := phi1_upper (xi w)
  have hcR := mul_le_mul_of_nonneg_left hc hR0.le
  unfold G1
  nlinarith

theorem G2_positive_disk (R : ℝ) (hR : 100 ≤ R) (v w : ℂ)
    (hc : 2 ≤ -eta v - |xi v|)
    (hd : ‖w - (R : ℂ) * v‖ < R / 10) : 0 < G2 w := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hx, he, ha⟩ := disk_coordinate_errors R hR0 v w hd
  obtain ⟨he0, he1⟩ := abs_lt.mp he
  have hp := phi2_upper (xi w)
  have hcR := mul_le_mul_of_nonneg_left hc hR0.le
  unfold G2
  nlinarith

end Counterexample.S7Proof
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/InstanceBarriers.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

/-!
The barrier proof is placed in the child namespace `S7Proof`, alongside its
supporting algebra.  The exported theorem below is part of the successfully
checked dependency chain for `erdos1041_counterexample`.
-/
noncomputable section
namespace Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Positive rescaling of the prescribed physical-coordinate graph barrier. -/
def g1 (z : ℂ) : ℝ := G1 (z / (scaleR : ℂ))
def g2 (z : ℂ) : ℝ := G2 (z / (scaleR : ℂ))

theorem continuous_g1 : Continuous g1 := by
  exact continuous_G1.comp (by fun_prop)

theorem continuous_g2 : Continuous g2 := by
  exact continuous_G2.comp (by fun_prop)

theorem unscale (z : ℂ) :
    (ρ : ℂ) * (ε : ℂ) * (z / (scaleR : ℂ)) = z := by
  rw [← scale_cast, mul_div_assoc', mul_comm (scaleR : ℂ) z, mul_div_assoc,
    div_self scale_ne, mul_one]

theorem scaled_near (zs : ℂ)
    (hnear : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000) :
    ‖zs / (scaleR : ℂ) - centre‖ < 1 / 1000 := by
  have hcentre : (scaleR : ℂ) * centre =
      (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I := by
    rw [scale_cast]
    unfold centre
    norm_num
    <;> ring
  rw [norm_div_sub zs centre scaleR scale_pos, hcentre]
  apply (div_lt_iff₀ scale_pos).2
  simpa [scaleR, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hnear

theorem scaled_root_disk (j : ℕ) (w : ℂ)
    (hw : ‖w - (ρ : ℂ) * u j‖ < (ρ : ℝ) / 10) :
    ‖w / (scaleR : ℂ) - (rootScale : ℂ) * u j‖ < rootScale / 10 := by
  have hm : (scaleR : ℂ) * (rootScale : ℂ) = (ρ : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) scale_rootScale
    simpa using h
  rw [norm_div_sub w ((rootScale : ℂ) * u j) scaleR scale_pos]
  rw [← mul_assoc, hm]
  apply (div_lt_iff₀ scale_pos).2
  have hscale : rootScale / 10 * scaleR = (ρ : ℝ) / 10 := by
    calc
      rootScale / 10 * scaleR = (scaleR * rootScale) / 10 := by ring
      _ = (ρ : ℝ) / 10 := by rw [scale_rootScale]
  simpa only [hscale] using hw

theorem s7_barriers' (zs : ℂ)
    (hnear : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000) :
    ∃ g₁ g₂ : ℂ → ℝ, Continuous g₁ ∧ Continuous g₂ ∧
      (∀ z, g₁ z = 0 → 1 ≤ ‖f.eval z‖) ∧ (∀ z, g₂ z = 0 → 1 ≤ ‖f.eval z‖) ∧
      g₁ zs < 0 ∧ g₂ zs < 0 ∧
      (∀ j : Fin 7, j.val = 0 ∨ j.val = 1 ∨ j.val = 2 →
        ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₁ w) ∧
      (∀ j : Fin 7, j.val = 4 ∨ j.val = 5 →
        ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₂ w) := by
  refine ⟨g1, g2, continuous_g1, continuous_g2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := G1_zero_norm (z / (scaleR : ℂ)) hz
    simpa only [unscale] using h
  · intro z hz
    have h := G2_zero_norm (z / (scaleR : ℂ)) hz
    simpa only [unscale] using h
  · exact G1_negative_near (zs / (scaleR : ℂ)) (scaled_near zs hnear)
  · exact G2_negative_near (zs / (scaleR : ℂ)) (scaled_near zs hnear)
  · intro j hj w hw
    exact G1_positive_disk rootScale rootScale_ge (u j.val) (w / (scaleR : ℂ))
      (centre1_margin j.val hj) (scaled_root_disk j.val w hw)
  · intro j hj w hw
    exact G2_positive_disk rootScale rootScale_ge (u j.val) (w / (scaleR : ℂ))
      (centre2_margin j.val hj) (scaled_root_disk j.val w hw)

end Counterexample.S7Proof
namespace Counterexample

/-- Two explicit continuous barriers separating `zs` from the five roots the
paper does not connect.  S7's obligation, at the shared-interface name. -/
theorem s7_barriers (zs : ℂ)
    (hnear : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
      < (ρ : ℝ) * (ε : ℝ) / 1000) :
    ∃ g₁ g₂ : ℂ → ℝ, Continuous g₁ ∧ Continuous g₂ ∧
      (∀ z, g₁ z = 0 → 1 ≤ ‖f.eval z‖) ∧ (∀ z, g₂ z = 0 → 1 ≤ ‖f.eval z‖) ∧
      g₁ zs < 0 ∧ g₂ zs < 0 ∧
      (∀ j : Fin 7, j.val = 0 ∨ j.val = 1 ∨ j.val = 2 →
        ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₁ w) ∧
      (∀ j : Fin 7, j.val = 4 ∨ j.val = 5 →
        ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₂ w) :=
  S7Proof.s7_barriers' zs hnear

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/Assembly.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Formalisation of §5 (the length obstruction) of `ani_degree7_counterexample.tex`. -/

/-!
# Slice S6: assembly

The shared interface `Defs.lean` carries definitions only; every slice
obligation is proved in its own module and imported here under its original
fully qualified name.

`erdos1041_counterexample_of_slices` treats the eight directly used interface
obligations as hypotheses, with their original types. This separates the
assembly implication from the proofs of the modular hypotheses.
`erdos1041_counterexample` specialises it to the named interface declarations.

The S4 projection certificate already incorporates the S1 projection and sine
identities and the alpha estimate; no S1 obligation is reproved here.

Path length is ENNReal-valued total variation, so the argument also covers
non-rectifiable paths, whose length is top. No rectifiability assumption or
path-reversal lemma is needed.
-/

noncomputable section

namespace Counterexample
namespace AssemblyAux

theorem rho_pos : 0 < (ρ : ℝ) := by
  norm_num [ρ, s]

theorem epsilon_pos : 0 < (ε : ℝ) := by
  norm_num [ε, s]

theorem rho_lt_one : (ρ : ℝ) < 1 := by
  norm_num [ρ, s]

/-- The complete, exact numerical comparison, with the physical scaling kept. -/
theorem rational_margin :
    (2 : ℝ) < (ρ : ℝ) * (2 + (ε : ℝ) * (143 / 1000)) -
      8 / 3 * ((ρ : ℝ) * (ε : ℝ) / 5000) := by
  norm_num [ρ, ε, s]

/-- Factor out the small powers before division and taking a square root. -/
theorem sqrt_le_scaled {r e δ M : ℝ} (hr : 0 < r) (he : 0 < e)
    (hδ : δ ≤ r ^ 7 * e ^ 7 * (36 / 5 / 10 ^ 6))
    (hM : 180 * r ^ 5 * e ^ 5 ≤ M) :
    Real.sqrt (δ / M) ≤ r * e / 5000 := by
  have hcoeff : 0 < (180 : ℝ) * r ^ 5 * e ^ 5 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hr 5)) (pow_pos he 5)
  have hMpos : 0 < M := lt_of_lt_of_le hcoeff hM
  have hmul : δ ≤ (r * e / 5000) ^ 2 * M := calc
    δ ≤ r ^ 7 * e ^ 7 * (36 / 5 / 10 ^ 6) := hδ
    _ = (r * e / 5000) ^ 2 * (180 * r ^ 5 * e ^ 5) := by ring
    _ ≤ (r * e / 5000) ^ 2 * M :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have hdiv : δ / M ≤ (r * e / 5000) ^ 2 := (div_le_iff₀ hMpos).2 hmul
  have hnonneg : 0 ≤ r * e / 5000 :=
    le_of_lt (div_pos (mul_pos hr he) (by norm_num))
  calc
    Real.sqrt (δ / M) ≤ Real.sqrt ((r * e / 5000) ^ 2) :=
      Real.sqrt_le_sqrt hdiv
    _ = r * e / 5000 := Real.sqrt_sq hnonneg

theorem u_three : u 3 = Complex.exp (6 * Real.pi * Complex.I / 7) := by
  unfold u
  congr 1
  norm_num <;> push_cast <;> ring

theorem u_six : u 6 = Complex.exp (-2 * Real.pi * Complex.I / 7) := by
  calc
    u 6 = Complex.exp
        (-2 * Real.pi * Complex.I / 7 + 2 * Real.pi * Complex.I) := by
      unfold u
      congr 1
      norm_num <;> push_cast <;> ring
    _ = Complex.exp (-2 * Real.pi * Complex.I / 7) := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A continuous barrier cannot change from negative to positive in one
component of the strict lemniscate if its zero set is outside that lemniscate. -/
theorem barrier_excludes (p : Polynomial ℂ) (zs w : ℂ)
    (hzs : zs ∈ Omega p) (hw : w ∈ connectedComponentIn (Omega p) zs)
    (g : ℂ → ℝ) (hg : Continuous g)
    (hbar : ∀ z, g z = 0 → 1 ≤ ‖p.eval z‖) (hneg : g zs < 0) :
    ¬ 0 < g w := by
  intro hpos
  have hpre : IsPreconnected (connectedComponentIn (Omega p) zs) :=
    isPreconnected_connectedComponentIn
  have hzero : (0 : ℝ) ∈ g '' connectedComponentIn (Omega p) zs :=
    hpre.intermediate_value (mem_connectedComponentIn hzs) hw
      hg.continuousOn ⟨hneg.le, hpos.le⟩
  obtain ⟨v, hv, hgv⟩ := hzero
  have hvlt : ‖p.eval v‖ < 1 := connectedComponentIn_subset (Omega p) zs hv
  exact (not_lt_of_ge (hbar v hgv)) hvlt

end AssemblyAux

/-- The S6 implication, independently of the proof terms of the slice obligations.
Every hypothesis below is the unchanged type of its corresponding obligation. -/
theorem erdos1041_counterexample_of_slices
    (hS2 :
      ∀ (p : Polynomial ℂ) (hp : 0 < p.natDegree) (z : ℂ) (hz : z ∈ Omega p)
          (w₁ w₂ : ℂ) (hw₁ : w₁ ∈ connectedComponentIn (Omega p) z)
          (hw₂ : w₂ ∈ connectedComponentIn (Omega p) z) (hne : w₁ ≠ w₂)
          (hr₁ : p.IsRoot w₁) (hr₂ : p.IsRoot w₂),
      ∃ cc ∈ connectedComponentIn (Omega p) z, (Polynomial.derivative p).IsRoot cc)
    (hS3 :
      ∀ (p : Polynomial ℂ) (cc : ℂ) (hcc : cc ∈ Omega p)
          (hcrit : (Polynomial.derivative p).IsRoot cc)
          (hv : p.eval cc ≠ 0)
          (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂)
          (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
          (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
          (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
          (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
          (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
            (Polynomial.derivative p).IsRoot c' → c' = cc)
          (hsimple : Polynomial.rootMultiplicity cc (Polynomial.derivative p) = 1)
          (aHat : ℂ) (haHat : aHat ≠ 0) (h : ℝ) (hh : 0 < h)
          (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
          (δ : ℝ) (hδ : δ = 1 - ‖p.eval cc‖) (hδpos : 0 < δ)
          (hδsmall : δ < ‖aHat‖ * h ^ 2 / 4)
          (γ : ℝ → ℂ) (hcont : ContinuousOn γ (Set.Icc 0 1))
          (hγ0 : γ 0 = b₁) (hγ1 : γ 1 = b₂)
          (hγmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ connectedComponentIn (Omega p) cc),
      ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ - 8 / 3 * Real.sqrt (δ / ‖aHat‖))
            ≤ pathLength γ)
    (hS4degree :
      f.Monic ∧ f.natDegree = 7)
    (hS4circle :
      ∀ z, f.IsRoot z → ‖z‖ = (ρ : ℝ))
    (hS4nodup :
      f.roots.Nodup)
    (hS4critical :
      ∃ (zs b₃ b₆ aHat : ℂ) (h : ℝ),
            zs ∈ Omega f ∧
            (Polynomial.derivative f).IsRoot zs ∧
            Polynomial.rootMultiplicity zs (Polynomial.derivative f) = 1 ∧
            (∀ c' ∈ Omega f, (Polynomial.derivative f).IsRoot c' → c' = zs) ∧
            0 < ‖f.eval zs‖ ∧
            0 < 1 - ‖f.eval zs‖ ∧
            1 - ‖f.eval zs‖ ≤ (ρ : ℝ) ^ 7 * (ε : ℝ) ^ 7 * (36 / 5 / 10 ^ 6) ∧
            aHat ≠ 0 ∧ 0 < h ∧
            180 * (ρ : ℝ) ^ 5 * (ε : ℝ) ^ 5 ≤ ‖aHat‖ ∧
            (∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad f zs).eval z / aHat - 1‖ ≤ 1 / 4) ∧
            1 - ‖f.eval zs‖ < ‖aHat‖ * h ^ 2 / 4 ∧
            ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
              < (ρ : ℝ) * (ε : ℝ) / 1000 ∧
            f.IsRoot b₃ ∧ f.IsRoot b₆ ∧ b₃ ≠ b₆ ∧
            ‖b₃ - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 ∧
            ‖b₆ - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 ∧
            (∀ w, f.IsRoot w → ∃ j : Fin 7, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10) ∧
            (∀ w, f.IsRoot w →
              ‖w - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
              w = b₃) ∧
            (∀ w, f.IsRoot w →
              ‖w - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10 →
              w = b₆) ∧
            (ρ : ℝ) * (2 + (ε : ℝ) * (143 / 1000)) ≤ ‖b₃ - zs‖ + ‖b₆ - zs‖)
    (hS5 :
      ∀ (zs b₃ b₆ : ℂ) (hzs : zs ∈ Omega f)
          (hcrit : (Polynomial.derivative f).IsRoot zs)
          (hr₃ : f.IsRoot b₃) (hr₆ : f.IsRoot b₆)
          (hnear₃ : ‖b₃ - (ρ : ℂ) * Complex.exp (6 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10)
          (hnear₆ : ‖b₆ - (ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 7)‖ < (ρ : ℝ) / 10),
      b₃ ∈ connectedComponentIn (Omega f) zs ∧ b₆ ∈ connectedComponentIn (Omega f) zs)
    (hS7 :
      ∀ (zs : ℂ)
          (hnear : ‖zs - (ρ : ℂ) * (ε : ℂ) * (((823247 / 1000000 : ℚ) : ℂ)) * Complex.I‖
            < (ρ : ℝ) * (ε : ℝ) / 1000),
      ∃ g₁ g₂ : ℂ → ℝ, Continuous g₁ ∧ Continuous g₂ ∧
            (∀ z, g₁ z = 0 → 1 ≤ ‖f.eval z‖) ∧ (∀ z, g₂ z = 0 → 1 ≤ ‖f.eval z‖) ∧
            g₁ zs < 0 ∧ g₂ zs < 0 ∧
            (∀ j : Fin 7, j.val = 0 ∨ j.val = 1 ∨ j.val = 2 →
              ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₁ w) ∧
            (∀ j : Fin 7, j.val = 4 ∨ j.val = 5 →
              ∀ w, ‖w - (ρ : ℂ) * u j.val‖ < (ρ : ℝ) / 10 → 0 < g₂ w)) :
    f.Monic ∧ f.natDegree = 7 ∧
    (∀ z, f.IsRoot z → ‖z‖ < 1) ∧
    f.roots.Nodup ∧
    ∀ z₁ z₂, f.IsRoot z₁ → f.IsRoot z₂ → z₁ ≠ z₂ →
      ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = z₁ → γ 1 = z₂ →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖f.eval (γ τ)‖ < 1) →
        (2 : ENNReal) < pathLength γ := by
  obtain ⟨zs, b₃, b₆, aHat, h, hzs_mem, hzs_crit, hzs_simple, hzs_uniq,
      hv_pos, hδ_pos, hδ_le, haHat, hh, haHat_lo, hdisk, hδ_small,
      hzs_near, hb₃_root, hb₆_root, hb_ne, hb₃_near, hb₆_near,
      hroot_near, hb₃_uniq, hb₆_uniq, hproj⟩ := hS4critical
  obtain ⟨g₁, g₂, hg₁cont, hg₂cont, hg₁zero, hg₂zero,
      hg₁zs, hg₂zs, hg₁pos, hg₂pos⟩ := hS7 zs hzs_near

  -- The replacement for the deleted zero-counting obligation: IVT plus S7.
  have hzeros : ∀ w ∈ connectedComponentIn (Omega f) zs,
      f.IsRoot w → w = b₃ ∨ w = b₆ := by
    intro w hw hwroot
    obtain ⟨j, hnear⟩ := hroot_near w hwroot
    by_cases hj3 : j.val = 3
    · left
      apply hb₃_uniq w hwroot
      simpa only [hj3, AssemblyAux.u_three] using hnear
    by_cases hj6 : j.val = 6
    · right
      apply hb₆_uniq w hwroot
      simpa only [hj6, AssemblyAux.u_six] using hnear
    have hjlt : j.val < 7 := j.isLt
    have hjother : (j.val = 0 ∨ j.val = 1 ∨ j.val = 2) ∨
        (j.val = 4 ∨ j.val = 5) := by omega
    rcases hjother with hjleft | hjright
    · exact False.elim
        (AssemblyAux.barrier_excludes f zs w hzs_mem hw g₁
          hg₁cont hg₁zero hg₁zs (hg₁pos j hjleft w hnear))
    · exact False.elim
        (AssemblyAux.barrier_excludes f zs w hzs_mem hw g₂
          hg₂cont hg₂zero hg₂zs (hg₂pos j hjright w hnear))

  obtain ⟨hb₃_mem, hb₆_mem⟩ :=
    hS5 zs b₃ b₆ hzs_mem hzs_crit hb₃_root hb₆_root hb₃_near hb₆_near
  have huniq : ∀ c' ∈ connectedComponentIn (Omega f) zs,
      (Polynomial.derivative f).IsRoot c' → c' = zs := by
    intro c' hc' hcrit
    exact hzs_uniq c' (connectedComponentIn_subset (Omega f) zs hc') hcrit
  have hv : f.eval zs ≠ 0 := norm_pos_iff.mp hv_pos

  have hsqrt : Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) ≤
      (ρ : ℝ) * (ε : ℝ) / 5000 :=
    AssemblyAux.sqrt_le_scaled AssemblyAux.rho_pos AssemblyAux.epsilon_pos
      hδ_le haHat_lo
  have hloss : (8 / 3 : ℝ) * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) ≤
      8 / 3 * ((ρ : ℝ) * (ε : ℝ) / 5000) :=
    mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  have hreal : (2 : ℝ) < ‖b₃ - zs‖ + ‖b₆ - zs‖ -
      8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) :=
    lt_of_lt_of_le AssemblyAux.rational_margin (sub_le_sub hproj hloss)
  have henn : (2 : ENNReal) < ENNReal.ofReal (‖b₃ - zs‖ + ‖b₆ - zs‖ -
      8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖)) := by
    have hpositive : 0 < ‖b₃ - zs‖ + ‖b₆ - zs‖ -
        8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) :=
      lt_trans (by norm_num) hreal
    simpa using (ENNReal.ofReal_lt_ofReal_iff hpositive).2 hreal

  refine ⟨hS4degree.1, hS4degree.2, ?_, hS4nodup, ?_⟩
  · intro z hz
    rw [hS4circle z hz]
    exact AssemblyAux.rho_lt_one
  · intro z₁ z₂ hr₁ hr₂ hne γ hcont hγ0 hγ1 hγOmega
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hpath_subset : γ '' Set.Icc (0 : ℝ) 1 ⊆ Omega f := by
      rintro w ⟨τ, hτ, rfl⟩
      exact hγOmega τ hτ
    have hstart : z₁ ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, h0, hγ0⟩
    have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hcont
    have hpath_component : γ '' Set.Icc (0 : ℝ) 1 ⊆
        connectedComponentIn (Omega f) z₁ :=
      hpre.subset_connectedComponentIn hstart hpath_subset
    have hz₁_mem : z₁ ∈ connectedComponentIn (Omega f) z₁ :=
      hpath_component hstart
    have hz₂_mem : z₂ ∈ connectedComponentIn (Omega f) z₁ :=
      hpath_component ⟨1, h1, hγ1⟩
    have hz₁_Omega : z₁ ∈ Omega f := hpath_subset hstart
    have hdegree : 0 < f.natDegree := by
      rw [hS4degree.2]
      norm_num
    obtain ⟨cc, hcc_mem, hcc_root⟩ :=
      hS2 f hdegree z₁ hz₁_Omega z₁ z₂ hz₁_mem hz₂_mem hne hr₁ hr₂
    have hcc_eq : cc = zs :=
      hzs_uniq cc (connectedComponentIn_subset (Omega f) z₁ hcc_mem) hcc_root
    have hzs_component : zs ∈ connectedComponentIn (Omega f) z₁ := by
      simpa only [hcc_eq] using hcc_mem
    have hcomponent : connectedComponentIn (Omega f) z₁ =
        connectedComponentIn (Omega f) zs := connectedComponentIn_eq hzs_component
    have hγmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        γ τ ∈ connectedComponentIn (Omega f) zs := by
      intro τ hτ
      rw [← hcomponent]
      exact hpath_component ⟨τ, hτ, rfl⟩
    have hz₁_zs : z₁ ∈ connectedComponentIn (Omega f) zs := by
      rw [← hγ0]
      exact hγmem 0 h0
    have hz₂_zs : z₂ ∈ connectedComponentIn (Omega f) zs := by
      rw [← hγ1]
      exact hγmem 1 h1

    -- Use S3 in each endpoint order. The path itself is never reversed.
    rcases hzeros z₁ hz₁_zs hr₁ with h13 | h16
    · rcases hzeros z₂ hz₂_zs hr₂ with h23 | h26
      · exact False.elim (hne (h13.trans h23.symm))
      · have hbound := hS3 f zs hzs_mem hzs_crit hv b₃ b₆ hb_ne
          hb₃_mem hb₆_mem hb₃_root hb₆_root hzeros huniq hzs_simple
          aHat haHat h hh hdisk (1 - ‖f.eval zs‖) rfl hδ_pos hδ_small
          γ hcont (hγ0.trans h13) (hγ1.trans h26) hγmem
        exact lt_of_lt_of_le henn hbound
    · rcases hzeros z₂ hz₂_zs hr₂ with h23 | h26
      · have hzeros_rev : ∀ w ∈ connectedComponentIn (Omega f) zs,
            f.IsRoot w → w = b₆ ∨ w = b₃ := by
          intro w hw hr
          exact (hzeros w hw hr).symm
        have hbound := hS3 f zs hzs_mem hzs_crit hv b₆ b₃ hb_ne.symm
          hb₆_mem hb₃_mem hb₆_root hb₃_root hzeros_rev huniq hzs_simple
          aHat haHat h hh hdisk (1 - ‖f.eval zs‖) rfl hδ_pos hδ_small
          γ hcont (hγ0.trans h16) (hγ1.trans h23) hγmem
        exact lt_of_lt_of_le henn (by simpa only [add_comm] using hbound)
      · exact False.elim (hne (h16.trans h26.symm))

/-- The original, unchanged S6 target, specialised to the named slice obligations,
each proved in its own module. -/
theorem erdos1041_counterexample :
    f.Monic ∧ f.natDegree = 7 ∧
    (∀ z, f.IsRoot z → ‖z‖ < 1) ∧
    f.roots.Nodup ∧
    ∀ z₁ z₂, f.IsRoot z₁ → f.IsRoot z₂ → z₁ ≠ z₂ →
      ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = z₁ → γ 1 = z₂ →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖f.eval (γ τ)‖ < 1) →
        (2 : ENNReal) < pathLength γ := by
  exact erdos1041_counterexample_of_slices
    s2_two_zeros_gives_critical_point s3_bottleneck_length
    s4_f_monic_degree s4_roots_on_circle s4_roots_nodup s4_instance_critical
    s5_roots_connected_to_critical s7_barriers

end Counterexample
end
/-! ### Upstream module `ErdosProblems/Erdos1041/Counterexample/HausdorffLength.lean` -/

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026. -/

/-!
# Erdős #1041 with length as one-dimensional Hausdorff measure

Formal Conjectures states Erdős #1041 with the length of a path defined as the
one-dimensional Hausdorff measure `μH[1]` of its image. `erdos1041_counterexample`
bounds the total variation of a parametrisation instead. This module proves the
Hausdorff form for the same polynomial `f`, and in a stronger shape: every
preconnected subset of the strict lemniscate `Ω(f)` that contains two distinct
roots has one-dimensional Hausdorff measure greater than two
(`erdos1041_counterexample_hausdorff`). The image of any path joining two roots
is such a set.

The argument reuses the bottleneck geometry of `Bottleneck.lean` and adds no
arc-extraction, rectifiability or length-of-arc lemma. Removing the slit
preimage from the component of `Ω(f)` through the critical point leaves an open
set in which no preconnected subset contains both roots, because the polynomial
restricted there is a covering of a simply connected base. So a preconnected
set `K` through both roots must, for every radius between the slit preimage and
a root, meet the circle of that radius about the critical point inside the
connected component of that root (`bottleneck_sheet_crossing`). The two
components are disjoint open sets, the distance to the critical point is
1-Lipschitz, and on the real line `μH[1]` is Lebesgue measure, so `μH[1] K` is at
least the sum of the two radial lengths (`s3_bottleneck_hausdorff`). That is the
same bound `s3_bottleneck_length` gives for total variation, so the numerical
margin of `Assembly.lean` applies unchanged.

`erdos1041_hausdorff_negation` and `erdos1041_hausdorff_answer_false` state the
Formal Conjectures parent `Erdos1041.erdos_1041` in its own vocabulary, with
`fcLength` its `length`, and refute it.

The mathematics of the counterexample is ani's. The polynomial is the single
member `s = 10⁻⁶` of ani's family fixed in `Defs.lean`.
-/

noncomputable section

open scoped _root_.ENNReal
open _root_.MeasureTheory _root_.Polynomial Metric

namespace Counterexample

/-! ## The slit domain separates the two roots -/

/-- A root in the distinguished component lies in the slit domain: its value
`0` is not on the slit of a nonzero critical value. -/
theorem bottleneck_root_mem_slitDomain (p : Polynomial ℂ) (cc b : ℂ)
    (hv : p.eval cc ≠ 0) (hb : b ∈ connectedComponentIn (Omega p) cc)
    (hr : p.IsRoot b) :
    b ∈ bottleneckSlitDomain p cc := by
  refine ⟨hb, ?_⟩
  rw [show p.eval b = 0 from hr]
  exact zero_not_mem_bottleneckSlit (p.eval cc) hv

/-- No preconnected subset of the slit domain contains two distinct roots:
the polynomial is a covering of the simply connected slit disc there, so it is
injective along any preconnected set, and both roots have value `0`. -/
theorem bottleneck_preconnected_not_both_roots (p : Polynomial ℂ) (cc : ℂ)
    (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂) (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (S : Set ℂ) (hS : IsPreconnected S) (hSD : S ⊆ bottleneckSlitDomain p cc)
    (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S) : False := by
  letI : SimplyConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_simplyConnected (p.eval cc) hv
  letI : LocallyPathConnectedSpace (bottleneckSlitBase (p.eval cc)) :=
    bottleneckSlitBase_locPathConnected (p.eval cc) hv
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let g : S → bottleneckSlitDomain p cc := fun x => ⟨x.1, hSD x.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hbase : bottleneckSlitProjection p cc (g ⟨b₁, hb₁⟩) =
      bottleneckSlitProjection p cc (g ⟨b₂, hb₂⟩) := by
    apply Subtype.ext
    change p.eval b₁ = p.eval b₂
    exact (show p.eval b₁ = 0 from hr₁).trans (show p.eval b₂ = 0 from hr₂).symm
  have heq := bottleneck_covering_fibre_eq_on_preconnected
    (bottleneckSlitProjection p cc) hcover Set.univ isPreconnected_univ
    g hg.continuousOn ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (Set.mem_univ _) (Set.mem_univ _) hbase
  exact hne (congrArg Subtype.val heq)

/-! ## Crossing every circle inside each sheet -/

/-- A preconnected set through both roots meets, for every radius `r` from the
slit radius `r₀` up to `‖b₁ - cc‖`, the circle of radius `r` about `cc` inside
the connected component of the slit domain that contains `b₁`. -/
theorem bottleneck_sheet_crossing (p : Polynomial ℂ) (cc : ℂ) (hv : p.eval cc ≠ 0)
    (hcover : IsCoveringMap (bottleneckSlitProjection p cc))
    (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂) (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (r₀ : ℝ)
    (hnear : ∀ z ∈ connectedComponentIn (Omega p) cc,
      p.eval z ∈ bottleneckSlit (p.eval cc) → ‖z - cc‖ < r₀)
    (K : Set ℂ) (hK : IsPreconnected K)
    (hKsub : K ⊆ connectedComponentIn (Omega p) cc)
    (hK₁ : b₁ ∈ K) (hK₂ : b₂ ∈ K)
    (r : ℝ) (hr : r ∈ Set.Ico r₀ ‖b₁ - cc‖) :
    ∃ z ∈ K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₁, ‖z - cc‖ = r := by
  have hDopen : IsOpen (bottleneckSlitDomain p cc) := bottleneckSlitDomain_isOpen p cc hv
  have hD₁open : IsOpen (connectedComponentIn (bottleneckSlitDomain p cc) b₁) :=
    hDopen.connectedComponentIn
  have hD₁pre : IsPreconnected (connectedComponentIn (bottleneckSlitDomain p cc) b₁) :=
    isPreconnected_connectedComponentIn
  have hD₁D : connectedComponentIn (bottleneckSlitDomain p cc) b₁ ⊆
      bottleneckSlitDomain p cc :=
    connectedComponentIn_subset _ _
  have hb₁D : b₁ ∈ bottleneckSlitDomain p cc :=
    bottleneck_root_mem_slitDomain p cc b₁ hv hb₁ hr₁
  have hb₁D₁ : b₁ ∈ connectedComponentIn (bottleneckSlitDomain p cc) b₁ :=
    mem_connectedComponentIn hb₁D
  have hnormcont : Continuous fun w : ℂ => ‖w - cc‖ := by fun_prop
  have hclosedOuter : IsClosed {w : ℂ | r ≤ ‖w - cc‖} :=
    isClosed_le continuous_const hnormcont
  -- A point of `K` in the closure of the outer part of the sheet lies in the sheet.
  have hclosure : ∀ z ∈ K,
      z ∈ closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
        {w : ℂ | r ≤ ‖w - cc‖}) →
      z ∈ connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∧ r ≤ ‖z - cc‖ := by
    intro z hzK hzcl
    have hzr : r ≤ ‖z - cc‖ :=
      (closure_minimal Set.inter_subset_right hclosedOuter) hzcl
    have hzD : z ∈ bottleneckSlitDomain p cc := by
      refine ⟨hKsub hzK, fun hslit => ?_⟩
      have hlt := hnear z (hKsub hzK) hslit
      linarith [hr.1]
    have hzcl₁ : z ∈ closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁) :=
      closure_mono Set.inter_subset_left hzcl
    have hpre : IsPreconnected
        (insert z (connectedComponentIn (bottleneckSlitDomain p cc) b₁)) :=
      hD₁pre.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hzcl₁ subset_closure)
    have hsub : insert z (connectedComponentIn (bottleneckSlitDomain p cc) b₁) ⊆
        bottleneckSlitDomain p cc :=
      Set.insert_subset hzD hD₁D
    exact ⟨hpre.subset_connectedComponentIn (Set.mem_insert_of_mem z hb₁D₁) hsub
      (Set.mem_insert z _), hzr⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hb₂not : b₂ ∉ closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
      {w : ℂ | r ≤ ‖w - cc‖}) := by
    intro hcl
    exact bottleneck_preconnected_not_both_roots p cc hv hcover b₁ b₂ hne hr₁ hr₂
      _ hD₁pre hD₁D hb₁D₁ (hclosure b₂ hK₂ hcl).1
  have hU : IsOpen (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
      {w : ℂ | r < ‖w - cc‖}) :=
    hD₁open.inter (isOpen_lt continuous_const hnormcont)
  have hV : IsOpen (closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
      {w : ℂ | r ≤ ‖w - cc‖}))ᶜ :=
    isClosed_closure.isOpen_compl
  have hcov : K ⊆ (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
        {w : ℂ | r < ‖w - cc‖}) ∪
      (closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
        {w : ℂ | r ≤ ‖w - cc‖}))ᶜ := by
    intro z hzK
    by_cases hzcl : z ∈ closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
        {w : ℂ | r ≤ ‖w - cc‖})
    · left
      obtain ⟨hz₁, hzr⟩ := hclosure z hzK hzcl
      exact ⟨hz₁, lt_of_le_of_ne hzr (fun h => hno z ⟨hzK, hz₁⟩ h.symm)⟩
    · exact Or.inr hzcl
  have hne₁ : (K ∩ (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
      {w : ℂ | r < ‖w - cc‖})).Nonempty :=
    ⟨b₁, hK₁, hb₁D₁, hr.2⟩
  have hne₂ : (K ∩ (closure (connectedComponentIn (bottleneckSlitDomain p cc) b₁ ∩
      {w : ℂ | r ≤ ‖w - cc‖}))ᶜ).Nonempty :=
    ⟨b₂, hK₂, hb₂not⟩
  obtain ⟨z, -, hzU, hzV⟩ := hK _ _ hU hV hcov hne₁ hne₂
  exact hzV (subset_closure ⟨hzU.1, (show r < ‖z - cc‖ from hzU.2).le⟩)

/-! ## From radial crossings to Hausdorff measure -/

/-- The distance to a point is 1-Lipschitz, and `μH[1]` on `ℝ` is Lebesgue
measure, so the radial image of a set is no longer than the set. -/
theorem volume_dist_image_le_hausdorff (cc : ℂ) (S : Set ℂ) :
    volume ((fun z : ℂ => dist z cc) '' S) ≤ μH[1] S := by
  have h := (LipschitzWith.dist_left cc).hausdorffMeasure_image_le
    (zero_le_one : (0 : ℝ) ≤ 1) S
  rw [hausdorffMeasure_real] at h
  simpa using h

/-- The Hausdorff-measure form of Corollary 2.4: under the disk criterion at
the critical point `cc`, every preconnected set inside the component through
both zeros has `μH[1]` at least `‖b₁ - cc‖ + ‖b₂ - cc‖ - (8/3)√(δ/‖aHat‖)`, the
same bound `s3_bottleneck_length` gives for the total variation of a path. -/
theorem s3_bottleneck_hausdorff
    (p : Polynomial ℂ) (cc : ℂ) (hcc : cc ∈ Omega p)
    (hcrit : (Polynomial.derivative p).IsRoot cc)
    (hv : p.eval cc ≠ 0)
    (b₁ b₂ : ℂ) (hne : b₁ ≠ b₂)
    (hb₁ : b₁ ∈ connectedComponentIn (Omega p) cc)
    (hb₂ : b₂ ∈ connectedComponentIn (Omega p) cc)
    (hr₁ : p.IsRoot b₁) (hr₂ : p.IsRoot b₂)
    (hzeros : ∀ w ∈ connectedComponentIn (Omega p) cc, p.IsRoot w → w = b₁ ∨ w = b₂)
    (huniq : ∀ c' ∈ connectedComponentIn (Omega p) cc,
      (Polynomial.derivative p).IsRoot c' → c' = cc)
    (aHat : ℂ) (haHat : aHat ≠ 0) (h : ℝ) (hh : 0 < h)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ h → ‖(shiftQuad p cc).eval z / aHat - 1‖ ≤ 1 / 4)
    (δ : ℝ) (hδ : δ = 1 - ‖p.eval cc‖) (hδpos : 0 < δ)
    (hδsmall : δ < ‖aHat‖ * h ^ 2 / 4)
    (K : Set ℂ) (hK : IsPreconnected K)
    (hKsub : K ⊆ connectedComponentIn (Omega p) cc)
    (hK₁ : b₁ ∈ K) (hK₂ : b₂ ∈ K) :
    ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ - 8 / 3 * Real.sqrt (δ / ‖aHat‖))
      ≤ μH[1] K := by
  have hdeg := bottleneck_natDegree_pos p cc b₁ hv hr₁
  have hcover := s3_bottleneck_isCoveringMap p cc hcc hv hdeg huniq
  have hnear : ∀ z ∈ connectedComponentIn (Omega p) cc,
      p.eval z ∈ bottleneckSlit (p.eval cc) →
        ‖z - cc‖ < 4 / 3 * Real.sqrt (δ / ‖aHat‖) := fun z hz hslit =>
    bottleneck_slit_preimage_near p cc hcrit hv hcover aHat haHat h hh hdisk δ hδ
      hδpos hδsmall b₁ b₂ hb₁ hb₂ hr₁ hr₂ hzeros huniq z hz hslit
  have hD₁open : IsOpen (connectedComponentIn (bottleneckSlitDomain p cc) b₁) :=
    (bottleneckSlitDomain_isOpen p cc hv).connectedComponentIn
  have hb₁D : b₁ ∈ bottleneckSlitDomain p cc :=
    bottleneck_root_mem_slitDomain p cc b₁ hv hb₁ hr₁
  have hb₂D : b₂ ∈ bottleneckSlitDomain p cc :=
    bottleneck_root_mem_slitDomain p cc b₂ hv hb₂ hr₂
  -- The components of the two roots are disjoint.
  have hdisj : Disjoint (connectedComponentIn (bottleneckSlitDomain p cc) b₁)
      (connectedComponentIn (bottleneckSlitDomain p cc) b₂) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have heq₁ : connectedComponentIn (bottleneckSlitDomain p cc) b₁ =
        connectedComponentIn (bottleneckSlitDomain p cc) z := connectedComponentIn_eq hz₁
    have heq₂ : connectedComponentIn (bottleneckSlitDomain p cc) b₂ =
        connectedComponentIn (bottleneckSlitDomain p cc) z := connectedComponentIn_eq hz₂
    have hb₂D₁ : b₂ ∈ connectedComponentIn (bottleneckSlitDomain p cc) b₁ := by
      rw [heq₁, ← heq₂]
      exact mem_connectedComponentIn hb₂D
    exact bottleneck_preconnected_not_both_roots p cc hv hcover b₁ b₂ hne hr₁ hr₂
      _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hb₁D) hb₂D₁
  -- Radial images of the two sheets.
  have himg₁ : Set.Ico (4 / 3 * Real.sqrt (δ / ‖aHat‖)) ‖b₁ - cc‖ ⊆
      (fun z : ℂ => dist z cc) ''
        (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₁) := by
    intro r hr
    obtain ⟨z, hz, hzr⟩ := bottleneck_sheet_crossing p cc hv hcover b₁ b₂ hne hr₁ hr₂
      hb₁ _ hnear K hK hKsub hK₁ hK₂ r hr
    exact ⟨z, hz, (dist_eq_norm z cc).trans hzr⟩
  have himg₂ : Set.Ico (4 / 3 * Real.sqrt (δ / ‖aHat‖)) ‖b₂ - cc‖ ⊆
      (fun z : ℂ => dist z cc) ''
        (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₂) := by
    intro r hr
    obtain ⟨z, hz, hzr⟩ := bottleneck_sheet_crossing p cc hv hcover b₂ b₁ hne.symm
      hr₂ hr₁ hb₂ _ hnear K hK hKsub hK₂ hK₁ r hr
    exact ⟨z, hz, (dist_eq_norm z cc).trans hzr⟩
  have hm₁ : ENNReal.ofReal (‖b₁ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖)) ≤
      μH[1] (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₁) := by
    rw [← Real.volume_Ico]
    exact (measure_mono himg₁).trans (volume_dist_image_le_hausdorff cc _)
  have hm₂ : ENNReal.ofReal (‖b₂ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖)) ≤
      μH[1] (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₂) := by
    rw [← Real.volume_Ico]
    exact (measure_mono himg₂).trans (volume_dist_image_le_hausdorff cc _)
  have hsplit : μH[1] (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₁) +
      μH[1] (K \ connectedComponentIn (bottleneckSlitDomain p cc) b₁) = μH[1] K :=
    measure_inter_add_diff K hD₁open.measurableSet
  have hdiff : μH[1] (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₂) ≤
      μH[1] (K \ connectedComponentIn (bottleneckSlitDomain p cc) b₁) := by
    apply measure_mono
    intro z hz
    exact ⟨hz.1, fun hz₁ => Set.disjoint_left.mp hdisj hz₁ hz.2⟩
  calc ENNReal.ofReal (‖b₁ - cc‖ + ‖b₂ - cc‖ - 8 / 3 * Real.sqrt (δ / ‖aHat‖))
      = ENNReal.ofReal ((‖b₁ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖)) +
          (‖b₂ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖))) := by
        congr 1
        ring
    _ ≤ ENNReal.ofReal (‖b₁ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖)) +
          ENNReal.ofReal (‖b₂ - cc‖ - 4 / 3 * Real.sqrt (δ / ‖aHat‖)) :=
        ENNReal.ofReal_add_le
    _ ≤ μH[1] (K ∩ connectedComponentIn (bottleneckSlitDomain p cc) b₁) +
          μH[1] (K \ connectedComponentIn (bottleneckSlitDomain p cc) b₁) :=
        add_le_add hm₁ (hm₂.trans hdiff)
    _ = μH[1] K := hsplit

/-! ## The instance `f` -/

/-- Every preconnected subset of the strict lemniscate of `f` that contains two
distinct roots has one-dimensional Hausdorff measure greater than two. -/
theorem erdos1041_counterexample_hausdorff :
    ∀ z₁ z₂, f.IsRoot z₁ → f.IsRoot z₂ → z₁ ≠ z₂ →
      ∀ K : Set ℂ, IsPreconnected K → z₁ ∈ K → z₂ ∈ K → K ⊆ Omega f →
        (2 : ℝ≥0∞) < μH[1] K := by
  obtain ⟨zs, b₃, b₆, aHat, h, hzs_mem, hzs_crit, -, hzs_uniq,
      hv_pos, hδ_pos, hδ_le, haHat, hh, haHat_lo, hdisk, hδ_small,
      hzs_near, hb₃_root, hb₆_root, hb_ne, hb₃_near, hb₆_near,
      hroot_near, hb₃_uniq, hb₆_uniq, hproj⟩ := s4_instance_critical
  obtain ⟨g₁, g₂, hg₁cont, hg₂cont, hg₁zero, hg₂zero,
      hg₁zs, hg₂zs, hg₁pos, hg₂pos⟩ := s7_barriers zs hzs_near
  have hzeros : ∀ w ∈ connectedComponentIn (Omega f) zs,
      f.IsRoot w → w = b₃ ∨ w = b₆ := by
    intro w hw hwroot
    obtain ⟨j, hnear⟩ := hroot_near w hwroot
    by_cases hj3 : j.val = 3
    · left
      apply hb₃_uniq w hwroot
      simpa only [hj3, AssemblyAux.u_three] using hnear
    by_cases hj6 : j.val = 6
    · right
      apply hb₆_uniq w hwroot
      simpa only [hj6, AssemblyAux.u_six] using hnear
    have hjlt : j.val < 7 := j.isLt
    have hjother : (j.val = 0 ∨ j.val = 1 ∨ j.val = 2) ∨
        (j.val = 4 ∨ j.val = 5) := by omega
    rcases hjother with hjleft | hjright
    · exact False.elim
        (AssemblyAux.barrier_excludes f zs w hzs_mem hw g₁
          hg₁cont hg₁zero hg₁zs (hg₁pos j hjleft w hnear))
    · exact False.elim
        (AssemblyAux.barrier_excludes f zs w hzs_mem hw g₂
          hg₂cont hg₂zero hg₂zs (hg₂pos j hjright w hnear))
  obtain ⟨hb₃_mem, hb₆_mem⟩ :=
    s5_roots_connected_to_critical zs b₃ b₆ hzs_mem hzs_crit hb₃_root hb₆_root
      hb₃_near hb₆_near
  have huniq : ∀ c' ∈ connectedComponentIn (Omega f) zs,
      (Polynomial.derivative f).IsRoot c' → c' = zs := by
    intro c' hc' hcrit
    exact hzs_uniq c' (connectedComponentIn_subset (Omega f) zs hc') hcrit
  have hv : f.eval zs ≠ 0 := norm_pos_iff.mp hv_pos
  have hsqrt : Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) ≤
      (ρ : ℝ) * (ε : ℝ) / 5000 :=
    AssemblyAux.sqrt_le_scaled AssemblyAux.rho_pos AssemblyAux.epsilon_pos
      hδ_le haHat_lo
  have hloss : (8 / 3 : ℝ) * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) ≤
      8 / 3 * ((ρ : ℝ) * (ε : ℝ) / 5000) :=
    mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  have hreal : (2 : ℝ) < ‖b₃ - zs‖ + ‖b₆ - zs‖ -
      8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) :=
    lt_of_lt_of_le AssemblyAux.rational_margin (sub_le_sub hproj hloss)
  have henn : (2 : ℝ≥0∞) < ENNReal.ofReal (‖b₃ - zs‖ + ‖b₆ - zs‖ -
      8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖)) := by
    have hpositive : 0 < ‖b₃ - zs‖ + ‖b₆ - zs‖ -
        8 / 3 * Real.sqrt ((1 - ‖f.eval zs‖) / ‖aHat‖) :=
      lt_trans (by norm_num) hreal
    simpa using (ENNReal.ofReal_lt_ofReal_iff hpositive).2 hreal
  intro z₁ z₂ hr₁ hr₂ hne K hK hz₁K hz₂K hKsub
  have hK_component : K ⊆ connectedComponentIn (Omega f) z₁ :=
    hK.subset_connectedComponentIn hz₁K hKsub
  have hz₁_mem : z₁ ∈ connectedComponentIn (Omega f) z₁ := hK_component hz₁K
  have hz₂_mem : z₂ ∈ connectedComponentIn (Omega f) z₁ := hK_component hz₂K
  have hz₁_Omega : z₁ ∈ Omega f := hKsub hz₁K
  have hdegree : 0 < f.natDegree := by
    rw [s4_f_monic_degree.2]
    norm_num
  obtain ⟨cc, hcc_mem, hcc_root⟩ :=
    s2_two_zeros_gives_critical_point f hdegree z₁ hz₁_Omega z₁ z₂ hz₁_mem hz₂_mem
      hne hr₁ hr₂
  have hcc_eq : cc = zs :=
    hzs_uniq cc (connectedComponentIn_subset (Omega f) z₁ hcc_mem) hcc_root
  have hzs_component : zs ∈ connectedComponentIn (Omega f) z₁ := by
    simpa only [hcc_eq] using hcc_mem
  have hcomponent : connectedComponentIn (Omega f) z₁ =
      connectedComponentIn (Omega f) zs := connectedComponentIn_eq hzs_component
  have hKzs : K ⊆ connectedComponentIn (Omega f) zs := by
    rw [← hcomponent]
    exact hK_component
  have hz₁_zs : z₁ ∈ connectedComponentIn (Omega f) zs := hKzs hz₁K
  have hz₂_zs : z₂ ∈ connectedComponentIn (Omega f) zs := hKzs hz₂K
  rcases hzeros z₁ hz₁_zs hr₁ with h13 | h16
  · rcases hzeros z₂ hz₂_zs hr₂ with h23 | h26
    · exact False.elim (hne (h13.trans h23.symm))
    · have hb₃K : b₃ ∈ K := by rw [← h13]; exact hz₁K
      have hb₆K : b₆ ∈ K := by rw [← h26]; exact hz₂K
      have hbound := s3_bottleneck_hausdorff f zs hzs_mem hzs_crit hv b₃ b₆ hb_ne
        hb₃_mem hb₆_mem hb₃_root hb₆_root hzeros huniq
        aHat haHat h hh hdisk (1 - ‖f.eval zs‖) rfl hδ_pos hδ_small
        K hK hKzs hb₃K hb₆K
      exact lt_of_lt_of_le henn hbound
  · rcases hzeros z₂ hz₂_zs hr₂ with h23 | h26
    · have hzeros_rev : ∀ w ∈ connectedComponentIn (Omega f) zs,
          f.IsRoot w → w = b₆ ∨ w = b₃ := by
        intro w hw hr
        exact (hzeros w hw hr).symm
      have hb₆K : b₆ ∈ K := by rw [← h16]; exact hz₁K
      have hb₃K : b₃ ∈ K := by rw [← h23]; exact hz₂K
      have hbound := s3_bottleneck_hausdorff f zs hzs_mem hzs_crit hv b₆ b₃ hb_ne.symm
        hb₆_mem hb₃_mem hb₆_root hb₃_root hzeros_rev huniq
        aHat haHat h hh hdisk (1 - ‖f.eval zs‖) rfl hδ_pos hδ_small
        K hK hKzs hb₆K hb₃K
      exact lt_of_lt_of_le henn (by simpa only [add_comm] using hbound)
    · exact False.elim (hne (h16.trans h26.symm))

/-! ## The Formal Conjectures parent, in its own vocabulary -/

/-- `Erdos1041.length` of Formal Conjectures, verbatim: the length of a subset
of `ℂ` is its one-dimensional Hausdorff measure. -/
noncomputable def fcLength (s : Set ℂ) : ℝ≥0∞ := μH[1] s

/-- The image of a path joining two distinct roots of `f` inside `Ω(f)` has
Hausdorff length greater than two. -/
theorem erdos1041_path_range_hausdorff (z₁ z₂ : ℂ) (hr₁ : f.IsRoot z₁)
    (hr₂ : f.IsRoot z₂) (hne : z₁ ≠ z₂) (γ : Path z₁ z₂)
    (hsub : Set.range γ ⊆ {z : ℂ | ‖f.eval z‖ < 1}) :
    (2 : ℝ≥0∞) < fcLength (Set.range γ) :=
  erdos1041_counterexample_hausdorff z₁ z₂ hr₁ hr₂ hne (Set.range γ)
    (isPreconnected_range γ.continuous) ⟨0, γ.source⟩ ⟨1, γ.target⟩ hsub

-- The binder `h` below is unused, exactly as in the upstream statement this restates.
set_option linter.unusedVariables false in
/-- Negation of Formal Conjectures' `Erdos1041.erdos_1041`. Its section
variables `n`, `f`, `hn`, `hnum`, `h_monic`, `h` are quantified in their
declared order, and path length is `length (Set.range γ)`, the one-dimensional
Hausdorff measure of the image. The polynomial `f` of `Defs.lean` refutes it. -/
theorem erdos1041_hausdorff_negation :
    ¬ ∀ (n : ℕ) (f : ℂ[X]), n ≥ 2 → f.natDegree = n → f.Monic →
      f.rootSet ℂ ⊆ Metric.ball 0 1 →
      ∃ (z₁ z₂ : ℂ) (h : ({z₁, z₂} : Multiset ℂ) ≤ f.roots) (γ : Path z₁ z₂),
        Set.range γ ⊆ { z : ℂ | ‖f.eval z‖ < 1 } ∧ fcLength (Set.range γ) < 2 := by
  intro huniv
  obtain ⟨hmonic, hdeg, hdisk, hnodup, -⟩ := erdos1041_counterexample
  have hn : (7 : ℕ) ≥ 2 := by norm_num
  have hrootset : f.rootSet ℂ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have hzroot : f.IsRoot z := by
      rw [IsRoot, ← coe_aeval_eq_eval]
      exact hmonic.mem_rootSet.mp hz
    simpa [mem_ball, _root_.dist_zero_right] using hdisk z hzroot
  obtain ⟨z₁, z₂, hle, γ, hsub, hlen⟩ := huniv 7 f hn hdeg hmonic hrootset
  have hz1_mem : z₁ ∈ f.roots := by
    have hpos : 0 < ({z₁, z₂} : Multiset ℂ).count z₁ := by
      simp [Multiset.count_singleton]
    exact Multiset.count_pos.mp
      (lt_of_lt_of_le hpos ((Multiset.le_iff_count.mp hle) z₁))
  have hz2_mem : z₂ ∈ f.roots := by
    have hpos : 0 < ({z₁, z₂} : Multiset ℂ).count z₂ := by
      simp [Multiset.count_cons]
    exact Multiset.count_pos.mp
      (lt_of_lt_of_le hpos ((Multiset.le_iff_count.mp hle) z₂))
  have hz1 : f.IsRoot z₁ := (mem_roots hmonic.ne_zero).mp hz1_mem
  have hz2 : f.IsRoot z₂ := (mem_roots hmonic.ne_zero).mp hz2_mem
  have hne : z₁ ≠ z₂ := by
    intro heq
    have htwo : 2 ≤ f.roots.count z₁ := by
      have hpair : ({z₁, z₂} : Multiset ℂ).count z₁ = 2 := by
        simp [heq]
      exact hpair ▸ (Multiset.le_iff_count.mp hle) z₁
    have hone : f.roots.count z₁ ≤ 1 :=
      (Multiset.nodup_iff_count_le_one.mp hnodup) z₁
    exact (Nat.not_succ_le_self 1) (le_trans htwo hone)
  exact lt_asymm (erdos1041_path_range_hausdorff z₁ z₂ hz1 hz2 hne γ hsub) hlen

end Counterexample
end
open Polynomial MeasureTheory in
/-- Erdős Problem 1041: it is not true that, for every monic polynomial `f` of degree `n ≥ 2` with all
roots in the open unit disc, two of the roots (counted with multiplicity) are joined by a path inside
`{z : |f z| < 1}` whose image has length (one-dimensional Hausdorff measure) less than `2`. -/
theorem erdos_1041 :
    ¬ ∀ (n : ℕ) (f : ℂ[X]), n ≥ 2 → f.natDegree = n → f.Monic →
      f.rootSet ℂ ⊆ Metric.ball 0 1 →
      ∃ (z₁ z₂ : ℂ) (_ : ({z₁, z₂} : Multiset ℂ) ≤ f.roots) (γ : Path z₁ z₂),
        Set.range γ ⊆ { z : ℂ | ‖f.eval z‖ < 1 } ∧ μH[1] (Set.range γ) < 2 :=
  Counterexample.erdos1041_hausdorff_negation

#print axioms erdos_1041
-- 'Erdos1041.erdos_1041' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1041
