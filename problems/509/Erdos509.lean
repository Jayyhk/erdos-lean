import Mathlib

namespace Erdos509

/-
# Erdős Problem 509

Let $f(z)\in\mathbb{C}[z]$ be a monic non-constant polynomial. Can the set
\[\{ z\in \mathbb{C} : \lvert f(z)\rvert \leq 1\}\]
be covered by a set of closed discs the sum of whose radii is $\leq 2$?

The answer is **yes**. `erdos_509` proves it.

Formalised by Leo Gao in `Leo66Gao/erdos509-palomar` (`Solution.lean`); the 114 modules forming its
import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. Some Mathlib definitions, such as the real operations and integrals, which the module
system hides upstream, are made irreducible at the top. No mathematical content is changed.

Declarations that `erdos_509` does not depend on have been removed.
-/
universe u v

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

/-! ### Upstream module `Proof509/Cover.lean` -/

section

/- The disk-cover structure follows Google DeepMind's Formal Conjectures,
   FormalConjectures/ErdosProblems/509.lean, Apache-2.0, copyright 2025
   The Formal Conjectures Authors. Specialized to finite covers of ℂ. -/
open _root_.Polynomial _root_.Set Metric
noncomputable section
namespace Split509

def level (f : ℂ[X]) := {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- The Chebyshev constant, using the infimum over all positive degrees. -/
def cap (S : Set ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧
    ∀ z ∈ S, ‖q.eval z‖ ≤ r ^ q.natDegree}

theorem cap_level_le (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    cap (level f) ≤ 1 := by
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨zero_le_one, f, hm, hn, fun z hz => by rw [one_pow]; exact hz⟩

structure Piece (f : ℂ[X]) (S : Set ℂ) : Prop where
  ne : S.Nonempty
  sub : S ⊆ level f
  compact : IsCompact S
  rest : IsCompact (level f \ S)

variable {f : ℂ[X]} {S A B : Set ℂ}

theorem whole (hn : f.natDegree ≠ 0) : Piece f (level f) := by
  obtain ⟨z, hz⟩ := (f.isOpenQuotientMap_eval hn).surjective 0
  refine ⟨⟨z, by simp [level, hz]⟩, Subset.rfl, ?_, by simp⟩
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [level, preimage, closedBall, _root_.dist_zero_right] using
    (f.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)

/-- Every nonempty clopen piece maps onto the entire closed unit disk. -/
theorem onto_piece (hn : f.natDegree ≠ 0) (h : Piece f S) :
    closedBall (0 : ℂ) 1 ⊆ f.eval '' S := by
  let U := (level f \ S)ᶜ
  have ho : IsOpen (f.eval '' U) :=
    (f.isOpenQuotientMap_eval hn).isOpenMap _ h.rest.isClosed.isOpen_compl
  have hc : IsClosed (f.eval '' S) := (h.compact.image f.continuous).isClosed
  have hm : S ⊆ U := fun _ hz hbad => hbad.2 hz
  have hd : ∀ z : ℂ, f.eval z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ level f :=
    fun z => by simp [level, mem_closedBall]
  intro y hy
  by_contra hbad
  obtain ⟨z,hz⟩ := h.ne
  have hu : closedBall (0 : ℂ) 1 ⊆ f.eval '' U ∪ (f.eval '' S)ᶜ := by
    intro w _
    by_cases hw : w ∈ f.eval '' S
    · exact Or.inl (image_mono hm hw)
    · exact Or.inr hw
  obtain ⟨w, hw, ⟨v,hv,rfl⟩, hv'⟩ :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected _ _ ho hc.isOpen_compl hu
      ⟨f.eval z, (hd z).2 (h.sub hz), z, hm hz, rfl⟩ ⟨y,hy,hbad⟩
  exact hv ⟨(hd v).1 hw, fun hh => hv' ⟨v,hh,rfl⟩⟩

theorem child (h : Piece f S) (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : S = A ∪ B) : Piece f A := by
  have hs : A ⊆ S := he.symm ▸ subset_union_left
  refine ⟨ha, hs.trans h.sub, ca, ?_⟩
  have hr : level f \ A = (level f \ S) ∪ B := by
    have := h.sub
    rw [Set.disjoint_left] at hd
    grind
  rw [hr]
  exact h.rest.union cb

/-- Precisely the analytic input used below. No line or connectedness data required. -/
def Split (f : ℂ[X]) : Prop :=
  ∀ S, Piece f S →
    (∃ z, S ⊆ closedBall z (2 * cap S)) ∨
    ∃ A B : Set ℂ, A.Nonempty ∧ B.Nonempty ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ S = A ∪ B ∧ cap A + cap B ≤ cap S

open scoped Classical
def rootsIn (f : ℂ[X]) (S : Set ℂ) : Finset ℂ :=
  f.roots.toFinset.filter (· ∈ S)

theorem roots_pos (hm : f.Monic) (hn : f.natDegree ≠ 0) (h : Piece f S) :
    0 < (rootsIn f S).card := by
  obtain ⟨z,hz,he⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  apply Finset.card_pos.mpr
  exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr he),hz⟩⟩

theorem roots_add (f : ℂ[X]) (hd : Disjoint A B) :
    (rootsIn f (A ∪ B)).card = (rootsIn f A).card + (rootsIn f B).card := by
  classical
  have he : rootsIn f (A ∪ B) = rootsIn f A ∪ rootsIn f B := by
    ext z
    simp [rootsIn, and_or_left]
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Set.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

def Cover (S : Set ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → ℂ) (R : ι → ℝ),
    Fintype.card ι ≤ n ∧ (∀ i, 0 < R i) ∧ (∑ i, R i) ≤ r ∧
      ∀ z ∈ S, ∃ i, dist z (C i) ≤ R i

theorem join {m n : ℕ} {r s : ℝ} (ha : Cover A r m) (hb : Cover B s n) :
    Cover (A ∪ B) (r+s) (m+n) := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := ha
  obtain ⟨κ,fk,d,v,hk,hv,ht,hd⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u v, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hi hk
  · rintro (i|j)
    · exact hu i
    · exact hv j
  · rw [Fintype.sum_sum_type]; exact add_le_add hs ht
  · rintro z (h|h)
    · obtain ⟨i,hi'⟩ := hc z h
      exact ⟨.inl i,hi'⟩
    · obtain ⟨i,hi'⟩ := hd z h
      exact ⟨.inr i,hi'⟩

theorem disk_pos (hn : f.natDegree ≠ 0) (h : Piece f S) {c : ℂ} {r : ℝ}
    (hd : S ⊆ closedBall c r) : 0 < r := by
  obtain ⟨z,hz,h0⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  obtain ⟨w,hw,h1⟩ := onto_piece hn h (show (1 : ℂ) ∈ closedBall 0 1 by simp [mem_closedBall])
  have hne : z ≠ w := fun he => zero_ne_one (h0.symm.trans ((congrArg f.eval he).trans h1))
  have hzc := mem_closedBall.mp (hd hz)
  have hwc := mem_closedBall.mp (hd hw)
  linarith [dist_pos.mpr hne, dist_triangle_right z w c]

theorem cover_piece {S : Set ℂ} (hm : f.Monic) (hn : f.natDegree ≠ 0) (split : Split f)
    (h : Piece f S) : Cover S (2 * cap S) (rootsIn f S).card := by
  have hpos := roots_pos hm hn h
  rcases split S h with ⟨c,hc⟩ | ⟨A,B,ha,hb,ca,cb,hd,he,hcost⟩
  · exact ⟨Unit, inferInstance, fun _ => c, fun _ => 2 * cap S,
      by simpa using hpos, fun _ => disk_pos hn h hc, by simp,
      fun _ hz => ⟨(), mem_closedBall.mp (hc hz)⟩⟩
  · have hA := child h ha ca cb hd he
    have hB := child h hb cb ca hd.symm (he.trans (union_comm _ _))
    have hadd := congrArg (fun T => (rootsIn f T).card) he
    rw [roots_add f hd] at hadd
    have hpa := roots_pos hm hn hA
    have hpb := roots_pos hm hn hB
    obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ :=
      join (cover_piece hm hn split hA) (cover_piece hm hn split hB)
    exact ⟨ι,fi,c,u,hi.trans hadd.ge,hu,by linarith,he.symm ▸ hc⟩
termination_by (rootsIn f S).card
decreasing_by all_goals (simp_all only [roots_add f hd]; omega)

theorem finite_cover_of_split (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (split : Split f) : Cover (level f) 2 f.natDegree := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := cover_piece hm hn split (whole hn)
  have hle : (rootsIn f (level f)).card ≤ f.natDegree :=
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans f.card_roots')
  exact ⟨ι,fi,c,u,hi.trans hle,hu,by linarith [cap_level_le f hm hn],hc⟩

structure BoundedDiscCover (S : Set ℂ) (r : ℝ) (ι : Type) where
  C : ι → ℂ
  R : ι → ℝ
  h_cover : S ⊆ ⋃ i, closedBall (C i) (R i)
  h_summable : Summable R
  h_bdd : ∑' i, R i ≤ r
  h_pos : ∀ i, 0 < R i

theorem erdos_509_of_split (analysis : ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → Split f) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  intro f hm hn
  obtain ⟨ι,fi,c,u,_,hu,hs,hc⟩ := finite_cover_of_split f hm hn (analysis f hm hn)
  refine ⟨ι, ⟨⟨c,u,?_,(hasSum_fintype u).summable,by rwa [tsum_fintype],hu⟩⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := hc z hz
  exact mem_iUnion.mpr ⟨i, mem_closedBall.mpr hi⟩

end Split509

end
end
/-! ### Upstream module `Proof509/Lemniscate.lean` -/

section

open _root_.Polynomial _root_.Set _root_.Filter _root_.Topology Metric _root_.Real _root_.MeasureTheory Bornology InnerProductSpace
open MeromorphicOn
noncomputable section
namespace Split509

/-- K(q,r) has height r^n, for n the degree of q. -/
def body (q : ℂ[X]) (r : ℝ) : Set ℂ := {z | ‖q.eval z‖ ≤ r ^ q.natDegree}

/-- The zero extension uses the maximum *before* taking the logarithm. -/
def green (q : ℂ[X]) (r : ℝ) (z : ℂ) : ℝ :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) ‖q.eval z‖) - log (r ^ q.natDegree))

variable {q : ℂ[X]} {r : ℝ} {z : ℂ}

lemma body_compact (hn : q.natDegree ≠ 0) (r : ℝ) : IsCompact (body q r) := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [body, preimage, closedBall, _root_.dist_zero_right] using
    (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) (r^q.natDegree))

lemma green_zero (h : z ∈ body q r) : green q r z = 0 := by
  simp [green, max_eq_left (show ‖q.eval z‖ ≤ r^q.natDegree from h)]

lemma green_pos (hn : q.natDegree ≠ 0) (hr : 0 < r) (hz : z ∉ body q r) :
    0 < green q r z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hn' : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold green
  rw [max_eq_right hu.le]
  exact mul_pos (inv_pos.mpr hn') (sub_pos.mpr (Real.log_lt_log (by positivity) hu))

lemma green_continuous (q : ℂ[X]) (hr : 0 < r) : Continuous (green q r) := by
  have hp (x : ℂ) : 0 < max (r^q.natDegree) ‖q.eval x‖ :=
    lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)
  exact continuous_const.mul (((continuous_const.max q.continuous.norm).log
    (fun x => (hp x).ne')).sub continuous_const)

lemma green_harmonic (hr : 0 < r) (hz : z ∉ body q r) : HarmonicAt (green q r) z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hm := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).harmonicAt_log_norm
    (norm_pos_iff.mp ((pow_pos hr _).trans hu))
  apply (harmonicAt_congr_nhds (f₁ := green q r) _).mpr
    ((hm.sub (harmonicAt_const (Real.log (r^q.natDegree)))).const_smul
      (c := (q.natDegree : ℝ)⁻¹))
  filter_upwards [q.continuous.norm.continuousAt.eventually (lt_mem_nhds hu)] with x hx
  simp [green, max_eq_right (le_of_lt (show r^q.natDegree < ‖q.eval x‖ from hx))]

/-- Jensen's formula on disks that may contain zeros. -/
theorem polynomial_log_submean (h : q.eval z ≠ 0) {R : ℝ} (hR : 0 < R) :
    log ‖q.eval z‖ ≤ circleAverage (fun w => log ‖q.eval w‖) z R := by
  have ha : AnalyticOnNhd ℂ q.eval (closedBall z |R|) :=
    (AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)
  rw [ha.circleAverage_log_norm h]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall z |R|
  · by_cases he : u = z
    · subst u
      simp [ha.divisor_apply, (ha z (by simp)).analyticOrderAt_eq_zero.mpr h]
    apply mul_nonneg (by exact_mod_cast ha.divisor_nonneg u)
    apply Real.log_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))), one_mul]
    simpa [mem_closedBall, abs_of_pos hR, dist_eq_norm'] using hu
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hu]

/-- Submean on every circle, including those meeting the level. -/
theorem green_submean (hr : 0 < r) (q : ℂ[X]) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    green q r z ≤ circleAverage (green q r) z R := by
  let L : ℂ → ℝ := fun w => log (max (r^q.natDegree) ‖q.eval w‖)
  have hc : Continuous L := (continuous_const.max q.continuous.norm).log
    (fun w => (lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)).ne')
  have hi : CircleIntegrable L z R := hc.continuousOn.circleIntegrable hR.le
  have hl : L z ≤ circleAverage L z R := by
    by_cases hz : ‖q.eval z‖ ≤ r^q.natDegree
    · calc
        L z = circleAverage (fun _ => log (r^q.natDegree)) z R := by
          simp [circleAverage_const, L, max_eq_left hz]
        _ ≤ _ := circleAverage_mono (circleIntegrable_const _ _ _) hi
          (fun _ _ => log_le_log (by positivity) (le_max_left _ _))
    · have hq : q.eval z ≠ 0 := norm_pos_iff.mp ((pow_pos hr _).trans (lt_of_not_ge hz))
      have ha := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q).mono
        (subset_univ (sphere z |R|))
      -- Remove the finite exceptional set where Lean evaluates log 0 as zero.
      have hu := polynomial_log_submean hq hR
      have hzero : ∀ᶠ w in codiscreteWithin (sphere z |R|), q.eval w ≠ 0 := by
        apply Filter.Eventually.filter_mono (codiscreteWithin_mono (subset_univ _))
        exact (finite_setOfPred_isRoot (show q ≠ 0 from fun e => hq (by simp [e]))).compl_mem_codiscrete
      have he : L z = log ‖q.eval z‖ := by simp [L, max_eq_right (le_of_not_ge hz)]
      rw [he]
      apply hu.trans
      let F : ℂ → ℝ := fun w => min (log ‖q.eval w‖) (L w)
      have hEq : (fun w => log ‖q.eval w‖) =ᶠ[codiscreteWithin (sphere z |R|)] F := by
        filter_upwards [hzero] with w hw
        exact (min_eq_left (Real.log_le_log (norm_pos_iff.mpr hw) (le_max_right _ _))).symm
      rw [circleAverage_congr_codiscreteWithin hEq hR.ne']
      apply circleAverage_mono _ hi (fun _ _ => min_le_right _ _)
      exact CircleIntegrable.congr_codiscreteWithin hEq ha.meromorphicOn.circleIntegrable_log_norm
  change (q.natDegree : ℝ)⁻¹ * (L z - log (r^q.natDegree)) ≤
    circleAverage ((q.natDegree : ℝ)⁻¹ • (L - (fun _ => log (r^q.natDegree)))) z R
  rw [circleAverage_smul, circleAverage_sub hi (circleIntegrable_const _ _ _),
    circleAverage_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (by positivity)

/-- Normalization at infinity fixes the capacity scale independently of the zero set. -/
theorem green_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    Tendsto (fun w => green q r w - Real.log ‖w‖) (cobounded ℂ) (𝓝 (-Real.log r)) := by
  have hw : ∀ᶠ w : ℂ in cobounded ℂ, 0 < ‖w‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun w => q.eval w / w^q.natDegree) (cobounded ℂ) (𝓝 1) := by
    apply (Asymptotics.isEquivalent_iff_tendsto_one (u := q.eval)
      (v := fun w => w^q.natDegree) (hw.mono fun w h => pow_ne_zero _ (norm_pos_iff.mp h))).mp
    simpa [hm.leadingCoeff] using (isEquivalent_cobounded_leading_monomial (P := q))
  have hs : Tendsto (fun w => Real.log ‖q.eval w / w^q.natDegree‖)
      (cobounded ℂ) (𝓝 0) := by simpa using he.norm.log (by simp)
  have hd : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hq := (q.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop).eventually
    (eventually_gt_atTop (r ^ q.natDegree))
  have hN : (q.natDegree : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht := (hs.const_mul (q.natDegree : ℝ)⁻¹).sub_const (Real.log r)
  rw [mul_zero, zero_sub] at ht
  apply ht.congr'
  filter_upwards [hw, hq] with w hw' hq'
  have hp := (pow_pos hr _).trans hq'
  rw [norm_div, norm_pow, Real.log_div hp.ne' (pow_pos hw' _).ne',
    Real.log_pow, green, max_eq_right hq'.le, Real.log_pow]
  field_simp
  ring

end Split509

end
end
/-! ### Upstream module `Proof509/ExactCapacity.lean` -/

section

open _root_.Polynomial _root_.Set Metric
noncomputable section
namespace Split509

lemma norm_eval_factors {q : ℂ[X]} (hm : q.Monic) (z : ℂ) :
    ‖q.eval z‖ = (q.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)

/-- Absolute value of the resultant, computed in either order. -/
theorem norm_resultant {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) :
    (p.roots.map (fun z => ‖q.eval z‖)).prod =
    (q.roots.map (fun z => ‖p.eval z‖)).prod := by
  simp_rw [norm_eval_factors hq, norm_eval_factors hp]
  rw [Multiset.prod_map_prod_map (f := fun a b => ‖a-b‖)]
  conv_rhs => enter [1,1,z,1,1,w]; rw [norm_sub_rev]

lemma multiset_constant (s : Multiset ℂ) (a : ℝ) :
    (s.map (fun _ => a)).prod = a^s.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]

/-- If p is small on the q-lemniscate, its resultant with q-w is small
    on the whole boundary circle in the w-plane. -/
theorem resultant_bound {q p : ℂ[X]} {r b : ℝ} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hp : p.Monic) (hb : ∀ z ∈ body q r, ‖p.eval z‖ ≤ b)
    {w : ℂ} (hw : ‖w‖ = r^q.natDegree) :
    (p.roots.map (fun z => ‖q.eval z - w‖)).prod ≤ b^q.natDegree := by
  have hm' := hm.sub_of_left ((degree_C_le (a := w)).trans_lt
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)))
  have he := norm_resultant hp hm'
  simp only [eval_sub,eval_C] at he
  rw [he]
  have hc : (q-C w).roots.card = q.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans natDegree_sub_C
  conv_rhs => rw [← hc, ← multiset_constant]
  apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
  intro z hz
  have h : (q-C w).eval z = 0 := (mem_roots hm'.ne_zero).mp hz
  rw [eval_sub,eval_C,sub_eq_zero] at h
  exact hb z (show ‖q.eval z‖ ≤ r^q.natDegree by rw [h,hw])

/-- The reflected product has no singularity at the origin. -/
def reflected (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) (u : ℂ) :=
  (s.map (fun z => (t : ℂ) - u * q.eval z)).prod

lemma reflected_diff (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) :
    Differentiable ℂ (reflected s q t) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show reflected 0 q t = fun _ => 1 by funext u; simp [reflected]]
    exact differentiable_const _
  | @cons a s ih =>
    have he : reflected (a ::ₘ s) q t = fun u => ((t : ℂ) - u*q.eval a) * reflected s q t u := by
      ext u
      simp [reflected]
    rw [he]
    exact Differentiable.mul (by fun_prop) ih

lemma reflected_norm (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖reflected s q t u‖ = (s.map (fun z => ‖q.eval z - (t : ℂ)/u‖)).prod := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; simp)
  have he (z : ℂ) : ‖(t : ℂ) - u*q.eval z‖ = ‖q.eval z - (t : ℂ)/u‖ := by
    rw [norm_sub_rev (t : ℂ), show u*q.eval z - t = u*(q.eval z - t/u) by field_simp,
      norm_mul, hu, one_mul]
  unfold reflected
  change (normHom : ℂ →*₀ ℝ) _ = _
  rw [map_multiset_prod,Multiset.map_map]
  simp [he]

/-- The normalization in green_infinity is also the extremal monic norm.
    No identification of abstract logarithmic energy with a Chebyshev
    constant is needed here. -/
theorem cap_body {q : ℂ[X]} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    {r : ℝ} (hr : 0 < r) : cap (body q r) = r := by
  have hmem : r ∈ {s : ℝ | 0 ≤ s ∧ ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≠ 0 ∧
      ∀ z ∈ body q r, ‖p.eval z‖ ≤ s^p.natDegree} := ⟨hr.le,q,hm,hn,fun _ hz => hz⟩
  refine le_antisymm ?_ ?_
  · unfold cap
    exact csInf_le ⟨0,fun _ h => h.1⟩ hmem
  apply le_csInf ⟨_,hmem⟩
  rintro s ⟨hs,p,hp,hpn,hb⟩
  let t := r^q.natDegree
  have ht : 0 < t := pow_pos hr _
  have hx : ∀ u ∈ sphere (0 : ℂ) 1, ‖reflected p.roots q t u‖ ≤ (s^p.natDegree)^q.natDegree := by
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    rw [reflected_norm _ _ _ hu']
    exact resultant_bound hm hn hp hb (by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,hu',div_one])
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0
    (by norm_num : (0 : ℝ) < 1) (reflected_diff p.roots q t).diffContOnCl hx
  have he : reflected p.roots q t 0 = (t : ℂ)^p.natDegree := by
    simp [reflected,Multiset.map_const',Multiset.prod_replicate,
      (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hpow : t^p.natDegree ≤ (s^p.natDegree)^q.natDegree := by
    simpa [he,norm_pow,Real.norm_eq_abs,abs_of_pos ht] using hd
  unfold t at hpow
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p.natDegree] at hpow
  by_contra! h
  exact (pow_lt_pow_left₀ h hs (Nat.mul_ne_zero hn hpn)).not_ge hpow

end Split509

end
end
/-! ### Upstream module `Proof509/Enclosure.lean` -/

section

open _root_.Polynomial _root_.Set Metric _root_.Topology _root_.Filter
noncomputable section
namespace Split509

variable {S A B : Set ℂ} {f q : ℂ[X]} {r : ℝ}

/-- Projection in the real Euclidean plane reduces the distance to every
    point of the original set, not just the distance to the set. -/
theorem project_root (hs : S.Nonempty) (u : ℂ) :
    ∃ v ∈ closedConvexHull ℝ S, ∀ z ∈ S, ‖z-v‖ ≤ ‖z-u‖ := by
  have hh : S ⊆ closedConvexHull ℝ S := subset_closedConvexHull
  have hc : Convex ℝ (closedConvexHull ℝ S) := convex_closedConvexHull
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex (hs.mono hh)
    isClosed_closedConvexHull.isComplete hc u
  refine ⟨v,hv,?_⟩
  intro z hz
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he z (hh hz)
  have heq := norm_sub_sq_real (u-v) (z-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u z] at heq
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (z-u),norm_nonneg (z-v)]

/-- Root projection retains the entire sublevel constraint on S. -/
theorem project_polynomial (hs : S.Nonempty) (hm : q.Monic) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ w ∈ p.roots, w ∈ closedConvexHull ℝ S) ∧
      ∀ z ∈ S, ‖p.eval z‖ ≤ ‖q.eval z‖ := by
  choose v hv hd using project_root hs
  let m := q.roots.map v
  let p := (m.map (fun a => X - C a)).prod
  have hp : p.Monic := monic_multisetProd_X_sub_C m
  have he : p.roots = m := roots_multiset_prod_X_sub_C m
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,he,Multiset.card_map,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  · rw [he]
    intro w hw
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hw
    exact hv t
  · intro z hz
    rw [norm_eval_factors hp,norm_eval_factors hm,he,Multiset.map_map]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      (fun x _ => hd x z hz)

def scales (S : Set ℂ) :=
  {s : ℝ | 0 ≤ s ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q s}

theorem scales_nonempty (hs : IsCompact S) : (scales S).Nonempty := by
  obtain ⟨r,h⟩ := isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hs.isBounded
  refine ⟨max r 0,le_max_right _ _,X,monic_X,by simp,?_⟩
  intro z hz
  have hr : ‖z‖ ≤ r := by simpa [mem_closedBall] using h hz
  simpa [body] using hr.trans (le_max_left r 0)

theorem cap_mono (h : A ⊆ B) (hb : IsCompact B) : cap A ≤ cap B := by
  change sInf (scales A) ≤ sInf (scales B)
  apply le_csInf (scales_nonempty hb)
  rintro r ⟨hr,q,hm,hn,hq⟩
  exact csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨hr,q,hm,hn,h.trans hq⟩

theorem cap_nonneg (hs : IsCompact S) : 0 ≤ cap S :=
  le_csInf (scales_nonempty hs) (fun _ h => h.1)

/-- For every larger scale one can require that all the roots of the
    enclosing lemniscate lie in the closed convex hull of S. -/
theorem enclosure (hs : S.Nonempty) (hk : IsCompact S) (hr : cap S < r) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q r ∧
      ∀ w ∈ q.roots, w ∈ closedConvexHull ℝ S := by
  obtain ⟨s,⟨hs0,p,hp,hn,hps⟩,hsr⟩ := exists_lt_of_csInf_lt (scales_nonempty hk) hr
  obtain ⟨q,hq,hdeg,hw,hdom⟩ := project_polynomial hs hp
  refine ⟨q,hq,hdeg ▸ hn,?_,hw⟩
  intro z hz
  change ‖q.eval z‖ ≤ r^q.natDegree
  rw [hdeg]
  exact (hdom z hz).trans ((show ‖p.eval z‖ ≤ s^p.natDegree from hps hz).trans
    (pow_le_pow_left₀ hs0 hsr.le _))

/-- A nonempty compact side of a compact partition of a polynomial body
    contains a root. This works even at a critical value. -/
theorem side_root (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : body q r = A ∪ B) : ∃ w ∈ q.roots, w ∈ A := by
  have ho : IsOpen (q.eval '' Bᶜ) :=
    (q.isOpenQuotientMap_eval hn).isOpenMap _ cb.isClosed.isOpen_compl
  have hc : IsClosed (q.eval '' A) := (ca.image q.continuous).isClosed
  have hsub : A ⊆ Bᶜ := Set.disjoint_left.mp hd
  let D := closedBall (0 : ℂ) (r^q.natDegree)
  have hD (z : ℂ) : q.eval z ∈ D ↔ z ∈ body q r := by simp [D,body,mem_closedBall]
  suffices (0 : ℂ) ∈ q.eval '' A by
    obtain ⟨w,hw,hw0⟩ := this
    exact ⟨w,(mem_roots hm.ne_zero).mpr hw0,hw⟩
  by_contra h0
  have hu : D ⊆ q.eval '' Bᶜ ∪ (q.eval '' A)ᶜ := by
    intro w _
    by_cases hw : w ∈ q.eval '' A
    · exact Or.inl (image_mono hsub hw)
    · exact Or.inr hw
  obtain ⟨z,hz⟩ := ha
  have hz' : z ∈ body q r := he.symm ▸ (Or.inl hz : z ∈ A ∪ B)
  have h0' : (0 : ℂ) ∈ D := mem_closedBall_self (pow_pos hr _).le
  obtain ⟨_,hw,⟨v,hv,rfl⟩,hv'⟩ := (convex_closedBall (0 : ℂ) (r^q.natDegree)).isPreconnected
    _ _ ho hc.isOpen_compl hu ⟨_,(hD z).mpr hz',z,hsub hz,rfl⟩ ⟨0,h0',h0⟩
  exact hv (((he ▸ (hD v).mp hw : v ∈ A ∪ B)).resolve_left (fun h => hv' ⟨v,h,rfl⟩))

/-- Why the separating line for the enclosure genuinely cuts S. -/
theorem cut_nonempty (hs : S ⊆ A ∪ B) (sep : Disjoint (closedConvexHull ℝ A)
    (closedConvexHull ℝ B)) (hw : ∃ w ∈ A, w ∈ closedConvexHull ℝ S) :
    (S ∩ A).Nonempty := by
  obtain ⟨w,ha,hh⟩ := hw
  by_contra h
  have hsb : S ⊆ B := fun z hz => (hs hz).resolve_left (fun ha => h ⟨z,hz,ha⟩)
  have hh' : closedConvexHull ℝ S ⊆ closedConvexHull ℝ B :=
    closedConvexHull_min (hsb.trans subset_closedConvexHull)
      convex_closedConvexHull isClosed_closedConvexHull
  exact Set.disjoint_left.mp sep (subset_closedConvexHull ha) (hh' hh)

end Split509

end
end
/-! ### Upstream module `Proof509/Fekete.lean` -/

section

/-!
# A finite-charge alternative to the auxiliary Green function

These are logarithmic potentials clipped at a fixed positive radius.
All sums include the diagonal, with finite prescribed self-interaction.
-/

open _root_.Polynomial _root_.Set _root_.Real Metric _root_.Filter _root_.Topology _root_.MeasureTheory
noncomputable section
namespace Split509

def clipped (ε : ℝ) (u z : ℂ) : ℝ := log (max ε ‖z-u‖)

variable {S : Set ℂ} {s ε : ℝ} {n : ℕ}

theorem clipped_symm (ε : ℝ) (u z : ℂ) : clipped ε u z = clipped ε z u := by
  unfold clipped
  rw [norm_sub_rev]

theorem clipped_cont (he : 0 < ε) (u : ℂ) : Continuous (clipped ε u) := by
  exact (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z => (lt_of_lt_of_le he (le_max_left _ _)).ne')

theorem clipped_submean (he : 0 < ε) (u z : ℂ) :
    clipped ε u z ≤ circleAverage (clipped ε u) z ε := by
  have hg : green (X - C u) ε = clipped ε u - (fun _ => log ε) := by
    ext t
    simp [green,clipped]
  have hmm := green_submean he (X - C u) z he
  rw [hg, circleAverage_sub ((clipped_cont he u).continuousOn.circleIntegrable he.le)
    (circleIntegrable_const _ _ _),circleAverage_const,Pi.sub_apply] at hmm
  exact (sub_le_sub_iff_right _).mp hmm

lemma greedy_point (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (w : Fin n → ℂ) :
    ∃ z ∈ S, (n : ℝ) * log s ≤ ∑ i, clipped ε (w i) z := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,by simp⟩
  let q := ∏ i : Fin n, (X - C (w i))
  have hdeg : q.natDegree = n := by simp [q]
  have hq : q.Monic := monic_prod_X_sub_C w _
  have hx : ∃ z ∈ S, s^n < ‖q.eval z‖ := by
    by_contra! h
    apply hcap.not_ge
    change sInf (scales S) ≤ s
    exact csInf_le ⟨0,fun _ hu => hu.1⟩
      ⟨hs.le,q,hq,hdeg ▸ hn,fun z hz => by rw [body, mem_ofPred_eq,hdeg];exact h z hz⟩
  obtain ⟨z,hz,hgt⟩ := hx
  have hle : s^n ≤ ∏ i, max ε ‖z-w i‖ := by
    refine hgt.le.trans ?_
    simp only [q,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => le_max_right _ _)
  have ht := log_le_log (pow_pos hs n) hle
  rw [log_pow,log_prod (fun i _ => (lt_of_lt_of_le he (le_max_left ε ‖z-w i‖)).ne')] at ht
  exact ⟨z,hz,ht⟩

theorem greedy_energy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (n : ℕ) :
    ∃ w : Fin n → ℂ, (∀ i, w i ∈ S) ∧
      (n : ℝ) * ((n : ℝ) - 1) * log s + (n : ℝ) * log ε ≤
        ∑ i, ∑ j, clipped ε (w i) (w j) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hh⟩ := ih
    obtain ⟨z,hz,hgt⟩ := greedy_point hne hs hcap he w
    refine ⟨Fin.cons z w, Fin.cases hz hw, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ,Finset.sum_add_distrib,
      Nat.cast_succ]
    have hd : clipped ε z z = log ε := by simp [clipped,max_eq_left he.le]
    simp_rw [hd, clipped_symm ε z]
    linarith

/-- Interaction of circular charges, normalized by the square of the count. -/
def circleEnergy {n : ℕ} (ε : ℝ) (u : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε) / (n:ℝ)^2

theorem clipped_scaling {w : ℂ} (o x y : ℂ) (hw : 0 < ‖w‖) (he : 0 < ε) :
    clipped (ε*‖w‖) x y =
      clipped ε ((x-o)/w) ((y-o)/w) + log ‖w‖ := by
  have ht : 0 < max ε (‖y-x‖/‖w‖) := he.trans_le (le_max_left _ _)
  unfold clipped
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, ← log_mul ht.ne' hw.ne',
    max_mul_of_nonneg _ _ hw.le,div_mul_cancel₀ _ hw.ne']

theorem normalized_greedy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (o w : ℂ) (hw : 0 < ‖w‖) (n : ℕ) (hn : 0 < n) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ S) ∧
      log (s / ‖w‖) + (log ε - log (s / ‖w‖))/(n:ℝ) ≤
        circleEnergy ε (fun i => (z i - o) / w) := by
  obtain ⟨z,hz,h⟩ := greedy_energy hne hs hcap (mul_pos he hw) n
  let u := fun i => (z i-o)/w
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hub : (∑ i, ∑ j, clipped (ε * ‖w‖) (z i) (z j)) ≤
      ∑ i, ∑ j, (circleAverage (clipped ε (u i)) (u j) ε + log ‖w‖) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [clipped_scaling o _ _ hw he]
    exact add_le_add_left (clipped_submean he (u i) (u j)) _
  have htotal := h.trans hub
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,log_mul he.ne' hw.ne'] at htotal
  refine ⟨z,hz,?_⟩
  rw [circleEnergy, le_div_iff₀ (sq_pos_of_pos hn'), log_div hs.ne' hw.ne']
  change _ ≤ ∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε
  rw [add_mul, sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hn'.ne']
  linarith

/-- Only sequences of equal circular test charges are needed: no smoothness,
    capacity attainment, or Green function of a cut piece is assumed. -/
theorem cap_from_circleEnergy {a : ℝ} (ha : 0 < a) (hne : S.Nonempty)
    (o w : ℂ) (hw : 0 < ‖w‖)
    (bound : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ S) →
        circleEnergy ε (fun i => (z i - o) / w) ≤ log a + δ) :
    cap S ≤ ‖w‖ * a := by
  by_contra! h
  obtain ⟨s,hsa,hsc⟩ := exists_between h
  have hs : 0 < s := (mul_pos hw ha).trans hsa
  have hlt : log a < log (s / ‖w‖) := log_lt_log ha
    ((lt_div_iff₀ hw).mpr (by linarith))
  obtain ⟨ε,he,hb⟩ := bound ((log (s/‖w‖) - log a) / 2) (by linarith)
  have ht : Tendsto (fun n : ℕ => log (s / ‖w‖) + (log ε - log (s/‖w‖))/(n : ℝ))
      atTop (𝓝 (log (s/‖w‖))) := by
    simpa using (tendsto_const_nhds (x := log (s/‖w‖))).add
      (tendsto_const_nhds (x := log ε - log (s/‖w‖)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have hc : log (s/‖w‖) ≤ log a + (log (s/‖w‖) - log a) / 2 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨z,hz,hb'⟩ := normalized_greedy hne hs hsc he o w hw n hn
    exact hb'.trans (hb n hn z hz)
  linarith

end Split509

end
end
/-! ### Upstream module `Proof509/Radial.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509

def axis (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)
@[simp] lemma axis_norm (θ : ℝ) : ‖axis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ray (u : ℂ) (r θ : ℝ) : circleMap u r θ = u + r • axis θ := by
  simp [circleMap,axis, Complex.real_smul]
lemma polar_ray (u : ℂ) (p : ℝ × ℝ) :
    u + Complex.polarCoord.symm p = circleMap u p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
lemma lip_ray (u : ℂ) (θ : ℝ) : LipschitzWith 1 (fun t => circleMap u t θ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [ray,ray,dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,norm_smul, axis_norm,dist_eq_norm]; simp
lemma ray_average (v : ℂ → ℝ) (u : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, v (circleMap u r θ)) = 2*π*circleAverage v u r := by
  have hp := ((periodic_circleMap u r).comp v).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring,zero_add] at hp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleAverage_def, smul_eq_mul,← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  exact hp

def annField (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => (t^2)⁻¹ • (z-u)) ‖z-u‖

def along (v : ℂ → ℝ) (u z : ℂ) :=
  deriv (fun t : ℝ => v (u + t • (‖z-u‖⁻¹ • (z-u)))) ‖z-u‖

def radPair (v : ℂ → ℝ) (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => t⁻¹ * along v u z) ‖z-u‖

variable {v : ℂ → ℝ} {u z : ℂ} {ε R : ℝ} {L : ℝ≥0}

lemma ann_d (he : 0 < ε) (hd : DifferentiableAt ℝ v z) (u : ℂ) (R : ℝ) :
    inner ℝ (∇ v z) (annField u ε R z) = radPair v u ε R z := by
  unfold annField radPair along
  rw [inner_gradient_left]
  by_cases h : ‖z-u‖ ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h]
    have hn := (he.trans h.1).ne'
    let U := ‖z-u‖⁻¹ • (z-u)
    let f := fun t : ℝ => u + t • U
    have hz : f ‖z-u‖ = z := by unfold f U; rw [smul_inv_smul₀ hn, add_sub_cancel]
    have hd' : HasDerivAt f U ‖z-u‖ := by
      simpa only [one_smul] using (((hasDerivAt_id' ‖z-u‖).smul_const U).const_add u)
    have hdf : HasFDerivAt v (fderiv ℝ v z) (f ‖z-u‖) := by rw [hz]; exact hd.hasFDerivAt
    have heq := (hdf.comp_hasDerivAt _ hd').deriv
    change _ = _ * deriv (v ∘ f) ‖z-u‖
    rw [heq]
    unfold U; rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul, ← inv_pow, sq, mul_assoc]
  · rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

lemma polar_pair (v : ℂ → ℝ) (u : ℂ) (ε R r θ : ℝ) (hr : 0 < r) :
    r • radPair v u ε R (circleMap u r θ) =
    (Ioc ε R).indicator (fun t => deriv (fun s => v (circleMap u s θ)) t) r := by
  have hd : circleMap u r θ - u = r • axis θ := by rw [ray,add_sub_cancel_left]
  have hn : ‖circleMap u r θ - u‖ = r := by simp [hd,abs_of_pos hr]
  rw [radPair,hn]
  by_cases h : r ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul,along,hn,hd,inv_smul_smul₀ hr.ne']
    simp_rw [ray]
  · rw [indicator_of_notMem h, indicator_of_notMem h,smul_zero]

lemma radial_identity (hv : LipschitzWith L v) (u : ℂ) (he : 0 < ε) (hr : ε ≤ R) :
    (∫ z, inner ℝ (∇ v z) (annField u ε R z)) =
      2*π*(circleAverage v u R - circleAverage v u ε) := by
  let D := fun p : ℝ × ℝ => deriv (fun s => v (circleMap u s p.2)) p.1
  have hm : Measurable D := by
    let f := fun θ r : ℝ => v (circleMap u r θ)
    have hc : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f circleMap
      exact hv.continuous.comp (by fun_prop)
    have hh := (measurable_deriv_with_param (f:=f) hc).comp (measurable_swap (α:=ℝ) (β:=ℝ))
    exact hh
  have hi : IntegrableOn D (Ioc ε R ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable (L:ℝ) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_Ioc_lt_top) (measure_Ioo_lt_top)
    · filter_upwards with p
      simpa only [mul_one,D,Function.comp_def] using (norm_deriv_le_of_lipschitz (x₀:=p.1) (hv.comp (lip_ray u p.2)))
  have heq : (fun z => inner ℝ (∇ v z) (annField u ε R z)) =ᵐ[volume] radPair v u ε R :=
    (hv.ae_differentiableAt (μ := volume)).mono (fun _ hz => ann_d he hz u R)
  rw [integral_congr_ae heq, ← integral_add_left_eq_self (radPair v u ε R) u,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hid : EqOn (fun p : ℝ × ℝ => p.1 • radPair v u ε R (u + Complex.polarCoord.symm p))
      ((Ioc ε R ×ˢ (univ : Set ℝ)).indicator D) (Ioi 0 ×ˢ Ioo (-π) π) := by
    intro p hp
    dsimp only
    rw [polar_ray,polar_pair _ _ _ _ _ _ hp.1]
    simp only [indicator,D,mem_prod,mem_univ,and_true]
  have hset : Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∩ Ioc ε R ×ˢ univ = Ioc ε R ×ˢ Ioo (-π) π := by
    ext x; simp only [mem_inter_iff,mem_prod,mem_univ,and_true,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨he.trans h.1.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hid,
    setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),hset]
  change (∫ p in Ioc ε R ×ˢ Ioo (-π) π, D p ∂(volume : Measure ℝ).prod volume) = _
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm D hi]
  have hθ (θ : ℝ) : ∫ t in Ioc ε R, D (t,θ) = v (circleMap u R θ) - v (circleMap u ε θ) := by
    rw [← intervalIntegral.integral_of_le hr]
    exact ((hv.comp (lip_ray u θ)).lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  have hi' (r : ℝ) : IntegrableOn (fun θ => v (circleMap u r θ)) (Ioo (-π) π) :=
    (hv.continuous.comp (continuous_circleMap u r)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [hθ]
  rw [integral_sub (hi' R) (hi' ε), ray_average,ray_average, mul_sub]

end Split509

end
end
/-! ### Upstream module `Proof509/Annular.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

def qlog (ε R : ℝ) (u z : ℂ) : ℝ := min (clipped ε u z) (log R)

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

lemma lip_qlog (he : 0 < ε) (u : ℂ) (R : ℝ) :
    LipschitzWith (Real.toNNReal ε⁻¹) (qlog ε R u) := by
  refine LipschitzWith.min_const (f:=clipped ε u) (LipschitzWith.of_le_add_mul' _ ?_) _
  intro x y
  let a := fun z : ℂ => max ε ‖z-u‖
  have ha (z : ℂ) : ε ≤ a z := le_max_left _ _
  have hx : LipschitzWith 1 a := by
    simpa only [dist_eq_norm,a] using ((LipschitzWith.dist_left u).const_max ε)
  have hy : a x - a y ≤ dist x y := by
    simpa using sub_le_iff_le_add'.mpr (hx.le_add_mul x y)
  apply sub_le_iff_le_add'.mp
  refine (log_tangent (he.trans_le (ha x)) (he.trans_le (ha y))).trans ?_
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hy (he.trans_le (ha y)).le).trans
    (div_le_div_of_nonneg_left dist_nonneg he (ha y))

lemma grad_log_rad (u : ℂ) (hz : 0 < ‖z-u‖) :
    HasGradientAt (fun x => log ‖x-u‖) ((‖z-u‖^2)⁻¹ • (z-u)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const u).norm_sq).log
    (pow_ne_zero 2 hz.ne')).const_mul (2⁻¹ : ℝ)
  convert! h using 1
  · ext x; simp [log_pow]
  · ext x
    simp only [InnerProductSpace.toDual_apply_apply,real_inner_smul_left,innerSL_apply_apply,
      smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul, two_smul]
    ring

lemma grad_qlog (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) :
    (∇ (qlog ε R u)) =ᵐ[volume] annField u ε R := by
  have hs (r : ℝ) : ∀ᵐ z : ℂ, ‖z-u‖ ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_eq_norm] using
      Measure.addHaar_sphere volume u r
  filter_upwards [hs ε, hs R] with z hε hR
  have hC : ContinuousAt (fun x => ‖x-u‖) z := by fun_prop
  unfold annField
  rcases hε.lt_or_gt with h|h
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => hz.1.not_ge h.le)]
    refine ((hasGradientAt_const z (log ε)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (gt_mem_nhds h)] with x hx
    exact (by rw [qlog,clipped,max_eq_left (show ‖x-u‖ ≤ ε from le_of_lt hx),
      min_eq_left (log_le_log he hr)])
  rcases hR.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show ‖z-u‖ ∈ Ioc ε R from ⟨h,h'.le⟩)]
    refine ((grad_log_rad u (he.trans h)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h),hC.eventually (gt_mem_nhds h')] with x hx hy
    change ε < ‖x-u‖ at hx
    change ‖x-u‖ < R at hy
    rw [qlog,clipped,max_eq_right hx.le,min_eq_left (log_le_log (he.trans hx) hy.le)]
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => h'.not_ge hz.2)]
    refine ((hasGradientAt_const z (log R)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h')] with x hx
    change R < ‖x-u‖ at hx
    rw [qlog,clipped,max_eq_right (hr.trans hx.le),min_eq_right (log_le_log (he.trans_le hr) hx.le)]

lemma integral_pair_localize (v : ℂ → ℂ) (ε R : ℝ) (hu : ‖u‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (v z) (annField u ε R z)) =
    ∫ z, inner ℝ (v z) (annField u ε R z) := by
  rw [← integral_indicator measurableSet_closedBall]
  congr 1
  funext z
  by_cases h : z ∈ closedBall (0:ℂ) (R+B)
  · exact indicator_of_mem h _
  have hn : ‖z-u‖ ∉ Ioc ε R := by
    intro ht
    apply h
    rw [mem_closedBall,_root_.dist_zero_right]
    exact (norm_le_norm_sub_add z u).trans (add_le_add ht.2 hu)
  rw [indicator_of_notMem h]
  simp [annField,indicator_of_notMem hn]

lemma ann_pair_upper (he : 0 < ε) (hr : ε + 2*B ≤ R)
    {w : ℂ} (hu : ‖u‖ ≤ B) (hw : ‖w‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (annField u ε R z) (annField w ε R z)) ≤
    2*π*(log R - circleAverage (clipped ε u) w ε) := by
  have hr' : ε ≤ R := by linarith [norm_nonneg u]
  have hgr : (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) =ᵐ[volume]
      (fun z => inner ℝ (∇ (qlog ε R u) z) (annField w ε R z)) := by
    filter_upwards [grad_qlog he hr' u] with z hz
    rw [hz]
  rw [integral_pair_localize _ _ _ hw,integral_congr_ae hgr,radial_identity (lip_qlog he u R) w he hr']
  have hbot : circleAverage (qlog ε R u) w ε = circleAverage (clipped ε u) w ε := by
    apply circleAverage_congr_sphere
    intro z hz
    rw [mem_sphere,abs_of_pos he,dist_eq_norm] at hz
    have hz' : ‖z-u‖ ≤ R := by
      linarith [norm_sub_le z u,norm_le_norm_sub_add z w]
    exact min_eq_left (log_le_log (he.trans_le (le_max_left _ _)) (max_le hr' hz'))
  have htop : circleAverage (qlog ε R u) w R ≤ log R := by
    have hi := (lip_qlog he u R).continuous.continuousOn.circleIntegrable (he.trans_le hr').le (c:=w)
    exact (circleAverage_mono hi (circleIntegrable_const (log R) w R)
      (fun z _ => min_le_right _ _)).trans (circleAverage_const _ _ _).le
  rw [hbot]
  gcongr
end Split509

end
end
/-! ### Upstream module `Proof509/Gram.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {n : ℕ} {u' : Fin n → ℂ}
def energyBall (v : ℂ → ℝ) (r : ℝ) := ∫ z in closedBall (0:ℂ) r, ‖∇ v z‖ ^ 2

lemma bounded_grad (hv : LipschitzWith L v) (z : ℂ) : ‖∇ v z‖ ≤ L := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hv

lemma meas_grad (v : ℂ → ℝ) : Measurable (∇ v) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ v)

lemma pairing_integrable {w : ℂ → ℝ} {M : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith M w) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (∇ w z)) (closedBall (0:ℂ) r) := by
  have hm := (continuous_inner (𝕜 := ℝ)).measurable.comp ((meas_grad v).prodMk (meas_grad w))
  refine IntegrableOn.of_bound measure_closedBall_lt_top hm.aestronglyMeasurable ((L:ℝ)*M) ?_
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (bounded_grad hv z) (bounded_grad hw z)
    (norm_nonneg _) L.coe_nonneg)

lemma grad_sq_integrable (hv : LipschitzWith L v) (r : ℝ) :
    IntegrableOn (fun z => ‖∇ v z‖^2) (closedBall (0:ℂ) r) := by
  simpa only [real_inner_self_eq_norm_sq] using (pairing_integrable hv hv r)

lemma pair_integrable (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (annField u ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pairing_integrable hv (lip_qlog he u R) r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma field_integrable (he : 0 < ε) (hr : ε ≤ R) (u w : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pair_integrable (lip_qlog he u R) he hr w r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma gram_point (x : ℂ) (y : Fin n → ℂ) :
    (2*(n:ℝ)) * (∑ i, inner ℝ x (y i)) ≤
     (n:ℝ)^2 * ‖x‖^2 + (∑ i, ∑ j, inner ℝ (y i) (y j)) := by
  have ht := sq_nonneg ‖(n:ℝ) • x - ∑ i, y i‖
  rw [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n),
    mul_pow,real_inner_smul_left,← real_inner_self_eq_norm_sq (∑ i, y i),sum_inner] at ht
  simp_rw [inner_sum] at ht
  linarith

lemma gram_integral (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : Fin n → ℂ) (r : ℝ) :
    (2*(n:ℝ)) * (∑ i, ∫ z in closedBall (0:ℂ) r, inner ℝ (∇ v z) (annField (u i) ε R z)) ≤
     (n:ℝ)^2 * energyBall v r +
       (∑ i, ∑ j, ∫ z in closedBall (0:ℂ) r, inner ℝ (annField (u i) ε R z) (annField (u j) ε R z)) := by
  let k := fun i z => annField (u i) ε R z
  let μ := volume.restrict (closedBall (0:ℂ) r)
  have hc : ∀ i ∈ Finset.univ, Integrable (fun z => inner ℝ (∇ v z) (k i z)) μ :=
    fun i _ => pair_integrable hv he hr (u i) r
  have hb (i : Fin n) : ∀ j ∈ Finset.univ, Integrable (fun z => inner ℝ (k i z) (k j z)) μ :=
    fun j _ => field_integrable he hr (u i) (u j) r
  have hbs : ∀ i ∈ Finset.univ, Integrable (fun z => ∑ j, inner ℝ (k i z) (k j z)) μ :=
    fun i _ => integrable_finsetSum _ (hb i)
  have ha : Integrable (fun z => ‖∇ v z‖^2) μ := grad_sq_integrable hv r
  have h := integral_mono ((integrable_finsetSum _ hc).const_mul (2*(n:ℝ)))
    ((ha.const_mul ((n:ℝ)^2)).add (integrable_finsetSum _ hbs))
    (fun z => gram_point (∇ v z) (fun i => k i z))
  simp only [Pi.add_apply] at h
  rw [integral_add (ha.const_mul _) (integrable_finsetSum _ hbs),integral_const_mul,
    integral_const_mul,integral_finsetSum _ hc,integral_finsetSum _ hbs] at h
  simp_rw [fun i => integral_finsetSum _ (hb i)] at h
  exact h

/-- The diagonal charge is finite. No asymptotic approximation enters this inequality. -/
theorem finite_comparison (hv : LipschitzWith L v) (he : 0 < ε) (hB : 0 ≤ B)
    (hr : ε + 2*B ≤ R) {A C : ℝ} (hn : 0 < n)
    (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ B)
    (hav : ∀ i, A ≤ circleAverage v (u i) R - circleAverage v (u i) ε)
    (hen : energyBall v (R+B) ≤ 2*π*C) :
    circleEnergy ε u ≤ log R + C - 2*A := by
  have hr' : ε ≤ R := by linarith
  have hx (i : Fin n) : 2*π*A ≤ ∫ z in closedBall (0:ℂ) (R+B),
      inner ℝ (∇ v z) (annField (u i) ε R z) := by
    rw [integral_pair_localize _ _ _ (hu i),radial_identity hv _ he hr']
    exact mul_le_mul_of_nonneg_left (hav i) (by positivity)
  have hy (i j : Fin n) := ann_pair_upper he hr (hu i) (hu j)
  have h := le_trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hx i))
      (show 0 ≤ 2*(n:ℝ) by positivity))
    ((gram_integral hv he hr' u (R+B)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hen (sq_nonneg _))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hy i j)))))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [circleEnergy, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
  linarith only [h]
end Split509

end
end
/-! ### Upstream module `Proof509/Variational.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {d a T H : ℝ} {S : Set ℂ}

lemma small_average (hv : LipschitzWith L v) (he : 0 < ε) (hz : v u ≤ d)
    (hs : L*ε ≤ d) : circleAverage v u ε ≤ 2*d := by
  refine (circleAverage_mono (hv.continuous.continuousOn.circleIntegrable he.le)
    (circleIntegrable_const (2*d) u ε) ?_).trans (circleAverage_const _ _ _).le
  intro z h
  rw [mem_sphere,abs_of_pos he] at h
  have ht := hv.le_add_mul z u
  rw [h] at ht
  linarith

end Split509

end
end
/-! ### Upstream module `Proof509/Slit.lean` -/

section

open _root_.Filter _root_.Set Metric _root_.Topology InnerProductSpace
noncomputable section
namespace Split509

/-- Confocal ellipses with foci ±2. -/
def major (z : ℂ) := (‖z+2‖ + ‖z-2‖) / 4
def slitGreen (z : ℂ) := Real.arcosh (major z)
def slit : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ 2}

theorem major_ge (z : ℂ) : 1 ≤ major z := by
  have h := norm_sub_le (z+2) (z-2)
  rw [show z+2-(z-2) = 4 by ring] at h
  norm_num at h
  unfold major
  linarith

theorem major_eq (z : ℂ) : major z = 1 ↔ z ∈ slit := by
  constructor
  · intro h
    unfold major at h
    have hu := Complex.abs_re_le_norm (z+2)
    have hv := Complex.abs_re_le_norm (z-2)
    norm_num [abs_le] at hu hv
    have he : ‖z+2‖ = z.re+2 := by linarith
    have hn := Complex.sq_norm (z+2)
    rw [he,Complex.normSq_apply] at hn
    norm_num at hn
    exact ⟨by nlinarith,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨him,hr⟩
    rw [abs_le] at hr
    have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    unfold major
    rw [he,show (z.re : ℂ)+2 = ((z.re+2 : ℝ) : ℂ) by push_cast; rfl,
      show (z.re : ℂ)-2 = ((z.re-2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ z.re+2),abs_of_nonpos (by linarith : z.re-2 ≤ 0)]
    ring

theorem slit_zero (z : ℂ) : slitGreen z = 0 ↔ z ∈ slit :=
  (Real.arcosh_eq_zero_iff (major_ge z)).trans (major_eq z)

theorem slit_nonneg (z : ℂ) : 0 ≤ slitGreen z := Real.arcosh_nonneg (major_ge z)

theorem slit_continuous : Continuous slitGreen := by
  have hc : Continuous major := by unfold major; fun_prop
  exact Real.continuousOn_arcosh.comp_continuous hc (fun z => major_ge z)

/-- Algebraic inversion of z = w + 1/w on the outside of the unit disk. -/
theorem slit_formula {w z : ℂ} (hw : 1 ≤ ‖w‖) (hz : z*w = w^2+1) :
    slitGreen z = Real.log ‖w‖ := by
  have hp : 0 < ‖w‖ := by linarith
  have h1 : ‖z+2‖*‖w‖ = ‖w+1‖^2 := by
    rw [← norm_mul,← norm_pow, add_mul,hz]; congr 1; ring
  have h2 : ‖z-2‖*‖w‖ = ‖w-1‖^2 := by
    rw [← norm_mul,← norm_pow, sub_mul,hz]; congr 1; ring
  have ht := parallelogram_law_with_norm ℝ w 1
  rw [norm_one] at ht
  have he : major z = Real.cosh (Real.log ‖w‖) := by
    rw [major,Real.cosh_eq, Real.exp_neg,Real.exp_log hp]
    field_simp
    linarith
  rw [slitGreen,he,Real.arcosh_cosh (Real.log_nonneg hw)]

lemma outside_branch {z : ℂ} (hz : z ∉ slit) :
    ∃ d : ℂ, d^2 = z^2-4 ∧ 1 < ‖(z+d)/2‖ := by
  have hlt : ∀ d : ℂ, d^2 = z^2-4 → 1 ≤ ‖(z+d)/2‖ → 1 < ‖(z+d)/2‖ := by
    intro d hd hw
    apply lt_of_le_of_ne hw
    intro he
    have hf := slit_formula hw (z := z) (by linear_combination -hd / 4)
    apply hz
    rw [← slit_zero,hf,← he,Real.log_one]
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by norm_num : 0 < 2)
  by_cases hw : 1 ≤ ‖(z+d)/2‖
  · exact ⟨d,hd,hlt d hd hw⟩
  have hm : ((z+d)/2)*((z+ -d)/2) = 1 := by linear_combination -hd / 4
  have hm' := congrArg norm hm
  rw [norm_mul,norm_one] at hm'
  have hv : 1 ≤ ‖(z+ -d)/2‖ := by
    by_contra! h
    have h' := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg ((z+d)/2))
      (lt_of_not_ge hw) h.le
    linarith
  have hd' : (-d)^2 = z^2-4 := by rw [neg_sq,hd]
  exact ⟨-d,hd',hlt _ hd' hv⟩

/-- Local holomorphic branch, normalized at the given point. The log in
    the square-root construction is taken near 1, including on the left ray. -/
theorem slit_harmonic {z : ℂ} (hz : z ∉ slit) : HarmonicAt slitGreen z := by
  obtain ⟨d,hd,hw⟩ := outside_branch hz
  have hne : z^2-4 ≠ 0 := by
    intro he
    have hd0 : d = 0 := by apply sq_eq_zero_iff.mp; rw [hd,he]
    rw [hd0,add_zero,norm_div] at hw
    have he' : ‖z‖^2 = 4 := by rw [← norm_pow,sub_eq_zero.mp he]; norm_num
    norm_num at hw
    nlinarith
  let R := fun u : ℂ => (u^2-4)/(z^2-4)
  have he : R z = 1 := div_self hne
  have ha : AnalyticAt ℂ R z := by unfold R; fun_prop
  have hl := ha.clog (he.symm ▸ Complex.one_mem_slitPlane)
  let D := fun u => d * Complex.exp (Complex.log (R u) / 2)
  let W := fun u : ℂ => (u + D u)/2
  have hD : AnalyticAt ℂ D z := by
    exact analyticAt_const.mul (hl.div_const.cexp)
  have hW : AnalyticAt ℂ W z := (analyticAt_id.add hD).div_const
  have h0 : 1 < ‖W z‖ := by simpa [W,D,he] using hw
  have hw0 : W z ≠ 0 := norm_pos_iff.mp (by linarith)
  apply (harmonicAt_congr_nhds (f₁ := slitGreen) _).mpr (hW.harmonicAt_log_norm hw0)
  filter_upwards [hW.continuousAt.norm.eventually (lt_mem_nhds h0),
    ha.continuousAt.eventually_ne (show R z ≠ 0 by rw [he]; norm_num)] with u hu hur
  have hu' : 1 < ‖W u‖ := hu
  have hsq : D u ^ 2 = u^2-4 := by
    unfold D
    rw [mul_pow,hd,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log hur]
    unfold R
    field_simp
  apply slit_formula hu'.le
  unfold W
  linear_combination -hsq / 4

theorem slit_mean {z : ℂ} {ρ : ℝ} (h : |ρ| < |z.im|) :
    Real.circleAverage slitGreen z ρ = slitGreen z := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have him := Complex.abs_im_le_norm (z-u)
  rw [Complex.sub_im,hm.1,sub_zero] at him
  rw [mem_closedBall,dist_eq_norm'] at hu
  linarith

end Split509

end
end
/-! ### Upstream module `Proof509/Transplant.lean` -/

noncomputable section
namespace Split509

def xy (x y : ℝ) : ℂ := x + y*Complex.I
def G (x y : ℝ) : ℝ := slitGreen (xy x y)
def b (x : ℝ) := G x 0
def ratio (p : ℝ) := (p+2)/4
def midpoint (p : ℝ) := (p-2)/2

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
@[simp] lemma xy_zero (x : ℝ) : xy x 0 = x := by simp [xy]

theorem G_nonneg (x y : ℝ) : 0 ≤ G x y := slit_nonneg _

lemma xy_dist (x y a : ℝ) :
    ‖xy x y - (a : ℂ)‖^2 = (x-a)^2 + y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [pow_two]

lemma major_formula (x y : ℝ) :
    major (xy x y) = (‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - ((2:ℝ):ℂ)‖)/4 := by
  simp [major,sub_neg_eq_add]

lemma vertical_mono {y v : ℝ} (h : |y| ≤ |v|) (x : ℝ) : G x y ≤ G x v := by
  have hh (a : ℝ) : ‖xy x y - (a : ℂ)‖ ≤ ‖xy x v - (a : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [xy_dist,xy_dist]
    exact add_le_add le_rfl (sq_le_sq.mpr h)
  apply (Real.arcosh_le_arcosh (zero_lt_one.trans_le (major_ge _))
    (zero_lt_one.trans_le (major_ge _))).mpr
  rw [major_formula,major_formula]
  exact div_le_div_of_nonneg_right (add_le_add (hh _) (hh _)) (by norm_num)

/-- Height of the confocal ellipse, expressed as the square root of
    (4 cosh² s - x²) tanh² s. -/
def height (x s : ℝ) := √((4 * Real.cosh s ^ 2 - x^2) * (Real.tanh s)^2)

lemma height_of_G (x y : ℝ) : height x (G x y) = |y| := by
  let c := Real.cosh (G x y)
  let u := ‖xy x y - ((-2:ℝ):ℂ)‖
  let v := ‖xy x y - ((2:ℝ):ℂ)‖
  have hc : 0 < c := Real.cosh_pos _
  have hs : u + v = 4*c := by
    unfold c G slitGreen
    rw [Real.cosh_arcosh (major_ge _),major_formula]
    unfold u v
    ring
  have hu : u^2 = (x- -2)^2+y^2 := xy_dist x y (-2)
  have hv : v^2 = (x-2)^2+y^2 := xy_dist x y 2
  have hd : (u-v)*c = 2*x := by
    linear_combination (hu - hv - (u-v)*hs)/4
  have hsum : (u-v)^2 = 4*x^2 + 4*y^2 + 16 - 16*c^2 := by
    linear_combination 2*hu + 2*hv - (u+v+4*c)*hs
  have he : (4*c^2-x^2)*((c^2-1)/c^2) = y^2 := by
    field_simp
    linear_combination (c^2*hsum - ((u-v)*c+2*x)*hd)/4
  unfold height
  rw [Real.tanh_eq_sinh_div_cosh,div_pow,
    show Real.sinh (G x y)^2 = c^2-1 by unfold c; rw [Real.cosh_sq]; ring,
    he, Real.sqrt_sq_eq_abs]

def U (p x y : ℝ) :=
  Real.arcosh ((‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - (p:ℂ)‖)/(p+2))

theorem U_is_slit {p : ℝ} (hp : -2 < p) (x y : ℝ) :
    U p x y = slitGreen ((xy x y - (midpoint p : ℂ))/(ratio p : ℂ)) := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hne : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (midpoint p : ℂ) - 2*ratio p = ((-2:ℝ) : ℂ) := by
    unfold midpoint ratio; push_cast; ring
  have hf : (midpoint p : ℂ) + 2*ratio p = p := by
    unfold midpoint ratio; push_cast; ring
  let z := xy x y
  have h1 : (z - (midpoint p : ℂ))/(ratio p : ℂ) + 2 =
      (z-((-2:ℝ):ℂ))/(ratio p : ℂ) := by rw [← he]; field_simp; ring
  have h2 : (z - (midpoint p : ℂ))/(ratio p : ℂ) - 2 =
      (z-(p:ℂ))/(ratio p : ℂ) := by
    conv_rhs => rw [← hf]
    field_simp
    ring
  unfold U slitGreen major
  rw [h1,h2,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  congr 1
  unfold z ratio
  have hh : 0 < p+2 := by linarith
  field_simp

def F (p x s : ℝ) :=
  if b x ≤ s then U p x (height x s)
  else if x < -2 then s * U p x 0 / b x else U p x 0

theorem transplant_slit (p x y : ℝ) : F p x (G x y) = U p x y := by
  have hb : b x ≤ G x y := vertical_mono (by simp) x
  have hn (a : ℝ) : ‖xy x |y| - (a : ℂ)‖ = ‖xy x y - (a : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),xy_dist,xy_dist,sq_abs]
  rw [F,if_pos hb,height_of_G,U,U,hn,hn]

theorem transplant_zero {p x : ℝ} (hp : -2 < p) (hx : x ≤ p) : F p x 0 = 0 := by
  by_cases h : x < -2
  · have hn : b x ≠ 0 := by
      intro he
      have hh := ((slit_zero _).mp he).2
      rw [xy_re,abs_le] at hh
      linarith
    have hg : 0 < b x := lt_of_le_of_ne (G_nonneg x 0) hn.symm
    rw [F,if_neg (not_le.mpr hg),if_pos h]
    simp
  have hu : U p x 0 = 0 := by
    have hne : p+2 ≠ 0 := by linarith
    unfold U
    rw [xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - -2),
        abs_of_nonpos (by linarith : x-p ≤ 0),show x - -2 + -(x-p) = p+2 by ring,
        div_self hne,Real.arcosh_zero]
  have he : height x 0 = 0 := by simp [height]
  simp [F,he,hu]

end Split509

end
/-! ### Upstream module `Proof509/Star.lean` -/

section

open _root_.MeasureTheory _root_.Set _root_.Real
noncomputable section
namespace Split509

def pair (w : ℝ → ℝ → ℝ) (x y r θ : ℝ) : ℝ :=
  w (x+r*cos θ) (y+r*sin θ) + w (x+r*cos θ) (y-r*sin θ)

/-- Local paired circle comparison in the open upper half-plane. -/
def Submean (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y → ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    IntervalIntegrable (pair w x y r) volume 0 π ∧
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ

def barrier (x y : ℝ) := y + 2*y^2 - x^2

theorem barrier_average (x y r : ℝ) :
    (∫ θ in (0:ℝ)..π, pair barrier x y r θ) = 2*π*barrier x y + π*r^2 := by
  have he : pair barrier x y r = fun θ =>
      (2*barrier x y + 4*r^2) + (-4*x*r)*cos θ + (-6*r^2)*cos θ^2 := by
    funext θ
    unfold pair barrier
    rw [show (y+r*sin θ + 2*(y+r*sin θ)^2 - (x+r*cos θ)^2 +
      (y-r*sin θ + 2*(y-r*sin θ)^2 - (x+r*cos θ)^2)) =
      2*(y+2*y^2-x^2) + 4*r^2*(sin θ^2+cos θ^2) - 4*x*r*cos θ - 6*r^2*cos θ^2 by ring,
      sin_sq_add_cos_sq]
    ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  · simp [smul_eq_mul]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem no_contact {w : ℝ → ℝ → ℝ} (hm : Submean w) {x y c δ : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hδ : 0 < δ)
    (maxi : ∀ u v : ℝ, |u-x| ≤ δ → |v-y| ≤ δ →
      w u v + c*barrier u v ≤ w x y + c*barrier x y) : False := by
  obtain ⟨r, hr, hrd, hi, hmean⟩ := hm x y hy δ hδ
  have hb : IntervalIntegrable (fun θ => c*pair barrier x y r θ) volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold pair barrier
    fun_prop
  have hle : (∫ θ in (0:ℝ)..π, pair w x y r θ + c*pair barrier x y r θ) ≤
      ∫ _θ in (0:ℝ)..π, 2*(w x y + c*barrier x y) := by
    apply intervalIntegral.integral_mono_on pi_pos.le (hi.add hb) intervalIntegrable_const
    intro θ _
    have hx : |x+r*cos θ-x| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_cos_le_one θ)).trans hrd.le
    have hu : |y+r*sin θ-y| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_sin_le_one θ)).trans hrd.le
    have hv : |y-r*sin θ-y| ≤ δ := by
      rwa [show y-r*sin θ-y = -(y+r*sin θ-y) by ring, abs_neg]
    unfold pair
    linarith [maxi _ _ hx hu, maxi _ _ hx hv]
  rw [intervalIntegral.integral_add hi hb, intervalIntegral.integral_const_mul,
    barrier_average, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith [mul_pos (mul_pos hc pi_pos) (sq_pos_of_pos hr)]

/-- Rectangle centred horizontally at the origin. Translate its centre
    to the vertical line of interest. Only boundary data are assumed. -/
theorem rectangle {w : ℝ → ℝ → ℝ} (hm : Submean w) {M c R : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (cont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc (-R,0) (R,R)))
    (base : ∀ x, w x 0 ≤ M)
    (outer : ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → w x y ≤ M/2)
    (small : c*(R+2*R^2) ≤ M/2)
    {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    w 0 t + c*(t+2*t^2) ≤ M := by
  let F : ℝ × ℝ → ℝ := fun z => w z.1 z.2 + c*barrier z.1 z.2
  have hF : ContinuousOn F (Icc (-R,0) (R,R)) := by
    apply cont.add
    apply Continuous.continuousOn
    unfold barrier
    fun_prop
  have hm0 : ((0,t) : ℝ × ℝ) ∈ Icc (-R,0) (R,R) :=
    ⟨⟨neg_nonpos.mpr hR.le,ht⟩,⟨hR.le,htR⟩⟩
  obtain ⟨⟨x,y⟩, ⟨⟨hxl,hyl⟩,hxr,hyr⟩, hx⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨_,hm0⟩ hF
  have htop : F (x,y) ≤ M := by
    change w x y + c*barrier x y ≤ M
    by_cases h : y = 0
    · subst y
      simp only [barrier, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_zero, add_zero, zero_sub, mul_neg]
      linarith [base x, mul_nonneg hc.le (sq_nonneg x)]
    by_cases ho : x = -R ∨ x = R ∨ y = R
    · have hq : barrier x y ≤ R+2*R^2 := by
        unfold barrier
        nlinarith [sq_nonneg x]
      linarith [outer x y hxl hxr hyl hyr ho, mul_le_mul_of_nonneg_left hq hc.le]
    push Not at ho
    have h1 : -R < x := lt_of_le_of_ne hxl ho.1.symm
    have h2 : x < R := lt_of_le_of_ne hxr ho.2.1
    have h3 : 0 < y := lt_of_le_of_ne hyl (Ne.symm h)
    have h4 : y < R := lt_of_le_of_ne hyr ho.2.2
    let δ := min (min (x+R) (R-x)) (min y (R-y))
    have hδ : 0 < δ := by
      simp only [δ,lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exfalso
    refine no_contact hm (x := x) (lt_of_le_of_ne hyl (Ne.symm h)) hc hδ ?_
    intro u v hu hv
    have hd : δ ≤ x+R ∧ δ ≤ R-x ∧ δ ≤ y ∧ δ ≤ R-y := by
      simp only [δ, min_le_iff]; aesop
    rw [abs_le] at hu hv
    apply hx (a := (u,v))
    exact ⟨⟨by change -R ≤ u; linarith, by change 0 ≤ v; linarith⟩,
      by change u ≤ R; linarith, by change v ≤ R; linarith⟩
  simpa [F,barrier] using (hx hm0).trans htop

/-- L is the paired integrand at θ and -θ, before translating v.
    The second hypothesis is the rearrangement bound at a fixed angle. -/
theorem paired_submean (w : ℝ → ℝ → ℝ) (x y r : ℝ) (q : ℝ → ℝ)
    (L : ℝ → ℝ → ℝ) (hq : Integrable q) (he : w x y = ∫ v, q v)
    (hi : Integrable (Function.uncurry L)
       (volume.prod (volume.restrict (Ioc 0 π))))
    (hm : ∀ v, 2*π*q v ≤ ∫ θ in (0:ℝ)..π, L v θ)
    (ht : ∀ θ ∈ Ioc 0 π, (∫ v, L v θ) ≤ pair w x y r θ)
    (hp : IntervalIntegrable (pair w x y r) volume 0 π) :
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ := by
  rw [he, ← integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le pi_pos.le] at hm
  refine (integral_mono (hq.const_mul (2*π)) hi.integral_prod_left hm).trans ?_
  change (∫ v, ∫ θ in Ioc 0 π, L v θ) ≤ _
  rw [integral_integral_swap hi]
  exact setIntegral_mono_on hi.integral_prod_right hp.1 measurableSet_Ioc ht

end Split509

end
end
/-! ### Upstream module `Proof509/Analysis.lean` -/

noncomputable section
namespace Split509

/- The hypotheses in these lemmas represent the traces and smooth derivatives
   of the manuscript. They do not assert existence of Green functions. -/

theorem upper_density (xx xs ss gx gy : ℝ)
    (harm : xx + 2*gx*xs + (gx^2+gy^2)*ss = 0) :
    2*(xs^2-ss*xx) = 2*((xs+gx*ss)^2+gy^2*ss^2) ∧ 0 ≤ 2*(xs^2-ss*xx) := by
  have he : 2*(xs^2-ss*xx) = 2*((xs+gx*ss)^2+gy^2*ss^2) := by
    rw [show xx = -(2*gx*xs + (gx^2+gy^2)*ss) by linarith]
    ring
  exact ⟨he, by rw [he]; positivity⟩

end Split509

end
/-! ### Upstream module `Proof509/Comparison.lean` -/

noncomputable section
namespace Split509

/-- A difference of the two hinges used in (5) and (10). -/
def hinge (g G : ℝ → ℝ → ℝ) (x y u : ℝ) :=
  max (u - g x y) 0 - max (u - G x y) 0

end Split509

end
/-! ### Upstream module `Proof509/Vertical.lean` -/

section

open _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology _root_.Polynomial
noncomputable section
namespace Split509

def profile (q : ℂ[X]) (r x y : ℝ) := green q r (xy x y)
def W (g : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y, g x y - G x y
def deficit (g : ℝ → ℝ → ℝ) (p x : ℝ) := W g p - W g x

def starValues (g : ℝ → ℝ → ℝ) (x y : ℝ) : Set ℝ :=
  {v | ∃ E : Set ℝ, MeasurableSet E ∧ IsBounded E ∧ volume.real E = 2*y ∧
    v = W g x + (∫ t in Icc (-y) y, G x t) - ∫ t in E, g x t}

def Wstar (g : ℝ → ℝ → ℝ) (x y : ℝ) := sSup (starValues g x y)

variable {q : ℂ[X]} {r x y p : ℝ} {g : ℝ → ℝ → ℝ}

lemma xy_cont (x : ℝ) : Continuous (xy x) := by unfold xy; fun_prop

lemma G_cont (x : ℝ) : Continuous (G x) := slit_continuous.comp (xy_cont x)

lemma prof_cont (hr : 0 < r) (q : ℂ[X]) (x : ℝ) :
    Continuous (profile q r x) := (green_continuous q hr).comp (xy_cont x)

lemma prof_nn (hn : q.natDegree ≠ 0) (hr : 0 < r) (x y : ℝ) :
    0 ≤ profile q r x y := by
  by_cases h : xy x y ∈ body q r
  · exact (green_zero h).ge
  · exact (green_pos hn hr h).le

lemma compact_low (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    IsCompact {y | profile q r x y ≤ u} := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (prof_cont hr q x) continuous_const,?_⟩
  have ht : Tendsto (xy x) (cobounded ℝ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _ tendsto_norm_cobounded_atTop
    intro w
    simpa using Complex.abs_im_le_norm (xy x w)
  have he := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn))
    (tendsto_norm_atTop_iff_cobounded.mpr ht)
  have ha := tendsto_atTop_mono
    (fun y => le_max_right (r^q.natDegree) ‖q.eval (xy x y)‖) he
  have hp : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd : Tendsto (profile q r x) (cobounded ℝ) atTop := by
    unfold profile green
    simp only [sub_eq_add_neg]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hp)
      ((Real.tendsto_log_atTop.comp ha).atTop_add tendsto_const_nhds)
  rw [isBounded_def]
  exact (hd.eventually (eventually_gt_atTop u)).mono fun _ h => not_le.mpr h

theorem star_trial (hn : q.natDegree ≠ 0) (hr : 0 < r)
    {E : Set ℝ} (he : IsCompact E) (hlen : volume.real E = 2*y) (x : ℝ) :
    W (profile q r) x + (∫ t in Icc (-y) y, G x t) - (∫ t in E, profile q r x t)
    ≤ Wstar (profile q r) x y := by
  apply le_csSup _ (show _ ∈ starValues (profile q r) x y from
    ⟨E,he.measurableSet,he.isBounded,hlen,rfl⟩)
  refine ⟨W (profile q r) x + (∫ t in Icc (-y) y, G x t),?_⟩
  rintro _ ⟨S,_,_,_,rfl⟩
  exact sub_le_self _ (integral_nonneg (fun t => prof_nn hn hr x t))

theorem star_base (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) :
    Wstar (profile q r) x 0 = W (profile q r) x := by
  have h := star_trial hn hr (E := ∅) isCompact_empty (y := 0) (by simp) x
  simp at h
  refine le_antisymm (csSup_le ?_ ?_) h
  · exact ⟨_, ∅,MeasurableSet.empty,by simp,by simp,rfl⟩
  · rintro _ ⟨S,_,_,_,rfl⟩
    have hh : 0 ≤ ∫ t in S, profile q r x t :=
      integral_nonneg fun t => prof_nn hn hr x t
    simpa using sub_le_self (W (profile q r) x) hh

/-- All the remaining star hypotheses refer to the actual supremum (3).
    'tail' only asks for arbitrarily large rectangles with small boundary data. -/
structure StarInput (g : ℝ → ℝ → ℝ) (p : ℝ) : Prop where
  positive : 0 < W g p
  maximum : ∀ x, W g x ≤ W g p
  integrable : ∀ x, Integrable (fun y => g x y - G x y)
  mean : ∀ a, Submean (fun X y => Wstar g (a+X) y)
  cont : ∀ a R : ℝ, ContinuousOn (fun z : ℝ × ℝ => Wstar g (a+z.1) z.2)
    (Icc (-R,0) (R,R))
  tail : ∀ a L : ℝ, ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar g (a+x) y ≤ W g p / 2

theorem star_deficit (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (a L : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ L →
      Wstar (profile q r) a t + c*(t+2*t^2) ≤ W (profile q r) p := by
  obtain ⟨R,hR,hl,ho⟩ := h.tail a L
  let c := (W (profile q r) p / 2)/(R+2*R^2)
  have hp := h.positive
  have hc : 0 < c := by unfold c; positivity
  have he : c*(R+2*R^2) ≤ W (profile q r) p/2 := by
    unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨c,hc,?_⟩
  intro t ht ht'
  have hh := rectangle (h.mean a) hc hR (h.cont a R)
    (fun x => (star_base hn hr (a+x)).le.trans (h.maximum _)) ho he ht (ht'.trans hl)
  simpa only [add_zero] using hh

theorem star_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Wstar (profile q r) x y ≤ W (profile q r) p := by
  obtain ⟨c,hc,hd⟩ := star_deficit hn hr h x y
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hd y hy le_rfl)

theorem gap (hn : q.natDegree ≠ 0) (hr : 0 < r) (h : StarInput (profile q r) p)
    (v : ℝ) : xy p v ∉ body q r := by
  intro hv
  obtain ⟨c,hc,hd⟩ := star_deficit hn hr h p 1
  obtain ⟨δ,hδ,he⟩ := (Metric.continuousAt_iff (a := v)).mp
    (prof_cont hr q p).continuousAt (c/4) (by positivity)

  let t := min 1 (δ/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < δ := (min_le_right _ _).trans_lt (by linarith)
  have hlen : volume.real (Icc (v-t) (v+t)) = 2*t := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hs := star_trial hn hr isCompact_Icc hlen p
  have hu : (∫ w in Icc (v-t) (v+t), profile q r p w) ≤
      ∫ _w in Icc (v-t) (v+t), c/4 := by
    apply setIntegral_mono_on ((prof_cont hr q p).continuousOn.integrableOn_compact
      isCompact_Icc) (integrableOn_const (isCompact_Icc.measure_ne_top)) measurableSet_Icc
    intro w hw
    have hw' : dist w v < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hw.1,hw.2]
    have hw'' := he hw'
    rw [Real.dist_eq,show profile q r p v = 0 from green_zero hv,sub_zero] at hw''
    exact (le_abs_self _).trans hw''.le
  rw [setIntegral_const,hlen,smul_eq_mul] at hu
  have hg : 0 ≤ ∫ w in Icc (-t) t, G p w := integral_nonneg fun _ => G_nonneg _ _
  linarith [hd t ht.le (min_le_left _ _),mul_pos hc ht,mul_pos hc (sq_pos_of_pos ht)]

lemma hinge_abs (g : ℝ → ℝ → ℝ) (x y u : ℝ) :
    |hinge g G x y u| ≤ |g x y - G x y| := by
  unfold hinge
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

/-- Derivation of (5). The compact sublevel works also when the threshold
    level has positive measure. We only integrate the difference of hinges. -/
theorem hinge_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (x u : ℝ) :
    (∫ y, hinge (profile q r) G x y u) ≤ deficit (profile q r) p x := by
  let g := profile q r
  let E := {t | g x t ≤ u}
  let y := volume.real E / 2
  let I := Icc (-y) y
  have he : IsCompact E := compact_low hn hr x u
  have hi : IsCompact I := isCompact_Icc
  have hy : 0 ≤ y := div_nonneg measureReal_nonneg (by norm_num)
  have hlen : volume.real E = 2*y := by unfold y; ring
  have hlen' : volume.real I = 2*y := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hstar := (star_trial hn hr he hlen x).trans (star_bound hn hr h x hy)
  have hc : Continuous (g x) := prof_cont hr q x
  have hG := G_cont x
  have hint : Integrable (fun t => hinge g G x t u) := by
    refine (h.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have hc' : Continuous (fun t => hinge g G x t u) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  have he' : IntegrableOn (g x) E := hc.continuousOn.integrableOn_compact he
  have hi' : IntegrableOn (G x) I := hG.continuousOn.integrableOn_compact hi
  have heu : IntegrableOn (fun _ => u) E := integrableOn_const he.measure_ne_top
  have hiu : IntegrableOn (fun _ => u) I := integrableOn_const hi.measure_ne_top
  have hm : (∫ t, hinge g G x t u) ≤
      ∫ t, E.indicator (fun v => u-g x v) t - I.indicator (fun v => u-G x v) t := by
    apply integral_mono hint (((heu.sub he').integrable_indicator he.measurableSet).sub
      ((hiu.sub hi').integrable_indicator hi.measurableSet))
    intro t
    change hinge g G x t u ≤ E.indicator (fun v => u-g x v) t - I.indicator (fun v => u-G x v) t
    unfold hinge
    apply sub_le_sub
    · by_cases ht : t ∈ E
      · rw [indicator_of_mem ht,max_eq_left (sub_nonneg.mpr (show g x t ≤ u from ht))]
      · rw [indicator_of_notMem ht,max_eq_right (sub_nonpos.mpr
          (le_of_not_ge (show ¬ g x t ≤ u from ht)))]
    · by_cases ht : t ∈ I
      · rw [indicator_of_mem ht]; exact le_max_left _ _
      · rw [indicator_of_notMem ht]; exact le_max_right _ _
  erw [integral_sub ((heu.sub he').integrable_indicator he.measurableSet)
        ((hiu.sub hi').integrable_indicator hi.measurableSet),
      integral_indicator he.measurableSet,integral_indicator hi.measurableSet,
      integral_sub heu he',integral_sub hiu hi',setIntegral_const,setIntegral_const,
      hlen,hlen'] at hm
  change W g x + (∫ t in I, G x t) - (∫ t in E, g x t) ≤ W g p at hstar
  change (∫ t, hinge g G x t u) ≤ W g p - W g x
  linarith

end Split509

end
end
/-! ### Upstream module `Proof509/Remainder.lean` -/

/-! ### Upstream module `Proof509/Energy.lean` -/

section

open _root_.Set _root_.Filter _root_.Topology _root_.MeasureTheory
noncomputable section
namespace Split509

abbrev Field2 := ℝ → ℝ → ℝ
abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def disk (R : ℝ) := {z : ℝ × ℝ | ‖xy z.1 z.2‖ < R}
def trial (g : Field2) (p : ℝ) : Field2 := fun x y => F p x (g x y)
def dotGrad (v h : Field2) (z : ℝ × ℝ) :=
  deriv (fun x => v x z.2) z.1 * deriv (fun x => h x z.2) z.1 +
  deriv (v z.1) z.2 * deriv (h z.1) z.2
def pairing (v h : Field2) (R : ℝ) := ∫ z in disk R, dotGrad v h z ∂plane
def referenceEnergy (a R : ℝ) := 2*Real.pi*(Real.log R - Real.log a)

end Split509

end
end
/-! ### Upstream module `Proof509/Construction.lean` -/

/-! ### Upstream module `Proof509/Transfer.lean` -/

section

open _root_.Polynomial _root_.Set Metric _root_.Topology _root_.Filter
noncomputable section
namespace Split509
variable {f : ℂ[X]} {A B S : Set ℂ}

lemma piece_sdiff (ha : Piece f A) (hb : Piece f B) (hne : (A \ B).Nonempty) :
    Piece f (A \ B) := by
  have he : A \ B = A ∩ (level f \ B) := by
    have := ha.sub
    grind
  have he' : level f \ (A \ B) = (level f \ A) ∪ B := by
    have := hb.sub
    grind
  exact ⟨hne,sdiff_subset.trans ha.sub,he.symm ▸ ha.compact.inter hb.rest,
    he'.symm ▸ ha.rest.union hb.compact⟩

def marked (f : ℂ[X]) (A : Set ℂ) := A ∩ {z | f.eval z = 0}

theorem piece_sub_of_marked_sub (hn : f.natDegree ≠ 0) (ha : Piece f A) (hb : Piece f B)
    (h : marked f A ⊆ marked f B) : A ⊆ B := by
  intro z hz
  by_contra hbz
  have hd := piece_sdiff ha hb ⟨z,hz,hbz⟩
  obtain ⟨w,⟨hw,hwb⟩,he⟩ := onto_piece hn hd (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  exact hwb (h ⟨hw,he⟩).1

/-- Only finitely many compact partitions can occur. No limit of separating
    lines, which could meet the conductor, is required. -/
theorem finite_pieces (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    {A | Piece f A}.Finite := by
  have hf : {z | f.eval z = 0}.Finite := finite_setOfPred_isRoot hm.ne_zero
  apply Set.Finite.of_injOn (f := marked f) _ _ hf.powerset
  · intro A _
    exact inter_subset_right
  · intro A ha B hb h
    exact Subset.antisymm (piece_sub_of_marked_sub hn ha hb h.le)
      (piece_sub_of_marked_sub hn hb ha h.ge)

def parts (S : Set ℂ) : Set (Set ℂ × Set ℂ) :=
  {u | u.1.Nonempty ∧ u.2.Nonempty ∧ IsCompact u.1 ∧ IsCompact u.2 ∧
    Disjoint u.1 u.2 ∧ S = u.1 ∪ u.2}

lemma parts_finite (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S) :
    (parts S).Finite := by
  apply ((finite_pieces hm hn).prod (finite_pieces hm hn)).subset
  rintro ⟨A,B⟩ ⟨ha,hb,ca,cb,hd,he⟩
  exact ⟨child hs ha ca cb hd he,child hs hb cb ca hd.symm (he.trans (union_comm _ _))⟩

def alternative (S : Set ℂ) (r : ℝ) : Prop :=
  (∃ z, S ⊆ closedBall z (2*r)) ∨ ∃ u ∈ parts S, cap u.1 + cap u.2 ≤ r

/-- Closedness of the disk alternative on a bounded interval of budgets. -/
lemma disk_budgets_closed (hs : S.Nonempty) (a : ℝ) :
    IsClosed {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} := by
  obtain ⟨w,hw⟩ := hs
  let T := Icc a (a+1) ×ˢ closedBall w (2*(a+1))
  let C := ⋂ z ∈ S, {v : ℝ × ℂ | dist z v.2 ≤ 2*v.1}
  have ht : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : IsClosed C := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have he : {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} = Prod.fst '' (T ∩ C) := by
    ext r
    constructor
    · rintro ⟨hr,c,hd⟩
      have hw' := mem_closedBall.mp (hd hw)
      have hd' : c ∈ closedBall w (2*(a+1)) := by
        rw [mem_closedBall,dist_comm]
        linarith [hr.2]
      exact ⟨⟨r,c⟩,⟨⟨hr,hd'⟩,mem_iInter₂.mpr fun z hz => mem_closedBall.mp (hd hz)⟩,rfl⟩
    · rintro ⟨⟨r,c⟩,⟨⟨hr,_⟩,hc'⟩,rfl⟩
      exact ⟨hr,c,fun z hz => mem_closedBall.mpr (mem_iInter₂.mp hc' z hz)⟩
  rw [he]
  exact ((ht.inter_right hc).image continuous_fst).isClosed

lemma alternative_limit (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S)
    (h : ∀ r > cap S, alternative S r) : alternative S (cap S) := by
  let a := cap S
  let D := {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)}
  let P := ⋃ u ∈ parts S, Ici (cap u.1 + cap u.2)
  have hc : IsClosed (D ∪ P) := (disk_budgets_closed hs.ne a).union
    ((parts_finite hm hn hs).isClosed_biUnion (fun _ _ => isClosed_Ici))
  have ha : a ∈ D ∪ P := by
    apply hc.mem_of_tendsto (show Tendsto id (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (show a < a+1 by linarith)] with r hr
    rcases h r hr.1 with hd | ⟨u,hu,hle⟩
    · exact Or.inl ⟨⟨hr.1.le,hr.2⟩,hd⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨u,hu,hle⟩)
  rcases ha with hd|hp
  · exact Or.inl hd.2
  · obtain ⟨u,hu,hle⟩ := mem_iUnion₂.mp hp
    exact Or.inr ⟨u,hu,hle⟩

/-- This condition involves *whole* polynomial lemniscates only. -/
def BodySplit : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2*r)) ∨
    ∃ u ∈ parts (body q r), Disjoint (closedConvexHull ℝ u.1) (closedConvexHull ℝ u.2) ∧
      cap u.1 + cap u.2 ≤ r

theorem transfer (H : BodySplit) (hm : f.Monic) (hn : f.natDegree ≠ 0) : Split f := by
  intro S hs
  have ht : alternative S (cap S) := by
    apply alternative_limit hm hn hs
    intro r hr
    have hr' := (cap_nonneg hs.compact).trans_lt hr
    obtain ⟨q,hq,hdeg,hsq,hroots⟩ := enclosure hs.ne hs.compact hr
    rcases H q r hq hdeg hr' with ⟨c,hc⟩ | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,sep,hcost⟩
    · exact Or.inl ⟨c,hsq.trans hc⟩
    right
    change body q r = A ∪ B at he
    have hsub : S ⊆ A ∪ B := hsq.trans he.le
    obtain ⟨u,hu,hu'⟩ := side_root hq hdeg hr' ha ca cb hd he
    obtain ⟨v,hv,hv'⟩ := side_root hq hdeg hr' hb cb ca hd.symm (he.trans (union_comm _ _))
    have na := cut_nonempty hsub sep ⟨u,hu',hroots u hu⟩
    have nb := cut_nonempty (hsub.trans (union_comm _ _).le) sep.symm ⟨v,hv',hroots v hv⟩
    refine ⟨⟨S ∩ A,S ∩ B⟩,⟨na,nb,hs.compact.inter ca,hs.compact.inter cb,
      hd.mono inter_subset_right inter_subset_right,?_⟩,?_⟩
    · exact (inter_eq_self_of_subset_left hsub).symm.trans (inter_union_distrib_left _ _ _)
    · exact (add_le_add (cap_mono inter_subset_right ca) (cap_mono inter_subset_right cb)).trans hcost
  rcases ht with h | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,hle⟩
  · exact Or.inl h
  · exact Or.inr ⟨A,B,ha,hb,ca,cb,hd,he,hle⟩

theorem erdos_509_of_body_split (H : BodySplit) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_split fun _ hm hn => transfer H hm hn

end Split509

end
end
/-! ### Upstream module `Proof509/Reduction.lean` -/

section

open _root_.Polynomial _root_.Set Metric
noncomputable section
namespace Split509

/-- Precompose q with z ↦ w*z + o, leaving the level r^n unchanged. -/
def pulled (q : ℂ[X]) (o w : ℂ) := q.comp (C w * X + C o)
def coord (o w z : ℂ) := ((z-o)/w).re
def side (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :=
  body q r ∩ {z | coord o w z ≤ p}

variable {q : ℂ[X]} {r p : ℝ} {o w z : ℂ}

lemma pulled_degree (hw : w ≠ 0) : (pulled q o w).natDegree = q.natDegree := by
  simp [pulled,natDegree_comp,natDegree_add_C,natDegree_C_mul hw]

lemma pulled_body (hw : w ≠ 0) :
    (z-o)/w ∈ body (pulled q o w) r ↔ z ∈ body q r := by
  have he : w*((z-o)/w) + o = z := by field_simp; ring
  simp only [body, mem_ofPred_eq,pulled_degree hw]
  simp [pulled,eval_comp,he]

lemma coord_cont (o w : ℂ) : Continuous (coord o w) := by
  unfold coord
  fun_prop

lemma coord_neg (o w z : ℂ) : coord o (-w) z = -coord o w z := by
  simp [coord,div_neg]

lemma side_compact (hn : q.natDegree ≠ 0) (r : ℝ) (o w : ℂ) (p : ℝ) :
    IsCompact (side q r o w p) :=
  (body_compact hn r).inter_right (isClosed_le (coord_cont o w) continuous_const)

lemma union_sides (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :
    body q r = side q r o w p ∪ side q r o (-w) (-p) := by
  ext u
  simp only [side,mem_union,mem_inter_iff,mem_ofPred_eq,coord_neg,neg_le_neg_iff,
    ← and_or_left,le_total,and_true]

lemma hull_strict {S : Set ℂ} (hc : IsCompact S) (hne : S.Nonempty)
    (h : ∀ u ∈ S, coord o w u < p) :
    ∀ z ∈ closedConvexHull ℝ S, coord o w z < p := by
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn hne (coord_cont o w).continuousOn
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulRight ℝ w⁻¹)
  have he : {v | coord o w v ≤ coord o w u} = {v | L v ≤ L u} := by
    ext v
    simp [coord,div_eq_mul_inv,sub_mul,L]
  have hv : Convex ℝ {v | coord o w v ≤ coord o w u} := by
    rw [he]; exact convex_halfSpace_le L.isLinear _
  have hs : S ⊆ {v | coord o w v ≤ coord o w u} := fun _ h' => hm h'
  intro v hv'
  exact lt_of_le_of_lt (closedConvexHull_min hs hv
    (isClosed_le (coord_cont o w) continuous_const) hv' : coord o w v ≤ coord o w u) (h u hu)

lemma strict_cut (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : w ≠ 0)
    (hs : StarInput (profile (pulled q o w) r) p) (hz : z ∈ body q r) :
    coord o w z ≠ p := by
  intro he
  have he' : xy p ((z-o)/w).im = (z-o)/w := by
    apply Complex.ext
    · rw [xy_re]; exact he.symm
    · rw [xy_im]
  have hd : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw]
  apply gap hd hr hs ((z-o)/w).im
  rw [he',pulled_body hw]
  exact hz

end Split509

end
end
/-! ### Upstream module `Proof509/TrialInfinity.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

lemma radial_slit (z : ℂ) : ‖z‖ ≤ exp (slitGreen z) + 1 := by
  have hh := norm_add_le (z+2) (z-2)
  rw [show z+2+(z-2) = 2*z by ring,norm_mul] at hh
  norm_num at hh
  have hu : cosh (slitGreen z) = major z := cosh_arcosh (major_ge z)
  rw [cosh_eq,major] at hu
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (slit_nonneg z))]

lemma upper_radius (hp : -2 < p) (hp' : p < 2) (x y : ℝ) :
    ‖xy x y‖ ≤ ratio p * exp (U p x y) + 3 := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  rw [U_is_slit hp]
  have h := radial_slit ((xy x y - (midpoint p : ℂ)) / (ratio p : ℂ))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha] at h
  have hu := norm_le_norm_sub_add (xy x y) (midpoint p : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  have hl : ratio p ≤ 1 := by unfold ratio;linarith
  linarith

lemma height_radius (x s : ℝ) :
    exp s - exp (-s) ≤ ‖xy x (height x s)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖xy x (height x s)‖^2 = x^2 + height x s ^ 2 := by
    simpa using xy_dist x (height x s) 0
  rw [he,show exp s - exp (-s) = 2*sinh s by rw [sinh_eq]; ring]
  have ht := le_max_left ((4 * cosh s ^ 2 - x^2) * (tanh s)^2) 0
  rw [← Real.sq_sqrt'] at ht
  unfold height
  refine le_trans ?_ (add_le_add (le_refl _) ht)
  rw [tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc]
  have hc : 0 < cosh s := cosh_pos s
  field_simp
  nlinarith [congrArg (fun q => x^2*q) (cosh_sq s),sq_nonneg x]

lemma b_small (hx : 0 < b x) : exp (b x) ≤ |x| := by
  have ht : 2 < |x| := by
    by_contra! h
    exact hx.ne' ((slit_zero (xy x 0)).mpr (by simp [slit,h]))
  have h : cosh (b x) = major (xy x 0) := cosh_arcosh (major_ge _)
  rw [cosh_eq, major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases lt_abs.mp ht with h'|h'
  · rw [abs_of_pos (by linarith : 0 < x - -2),abs_of_pos (by linarith : 0 < x-2)] at h
    linarith [exp_pos (-b x),le_abs_self x]
  · rw [abs_of_neg (by linarith : x - -2 < 0),abs_of_neg (by linarith : x-2 < 0)] at h
    linarith [exp_pos (-b x),neg_le_abs x]

lemma U_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    {t y : ℝ} (ht : log (4/(1-exp (-d))) ≤ t)
    (ht' : exp t - 1 ≤ ‖xy x y‖) :
    t - log (ratio p) - d ≤ U p x y := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hk : 0 < 1-exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hm := (div_le_iff₀ hk).mp ((log_le_iff_le_exp (by positivity)).mp ht)
  rw [← exp_le_exp,sub_eq_add_neg _ d,exp_add,exp_sub,exp_log ha,
    div_mul_eq_mul_div, div_le_iff₀ ha]
  linarith [upper_radius hp hp' x y]

lemma F_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    (hs : 0 < s) (hk : -log (ratio p) ≤ s)
    (ht : log (4/(1-exp (-d))) ≤ s)
    (hb : b x ≤ s + d) : s - log (ratio p) - 2*d ≤ F p x s := by
  by_cases h : b x ≤ s
  · rw [F,if_pos h]
    have hu := U_lower (x:=x) (y:=height x s) hp hp' hd ht
      ((sub_le_sub_left (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)) _).trans (height_radius x s))
    linarith
  rw [F, if_neg h]
  have hb' : 0 < b x := hs.trans (not_le.mp h)
  have he : exp (b x) - 1 ≤ ‖xy x 0‖ := by
    rw [xy_zero,Complex.norm_real,Real.norm_eq_abs]
    linarith [b_small hb']
  have hu := U_lower hp hp' hd (ht.trans (not_le.mp h).le) he
  split_ifs
  · rw [le_div_iff₀ hb']
    nlinarith [mul_le_mul_of_nonneg_left hu hs.le,
      mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (not_le.mp h).le),
      mul_le_mul_of_nonneg_left hb hs.le,mul_le_mul_of_nonneg_right (not_le.mp h).le hd.le]
  · linarith

lemma to_plane (z : ℂ) : xy z.re z.im = z := by apply Complex.ext <;> simp

lemma scaled_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) :
    Tendsto (fun z : ℂ => green (pulled q o w) r z - log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hin : Tendsto (fun z : ℂ => w*z+o) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _
      ((Tendsto.const_mul_atTop hw' (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add
        (tendsto_const_nhds (x:=-‖o‖)))
    intro z
    rw [← norm_mul,← sub_eq_add_neg]
    linarith [norm_sub_le (w*z+o) o,show ‖w*z+o-o‖ = ‖w*z‖ by simp]
  have hlog : Tendsto (fun z : ℂ => log ‖w+o*z⁻¹‖) (cobounded ℂ) (𝓝 (log r)) := by
    have hu : Tendsto (fun z : ℂ => w+o*z⁻¹) (cobounded ℂ) (𝓝 w) := by
      simpa using ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul o).const_add w
    exact hw ▸ hu.norm.log hw'.ne'
  have hg := ((green_infinity hm hn hr).comp hin).add hlog
  rw [neg_add_cancel] at hg
  apply hg.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_norm_atTop_iff_cobounded.mpr hin).eventually (eventually_gt_atTop 0)] with z hz hz'
  have hne := norm_pos_iff.mp hz
  have hq : green (pulled q o w) r z = green q r (w*z+o) := by
    rw [green,pulled_degree (norm_pos_iff.mp hw'),green]
    simp [pulled,eval_comp]
  have hquot : w+o*z⁻¹ = (w*z+o)/z := by field_simp
  rw [Function.comp_apply,hq,hquot,norm_div,log_div hz'.ne' hz.ne']
  ring

def trialC (q : ℂ[X]) (r p : ℝ) (z : ℂ) := F p z.re (green q r z)

theorem trial_lower_at_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hd : 0 < d) : ∀ᶠ z : ℂ in cobounded ℂ,
      log ‖z‖ - log (ratio p) - d ≤ trialC (pulled q o w) r p z := by
  let e := d/3
  have he : 0 < e := by unfold e; positivity
  have hs := scaled_infinity hm hn hr o hw
  have ht : Tendsto (green (pulled q o w) r) (cobounded ℂ) atTop := by
    simpa using ((tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add hs)
  filter_upwards [hs.eventually (lt_mem_nhds (show -e < (0:ℝ) by linarith)),
    ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop (-log (ratio p))),
    ht.eventually (eventually_ge_atTop (log (4/(1-exp (-e)))))] with z hz h0 hk h
  have hb : b z.re ≤ green (pulled q o w) r z + e := by
    rcases le_or_gt (b z.re) 0 with h'|h'
    · linarith
    have hu := (b_small h').trans (Complex.abs_re_le_norm z)
    have hl := log_le_log (exp_pos _) hu
    rw [log_exp] at hl
    linarith
  unfold trialC
  linarith [F_lower hp hp' he h0 hk h hb,show d=3*e by unfold e; ring]
end Split509

end
end
/-! ### Upstream module `Proof509/Bridge.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

variable {v : ℂ → ℝ} {L : ℝ≥0}
def planeOf (v : ℂ → ℝ) : Field2 := fun x y => v (xy x y)

lemma pairing_grad (hd : DifferentiableAt ℝ v z) :
    dotGrad (planeOf v) (planeOf v) (z.re,z.im) = ‖∇ v z‖ ^2 := by
  have hx : HasDerivAt (fun x => xy x z.im) 1 z.re := by
    simpa [xy] using (hasDerivAt_id' z.re).ofReal_comp.add_const ((z.im:ℂ)*Complex.I)
  have hy : HasDerivAt (fun y => xy z.re y) Complex.I z.im := by
    simpa [xy] using (((hasDerivAt_id' z.im).ofReal_comp.mul_const Complex.I).const_add (z.re:ℂ))
  have hd' : HasFDerivAt v (fderiv ℝ v z) (xy z.re z.im) := by
    rw [to_plane];exact hd.hasFDerivAt
  have hdx : deriv (fun x => planeOf v x z.im) z.re = (fderiv ℝ v z) 1 :=
    (hd'.comp_hasDerivAt (f := fun x => xy x z.im) z.re hx).deriv
  have hdy : deriv (planeOf v z.re) z.im = (fderiv ℝ v z) Complex.I :=
    (hd'.comp_hasDerivAt _ hy).deriv
  unfold dotGrad
  rw [hdx,hdy,← inner_gradient_left,← inner_gradient_left,Complex.sq_norm,Complex.normSq_apply]
  simp [-inner_gradient_left]

lemma ball_pairing (hv : LipschitzWith L v) (R : ℝ) :
    pairing (planeOf v) (planeOf v) R = energyBall v R := by
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,_root_.dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  rw [pairing, energyBall,← integral_indicator hm, ← integral_indicator measurableSet_closedBall]
  change (∫ p : ℝ × ℝ, (disk R).indicator (dotGrad (planeOf v) (planeOf v)) p) = _
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hv.ae_differentiableAt (μ := volume),hs] with z hz hR
  simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
    to_plane,mem_closedBall,_root_.dist_zero_right,pairing_grad hz,lt_iff_le_and_ne,ne_eq,hR,not_false_eq_true,and_true]

end Split509

end
end
/-! ### Upstream module `Proof509/Joukowski.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def scaleOut (p : ℝ) (z : ℂ) : ℂ := (z - (midpoint p : ℂ))/(ratio p : ℂ)
def refC (p : ℝ) (z : ℂ) := slitGreen (scaleOut p z)
def jouk (p : ℝ) (w : ℂ) := (midpoint p : ℂ) + (ratio p : ℂ)*(w+w⁻¹)
def jac (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
def dj (p : ℝ) (w : ℂ) := (ratio p : ℂ) * (1 + -1 / w^2)

lemma jac_det (a : ℂ) : (jac a).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    jac,Complex.sq_norm,Complex.normSq_apply]

lemma jouk_deriv (p : ℝ) (hw : 1 < ‖w‖) : HasFDerivAt (jouk p) (jac (dj p w)) w := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : HasDerivAt (jouk p) (dj p w) w :=
    (((hasDerivAt_id' w).add ((hasDerivAt_id' w).inv hn)).const_mul
      (ratio p : ℂ)).const_add (midpoint p : ℂ)
  exact he.hasFDerivAt.restrictScalars ℝ

lemma scale_jouk (hp : -2 < p) (w : ℂ) : scaleOut p (jouk p w) = w + w⁻¹ := by
  have ha : (ratio p : ℂ) ≠ 0 := by exact_mod_cast (show ratio p ≠ 0 by unfold ratio;linarith)
  rw [scaleOut,jouk,add_sub_cancel_left,mul_div_cancel_left₀ _ ha]

lemma jouk_inj (hp : -2 < p) : InjOn (jouk p) {w : ℂ | 1 < ‖w‖} := by
  intro u hu v hv he
  change 1 < ‖u‖ at hu
  change 1 < ‖v‖ at hv
  have h := congrArg (scaleOut p) he
  rw [scale_jouk hp,scale_jouk hp] at h
  have hu' := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hv' := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hne : u*v ≠ 1 := by
    intro hd
    have hg : 1 < ‖u*v‖ := by rw [norm_mul];exact one_lt_mul_of_lt_of_le hu hv.le
    rw [hd,norm_one] at hg
    exact lt_irrefl _ hg
  have h0 : (u-v)*(u*v-1)=0 := by
    field_simp at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne))

lemma ref_jouk (hp : -2 < p) (hw : 1 < ‖w‖) :
    refC p (jouk p w) = log ‖w‖ := by
  have hw' := norm_pos_iff.mp (zero_lt_one.trans hw)
  rw [refC, scale_jouk hp]
  exact slit_formula hw.le (by rw [add_mul,inv_mul_cancel₀ hw',sq])

lemma ref_diff (hp : -2 < p) (hw : 1 < ‖w‖) :
    DifferentiableAt ℝ (refC p) (jouk p w) := by
  have h : scaleOut p (jouk p w) ∉ slit := by
    intro hm
    have ht : refC p (jouk p w) = 0 := (slit_zero _).mpr hm
    rw [ref_jouk hp hw] at ht
    exact (log_pos hw).ne' ht
  exact ((slit_harmonic h).1.differentiableAt (by norm_num)).comp _ (by unfold scaleOut;fun_prop)

theorem conformal_product (a b : ℂ) :
    (inner ℝ b a)^2 + (inner ℝ b (Complex.I*a))^2 = ‖a‖^2 * ‖b‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma jac_energy {f : ℂ → ℂ} {g : ℂ → ℝ} {a : ℂ}
    (hf : HasFDerivAt f (jac a) w) (hg : DifferentiableAt ℝ g (f w)) :
    |(jac a).det| • (‖∇ g (f w)‖^2) = ‖∇ (g ∘ f) w‖^2 := by
  have h := (hg.hasFDerivAt.comp w hf).fderiv
  have ha (x : ℂ) : inner ℝ (∇ (g ∘ f) w) x = inner ℝ (∇ g (f w)) (x*a) := by
    rw [inner_gradient_left,inner_gradient_left,h];rfl
  have hx := conformal_product 1 (∇ (g ∘ f) w)
  rw [ha,ha,one_mul,mul_one,norm_one,one_pow,one_mul] at hx
  rw [smul_eq_mul,jac_det,abs_of_nonneg (sq_nonneg _),← hx,conformal_product]

theorem jouk_energy (hp : -2 < p) (hw : 1 < ‖w‖) :
    |(jac (dj p w)).det| • (‖∇ (refC p) (jouk p w)‖^2) = (‖w‖^2)⁻¹ := by
  have hw' := zero_lt_one.trans hw
  have h : HasGradientAt (refC p ∘ jouk p) ((‖w‖^2)⁻¹ • w) w := by
    have hg := grad_log_rad (z:=w) 0 (by simpa using hw')
    simp only [sub_zero] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with u hu
    exact ref_jouk hp hu
  rw [jac_energy (jouk_deriv p hw) (ref_diff hp hw),h.gradient,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

def preDisk (p R : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖jouk p w‖ < R}

lemma preDisk_meas (p R : ℝ) : MeasurableSet (preDisk p R) := by
  change MeasurableSet ({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖jouk p w‖ < R})
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_norm
  · exact measurableSet_lt (show Measurable (fun w => ‖jouk p w‖) by unfold jouk; fun_prop)
      measurable_const

lemma im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((MeasurableSet.univ.prod (measurableSet_singleton (0:ℝ))).nullMeasurableSet)
  change volume _ = ((volume:Measure ℝ).prod volume) _ at h
  rw [Measure.prod_prod,measure_singleton,mul_zero] at h
  simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
    mem_prod,mem_univ,true_and,mem_singleton_iff] using h

lemma preDisk_image (hp : -2 < p) (R : ℝ) :
    jouk p '' preDisk p R =ᵐ[volume] ball (0:ℂ) R := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  filter_upwards [im_ne_zero] with z hz
  rw [mem_ball,_root_.dist_zero_right]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw.2
  intro h
  let t := scaleOut p z
  have hn : t ∉ slit := by
    intro ht
    have him : t.im = 0 := ht.1
    simp [t,scaleOut,Complex.div_ofReal_im,ha.ne',hz] at him
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (t+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = t := by
    field_simp
    unfold w
    linear_combination hd/4
  have hj : jouk p w = z := by
    rw [jouk,ht]
    unfold t scaleOut
    rw [mul_div_cancel₀ _ ha', add_sub_cancel]
  exact ⟨w,⟨hw',by rwa [hj]⟩,hj⟩

lemma ref_energy (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = ∫ w in preDisk p R, (‖w‖^2)⁻¹ := by
  have hu : planeOf (refC p) = U p := by ext x y;exact (U_is_slit hp x y).symm
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have h : pairing (U p) (U p) R = ∫ z in jouk p '' preDisk p R, ‖∇ (refC p) z‖^2 := by
    rw [← hu,pairing, setIntegral_congr_set (preDisk_image hp R),
      ← integral_indicator hm, ← integral_indicator measurableSet_ball]
    change (∫ p' : ℝ × ℝ, (disk R).indicator (dotGrad _ _) p') = _
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [preDisk_image hp R] with z hz
    simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
      to_plane,mem_ball,_root_.dist_zero_right]
    split_ifs with h
    · have hmem : z ∈ jouk p '' preDisk p R := by
        exact hz.mpr (show z ∈ ball (0 : ℂ) R by rwa [mem_ball,_root_.dist_zero_right])
      obtain ⟨w,hw,rfl⟩ := hmem
      exact pairing_grad (ref_diff hp hw.1)
    · rfl
  rw [h,integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)

end Split509

end
end
/-! ### Upstream module `Proof509/SlitFlux.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def ann (T : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ ≤ T}
lemma ann_meas (T : ℝ) : MeasurableSet (ann T) :=
  by
    change MeasurableSet ({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖w‖ ≤ T})
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)

lemma ann_ker {T : ℝ} {w : ℂ} (hw : w ∈ ann T) :
    inner ℝ (annField 0 1 T w) (annField 0 1 T w) = (‖w‖^2)⁻¹ := by
  have hn := zero_lt_one.trans hw.1
  unfold annField
  rw [sub_zero,indicator_of_mem (show ‖w‖ ∈ Ioc 1 T from hw),real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

lemma ann_int {T : ℝ} (ht : 1 ≤ T) : IntegrableOn (fun w : ℂ => (‖w‖^2)⁻¹) (ann T) := by
  have h : ann T ⊆ closedBall (0:ℂ) T := by
    intro w hw;rw [mem_closedBall,_root_.dist_zero_right];exact hw.2
  refine ((field_integrable zero_lt_one ht 0 0 T).mono_set h).congr_fun ?_ (ann_meas T)
  exact fun _ hw => ann_ker hw

lemma ann_log {T : ℝ} (ht : 1 ≤ T) :
    (∫ w in ann T, (‖w‖^2)⁻¹) = 2*π*log T := by
  have hpair : ∀ᵐ w : ℂ, (ann T).indicator (fun z => (‖z‖^2)⁻¹) w =
      inner ℝ (∇ (qlog 1 T 0) w) (annField 0 1 T w) := by
    filter_upwards [grad_qlog zero_lt_one ht 0] with w hw
    rw [hw]
    by_cases h : w ∈ ann T
    · rw [indicator_of_mem h,ann_ker h]
    · have h' : ‖w‖ ∉ Ioc 1 T := h
      rw [indicator_of_notMem h]
      simp [annField,indicator_of_notMem h']
  have htop : circleAverage (qlog 1 T 0) 0 T = log T := by
    rw [← circleAverage_const (log T) 0 T]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,_root_.dist_zero_right,abs_of_pos (zero_lt_one.trans_le ht)] at hw
    simp [qlog,clipped, hw,max_eq_right ht]
  have hbot : circleAverage (qlog 1 T 0) 0 1 = 0 := by
    rw [← circleAverage_const (0:ℝ) 0 1]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,_root_.dist_zero_right,abs_one] at hw
    simp [qlog,clipped,hw,min_eq_left (log_nonneg ht)]
  rw [← integral_indicator (ann_meas _),integral_congr_ae hpair,
    radial_identity (lip_qlog zero_lt_one 0 T) 0 zero_lt_one ht,htop,hbot,sub_zero]

lemma outer_radius (hp : -2 < p) (hp' : p < 2) (hw : 1 < ‖w‖) :
    |‖jouk p w‖ - ratio p * ‖w‖| ≤ 3 := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  have he := abs_norm_sub_norm_le (jouk p w) ((ratio p : ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    show jouk p w - (ratio p : ℂ)*w = (midpoint p : ℂ) + (ratio p : ℂ)*w⁻¹ by
      unfold jouk;ring] at he
  refine he.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hw.le) ha.le]

lemma comparison_ann (hp : -2 < p) (hp' : p < 2) {R : ℝ} (hR : 5 ≤ R) :
    2*π*log ((R-4)/ratio p) ≤ pairing (U p) (U p) R ∧
    pairing (U p) (U p) R ≤ 2*π*log ((R+4)/ratio p) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have h₁ : 1 ≤ (R-4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have h₂ : 1 ≤ (R+4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have hsub : ann ((R-4)/ratio p) ⊆ preDisk p R := by
    intro w hw
    refine ⟨hw.1,?_⟩
    linarith [ (le_div_iff₀ ha).mp hw.2, (abs_le.mp (outer_radius hp hp' hw.1)).2]
  have hsup : preDisk p R ⊆ ann ((R+4)/ratio p) := by
    intro w hw
    refine ⟨hw.1,(le_div_iff₀ ha).mpr ?_⟩
    linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]
  rw [ref_energy hp,← ann_log h₁,← ann_log h₂]
  exact ⟨setIntegral_mono_set ((ann_int h₂).mono_set hsup)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsub),
    setIntegral_mono_set (ann_int h₂)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsup)⟩

lemma log_reference (a c : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => 2*π*log ((R+c)/a) - referenceEnergy a R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 1+c/R) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=c)).div_atTop tendsto_id).const_add (1:ℝ)
  have h := (ht.log one_ne_zero).const_mul (2*π)
  rw [log_one,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-c)] with R hR hRc
  rw [show 1+c/R = (R+c)/R by rw [add_div,div_self hR.ne'],
    log_div (by linarith : R+c ≠ 0) hR.ne',log_div (by linarith : R+c ≠ 0) ha.ne',referenceEnergy]
  ring

theorem slit_limit (hp : -2 < p) (hp' : p < 2) :
    Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_reference _ (-4) ha) (log_reference _ 4 ha)
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).1 le_rfl
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).2 le_rfl
end Split509

end
end
/-! ### Upstream module `Proof509/Stretch.lean` -/

section

open _root_.Set _root_.Filter _root_.Topology _root_.MeasureTheory _root_.Real
noncomputable section
namespace Split509

/-- Cut at an interior point a. Shift the two half-lines in opposite
    directions. A negative displacement contracts the chosen interval. -/
def stretch (E : Set ℝ) (a e : ℝ) :=
  ((fun t => t + e) ⁻¹' (E ∩ Iic (a+e))) ∪ ((fun t => t + -e) ⁻¹' (E ∩ Ici (a-e)))

lemma stretch_mem {E : Set ℝ} {a e t : ℝ} :
    t ∈ stretch E a e ↔ (t+e ∈ E ∧ t ≤ a) ∨ (t-e ∈ E ∧ a ≤ t) := by
  simp [stretch,sub_eq_add_neg]

lemma compact_shift {E : Set ℝ} (h : IsCompact E) (e : ℝ) :
    IsCompact ((fun t => t+e) ⁻¹' E) := by
  have he : (fun t => t+e) ⁻¹' E = (fun t => t-e) '' E := by
    ext x
    exact ⟨fun hx => ⟨x+e,hx,add_sub_cancel_right _ _⟩,by
      rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [he]; exact h.image (by fun_prop)

lemma stretch_compact {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    IsCompact (stretch E a e) :=
  (compact_shift (h.inter_right isClosed_Iic) e).union
    (compact_shift (h.inter_right isClosed_Ici) (-e))

lemma stretch_size {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    volume.real (stretch E a e) =
      volume.real (E ∩ Iic (a+e)) + volume.real (E ∩ Ici (a-e)) := by
  let L := (fun t => t + e) ⁻¹' (E ∩ Iic (a+e))
  let R := (fun t => t + -e) ⁻¹' (E ∩ Ici (a-e))
  have hl : IsCompact L := compact_shift (h.inter_right isClosed_Iic) e
  have hr : IsCompact R := compact_shift (h.inter_right isClosed_Ici) (-e)
  have hz : L ∩ R ⊆ {a} := by
    rintro x ⟨⟨_,hx⟩,⟨_,hy⟩⟩
    change x + e ≤ a+e at hx
    change a-e ≤ x + -e at hy
    exact le_antisymm (by linarith : x ≤ a) (by linarith)
  have h0 : volume.real (L ∩ R) = 0 := by
    simp [Measure.real,measure_mono_null hz (measure_singleton a)]
  have he := measureReal_union_add_inter (μ := volume) hr.measurableSet
    hl.measure_ne_top hr.measure_ne_top
  rw [h0,add_zero] at he
  refine he.trans ?_
  simp only [Measure.real,L,R,measure_preimage_add_right]

theorem stretch_length {E : Set ℝ} {a e : ℝ} (h : IsCompact E) (he : 0 ≤ e)
    (hi : Icc (a-e) (a+e) ⊆ E) :
    volume.real (stretch E a e) = volume.real E + 2*e ∧
    volume.real (stretch E a (-e)) = volume.real E - 2*e := by
  have hu : (E ∩ Iic (a+e)) ∪ (E ∩ Ici (a-e)) = E := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ici,← and_or_left]
    exact and_iff_left_of_imp (fun _ => by by_cases h' : x ≤ a+e <;> [left;right] <;> linarith)
  have ht : E ∩ Iic (a+e) ∩ (E ∩ Ici (a-e)) = Icc (a-e) (a+e) :=
    Set.ext fun x => ⟨fun hx => ⟨hx.2.2,hx.1.2⟩,fun hx => ⟨⟨hi hx,hx.2⟩,⟨hi hx,hx.1⟩⟩⟩
  have h₁ := measureReal_union_add_inter (μ := volume)
    (h.inter_right (isClosed_Ici (a := a-e))).measurableSet
    (h.inter_right (isClosed_Iic (a := a+e))).measure_ne_top (h.inter_right isClosed_Ici).measure_ne_top
  rw [hu,ht,volume_real_Icc_of_le (by linarith)] at h₁
  have h₂ (u : ℝ) : volume.real (E ∩ Iic u) + volume.real (E ∩ Ici u) = volume.real E := by
    simpa [stretch,Iic_union_Ici,← inter_union_distrib_left] using (stretch_size h u 0).symm
  rw [stretch_size h,stretch_size h,sub_neg_eq_add,← sub_eq_add_neg]
  constructor <;> linarith [h₂ (a+e),h₂ (a-e)]

lemma stretch_indicator {E : Set ℝ} {a e : ℝ} (t : ℝ) (f : ℝ → ℝ)
    (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) :
    (stretch E a e).indicator f t + (stretch E a (-e)).indicator f t =
      ((fun u => u + e) ⁻¹' E).indicator f t + ((fun u => u + -e) ⁻¹' E).indicator f t := by
  classical
  have ha := hi (left_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  have hb := hi (right_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  rcases lt_trichotomy t a with h|rfl|h
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg]
  · simp [indicator,stretch_mem,ha,hb,← sub_eq_add_neg]
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg,add_comm]

lemma stretch_Icc {y e : ℝ} (h : |e| ≤ y) :
    stretch (Icc (-y) y) 0 e = Icc (-(y+e)) (y+e) := by
  rw [abs_le] at h
  ext t
  simp only [stretch_mem,mem_Icc]
  constructor
  · rintro (⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩) <;> constructor <;> linarith
  · rintro ⟨_,_⟩
    rcases le_total t 0 with ht|ht
    · left; exact ⟨⟨by linarith,by linarith⟩,ht⟩
    · right; exact ⟨⟨by linarith,by linarith⟩,ht⟩

end Split509

end
end
/-! ### Upstream module `Proof509/Rearrangement.lean` -/

section

open _root_.Set _root_.Filter _root_.Topology _root_.MeasureTheory _root_.Real _root_.Polynomial
noncomputable section
namespace Split509

def masked (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (v t : ℝ) :=
  g x t - G x t + I.indicator (fun _ => G x t) v - E.indicator (fun _ => g x t) v
def signedLine (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (t : ℝ) :=
  masked g x E I t t
def moved (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (e t : ℝ) :=
  masked g x E I t (t+e)

variable {q : ℂ[X]} {r x y e a : ℝ} {E I : Set ℝ} {g : ℝ → ℝ → ℝ}

lemma signed_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) :
    Integrable (signedLine g x E I) ∧ (∫ t, signedLine g x E I t) =
      W g x + (∫ t in I, G x t) - ∫ t in E, g x t := by
  have he := (hc.continuousOn.integrableOn_compact hE (μ := volume)).integrable_indicator
    hE.measurableSet
  have hi := ((G_cont x).continuousOn.integrableOn_compact hI (μ := volume)).integrable_indicator
    hI.measurableSet
  have eq : signedLine g x E I = fun t =>
      g x t - G x t + I.indicator (G x) t - E.indicator (g x) t := by
    funext t
    simp [signedLine,masked,indicator]
  rw [eq]
  refine ⟨(h.add hi).sub he,?_⟩
  erw [integral_sub (h.add hi) he,integral_add h hi,
    integral_indicator hI.measurableSet,integral_indicator hE.measurableSet,W]

lemma moved_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) (e : ℝ) :
    Integrable (moved g x E I e) ∧ (∫ t, moved g x E I e t) =
      ∫ t, signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I) t := by
  let f := signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I)
  have he : moved g x E I e = fun t => f (t+e) := by
    funext t
    have hr (S : Set ℝ) : t+e ∈ (fun u => u + -e) ⁻¹' S ↔ t ∈ S := by
      rw [mem_preimage]; simp
    have hid (S : Set ℝ) (u : ℝ) : S.indicator (fun _ => u) t =
        ((fun v => v + -e) ⁻¹' S).indicator (fun _ => u) (t+e) := by
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem ((hr S).mpr ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (mt (hr S).mp ht)]
    unfold f moved signedLine masked
    rw [hid I,hid E]
  rw [he]
  exact ⟨(signed_integral hc h (compact_shift hE _) (compact_shift hI _)).1.comp_add_right e,
    integral_add_right_eq_self f e⟩

lemma stretch_sum (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved g x E (Icc (-y) y) e t + moved g x E (Icc (-y) y) (-e) t) =
      (∫ t, signedLine g x (stretch E a e) (Icc (-(y+e)) (y+e)) t) +
      (∫ t, signedLine g x (stretch E a (-e)) (Icc (-(y-e)) (y-e)) t) := by
  let I := Icc (-y) y
  have hI : IsCompact I := isCompact_Icc
  have h₁ := moved_integral hc h hE hI e
  have h₂ := moved_integral hc h hE hI (-e)
  have h₃ (u : ℝ) := (signed_integral hc h (compact_shift hE u) (compact_shift hI u)).1
  have h₄ (u : ℝ) := (signed_integral hc h (stretch_compact hE a u) (stretch_compact hI 0 u)).1
  have hy : |e| ≤ y := by rwa [abs_of_nonneg he]
  rw [integral_add h₁.1 h₂.1,h₁.2,h₂.2,neg_neg,← integral_add (h₃ (-e)) (h₃ e),
    ← stretch_Icc hy, sub_eq_add_neg y e, ← stretch_Icc (show |-e| ≤ y by rwa [abs_neg]),
    ← integral_add (h₄ e) (h₄ (-e))]
  apply integral_congr_ae
  filter_upwards with t
  have hb : Icc (0-e) (0+e) ⊆ I := Icc_subset_Icc (by linarith) (by linarith)
  have hu := stretch_indicator t (fun _ => g x t) hi he
  have hv := stretch_indicator t (fun _ => G x t) hb he
  unfold signedLine masked
  unfold I at *
  linarith only [hu,hv]

theorem angle_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : Integrable (fun t => profile q r x t - G x t))
    (hE : IsCompact E) (hlen : volume.real E = 2*y) (hi : Icc (a-e) (a+e) ⊆ E)
    (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved (profile q r) x E (Icc (-y) y) e t +
      moved (profile q r) x E (Icc (-y) y) (-e) t) ≤
      Wstar (profile q r) x (y+e) + Wstar (profile q r) x (y-e) := by
  have hc := prof_cont hr q x
  have hl := stretch_length hE he hi
  rw [stretch_sum hc h hE hi he hey,
    (signed_integral hc h (stretch_compact hE a e) isCompact_Icc).2,
    (signed_integral hc h (stretch_compact hE a (-e)) isCompact_Icc).2]
  exact add_le_add (star_trial hn hr (stretch_compact hE a e) (by linarith [hl.1]) x)
    (star_trial hn hr (stretch_compact hE a (-e)) (by linarith [hl.2]) x)

end Split509

end
end
/-! ### Upstream module `Proof509/Sections.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def sample (q : ℂ[X]) (x y : ℝ) := ‖q.eval (xy x y)‖
def baseProfile (q : ℂ[X]) (r R : ℝ) :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) R) - log (r ^ q.natDegree))

lemma sample_cont (q : ℂ[X]) (x : ℝ) : Continuous (sample q x) :=
  (q.continuous.comp (xy_cont x)).norm

lemma sample_compact (hn : q.natDegree ≠ 0) (x H : ℝ) :
    IsCompact {t | sample q x t ≤ H} := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hc := (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) H)
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (sample_cont q x) continuous_const,?_⟩
  apply (isCompact_Icc (a := -B) (b := B)).isBounded.subset
  intro t ht
  have he : ‖xy x t‖ ≤ B := hB _ (by rw [mem_preimage,mem_closedBall,_root_.dist_zero_right];exact ht)
  simpa [abs_le] using (Complex.abs_im_le_norm _).trans he

lemma sample_finite (hn : q.natDegree ≠ 0) (x H : ℝ) :
    {t | sample q x t = H}.Finite := by
  let f := pulled q (x:ℂ) Complex.I
  let g := f.map (starRingEnd ℂ)
  have hf : f.natDegree ≠ 0 := by rwa [show f.natDegree = q.natDegree from pulled_degree Complex.I_ne_zero]
  have hg : g.natDegree = f.natDegree := natDegree_map _
  have hfn : f ≠ 0 := by intro h;rw [h,natDegree_zero] at hf;exact hf rfl
  have hgn : g ≠ 0 := by intro h;rw [h,natDegree_zero] at hg;exact hf hg.symm
  have hne : f*g - C ((H:ℂ)^2) ≠ 0 := by
    intro h
    have hu := congrArg natDegree h
    rw [natDegree_sub_C,natDegree_mul hfn hgn,hg,natDegree_zero] at hu
    omega
  apply ((finite_setOfPred_isRoot hne).preimage Complex.ofReal_injective.injOn).subset
  intro t ht
  have he : g.eval (t:ℂ) = (starRingEnd ℂ) (f.eval (t:ℂ)) := by
    simpa [g] using (eval_map_apply (p:=f) (starRingEnd ℂ) (t:ℂ))
  have hs : f.eval (t:ℂ) = q.eval (xy x t) := by
    simp only [f,pulled,eval_comp,eval_add,eval_mul,eval_C,eval_X,xy];congr 1;ring
  change sample q x t = H at ht
  change (f*g - C ((H:ℂ)^2)).eval (t:ℂ) = 0
  rw [eval_sub,eval_mul,eval_C,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    hs,← show ‖q.eval (xy x t)‖ = H from ht,Complex.ofReal_pow,sub_self]

lemma sample_length (hn : q.natDegree ≠ 0) (x : ℝ) :
    Continuous (fun H => volume.real {t | sample q x t ≤ H}) := by
  let E := fun H => {t | sample q x t ≤ H}
  let f := fun H => (E H).indicator (fun _ => (1:ℝ))
  have hi (H : ℝ) : Integrable (f H) := (integrableOn_const
    (sample_compact hn x H).measure_ne_top).integrable_indicator (sample_compact hn x H).measurableSet
  have he : (fun H => volume.real {t | sample q x t ≤ H}) = (fun H => ∫ t, f H t) := by
    funext H
    unfold f E
    rw [integral_indicator (sample_compact hn x H).measurableSet,
      setIntegral_const,smul_eq_mul,mul_one]
  rw [he,continuous_iff_continuousAt]
  intro H
  refine continuousAt_of_dominated (Eventually.of_forall fun h => (hi h).aestronglyMeasurable) ?_
    (hi (H+1)) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one H)] with h hh
    filter_upwards with t
    change h < H+1 at hh
    simp only [f,indicator,E,mem_ofPred_eq]
    split_ifs <;> norm_num
    all_goals linarith
  · have hm : ∀ᵐ t : ℝ, sample q x t ≠ H := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hn x H).measure_zero volume
    filter_upwards [hm] with t ht
    rcases ht.lt_or_gt with h|h
    · refine (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with T hT
      exact indicator_of_mem (show t ∈ E T from (show sample q x t < T from hT).le) _
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with T hT
      exact indicator_of_notMem (show t ∉ E T from not_le.mpr hT) _

theorem sample_threshold (hn : q.natDegree ≠ 0) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    ∃ T ∈ Icc (-1) H, volume.real {t | sample q x t ≤ T} = 2*y := by
  have hn' : 0 ≤ H := (norm_nonneg _).trans (h 0 ⟨neg_nonpos.mpr hy,hy⟩)
  have he : {t | sample q x t ≤ -1} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun _ ht => (not_lt.mpr (norm_nonneg _))
      (lt_of_le_of_lt ht (show (-1:ℝ) < 0 by norm_num)))
  have hb : 2*y ∈ Icc (volume.real {t | sample q x t ≤ -1}) (volume.real {t | sample q x t ≤ H}) := by
    have hu := measureReal_mono (μ:=volume) (show Icc (-y) y ⊆ {t | sample q x t ≤ H} from fun _ ht => h _ ht)
      (sample_compact hn x H).measure_ne_top
    rw [volume_real_Icc_of_le (by linarith)] at hu
    rw [he,measureReal_empty]
    exact ⟨by linarith, by linarith⟩
  exact intermediate_value_Icc (show (-1:ℝ) ≤ H by linarith) (sample_length hn x).continuousOn hb

lemma threshold_interval (hn : q.natDegree ≠ 0) (hy : 0 < y)
    {T : ℝ} (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    ∃ a : ℝ, ∃ d : ℝ, 0 < d ∧ Icc (a-d) (a+d) ⊆ {t | sample q x t ≤ T} := by
  have hc : ∃ t, sample q x t < T := by
    by_contra! h
    have hsub : {t | sample q x t ≤ T} ⊆ {t | sample q x t = T} :=
      fun t ht => le_antisymm ht (h t)
    have hz := (sample_finite hn x T).subset hsub |>.measure_zero volume
    rw [Measure.real,hz,ENNReal.toReal_zero] at he
    linarith
  obtain ⟨a,ha⟩ := hc
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    ((sample_cont q x).continuousAt.preimage_mem_nhds (gt_mem_nhds ha))
  refine ⟨a,d/2, by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ ball a d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  exact (show sample q x t < T from h ht').le
end Split509

end
end
/-! ### Upstream module `Proof509/StarOptimal.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def payoff (g : Field2) (x y u : ℝ) :=
  2*y*u - ∫ t, max (u-g x t) 0

def starCost (g : Field2) (x y : ℝ) := W g x + ∫ t in Icc (-y) y, G x t

lemma profile_mono (q : ℂ[X]) (hr : 0 < r) : Monotone (baseProfile q r) := by
  intro u v huv
  unfold baseProfile
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity)
  exact log_le_log ((pow_pos hr q.natDegree).trans_le (le_max_left _ _)) (max_le_max le_rfl huv)

lemma profile_minint (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    Integrable (fun t => max (u - profile q r x t) 0) := by
  have hc : Continuous (fun t => max (u - profile q r x t) 0) :=
    (continuous_const.sub (prof_cont hr q x)).max continuous_const
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (compact_low hn hr x u) ?_)
  intro t ht
  change profile q r x t ≤ u
  by_contra! h
  exact ht (max_eq_right (sub_nonpos.mpr h.le))

lemma payoff_le (hn : q.natDegree ≠ 0) (hr : 0 < r) {E : Set ℝ}
    (hm : MeasurableSet E) (hb : IsBounded E) (hlen : volume.real E = 2*y) (x u : ℝ) :
    payoff (profile q r) x y u ≤ ∫ t in E, profile q r x t := by
  have hi := ((prof_cont hr q x).continuousOn.integrableOn_compact
    (μ:=volume) hb.isCompact_closure).mono_set subset_closure
  have hc : IntegrableOn (fun _ => u) E := integrableOn_const hb.measure_lt_top.ne
  have ht := profile_minint hn hr x u
  have h := (setIntegral_mono_on (hc.sub hi) ht.integrableOn hm
    (fun t _ => le_max_left (u-profile q r x t) 0)).trans
      (setIntegral_le_integral ht (Eventually.of_forall fun _ => le_max_right _ _))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hi,setIntegral_const,hlen,smul_eq_mul] at h
  unfold payoff
  linarith

lemma payoff_eq (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    payoff (profile q r) x y (baseProfile q r T) =
      ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  let E := {t | sample q x t ≤ T}
  let u := baseProfile q r T
  have hc : IsCompact E := sample_compact hn x T
  have h : (∫ t, max (u-profile q r x t) 0) = ∫ t in E, u - profile q r x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=E) ?_).symm.trans ?_
    · intro t ht
      exact max_eq_right (sub_nonpos.mpr
        (profile_mono q hr (le_of_not_ge (show ¬ sample q x t ≤ T from ht))))
    · exact setIntegral_congr_fun hc.measurableSet
        (fun _ ht => max_eq_left (sub_nonneg.mpr (profile_mono q hr ht)))
  unfold payoff
  have hi : IntegrableOn (fun _ => u) E volume := integrableOn_const hc.measure_ne_top
  have hi' : IntegrableOn (profile q r x) E volume := (prof_cont hr q x).continuousOn.integrableOn_compact hc
  change volume.real E = _ at he
  rw [h,integral_sub hi hi',setIntegral_const,he,smul_eq_mul]
  unfold u E
  ring

lemma star_by_threshold (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    Wstar (profile q r) x y =
      starCost (profile q r) x y - ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  refine le_antisymm (csSup_le ?_ ?_) (star_trial hn hr (sample_compact hn x T) he x)
  · exact ⟨_,_,(sample_compact hn x T).measurableSet,(sample_compact hn x T).isBounded,he,rfl⟩
  · rintro _ ⟨E,hm,hb,hl,rfl⟩
    exact sub_le_sub le_rfl ((payoff_eq hn hr he).symm.le.trans (payoff_le hn hr hm hb hl x _))

lemma star_optimal (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) (hy : 0 < y) :
    ∃ (E : Set ℝ) (a d : ℝ), IsCompact E ∧ volume.real E = 2*y ∧
      0 < d ∧ Icc (a-d) (a+d) ⊆ E ∧
      Wstar (profile q r) x y = starCost (profile q r) x y - ∫ t in E, profile q r x t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy.le,hy.le⟩)
    (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) hn hy.le (H:=sample q x t) (fun _ h => ht h)
  obtain ⟨a,d,hd,hi⟩ := threshold_interval hn hy he
  exact ⟨_,a,d,sample_compact hn x T,he,hd,hi,star_by_threshold hn hr he⟩
end Split509

end
end
/-! ### Upstream module `Proof509/StarEnvelope.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

structure VerticalGrowth (g : Field2) : Prop where
  cont : Continuous (Function.uncurry g)
  nonneg : ∀ x t, 0 ≤ g x t
  large : ∀ H : ℝ, ∃ B : ℝ, ∀ x t, g x t ≤ H → |t| ≤ B

lemma G_growth : VerticalGrowth G where
  cont := by
    exact slit_continuous.comp (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := G_nonneg
  large := by
    intro H
    refine ⟨exp H + 1, ?_⟩
    intro x t ht
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy x t))
    rw [xy_im] at hu
    exact hu.trans (add_le_add_left (exp_le_exp.mpr ht) _)

lemma profile_growth (hn : q.natDegree ≠ 0) (hr : 0 < r) : VerticalGrowth (profile q r) where
  cont := (green_continuous q hr).comp
    (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := prof_nn hn hr
  large := by
    intro H
    have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
    have hc := (q.isProperMap_eval hd).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) (exp (H*q.natDegree+log (r^q.natDegree))))
    obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
    refine ⟨B,?_⟩
    intro x t ht
    have hh : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [profile,green,inv_mul_eq_div,div_le_iff₀ hh,sub_le_iff_le_add] at ht
    have hz := (log_le_iff_le_exp
      ((pow_pos hr q.natDegree).trans_le (le_max_left _ _))).mp ht
    have h : ‖xy x t‖ ≤ B := hB _ (by
      rw [mem_preimage,mem_closedBall,_root_.dist_zero_right];exact (le_max_right _ _).trans hz)
    simpa using (Complex.abs_im_le_norm _).trans h

variable {g : Field2}

lemma payoff_cont (hg : VerticalGrowth g) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => payoff g p.1.1 p.1.2 p.2) := by
  let v := fun (p : (ℝ × ℝ) × ℝ) t => max (p.2 - g p.1.1 t) 0
  have hc : Continuous (fun p => ∫ t, v p t) := by
    rw [continuous_iff_continuousAt]
    intro p
    let H := |p.2| + 1
    have hp : p.2 < H := by unfold H;linarith [le_abs_self p.2]
    have hH : 0 < H := by unfold H;positivity
    obtain ⟨B,hB⟩ := hg.large H
    have hInt : IntegrableOn (fun _ => H) (Icc (-B) B) volume :=
      integrableOn_const (measure_Icc_lt_top.ne)
    apply continuousAt_of_dominated (bound_integrable := hInt.integrable_indicator measurableSet_Icc)
    · filter_upwards with p'
      have h : Continuous (v p') :=
        (continuous_const.sub (hg.cont.comp (continuous_const.prodMk continuous_id))).max continuous_const
      exact h.aestronglyMeasurable
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with p' hp'
      filter_upwards with t
      change p'.2 < H at hp'
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ v p' t)]
      by_cases h : t ∈ Icc (-B) B
      · rw [indicator_of_mem h];exact max_le (by linarith [hg.nonneg p'.1.1 t]) hH.le
      rw [indicator_of_notMem h]
      have ht : H < g p'.1.1 t := lt_of_not_ge (fun hh => h (abs_le.mp (hB _ _ hh)))
      exact max_le (by linarith) le_rfl
    · filter_upwards with t
      have h : Continuous (fun p : (ℝ × ℝ) × ℝ => v p t) :=
        (continuous_snd.sub (hg.cont.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_const))).max continuous_const
      exact h.continuousAt
  exact (show Continuous (fun p : (ℝ × ℝ) × ℝ => 2*p.1.2*p.2) by fun_prop).sub hc

lemma integral_G_payoff (x : ℝ) (hy : 0 ≤ y) :
    (∫ t in Icc (-y) y, G x t) = payoff G x y (G x y) := by
  let I := Icc (-y) y
  have hc : IntegrableOn (fun _ => G x y) I volume := integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn (G x) I volume := (G_cont x).continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ t, max (G x y - G x t) 0) = ∫ t in I, G x y - G x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=I) ?_).symm.trans ?_
    · intro t ht
      have hh : y < |t| := lt_of_not_ge (fun he => ht (abs_le.mp he))
      exact max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy]; exact hh.le) x))
    · exact setIntegral_congr_fun measurableSet_Icc (fun t ht =>
        max_eq_left (sub_nonneg.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact abs_le.mpr ht) x)))
  have he : volume.real I = 2*y := by
    unfold I
    rw [volume_real_Icc_of_le (by linarith)]
    ring
  rw [payoff,h,integral_sub hc hi,setIntegral_const,he,smul_eq_mul]
  unfold I
  ring

lemma star_envelope (hn : q.natDegree ≠ 0) (hr : 0 < r) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    Wstar (profile q r) x y =
      W (profile q r) x + payoff G x y (G x y) -
      sSup (payoff (profile q r) x y '' Icc 0 (baseProfile q r H)) := by
  obtain ⟨T,ht,he⟩ := sample_threshold hn hy h
  have h₀ : 0 ≤ baseProfile q r T :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log (by positivity) (le_max_left _ _)))
  have h₁ := profile_mono q hr ht.2
  have hx : IsGreatest (payoff (profile q r) x y '' Icc 0 (baseProfile q r H))
      (payoff (profile q r) x y (baseProfile q r T)) := by
    refine ⟨⟨baseProfile q r T,⟨h₀,h₁⟩,rfl⟩,?_⟩
    rintro a ⟨u,_,rfl⟩
    rw [payoff_eq hn hr he]
    exact payoff_le hn hr (sample_compact hn x T).measurableSet (sample_compact hn x T).isBounded he x u
  rw [star_by_threshold hn hr he,starCost,hx.csSup_eq,payoff_eq hn hr he,integral_G_payoff _ hy]

lemma star_cont (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : Continuous (W (profile q r)))
    (a R : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2)
      (Icc (-R,0) (R,R)) := by
  let g := profile q r
  let f := fun z : ℝ × ℝ => (a+z.1,z.2)
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-R,-R)) (b:=(R,R))).exists_bound_of_continuousOn
    (f:=fun z : ℝ × ℝ => q.eval (xy (a+z.1) z.2)) (q.continuous.comp (by unfold xy;fun_prop)).continuousOn
  have hg := payoff_cont (profile_growth hn hr)
  have hs : Continuous (fun z : ℝ × ℝ => sSup (payoff g z.1 z.2 '' Icc 0 (baseProfile q r H))) :=
    isCompact_Icc.continuous_sSup (f:=fun (z : ℝ × ℝ) u => payoff g z.1 z.2 u) hg
  have hG := (payoff_cont G_growth).comp (continuous_id.prodMk G_growth.cont)
  apply ContinuousOn.congr (((hw.comp (continuous_fst.comp hf)).add
    (hG.comp hf)).sub (hs.comp hf)).continuousOn
  intro z hz
  have hsub : Icc (-z.2) z.2 ⊆ Icc (-R) R :=
    Icc_subset_Icc (neg_le_neg hz.2.2) hz.2.2
  exact star_envelope hn hr hz.1.2 (H:=H) (fun t ht =>
    hH (z.1,t) ⟨⟨hz.1.1,(hsub ht).1⟩,hz.2.1,(hsub ht).2⟩)
end Split509

end
end
/-! ### Upstream module `Proof509/Centered.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def centroid (q : ℂ[X]) : ℂ := q.roots.sum / q.natDegree

structure Balanced (q : ℂ[X]) (r : ℝ) : Prop where
  degree : q.natDegree ≠ 0
  radius : 0 < r
  leading : ‖q.leadingCoeff‖ = r ^ q.natDegree
  vanishing : q.nextCoeff = 0

lemma pulled_balanced (hm : q.Monic) (hn : q.natDegree ≠ 0) {w : ℂ}
    (hw : w ≠ 0) : Balanced (pulled q (centroid q) w) ‖w‖ where
  degree := by rwa [pulled_degree hw]
  radius := norm_pos_iff.mpr hw
  leading := by
    have h : (C w * X + C (centroid q)).natDegree ≠ 0 := by
      simp [natDegree_add_C,natDegree_C_mul hw]
    rw [pulled_degree hw,pulled,leadingCoeff_comp h,
      leadingCoeff_add_of_degree_lt' (degree_C_lt_degree_C_mul_X hw),leadingCoeff_C_mul_X,
      hm.leadingCoeff,one_mul,norm_pow]
  vanishing := by
    rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
    suffices (pulled q (centroid q) w).roots.sum = 0 by rw [this,mul_zero]
    rw [pulled,roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr hw),
      Multiset.sum_map_mul_left,Multiset.sum_map_sub,Multiset.map_id']
    have h : (q.roots.map (fun _ => centroid q)).sum = q.roots.sum := by
      change (q.roots.map (Function.const ℂ (centroid q))).sum = _
      rw [Multiset.map_const,Multiset.sum_replicate,← (IsAlgClosed.splits q).natDegree_eq_card_roots,
        nsmul_eq_mul,centroid,mul_div_cancel₀ _ (by exact_mod_cast hn : (q.natDegree : ℂ) ≠ 0)]
    rw [h,sub_self,mul_zero]

lemma Balanced.order (h : Balanced q r) : (q.eraseLead * X^2).degree ≤ (X^q.natDegree : ℂ[X]).degree := by
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero h.vanishing
  by_cases hn : 2 ≤ q.natDegree
  · rw [degree_X_pow]
    apply degree_le_of_natDegree_le
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)
  have he : q.natDegree = 1 := by have := h.degree;omega
  have hf := h.vanishing
  simp [nextCoeff,he] at hf
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (show q.eraseLead.natDegree = 0 by omega)
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) hc
  simp [eraseLead_coeff,he,hf] at h0
  rw [← hc,h0]
  simp

lemma relative_log {a b C t : ℝ} (hb : 0 < b) (hC : 0 < C) (ht : 2*C ≤ t^2)
    (h : |a-b| *t^2 ≤ C*b) :
    |log a - log b| *t^2 ≤ 2*C := by
  have he : |a-b| ≤ b/2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t^2)
    nlinarith
  have ha : b/2 ≤ a := by linarith [(abs_le.mp he).1]
  have ha' : 0 < a := by linarith
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb hba))]
    refine (mul_le_mul_of_nonneg_right (log_tangent ha' hb) (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ha' hab)),neg_sub]
    refine (mul_le_mul_of_nonneg_right (log_tangent hb ha') (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ha']
    rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at h
    nlinarith

lemma Balanced.green_decay (h : Balanced q r) :
    ∃ B > 0, ∀ᶠ z : ℂ in cobounded ℂ, |green q r z - log ‖z‖| *‖z‖^2 ≤ B := by
  obtain ⟨C,hC,hb⟩ := (Polynomial.isBigO_cobounded_of_degree_le h.order).exists_pos
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.degree
  have hr := h.radius
  let D := C/(r^q.natDegree)
  have hD : 0 < D := by unfold D;positivity
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  refine ⟨(q.natDegree : ℝ)⁻¹*(2*D),by positivity,?_⟩
  filter_upwards [hb.bound,ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*D+1))] with z hz hv h0 hD0
  have hD' : 2*D ≤ ‖z‖^2 := by nlinarith
  have he : |‖q.eval z‖ - r^q.natDegree*‖z‖^q.natDegree| * ‖z‖^2 ≤
      D * (r^q.natDegree*‖z‖^q.natDegree) := by
    rw [← h.leading,← norm_pow,← norm_mul]
    refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
    have he := congrArg (eval z) (eraseLead_add_C_mul_X_pow q)
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
    rw [sub_eq_iff_eq_add.mpr he.symm]
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow] at hz
    rw [norm_mul,h.leading,norm_pow,← mul_assoc,show D * r^q.natDegree = C from
      div_mul_cancel₀ _ (by positivity)]
    exact hz
  have hem := relative_log (by positivity) hD hD' he
  rw [log_mul (by positivity) (by positivity),log_pow ‖z‖] at hem
  rw [green,max_eq_right hv,
    show (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - log (r^q.natDegree)) - log ‖z‖ =
      (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - (log (r^q.natDegree) + (q.natDegree : ℝ)*log ‖z‖))
      by field_simp;ring,
    abs_mul,abs_of_pos (inv_pos.mpr hd),mul_assoc]
  exact mul_le_mul_of_nonneg_left hem (inv_pos.mpr hd).le

lemma slit_decay (z : ℂ) (hz : 3 ≤ ‖z‖) : |slitGreen z - log ‖z‖| * ‖z‖^2 ≤ 4 := by
  have hn : z ∉ slit := by
    intro hs
    have := radial_slit z
    rw [(slit_zero _).mpr hs,exp_zero] at this
    linarith
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (z+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = z := by field_simp; unfold w; linear_combination hd/4
  have hv : z * w = w^2 + 1 := by rw [← ht,add_mul,inv_mul_cancel₀ hw0,sq]
  rw [slit_formula hw'.le hv,show (4:ℝ) = 2*2 by norm_num]
  apply relative_log (by linarith) (by norm_num) (by nlinarith)
  refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
  have hdw : ‖z‖ ≤ ‖w‖ + 1 := by
    rw [← ht]
    exact (norm_add_le _ _).trans (add_le_add_right
      (by rw [norm_inv];exact inv_le_one_of_one_le₀ hw'.le) _)
  rw [show w-z = -w⁻¹ by rw [←ht];ring,norm_neg,norm_inv,inv_mul_eq_div,
    div_le_iff₀ (by linarith : 0 < ‖w‖)]
  nlinarith

theorem Balanced.decay (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, |profile q r x t - G x t| ≤ B/(1+x^2+t^2) := by
  obtain ⟨C,hC,hh⟩ := h.green_decay
  have hb : IsBounded {z : ℂ | ¬ |green q r z - log ‖z‖| * ‖z‖^2 ≤ C} := by
    rw [isBounded_def]
    exact hh.mono fun _ hz => not_not.mpr hz
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  let f := fun z => (green q r z - slitGreen z)*(1+‖z‖^2)
  have hc : Continuous f := ((green_continuous q h.radius).sub slit_continuous).mul
    (continuous_const.add (continuous_norm.pow 2))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) (max R 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D (2*(C+4)),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro x t
  let z := xy x t
  have he : ‖z‖^2 = x^2+t^2 := by simpa [z] using xy_dist x t 0
  rw [le_div_iff₀ (by positivity),add_assoc,← he]
  change |green q r z - slitGreen z| * (1+‖z‖^2) ≤ _
  rcases le_or_gt ‖z‖ (max R 3) with hz|hz
  · have hb := hD z (by rwa [mem_closedBall,_root_.dist_zero_right])
    unfold f at hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+‖z‖^2)] at hb
    exact hb.trans (le_max_left _ _)
  have hz1 := (le_max_left R 3).trans_lt hz
  have hz3 := (le_max_right R 3).trans_lt hz
  have h1 : |green q r z - log ‖z‖| * ‖z‖^2 ≤ C :=
    Classical.byContradiction fun hc => (not_le.mpr hz1) (hR z hc)
  have h2 := slit_decay z hz3.le
  have h3 := abs_sub_le (green q r z) (log ‖z‖) (slitGreen z)
  rw [abs_sub_comm (log ‖z‖)] at h3
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ (|green q r z - log ‖z‖| + |slitGreen z - log ‖z‖|) * (2*‖z‖^2) :=
      mul_le_mul h3 (by nlinarith) (by positivity) (by positivity)
    _ ≤ _ := by linarith

end Split509

end
end
/-! ### Upstream module `Proof509/StarTail.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

lemma Balanced.base (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, ‖profile q r x t - G x t‖ ≤ B*(1+t^2)⁻¹ := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine ⟨B,hB,?_⟩
  intro x t
  rw [Real.norm_eq_abs,←div_eq_mul_inv]
  exact (hh x t).trans (div_le_div_of_nonneg_left hB.le (by positivity) (by nlinarith))

lemma Balanced.integrable (h : Balanced q r) (x : ℝ) :
    Integrable (fun t => profile q r x t - G x t) := by
  obtain ⟨B,_,hh⟩ := h.base
  exact (integrable_inv_one_add_sq.const_mul B).mono'
    ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable (Eventually.of_forall (hh x))

lemma Balanced.W_cont (h : Balanced q r) : Continuous (W (profile q r)) := by
  obtain ⟨B,_,hh⟩ := h.base
  apply continuous_of_dominated
    (F:=fun x t => profile q r x t - G x t)
    (fun x => ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall (hh x)) (integrable_inv_one_add_sq.const_mul B)
  filter_upwards with t
  exact ((profile_growth h.degree h.radius).cont.sub G_growth.cont).comp
    (continuous_id.prodMk continuous_const)

def tailB (B L t : ℝ) := 2*B/(1+L+t^2)

lemma tail_dom {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (t : ℝ) :
    ‖tailB B L t‖ ≤ 2*B*(1+t^2)⁻¹ := by
  rw [tailB,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma tail_int {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) :
    Integrable (tailB B L) :=
  (integrable_inv_one_add_sq.const_mul (2*B)).mono'
    (show Continuous (tailB B L) by unfold tailB;fun_prop (disch:=intro x;positivity)).aestronglyMeasurable
    (Eventually.of_forall (tail_dom hB hL))

lemma tail_small {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ L > (1:ℝ), (∫ t, tailB B L t) < ε := by
  have hh : Tendsto (fun n : ℕ => ∫ t, tailB B n t) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F:=fun n => tailB B n)
      (f:=fun _ => 0) (fun t => 2*B*(1+t^2)⁻¹)
      (fun n => (tail_int hB (Nat.cast_nonneg n)).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul (2*B))
      (fun n => Eventually.of_forall (tail_dom hB (Nat.cast_nonneg n))) (by
        filter_upwards with t
        have h : Tendsto (fun n : ℕ => 1+(n:ℝ)+t^2) atTop atTop :=
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop h)
    simpa using this
  obtain ⟨n,h1,h2⟩ := ((hh.eventually (gt_mem_nhds he)).and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1:ℝ)))).exists
  exact ⟨n,h2,h1⟩

lemma tail_major {B L x t : ℝ} (hB : 0 < B) (hL : 1 < L)
    (h : L ≤ |x| ∨ L ≤ |t|) :
    B/(1+x^2+t^2) ≤ tailB B L t := by
  have hh : L ≤ x^2+t^2 := by
    rcases h with hx|ht
    · nlinarith [sq_abs x,sq_nonneg t]
    · nlinarith [sq_abs t,sq_nonneg x]
  rw [tailB,div_le_div_iff₀ (by positivity) (by linarith [sq_nonneg t])]
  nlinarith [mul_le_mul_of_nonneg_right hh hB.le,mul_nonneg (sq_nonneg x) hB.le]

lemma Balanced.W_zero (h : Balanced q r) : Tendsto (W (profile q r)) (cobounded ℝ) (𝓝 0) := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨L,hL,hS⟩ := tail_small hB he
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop L)] with x hx
  rw [Real.norm_eq_abs] at hx
  rw [_root_.dist_zero_right,W]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
    (h.integrable x).norm (tail_int hB (by linarith : 0 ≤ L)) ?_).trans_lt hS)
  intro t
  exact (hh x t).trans (tail_major hB hL (Or.inl hx))

def clippedDiff (g : Field2) (x u t : ℝ) := max (g x t) u - max (G x t) u

lemma Balanced.clipped_int (h : Balanced q r) (x u : ℝ) : Integrable (clippedDiff (profile q r) x u) :=
  (h.integrable x).norm.mono'
    ((((prof_cont h.radius q x).max continuous_const).sub
      ((G_cont x).max continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_max_sub_max_le_abs _ _ _)

lemma Balanced.clip_star (h : Balanced q r) (x : ℝ) (hy : 0 ≤ y) :
    Wstar (profile q r) x y ≤ ∫ t, clippedDiff (profile q r) x (G x y) t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy,hy⟩) (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) h.degree hy (H:=sample q x t) (fun _ h => ht h)
  let E := {t | sample q x t ≤ T}
  let u := G x y
  have hc : IsCompact E := sample_compact h.degree x T
  have hi : Integrable (fun t => max (u-G x t) 0) := by
    have hg : Continuous (fun t => max (u-G x t) 0) :=
      (continuous_const.sub (G_cont x)).max continuous_const
    refine hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-y) (b:=y)) ?_)
    intro t ht
    by_contra ht'
    have hh : y < |t| := lt_of_not_ge (fun he => ht' (abs_le.mp he))
    exact ht (max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact hh.le) x)))
  have ht := payoff_le h.degree h.radius hc.measurableSet hc.isBounded he x u
  have heq : clippedDiff (profile q r) x u = fun t =>
      profile q r x t - G x t + max (u-profile q r x t) 0 - max (u-G x t) 0 := by
    funext t
    unfold clippedDiff
    grind
  rw [star_by_threshold h.degree h.radius he,starCost,integral_G_payoff x hy,heq]
  erw [integral_sub ((h.integrable x).add (profile_minint h.degree h.radius x u)) hi,
    integral_add (h.integrable x) (profile_minint h.degree h.radius x u)]
  unfold payoff at *
  unfold W
  unfold u E at ht
  unfold u
  linarith

theorem Balanced.star_tail (h : Balanced q r) {p : ℝ} (hp : 0 < W (profile q r) p) (a L : ℝ) :
    ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar (profile q r) (a+x) y ≤ W (profile q r) p / 2 := by
  obtain ⟨B,hB,hh⟩ := h.decay
  obtain ⟨N,hN,hS⟩ := tail_small hB (half_pos hp)
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-N,-N)) (b:=(N,N))).exists_bound_of_continuousOn
    (profile_growth h.degree h.radius).cont.continuousOn
  let R := max L (max (|a|+N+1) (exp H + 2))
  have hl : L ≤ R := le_max_left _ _
  have hr : |a|+N+1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have he : exp H + 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith [exp_pos H]
  refine ⟨R,hR,hl,?_⟩
  intro x y _ _ hy _ hd
  refine (h.clip_star (a+x) hy).trans ((integral_mono (h.clipped_int (a+x) (G (a+x) y))
    (tail_int hB (by linarith : 0 ≤ N)) ?_).trans hS.le)
  intro t
  by_cases ho : N ≤ |a+x| ∨ N ≤ |t|
  · exact (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans
      ((hh (a+x) t).trans (tail_major hB hN ho)))
  push Not at ho
  have heq : y = R := by
    rcases hd with hx|hx|hy'
    · linarith [(abs_lt.mp ho.1).1,le_abs_self a]
    · linarith [(abs_lt.mp ho.1).2,neg_le_abs a]
    · exact hy'
  subst y
  have hg : profile q r (a+x) t ≤ H := (le_abs_self _).trans (hH (a+x,t)
    ⟨⟨(abs_le.mp ho.1.le).1,(abs_le.mp ho.2.le).1⟩,(abs_le.mp ho.1.le).2,(abs_le.mp ho.2.le).2⟩)
  have hG : H ≤ G (a+x) R := by
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy (a+x) R))
    rw [xy_im,abs_of_pos hR] at hu
    apply exp_le_exp.mp
    unfold G
    linarith
  have hn : 0 < N := by linarith
  apply le_trans _ (show 0 ≤ tailB B N t by unfold tailB; positivity)
  rw [clippedDiff,max_eq_right (hg.trans hG)]
  exact sub_nonpos.mpr (le_max_right _ _)

end Split509

end
end
/-! ### Upstream module `Proof509/StarMean.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {E I : Set ℝ} {a s v : ℝ} {g : Field2}

def angular (g : Field2) (x s v θ : ℝ) := g (x+s*cos θ) (v+s*sin θ)
def drift (g : Field2) (E I : Set ℝ) (x s v θ : ℝ) :=
  moved g (x+s*cos θ) E I (s*sin θ) v

lemma circle_xy (x v s θ : ℝ) :
    circleMap (xy x v) s θ = xy (x+s*cos θ) (v+s*sin θ) := by
  apply Complex.ext <;> simp [xy,circleMap,Complex.exp_mul_I]

lemma angular_cont (hg : VerticalGrowth g) (x s : ℝ) :
    Continuous (Function.uncurry (angular g x s)) :=
  hg.cont.comp (show Continuous (fun z : ℝ × ℝ => (x+s*cos z.2,z.1+s*sin z.2)) by fun_prop)

lemma angular_int (hg : VerticalGrowth g) (x s v : ℝ) :
    IntervalIntegrable (angular g x s v) volume (-π) π :=
  ((angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)).intervalIntegrable _ _

lemma angular_avg (f : ℂ → ℝ) (x s v : ℝ) :
    (∫ θ in -π..π, angular (fun a b => f (xy a b)) x s v θ) =
      2*π*circleAverage f (xy x v) s := by
  rw [←ray_average,setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp_rw [circle_xy]
  rfl

lemma angular_single (hg : VerticalGrowth g) (x s v : ℝ) : Continuous (angular g x s v) :=
  (angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)

lemma drift_cont (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    Continuous (drift g E I x s v) := by
  have ha : Continuous (angular g x s v) :=
    angular_single hg x s v
  have hb : Continuous (angular G x s v) :=
    angular_single G_growth x s v
  unfold angular at ha hb
  change Continuous (fun θ => drift g E I x s v θ)
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;>
    simp [drift,moved,masked,hv,hw]
  · exact continuous_const
  · exact hb
  · exact ha
  · exact ha.sub hb

lemma drift_pair (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    (∫ θ in (0:ℝ)..π, drift g E I x s v θ + drift g E I x s v (-θ)) =
      ∫ θ in -π..π, drift g E I x s v θ := by
  have hc := drift_cont hg E I x s v
  erw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((hc.comp continuous_neg).intervalIntegrable _ _),intervalIntegral.integral_comp_neg,
    neg_zero,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

lemma drift_lower (h : Balanced q r) (hs : 0 < s) (hV : v ∉ I →
    circleAverage slitGreen (xy x v) s = G x v) (E : Set ℝ) :
    2*π*signedLine (profile q r) x E I v ≤ ∫ θ in (0:ℝ)..π,
      drift (profile q r) E I x s v θ + drift (profile q r) E I x s v (-θ) := by
  have hg := profile_growth h.degree h.radius
  have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ := by
    exact (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
      (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
  have h2 (hv : v ∉ I) : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
    (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (hV hv))
  rw [drift_pair hg]
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;> simp [signedLine,drift,moved,masked,hv,hw]
  all_goals
    try erw [intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
    try rw [intervalIntegral.integral_neg]
    try unfold angular at *
    try linarith [h2 hw]
    try linarith

def semis : Measure ℝ := volume.restrict (Ioc (0:ℝ) π)

lemma angular_local {f : ℝ → ℝ} (hf : Continuous f) (hg : VerticalGrowth g) (hE : IsCompact E) (x s : ℝ) :
    Integrable ((Prod.fst ⁻¹' E).indicator
      (fun z : ℝ × ℝ => angular g x s z.1 (f z.2))) (volume.prod semis) := by
  have hc : Continuous (fun z : ℝ × ℝ => angular g x s z.1 (f z.2)) :=
    (angular_cont hg x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  have hi := hc.continuousOn.integrableOn_compact
    (μ:= (volume : Measure ℝ).prod volume) (hE.prod (isCompact_Icc (a:=0) (b:=π)))
  have hm : MeasurableSet ((Prod.fst:ℝ×ℝ→ℝ) ⁻¹' E) := hE.measurableSet.preimage measurable_fst
  apply IntegrableOn.integrable_indicator _ hm
  have ht : (volume : Measure ℝ).prod semis = (volume.prod volume).restrict (univ ×ˢ Ioc (0:ℝ) π) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]; rfl
  rw [ht,IntegrableOn, Measure.restrict_restrict hm]
  exact hi.mono_set (fun z hz => ⟨hz.1,hz.2.2.1.le,hz.2.2.2⟩)

lemma Balanced.drift_int (h : Balanced q r) {f : ℝ → ℝ} (hf : Continuous f) (hE : IsCompact E)
    (hI : IsCompact I) (x s : ℝ) :
    Integrable (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) (volume.prod semis) := by
  have hg := profile_growth h.degree h.radius
  let A (g : Field2) (z : ℝ × ℝ) := angular g x s z.1 (f z.2)
  have heq : (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) =
      A (profile q r) - A G + (Prod.fst ⁻¹' I).indicator (A G) -
        (Prod.fst ⁻¹' E).indicator (A (profile q r)) := by
    funext z
    have hid (S : Set ℝ) (P : ℝ×ℝ→ℝ) :
        S.indicator (fun _ => P z) z.1 = (Prod.fst ⁻¹' S).indicator P z := by
      by_cases ht : z.1 ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S from ht)]
    simp only [Pi.sub_apply,Pi.add_apply,← hid]
    rfl
  rw [heq]
  refine Integrable.sub (Integrable.add ?_ (angular_local hf G_growth hI x s)) (angular_local hf hg hE x s)
  obtain ⟨B,hB,hh⟩ := h.base
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let D := 2+2*s^2
  have hi := (integrable_inv_one_add_sq.const_mul (B*D)).comp_fst semis
  have hc (g : Field2) (ha : VerticalGrowth g) : Continuous (A g) :=
    (angular_cont ha x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  apply hi.mono' ((hc _ hg).sub (hc _ G_growth)).aestronglyMeasurable
  filter_upwards with z
  refine (hh (x+s*cos (f z.2)) (z.1+s*sin (f z.2))).trans ?_
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have ht : (s*sin (f z.2))^2 ≤ s^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq (f z.2),sq_nonneg (cos (f z.2))])
  unfold D
  nlinarith [sq_nonneg (z.1+2*(s*sin (f z.2))),mul_nonneg (sq_nonneg s)
    (sq_nonneg (z.1+s*sin (f z.2)))]

lemma star_pair_cont (h : Balanced q r) (hs : 0 < s) (hsy : s ≤ y) (a x : ℝ) :
    Continuous (pair (fun X y => Wstar (profile q r) (a+X) y) x y s) := by
  let R := |x|+y+s
  let H := fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2
  have hc : ContinuousOn H (Icc (-R,0) (R,R)) := star_cont h.degree h.radius h.W_cont a R
  have hu (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, |u t| ≤ s) :
      Continuous (fun t => H (x+s*cos t,y+u t)) := by
    refine hc.comp_continuous (f:=fun t => (x+s*cos t,y+u t)) (by fun_prop) ?_
    intro t
    have hh := abs_le.mp (hb t)
    have h1 := mul_le_mul_of_nonneg_left (cos_le_one t) hs.le
    have h2 := mul_le_mul_of_nonneg_left (neg_one_le_cos t) hs.le
    unfold R
    exact ⟨⟨by linarith [neg_le_abs x],by linarith⟩,by linarith [le_abs_self x],by linarith [abs_nonneg x]⟩
  have hb (t : ℝ) : |s*sin t| ≤ s := by
    rw [abs_mul,abs_of_pos hs];exact mul_le_of_le_one_right hs.le (abs_sin_le_one _)
  have he := (hu (fun t => s*sin t) (by fun_prop) hb).add
    (hu (fun t => -(s*sin t)) (by fun_prop) (by simpa using hb))
  unfold pair
  simp only [sub_eq_add_neg]
  exact he

set_option maxHeartbeats 600000 in
theorem Balanced.star_mean (h : Balanced q r) (a : ℝ) :
    Submean (fun X y => Wstar (profile q r) (a+X) y) := by
  intro x y hy δ hδ
  obtain ⟨E,z,d,hE,hlen,hd,hI,ho⟩ := star_optimal h.degree h.radius (a+x) hy
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hδ (lt_min hd hy))
  obtain ⟨hsδ,hsd,hsy⟩ := show s < δ ∧ s < d ∧ s < y by simpa [lt_min_iff] using hb
  have hc := (star_pair_cont h hs hsy.le a x).intervalIntegrable (μ := volume) 0 π
  refine ⟨s,hs,hsδ,hc,?_⟩
  have ht := signed_integral (prof_cont h.radius q (a+x)) (h.integrable (a+x)) hE
    (isCompact_Icc (a:=-y) (b:=y))
  let D := drift (profile q r) E (Icc (-y) y) (a+x) s
  refine paired_submean (fun X y => Wstar (profile q r) (a+X) y) x y s (signedLine (profile q r) (a+x) E (Icc (-y) y)) (fun v θ => D v θ + D v (-θ)) ht.1
    (ho.trans ht.2.symm) ?_ ?_ ?_ hc
  · exact (h.drift_int continuous_id hE isCompact_Icc (a+x) s).add
      (h.drift_int continuous_neg hE isCompact_Icc (a+x) s)
  · intro v
    refine drift_lower (I:=Icc (-y) y) (x:=a+x) (v:=v) h hs ?_ E
    intro hv
    exact slit_mean (by
      rw [xy_im,abs_of_pos hs]; exact hsy.trans (lt_of_not_ge (fun ht => hv (abs_le.mp ht))))
  · intro θ hθ
    have he := mul_nonneg hs.le (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    have hu := mul_le_of_le_one_right hs.le (sin_le_one θ)
    simp only [D,drift,cos_neg,sin_neg,mul_neg,pair,←add_assoc]
    exact angle_bound (a:=z) h.degree h.radius (h.integrable _) hE hlen
      (Subset.trans (Icc_subset_Icc (by linarith) (by linarith)) hI) he (hu.trans hsy.le)
end Split509

end
end
/-! ### Upstream module `Proof509/WeakGreen.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509

/-- Deficit of the vertical maximum expressed on the value half-plane.
For s ≥ 0 this is ∫ [(g-s)₊ − (G-s)₊] dy − W(p); the difference, not
the individual improper integrals, has meaning. -/
def H (g : Field2) (p x s : ℝ) : ℝ := (∫ y, hinge g G x y s) - deficit g p x
def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)
def ds (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)

lemma Balanced.H_nonpos {q : ℂ[X]} {r p : ℝ} (hb : Balanced q r)
    (hs : StarInput (profile q r) p) (x s : ℝ) : H (profile q r) p x s ≤ 0 :=
  sub_nonpos.mpr (hinge_bound hb.degree hb.radius hs x s)

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

def ed (e : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z e

lemma ed_meas (e : ℂ) (f : ℂ → ℝ) : Measurable (ed e f) :=
  (show Continuous (fun t : ℂ →L[ℝ] ℝ => t e) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma ed_bound (e z : ℂ) (hf : LipschitzWith K f) : ‖ed e f z‖ ≤ (K:ℝ) * ‖e‖ :=
  ((fderiv ℝ f z).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

lemma ed_int (e : ℂ) (hf : LipschitzWith K f) (hs : HasCompactSupport f) :
    Integrable (ed e f) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · exact IntegrableOn.of_bound hs.isCompact.measure_lt_top (ed_meas e f).aestronglyMeasurable
      ((K:ℝ)*‖e‖) (Eventually.of_forall fun x => ed_bound e x hf)
  · intro x hx
    rw [ed,fderiv_of_notMem_tsupport ℝ hx];rfl

/-- Weak zero flux for a compactly supported Lipschitz field, by translated
difference quotients. The common support bound is needed for DCT. -/
theorem ed_zero (e : ℂ) (hf : LipschitzWith K f) (hs : HasCompactSupport f) :
    (∫ z, ed e f z) = 0 := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.exists_norm_le
  let S := closedBall (0:ℂ) (B + ‖e‖)
  let b := S.indicator (fun _ : ℂ => (K:ℝ) * ‖e‖)
  have hi : Integrable b := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  let Δ := fun (t : ℝ) (z : ℂ) => t⁻¹ * (f (z + t • e) - f z)
  have hf' : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hme (t : ℝ) : Integrable (Δ t) := ((hf'.comp_add_right (t • e)).sub hf').const_mul _
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ z : ℂ, ‖Δ t z‖ ≤ b z := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht ht'
    have hpos : 0 < |t| := abs_pos.mpr ht
    rw [mem_ball,_root_.dist_zero_right,Real.norm_eq_abs] at ht'
    filter_upwards with z
    by_cases hz : z ∈ S
    · dsimp only [Δ]
      rw [show b z = (K:ℝ) * ‖e‖ from indicator_of_mem hz _,norm_mul,norm_inv,
        Real.norm_eq_abs,← dist_eq_norm,inv_mul_le_iff₀ hpos]
      refine (hf.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,Real.norm_eq_abs]
      exact le_of_eq (by ring)
    rw [show b z = 0 from indicator_of_notMem hz _]
    rw [show S = closedBall (0:ℂ) (B + ‖e‖) from rfl,mem_closedBall,_root_.dist_zero_right,not_le] at hz
    have h0 : f z = 0 := by
      by_contra hn
      linarith [hB z (subset_tsupport _ hn),norm_nonneg e]
    have h1 : f (z + t • e) = 0 := by
      by_contra hn
      have hh := norm_le_norm_sub_add z (z+t • e)
      rw [show z - (z+t • e) = -(t • e) by abel,norm_neg,norm_smul,Real.norm_eq_abs] at hh
      linarith [hB _ (subset_tsupport _ hn),mul_le_of_le_one_left (norm_nonneg e) ht'.le]
    dsimp only [Δ]
    rw [h0,h1,sub_self,mul_zero,norm_zero]
  have hl : ∀ᵐ z : ℂ, Tendsto (fun t => Δ t z) (𝓝[≠] 0) (𝓝 (ed e f z)) := by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
    have hray : HasDerivAt (fun t : ℝ => z+t • e) e 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z)
    have h : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • e) := by simp [hz.hasFDerivAt]
    simpa [ed,Function.comp_def,smul_eq_mul,Δ] using
      (h.comp_hasDerivAt (f := fun t : ℝ => z + t • e) 0 hray).tendsto_slope_zero
  have ht := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun t => (hme t).aestronglyMeasurable) hb hi hl
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards with t
  rw [show (∫ z, Δ t z) = _ from integral_const_mul _ _,
    integral_sub (hf'.comp_add_right _) hf',integral_add_right_eq_self,sub_self,mul_zero]

lemma compact_lip (hf : LocallyLipschitz f) (hs : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (B+1))
  let C := (L : ℝ) + 2 * |M|
  have hC : 0 ≤ C := by unfold C; positivity
  have hm (x : ℂ) : ‖f x‖ ≤ |M| := by
    by_cases h : f x = 0
    · simp [h]
    exact (hM x (subset_tsupport _ h)).trans (le_abs_self _)
  refine ⟨C.toNNReal,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.coe_toNNReal _ hC]
  by_cases hd : 1 ≤ dist x y
  · exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hm x) (hm y)).trans
      ((show |M| + |M| ≤ C by unfold C; linarith [L.coe_nonneg]).trans
        (le_mul_of_one_le_right hC hd)))
  by_cases he : f x = f y
  · rw [he,_root_.dist_self];exact mul_nonneg hC dist_nonneg
  have hxy : ‖x‖ ≤ B+1 ∧ ‖y‖ ≤ B+1 := by
    rw [dist_eq_norm] at hd
    by_cases hx : f x = 0
    · have hy := hB y (subset_tsupport _ (show f y ≠ 0 from fun e => he (hx.trans e.symm)))
      constructor <;> linarith [norm_le_norm_sub_add x y]
    have hx' := hB x (subset_tsupport _ hx)
    rw [norm_sub_rev] at hd
    constructor <;> linarith [norm_le_norm_sub_add y x]
  refine (hL.dist_le_mul x (by rw [mem_closedBall,_root_.dist_zero_right];exact hxy.1) y
    (by rw [mem_closedBall,_root_.dist_zero_right];exact hxy.2)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakHarmonic.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

lemma ed_smooth (e : ℂ) (hh : HarmonicAt g z) :
    ContDiffAt ℝ 1 (ed e g) z :=
  (hh.1.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

lemma smooth_mul (hf : LocallyLipschitz f) (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 1 g z) :
    LocallyLipschitz (f * g) := by
  intro z
  by_cases hz : z ∈ tsupport f
  · have hc : ContinuousAt (fun x => (f x,g x)) z :=
      hf.continuous.continuousAt.prodMk_nhds (hg z hz).continuousAt
    obtain ⟨L,S,hS,hL⟩ := hf z
    obtain ⟨L',T,hT,hL'⟩ := (hg z hz).exists_lipschitzOnWith
    obtain ⟨M,U,hU,hM⟩ := (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) (f z,g z)
      from by fun_prop).exists_lipschitzOnWith
    refine ⟨M * max L L', (S ∩ T) ∩ (fun x => (f x,g x)) ⁻¹' U,
      inter_mem (inter_mem hS hT) (hc.preimage_mem_nhds hU),?_⟩
    exact hM.comp (((hL.mono inter_subset_left).prodMk (hL'.mono inter_subset_right)).mono
      inter_subset_left) (fun _ hx => hx.2)
  · refine ⟨0,{x | f x = 0},notMem_tsupport_iff_eventuallyEq.mp hz,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simp [show f x = 0 from hx, show f y = 0 from hy]

lemma ed_product (e : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ed e (f * g) z = f z * ed e g z + g z * ed e f z := by
  simp only [ed,fderiv_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma ed_twice (e : ℂ) (hh : HarmonicAt g z) :
    ed e (ed e g) z = fderiv ℝ (fderiv ℝ g) z e e := by
  have hh' := (hh.1.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  change fderiv ℝ (fun x => fderiv ℝ g x ((fun _ : ℂ => e) x)) z e = _
  rw [fderiv_clm_apply hh' (differentiableAt_const e)]
  simp

lemma ed_harm (hh : HarmonicAt g z) :
    ed 1 (ed 1 g) z + ed Complex.I (ed Complex.I g) z = 0 := by
  have he := hh.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at he
  rw [ed_twice _ hh,ed_twice _ hh]
  simpa [iteratedFDeriv_two_apply] using he

def pairD (f g : ℂ → ℝ) (z : ℂ) :=
  ed 1 f z * ed 1 g z + ed Complex.I f z * ed Complex.I g z

lemma product_div (e : ℂ) (hf : LocallyLipschitz f) (hs : HasCompactSupport f)
    (hh : ∀ z ∈ tsupport f, HarmonicAt g z) :
    Integrable (ed e (f * ed e g)) ∧ (∫ z, ed e (f * ed e g) z) = 0 := by
  have hl := smooth_mul hf (fun z hz => ed_smooth e (hh z hz))
  have hk : HasCompactSupport (f * ed e g) := hs.mul_right
  obtain ⟨_,hg⟩ := compact_lip hl hk
  exact ⟨ed_int e hg hk, ed_zero e hg hk⟩

/-- Weak harmonicity against compactly supported Lipschitz test functions, first
when the support is wholly inside the harmonic region. -/
theorem weak_interior (hf : LocallyLipschitz f) (hs : HasCompactSupport f)
    (hh : ∀ z ∈ tsupport f, HarmonicAt g z) :
    Integrable (pairD f g) ∧ (∫ z, pairD f g z) = 0 := by
  obtain ⟨_,hL⟩ := compact_lip hf hs
  obtain ⟨h₁,e₁⟩ := product_div 1 hf hs hh
  obtain ⟨h₂,e₂⟩ := product_div Complex.I hf hs hh
  have he : pairD f g =ᵐ[volume]
      (ed 1 (f * ed 1 g)) + (ed Complex.I (f * ed Complex.I g)) := by
    filter_upwards [hL.ae_differentiableAt (μ := volume)] with z hz
    by_cases h : z ∈ tsupport f
    · have h' := hh z h
      rw [Pi.add_apply,ed_product _ hz ((ed_smooth _ h').differentiableAt one_ne_zero),
        ed_product _ hz ((ed_smooth _ h').differentiableAt one_ne_zero),pairD]
      linear_combination -(f z) * (ed_harm h')
    · have hp (e : ℂ) : z ∉ tsupport (f * ed e g) := fun h' => h (tsupport_mul_subset_left h')
      simp only [Pi.add_apply,pairD,ed,fderiv_of_notMem_tsupport ℝ h,
        fderiv_of_notMem_tsupport ℝ (hp _),zero_apply,zero_mul,add_zero]
  refine ⟨(h₁.add h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add' h₁ h₂,e₁,e₂,add_zero]

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakGraph.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509

namespace Weak
abbrev Test := ℝ × ℝ → ℝ

/-- Only use harmonicity away from the zero set. No C¹ boundary is needed. -/
structure OffH (h : ℂ → ℝ) : Prop where
  cont : Continuous h
  harmonic : ∀ z, h z ≠ 0 → HarmonicAt h z

lemma green_off {q : ℂ[X]} {r : ℝ} (hr : 0 < r) : OffH (green q r) :=
  ⟨green_continuous q hr,fun _ hn => green_harmonic hr (fun h => hn (green_zero h))⟩

lemma slit_off : OffH slitGreen :=
  ⟨slit_continuous,fun _ hn => slit_harmonic (fun h => hn ((slit_zero _).mpr h))⟩

def Flat (B : Test) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ × ℝ, u.2 < ε → B u = 0

def Horiz (B : Test) : Prop := ∃ X : ℝ, ∀ u : ℝ × ℝ, X < |u.1| → B u = 0

def atGraph (h : ℂ → ℝ) (B : Test) (z : ℂ) : ℝ := B (z.re,h z)

variable {B : Test} {h : ℂ → ℝ} {z : ℂ} {χ : ℝ → ℝ}

lemma Flat.ev (hB : Flat B) (u : ℝ × ℝ) (hu : u.2 = 0) : B =ᶠ[𝓝 u] 0 := by
  obtain ⟨ε,hε,he⟩ := hB
  have hh : u.2 < ε := hu ▸ hε
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hh)] with t ht
  exact he t ht

lemma Flat.d (hB : Flat B) (v : ℝ × ℝ) : Flat (fun u => fderiv ℝ B u v) := by
  obtain ⟨ε,hε,he⟩ := hB
  refine ⟨ε,hε,?_⟩
  intro u hu
  have h' : u ∉ tsupport B := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hu)] with t ht
    exact he t ht
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ h']; rfl

lemma Horiz.d (hB : Horiz B) (v : ℝ × ℝ) : Horiz (fun u => fderiv ℝ B u v) := by
  obtain ⟨X,he⟩ := hB
  refine ⟨X,?_⟩
  intro u hu
  have h' : u ∉ tsupport B := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hu)] with t ht
    exact he t ht
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ h']; rfl

lemma Flat.evGraph (hB : Flat B) (hh : OffH h) (hz : h z = 0) :
    atGraph h B =ᶠ[𝓝 z] 0 :=
  (hB.ev (z.re,h z) hz).comp_tendsto
    ((Complex.continuous_re.prodMk hh.cont).tendsto z)

lemma smoothGraph (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h) :
    ContDiff ℝ 1 (atGraph h B) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : h z = 0
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h0.evGraph hh hz)
  exact hB.contDiffAt.comp z
    (Complex.reCLM.contDiff.contDiffAt.prodMk ((hh.harmonic _ hz).1.of_le (by norm_num)))

lemma ed_graph_diff (e : ℂ) (hB : DifferentiableAt ℝ B (z.re,h z))
    (hh : DifferentiableAt ℝ h z) :
    ed e (atGraph h B) z = dx B (z.re,h z) * e.re + ds B (z.re,h z) * ed e h z := by
  have h' := Complex.reCLM.hasFDerivAt.prodMk hh.hasFDerivAt
  have h'' : HasFDerivAt (atGraph h B)
      ((fderiv ℝ B (z.re,h z)).comp (Complex.reCLM.prod (fderiv ℝ h z))) z :=
    hB.hasFDerivAt.comp z h'
  rw [ed,h''.fderiv]
  change fderiv ℝ B (z.re,h z) (e.re,ed e h z) = _
  rw [show (e.re,ed e h z) = e.re • ((1,0) : ℝ × ℝ) + ed e h z • ((0,1) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold dx ds; ring

lemma ed_graph (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h) (z : ℂ) :
    ed e (atGraph h B) z = atGraph h (dx B) z * e.re + atGraph h (ds B) z * ed e h z := by
  by_cases hz : h z = 0
  · have hn := notMem_tsupport_iff_eventuallyEq.mpr (h0.evGraph hh hz)
    have hn' := notMem_tsupport_iff_eventuallyEq.mpr (h0.ev (z.re,h z) hz)
    simp only [ed,fderiv_of_notMem_tsupport ℝ hn,atGraph,dx,ds,
      fderiv_of_notMem_tsupport ℝ hn',zero_apply,zero_mul,add_zero]
  · exact ed_graph_diff e (hB.differentiable one_ne_zero _)
      ((hh.harmonic _ hz).1.differentiableAt (by norm_num))

lemma dxds (hB : ContDiff ℝ 2 B) : dx (ds B) = ds (dx B) := by
  ext u
  have hf := (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero u
  have ht (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ B t a) u b = fderiv ℝ (fderiv ℝ B) u b a := by
    change fderiv ℝ (fun t => fderiv ℝ B t ((fun _ : ℝ × ℝ => a) t)) u b = _
    rw [fderiv_clm_apply hf (differentiableAt_const a)]
    simp
  unfold dx ds
  rw [ht,ht]
  exact (hB.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

def vertical (χ : ℝ → ℝ) (z : ℂ) : ℝ := χ z.im

lemma ed_vertical (e : ℂ) (hc : ContDiff ℝ 1 χ) (z : ℂ) :
    ed e (vertical χ) z = vertical (deriv χ) z * e.im := by
  have hD : HasFDerivAt (vertical χ) (deriv χ z.im • Complex.imCLM) z :=
    (hc.differentiable one_ne_zero z.im).hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  rw [ed,hD.fderiv]; rfl

lemma vG_compact (hh : Horiz B) (hc : HasCompactSupport χ) (h : ℂ → ℝ) :
    HasCompactSupport (vertical χ * atGraph h B) := by
  obtain ⟨X,hX⟩ := hh
  obtain ⟨Y,hY⟩ := hc.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) (X+Y)) ?_
  intro z hz
  have h0 := mul_ne_zero_iff.mp (show χ z.im * B (z.re,h z) ≠ 0 from hz)
  have he := hY z.im (subset_tsupport _ h0.1)
  rw [Real.norm_eq_abs] at he
  rw [mem_closedBall,_root_.dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_of_not_gt (fun hn => h0.2 (hX _ hn))) he)

lemma vG_smooth (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (vertical χ * atGraph h B) :=
  (hc.comp Complex.imCLM.contDiff).mul (smoothGraph hB h0 hh)

lemma vG_lip (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    ∃ K : ℝ≥0, LipschitzWith K (vertical χ * atGraph h B) :=
  compact_lip (vG_smooth hB h0 hh hc).locallyLipschitz (vG_compact hX hc' h)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakBalance.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509

namespace Weak
variable {B P A : Test} {h : ℂ → ℝ} {χ : ℝ → ℝ}

lemma dx_smooth (hB : ContDiff ℝ 2 B) : ContDiff ℝ 1 (dx B) :=
  (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma ds_smooth (hB : ContDiff ℝ 2 B) : ContDiff ℝ 1 (ds B) :=
  (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma norm_ed (h : ℂ → ℝ) (z : ℂ) :
    ‖∇ h z‖ ^ 2 = ed 1 h z ^ 2 + ed Complex.I h z ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,ed,ed,← inner_gradient_left,← inner_gradient_left]
  simp [-inner_gradient_left,pow_two]

lemma ed_vG (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (z : ℂ) :
    ed e (vertical χ * atGraph h B) z =
      vertical χ z * (atGraph h (dx B) z * e.re + atGraph h (ds B) z * ed e h z)
      + atGraph h B z * (vertical (deriv χ) z * e.im) := by
  have hc' : ContDiff ℝ 1 (vertical χ) := hc.comp Complex.imCLM.contDiff
  rw [ed_product _ (hc'.differentiable one_ne_zero z)
      ((smoothGraph hB h0 hh).differentiable one_ne_zero z),
    ed_graph _ hB h0 hh,ed_vertical _ hc]

lemma ed_vG_int (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B)
    (hh : OffH h) (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    Integrable (ed e (vertical χ * atGraph h B)) ∧
    (∫ z, ed e (vertical χ * atGraph h B) z) = 0 := by
  obtain ⟨_,hL⟩ := vG_lip hB h0 hX hh hc hc'
  have hk := vG_compact hX hc' h
  exact ⟨ed_int e hL hk,ed_zero e hL hk⟩

lemma vG_weak (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    Integrable (pairD (vertical χ * atGraph h B) h) ∧
    (∫ z, pairD (vertical χ * atGraph h B) h z) = 0 := by
  refine weak_interior (vG_smooth hB h0 hh hc).locallyLipschitz (vG_compact hX hc' h) ?_
  intro z hz
  exact hh.harmonic z (fun he =>
    notMem_tsupport_iff_eventuallyEq.mpr (h0.evGraph hh he) (tsupport_mul_subset_right hz))

/-- The pullback of a quadratic energy tensor with coefficients A, P_s, B_ss;
for a trial u(x,h), these are u_x², 2 u_x u_s, u_s². -/
def kinetic (h : ℂ → ℝ) (A P B : Test) (z : ℂ) : ℝ :=
  atGraph h A z + atGraph h (ds P) z * ed 1 h z + atGraph h (ds (ds B)) z * ‖∇ h z‖ ^ 2

/-- Scalar potential after eliminating all derivatives of the Green function;
its second derivative in s is the tensor's double curl. -/
def effective (A P B : Test) : Test := A - dx P + dx (dx B)

def fluxTest (h : ℂ → ℝ) (A P B : Test) (χ : ℝ → ℝ) (z : ℂ) : ℝ :=
  χ z.im * (kinetic h A P B z - atGraph h (effective A P B) z) -
    deriv (deriv χ) z.im * atGraph h B z

lemma flux_formula (A : Test) (hB : ContDiff ℝ 2 B) (h0 : Flat B)
    (hP : ContDiff ℝ 1 P) (hP0 : Flat P) (hh : OffH h) (hc : ContDiff ℝ 2 χ) :
    fluxTest h A P B χ =
    pairD (vertical χ * atGraph h (ds B)) h -
    ed 1 (vertical χ * atGraph h (dx B)) -
    ed Complex.I (vertical (deriv χ) * atGraph h B) +
    ed 1 (vertical χ * atGraph h P) := by
  have h1 : ContDiff ℝ 1 χ := hc.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv χ) := hc.deriv'
  have h3 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have h0x : Flat (dx B) := h0.d (1,0)
  have h0s : Flat (ds B) := h0.d (0,1)
  ext z
  simp only [Pi.add_apply, Pi.sub_apply,pairD]
  rw [ed_vG _ (ds_smooth hB) h0s hh h1,ed_vG _ (ds_smooth hB) h0s hh h1,
    ed_vG _ (dx_smooth hB) h0x hh h1,ed_vG _ h3 h0 hh h2,ed_vG _ hP hP0 hh h1,
    dxds hB,fluxTest,kinetic,norm_ed]
  simp only [atGraph,effective,Pi.add_apply,Pi.sub_apply,vertical,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring

/-- The localized quadratic balance holds for each field separately, including
the slit with its non-Lipschitz tips. The only surviving boundary term is
χ''(y) B(x,h), with no estimate on the gradient of h needed at infinity. -/
theorem local_balance (A : Test) (hB : ContDiff ℝ 2 B) (h0 : Flat B) (hX : Horiz B)
    (hP : ContDiff ℝ 1 P) (hP0 : Flat P) (hPX : Horiz P) (hh : OffH h)
    (hc : ContDiff ℝ 2 χ) (hc' : HasCompactSupport χ) :
    Integrable (fluxTest h A P B χ) ∧ (∫ z, fluxTest h A P B χ z) = 0 := by
  have h1 : ContDiff ℝ 1 χ := hc.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv χ) := hc.deriv'
  have h3 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  obtain ⟨i₀,e₀⟩ := vG_weak (ds_smooth hB) (h0.d _) (hX.d _) hh h1 hc'
  obtain ⟨i₁,e₁⟩ := ed_vG_int 1 (dx_smooth hB) (h0.d _) (hX.d _) hh h1 hc'
  obtain ⟨i₂,e₂⟩ := ed_vG_int Complex.I h3 h0 hX hh h2 hc'.deriv
  obtain ⟨i₃,e₃⟩ := ed_vG_int 1 hP hP0 hPX hh h1 hc'
  rw [flux_formula A hB h0 hP hP0 hh hc]
  refine ⟨((i₀.sub i₁).sub i₂).add i₃,?_⟩
  rw [integral_add' ((i₀.sub i₁).sub i₂) i₃,integral_sub' (i₀.sub i₁) i₂,
    integral_sub' i₀ i₁,e₀,e₁,e₂,e₃]
  norm_num

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/RegUpper.lean` -/

section

/-!
Coordinate charts for the actual transplant of (7). No series at −2 is needed.
The confocal focal distances are exactly 2 cosh(s) ± x/cosh(s). This lets us
cancel the singular square roots in both the height and arcosh at once.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology
noncomputable section
namespace Split509
variable {p x s : ℝ}

lemma b_continuous : Continuous b := by
  exact slit_continuous.comp (show Continuous (fun x => xy x 0) by simp; fun_prop)

lemma upper_abscissa (hb : b x ≤ s) : |x| ≤ 2 * cosh s := by
  have hc : cosh (b x) ≤ cosh s := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (show 0 ≤ b x from G_nonneg x 0)]
    exact hb.trans (le_abs_self _))
  rw [b,G,slitGreen,cosh_arcosh (major_ge _),major_formula,xy_zero,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hc
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (x - -2),neg_le_abs (x-2)]
  · linarith [le_abs_self (x - -2),le_abs_self (x-2)]

def htSq (x s : ℝ) := (4 * cosh s ^ 2 - x^2) * (tanh s)^2
def focus (x s : ℝ) := 2 * cosh s + x / cosh s
def distP (p x s : ℝ) := √((x-p)^2 + htSq x s)
def axisP (p x s : ℝ) := (focus x s + distP p x s) / (p+2)

lemma height_sq (hb : b x ≤ s) : height x s ^ 2 = htSq x s := by
  have hc := upper_abscissa hb
  have h : x ^ 2 ≤ 4 * cosh s ^ 2 := by
    nlinarith [sq_abs x,abs_nonneg x,cosh_pos s]
  exact sq_sqrt (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

lemma htSq_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry htSq) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry htSq
  simp only [tanh_eq_sinh_div_cosh]
  fun_prop (disch := assumption)

lemma focus_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry focus) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry focus
  fun_prop (disch := assumption)

lemma focus_sq (x s : ℝ) : (x - -2)^2 + htSq x s = focus x s ^ 2 := by
  have hc := cosh_pos s
  rw [htSq,focus,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma bound_focus (hb : b x ≤ s) : -2 ≤ x / cosh s ∧ x / cosh s ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (upper_abscissa hb)
  exact ⟨(le_div_iff₀ (cosh_pos _)).mpr (by linarith), (div_le_iff₀ (cosh_pos _)).mpr hr⟩

lemma focus_norm (hb : b x ≤ s) :
    ‖xy x (height x s) - ((-2:ℝ):ℂ)‖ = focus x s := by
  have hf : 0 ≤ focus x s := by
    unfold focus; linarith [one_le_cosh s,(bound_focus hb).1]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,focus_sq]

lemma distP_norm (hb : b x ≤ s) (p : ℝ) :
    ‖xy x (height x s) - (p:ℂ)‖ = distP p x s := by
  rw [distP,← height_sq hb,← xy_dist,Real.sqrt_sq (norm_nonneg _)]

lemma focus_other (hb : b x ≤ s) :
    ‖xy x (height x s) - ((2:ℝ):ℂ)‖ = focus (-x) s := by
  have hf : 0 ≤ focus (-x) s := by
    rw [focus,neg_div]; linarith [one_le_cosh s,(bound_focus hb).2]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,← focus_sq]
  simp only [htSq, neg_sq]
  ring

lemma G_height (hb : b x ≤ s) : G x (height x s) = s := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  rw [G,slitGreen,major_formula,focus_norm hb,focus_other hb,
    show (focus x s + focus (-x) s) / 4 = cosh s by unfold focus; ring,arcosh_cosh hs]

lemma F_axis (hb : b x ≤ s) (p : ℝ) : F p x s = arcosh (axisP p x s) := by
  rw [F,if_pos hb,U,focus_norm hb,distP_norm hb,axisP]

lemma distP_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) : 0 < distP p x s := by
  rw [← distP_norm hb,norm_pos_iff]
  intro hz
  have hx : x = p := by simpa using congrArg Complex.re (sub_eq_zero.mp hz)
  have he : height x s = 0 := by simpa using congrArg Complex.im (sub_eq_zero.mp hz)
  apply (h.resolve_left (not_not.mpr hx))
  rw [← G_height hb,he,hx]
  exact (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])

lemma distP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (distP p)) (x,s) := by
  have hpos := distP_pos hp hp' hb h
  rw [distP,Real.sqrt_pos] at hpos
  refine ContDiffAt.sqrt (f := fun z : ℝ × ℝ => (z.1-p)^2 + htSq z.1 z.2)
    (ContDiffAt.add (by fun_prop) (htSq_smooth x s)) hpos.ne'

lemma axisP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisP p)) (x,s) :=
  ((focus_smooth x s).add (distP_smooth hp hp' hb h)).div_const _

lemma axisP_large (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : p < x ∨ s ≠ 0) : 1 < axisP p x s := by
  have ha : 0 < p+2 := by linarith
  rw [axisP,lt_div_iff₀ ha,one_mul]
  have hx : p-x ≤ distP p x s := by
    rw [← distP_norm hb]
    have ht := Complex.abs_re_le_norm (xy x (height x s) - (p:ℂ))
    simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
    linarith
  rcases h with hx'|hs
  · have hf : x+2 ≤ focus x s := by
      rw [← focus_norm hb]
      have ht := Complex.abs_re_le_norm (xy x (height x s) - ((-2:ℝ):ℂ))
      simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
      linarith
    linarith [show 0 ≤ distP p x s from sqrt_nonneg _]
  have he : 1 < cosh s := one_lt_cosh.mpr hs
  rcases lt_or_ge (x / cosh s) 2 with hx'|hx'
  · have hf : x + 2 < focus x s := by
      have h := mul_pos (sub_pos.mpr he) (sub_pos.mpr hx')
      have hc := cosh_pos s
      unfold focus
      rw [sub_mul,mul_sub,mul_div_cancel₀ _ hc.ne'] at h
      linarith
    linarith
  · have hx'' := (le_div_iff₀ (cosh_pos _)).mp hx'
    have hpos : 2 < x := by linarith
    have hnn : 0 ≤ distP p x s := sqrt_nonneg _
    unfold focus; linarith

/-- The factor left when (cosh s − 1) is divided out of axisP − 1. -/
def axisCoef (p x s : ℝ) :=
  (2 - x / cosh s + (cosh s + 1) * (4 - (x / cosh s) ^ 2) / (distP p x s + (p-x))) / (p+2)

lemma axisCoef_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    0 < axisCoef p x s := by
  obtain ⟨hl,hr⟩ := bound_focus hb
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have he : x / cosh s < 2 := (div_lt_iff₀ (cosh_pos _)).mpr (by linarith [one_le_cosh s])
  have hc : 0 ≤ 4 - (x / cosh s) ^ 2 := by nlinarith
  unfold axisCoef
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he)
    (div_nonneg (mul_nonneg (by linarith [cosh_pos s]) hc) hd.le)) (by linarith)

lemma axisCoef_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisCoef p)) (x,s) := by
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hc := (cosh_pos s).ne'
  have hu : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => distP p z.1 z.2) (x,s) :=
    distP_smooth hp hp' hb (.inl hx.ne)
  unfold Function.uncurry axisCoef
  fun_prop (disch := first | exact hc | exact hd.ne')

lemma htSq_factor (x s : ℝ) :
    htSq x s = (cosh s-1)*((cosh s+1)*(4-(x / cosh s)^2)) := by
  have hc := cosh_pos s
  rw [htSq,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma axis_factor (hp : -2 < p) (hb : b x ≤ s) (hx : x < p) :
    axisP p x s - 1 = (cosh s - 1) * axisCoef p x s := by
  have ha : 0 < p+2 := by linarith
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hsq : (distP p x s) ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  have h₁ : distP p x s - (p-x) =
      (cosh s-1) * ((cosh s+1)*(4-(x / cosh s)^2)) / (distP p x s + (p-x)) := by
    rw [eq_div_iff hd.ne',← htSq_factor]
    nlinarith
  have h₂ : focus x s - (x+2) = (cosh s-1) * (2-x / cosh s) := by
    have hc := cosh_pos s
    rw [focus]; field_simp; ring
  unfold axisP axisCoef
  rw [← mul_div_assoc, mul_add,← h₂,← mul_div_assoc,← h₁]
  field_simp
  ring

def axisBranch (p x s : ℝ) :=
  log (axisP p x s + sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)))

lemma axis_square (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    √(axisP p x s ^ 2 - 1) =
      sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)) := by
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s :=
    sub_nonneg.mp ((axis_factor hp hb hx).symm ▸
      mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le)
  have htrig : cosh s - 1 = 2*sinh (s/2)^2 := by
    have hu := cosh_two_mul (s/2)
    rw [show 2*(s/2) = s by ring,cosh_sq] at hu
    linarith
  have hq := axis_factor hp hb hx
  rw [htrig] at hq
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hn (sqrt_nonneg _)),
    sq_sqrt (by nlinarith),mul_pow,sq_sqrt (by positivity)]
  linear_combination (axisP p x s + 1) * hq

lemma F_axisBranch (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    F p x s = axisBranch p x s := by
  rw [F_axis hb,arcosh,axis_square hp hp' hb hx,axisBranch]

lemma axisBranch_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisBranch p)) (x,s) := by
  have hq : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisP p z.1 z.2) (x,s) :=
    axisP_smooth hp hp' hb (.inl hx.ne)
  have ha : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisCoef p z.1 z.2) (x,s) :=
    axisCoef_smooth hp hp' hb hx
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s := by
    rw [← sub_nonneg,axis_factor hp hb hx]
    exact mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le
  unfold Function.uncurry axisBranch
  apply ContDiffAt.log
  · refine hq.add (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt ?_ ?_))
    · exact (contDiffAt_const.mul ha).mul (hq.add contDiffAt_const)
    · dsimp; positivity
  · dsimp; positivity

theorem F_upper_extension (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ⊤ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), b z.1 ≤ z.2 → F p z.1 z.2 = f z := by
  rcases lt_or_ge x p with hx|hx
  · refine ⟨_,axisBranch_smooth hp hp' hb hx,?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hx)] with z hz h'
    exact F_axisBranch hp hp' h' hz
  have hq := axisP_smooth hp hp' hb h
  have hi := axisP_large hp hp' hb (h.imp_left (fun hn => lt_of_le_of_ne hx hn.symm))
  exact ⟨_, (contDiffAt_arcosh (n := ⊤) (x := Function.uncurry (axisP p) (x,s))
    hi).fun_comp _ hq, Eventually.of_forall fun _ h' => F_axis h' _⟩

end Split509

end
end
/-! ### Upstream module `Proof509/RegIntegral.lean` -/

section

open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : E × ℝ → V} {K : Set ℝ} {x : E}

def part (f : E × ℝ → V) (z : E × ℝ) : E →L[ℝ] V :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_derivative {u : E} {t : ℝ} (hd : DifferentiableAt ℝ f (u,t)) :
    HasFDerivAt (fun v => f (v,t)) (part f (u,t)) u :=
  hd.hasFDerivAt.comp (f := fun v => (v,t)) u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const _ _))

omit [CompleteSpace V] in
lemma tube_C1 (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    ∃ B : Set E, B ∈ 𝓝 x ∧ IsCompact B ∧ ∀ u ∈ B, ∀ t ∈ K, ContDiffAt ℝ 1 f (u,t) := by
  let S := {z | ContDiffAt ℝ 1 f z}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (show ContDiffAt ℝ 1 f _ from hz).eventually (by simp)
  have hc : {x} ×ˢ K ⊆ S := by
    rintro ⟨u,t⟩ ⟨(rfl : u = x),ht⟩
    exact h t ht
  obtain ⟨U,T,hU,_,hx,ht,hsub⟩ := generalized_tube_lemma isCompact_singleton hK ho hc
  obtain ⟨B,hB,hx',hbu⟩ := exists_compact_subset hU (hx (mem_singleton x))
  exact ⟨B,mem_interior_iff_mem_nhds.mp hx',hB,fun _ hu _ hu' => hsub ⟨hbu hu,ht hu'⟩⟩

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_smooth {z : E × ℝ} {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (part f) z :=
  (h.fderiv_right le_rfl).clm_comp contDiffAt_const

omit [CompleteSpace V] in
lemma smooth_tube_derivative (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (fun u => ∫ t in K, f (u,t)) (∫ t in K, part f (x,t)) x := by
  obtain ⟨B,hB,hc,hv⟩ := tube_C1 hK h
  have hf (u : E) (hu : u ∈ B) : ContinuousOn (fun t => f (u,t)) K := by
    intro t ht
    exact ((hv u hu t ht).continuousAt.comp
      (f := fun t => (u,t)) (by fun_prop)).continuousWithinAt
  have hh (u : E) (hu : u ∈ B) (t : ℝ) (ht : t ∈ K) : ContinuousAt (part f) (u,t) :=
    (part_smooth (n := 0) (by simpa using hv u hu t ht)).continuousAt
  have hd : ContinuousOn (fun t => part f (x,t)) K := by
    intro t ht
    exact ((hh _ (mem_of_mem_nhds hB) t ht).comp
      (f := fun t => (x,t)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.prod hK).exists_bound_of_continuousOn (f := part f)
    (fun z hz => (hh _ hz.1 _ hz.2).continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u t => f (u,t))
    (F' := fun u t => part f (u,t)) (bound := fun _ => C) hB ?_
    ((hf x (mem_of_mem_nhds hB)).integrableOn_compact hK) (hd.aestronglyMeasurable hK.measurableSet)
    ?_ (integrableOn_const hK.measure_ne_top) ?_
  · filter_upwards [hB] with u hu
    exact (hf u hu).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact hC _ ⟨hu,ht⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact part_derivative ((hv u hu t ht).differentiableAt one_ne_zero)

/-- On a compact vertical segment, derivatives of the parameter integral are
integrals of the derivatives. No uniformity hypothesis or analytic closure assumed. -/
theorem integral_smooth (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun u => ∫ t in K, f (u,t)) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing V with
  | zero =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨B,hB,fun u hu => ?_⟩
    exact (smooth_tube_derivative hK (hv u hu)).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => ∫ t in K, part f (u,t),⟨B,hB, fun u hu => smooth_tube_derivative hK (hv u hu)⟩,
      ih (f := part f) ?_⟩
    exact fun t ht => part_smooth (by simpa using h t ht)

end Chart
end Split509

end
end
/-! ### Upstream module `Proof509/WeakPrimitive.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff

namespace Weak
variable {B : Test}

def prim (B : Test) (z : ℝ × ℝ) : ℝ := ∫ t in (0:ℝ)..z.2, B (z.1,t)

lemma prim_repr (B : Test) (z : ℝ × ℝ) :
    prim B z = z.2 * ∫ t in Icc (0:ℝ) 1, B (z.1, z.2*t) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [prim,smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t => B (z.1,t)) z.2).symm

lemma prim_smooth (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (prim B) := by
  rw [contDiff_iff_contDiffAt,show prim B = _ from funext (prim_repr B)]
  intro z
  exact contDiffAt_snd.mul (Chart.integral_smooth
    (f := fun u : (ℝ × ℝ) × ℝ => B (u.1.1,u.1.2*u.2)) isCompact_Icc
    (fun _ _ => hB.contDiffAt.comp _ (by fun_prop)))

lemma dx_inf (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (dx B) :=
  (hB.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

lemma ds_inf (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (ds B) :=
  (hB.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

lemma ds_eq (hB : Differentiable ℝ B) (x s : ℝ) :
    HasDerivAt (fun t => B (x,t)) (ds B (x,s)) s := by
  exact (hB _).hasFDerivAt.comp_hasDerivAt (f := fun t => (x,t)) _
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' s))

lemma dx_eq (hB : Differentiable ℝ B) (x s : ℝ) :
    HasDerivAt (fun t => B (t,s)) (dx B (x,s)) x := by
  exact (hB _).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,s)) _
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))

lemma ds_prim (hB : ContDiff ℝ ∞ B) : ds (prim B) = B := by
  ext ⟨x,s⟩
  have hc : Continuous (fun t : ℝ => B (x,t)) := hB.continuous.comp (by fun_prop)
  exact (ds_eq ((prim_smooth hB).differentiable (by simp)) x s).unique
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)

lemma dx_prim (hB : ContDiff ℝ ∞ B) : dx (prim B) = prim (dx B) := by
  ext ⟨x,s⟩
  have he : ds (dx (prim B)) = dx B := by
    rw [← dxds ((prim_smooth hB).of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))),ds_prim hB]
  have hc : Continuous (fun t : ℝ => dx B (x,t)) := (dx_inf hB).continuous.comp (by fun_prop)
  have he' : dx (prim B) (x,0) = 0 := by
    exact (dx_eq ((prim_smooth hB).differentiable (by simp)) x 0).unique
      (by simpa [prim] using hasDerivAt_const x (0:ℝ))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => dx (prim B) (x,t)) (fun t _ => by
      have hh := ds_eq ((dx_inf (prim_smooth hB)).differentiable (by simp)) x t
      rw [he] at hh
      exact hh) (hc.intervalIntegrable 0 s)
  rw [he',sub_zero] at hi
  exact hi.symm

lemma prim_zero {z : ℝ × ℝ}
    (h : ∀ t ∈ uIcc (0:ℝ) z.2, B (z.1,t) = 0) : prim B z = 0 := by
  rw [prim,intervalIntegral.integral_congr (g := fun _ => 0) h]; simp

lemma Horiz.prim (h : Horiz B) : Horiz (prim B) := by
  obtain ⟨X,hX⟩ := h
  exact ⟨X,fun z hz => prim_zero (fun t _ => hX (z.1,t) hz)⟩

lemma Flat.prim (h : Flat B) : Flat (prim B) := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε,hε,fun z hz => prim_zero (fun t ht => he (z.1,t) ?_)⟩
  exact lt_of_le_of_lt ht.2 (max_lt hε hz)

lemma compact_horiz (h : HasCompactSupport B) : Horiz B := by
  obtain ⟨X,hX⟩ := h.isCompact.isBounded.exists_norm_le
  refine ⟨X,?_⟩
  intro u hu
  by_contra hn
  have hl := hX u (subset_tsupport _ hn)
  rw [Prod.norm_def,Real.norm_eq_abs] at hl
  exact hu.not_ge ((le_max_left _ _).trans hl)

lemma compact_bound (h : HasCompactSupport B) (hc : Continuous B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖B z‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro z
  by_cases hz : B z = 0
  · simp [hz]
  exact (hC z (subset_tsupport _ hz)).trans (le_abs_self _)

lemma compact_dx (h : HasCompactSupport B) : HasCompactSupport (dx B) := by
  refine HasCompactSupport.of_support_subset_isCompact h.isCompact ?_
  intro u hu
  by_contra hn
  apply hu;rw [dx,fderiv_of_notMem_tsupport ℝ hn];rfl

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakMask.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {B : Test} {n : ℕ}

def mask (n : ℕ) (B : Test) (u : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*u.2-1) * B u

lemma mask_flat (n : ℕ) (B : Test) : Flat (mask n B) := by
  refine ⟨((n:ℝ)+1)⁻¹, by positivity, ?_⟩
  intro u hu
  have hh : ((n:ℝ)+1)*u.2-1 ≤ 0 := by
    rw [sub_nonpos]
    have hn : 0 < (n:ℝ)+1 := by positivity
    exact (mul_le_mul_of_nonneg_left hu.le hn.le).trans (mul_inv_cancel₀ hn.ne').le
  rw [mask,smoothTransition.zero_of_nonpos hh,zero_mul]

lemma mask_smooth (n : ℕ) (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (mask n B) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (f := fun u : ℝ × ℝ => ((n:ℝ)+1)*u.2-1) (by fun_prop)).mul hB

lemma mask_compact (n : ℕ) (hk : HasCompactSupport B) : HasCompactSupport (mask n B) :=
  HasCompactSupport.mul_left
    (f := fun u : ℝ × ℝ => Real.smoothTransition (((n:ℝ)+1)*u.2-1)) hk

lemma mask_bound (n : ℕ) (B : Test) (u : ℝ × ℝ) : ‖mask n B u‖ ≤ ‖B u‖ := by
  rw [mask,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

lemma mask_eventually (B : Test) (u : ℝ × ℝ) (hu : 0 < u.2) :
    ∀ᶠ n in atTop, mask n B u = B u := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)*u.2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hu
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  change 2 ≤ ((n:ℝ)+1)*u.2 at hn
  rw [mask,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma dx_mask (n : ℕ) (hB : ContDiff ℝ ∞ B) : dx (mask n B) = mask n (dx B) := by
  ext ⟨x,s⟩
  exact (dx_eq ((mask_smooth n hB).differentiable (by simp)) x s).unique
    ((dx_eq (hB.differentiable (by simp)) x s).const_mul (Real.smoothTransition (((n:ℝ)+1)*s-1)))

lemma twice_eq (hB : ContDiff ℝ ∞ B) (x s : ℝ) :
    prim (prim B) (x,s) = ∫ t in (0:ℝ)..s, (s-t) * B (x,t) := by
  have hc : Continuous (fun t => B (x,t)) := hB.continuous.comp (by fun_prop)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => s-t) (v := fun t => prim B (x,t)) (u' := fun _ => -1)
    (fun t _ => (hasDerivAt_id' t).const_sub s)
    (fun t _ => by
      have hh := ds_eq ((prim_smooth hB).differentiable (by simp)) x t
      rw [ds_prim hB] at hh
      exact hh)
    (intervalIntegrable_const) (hc.intervalIntegrable 0 s)
  simpa [prim] using he.symm

lemma mask_integral (hB : ContDiff ℝ ∞ B) {w : ℝ → ℝ} (hw : Continuous w)
    (x s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n => ∫ t in (0:ℝ)..s, w t * mask n B (x,t)) atTop
      (𝓝 (∫ t in (0:ℝ)..s, w t * B (x,t))) := by
  simp only [intervalIntegral.integral_of_le hs]
  have hc : Continuous (fun t => w t * B (x,t)) := hw.mul (hB.continuous.comp (by fun_prop))
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w t * B (x,t)‖)
    (fun n => (hw.mul ((mask_smooth n hB).continuous.comp
      (show Continuous (fun t => (x,t)) by fun_prop))).aestronglyMeasurable)
    ((hc.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mask_bound _ _ _) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact tendsto_const_nhds.congr' ((mask_eventually B (x,t) ht.1).mono fun _ he => congrArg (w t * ·) he.symm)

lemma mask_prim_lim (hB : ContDiff ℝ ∞ B) (u : ℝ × ℝ) (hu : 0 ≤ u.2) :
    Tendsto (fun n => prim (mask n B) u) atTop (𝓝 (prim B u)) := by
  simpa only [prim,one_mul] using mask_integral hB (w := fun _ => 1) continuous_const u.1 u.2 hu

lemma mask_twice_lim (hB : ContDiff ℝ ∞ B) (u : ℝ × ℝ) (hu : 0 ≤ u.2) :
    Tendsto (fun n => prim (prim (mask n B)) u) atTop (𝓝 (prim (prim B) u)) := by
  rcases u with ⟨x,s⟩
  simp only [twice_eq hB,twice_eq (mask_smooth _ hB)]
  exact mask_integral hB (w := fun t => s-t) (by fun_prop) x s hu

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/Projected.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

def dev (q : ℂ[X]) (r x s v : ℝ) :=
  ((∫ θ in -π..π, angular (profile q r) x s v θ) - 2*π*profile q r x v) -
  ((∫ θ in -π..π, angular G x s v θ) - 2*π*G x v)

lemma Balanced.dev_cont (h : Balanced q r) (x s : ℝ) : Continuous (dev q r x s) :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont (profile_growth h.degree h.radius) x s) (-π) π).sub
      (continuous_const.mul (prof_cont h.radius q x))).sub
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont G_growth x s) (-π) π).sub (continuous_const.mul (G_cont x)))

lemma dev_eq (h : Balanced q r) (x s v : ℝ) :
    dev q r x s v = (∫ θ in (0:ℝ)..π, drift (profile q r) ∅ ∅ x s v θ +
      drift (profile q r) ∅ ∅ x s v (-θ)) - 2*π*(profile q r x v - G x v) := by
  have hg := profile_growth h.degree h.radius
  rw [drift_pair hg,dev]
  have he : drift (profile q r) ∅ ∅ x s v = fun θ =>
      angular (profile q r) x s v θ - angular G x s v θ := by
    funext θ
    simp [drift,moved,masked,angular]
  rw [he, intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
  ring

def projectedAvg (f : ℝ → ℝ) (x s : ℝ) := ∫ θ in (0:ℝ)..π, f (x+s*cos θ)

theorem Balanced.dev_int (h : Balanced q r) (x s : ℝ) :
    Integrable (dev q r x s) ∧ (∫ v, dev q r x s v) =
      2*projectedAvg (W (profile q r)) x s - 2*π*W (profile q r) x := by
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let g := profile q r
  let D := drift g ∅ ∅ x s
  let A (v θ : ℝ) := D v θ + D v (-θ)
  have hi : Integrable (Function.uncurry A) (volume.prod semis) :=
    (h.drift_int continuous_id isCompact_empty isCompact_empty x s).add
      (h.drift_int continuous_neg isCompact_empty isCompact_empty x s)
  have he (θ : ℝ) : (∫ v, D v θ) = W g (x+s*cos θ) := by
    have hh := moved_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty (s*sin θ)
    apply hh.2.trans
    have hu := (signed_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty).2
    simpa [g] using hu
  have hA (θ : ℝ) : (∫ v, A v θ) = 2*W g (x+s*cos θ) := by
    have hd (θ : ℝ) : Integrable (fun v => D v θ) := (moved_integral
      (prof_cont h.radius q (x+s*cos θ)) (h.integrable (x+s*cos θ))
      isCompact_empty isCompact_empty _).1
    unfold A
    rw [integral_add (hd θ) (hd (-θ)),he,he,cos_neg,two_mul]
  have heq : dev q r x s = fun v => (∫ θ, A v θ ∂semis) - 2*π*(g x v - G x v) := by
    funext v
    rw [dev_eq h,intervalIntegral.integral_of_le pi_pos.le]
    rfl
  rw [heq]
  have hI : Integrable (fun v => ∫ θ, A v θ ∂semis) := hi.integral_prod_left
  refine ⟨hI.sub ((h.integrable x).const_mul (2*π)),?_⟩
  erw [integral_sub hI ((h.integrable x).const_mul (2*π)),integral_const_mul,
    integral_integral_swap hi]
  simp_rw [hA,integral_const_mul,projectedAvg,intervalIntegral.integral_of_le pi_pos.le]
  rfl

lemma outer_mean (h : s+2 < x) (hs : 0 < s) (v : ℝ) :
    circleAverage slitGreen (xy x v) s = G x v := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have ht := Complex.abs_re_le_norm (xy x v-u)
  rw [Complex.sub_re,xy_re] at ht
  rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hs] at hu
  linarith [le_abs_self (x-u.re),le_abs_self u.re,hm.2]

lemma Balanced.dev_nn (h : Balanced q r) (hs : 0 < s)
    (ht : circleAverage slitGreen (xy x v) s = G x v) :
    0 ≤ dev q r x s v := by
  rw [dev_eq h]
  apply sub_nonneg.mpr
  simpa only [signedLine,masked,indicator_empty,Pi.zero_apply,add_zero,sub_zero]
    using drift_lower (I:=∅) h hs (fun _ => ht) ∅

lemma Balanced.outer_subavg (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x) :
    π*W (profile q r) x ≤ projectedAvg (W (profile q r)) x s := by
  have he : 0 ≤ ∫ v, dev q r x s v := integral_nonneg (fun v => h.dev_nn hs (outer_mean ht hs v))
  linarith [(h.dev_int x s).2]

theorem Balanced.boundary_strict (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x)
    (hz : xy x v ∈ body q r) (hu : xy (x+s) v ∉ body q r) :
    π*W (profile q r) x < projectedAvg (W (profile q r)) x s := by
  have hc : 0 < ∫ θ in -π..π, angular (profile q r) x s v θ := by
    refine intervalIntegral.integral_pos (by linarith [pi_pos])
      (angular_single (profile_growth h.degree h.radius) x s v).continuousOn
      (fun _ _ => prof_nn h.degree h.radius _ _) ⟨0,⟨by linarith [pi_pos],pi_pos.le⟩,?_⟩
    simpa [angular,profile] using green_pos h.degree h.radius hu
  have hd : 0 < dev q r x s v := by
    have hg : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
      (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (outer_mean ht hs v))
    rw [dev,hg,show profile q r x v = 0 from green_zero hz]
    linarith
  have he := integral_pos_of_integrable_nonneg_nonzero (h.dev_cont x s) (h.dev_int x s).1
    (fun v => h.dev_nn hs (outer_mean ht hs v)) hd.ne'
  linarith [(h.dev_int x s).2]

end Split509

end
end
/-! ### Upstream module `Proof509/Chord.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

lemma projected_quad (hw : Continuous w) (x s c d f : ℝ)
    (ht : ∀ t : ℝ, |t| ≤ 1 → w (x+s*t) ≤ c + d*t + f*t^2) :
    projectedAvg w x s ≤ π*c + π*f/2 := by
  let v (θ : ℝ) := c + d*cos θ + f*(cos θ)^2
  have h : (∫ θ in (0:ℝ)..π, v θ) = π*c + π*f/2 := by
    unfold v
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
    · simp [smul_eq_mul];ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  rw [← h]
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold v;fun_prop) _ _)
  exact fun θ _ => ht _ (abs_cos_le_one θ)

lemma Balanced.outer_chord (h : Balanced q r) (ha : 2 ≤ a)
    (hx : x ∈ Icc a u) {c : ℝ}
    (h1 : W (profile q r) a ≤ c + d*a) (h2 : W (profile q r) u ≤ c+d*u) :
    W (profile q r) x ≤ c + d*x := by
  let w := W (profile q r)
  have hc : Continuous w := h.W_cont
  by_contra! h'
  change c+d*x < w x at h'
  change w a ≤ _ at h1
  change w u ≤ _ at h2
  have hx1 : a < x := lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have hx2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  obtain ⟨e,he,he'⟩ := exists_between (div_pos (sub_pos.mpr h')
    (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)))
  rw [lt_div_iff₀ (by nlinarith : 0 < (x-a)*(u-x))] at he'
  let H (z : ℝ) := w z - (c+d*z) - e*((z-a)*(u-z))
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (show Continuous H by unfold H;fun_prop).continuousOn
  have hh : 0 < H z := (show 0 < H x by unfold H;linarith).trans_le (hz' hx)
  have hz1 : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; unfold H at hh; nlinarith)
  have hz2 : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; unfold H at hh; nlinarith)
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
  have hs1 := (lt_min_iff.mp hb).1
  have hs2 := (lt_min_iff.mp hb).2
  have hu := projected_quad hc z s (w z) ((d+e*(a+u-2*z))*s) (-e*s^2) (by
    intro t ht
    have hh := abs_le.mp ht
    have hv : z+s*t ∈ Icc a u :=
      ⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩
    have he := hz' hv
    change H (z+s*t) ≤ H z at he
    unfold H at he
    linarith)
  have hl : π*w z ≤ projectedAvg w z s := h.outer_subavg hs (by linarith)
  linarith [mul_pos (mul_pos pi_pos he) (sq_pos_of_pos hs)]

lemma Balanced.outer_nonneg (h : Balanced q r) (hx : 2 ≤ x) : 0 ≤ W (profile q r) x := by
  let w := W (profile q r)
  have hh : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  by_contra! hx'
  change w x < 0 at hx'
  obtain ⟨z,hz,hz'⟩ := ((hh.eventually (lt_mem_nhds (show w x/2 < 0 by linarith))).and
    (eventually_gt_atTop x)).exists
  obtain ⟨u,hu,hu'⟩ := ((hh.eventually (gt_mem_nhds (show 0 < -w x/2 by linarith))).and
    (eventually_gt_atTop (4*z-3*x))).exists
  let d := (-w x)/(2*(z-x))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have he : d*(2*(z-x)) = -w x := div_mul_cancel₀ _ (by linarith)
  have hc : w z ≤ (w x-d*x) + d*z :=
    h.outer_chord (u:=u) (d:=d) (c:=w x-d*x) hx ⟨hz'.le,by linarith⟩ (by change w x ≤ _;linarith)
      (by change w u ≤ _; nlinarith [mul_lt_mul_of_pos_left hu' hd])
  linarith

theorem Balanced.W_positive (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ x, 0 < W (profile q r) x := by
  obtain ⟨u,hu,hmax⟩ := (body_compact h.degree r).exists_isMaxOn ⟨z,hz⟩ Complex.continuous_re.continuousOn
  have hU : 2 < u.re := hx.trans_le (hmax hz)
  obtain ⟨s,hs,hs'⟩ := exists_between (sub_pos.mpr hU)
  have ht := h.boundary_strict (v:=u.im) hs (by linarith : s+2 < u.re)
    (by simpa [xy] using hu) (by
      intro hh
      have hh' : (xy (u.re+s) u.im).re ≤ u.re := hmax hh
      rw [xy_re] at hh'
      linarith)
  by_contra! h'
  have hl := projected_quad h.W_cont u.re s 0 0 0 (fun t _ => by simpa using h' (u.re+s*t))
  linarith [mul_nonneg pi_pos.le (h.outer_nonneg hU.le)]

end Split509

end
end
/-! ### Upstream module `Proof509/Normalized.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {p ε : ℝ}

lemma Balanced.dev_bound (h : Balanced q r) (hs : 0 < s) {ε : ℝ}
    (ht : ∀ v θ : ℝ, |v| ≤ s → G (x+s*cos θ) (v+s*sin θ) ≤ ε) :
    π*W (profile q r) x - 2*π*s*ε ≤ projectedAvg (W (profile q r)) x s := by
  let c := -(2*π*ε)
  have he : (∫ v, (Icc (-s) s).indicator (fun _ => c) v) ≤ ∫ v, dev q r x s v := by
    have hc : IntegrableOn (fun _ => c) (Icc (-s) s) := integrableOn_const measure_Icc_lt_top.ne
    refine integral_mono (hc.integrable_indicator measurableSet_Icc) (h.dev_int x s).1 ?_
    intro v
    by_cases hv : v ∈ Icc (-s) s
    · rw [indicator_of_mem hv]
      have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ :=
        (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
          (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
      have h2 : (∫ θ in -π..π, angular G x s v θ) ≤ ∫ _ in -π..π, ε :=
        intervalIntegral.integral_mono_on (by linarith [pi_pos]) (angular_int G_growth x s v)
          intervalIntegrable_const (fun θ _ => ht v θ (abs_le.mpr hv))
      rw [intervalIntegral.integral_const,smul_eq_mul] at h2
      unfold c dev
      linarith [mul_nonneg pi_pos.le (G_nonneg x v)]
    · rw [indicator_of_notMem hv]
      apply h.dev_nn hs
      exact slit_mean (by
        rw [abs_of_pos hs,xy_im];exact lt_of_not_ge (fun hh => hv (abs_le.mp hh)))
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    volume_real_Icc_of_le (by linarith),(h.dev_int x s).2] at he
  unfold c at he
  linarith

lemma Balanced.exclude_right (h : Balanced q r) (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p)
    (hp : 0 < W (profile q r) p) : p < 2 := by
  let w := W (profile q r)
  by_contra! h'
  have ht : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  obtain ⟨u,hu,hu'⟩ := ((ht.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop p)).exists
  let c := (w p - w u)/(u-p)
  have hc : 0 < c := div_pos (sub_pos.mpr hu) (by linarith)
  have he : c*(u-p) = w p - w u := div_mul_cancel₀ _ (by linarith)
  obtain ⟨δ,hδ,hb⟩ : ∃ δ > 0, ∀ s, 0 < s → s < δ →
      π*w p - 2*π*s*(c/16) ≤ projectedAvg w p s := by
    rcases h'.eq_or_lt with he|hl
    · subst p
      have h0 : slitGreen 2 = 0 := (slit_zero _).mpr (by norm_num [slit])
      obtain ⟨b,hb,hb'⟩ := Metric.continuousAt_iff.mp
        (slit_continuous.continuousAt (x:=(2:ℂ))) (c/16) (by positivity)
      refine ⟨b/2,by positivity,?_⟩
      intro s hs hs'
      apply h.dev_bound hs
      intro v θ hv
      have hd : dist (circleMap (xy 2 v) s θ) 2 < b := by
        have h1 : dist (circleMap (xy 2 v) s θ) (xy 2 v) = s :=
          (circleMap_mem_sphere _ hs.le θ)
        have h2 : dist (xy 2 v) 2 = |v| := by
          rw [dist_eq_norm,xy,show (↑(2:ℝ) : ℂ) = 2 by norm_num,add_comm,add_sub_cancel_right,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
        exact (dist_triangle _ (xy 2 v) _).trans_lt (by linarith)
      have := hb' hd
      rw [circle_xy,h0,_root_.dist_zero_right,Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this.le
    · refine ⟨p-2,by linarith,?_⟩
      intro s hs hδ
      exact (sub_le_self _ (by positivity)).trans (h.outer_subavg hs (by linarith))
  obtain ⟨s,hs,hb'⟩ := exists_between (lt_min hδ (sub_pos.mpr hu'))
  have hs' := (lt_min_iff.mp hb').2
  have hh := projected_quad h.W_cont p s (w p) (-c*s/2) (-c*s/2) (by
    intro t ht
    have ht' := abs_le.mp ht
    change w (p+s*t) ≤ _
    rcases le_total t 0 with hx|hx
    · have h1 : w (p+s*t) ≤ w p := hm _
      have h2 : t+t^2 ≤ 0 := by nlinarith [ht'.1]
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hs).le h2]
    · have h1 : p+s*t ∈ Icc p u := ⟨by nlinarith,by nlinarith [ht'.2]⟩
      have h2 : w (p+s*t) ≤ (w p+c*p) + (-c)*(p+s*t) :=
        h.outer_chord h' h1 (by change w p ≤ _;linarith) (by change w u ≤ _;linarith)
      have h3 : t^2 ≤ t := by nlinarith [ht'.2]
      linarith [mul_le_mul_of_nonneg_left h3 (mul_pos hc hs).le])
  change projectedAvg w p s ≤ _ at hh
  linarith [hb s hs (lt_min_iff.mp hb').1,mul_pos (mul_pos pi_pos hc) hs]

lemma Balanced.star (h : Balanced q r) (hp : 0 < W (profile q r) p)
    (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p) : StarInput (profile q r) p where
  positive := hp
  maximum := hm
  integrable := h.integrable
  mean := h.star_mean
  cont := star_cont h.degree h.radius h.W_cont
  tail := h.star_tail hp

theorem Balanced.star_exists (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ p < 2, StarInput (profile q r) p := by
  obtain ⟨x,hx⟩ := h.W_positive hz hx
  let w := W (profile q r)
  have hc : IsCompact {t | w x ≤ w t} := by
    refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const h.W_cont,?_⟩
    rw [isBounded_def]
    exact (h.W_zero.eventually (gt_mem_nhds hx)).mono (fun t ht => not_le.mpr ht)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn ⟨x,(le_refl (w x))⟩ h.W_cont.continuousOn
  have hh (t : ℝ) : w t ≤ w p := by
    rcases le_total (w x) (w t) with h|h
    · exact hm (show t ∈ {t | w x ≤ w t} from h)
    · exact h.trans hp
  exact ⟨p,h.exclude_right hh (hx.trans_le hp),h.star (hx.trans_le hp) hh⟩

lemma pulled_reflect (q : ℂ[X]) (o w : ℂ) (r x : ℝ) :
    W (profile (pulled q o (-w)) r) x = W (profile (pulled q o w) r) (-x) := by
  have he (v : ℝ) : xy (-x) (-v) = -xy x v := by
    apply Complex.ext <;> simp
  unfold W
  conv_rhs => rw [←integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with v
  have hg : G (-x) (-v) = G x v := by
    rw [G,G,he,slitGreen,slitGreen,major,major,
      show -xy x v+2 = -(xy x v-2) by ring, show -xy x v-2 = -(xy x v+2) by ring,
      norm_neg,norm_neg,add_comm]
  rw [hg,profile,profile,green,green,he]
  by_cases hw : w = 0
  · simp [hw,pulled]
  · rw [pulled_degree hw,pulled_degree (neg_ne_zero.mpr hw)]
    simp [pulled,eval_comp]

theorem normalized_split (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    (∃ o, body q r ⊆ closedBall o (2*r)) ∨
    ∃ (o w : ℂ) (p : ℝ), ‖w‖ = r ∧ -2 < p ∧ p < 2 ∧
      Balanced (pulled q o w) r ∧ Balanced (pulled q o (-w)) r ∧
      StarInput (profile (pulled q o w) r) p ∧ StarInput (profile (pulled q o (-w)) r) (-p) := by
  let o := centroid q
  by_cases hc : body q r ⊆ closedBall o (2*r)
  · exact Or.inl ⟨o,hc⟩
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hc
  rw [mem_closedBall,dist_eq_norm,not_le] at hz'
  have hu : 0 < ‖z-o‖ := by linarith
  let w : ℂ := (z-o)/↑‖z-o‖*r
  have hw : ‖w‖ = r := by
    unfold w
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
      div_self hu.ne',one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have h1 : Balanced (pulled q o w) r := hw ▸ pulled_balanced hm hn hw'
  have h2 : Balanced (pulled q o (-w)) r := by
    have := pulled_balanced hm hn (neg_ne_zero.mpr hw')
    rwa [norm_neg,hw] at this
  have hρ : 2 < ((z-o)/w).re := by
    have he : (z-o)/w = ↑(‖z-o‖/r : ℝ) := by
      have h := norm_pos_iff.mp hu
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have ht : (↑‖z-o‖ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      unfold w
      push_cast
      field_simp
    rw [he,Complex.ofReal_re,lt_div_iff₀ hr]
    exact hz'
  obtain ⟨p,hp,hs⟩ := h1.star_exists ((pulled_body hw').mpr hz) hρ
  have hn' : 0 < W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,neg_neg];exact hs.positive
  have hh (t : ℝ) : W (profile (pulled q o (-w)) r) t ≤ W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,pulled_reflect,neg_neg];exact hs.maximum _
  exact Or.inr ⟨o,w,p,hw,by linarith [h2.exclude_right hh hn'],hp,h1,h2,hs,h2.star hn' hh⟩
end Split509

end
end
/-! ### Upstream module `Proof509/LocalTrial.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

lemma lip_piece (hc : IsClosed E) (hf : LocallyLipschitzOn E f) (z : ℂ) :
    ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (ball z r ∩ E) := by
  by_cases hz : z ∈ E
  · obtain ⟨K,t,ht,hk⟩ := hf hz
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhdsWithin_iff.mp ht
    exact ⟨K,r,hr,hk.mono hu⟩
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hz)
  exact ⟨0,r,hr,LipschitzOnWith.of_dist_le_mul fun _ hv => False.elim (hu hv.1 hv.2)⟩

lemma lip_glue (h₁ : IsClosed E₁) (h₂ : IsClosed E₂) (hu : ∀ z, z ∈ E₁ ∨ z ∈ E₂)
    (hf₁ : LocallyLipschitzOn E₁ f) (hf₂ : LocallyLipschitzOn E₂ f) : LocallyLipschitz f := by
  intro z
  obtain ⟨K₁,r₁,hr₁,hl₁⟩ := lip_piece h₁ hf₁ z
  obtain ⟨K₂,r₂,hr₂,hl₂⟩ := lip_piece h₂ hf₂ z
  let K := max K₁ K₂
  let R := min r₁ r₂
  let S := ball z R
  have he : LipschitzOnWith K f (S ∩ E₁) := (hl₁.weaken (le_max_left _ K₂)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_left _ _) h.1,h.2⟩)
  have ht : LipschitzOnWith K f (S ∩ E₂) := (hl₂.weaken (le_max_right K₁ _)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_right _ _) h.1,h.2⟩)
  have hcross (u v : ℂ) (hx : u ∈ S) (hy : v ∈ S) (hu₁ : u ∈ E₁) (hv₂ : v ∈ E₂) :
      dist (f u) (f v) ≤ (K:ℝ) * dist u v := by
    obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) u v).isPreconnected
      E₁ E₂ h₁ h₂ (fun t _ => hu t) ⟨u,left_mem_segment ℝ _ _,hu₁⟩ ⟨v,right_mem_segment ℝ _ _,hv₂⟩
    have hw' : w ∈ S := (convex_ball z R).segment_subset hx hy hw
    have hd : dist u w + dist w v = dist u v := by
      obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
      have h₀ : u - (a • u + b • v) = b • (u-v) := by
        rw [smul_sub]
        have hu : a • u + b • u = u := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) -hu
      have h₁ : a • u + b • v - v = a • (u-v) := by
        rw [smul_sub]
        have hv : a • v + b • v = v := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) hv
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,h₀,h₁,norm_smul,norm_smul,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,←add_mul,add_comm b,hab,one_mul]
    exact (dist_triangle _ (f w) _).trans ((add_le_add
      (he.dist_le_mul u ⟨hx,hu₁⟩ w ⟨hw',hw₁⟩)
      (ht.dist_le_mul w ⟨hw',hw₂⟩ v ⟨hy,hv₂⟩)).trans_eq (by rw [←mul_add,hd]))
  refine ⟨K,S,ball_mem_nhds _ (lt_min hr₁ hr₂),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hx v hy
  rcases hu u with h1|h1 <;> rcases hu v with h2|h2
  · exact he.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩
  · exact hcross u v hx hy h1 h2
  · rw [dist_comm,dist_comm u]; exact hcross v u hy hx h2 h1
  · exact ht.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩

lemma green_local_lipschitz (q : ℂ[X]) (hr : 0 < r) : LocallyLipschitz (green q r) := by
  let A (z : ℂ) := max (r^q.natDegree) ‖q.eval z‖
  let B (t : ℝ) := (q.natDegree:ℝ)⁻¹*(log t - log (r^q.natDegree))
  have hq : LocallyLipschitz (fun z => q.eval z) := fun z =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).contDiffAt.exists_lipschitzOnWith
  have hc : LocallyLipschitz (fun _ : ℂ => r^q.natDegree) :=
    fun z => (contDiffAt_const (𝕜:=ℝ) (x:=z)).exists_lipschitzOnWith
  have hA : LocallyLipschitz A := hc.max (lipschitzWith_one_norm.locallyLipschitz.comp hq)
  intro z
  have hz : 0 < A z := (pow_pos hr q.natDegree).trans_le (le_max_left _ _)
  have hB : ContDiffAt ℝ 1 B (A z) := by
    exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hz.ne').sub contDiffAt_const)
  obtain ⟨K,t,ht,hk⟩ := hB.exists_lipschitzOnWith
  obtain ⟨L,u,hu,hl⟩ := hA z
  exact ⟨K*L,u ∩ A ⁻¹' t,inter_mem hu (hA.continuous.continuousAt.preimage_mem_nhds ht),
    hk.comp (hl.mono inter_subset_left) (fun _ h => h.2)⟩

lemma lip_smooth_region {V : Set (ℝ × ℝ)} {φ : ℂ → ℝ × ℝ} {M : ℝ × ℝ → ℝ}
    (hφ : LocallyLipschitz φ) (hV : MapsTo φ E V)
    (h : ∀ z ∈ E, ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (φ z) ∧
      ∀ᶠ u in 𝓝 (φ z), u ∈ V → M u = f u) :
    LocallyLipschitzOn E (M ∘ φ) := by
  intro z hz
  obtain ⟨f,hf,he⟩ := h z hz
  obtain ⟨L,u,hu,hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨K,t,ht,hK⟩ := hφ z
  let W := {u | u ∈ V → M u = f u}
  have hw : W ∈ 𝓝 (φ z) := he
  let S := (t ∩ φ ⁻¹' (u ∩ W)) ∩ E
  have hs : S ∈ 𝓝[E] z := by
    unfold S;rw [inter_comm]
    exact inter_mem_nhdsWithin E (inter_mem ht (hφ.continuous.continuousAt.preimage_mem_nhds (inter_mem hu hw)))
  have hb : LipschitzOnWith (L*K) (f ∘ φ) S :=
    hL.comp (hK.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2.1)
  have heq (x : ℂ) (hx : x ∈ S) : (M ∘ φ) x = (f ∘ φ) x := hx.1.2.2 (hV hx.2)
  refine ⟨L*K,S,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  exact hb.dist_le_mul x hx y hy

lemma trial_local_from_lower (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (lower : ∀ x s, 0 ≤ s → s ≤ b x → 2 ≤ |x| →
      ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (x,s) ∧
        ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ b u.1 → F p u.1 u.2 = f u) :
    LocallyLipschitz (trialC q r p) := by
  let φ (z : ℂ) := (z.re, green q r z)
  let M (u : ℝ × ℝ) := F p u.1 u.2
  have hφ : LocallyLipschitz φ :=
    Complex.reCLM.lipschitz.locallyLipschitz.prodMk (green_local_lipschitz q h.radius)
  have hb : Continuous b := G_growth.cont.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  let E₁ : Set ℂ := {z | b z.re ≤ green q r z}
  let E₂ : Set ℂ := {z | 2 ≤ |z.re| ∧ green q r z ≤ b z.re}
  have h₁ : IsClosed E₁ := isClosed_le (hb.comp Complex.continuous_re) (green_continuous q h.radius)
  have h₂ : IsClosed E₂ := (isClosed_le continuous_const Complex.continuous_re.abs).inter
    (isClosed_le (green_continuous q h.radius) (hb.comp Complex.continuous_re))
  have hg (z : ℂ) : 0 ≤ green q r z := by
    simpa [profile,to_plane] using prof_nn h.degree h.radius z.re z.im
  refine lip_glue (f:=M ∘ φ) h₁ h₂ ?_ ?_ ?_
  · intro z
    rcases le_total (b z.re) (green q r z) with ht|ht
    · exact Or.inl ht
    rcases le_or_gt 2 |z.re| with hu|hu
    · exact Or.inr ⟨hu,ht⟩
    have h0 : b z.re = 0 := (slit_zero _).mpr (by simp [slit,hu.le])
    exact Or.inl (h0.le.trans (hg z))
  · apply lip_smooth_region (V:={u | b u.1 ≤ u.2}) hφ (fun _ hz => hz)
    intro z hz
    have he : z.re ≠ p ∨ green q r z ≠ 0 := by
      by_cases hh : z.re = p
      · right
        apply (green_pos h.degree h.radius _).ne'
        have ht := gap h.degree h.radius hs z.im
        rwa [← hh,to_plane] at ht
      exact Or.inl hh
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hz he
    exact ⟨f,hf.of_le le_top,he⟩
  · apply lip_smooth_region (E:=E₂) (V:={u | 2 ≤ |u.1| ∧ 0 ≤ u.2 ∧ u.2 ≤ b u.1}) hφ (fun z hz => ⟨hz.1,hg z,hz.2⟩)
    intro z hz
    obtain ⟨f,hf,he⟩ := lower z.re (green q r z) (hg z) hz.2 hz.1
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with u hu
    exact fun h => hu h.1 h.2.1 h.2.2

end Split509

end
end
/-! ### Upstream module `Proof509/RegLower.lean` -/

section

/-!
The quotient U(x,0)/b(x) has a smooth extension through the common endpoint −2.
Use the compact integral for arsinh(√a)/√a rather than dividing Puiseux series.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace Split509
variable {p x s a : ℝ}

def arcNorm (a : ℝ) := ∫ t in Icc (0:ℝ) 1, (√(1+a*t^2))⁻¹

lemma arcNorm_smooth (ha : 0 ≤ a) : ContDiffAt ℝ ∞ arcNorm a := by
  refine Chart.integral_smooth (f := fun z : ℝ × ℝ => (√(1+z.1*z.2^2))⁻¹) isCompact_Icc ?_
  intro t _
  fun_prop (disch := dsimp; positivity)

lemma arcNorm_running {u : ℝ} (hu : 0 ≤ u) : sinh u * arcNorm ((sinh u)^2) = u := by
  let f := fun t => log (sinh u*t + √(1+(sinh u)^2*t^2))
  let f' := fun t => sinh u * (√(1+(sinh u)^2*t^2))⁻¹
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hu' := sinh_nonneg_iff.mpr hu
    have ht' := ht.1
    have hs : 0 < 1+(sinh u)^2*t^2 := by positivity
    have hf := ((hasDerivAt_id' t).const_mul (sinh u)).add
      (((((hasDerivAt_id' t).pow 2).const_mul ((sinh u)^2)).const_add 1).sqrt hs.ne')
    have hne : 0 < sinh u*t + √(1+(sinh u)^2*t^2) := by positivity
    convert! hf.log hne.ne' using 1
    dsimp [f']
    have hr := Real.sqrt_pos.mpr hs
    field_simp
    ring
  have hi : IntervalIntegrable f' volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f'
    fun_prop (disch := intro; positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [arcNorm,integral_Icc_eq_integral_Ioc,← integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,he]
  simp [f, ← cosh_sq',Real.sqrt_sq (cosh_pos u).le,sinh_add_cosh]

lemma arcNorm_ne (ha : 0 ≤ a) : arcNorm a ≠ 0 := by
  let t := arcosh (1+2*a)
  have ht := arcosh_nonneg (show 1 ≤ 1+2*a by linarith)
  have he : sinh (t/2)^2 = a := by
    have hu := cosh_two_mul (t/2)
    rw [show 2*(t/2) = t by ring,cosh_sq] at hu
    linarith [show cosh t = 1+2*a from cosh_arcosh (by linarith)]
  have hu := arcNorm_running (u := t/2) (by linarith)
  rw [he] at hu
  intro h
  rw [h,mul_zero] at hu
  rw [← hu] at he
  rw [← he] at h
  norm_num [arcNorm] at h

def leftParam (x : ℝ) := -(x+2)/4
def leftSlope (p x : ℝ) :=
  √(4/(p+2)) * arcNorm ((4/(p+2))*leftParam x) / arcNorm (leftParam x)

lemma leftSlope_smooth (hp : -2 < p) (hx : x ≤ -2) : ContDiffAt ℝ ∞ (leftSlope p) x := by
  have ha : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hk : 0 < 4/(p+2) := div_pos (by norm_num) (by linarith)
  have ht : ContDiffAt ℝ ∞ leftParam x := by unfold leftParam; fun_prop
  exact ContDiffAt.div (contDiffAt_const.mul
    ((arcNorm_smooth (mul_nonneg hk.le ha)).fun_comp x (f := fun u => 4/(p+2) * leftParam u) (contDiffAt_const.mul ht)))
    ((arcNorm_smooth ha).fun_comp x (f := leftParam) ht) (arcNorm_ne ha)

lemma sinh_half_sq (u : ℝ) : sinh (u/2)^2 = (cosh u-1)/2 := by
  have hu := cosh_two_mul (u/2)
  rw [show 2*(u/2) = u by ring,cosh_sq] at hu
  linarith

lemma b_left (hx : x ≤ -2) : b x = arcosh (-x/2) := by
  rw [b,G,slitGreen,major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-2 ≤ 0)]
  congr 1;ring

lemma U_left (hp : -2 < p) (hx : x ≤ -2) :
    U p x 0 = arcosh (1+2*((4/(p+2))*leftParam x)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-p ≤ 0)]
  have he : 0 < p+2 := by linarith
  congr 1;unfold leftParam;field_simp;ring

lemma U_slope (hp : -2 < p) (hx : x ≤ -2) : U p x 0 = b x * leftSlope p x := by
  let k := 4/(p+2)
  have hk : 0 < k := div_pos (by norm_num) (by linarith)
  have ht : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hu : 0 ≤ U p x 0 / 2 := by
    rw [U_left hp hx]
    exact div_nonneg (arcosh_nonneg (by linarith [mul_nonneg hk.le ht])) (by norm_num)
  have hb : 0 ≤ b x / 2 := div_nonneg (G_nonneg x 0) (by norm_num)
  have h₁ : sinh (U p x 0 /2)^2 = k * leftParam x := by
    rw [sinh_half_sq,U_left hp hx,cosh_arcosh (by linarith [mul_nonneg hk.le ht])]
    unfold k;ring
  have h₂ : sinh (b x /2)^2 = leftParam x := by
    rw [sinh_half_sq,b_left hx,cosh_arcosh (by linarith),leftParam]
    ring
  have h₃ : sinh (U p x 0 /2) = √k * sinh (b x /2) := by
    rw [← sq_eq_sq₀ (sinh_nonneg_iff.mpr hu)
      (mul_nonneg (sqrt_nonneg _) (sinh_nonneg_iff.mpr hb)), mul_pow, h₁,h₂,sq_sqrt hk.le]
  have h₄ := arcNorm_running hu
  have h₅ := arcNorm_running hb
  rw [h₁,h₃] at h₄
  rw [h₂] at h₅
  have hn := arcNorm_ne ht
  change U p x 0 = b x * (√k * arcNorm (k*leftParam x) / arcNorm (leftParam x))
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination -2 * arcNorm (leftParam x) * h₄ + 2 * √k * arcNorm (k*leftParam x) * h₅

lemma F_left (hp : -2 < p) (hx : x ≤ -2) (hs : 0 ≤ s) (hu : s ≤ b x) :
    F p x s = s * leftSlope p x := by
  rcases eq_or_lt_of_le hu with h|h
  · rw [h, show b x = G x 0 from rfl, transplant_slit,U_slope hp hx];rfl
  have hb : 0 < b x := hs.trans_lt h
  have ht : x < -2 := lt_of_le_of_ne hx (by
    rintro rfl
    have hh := b_left le_rfl
    norm_num at hh
    exact hb.ne' hh)
  rw [F,if_neg (not_le.mpr h),if_pos ht,U_slope hp hx]
  field_simp

lemma U_right (hp' : p < 2) (hx : 2 ≤ x) :
    U p x 0 = arcosh ((2*x+2-p)/(p+2)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x - -2),abs_of_nonneg (by linarith : 0 ≤ x-p)]
  congr 1;ring

lemma F_right (hp' : p < 2) (hx : 2 ≤ x) (hu : s ≤ b x) :
    F p x s = arcosh ((2*x+2-p)/(p+2)) := by
  rw [← U_right hp' hx]
  rcases eq_or_lt_of_le hu with h|h
  · rw [h,b,transplant_slit]
  rw [F,if_neg (not_le.mpr h),if_neg (by linarith : ¬ x < -2)]

theorem F_lower_extension (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |z.1| → 0 ≤ z.2 → z.2 ≤ b z.1 → F p z.1 z.2 = f z := by
  rcases le_abs'.mp hx with h|h
  · refine ⟨fun z => z.2 * leftSlope p z.1,contDiffAt_snd.mul
      ((leftSlope_smooth hp h).fun_comp (x,s) (f := Prod.fst) contDiffAt_fst),?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show x < 2 by linarith))]
      with z hz hx' hs hu
    exact F_left hp ((le_abs'.mp hx').resolve_right (not_le.mpr hz)) hs hu
  · have hh : 1 < (2*x+2-p)/(p+2) := (lt_div_iff₀ (by linarith : 0 < p+2)).mpr (by linarith)
    refine ⟨fun z => arcosh ((2*z.1+2-p)/(p+2)),(contDiffAt_arcosh hh).fun_comp
      (x,s) (f := fun z : ℝ × ℝ => (2*z.1+2-p)/(p+2)) (by fun_prop),?_⟩
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show -2 < x by linarith))]
      with z hz hx' _ hu
    exact F_right hp' ((le_abs'.mp hx').resolve_left (not_le.mpr hz)) hu

end Split509

end
end
/-! ### Upstream module `Proof509/LocalTransfer.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {S : Set ℂ} {o w₀ : ℂ} {T B H : ℝ} {v u₀ : ℂ → ℝ} {L : ℝ≥0}

lemma pairing_local (hv : EqOn v u₀ (closedBall 0 T)) (hu : LipschitzWith L u₀) :
    pairing (planeOf v) (planeOf v) T = energyBall u₀ T := by
  rw [← ball_pairing hu,pairing,pairing]
  apply setIntegral_congr_fun
  · exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy;fun_prop) continuous_const).measurableSet
  intro z hz
  have he : v =ᶠ[𝓝 (xy z.1 z.2)] u₀ := by
    have hh : xy z.1 z.2 ∈ ball (0:ℂ) T := by rw [mem_ball,_root_.dist_zero_right];exact hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact hv (ball_subset_closedBall hw)
  have h1 : (fun x => planeOf v x z.2) =ᶠ[𝓝 z.1] (fun x => planeOf u₀ x z.2) :=
    he.comp_tendsto (show Continuous (fun x => xy x z.2) by unfold xy;fun_prop).continuousAt
  have h2 : planeOf v z.1 =ᶠ[𝓝 z.2] planeOf u₀ z.1 :=
    he.comp_tendsto (xy_cont z.1).continuousAt
  rw [dotGrad,dotGrad,h1.deriv_eq,h2.deriv_eq]

variable {u : ℂ}
lemma large_local (hv : LipschitzWith L v) (hu : ‖u‖ ≤ B)
    (hd : 0 < d) (ht : 2*B + H ≤ T) (ht' : 2*B + 2*B/d < T)
    (hinf : ∀ z, ‖z‖ ≤ T → H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) :
    log T - log a - 2*d ≤ circleAverage v u (T-B) := by
  have hb : 0 ≤ B := (norm_nonneg u).trans hu
  have hp : 0 < T - 2*B := by linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
  have h := log_tangent (show 0 < T by linarith) hp
  have hx : (T - (T-2*B))/(T-2*B) ≤ d := by
    rw [div_le_iff₀ hp]
    have := (div_lt_iff₀ hd).mp (show 2*B/d < T - 2*B by linarith)
    linarith
  have hr : 0 < T-B := by linarith
  rw [← circleAverage_const (log T - log a - 2*d) u (T-B)]
  refine circleAverage_mono (circleIntegrable_const _ _ _)
    (hv.continuous.continuousOn.circleIntegrable hr.le) ?_
  intro z hz
  rw [mem_sphere,abs_of_pos hr,dist_eq_norm] at hz
  have hz' : T-2*B ≤ ‖z‖ := by linarith [norm_sub_le z u]
  have hlog := log_le_log hp hz'
  have hzu : ‖z‖ ≤ T := by linarith [norm_le_norm_sub_add z u]
  linarith [hinf z hzu (by linarith)]

/-- A trial may depend on the target accuracy. It only has to be small on the
compact set and have the correct lower bound at infinity. Its energy may be
bounded on an arbitrary unbounded sequence of balls. -/
theorem cap_upper_local (hc : IsCompact S) (o w : ℂ) (hw : 0 < ‖w‖) (ha : 0 < a)
    (h : ∀ d : ℝ, 0 < d → ∃ (v : ℂ → ℝ) (H : ℝ), LocallyLipschitz v ∧
      (∀ z ∈ S, v ((z-o)/w) ≤ d) ∧
      (∀ z, H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) ∧
      ∃ᶠ T in atTop, pairing (planeOf v) (planeOf v) T ≤ 2*π*(log T - log a + d)) :
    cap S ≤ ‖w‖ * a := by
  rcases S.eq_empty_or_nonempty with h0|hne
  · subst S
    refine le_trans (b := 0) ?_ (mul_pos hw ha).le
    exact csInf_le (show BddBelow (scales ∅) from ⟨0,fun _ h => h.1⟩)
      ⟨le_rfl,Polynomial.X,Polynomial.monic_X, by simp, by simp⟩
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fun z => (z-o)/w) (by fun_prop)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ hne.choose_spec)
  apply cap_from_circleEnergy ha hne o w hw
  intro δ hδ
  let d := δ / 9
  have hd : 0 < d := by unfold d; positivity

  obtain ⟨f,H,hf,hz,hinf,hen⟩ := h d hd
  obtain ⟨T,ht,ht₁,ht₂,ht₃⟩ := (hen.and_eventually ((eventually_ge_atTop (2*B+H)).and
    ((eventually_gt_atTop (2*B+2*B/d)).and (eventually_ge_atTop (1+3*B))))).exists
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0:ℂ) T)
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local heq hv] at ht
  let ε := min 1 (d/(L+1))
  have he : 0 < ε := by unfold ε;positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hs : L*ε ≤ d := by
    have hh := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp (min_le_right (1:ℝ) (d/(L+1)))
    change ε*(L+1) ≤ d at hh
    linarith
  have hinf' (z : ℂ) (h1 : ‖z‖ ≤ T) (h2 : H ≤ ‖z‖) : log ‖z‖ - log a - d ≤ v z := by
    rw [←heq (show z ∈ closedBall (0:ℂ) T by rwa [mem_closedBall,_root_.dist_zero_right])]
    exact hinf z h2
  have hz' (z : ℂ) (h : z ∈ S) : v ((z-o)/w) ≤ d := by
    rw [← heq (show (z-o)/w ∈ closedBall (0:ℂ) T by
      rw [mem_closedBall,_root_.dist_zero_right]
      linarith [hB z h])]
    exact hz z h
  refine ⟨ε,he,?_⟩
  intro n hn z hz''
  have hu (i : Fin n) : ‖(z i-o)/w‖ ≤ B := hB _ (hz'' i)
  have hav (i : Fin n) : log T - log a - 4*d ≤
      circleAverage v ((z i-o)/w) (T-B) - circleAverage v ((z i-o)/w) ε := by
    linarith [large_local hv (hu i) hd ht₁ ht₂ hinf',small_average hv he (hz' _ (hz'' i)) hs]
  have hr : ε + 2*B ≤ T-B := by linarith
  have ht' : energyBall v (T-B+B) ≤ 2*π*(log T - log a + d) := by rwa [sub_add_cancel]
  have hlog := log_le_log (show 0 < T-B by linarith) (show T-B ≤ T by linarith)
  refine (finite_comparison hv he hb hr hn (fun i => (z i-o)/w) hu hav ht').trans ?_
  unfold d
  linarith

end Split509

end
end
/-! ### Upstream module `Proof509/LocalEnergy.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

theorem Balanced.trial_local (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) : LocallyLipschitz (trialC q r p) := by
  apply trial_local_from_lower h hp hp' hs
  intro x s _ _ hx
  obtain ⟨f,hf,he⟩ := F_lower_extension hp hp' hx s
  exact ⟨f,hf.of_le (by simp),he⟩

lemma local_grad_sq_integrable (hf : LocallyLipschitz f) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ f z‖ ^ 2) (closedBall 0 T) := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  apply Integrable.congr (grad_sq_integrable hv T)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  rw [he.gradient_eq]

lemma Balanced.green_int (hb : Balanced q r) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ (green q r) z‖ ^ 2) (closedBall 0 T) :=
  local_grad_sq_integrable (green_local_lipschitz q hb.radius) T

lemma slit_int (T : ℝ) : IntegrableOn (fun z : ℂ => ‖∇ slitGreen z‖ ^ 2) (closedBall 0 T) := by
  have hp : (-2:ℝ) < 2 := by norm_num
  have he : refC 2 = slitGreen := by
    funext z
    norm_num [refC,scaleOut,ratio,midpoint]
  have hs : preDisk 2 (T+1) ⊆ ann (max 1 (T+2)) := by
    intro w hw
    refine ⟨hw.1, le_max_of_le_right ?_⟩
    have hu := hw.2
    norm_num [jouk,ratio,midpoint] at hu
    have hv := norm_le_norm_add_norm_sub (w+w⁻¹) w
    simp [norm_inv] at hv
    linarith [inv_le_one_of_one_le₀ hw.1.le]
  rw [← he]
  apply IntegrableOn.mono_set _ (closedBall_subset_ball (show T < T+1 by linarith))
  apply IntegrableOn.congr_set_ae _ (preDisk_image hp _).symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj 2 w)) (fun w hw => (jouk_deriv 2 hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  apply Integrable.congr ((ann_int (le_max_left 1 (T+2))).mono_set hs)
  filter_upwards [ae_restrict_mem (preDisk_meas 2 (T+1))] with w hw
  exact (jouk_energy hp hw.1).symm
end Split509

end
end
/-! ### Upstream module `Proof509/WeakEnergy.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The two examples differ radically in boundary regularity; these four
properties suffice for taking limits in the quadratic form. -/
structure Energy (h : ℂ → ℝ) : Prop extends OffH h where
  growth : VerticalGrowth (planeOf h)
  energy : ∀ T : ℝ, IntegrableOn (fun z : ℂ => ‖∇ h z‖ ^ 2) (closedBall 0 T)

variable {h f : ℂ → ℝ} {B : Test} {q : ℂ[X]} {r : ℝ}

theorem green_energy (hb : Balanced q r) : Energy (green q r) :=
  ⟨green_off hb.radius,profile_growth hb.degree hb.radius,hb.green_int⟩

theorem slit_energy : Energy slitGreen := ⟨slit_off,G_growth,slit_int⟩

lemma Energy.nonneg (hh : Energy h) (z : ℂ) : 0 ≤ h z := by
  simpa only [planeOf,to_plane] using hh.growth.nonneg z.re z.im

lemma Energy.ed_zero (hh : Energy h) (z : ℂ) (hz : h z = 0) (e : ℂ) : ed e h z = 0 := by
  have hm : IsLocalMin h z :=
    Eventually.of_forall fun x => hz.le.trans (hh.nonneg x)
  rw [ed,hm.fderiv_eq_zero];rfl

lemma Energy.sq_zero (hh : Energy h) (z : ℂ) (hz : h z = 0) : ‖∇ h z‖ ^ 2 = 0 := by
  simp [norm_ed,hh.ed_zero z hz]

lemma Energy.ed_on (hh : Energy h) (T : ℝ) :
    IntegrableOn (ed 1 h) (closedBall 0 T) := by
  have hc : IntegrableOn (fun _ : ℂ => (1:ℝ)) (closedBall 0 T) :=
    integrableOn_const measure_closedBall_lt_top.ne
  apply (hc.add (hh.energy T)).mono' (ed_meas _ _).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.add_apply,Real.norm_eq_abs,norm_ed]
  nlinarith [sq_abs (ed 1 h z),sq_nonneg (|ed 1 h z| - 1),sq_nonneg (ed Complex.I h z)]

lemma Energy.weighted_int (hh : Energy h) (hB : Continuous B) (hk : HasCompactSupport B)
    (hi : ∀ T : ℝ, IntegrableOn f (closedBall 0 T)) :
    Integrable (atGraph h B * f) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  obtain ⟨Y,hY⟩ := hh.growth.large X
  have hc : Continuous (atGraph h B) := hB.comp (Complex.continuous_re.prodMk hh.cont)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall (0:ℂ) (X+Y))
  · exact IntegrableOn.continuousOn_mul hc.continuousOn (hi (X+Y)) (isCompact_closedBall _ _)
  intro z hz
  rw [Pi.mul_apply]
  suffices he : atGraph h B z = 0 by rw [he,zero_mul]
  by_contra hn
  have hl := hX (z.re,h z) (subset_tsupport _ hn)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hl
  have hu : planeOf h z.re z.im ≤ X := by
    rw [planeOf,to_plane]
    exact (le_abs_self _).trans hl.2
  exact hz (mem_closedBall.mpr (by rw [_root_.dist_zero_right]; exact
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hl.1 (hY _ _ hu))))

lemma Energy.weighted_lim (hh : Energy h) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
    (hi : ∀ T : ℝ, IntegrableOn f (closedBall 0 T)) (h0 : ∀ z, h z = 0 → f z = 0) :
    Tendsto (fun n => ∫ z, (atGraph h (mask n B) * f) z) atTop
      (𝓝 (∫ z, (atGraph h B * f) z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖(atGraph h B * f) z‖)
    (fun n => (hh.weighted_int (mask_smooth n hB).continuous
      (mask_compact n hk) hi).aestronglyMeasurable) (hh.weighted_int hB.continuous hk hi).norm ?_ ?_
  · intro n
    filter_upwards with z
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mask_bound _ _ _) (norm_nonneg _)
  filter_upwards with z
  rcases (hh.nonneg z).eq_or_lt with hz|hz
  · simp [h0 z hz.symm]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mask_eventually B (z.re,h z) hz] with n he
  simp [atGraph,he]

/-- Pullback of a tensor with entries A,L/2,M. -/
def pull (h : ℂ → ℝ) (A L M : Test) : ℂ → ℝ :=
  atGraph h A + atGraph h L * ed 1 h + atGraph h M * (fun z => ‖∇ h z‖ ^ 2)

lemma Energy.graph_int (hh : Energy h) (hB : Continuous B) (hk : HasCompactSupport B) :
    Integrable (atGraph h B) := by
  simpa using hh.weighted_int hB hk (f := 1) (fun _ => integrableOn_const measure_closedBall_lt_top.ne)

variable {A L M : Test}

lemma Energy.pull_int (hh : Energy h) (hA : Continuous A) (ha : HasCompactSupport A)
    (hL : Continuous L) (hl : HasCompactSupport L) (hM : Continuous M)
    (hm : HasCompactSupport M) : Integrable (pull h A L M) :=
  ((hh.graph_int hA ha).add (hh.weighted_int hL hl hh.ed_on)).add (hh.weighted_int hM hm hh.energy)

lemma Energy.pull_lim (hh : Energy h) (hA : Continuous A) (ha : HasCompactSupport A)
    (hL : ContDiff ℝ ∞ L) (hl : HasCompactSupport L) (hM : ContDiff ℝ ∞ M)
    (hm : HasCompactSupport M) :
    Tendsto (fun n => ∫ z, pull h A (mask n L) (mask n M) z) atTop
      (𝓝 (∫ z, pull h A L M z)) := by
  have he {l m : Test} (h₁ : Continuous l) (h₂ : HasCompactSupport l)
      (h₃ : Continuous m) (h₄ : HasCompactSupport m) :
      (∫ z, pull h A l m z) = (∫ z, atGraph h A z) +
        (∫ z, (atGraph h l * ed 1 h) z) + (∫ z, (atGraph h m * (fun z => ‖∇ h z‖ ^ 2)) z) := by
    have i₁ := hh.graph_int hA ha
    have i₂ := hh.weighted_int h₁ h₂ hh.ed_on
    have i₃ := hh.weighted_int h₃ h₄ hh.energy
    rw [pull,integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂]
  simp only [he hL.continuous hl hM.continuous hm,
    he (mask_smooth _ hL).continuous (mask_compact _ hl)
      (mask_smooth _ hM).continuous (mask_compact _ hm)]
  exact (tendsto_const_nhds.add
    (hh.weighted_lim hL hl hh.ed_on (fun z hz => hh.ed_zero z hz 1))).add
      (hh.weighted_lim hM hm hh.energy hh.sq_zero)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/FluxVertical.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak

private lemma dilate_second {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (t y : ℝ) :
    deriv (deriv (fun u => b (t*u))) y = deriv (deriv b) (t*y)*t*t := by
  have ht (x : ℝ) : HasDerivAt (fun u => t*u) t x := by
    simpa using (hasDerivAt_id' x).const_mul t
  have hd : deriv (fun u => b (t*u)) = fun x => deriv b (t*x)*t := by
    funext x
    exact ((hb.differentiable (by norm_num) (t*x)).hasDerivAt.comp x (ht x)).deriv
  have hd' : ContDiff ℝ 1 (deriv b) := hb.deriv'
  rw [hd]
  exact (((hd'.differentiable one_ne_zero (t*y)).hasDerivAt.comp y (ht y)).mul_const t).deriv

set_option maxHeartbeats 600000 in
private lemma remove_aux {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (hsb : HasCompactSupport b)
    (hb0 : b 0 = 1) (hle : ∀ t, ‖b t‖ ≤ 1) {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ht : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      (∫ z : ℂ, χ z.im * f z - deriv (deriv χ) z.im * g z) = 0) : (∫ z, f z) = 0 := by
  have hd : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hc := hd.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hsb.deriv.deriv
  let J := fun (t : ℝ) (z : ℂ) =>
    b (t*z.im) * f z - deriv (deriv b) (t*z.im)*t*t * g z
  have hm (t : ℝ) : AEStronglyMeasurable (J t) volume := by
    have h : Continuous (fun z : ℂ => t*z.im) := continuous_const.mul Complex.continuous_im
    exact (((hb.continuous.comp h).aestronglyMeasurable).mul hf.aestronglyMeasurable).sub
      ((((hc.comp h).mul continuous_const).mul continuous_const).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ z : ℂ, ‖J t z‖ ≤ ‖f z‖ + C*‖g z‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht'
    rw [mem_ball,_root_.dist_zero_right] at ht'
    filter_upwards with z
    dsimp only [J]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hle _)
    · rw [norm_mul,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) ht'.le).trans
          ((mul_le_of_le_one_right (norm_nonneg _) ht'.le).trans (hC _))) (norm_nonneg _)
  have hl : ∀ᵐ z : ℂ, Tendsto (fun t => J t z) (𝓝[>] 0) (𝓝 (f z)) := by
    filter_upwards with z
    have ha : Continuous (fun t : ℝ => t*z.im) := continuous_id.mul continuous_const
    have h : Continuous (fun t => J t z) := ((hb.continuous.comp ha).mul continuous_const).sub
      ((((hc.comp ha).mul continuous_id).mul continuous_id).mul continuous_const)
    simpa [J,hb0] using h.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have ht' := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) he (hf.norm.add (hg.norm.const_mul C)) hl
  refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ (0:ℝ) := (show 0 < t from ht').ne'
  have hs : HasCompactSupport (fun y => b (t*y)) := hsb.comp_smul ht0
  have hχ : ContDiff ℝ 2 (fun y : ℝ => b (t*y)) := hb.comp (contDiff_const.mul contDiff_id)
  have hx := ht (fun y => b (t*y)) hχ hs
  simp only [dilate_second hb] at hx
  exact hx.symm

/-- Exhaustion in the imaginary direction. The second derivative of the rescaled
cutoff is bounded uniformly and tends to zero; only integrability of the
*differences* is needed, with no flux hypothesis. -/
theorem remove_vertical {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ht : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      (∫ z : ℂ, χ z.im * f z - deriv (deriv χ) z.im * g z) = 0) : (∫ z, f z) = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ 2 b := b.contDiff (n := 2)
  refine remove_aux hb b.hasCompactSupport b.eventuallyEq_one.eq_of_nhds ?_ hf hg ht
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg]
  exact b.le_one

variable {q : ℂ[X]} {r : ℝ} {B : Test} {L : ℝ≥0}

theorem diff_prod (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    Integrable (fun u : ℝ × ℝ => B (u.1,profile q r u.1 u.2) - B (u.1,G u.1 u.2)) := by
  obtain ⟨X,hX⟩ := hX
  obtain ⟨A,_,ha⟩ := hb.base
  have hI : Integrable ((Icc (-X) X).indicator (fun _ : ℝ => (L:ℝ)*A)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hc : Continuous (fun u : ℝ × ℝ => B (u.1,profile q r u.1 u.2) - B (u.1,G u.1 u.2)) :=
    (hB.comp (continuous_fst.prodMk (profile_growth hb.degree hb.radius).cont)).sub
      (hB.comp (continuous_fst.prodMk G_growth.cont))
  refine (hI.mul_prod integrable_inv_one_add_sq).mono' hc.aestronglyMeasurable ?_
  filter_upwards with u
  by_cases hx : u.1 ∈ Icc (-X) X
  · rw [indicator_of_mem hx, mul_assoc]
    exact ((hl u.1).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (ha _ _) L.coe_nonneg)
  · have hx' : X < |u.1| := not_le.mp (fun h => hx (abs_le.mp h))
    rw [indicator_of_notMem hx, hX (u.1,profile q r u.1 u.2) hx',
      hX (u.1,G u.1 u.2) hx', sub_self, norm_zero, zero_mul]

theorem diff_int (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    Integrable (atGraph (green q r) B - atGraph slitGreen B) := by
  have h := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (diff_prod hb hB hX hl)
  simpa only [Function.comp_def, Complex.measurableEquivRealProd_apply, profile, G,
    to_plane, Pi.sub_def, atGraph] using h

theorem diff_fubini (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    (∫ z, (atGraph (green q r) B - atGraph slitGreen B) z) =
    ∫ x, ∫ y, B (x,profile q r x y) - B (x,G x y) := by
  rw [← integral_prod _ (diff_prod hb hB hX hl),
    ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
  simp only [Complex.measurableEquivRealProd_apply, profile, G, to_plane, Pi.sub_apply, atGraph]

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/FluxPrimitive.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory
open scoped _root_.NNReal
noncomputable section
namespace Split509.Weak
variable {B : Test}

private lemma prim_lip_aux {x : ℝ} {M : ℝ≥0}
    (hc : Continuous (fun t : ℝ => B (x,t))) (h : ∀ t, ‖B (x,t)‖ ≤ (M:ℝ)) :
    LipschitzWith M (fun s : ℝ => prim B (x,s)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq,← Real.norm_eq_abs]
  simp only [prim]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t s), add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => h y

/-- All vertical primitives of continuous minorants share a Lipschitz bound. -/
theorem prim_lip (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, Continuous C → (∀ z, ‖C z‖ ≤ ‖B z‖) →
      ∀ x : ℝ, LipschitzWith L (fun s : ℝ => prim C (x,s)) := by
  obtain ⟨M,hm,hM⟩ := compact_bound hk hB
  refine ⟨⟨M,hm⟩,fun C hc h x => prim_lip_aux (hc.comp (by fun_prop)) ?_⟩
  exact fun t => (h (x,t)).trans (hM (x,t))

/-- Uniform vertical L¹ bound using the fixed projection of the compact support. -/
theorem prim_bound (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, (∀ z, ‖C z‖ ≤ ‖B z‖) → ∀ u, ‖prim C u‖ ≤ (L:ℝ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hm,hM⟩ := compact_bound hk hB
  let d := (Icc (-R) R).indicator (fun _ : ℝ => M)
  have hi : Integrable d := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hn : 0 ≤ᵐ[volume] d := Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => hm) _
  refine ⟨⟨∫ t, d t, integral_nonneg_of_ae hn⟩,?_⟩
  intro C h u
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi.integrableOn
      (Eventually.of_forall ?_)).trans (setIntegral_le_integral hi hn))
  intro t
  refine (h (u.1,t)).trans ?_
  by_cases ht : t ∈ Icc (-R) R
  · rw [show d t = M from indicator_of_mem ht _]
    exact hM _
  · have h0 : B (u.1,t) = 0 := by
      by_contra hb
      have hh := hR _ (subset_tsupport _ hb)
      rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs] at hh
      exact ht (abs_le.mp ((le_max_right _ _).trans hh))
    rw [show d t = 0 from indicator_of_notMem ht _,h0,norm_zero]

theorem prim_prim_lip (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, Continuous C → (∀ z, ‖C z‖ ≤ ‖B z‖) →
      ∀ x : ℝ, LipschitzWith L (fun s : ℝ => prim (prim C) (x,s)) := by
  obtain ⟨M,hM⟩ := prim_bound hB hk
  obtain ⟨L,hL⟩ := prim_lip hB hk
  exact ⟨M,fun C hc h x =>
    prim_lip_aux (hL C hc h x).continuous (fun t => hM C h (x,t))⟩

/-- Absolute convergence on the whole plane, including uniform control for
approximants with a common horizontal support and vertical Lipschitz constant. -/
theorem diff_tendsto {q : ℂ[X]} {r : ℝ} (hb : Balanced q r) {B : Test} {F : ℕ → Test}
    (hF : ∀ n, Continuous (F n)) (hX : ∃ X : ℝ, ∀ n u, X < |u.1| → F n u = 0)
    {L : ℝ≥0} (hl : ∀ n x, LipschitzWith L (fun s : ℝ => F n (x,s)))
    (ht : ∀ u : ℝ × ℝ, 0 ≤ u.2 → Tendsto (fun n => F n u) atTop (𝓝 (B u))) :
    Tendsto (fun n => ∫ z, (atGraph (green q r) (F n) - atGraph slitGreen (F n)) z)
      atTop (𝓝 (∫ z, (atGraph (green q r) B - atGraph slitGreen B) z)) := by
  obtain ⟨X,hX⟩ := hX
  obtain ⟨A,_,ha⟩ := hb.base
  let d := (Icc (-X) X).indicator (fun _ : ℝ => (L:ℝ)*A)
  have hI : Integrable d :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hd := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (hI.mul_prod integrable_inv_one_add_sq)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (diff_int hb (hF n) ⟨X,hX n⟩ (hl n)).aestronglyMeasurable) hd ?_ ?_
  · intro n
    filter_upwards with z
    simp only [Pi.sub_apply,atGraph,Function.comp_apply, Complex.measurableEquivRealProd_apply,d]
    by_cases hz : z.re ∈ Icc (-X) X
    · rw [indicator_of_mem hz, mul_assoc]
      have h := ha z.re z.im
      rw [profile,G,to_plane] at h
      exact ((hl n z.re).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)
    · have h : X < |z.re| := not_le.mp (fun h => hz (abs_le.mp h))
      rw [indicator_of_notMem hz, hX n (z.re,green q r z) h, hX n (z.re,slitGreen z) h,
        sub_self,norm_zero,zero_mul]
  · filter_upwards with z
    have h := prof_nn hb.degree hb.radius z.re z.im
    rw [profile,to_plane] at h
    exact (ht (z.re,green q r z) h).sub (ht (z.re,slitGreen z) (slit_nonneg z))

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/WeakTensor.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r : ℝ} {A L M B : Test}

/-- Three components of a compact energy test, with no restriction at s=0. -/
structure TensorTest (A L M : Test) : Prop where
  a : ContDiff ℝ ∞ A
  l : ContDiff ℝ ∞ L
  m : ContDiff ℝ ∞ M
  ka : HasCompactSupport A
  kl : HasCompactSupport L
  km : HasCompactSupport M

def diff (q : ℂ[X]) (r : ℝ) (B : Test) := atGraph (green q r) B - atGraph slitGreen B

def scalar (A L M : Test) := A - prim (dx L) + prim (prim (dx (dx M)))

lemma prim_int (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Integrable (diff q r (prim B)) := by
  obtain ⟨_,hL⟩ := prim_lip hB.continuous hk
  exact diff_int hb (prim_smooth hB).continuous (compact_horiz hk).prim (hL B hB.continuous fun _ => le_rfl)

lemma twice_int (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Integrable (diff q r (prim (prim B))) := by
  obtain ⟨_,hL⟩ := prim_prim_lip hB.continuous hk
  exact diff_int hb (prim_smooth (prim_smooth hB)).continuous (compact_horiz hk).prim.prim
    (hL B hB.continuous fun _ => le_rfl)

lemma prim_lim (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Tendsto (fun n => ∫ z, diff q r (prim (mask n B)) z) atTop
      (𝓝 (∫ z, diff q r (prim B) z)) := by
  obtain ⟨_,hL⟩ := prim_lip hB.continuous hk
  obtain ⟨X,hX⟩ := compact_horiz hk
  refine diff_tendsto hb (fun n => (prim_smooth (mask_smooth n hB)).continuous)
    ⟨X,?_⟩ (fun n => hL _ (mask_smooth n hB).continuous (mask_bound _ _)) (mask_prim_lim hB)
  intro n u hu
  exact prim_zero (fun t _ => by rw [mask,hX (u.1,t) hu,mul_zero])

lemma twice_lim (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Tendsto (fun n => ∫ z, diff q r (prim (prim (mask n B))) z) atTop
      (𝓝 (∫ z, diff q r (prim (prim B)) z)) := by
  obtain ⟨_,hL⟩ := prim_prim_lip hB.continuous hk
  obtain ⟨X,hX⟩ := compact_horiz hk
  refine diff_tendsto hb (fun n => (prim_smooth (prim_smooth (mask_smooth n hB))).continuous)
    ⟨X,?_⟩ (fun n => hL _ (mask_smooth n hB).continuous (mask_bound _ _)) (mask_twice_lim hB)
  intro n u hu
  exact prim_zero (fun _ _ => prim_zero (fun t _ => by rw [mask,hX (u.1,t) hu,mul_zero]))

lemma scalar_diff (q : ℂ[X]) (r : ℝ) (A L M : Test) :
    diff q r (scalar A L M) = diff q r A - diff q r (prim (dx L)) +
      diff q r (prim (prim (dx (dx M)))) := by
  ext z
  simp only [diff,scalar,atGraph,Pi.sub_apply,Pi.add_apply]
  ring

lemma TensorTest.scalar_int (ht : TensorTest A L M) (hb : Balanced q r) :
    Integrable (diff q r (scalar A L M)) := by
  rw [scalar_diff]
  have i₁ := ((green_energy hb).graph_int ht.a.continuous ht.ka).sub
    (slit_energy.graph_int ht.a.continuous ht.ka)
  exact (i₁.sub (prim_int hb (dx_inf ht.l) (compact_dx ht.kl))).add
    (twice_int hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km)))

lemma TensorTest.scalar_integral (ht : TensorTest A L M) (hb : Balanced q r) :
    (∫ z, diff q r (scalar A L M) z) = (∫ z, diff q r A z) -
      (∫ z, diff q r (prim (dx L)) z) + (∫ z, diff q r (prim (prim (dx (dx M)))) z) := by
  have i₁ : Integrable (diff q r A) := ((green_energy hb).graph_int ht.a.continuous ht.ka).sub
    (slit_energy.graph_int ht.a.continuous ht.ka)
  have i₂ := prim_int hb (dx_inf ht.l) (compact_dx ht.kl)
  have i₃ := twice_int hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km))
  rw [scalar_diff,integral_add' (i₁.sub i₂) i₃,integral_sub' i₁ i₂]

lemma TensorTest.masked (ht : TensorTest A L M) (n : ℕ) :
    TensorTest A (mask n L) (mask n M) :=
  ⟨ht.a,mask_smooth n ht.l,mask_smooth n ht.m,ht.ka,mask_compact n ht.kl,mask_compact n ht.km⟩

lemma TensorTest.scalar_limit (ht : TensorTest A L M) (hb : Balanced q r) :
    Tendsto (fun n => ∫ z, diff q r (scalar A (mask n L) (mask n M)) z) atTop
      (𝓝 (∫ z, diff q r (scalar A L M) z)) := by
  simp only [ht.scalar_integral hb,(ht.masked _).scalar_integral hb,
    dx_mask _ ht.l,dx_mask _ ht.m,dx_mask _ (dx_inf ht.m)]
  exact (tendsto_const_nhds.sub (prim_lim hb (dx_inf ht.l) (compact_dx ht.kl))).add
    (twice_lim hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km)))

lemma TensorTest.kinetic (ht : TensorTest A L M) (h : ℂ → ℝ) :
    Weak.kinetic h A (prim L) (prim (prim M)) = pull h A L M := by
  ext z
  simp only [Weak.kinetic,ds_prim ht.l,ds_prim (prim_smooth ht.m),ds_prim ht.m,pull,
    Pi.add_apply,Pi.mul_apply]

lemma TensorTest.effective (ht : TensorTest A L M) :
    Weak.effective A (prim L) (prim (prim M)) = scalar A L M := by
  rw [Weak.effective,dx_prim ht.l,dx_prim (prim_smooth ht.m),dx_prim ht.m,
    dx_prim (prim_smooth (dx_inf ht.m)),dx_prim (dx_inf ht.m),scalar]

lemma TensorTest.pull_int (ht : TensorTest A L M) {h : ℂ → ℝ} (hh : Energy h) :
    Integrable (pull h A L M) :=
  hh.pull_int ht.a.continuous ht.ka ht.l.continuous ht.kl ht.m.continuous ht.km

lemma TensorTest.pull_limit (ht : TensorTest A L M) {h : ℂ → ℝ} (hh : Energy h) :
    Tendsto (fun n => ∫ z, pull h A (mask n L) (mask n M) z) atTop
      (𝓝 (∫ z, pull h A L M z)) :=
  hh.pull_lim ht.a.continuous ht.ka ht.l ht.kl ht.m ht.km

lemma TensorTest.balance_flat (ht : TensorTest A L M) (hb : Balanced q r)
    (hl : Flat L) (hm : Flat M) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      (∫ z, diff q r (scalar A L M) z) := by
  have ig := ht.pull_int (green_energy hb)
  have is := ht.pull_int slit_energy
  have ic := ht.scalar_int hb
  rw [← integral_sub ig is, ← sub_eq_zero]
  change (∫ z, (pull (green q r) A L M - pull slitGreen A L M) z) - _ = _
  rw [← integral_sub' (ig.sub is) ic]
  apply remove_vertical ((ig.sub is).sub ic) (twice_int hb ht.m ht.km)
  intro χ hχ hk
  have hd {h : ℂ → ℝ} (hh : OffH h) := local_balance A
    ((prim_smooth (prim_smooth ht.m)).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hm.prim.prim (compact_horiz ht.km).prim.prim
    ((prim_smooth ht.l).of_le (by simp)) hl.prim (compact_horiz ht.kl).prim hh hχ hk
  obtain ⟨i₁,e₁⟩ := hd (green_off (q := q) hb.radius)
  obtain ⟨i₂,e₂⟩ := hd slit_off
  refine Eq.trans (b := ∫ z, fluxTest (green q r) A (prim L) (prim (prim M)) χ z -
      fluxTest slitGreen A (prim L) (prim (prim M)) χ z) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with z
    simp only [fluxTest,ht.kinetic,ht.effective,diff,Pi.sub_apply]
    ring
  rw [integral_sub i₁ i₂,e₁,e₂,sub_self]

/-- Global quadratic energy balance for the actual polynomial and slit Green
functions. The test tensor is arbitrary and need not vanish near the slit. -/
theorem TensorTest.balance (ht : TensorTest A L M) (hb : Balanced q r) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      (∫ z, diff q r (scalar A L M) z) := by
  apply tendsto_nhds_unique ((ht.pull_limit (green_energy hb)).sub (ht.pull_limit slit_energy))
  exact (ht.scalar_limit hb).congr' (Eventually.of_forall fun n =>
    ((ht.masked n).balance_flat hb (mask_flat _ _) (mask_flat _ _)).symm)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakCurl.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {A L M B C : Test}

abbrev upperVolume : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ici 0))

def curl (A L M : Test) : Test := ds (ds A) - ds (dx L) + dx (dx M)

lemma compact_ds (h : HasCompactSupport B) : HasCompactSupport (ds B) := by
  refine HasCompactSupport.of_support_subset_isCompact h.isCompact ?_
  intro u hu
  by_contra hn
  apply hu;rw [ds,fderiv_of_notMem_tsupport ℝ hn];rfl

lemma ds_sum (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) : ds (B + C) = ds B + ds C := by
  ext u
  rw [ds,fderiv_add (hB.differentiable (by simp) u) (hC.differentiable (by simp) u)]
  rfl

lemma ds_sub (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) : ds (B - C) = ds B - ds C := by
  ext u
  rw [ds,fderiv_sub (hB.differentiable (by simp) u) (hC.differentiable (by simp) u)]
  rfl

lemma Horiz.add (hB : Horiz B) (hC : Horiz C) : Horiz (B + C) := by
  obtain ⟨X,hX⟩ := hB
  obtain ⟨Y,hY⟩ := hC
  refine ⟨max X Y,?_⟩
  intro u hu
  rw [Pi.add_apply, hX _ (max_lt_iff.mp hu).1,hY _ (max_lt_iff.mp hu).2,add_zero]

lemma Horiz.sub (hB : Horiz B) (hC : Horiz C) : Horiz (B - C) := by
  obtain ⟨X,hX⟩ := hB
  obtain ⟨Y,hY⟩ := hC
  refine ⟨max X Y,?_⟩
  intro u hu
  rw [Pi.sub_apply, hX _ (max_lt_iff.mp hu).1,hY _ (max_lt_iff.mp hu).2,sub_zero]

lemma TensorTest.horiz (ht : TensorTest A L M) : Horiz (scalar A L M) :=
  ((compact_horiz ht.ka).sub (compact_horiz (compact_dx ht.kl)).prim).add
    (compact_horiz (compact_dx (compact_dx ht.km))).prim.prim

lemma TensorTest.smooth (ht : TensorTest A L M) : ContDiff ℝ ∞ (scalar A L M) :=
  (ht.a.sub (prim_smooth (dx_inf ht.l))).add (prim_smooth (prim_smooth (dx_inf (dx_inf ht.m))))

lemma TensorTest.first (ht : TensorTest A L M) :
    ds (scalar A L M) = ds A - dx L + prim (dx (dx M)) := by
  rw [scalar,ds_sum (B := A - prim (dx L)) (ht.a.sub (prim_smooth (dx_inf ht.l)))
    (prim_smooth (prim_smooth (dx_inf (dx_inf ht.m)))),ds_sub ht.a (prim_smooth (dx_inf ht.l)),
    ds_prim (dx_inf ht.l),ds_prim (prim_smooth (dx_inf (dx_inf ht.m)))]

lemma TensorTest.second (ht : TensorTest A L M) : ds (ds (scalar A L M)) = curl A L M := by
  rw [ht.first,ds_sum (B:=ds A - dx L) ((ds_inf ht.a).sub (dx_inf ht.l)) (prim_smooth (dx_inf (dx_inf ht.m))),
    ds_sub (ds_inf ht.a) (dx_inf ht.l),ds_prim (dx_inf (dx_inf ht.m)),curl]

lemma TensorTest.curl_smooth (ht : TensorTest A L M) : ContDiff ℝ ∞ (curl A L M) :=
  ((ds_inf (ds_inf ht.a)).sub (ds_inf (dx_inf ht.l))).add (dx_inf (dx_inf ht.m))

lemma TensorTest.curl_compact (ht : TensorTest A L M) : HasCompactSupport (curl A L M) :=
  ((compact_ds (compact_ds ht.ka)).sub (compact_ds (compact_dx ht.kl))).add (compact_dx (compact_dx ht.km))

lemma compact_slice (hk : HasCompactSupport B) (f : ℝ → ℝ × ℝ) (hf : ∀ t, ‖t‖ ≤ ‖f t‖) :
    HasCompactSupport (fun t => B (f t)) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) X) ?_
  intro t ht
  rw [mem_closedBall,_root_.dist_zero_right]
  exact (hf t).trans (hX _ (subset_tsupport _ ht))

lemma slice_x (hk : HasCompactSupport B) (s : ℝ) : HasCompactSupport (fun t => B (t,s)) :=
  compact_slice hk _ (fun t => by simp [Prod.norm_def])

lemma slice_s (hk : HasCompactSupport B) (x : ℝ) : HasCompactSupport (fun t => B (x,t)) :=
  compact_slice hk _ (fun t => by simp [Prod.norm_def])

lemma compact_limits {f : ℝ → ℝ} (hk : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  have he (t : ℝ) (ht : X < |t|) : f t = 0 := by
    by_contra h
    exact ht.not_ge (hX t (subset_tsupport _ h))
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-X)] with t ht
    exact (he t ((lt_neg.mp ht).trans_le (neg_le_abs t))).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop X] with t ht
    exact (he t (ht.trans_le (le_abs_self t))).symm

lemma integral_dx (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) (s : ℝ) :
    (∫ x, dx B (x,s)) = 0 := by
  have hi : Integrable (fun x => dx B (x,s)) :=
    ((dx_inf hB).continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (slice_x (compact_dx hk) s)
  obtain ⟨hl,hr⟩ := compact_limits (slice_x hk s)
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
    (fun x => dx_eq (hB.differentiable (by simp)) x s) hi hl hr

lemma integral_ds (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) (x : ℝ) :
    (∫ s in Ici 0, ds B (x,s)) = -B (x,0) := by
  have hi : Integrable (fun s => ds B (x,s)) :=
    ((ds_inf hB).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (slice_s (compact_ds hk) x)
  rw [integral_Ici_eq_integral_Ioi]
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun s _ => ds_eq (hB.differentiable (by simp)) x s) hi.integrableOn (compact_limits (slice_s hk x)).2

lemma TensorTest.zero_edge (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) (x : ℝ) :
    (ds A - dx L) (x,0) = 0 := by
  have he : dx L (x,0) = 0 := (dx_eq (ht.l.differentiable (by simp)) x 0).unique
    (by simpa only [hl] using (hasDerivAt_const x (0:ℝ)))
  rw [Pi.sub_apply,ha,he,sub_zero]

lemma TensorTest.edge (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) (x : ℝ) :
    ds (scalar A L M) (x,0) = 0 := by
  rw [ht.first,Pi.add_apply,ht.zero_edge ha hl]
  simp [prim]

/-- Cancellation of the subtracted constant W(p). -/
theorem TensorTest.curl_zero (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) :
    (∫ z, curl A L M z ∂upperVolume) = 0 := by
  let U := ds A - dx L
  let V := dx M
  have hU : ContDiff ℝ ∞ U := (ds_inf ht.a).sub (dx_inf ht.l)
  have hV : ContDiff ℝ ∞ V := dx_inf ht.m
  have kU : HasCompactSupport U := (compact_ds ht.ka).sub (compact_dx ht.kl)
  have kV : HasCompactSupport V := compact_dx ht.km
  have iU : Integrable (ds U) upperVolume :=
    (ds_inf hU).continuous.integrable_of_hasCompactSupport (compact_ds kU)
  have iV : Integrable (dx V) upperVolume :=
    (dx_inf hV).continuous.integrable_of_hasCompactSupport (compact_dx kV)
  have he : curl A L M = ds U + dx V := by
    rw [curl,← ds_sub (ds_inf ht.a) (dx_inf ht.l)]
  rw [he,integral_add' iU iV,integral_prod _ iU,integral_prod _ iV,
    integral_integral_swap (f:=fun x s => dx V (x,s)) iV]
  simp only [integral_ds hU kU,integral_dx hV kV,show ∀ x, U (x,0) = 0 from ht.zero_edge ha hl,
    neg_zero,integral_zero,add_zero]

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/Quadratic.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

lemma G_near {C : ℝ} (h : x^2+C^2 ≤ 4) : G x v * C ≤ |v| := by
  let t := G x v
  have hc := one_le_cosh t
  have hc' : 0 < cosh t := cosh_pos t
  have hh : √((4 * cosh t ^ 2 - x^2) * (tanh t)^2) = |v| := height_of_G x v
  rw [← hh]
  apply le_sqrt_of_sq_le
  rw [tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : C^2 * cosh t ^ 2 ≤ 4*cosh t ^ 2 - x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (cosh t)),
      mul_le_mul_of_nonneg_left (show 1 ≤ cosh t^2 by nlinarith) (sq_nonneg x)]
  have ht : t^2 ≤ sinh t ^ 2 := by
    have hu : 0 ≤ t := G_nonneg x v
    nlinarith [self_le_sinh_iff.mpr hu]
  rw [mul_pow,mul_assoc,mul_comm (t^2)]
  exact mul_le_mul he ht (sq_nonneg _) ((by positivity : 0 ≤ C^2*cosh t^2).trans he)

lemma chord_aux (hc : Continuous w) (hm : ∀ z ∈ Ioo a u, ∀ δ > (0:ℝ),
    ∃ s ∈ Ioo 0 δ, π*w z ≤ projectedAvg w z s)
    (hx : x ∈ Icc a u) {c : ℝ} (h1 : w a ≤ c + d*a) (h2 : w u ≤ c+d*u) :
    w x ≤ c + d*x := by
  by_contra! h'
  have hx1 : a < x := lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have hx2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  obtain ⟨e,he,he'⟩ := exists_between (div_pos (sub_pos.mpr h')
    (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)))
  rw [lt_div_iff₀ (by nlinarith : 0 < (x-a)*(u-x))] at he'
  let H (z : ℝ) := w z - (c+d*z) - e*((z-a)*(u-z))
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (show Continuous H by unfold H;fun_prop).continuousOn
  have hh : 0 < H z := (show 0 < H x by unfold H;linarith).trans_le (hz' hx)
  have hz1 : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; unfold H at hh; nlinarith)
  have hz2 : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; unfold H at hh; nlinarith)
  obtain ⟨s,⟨hs,hb⟩,hl⟩ := hm z ⟨hz1,hz2⟩ _ (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
  have hs1 := (lt_min_iff.mp hb).1
  have hs2 := (lt_min_iff.mp hb).2
  have hu := projected_quad hc z s (w z) ((d+e*(a+u-2*z))*s) (-e*s^2) (by
    intro t ht
    have hh := abs_le.mp ht
    have hv : z+s*t ∈ Icc a u :=
      ⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩
    have he := hz' hv
    change H (z+s*t) ≤ H z at he
    unfold H at he
    linarith)
  linarith [mul_pos (mul_pos pi_pos he) (sq_pos_of_pos hs)]

lemma convex_from_projected (hc : Continuous w) (hm : ∀ z ∈ Ioo a u, ∀ δ > (0:ℝ),
    ∃ s ∈ Ioo 0 δ, π*w z ≤ projectedAvg w z s) :
    ConvexOn ℝ (Icc a u) w := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a u) ?_
  intro x y z hx hz hxy hyz
  let d := (w z-w x)/(z-x)
  have he : d*(z-x) = w z - w x := div_mul_cancel₀ _ (by linarith)
  have hh : w y ≤ (w x-d*x) + d*y := chord_aux hc (d:=d) (a:=x) (u:=z)
    (fun t ht => hm t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hz.2⟩) ⟨hxy.le,hyz.le⟩
      (by linarith) (by linarith)
  apply le_trans (b:=d)
  · rw [div_le_iff₀ (by linarith : 0 < y-x)];linarith
  · rw [le_div_iff₀ (by linarith : 0 < z-y)];linarith

lemma Balanced.semi (h : Balanced q r) {C : ℝ} (hC : 0 < C)
    (hB : ∀ x ∈ Icc a u, x^2+C^2 ≤ 4) (p : ℝ) :
    ConvexOn ℝ (Icc a u) (fun x => W (profile q r) x + (8/C)*(x-p)^2) := by
  let w := W (profile q r)
  have hc : Continuous w := h.W_cont
  apply convex_from_projected (hc.add (by fun_prop))
  intro x hx δ hδ
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
  obtain ⟨hsδ,hs1,hs2⟩ := show s < δ ∧ s < x-a ∧ s < u-x by simpa [lt_min_iff] using hb
  refine ⟨s,⟨hs,hsδ⟩,?_⟩
  have hh : π*w x - 2*π*s*(2*s/C) ≤ projectedAvg w x s := by
    apply h.dev_bound hs
    intro v θ hv
    have hw : x+s*cos θ ∈ Icc a u :=
      ⟨by nlinarith [neg_one_le_cos θ],by nlinarith [cos_le_one θ]⟩
    rw [le_div_iff₀ hC]
    refine (G_near (hB _ hw)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul,abs_of_pos hs]; nlinarith [abs_sin_le_one θ]
  let K := 8/C
  have he (θ : ℝ) : K*(x+s*cos θ-p)^2 =
      K*(x-p)^2 + (2*K*(x-p)*s)*cos θ + (K*s^2)*(cos θ)^2 := by ring
  have hq : (∫ θ in (0:ℝ)..π, K*(x+s*cos θ-p)^2) = π*K*(x-p)^2 + π*K*s^2/2 := by
    simp_rw [he]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
    · simp [smul_eq_mul];ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  change π*(w x + K*(x-p)^2) ≤ ∫ θ in (0:ℝ)..π, w (x+s*cos θ) + K*(x+s*cos θ-p)^2
  rw [intervalIntegral.integral_add,hq]
  · have hq' : π*K*s^2/2 = 2*π*s*(2*s/C) := by unfold K;ring
    unfold projectedAvg at hh
    linarith
  all_goals apply Continuous.intervalIntegrable;fun_prop

theorem Balanced.quadratic (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 p, |deficit (profile q r) p x| ≤ B * (x-p)^2 ∧
      |deriv (deficit (profile q r) p) x| ≤ B * |x-p| := by
  let R := (|p|+2)/2
  have ht : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  have hR : |p| < R := by unfold R;linarith
  have hR' : R < 2 := by unfold R;linarith
  have hR0 : 0 < R := (abs_nonneg _).trans_lt hR
  let C := √(4-R^2)
  have hc : 0 < 4-R^2 := by nlinarith
  have hC : 0 < C := sqrt_pos.mpr hc
  let K := 8/C
  have hK : 0 < K := by unfold K; positivity
  let W₀ := W (profile q r)
  let d := deficit (profile q r) p
  let f (z : ℝ) := W₀ z + K*(z-p)^2
  have hm (t : ℝ) : W₀ t ≤ W₀ p := hs.maximum t
  have hv : ConvexOn ℝ (Icc (-R) R) f := h.semi hC (by
    intro x hx
    unfold C
    rw [sq_sqrt hc.le]
    linarith [sq_le_sq.mpr ((abs_le.mpr hx).trans (le_abs_self R))]) p
  refine ⟨7*K,by positivity,?_⟩
  have he : 0 < (R-|p|)/2 := by linarith
  filter_upwards [Metric.ball_mem_nhds p he] with x hx
  rw [mem_ball,Real.dist_eq] at hx
  let t := |x-p|
  have h1 := (abs_le.mp (le_refl t)).1
  have h2 := (abs_le.mp (le_refl t)).2
  have h3 := abs_le.mp (le_refl |p|)
  have ht : 0 ≤ t := abs_nonneg _
  change t < _ at hx
  have hx1 : x ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx2 : 2*p-x ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx3 : x-t ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx4 : x+t ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have h4 : t^2 = (x-p)^2 := sq_abs _
  have h5 : 2*W₀ p ≤ f x + f (2*p-x) := by
    have hh := hv.2 hx1 hx2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*(2*p-x)=p by ring] at hh
    have hfp : f p = W₀ p := by simp [f]
    rw [hfp] at hh
    linarith
  have h6 : W₀ p - K*t^2 ≤ f x := by
    rw [h4]
    unfold f at h5 ⊢
    linarith [hm (2*p-x)]
  constructor
  · have hh : 0 ≤ d x := sub_nonneg.mpr (hm x)
    change |d x| ≤ _
    rw [abs_of_nonneg hh]
    change W₀ p-W₀ x ≤ _
    rw [h4] at h6
    unfold f at h6
    linarith [mul_nonneg hK.le (sq_nonneg (x-p))]
  change |deriv d x| ≤ 7*K*t
  by_cases hz : x=p
  · subst x
    have hmin : IsLocalMin d p := by
      filter_upwards with z
      show W₀ p - W₀ p ≤ W₀ p - W₀ z
      linarith [hm z]
    rw [hmin.deriv_eq_zero,abs_zero]
    positivity
  have ht' : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hz)
  by_cases hf : DifferentiableAt ℝ d x
  · have hw : HasDerivAt W₀ (-(deriv d x)) x := by
      simpa [d,deficit,W₀] using hf.hasDerivAt.const_sub (W₀ p)
    have fd : HasDerivAt f (-deriv d x + K*(2*(x-p))) x := by
      simpa [f] using! hw.add ((((hasDerivAt_id' x).sub_const p).pow 2).const_mul K)
    have h7 := hv.le_slope_of_hasDerivAt hx1 hx4 (by linarith) fd
    have h8 := hv.slope_le_of_hasDerivAt hx3 hx1 (by linarith) fd
    rw [slope_def_field,le_div_iff₀ (by linarith : 0 < x+t-x)] at h7
    rw [slope_def_field,div_le_iff₀ (by linarith : 0 < x-(x-t))] at h8
    have h9 (z : ℝ) (hz : |z-p| ≤ 2*t) : f z ≤ W₀ p + 4*K*t^2 := by
      have hh := sq_le_sq.mpr (hz.trans (le_abs_self _))
      unfold f
      linarith [hm z,mul_le_mul_of_nonneg_left hh hK.le]
    have ha := h9 (x+t) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have hb := h9 (x-t) (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ ht'
      linarith [mul_le_mul_of_nonneg_left h1 (mul_pos hK ht').le]
    · apply le_of_mul_le_mul_right _ ht'
      linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hK ht').le]
  · rw [deriv_zero_of_not_differentiableAt hf,abs_zero]; positivity

end Split509

end
end
/-! ### Upstream module `Proof509/HQuad.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {p ε : ℝ}

lemma G_vertical (x y : ℝ) : |y| ≤ 2*sinh (G x y) := by
  rw [←height_of_G x y]
  refine sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (G_nonneg x y)),?_⟩
  have hh : 0 < cosh (G x y) := cosh_pos _
  rw [tanh_eq_sinh_div_cosh,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x*sinh (G x y))]

lemma H_lower (hb : Balanced q r) (x : ℝ) (hs : 0 ≤ s) :
    -(4*sinh s*s) - deficit (profile q r) p x ≤ H (profile q r) p x s := by
  let L := 2*sinh s
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr hs)
  let E := Icc (-L) L
  have hc : IntegrableOn (fun _ => -s) E := integrableOn_const isCompact_Icc.measure_ne_top
  have he : MeasurableSet E := measurableSet_Icc
  have hi : Integrable (fun t => hinge (profile q r) G x t s) := by
    refine (hb.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hc' : Continuous (fun t => hinge (profile q r) G x t s) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  have hh : (∫ t, E.indicator (fun _ => -s) t) = -(4*sinh s*s) := by
    rw [integral_indicator he,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    unfold L;ring
  rw [H,←hh]
  refine sub_le_sub ?_ le_rfl
  apply integral_mono (hc.integrable_indicator he) hi
  intro t
  change E.indicator (fun _ => -s) t ≤ hinge (profile q r) G x t s
  unfold hinge
  by_cases ht : t ∈ E
  · rw [indicator_of_mem ht]
    have := G_nonneg x t
    grind
  have h' : s ≤ G x t := by
    by_contra! h
    exact ht (abs_le.mp ((G_vertical x t).trans
      (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr h.le) (by norm_num))))
  rw [indicator_of_notMem ht,max_eq_right (sub_nonpos.mpr h'),sub_zero]
  exact le_max_right _ _

theorem Balanced.H_quad (hb : Balanced q r) (hs : StarInput (profile q r) p)
    (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ x s, |x-p| ≤ d → 0 ≤ s → s ≤ d →
      |H (profile q r) p x s| ≤ C*((x-p)^2+s^2) := by
  obtain ⟨B,hB,he⟩ := hb.quadratic hp hp' hs
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.eventually_iff.mp he
  obtain ⟨K,hK⟩ := contDiff_sinh.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  refine ⟨B+4*K,by positivity,min 1 δ,by positivity,?_⟩
  intro x s hx hs₀ hs'
  have hu := hd (x:=x) (by rw [Metric.mem_closedBall,Real.dist_eq];exact hx.trans (min_le_right _ _))
  have hs₁ := hs'.trans (min_le_left _ _)
  have hk := hK.norm_sub_le (show s ∈ Icc (0:ℝ) 1 from ⟨hs₀,hs₁⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [sinh_zero,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs,abs_of_nonneg hs₀] at hk
  rw [abs_of_nonpos (hb.H_nonpos hs x s)]
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) hs₀
  linarith [(le_abs_self _).trans hu.1,H_lower (p:=p) hb x hs₀,
    mul_nonneg K.coe_nonneg (sq_nonneg (x-p)),mul_nonneg hB.le (sq_nonneg s)]
end Split509

end
end
/-! ### Upstream module `Proof509/ConvexLine.lean` -/

/-! ### Upstream module `Proof509/HDuality.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
open Weak
variable {q : ℂ[X]} {r x y : ℝ}

variable {R : Weak.Test}

lemma vert_recover (hR : ContDiff ℝ ∞ R) (x s : ℝ) :
    prim (ds R) (x,s) = R (x,s) - R (x,0) := by
  have hc : Continuous (fun t => ds R (x,t)) := (ds_inf hR).continuous.comp (by fun_prop)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => R (x,t)) (fun t _ => ds_eq (hR.differentiable (by simp)) x t)
    (hc.intervalIntegrable _ _)

lemma twice_recover (hR : ContDiff ℝ ∞ R) (h0 : ∀ x, ds R (x,0)=0) (x s : ℝ) :
    prim (prim (ds (ds R))) (x,s) = R (x,s) - R (x,0) := by
  have he : prim (ds (ds R)) = ds R := by
    funext u
    rw [vert_recover (ds_inf hR) u.1 u.2,h0,sub_zero]
  rw [he,vert_recover hR]

lemma twice_hinge (hR : ContDiff ℝ ∞ R) (h0 : ∀ x, ds R (x,0)=0) (x s : ℝ) (hs : 0 ≤ s) :
    R (x,s) - R (x,0) = ∫ t in Ici 0, (max s t - t) * ds (ds R) (x,t) := by
  rw [← twice_recover hR h0,twice_eq (ds_inf (ds_inf hR)),intervalIntegral.integral_of_le hs,
    setIntegral_congr_set Ioc_ae_eq_Icc,← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  simp only [indicator,mem_Icc,mem_Ici]
  split_ifs <;> grind

lemma vert_compact {B : Weak.Test} (hk : HasCompactSupport B) (x : ℝ) :
    HasCompactSupport (fun s => B (x,s)) := by
  have he : Isometry (fun s : ℝ => (x,s)) :=
    Isometry.of_dist_eq (fun s t => by simp [Prod.dist_eq])
  exact hk.comp_isClosedEmbedding he.isClosedEmbedding

lemma twice_section_int {B : Weak.Test} (hc : Continuous B) (hk : HasCompactSupport B)
    (x s : ℝ) : IntegrableOn (fun t => (max s t - t) * B (x,t)) (Ici 0) := by
  have hh : Continuous (fun t => (max s t - t) * B (x,t)) :=
    Continuous.mul (by fun_prop) (hc.comp (by fun_prop))
  exact (hh.integrable_of_hasCompactSupport ((vert_compact hk x).mul_left
    (f:=fun t => max s t - t))).integrableOn

lemma hinge_difference (hR : ContDiff ℝ ∞ R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) (x s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    R (x,s) - R (x,v) = ∫ t in Ici 0, (max s t - max v t) * ds (ds R) (x,t) := by
  have hc := (ds_inf (ds_inf hR)).continuous
  rw [←sub_sub_sub_cancel_right _ _ (R (x,0)),twice_hinge hR h0 x s hs,twice_hinge hR h0 x v hv,
    ← integral_sub (twice_section_int hc hk x s) (twice_section_int hc hk x v)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  ring

lemma Balanced.clipped_exact (hb : Balanced q r) (p x s : ℝ) :
    (∫ y, clippedDiff (profile q r) x s y) = H (profile q r) p x s + W (profile q r) p := by
  have he : clippedDiff (profile q r) x s = fun t =>
      profile q r x t - G x t + hinge (profile q r) G x t s := by
    funext t
    unfold clippedDiff hinge
    grind
  have hi : Integrable (fun t => hinge (profile q r) G x t s) := by
    refine (hb.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hc' : Continuous (fun t => hinge (profile q r) G x t s) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  rw [he,integral_add (hb.integrable x) hi,H,deficit,W,W]
  ring

lemma Balanced.clipped_fubini (hb : Balanced q r) (x : ℝ) {B : Weak.Test}
    (hc : Continuous B) (hk : HasCompactSupport B) :
    Integrable (Function.uncurry (fun y s => clippedDiff (profile q r) x s y * B (x,s)))
      (volume.prod (volume.restrict (Ici 0))) := by
  have hc' : Continuous (fun t => B (x,t)) := hc.comp (by fun_prop)
  have hi := hc'.integrable_of_hasCompactSupport (μ:=volume) (vert_compact hk x)
  refine ((hb.integrable x).norm.mul_prod hi.norm.integrableOn).mono' ?_ ?_
  · have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hh : Continuous (fun t : ℝ × ℝ => clippedDiff (profile q r) x t.2 t.1 * B (x,t.2)) :=
      (((h1.comp continuous_fst).max continuous_snd).sub
        ((h2.comp continuous_fst).max continuous_snd)).mul (hc'.comp continuous_snd)
    exact hh.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) (norm_nonneg _)

lemma Balanced.H_line (hb : Balanced q r) (p x : ℝ)
    (hR : ContDiff ℝ ∞ R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) :
    (∫ y, R (x,profile q r x y) - R (x,G x y)) =
      ∫ s in Ici 0, (H (profile q r) p x s + W (profile q r) p) * ds (ds R) (x,s) := by
  calc
    _ = ∫ y, ∫ s in Ici 0, clippedDiff (profile q r) x s y * ds (ds R) (x,s) := by
      exact integral_congr_ae (Eventually.of_forall fun y =>
        hinge_difference hR hk h0 x _ _ (prof_nn hb.degree hb.radius x y) (G_nonneg x y))
    _ = _ := by
      rw [integral_integral_swap (hb.clipped_fubini x (ds_inf (ds_inf hR)).continuous hk)]
      apply setIntegral_congr_fun measurableSet_Ici
      intro s _
      dsimp only
      rw [integral_mul_const,hb.clipped_exact p x s]

theorem Balanced.H_duality (hb : Balanced q r) (p : ℝ)
    (hR : ContDiff ℝ ∞ R) (hX : Weak.Horiz R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) :
    (∫ z, (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R) z) =
    ∫ x, ∫ s in Ici 0, (H (profile q r) p x s + W (profile q r) p) * ds (ds R) (x,s) := by
  have hc := (ds_inf (ds_inf hR)).continuous
  obtain ⟨L,hL⟩ := prim_prim_lip hc hk
  have hl (x : ℝ) : LipschitzWith L (fun s => R (x,s)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hh := (hL _ hc (fun _ => le_rfl) x).dist_le_mul s t
    simp only [twice_recover hR h0,Real.dist_eq,sub_sub_sub_cancel_right] at hh
    simpa [Real.dist_eq] using hh
  rw [diff_fubini hb hR.continuous hX hl]
  exact integral_congr_ae (Eventually.of_forall fun x => hb.H_line p x hR hk h0)
end Split509

end
end
/-! ### Upstream module `Proof509/WeakDuality.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {A L M : Test}

def weight (q : ℂ[X]) (r p : ℝ) (u : ℝ × ℝ) : ℝ := H (profile q r) p u.1 u.2

lemma weight_cont (hb : Balanced q r) (p : ℝ) : Continuous (weight q r p) := by
  obtain ⟨B,_,h⟩ := hb.base
  have hc : Continuous (fun u : ℝ × ℝ => ∫ t, clippedDiff (profile q r) u.1 u.2 t) := by
    refine continuous_of_dominated (F := fun u : ℝ × ℝ => clippedDiff (profile q r) u.1 u.2)
      (fun u => (hb.clipped_int u.1 u.2).aestronglyMeasurable) ?_
      (integrable_inv_one_add_sq.const_mul B) ?_
    · intro u
      filter_upwards with t
      exact (abs_max_sub_max_le_abs _ _ _).trans (h u.1 t)
    filter_upwards with t
    have hg : Continuous (fun u : ℝ × ℝ => profile q r u.1 t) :=
      (green_continuous q hb.radius).comp (show Continuous (fun w : ℝ × ℝ => xy w.1 t) by unfold xy; fun_prop)
    have hG : Continuous (fun u : ℝ × ℝ => G u.1 t) :=
      slit_continuous.comp (show Continuous (fun w : ℝ × ℝ => xy w.1 t) by unfold xy; fun_prop)
    unfold clippedDiff
    exact (hg.max continuous_snd).sub (hG.max continuous_snd)
  have he : weight q r p = fun u : ℝ × ℝ =>
      (∫ t, clippedDiff (profile q r) u.1 u.2 t) - W (profile q r) p := by
    ext u
    rw [hb.clipped_exact p,add_sub_cancel_right]
    rfl
  rw [he];exact hc.sub continuous_const

theorem TensorTest.duality (ht : TensorTest A L M) (hb : Balanced q r) (p : ℝ)
    (ha : ∀ x, ds A (x,0)=0) (hl : ∀ x, L (x,0)=0) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      ∫ u, weight q r p u * curl A L M u ∂upperVolume := by
  have hk : HasCompactSupport (ds (ds (scalar A L M))) := ht.second.symm ▸ ht.curl_compact
  have hC : Integrable (curl A L M) upperVolume :=
    ht.curl_smooth.continuous.integrable_of_hasCompactSupport ht.curl_compact
  have hi : Integrable (fun u => weight q r p u * curl A L M u) upperVolume :=
    ((weight_cont hb p).mul ht.curl_smooth.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := weight q r p) ht.curl_compact)
  have hi' := hC.const_mul (W (profile q r) p)
  rw [ht.balance hb,diff,hb.H_duality p ht.smooth ht.horiz hk (ht.edge ha hl),ht.second]
  have hh : Integrable (fun u => (weight q r p u + W (profile q r) p) * curl A L M u) upperVolume := by
    simp only [add_mul]; exact hi.add hi'
  have he := integral_prod _ hh
  change (∫ x, ∫ s in Ici 0, (weight q r p (x,s) + W (profile q r) p) * curl A L M (x,s)) = _
  rw [← he]
  simp only [add_mul]
  rw [integral_add hi hi',integral_const_mul,ht.curl_zero ha hl,mul_zero,add_zero]

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakParity.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

namespace Weak

abbrev Pt := ℝ × ℝ
def reflect (u : Pt) : Pt := (u.1,-u.2)

def Parity (B : Test) (a : ℝ) : Prop := ∀ u, B (reflect u) = a * B u
variable {B C : Test} {a b : ℝ}

lemma Parity.dx (hb : Parity B a) (hd : Differentiable ℝ B) : Parity (Split509.dx B) a := by
  rintro ⟨x,s⟩
  have he : (fun t => B (t,-s)) = fun t => a * B (t,s) :=
    funext fun t => hb (t,s)
  have hh := dx_eq hd x (-s)
  rw [he] at hh
  exact hh.unique ((dx_eq hd x s).const_mul a)

lemma Parity.ds (hb : Parity B a) (hd : Differentiable ℝ B) : Parity (Split509.ds B) (-a) := by
  rintro ⟨x,s⟩
  have he : (fun t => B (x,-t)) = fun t => a * B (x,t) :=
    funext fun t => hb (x,t)
  have hh : HasDerivAt (fun t => B (x,-t)) (Split509.ds B (x,-s) * -1) s :=
    (ds_eq hd x (-s)).comp s (hasDerivAt_id' s).neg
  rw [he] at hh
  have hu := hh.unique ((ds_eq hd x s).const_mul a)
  change Split509.ds B (x,-s) = -a * Split509.ds B (x,s)
  linarith

lemma Parity.zero (hb : Parity B (-1)) (x : ℝ) : B (x,0)=0 := by
  have h := hb (x,0)
  rw [reflect,neg_zero] at h
  linarith

lemma Parity.mul (hb : Parity B a) (hc : Parity C b) : Parity (B*C) (a*b) := by
  intro u
  rw [Pi.mul_apply,Pi.mul_apply,hb,hc]
  ring

lemma integral_reflect (B : Test) : (∫ u, B (reflect u)) = ∫ u, B u := by
  have h : MeasurePreserving reflect :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact h.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.neg ℝ)).measurableEmbedding B

lemma even_real {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ s, f (-s) = f s) :
    (∫ s, f s) = 2 * ∫ s in Ici 0, f s := by
  have h₀ : (∫ s in Ici 0, f s) = ∫ s in Iic 0, f s := by
    rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Iic,
      ← integral_neg_eq_self ((Ici 0).indicator f) volume]
    simp [indicator,he]
  have hi := intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn
  rw [←h₀,← integral_Ici_eq_integral_Ioi] at hi
  linarith

lemma even_double (hf : Integrable B) (he : Parity B 1) :
    (∫ u, B u) = 2 * ∫ u, B u ∂upperVolume := by
  have hf' : Integrable B ((volume : Measure ℝ).prod volume) := hf
  have hu : Integrable B upperVolume := hf'.mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [Measure.volume_eq_prod,integral_prod _ hf',integral_prod _ hu,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf'.prod_right_ae] with x hx
  exact even_real hx (fun s => by simpa [reflect] using he (x,s))

/-- The extension is even in the value coordinate. -/
def evenExt (B : Test) (u : Pt) : ℝ := B (u.1,|u.2|)

lemma parity_evenExt (B : Test) : Parity (evenExt B) 1 := by
  intro u
  simp [evenExt,reflect]

lemma weight_even {q : ℂ[X]} {r : ℝ} (hb : Balanced q r) (p : ℝ) : Continuous (evenExt (weight q r p)) :=
  (weight_cont hb p).comp (show Continuous (fun u : Pt => (u.1,|u.2|)) by fun_prop)

lemma upper_nonneg : ∀ᵐ u ∂upperVolume, 0 ≤ u.2 := by
  exact (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {u : Pt | 0 ≤ u.2})).mpr
    (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ici)

lemma upper_evenExt (B : Test) : evenExt B =ᵐ[upperVolume] B := by
  filter_upwards [upper_nonneg] with u hu
  simp [evenExt,abs_of_nonneg hu]

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakConvolution.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- Mollification with the smooth kernel on the right, for differentiation. -/
def smear (k f : Test) : Test := convolution f k (ContinuousLinearMap.mul ℝ ℝ) volume

lemma smear_eq (k f : Test) (u : Pt) : smear k f u = ∫ v, f v * k (u-v) := rfl

variable {k f g : Test} {a : ℝ}

lemma smear_smooth (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (smear k f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hk

lemma smear_compact (hk : HasCompactSupport k) (hf : HasCompactSupport f) :
    HasCompactSupport (smear k f) :=
  hf.convolution (ContinuousLinearMap.mul ℝ ℝ) hk

lemma smear_diff (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f)
    (e : Pt) : (fun u => fderiv ℝ (smear k f) u e) =
      smear (fun z => fderiv ℝ k z e) f := by
  ext u
  have hh : ContDiff ℝ 1 k := hk.of_le (by simp)
  have he := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hh u
  have hi := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Pt) hf
    (contDiff_one_iff_fderiv.mp hh).2 u
  rw [smear,he.fderiv,convolution,ContinuousLinearMap.integral_apply hi]
  rfl

lemma smear_x (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    dx (smear k f) = smear (dx k) f := smear_diff hk hc hf (1,0)

lemma smear_s (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    ds (smear k f) = smear (ds k) f := smear_diff hk hc hf (0,1)

lemma smear_parity (hk : Parity k 1) (hf : Parity f a) : Parity (smear k f) a := by
  intro u
  rw [smear_eq,← integral_reflect (fun v => f v * k (reflect u - v)),smear_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : reflect u - reflect v = reflect (u-v) := by
    ext <;> simp [reflect]
    ring
  rw [he,hk,hf,one_mul,mul_assoc]

lemma smear_adj (hk : Continuous k) (hc : HasCompactSupport k) (he : ∀ u, k (-u) = k u)
    (hf : Integrable f) (hg : Continuous g) {C : ℝ} (hb : ∀ u, ‖g u‖ ≤ C) :
    (∫ u, g u * smear k f u) = ∫ v, f v * smear k g v := by
  have hi : Integrable (fun z : Pt × Pt => f z.2 * k (z.1-z.2)) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (hk.integrable_of_hasCompactSupport hc)
  have hI : Integrable (Function.uncurry (fun u v => g u * (f v * k (u-v))))
      (volume.prod volume) :=
    hi.bdd_mul (hg.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.1)
  simp only [smear_eq,← integral_const_mul]
  rw [integral_integral_swap hI]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    integral_congr_ae (Eventually.of_forall fun u => ?_))
  dsimp only
  rw [← he (u-v),neg_sub]
  ring

lemma invert_diff (hk : ContDiff ℝ ∞ k) (he : ∀ u, k (-u) = a * k u) (e u : Pt) :
    fderiv ℝ k (-u) e = (-a) * fderiv ℝ k u e := by
  have hd := hk.differentiable (by simp)
  have hi : HasFDerivAt (fun v : Pt => k (-v)) ((fderiv ℝ k (-u)).comp
      (-(ContinuousLinearMap.id ℝ Pt))) u :=
    (hd (-u)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
  have hh : HasFDerivAt (fun v : Pt => a * k v) (a • (fderiv ℝ k u)) u :=
    (hd u).hasFDerivAt.const_smul a
  rw [show (fun v : Pt => k (-v)) = _ from funext he] at hi
  have h := congrArg (fun T : Pt →L[ℝ] ℝ => T e) (hi.unique hh)
  simp at h
  linarith

lemma invert_even_twice (hk : ContDiff ℝ ∞ k) (he : ∀ u, k (-u) = k u) (e d u : Pt) :
    fderiv ℝ (fun z => fderiv ℝ k z e) (-u) d = fderiv ℝ (fun z => fderiv ℝ k z e) u d := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ k z e) :=
    (hk.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  have ht : ∀ u, k (-u) = 1 * k u := fun u => by rw [he,one_mul]
  simpa only [neg_neg,one_mul] using invert_diff h1 (invert_diff hk ht e) d u

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakKernel.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- Signed reflection for the mixed coefficient. -/
def oddExt (B : Test) (u : Pt) : ℝ := (if u.2 = 0 then 0 else if u.2 < 0 then -1 else 1) * B (u.1,|u.2|)

lemma parity_oddExt (B : Test) : Parity (oddExt B) (-1) := by
  intro u
  simp only [oddExt,reflect,neg_eq_zero,neg_lt_zero,abs_neg]
  rcases lt_trichotomy u.2 0 with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

structure Kernel (k : Test) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  refl : Parity k 1
  inv : ∀u, k (-u) = k u
  nonneg : ∀u, 0 ≤ k u
  mass : (∫u,k u) = 1
  support : ∀u, δ ≤ ‖u‖ → k u=0

variable {k f : Test} {δ : ℝ}

lemma smear_shift (k f : Test) (u : Pt) : smear k f u = ∫v,f (u-v) * k v := by
  rw [smear_eq,←integral_sub_left_eq_self (fun v => f (u-v) * k v) volume u]
  simp

lemma Kernel.int (hk : Kernel k δ) : Integrable k :=
  hk.smooth.continuous.integrable_of_hasCompactSupport hk.compact

lemma Kernel.avg (hk : Kernel k δ) {C : ℝ} (hb : ∀v, ‖v‖ < δ → ‖f v‖ ≤ C) :
    ‖∫v, f v * k v‖ ≤ C := by
  calc
    _ ≤ ∫v, C * k v := by
      refine norm_integral_le_of_norm_le (hk.int.const_mul C) ?_
      filter_upwards with v
      rcases lt_or_ge ‖v‖ δ with hv|hv
      · rw [norm_mul,Real.norm_eq_abs (k v),abs_of_nonneg (hk.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hb v hv) (hk.nonneg _)
      simp [hk.support _ hv]
    _ = _ := by rw [integral_const_mul,hk.mass,mul_one]

lemma Kernel.bound (hk : Kernel k δ) (_hf : Integrable f) (C : ℝ)
    (hb : ∀u, ‖f u‖ ≤ C) (u : Pt) : ‖smear k f u‖ ≤ C := by
  rw [smear_shift]
  exact hk.avg fun _ _ => hb _

lemma Kernel.int_shift (hk : Kernel k δ) (hf : LocallyIntegrable f) (u : Pt) :
    Integrable (fun v => f (u-v) * k v) := by
  have hh : Integrable (fun v => f v * k (u-v)) := hk.compact.convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hf hk.smooth.continuous u
  simpa using hh.comp_sub_left u

lemma Kernel.approx (hk : Kernel k δ) (hf : LocallyIntegrable f) (u : Pt)
    {C : ℝ} (hb : ∀v, ‖v‖ < δ → ‖f (u-v) - f u‖ ≤ C) : ‖smear k f u - f u‖ ≤ C := by
  have hh := hk.avg (f := fun v => f (u-v)-f u) hb
  simp only [sub_mul] at hh
  rw [integral_sub (hk.int_shift hf u) (hk.int.const_mul _),integral_const_mul,hk.mass,mul_one,
    ←smear_shift] at hh
  exact hh

lemma smear_lim {k : ℕ → Test} {δ : ℕ → ℝ} (hf : Integrable f) (hK : ∀n, Kernel (k n) (δ n))
    (hd : Tendsto δ atTop (𝓝 0)) {u : Pt} (hc : ContinuousAt f u) :
    Tendsto (fun n => smear (k n) f u) atTop (𝓝 (f u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hpos,h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [hd.eventually (gt_mem_nhds hpos)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((hK n).approx hf.locallyIntegrable u ?_) (half_lt_self hε)
  intro v hv
  rw [← dist_eq_norm]
  apply le_of_lt (h _)
  simpa [dist_eq_norm] using hv.trans hn

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/RegDensity.lean` -/

section

open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
open Weak
variable {f : Test} {g h : ℂ → ℝ} {w : ℝ × ℝ} {z : ℂ}

lemma dx_smooth {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f w) :
    ContDiffAt ℝ n (dx f) w :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma ds_smooth {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f w) :
    ContDiffAt ℝ n (ds f) w :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma mixed (hf : ContDiffAt ℝ 2 f w) : dx (ds f) w = ds (dx f) w := by
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have ht (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ f t a) w b = fderiv ℝ (fderiv ℝ f) w b a := by
    change fderiv ℝ (fun t => fderiv ℝ f t ((fun _ : ℝ × ℝ => a) t)) w b = _
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  unfold dx ds
  rw [ht,ht]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

lemma ed_eq (e : ℂ) (he : g =ᶠ[𝓝 z] h) : ed e g =ᶠ[𝓝 z] ed e h := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with u hu
  unfold ed; rw [hu]

lemma ed2_eq (e : ℂ) (he : g =ᶠ[𝓝 z] h) : ed e (ed e g) z = ed e (ed e h) z :=
  (ed_eq e (ed_eq e he)).eq_of_nhds

lemma graph_dd (e : ℂ) (hf : ContDiffAt ℝ 2 f (z.re, g z)) (hg : HarmonicAt g z) :
    ed e (ed e (atGraph g f)) z =
      dx (dx f) (z.re,g z) * e.re^2 + 2 * dx (ds f) (z.re,g z) * e.re * ed e g z +
        ds (ds f) (z.re,g z) * (ed e g z)^2 + ds f (z.re,g z) * ed e (ed e g) z := by
  have ht : DifferentiableAt ℝ (fun u : ℂ => (u.re,g u)) z :=
    Complex.reCLM.differentiableAt.prodMk (hg.1.differentiableAt (by norm_num))
  have he : ed e (atGraph g f) =ᶠ[𝓝 z] fun u =>
      atGraph g (dx f) u * e.re + atGraph g (ds f) u * ed e g u := by
    filter_upwards [ht.continuousAt.eventually (hf.eventually (by norm_num)),hg.eventually]
      with u hu hv
    exact ed_graph_diff e (hu.differentiableAt (by norm_num)) (hv.1.differentiableAt (by norm_num))
  have hx := (dx_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
  have hs := (ds_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
  have h₁ : DifferentiableAt ℝ (atGraph g (dx f)) z := hx.comp z ht
  have h₂ : DifferentiableAt ℝ (atGraph g (ds f)) z := hs.comp z ht
  have h₃ := (ed_smooth e hg).differentiableAt one_ne_zero
  rw [(ed_eq e he).eq_of_nhds]
  rw [ed]
  rw [fderiv_fun_add (h₁.mul_const _) (h₂.fun_mul h₃),fderiv_mul_const h₁, fderiv_fun_mul h₂ h₃]
  simp only [add_apply,smul_apply,smul_eq_mul]
  have h₄ := ed_graph_diff e hx (hg.1.differentiableAt (by norm_num))
  have h₅ := ed_graph_diff e hs (hg.1.differentiableAt (by norm_num))
  rw [← mixed hf] at h₄
  simp only [ed] at h₄ h₅ ⊢
  rw [h₄,h₅]
  unfold atGraph
  ring

def conformal (c : ℝ) (a : ℂ) (z : ℂ) := c • (z-a)

lemma conformal_F (c : ℝ) (a z : ℂ) :
    HasFDerivAt (conformal c a) (c • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id z).sub_const a).const_smul c

lemma conformal_ed {c : ℝ} {a : ℂ} (e : ℂ)
    (hh : DifferentiableAt ℝ g (conformal c a z)) :
    ed e (g ∘ conformal c a) z = c * ed e g (conformal c a z) := by
  rw [ed,(hh.hasFDerivAt.comp z (conformal_F c a z)).fderiv]
  change fderiv ℝ g _ (c • e) = _
  rw [map_smul]; rfl

lemma conformal_ed2 {c : ℝ} {a : ℂ} (e : ℂ)
    (hh : HarmonicAt g (conformal c a z)) :
    ed e (ed e (g ∘ conformal c a)) z = c * (c * ed e (ed e g) (conformal c a z)) := by
  have he : ed e (g ∘ conformal c a) =ᶠ[𝓝 z] fun u => c * (ed e g ∘ conformal c a) u := by
    filter_upwards [(conformal_F c a z).continuousAt.eventually hh.eventually] with u hu
    exact conformal_ed e (hu.1.differentiableAt (by norm_num))
  have hd := (ed_smooth e hh).differentiableAt one_ne_zero
  have h' := hd.comp z (conformal_F c a z).differentiableAt
  rw [(ed_eq e he).eq_of_nhds,ed,fderiv_const_mul h',← conformal_ed e hd];rfl

lemma conformal_harm {c : ℝ} {a : ℂ} (hh : HarmonicAt g (conformal c a z)) :
    ed 1 (ed 1 (g ∘ conformal c a)) z +
      ed Complex.I (ed Complex.I (g ∘ conformal c a)) z = 0 := by
  rw [conformal_ed2 1 hh, conformal_ed2 Complex.I hh, ← mul_add,← mul_add,ed_harm hh, mul_zero,
    mul_zero]

variable {p x s : ℝ}

lemma U_atGraph (hp : -2 < p) :
    atGraph slitGreen (Function.uncurry (F p)) =
      slitGreen ∘ conformal ((ratio p)⁻¹) (midpoint p) := by
  ext u
  have h := transplant_slit p u.re u.im
  rw [G,to_plane,U_is_slit hp,to_plane] at h
  unfold atGraph Function.uncurry
  rw [h,Function.comp_apply,conformal,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

lemma conformal_slit (hp : -2 < p) (hp' : p < 2) (hz : z ∉ slit) :
    conformal ((ratio p)⁻¹) (midpoint p) z ∉ slit := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  intro ht
  apply hz
  simp only [slit,conformal, Complex.smul_re,Complex.smul_im, Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,sub_zero,smul_eq_mul,mem_ofPred_eq,abs_le] at ht ⊢
  obtain ⟨hy,h1,h2⟩ := ht
  rw [inv_mul_eq_div, le_div_iff₀ ha] at h1
  rw [inv_mul_eq_div, div_le_iff₀ ha] at h2
  exact ⟨(mul_eq_zero.mp hy).resolve_left (inv_ne_zero ha.ne'), by
    unfold midpoint ratio at h1 h2
    constructor <;> linarith⟩

lemma upper_graph (hp : -2 < p) (hp' : p < 2) (hz : z ∉ slit)
    (hf : ContDiffAt ℝ 2 f (z.re,slitGreen z))
    (he : atGraph slitGreen f =ᶠ[𝓝 z] atGraph slitGreen (Function.uncurry (F p))) :
    dx (dx f) (z.re,slitGreen z) + 2 * ed 1 slitGreen z * dx (ds f) (z.re,slitGreen z) +
      (ed 1 slitGreen z ^ 2 + ed Complex.I slitGreen z ^ 2) * ds (ds f) (z.re,slitGreen z) = 0 := by
  rw [U_atGraph hp] at he
  have hh := slit_harmonic hz
  have hu := conformal_harm (slit_harmonic (conformal_slit hp hp' hz))
  rw [← ed2_eq 1 he, ← ed2_eq Complex.I he, graph_dd 1 hf hh,
    graph_dd Complex.I hf hh,Complex.one_re,Complex.I_re] at hu
  linear_combination hu - ds f (z.re,slitGreen z) * ed_harm hh

lemma upper_PDE (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f (x,s))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    let z := xy x (height x s)
    dx (dx f) (x,s) + 2 * ed 1 slitGreen z * dx (ds f) (x,s) +
      (ed 1 slitGreen z ^ 2 + ed Complex.I slitGreen z ^ 2) * ds (ds f) (x,s) = 0 := by
  let z := xy x (height x s)
  have heq : (z.re,slitGreen z) = (x,s) := Prod.ext (xy_re _ _) (G_height hb)
  have hz : z ∉ slit := fun hn => hs.ne ((slit_zero z).mpr hn |>.symm.trans (G_height hb))
  have hg : atGraph slitGreen f =ᶠ[𝓝 z] atGraph slitGreen (Function.uncurry (F p)) := by
    have hc : Tendsto (fun u : ℂ => (u.re,slitGreen u)) (𝓝 z) (𝓝 (x,s)) :=
      heq ▸ (Complex.continuous_re.prodMk slit_continuous).tendsto z
    filter_upwards [hc.eventually he] with u hu
    have h : b u.re ≤ slitGreen u := by
      have h' := vertical_mono (show |(0:ℝ)| ≤ |u.im| by simp) u.re
      unfold G at h'
      rw [to_plane] at h'
      exact h'
    exact (hu h).symm
  have hf' : ContDiffAt ℝ 2 f (z.re,slitGreen z) := heq ▸ hf
  simpa only [heq] using upper_graph hp hp' hz hf' hg

def density (f : Test) (u : ℝ × ℝ) :=
  2 * ((dx (ds f) u)^2 - ds (ds f) u * dx (dx f) u)

lemma upper_nonneg (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f (x,s))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    0 ≤ density f (x,s) :=
  (upper_density _ _ _ _ _ (upper_PDE hp hp' hb hs hf he)).2

end Chart

end Split509

end
end
/-! ### Upstream module `Proof509/RegCrease.lean` -/

section

/-!
Second-order jets on the confocal crease. The tangential Hessian of
the upper chart vanishes by harmonicity and evenness of G. The second
trace derivative is therefore b'' F_s⁺; no differentiation of √height.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
open Weak
variable {p x s : ℝ} {f g : Test}

lemma b_pos (hx : 2 < |x|) : 0 < b x :=
  lt_of_le_of_ne (G_nonneg x 0) fun h => not_le.mpr hx (by
    simpa [slit] using ((slit_zero _).mp h.symm).2)

lemma b_right (hx : 2 ≤ x) : b x = arcosh (x/2) := by
  rw [b,G,slitGreen,major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x - -2),abs_of_nonneg (by linarith : 0 ≤ x-2)]
  congr 1;ring

lemma b_side (hx : 2 < |x|) :
    ∃ c : ℝ, 1 < c*x ∧ b =ᶠ[𝓝 x] fun u => arcosh (c*u) := by
  rcases lt_abs.mp hx with h|h
  · refine ⟨1/2, by linarith,?_⟩
    filter_upwards [lt_mem_nhds h] with u hu
    rw [b_right hu.le];congr 1;ring
  · refine ⟨-1/2, by linarith,?_⟩
    filter_upwards [gt_mem_nhds (show x < -2 by linarith)] with u hu
    rw [b_left hu.le];congr 1;ring

lemma b_smooth (hx : 2 < |x|) : ContDiffAt ℝ ⊤ b x := by
  obtain ⟨c,hc,he⟩ := b_side hx
  exact ((contDiffAt_arcosh hc).fun_comp x (f := fun u => c*u) (by fun_prop)).congr_of_eventuallyEq he

lemma b_dx (hx : 2 < |x|) : deriv b x = ed 1 slitGreen (xy x 0) := by
  have hd := (slit_off.harmonic _ (b_pos hx).ne').1.differentiableAt (by norm_num)
  have he : HasDerivAt (fun t => xy t 0) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  exact (hd.hasFDerivAt.comp_hasDerivAt x he).deriv

lemma b_dy (hx : 2 < |x|) : ed Complex.I slitGreen (xy x 0) = 0 := by
  have hd := (slit_off.harmonic _ (b_pos hx).ne').1.differentiableAt (by norm_num)
  have he : HasDerivAt (xy x) Complex.I 0 := by
    unfold xy
    simpa only [Complex.real_smul,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const Complex.I).const_add (x:ℂ))
  have hm : IsLocalMin (G x) 0 :=
    Eventually.of_forall (fun t => vertical_mono (by simp) x)
  exact hm.hasDerivAt_eq_zero (hd.hasFDerivAt.comp_hasDerivAt 0 he)

def td (f : Test) (x : ℝ) :=
  dx f (x,b x) + deriv b x * ds f (x,b x)

def th (f : Test) (x : ℝ) :=
  dx (dx f) (x,b x) + 2 * deriv b x * dx (ds f) (x,b x) +
    (deriv b x)^2 * ds (ds f) (x,b x)

lemma trace_first (hx : 2 < |x|) (hf : DifferentiableAt ℝ f (x,b x)) :
    HasDerivAt (fun u => f (u,b u)) (td f x) x := by
  have hb := ((b_smooth hx).differentiableAt (by simp)).hasDerivAt
  have h := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hb)
  rw [show ((1,deriv b x) : ℝ × ℝ) = (1,0) + deriv b x • ((0,1) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul] at h
  exact h

lemma trace_second (hx : 2 < |x|) (hf : ContDiffAt ℝ 2 f (x,b x)) :
    HasDerivAt (td f) (th f x + deriv (deriv b) x * ds f (x,b x)) x := by
  have h₁ := trace_first hx ((dx_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero)
  have h₂ := trace_first hx ((ds_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero)
  have hb := (((b_smooth hx).derivWithin (by simp : (1:ℕ∞ω)+1 ≤ ⊤)).differentiableAt one_ne_zero).hasDerivAt
  convert! h₁.add (hb.fun_mul h₂) using 1
  unfold td th
  rw [← mixed hf]
  ring

lemma trace_equal (hx : 2 < |x|) (hf : ContDiffAt ℝ 2 f (x,b x))
    (hg : ContDiffAt ℝ 2 g (x,b x))
    (he : (fun t => f (t,b t)) =ᶠ[𝓝 x] fun t => g (t,b t)) :
    td f x = td g x ∧
      th f x + deriv (deriv b) x * ds f (x,b x) = th g x + deriv (deriv b) x * ds g (x,b x) := by
  have hc : ContinuousAt (fun t => (t,b t)) x := continuousAt_id.prodMk_nhds b_continuous.continuousAt
  have ht : td f =ᶠ[𝓝 x] td g := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx), he.deriv,
      hc.eventually (hf.eventually (by norm_num)),hc.eventually (hg.eventually (by norm_num))]
      with u hu he hf' hg'
    rw [← (trace_first hu (hf'.differentiableAt (by norm_num))).deriv,he,
      (trace_first hu (hg'.differentiableAt (by norm_num))).deriv]
  exact ⟨ht.eq_of_nhds, (trace_second hx hf).unique
    ((trace_second hx hg).congr_of_eventuallyEq ht)⟩

lemma crease_upper (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|)
    (hf : ContDiffAt ℝ 2 f (x,b x))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,b x), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    th f x = 0 := by
  have h := upper_PDE hp hp' le_rfl (b_pos hx) hf he
  have hh : height x (b x) = 0 := by rw [b,height_of_G,abs_zero]
  dsimp only at h
  rw [hh,b_dy hx,zero_pow (by decide : 2 ≠ 0),add_zero,← b_dx hx] at h
  exact h

/-- Canonical upper and lower branches, in a neighbourhood of their respective
closed domains away from the single pole. Values outside those neighbourhoods
are immaterial. -/
def high (p : ℝ) : Test := fun u =>
  if u.1 < p then axisBranch p u.1 u.2 else arcosh (axisP p u.1 u.2)
def low (p : ℝ) : Test := fun u =>
  if u.1 < 0 then u.2 * leftSlope p u.1 else arcosh ((2*u.1+2-p)/(p+2))

lemma F_high (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) :
    F p x s = high p (x,s) := by
  by_cases hx : x < p
  · exact (F_axisBranch hp hp' hb hx).trans (if_pos hx).symm
  exact (F_axis hb p).trans (if_neg hx).symm

lemma F_low (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (hs : 0 ≤ s) (hu : s ≤ b x) :
    F p x s = low p (x,s) := by
  rcases le_abs'.mp hx with h|h
  · exact (F_left hp h hs hu).trans (if_pos (show x < 0 by linarith)).symm
  exact (F_right hp' h hu).trans (if_neg (show ¬x < 0 by linarith)).symm

lemma high_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hn : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (high p) (x,s) := by
  rcases lt_trichotomy x p with h|h|h
  · apply (axisBranch_smooth hp hp' hb h).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with u hu
    exact if_pos hu
  · subst x
    have h₀ : b p = 0 := (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])
    have hlt : b p < s := lt_of_le_of_ne hb (by rw [h₀];exact (hn.resolve_left (by simp)).symm)
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hb hn
    apply hf.congr_of_eventuallyEq
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd hlt,he] with u hu hv
    exact (F_high hp hp' hu.le).symm.trans (hv hu.le)
  · have hh := axisP_large hp hp' hb (.inl h)
    apply ((contDiffAt_arcosh (n := ⊤) hh).fun_comp (x,s)
      (f := Function.uncurry (axisP p)) (axisP_smooth hp hp' hb hn)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with u hu
    exact if_neg hu.not_gt

lemma low_smooth (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ContDiffAt ℝ ∞ (low p) (x,s) := by
  rcases le_abs'.mp hx with h|h
  · refine (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.2 * leftSlope p z.1) (x,s) from
      contDiffAt_snd.mul ((leftSlope_smooth hp h).fun_comp (x,s) (f := Prod.fst)
        contDiffAt_fst)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show x < 0 by linarith))] with u hu
    exact if_pos hu
  · have hh : 1 < (2*x+2-p)/(p+2) := (lt_div_iff₀ (by linarith : 0 < p+2)).mpr (by linarith)
    refine ((contDiffAt_arcosh hh).fun_comp (x,s) (f := fun z : ℝ × ℝ =>
      (2*z.1+2-p)/(p+2)) (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show 0 < x by linarith))] with u hu
    exact if_neg hu.not_gt

lemma low_trace (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) :
    high p (x,b x) = low p (x,b x) := by
  rw [← F_high hp hp' le_rfl,← F_low hp hp' hx (show 0 ≤ b x from G_nonneg x 0) le_rfl]

lemma crease_high (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|) :
    th (high p) x = 0 :=
  crease_upper hp hp' hx ((high_smooth hp hp' le_rfl (.inr (b_pos hx).ne')).of_le le_top)
    (Eventually.of_forall fun _ hb => F_high hp hp' hb)

theorem crease_traces (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|) :
    td (high p) x = td (low p) x ∧
      deriv (deriv b) x * ds (high p) (x,b x) =
        th (low p) x + deriv (deriv b) x * ds (low p) (x,b x) := by
  have he : (fun t => high p (t,b t)) =ᶠ[𝓝 x] fun t => low p (t,b t) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with t ht
    exact low_trace hp hp' ht.le
  have h := trace_equal hx ((high_smooth hp hp' le_rfl (.inr (b_pos hx).ne')).of_le le_top)
    ((low_smooth hp hp' hx.le _).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) he
  rwa [crease_high hp hp' hx,zero_add] at h

lemma ds_vertical (hf : DifferentiableAt ℝ f (x,s)) :
    HasDerivAt (fun t => f (x,t)) (ds f (x,s)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' s))

lemma low_ss (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ds (ds (low p)) (x,s) = 0 := by
  let c := if x < 0 then leftSlope p x else 0
  have h : (fun t => ds (low p) (x,t)) = fun _ => c := by
    funext t
    rw [← (ds_vertical ((low_smooth hp hp' hx t).differentiableAt (by simp))).deriv]
    simp only [low,c]
    split_ifs <;> simp
  have h₁ := (low_smooth hp hp' hx s).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have h₂ := (ds_smooth (n := 1) (h₁.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [← (ds_vertical h₂).deriv,h,deriv_const']

lemma low_nonneg (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    0 ≤ density (low p) (x,s) := by
  rw [density,low_ss hp hp' hx,zero_mul,sub_zero]
  positivity

lemma high_nonneg (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s) :
    0 ≤ density (high p) (x,s) :=
  upper_nonneg hp hp' hb hs ((high_smooth hp hp' hb (.inr hs.ne')).of_le le_top)
    (Eventually.of_forall fun _ h => F_high hp hp' h)

end Chart
end Split509

end
end
/-! ### Upstream module `Proof509/RegCoeff.lean` -/

noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f φ : Test} {z : ℝ × ℝ}

/-- Select the smooth jet from the upper side of every crease. -/
def branch (p : ℝ) (z : ℝ × ℝ) : Test := if b z.1 ≤ z.2 then high p else low p
def A (p : ℝ) : Test := fun z => dx (branch p z) z ^ 2
def L (p : ℝ) : Test := fun z => 2 * dx (branch p z) z * ds (branch p z) z
def M (p : ℝ) : Test := fun z => ds (branch p z) z ^ 2

def action (f φ : Test) (z : ℝ × ℝ) :=
  dx f z ^ 2 * ds (ds φ) z - 2 * dx f z * ds f z * dx (ds φ) z + ds f z ^ 2 * dx (dx φ) z

lemma measurable_dx (f : Test) : Measurable (dx f) :=
  (show Continuous (fun t : (ℝ × ℝ) →L[ℝ] ℝ => t (1,0)) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma measurable_ds (f : Test) : Measurable (ds f) :=
  (show Continuous (fun t : (ℝ × ℝ) →L[ℝ] ℝ => t (0,1)) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma measurable_branch (p : ℝ) (D : Test → Test) (hd : ∀ f, Measurable (D f)) :
    Measurable (fun z => D (branch p z) z) := by
  have he : (fun z => D (branch p z) z) =
      fun z => if b z.1 ≤ z.2 then D (high p) z else D (low p) z := by
    funext z;unfold branch;split_ifs <;>rfl
  rw [he]
  exact Measurable.ite (measurableSet_le (b_continuous.comp continuous_fst).measurable
    continuous_snd.measurable) (hd _) (hd _)

lemma measurable_A (p : ℝ) : Measurable (A p) :=
  (measurable_branch p dx measurable_dx).pow_const _

lemma measurable_M (p : ℝ) : Measurable (M p) :=
  (measurable_branch p ds measurable_ds).pow_const _

lemma measurable_L (p : ℝ) : Measurable (L p) :=
  (measurable_const.mul (measurable_branch p dx measurable_dx)).mul
    (measurable_branch p ds measurable_ds)

end Split509.Chart

end
/-! ### Upstream module `Proof509/RegBound.lean` -/

noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f φ : Test} {z : ℝ × ℝ}

lemma tensor_norm {D : ℝ} (hd : ‖fderiv ℝ (branch p z) z‖ ^ 2 ≤ D) :
    |A p z| ≤ 2*D ∧ |L p z| ≤ 2*D ∧ |M p z| ≤ 2*D := by
  let f := branch p z
  have he (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |fderiv ℝ f z v| ≤ ‖fderiv ℝ f z‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hx : |dx f z| ≤ ‖fderiv ℝ f z‖ := he (1,0) (by simp [Prod.norm_def])
  have hs : |ds f z| ≤ ‖fderiv ℝ f z‖ := he (0,1) (by simp [Prod.norm_def])
  have hd' : ‖fderiv ℝ f z‖ ^ 2 ≤ D := hd
  change |dx f z ^ 2| ≤ _ ∧ |2 * dx f z * ds f z| ≤ _ ∧ |ds f z ^ 2| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_pow, abs_pow]
  exact ⟨by nlinarith [abs_nonneg (dx f z)], by nlinarith [abs_nonneg (ds f z)],
    by nlinarith [abs_nonneg (ds f z)]⟩

theorem coeff_bound (hp : -2 < p) (hp' : p < 2) {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    (hp0 : (p,0) ∉ K) :
    ∃ C > (0:ℝ), ∀ z ∈ K, 0 ≤ z.2 → |A p z| ≤ C ∧ |L p z| ≤ C ∧ |M p z| ≤ C := by
  have hc : IsClosed {z : ℝ × ℝ | b z.1 ≤ z.2} :=
    isClosed_le (b_continuous.comp continuous_fst) continuous_snd
  have hd : IsClosed {z : ℝ × ℝ | 2 ≤ |z.1|} := isClosed_le continuous_const continuous_fst.abs
  obtain ⟨C,hC⟩ := (hk.inter_right hc).exists_bound_of_continuousOn
    (f := fderiv ℝ (high p)) (by
      rintro ⟨x,s⟩ ⟨hx,hs⟩
      have hn : x ≠ p ∨ s ≠ 0 := by
        by_contra! h
        obtain ⟨rfl,rfl⟩ := h
        exact hp0 hx
      exact ((high_smooth hp hp' hs hn).continuousAt_fderiv (by simp)).continuousWithinAt)
  obtain ⟨D,hD⟩ := (hk.inter_right hd).exists_bound_of_continuousOn
    (f := fderiv ℝ (low p)) (by
      rintro ⟨x,s⟩ ⟨_,hs⟩
      exact ((low_smooth hp hp' hs s).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨2*(C^2+D^2+1),by positivity,?_⟩
  rintro ⟨x,s⟩ hz hs
  apply tensor_norm
  dsimp only [branch]
  split_ifs with h
  · have hh := hC (x,s) ⟨hz,h⟩
    nlinarith [norm_nonneg (fderiv ℝ (high p) (x,s)),sq_nonneg D]
  · have hx : 2 ≤ |x| := by
      by_contra! h'
      have hz : b x = 0 := (slit_zero _).mpr (by simp [slit,h'.le])
      exact h (hz ▸ hs)
    have hh := hD (x,s) ⟨hz,hx⟩
    nlinarith [norm_nonneg (fderiv ℝ (low p) (x,s)),sq_nonneg C]

end Split509.Chart

end
/-! ### Upstream module `Proof509/WeakRaw.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The compact tensor need not have smooth coefficients at the crease. -/
structure Raw (A L M : Test) : Prop where
  ia : Integrable A
  il : Integrable L
  im : Integrable M
  ka : HasCompactSupport A
  kl : HasCompactSupport L
  km : HasCompactSupport M
  pa : Parity A 1
  pl : Parity L (-1)
  pm : Parity M 1

variable {χ f : Test} {p : ℝ}

def cutA (χ : Test) (p : ℝ) := evenExt (χ*Chart.A p)
def cutL (χ : Test) (p : ℝ) := oddExt (χ*Chart.L p)
def cutM (χ : Test) (p : ℝ) := evenExt (χ*Chart.M p)

lemma compact_even (hk : HasCompactSupport χ) (f : Test) :
    HasCompactSupport (evenExt (χ*f)) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pt) R) ?_
  intro u hu
  have hn : χ (u.1,|u.2|) ≠ 0 := by
    intro he; exact hu (by simp [evenExt,he])
  have ht := hR _ (subset_tsupport _ hn)
  simpa [mem_closedBall,Prod.norm_def] using ht

lemma compact_odd (hk : HasCompactSupport χ) (f : Test) :
    HasCompactSupport (oddExt (χ*f)) :=
  HasCompactSupport.mul_left (f := fun u : Pt =>
    (if u.2 = 0 then 0 else if u.2 < 0 then -1 else 1)) (compact_even hk f)

lemma meas_even (hf : Measurable f) : Measurable (evenExt f) :=
  hf.comp (show Measurable (fun u : Pt => (u.1,|u.2|)) from (continuous_fst.prodMk continuous_snd.abs).measurable)

lemma meas_odd (hf : Measurable f) : Measurable (oddExt f) := by
  have h : Measurable (fun u : Pt => (if u.2 = 0 then (0:ℝ) else if u.2 < 0 then -1 else 1)) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const)
  exact h.mul (meas_even hf)

lemma odd_le (f : Test) (u : Pt) : ‖oddExt f u‖ ≤ ‖evenExt f u‖ := by
  unfold evenExt oddExt
  split_ifs <;> simp

lemma compact_int (hf : Measurable f) (hk : HasCompactSupport f) {C : ℝ}
    (h : ∀u, ‖f u‖ ≤ C) : Integrable f := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · have hi : IntegrableOn (fun _ : Pt => C) (tsupport f) :=
      integrableOn_const hk.isCompact.measure_lt_top.ne
    exact hi.mono' hf.aestronglyMeasurable (Eventually.of_forall h)
  exact fun _ => image_eq_zero_of_notMem_tsupport

lemma cutBound (hp : -2 < p) (hp' : p < 2) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ) :
    ∃ C>0, ∀u, ‖cutA χ p u‖ ≤ C ∧ ‖cutL χ p u‖ ≤ C ∧ ‖cutM χ p u‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Chart.coeff_bound hp hp' hk.isCompact hp0
  obtain ⟨D,hD,hd⟩ := compact_bound hk hχ.continuous
  refine ⟨(D+1)*C,by positivity,?_⟩
  intro u
  let v : Pt := (u.1,|u.2|)
  have ht (f : Test) (hf : v ∈ tsupport χ → |f v| ≤ C) :
      ‖evenExt (χ*f) u‖ ≤ (D+1)*C := by
    change ‖χ v * f v‖ ≤ _
    by_cases hz : v ∈ tsupport χ
    · rw [norm_mul,Real.norm_eq_abs (f v)]
      exact mul_le_mul ((hd v).trans (by linarith)) (hf hz) (abs_nonneg _) (by positivity)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,norm_zero]
    positivity
  have h' (hz : v ∈ tsupport χ) := h v hz (abs_nonneg _)
  exact ⟨ht _ (fun hz => (h' hz).1), (odd_le _ _).trans (ht _ (fun hz => (h' hz).2.1)),
    ht _ (fun hz => (h' hz).2.2)⟩

theorem cutRaw (hp : -2 < p) (hp' : p < 2) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ) :
    Raw (cutA χ p) (cutL χ p) (cutM χ p) := by
  obtain ⟨_,_,h⟩ := cutBound hp hp' hχ hk hp0
  have hm := hχ.continuous.measurable
  exact ⟨compact_int (meas_even (hm.mul (Chart.measurable_A p))) (compact_even hk _) (fun u => (h u).1),
    compact_int (meas_odd (hm.mul (Chart.measurable_L p))) (compact_odd hk _) (fun u => (h u).2.1),
    compact_int (meas_even (hm.mul (Chart.measurable_M p))) (compact_even hk _) (fun u => (h u).2.2),
    compact_even hk _,compact_odd hk _,compact_even hk _,parity_evenExt _,parity_oddExt _,parity_evenExt _⟩

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WLip.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {p ε : ℝ}

lemma convex_core_lip {A B D M : ℝ} {w : ℝ → ℝ} (hc : ConvexOn ℝ (Icc A B) w)
    (hd : 0 < D) (hm : ∀ t ∈ Icc A B, |w t - v| ≤ M)
    (x y : ℝ) (hx : x ∈ Icc (A+D) (B-D)) (hy : y ∈ Icc (A+D) (B-D)) :
    |w x - w y| ≤ (2*M/D)*|x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact this y x hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with he|he
  · simp [he]
  have h1 : x-D ∈ Icc A B := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h2 : x ∈ Icc A B := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h3 : y ∈ Icc A B := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h4 : y+D ∈ Icc A B := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hp := sub_pos.mpr he
  have h5 := hc.slope_mono_adjacent h1 h3 (by linarith : x-D < x) he
  have h6 := hc.slope_mono_adjacent h2 h4 he (by linarith : y < y+D)
  rw [show x - (x-D) = D by ring] at h5
  rw [show y+D-y = D by ring] at h6
  have h7 : -(2*M/D) ≤ (w y - w x)/(y-x) := by
    refine le_trans ?_ h5
    rw [←neg_div,div_le_div_iff_of_pos_right hd]
    linarith [(abs_le.mp (hm _ h1)).2,(abs_le.mp (hm _ h2)).1]
  have h8 : (w y - w x)/(y-x) ≤ 2*M/D := by
    refine le_trans h6 ((div_le_div_iff_of_pos_right hd).mpr ?_)
    linarith [(abs_le.mp (hm _ h3)).1,(abs_le.mp (hm _ h4)).2]
  rw [abs_sub_comm x y,abs_of_pos hp,abs_sub_comm (w x),abs_le]
  exact ⟨by linarith [(le_div_iff₀ hp).mp h7],(div_le_iff₀ hp).mp h8⟩

lemma Balanced.W_lip (hb : Balanced q r) (hs : StarInput (profile q r) p) (hp : -2 < p)
    (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ x y, |x-p| ≤ δ → |y-p| ≤ δ →
      |W (profile q r) x - W (profile q r) y| ≤ C * δ * |x-y| := by
  obtain ⟨B,hB,he⟩ := hb.quadratic hp hp' hs
  obtain ⟨D,hD,hf⟩ := nhds_basis_closedBall.eventually_iff.mp he
  let R := (|p|+2)/2
  have ht : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  have hR : |p| < R := by unfold R;linarith
  have hR' : R < 2 := by unfold R;linarith
  have hR0 : 0 < R := (abs_nonneg _).trans_lt hR
  let A := √(4-R^2)
  have hc : 0 < 4-R^2 := by nlinarith
  have hA : 0 < A := sqrt_pos.mpr hc
  let K := 8/A
  have hK : 0 < K := by unfold K; positivity
  let V := W (profile q r)
  let f (z : ℝ) := V z + K*(z-p)^2
  refine ⟨8*(B+K)+2*K,by positivity,min (D/2) ((R-|p|)/2),lt_min (by positivity) (by linarith),?_⟩
  intro δ hδ h x y hx hy
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  let E := Icc (p-2*δ) (p+2*δ)
  have ht (t : ℝ) (ht : t ∈ E) : |t-p| ≤ 2*δ :=
    abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv : ConvexOn ℝ E f := hb.semi hA (by
    intro t ht'
    unfold A
    rw [sq_sqrt hc.le]
    have hu : |t| ≤ R := by linarith [ht _ ht',abs_sub_abs_le_abs_sub t p]
    linarith [sq_le_sq.mpr (hu.trans (le_abs_self R))]) p
  have hm (t : ℝ) (ht' : t ∈ E) : |f t - V p| ≤ (B+K)*(2*δ)^2 := by
    have hu := (hf (x:=t) (by rw [Metric.mem_closedBall,Real.dist_eq];linarith [ht _ ht'])).1
    have hu' : |V p - V t| ≤ B*(t-p)^2 := hu
    have hh := mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((ht t ht').trans (le_abs_self _))) (add_pos hB hK).le
    rw [abs_le]
    unfold f
    constructor <;> linarith [mul_nonneg hK.le (sq_nonneg (t-p)),(abs_le.mp hu').1,(abs_le.mp hu').2]
  have hxx : x ∈ Icc (p-2*δ+δ) (p+2*δ-δ) :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hyy : y ∈ Icc (p-2*δ+δ) (p+2*δ-δ) :=
    ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hh := convex_core_lip hv hδ hm x y hxx hyy
  rw [show 2*((B+K)*(2*δ)^2)/δ = 8*(B+K)*δ by field_simp;ring] at hh
  have hq : |K*(x-p)^2-K*(y-p)^2| ≤ 2*K*δ*|x-y| := by
    rw [show K*(x-p)^2-K*(y-p)^2=K*((x-p)+(y-p))*(x-y) by ring, abs_mul,abs_mul,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add hx hy)) hK.le).trans (by linarith)) (abs_nonneg _)
  have h₀ : V x - V y = (f x - f y) - (K*(x-p)^2 - K*(y-p)^2) := by unfold f;ring
  change |V x - V y| ≤ _
  rw [h₀];linarith [abs_sub (f x-f y) (K*(x-p)^2-K*(y-p)^2)]
end Split509

end
end
/-! ### Upstream module `Proof509/GapStripe.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

def slitBranch (u : ℝ × ℝ) :=
  let A := major (xy u.1 u.2)
  log (A + u.2 * A / √(4*A^2 - u.1^2))

lemma branch_value (hx : |x| < 2) (hy : 0 ≤ y) : slitBranch (x,y) = G x y := by
  let A := major (xy x y)
  have ha : 1 ≤ A := major_ge _
  have hap : 0 < A := by linarith
  have hh : 0 < 4*A^2 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hc : cosh (G x y) = A := cosh_arcosh ha
  have hu := congrArg (fun h => h^2) (height_of_G x y)
  have hb : b x ≤ G x y := vertical_mono (by simp) x
  simp only [height_sq hb,htSq, tanh_eq_sinh_div_cosh, div_pow, sinh_sq, hc, sq_abs] at hu
  have hs : y * A / √(4*A^2 - x^2) = √(A^2-1) := by
    rw [← sq_eq_sq₀ (by positivity) (sqrt_nonneg _),div_pow,sq_sqrt hh.le,
      sq_sqrt (by nlinarith : 0 ≤ A^2-1),div_eq_iff hh.ne',mul_pow]
    rw [← mul_div_assoc,div_eq_iff (by positivity : A^2 ≠ 0)] at hu
    linarith
  change log (A + y*A / √(4*A^2-x^2)) = arcosh A
  rw [hs,arcosh]

lemma branch_smooth (hp : -2 < p) (hp' : p < 2) : ContDiffAt ℝ 1 slitBranch (p,0) := by
  let A (u : ℝ × ℝ) := major (xy u.1 u.2)
  have h1 : xy p 0 + 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have h2 : xy p 0 - 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have hc : ContDiffAt ℝ 1 A (p,0) := by
    let j (u : ℝ × ℝ) := xy u.1 u.2
    have hj : ContDiffAt ℝ 1 j (p,0) := by
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_const)
    exact (((hj.add contDiffAt_const).norm ℂ h1).add
      ((hj.sub contDiffAt_const).norm ℂ h2)).div_const _
  have ha : 1 ≤ A (p,0) := major_ge _
  have hp0 : 0 < 4*A (p,0)^2 - p^2 := by nlinarith
  have hd : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => √(4*A u^2-u.1^2)) (p,0) :=
    ContDiffAt.sqrt (by fun_prop) hp0.ne'
  exact (hc.add ((contDiffAt_snd.mul hc).div hd (sqrt_pos.mpr hp0).ne')).log
    (by simp only [Pi.div_apply,zero_mul,zero_div,add_zero];linarith)

lemma G_central (hp : -2 < p) (hp' : p < 2) :
    ∃ L ≥ 0, ∃ d > 0, ∀ x v y : ℝ, |x-p| ≤ d → |v-p| ≤ d → |y| ≤ d →
      |G x y - G v y| ≤ L*|x-v| := by
  obtain ⟨K,U,hU,hK⟩ := (branch_smooth hp hp').exists_lipschitzOnWith
  obtain ⟨D,hD,hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have h : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  let d := min D ((2-|p|)/2)
  refine ⟨K,K.coe_nonneg,d,lt_min hD (by linarith),?_⟩
  intro x v y hx hv hy
  have hxy (t : ℝ) (ht : |t-p| ≤ d) : (t,|y|) ∈ U := by
    apply hu
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_abs]
    exact (max_le ht hy).trans (min_le_left _ _)
  have he (t : ℝ) (ht : |t-p| ≤ d) : slitBranch (t,|y|) = G t y := by
    have hh : |t| < 2 := by
      have hh := ht.trans (min_le_right _ _)
      linarith [abs_sub_abs_le_abs_sub t p]
    rw [branch_value hh (abs_nonneg _)]
    exact le_antisymm (vertical_mono (by simp) t) (vertical_mono (by simp) t)
  have hh := hK.dist_le_mul _ (hxy x hx) _ (hxy v hv)
  simpa only [he x hx,he v hv,Prod.dist_eq,_root_.dist_self,max_eq_left (abs_nonneg (x-v)),
    Real.dist_eq] using hh

lemma Balanced.gap_stripe (hb : Balanced q r) (hs : StarInput (profile q r) p) :
    ∃ d > 0, ∀ x y, |x-p| ≤ d → d < profile q r x y := by
  let g := profile q r
  have hc := (profile_growth hb.degree hb.radius).cont
  obtain ⟨B,hB⟩ := (profile_growth hb.degree hb.radius).large 1
  let E := Icc (-B) B
  let V := {u : (ℝ × ℝ) × ℝ | u.1.2 < g u.1.1 u.2}
  have ho : IsOpen V := isOpen_lt (continuous_snd.comp continuous_fst)
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hi : ({(p,0)} : Set (ℝ × ℝ)) ×ˢ E ⊆ V := by
    rintro ⟨⟨x,s⟩,y⟩ ⟨h,_⟩
    obtain ⟨rfl,rfl⟩ : x = p ∧ s = 0 := by simpa using h
    exact green_pos hb.degree hb.radius (gap hb.degree hb.radius hs y)
  obtain ⟨U,T,ho',_,hu,ht,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  obtain ⟨D,hD,hU⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho'.mem_nhds (hu (mem_singleton _)))
  let d := min 1 D
  have hd : 0 < d := lt_min zero_lt_one hD
  refine ⟨d,hd,?_⟩
  intro x y hx
  by_contra! h
  have hy : y ∈ E := abs_le.mp (hB x y (h.trans (min_le_left _ _)))
  have hh : (x,d) ∈ U := by
    apply hU
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (max_le hx le_rfl).trans (min_le_right _ _)
  exact h.not_gt (he (show ((x,d),y) ∈ U ×ˢ T from ⟨hh,ht hy⟩))
end Split509

end
end
/-! ### Upstream module `Proof509/HLip.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {p ε : ℝ}

lemma G_sublevel_width : ∃ K>0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x y, G x y ≤ δ → |y| ≤ K*δ := by
  obtain ⟨L,hL⟩ := contDiff_sinh.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  refine ⟨2*L+1,by positivity,?_⟩
  intro δ hδ h x y hu
  have hh := hL.norm_sub_le (show δ ∈ Icc (0:ℝ) 1 from ⟨hδ.le,h⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [sinh_zero,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs,abs_of_pos hδ] at hh
  linarith [G_vertical x y,sinh_le_sinh.mpr hu,(le_abs_self _).trans hh]

lemma H_core {δ K : ℝ} (hg : ∀ t, s ≤ profile q r x t) (hs : s ≤ δ)
    (hw : ∀ t, G x t ≤ δ → |t| ≤ K*δ) :
    H (profile q r) p x s = W (profile q r) x - W (profile q r) p -
      ∫ t in Icc (-(K*δ)) (K*δ), max (s-G x t) 0 := by
  have he : (fun t => hinge (profile q r) G x t s) = fun t => -max (s-G x t) 0 := by
    funext t
    rw [hinge,max_eq_right (sub_nonpos.mpr (hg t)),zero_sub]
  have hv (t) (ht : t ∉ Icc (-(K*δ)) (K*δ)) : max (s-G x t) 0 = 0 := by
    have hh : δ < G x t := not_le.mp (fun h => ht (abs_le.mp (hw t h)))
    exact max_eq_right (sub_nonpos.mpr (hs.trans hh.le))
  rw [H,he,integral_neg,deficit,setIntegral_eq_integral_of_forall_compl_eq_zero hv]
  ring

lemma G_core_diff {δ L K : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hL : 0 ≤ L)
    (u v : ℝ × ℝ)
    (h : ∀ t, |t| ≤ K*δ → |G u.1 t - G v.1 t| ≤ L*|u.1-v.1|) :
    |(∫ t in Icc (-(K*δ)) (K*δ), max (u.2-G u.1 t) 0) -
      (∫ t in Icc (-(K*δ)) (K*δ), max (v.2-G v.1 t) 0)| ≤
        (1+L)*dist u v*(2*K*δ) := by
  have hi (w : ℝ × ℝ) : Continuous (fun t => max (w.2-G w.1 t) 0) :=
    (continuous_const.sub (G_cont w.1)).max continuous_const
  have hd : |u.1-v.1| ≤ dist u v ∧ |u.2-v.2| ≤ dist u v := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have hx : volume.real (Icc (-(K*δ)) (K*δ)) = 2*K*δ := by
    rw [Real.volume_real_Icc_of_le (by nlinarith)];ring
  rw [←integral_sub (hi u).integrableOn_Icc (hi v).integrableOn_Icc,←hx,←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t ht
  simp only [Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (u.2-G u.1 t)-(v.2-G v.1 t) = (u.2-v.2)-(G u.1 t-G v.1 t) by ring]
  refine (abs_sub _ _).trans ?_
  linarith [h t (abs_le.mpr ht),mul_le_mul_of_nonneg_left hd.1 hL,hd.2]

theorem Balanced.H_lip (hb : Balanced q r) (hs : StarInput (profile q r) p)
    (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ u ∈ closedBall (p,(0:ℝ)) δ, ∀ v ∈ closedBall (p,(0:ℝ)) δ,
      |H (profile q r) p u.1 u.2 - H (profile q r) p v.1 v.2| ≤ C * δ * dist u v := by
  obtain ⟨A,hA,B,hB,hW⟩ := hb.W_lip hs hp hp'
  obtain ⟨D,hD,hg⟩ := hb.gap_stripe hs
  obtain ⟨L,hL,E,hE,hG⟩ := G_central hp hp'
  obtain ⟨K,hK,hw⟩ := G_sublevel_width
  let d := min 1 (min B (min D (min E (E/K))))
  refine ⟨A+2*(1+L)*K,by positivity,d,by unfold d;positivity,?_⟩
  intro δ hδ hd u hu v hv
  obtain ⟨h1,h2,h3,h4,h5⟩ := show δ ≤ 1 ∧ δ ≤ B ∧ δ ≤ D ∧ δ ≤ E ∧ δ ≤ E/K by
    simpa only [d,le_min_iff] using hd
  have hh (t : ℝ × ℝ) (ht : t ∈ closedBall (p,(0:ℝ)) δ) :
      |t.1-p| ≤ δ ∧ |t.2| ≤ δ := by
    simpa only [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff] using ht
  have hcore (t : ℝ × ℝ) (ht : t ∈ closedBall (p,(0:ℝ)) δ) :
      H (profile q r) p t.1 t.2 = W (profile q r) t.1 - W (profile q r) p -
        ∫ y in Icc (-(K*δ)) (K*δ), max (t.2-G t.1 y) 0 := by
    have hu := (le_abs_self t.2).trans (hh _ ht).2
    exact H_core (fun y => (hu.trans h3).trans (hg _ y ((hh _ ht).1.trans h3)).le) hu
      (hw δ hδ h1 _)
  have he := G_core_diff hδ hK hL u v (fun t ht =>
    hG _ _ _ ((hh _ hu).1.trans h4) ((hh _ hv).1.trans h4)
      (ht.trans (by linarith [(le_div_iff₀ hK).mp h5])))
  have hdx : |u.1-v.1| ≤ dist u v := by rw [Prod.dist_eq,Real.dist_eq];exact le_max_left _ _
  have hx := (hW δ hδ h2 _ _ (hh _ hu).1 (hh _ hv).1).trans
    (mul_le_mul_of_nonneg_left hdx (mul_pos hA hδ).le)
  rw [hcore _ hu,hcore _ hv,sub_sub_sub_comm,sub_sub_sub_cancel_right]
  refine (abs_sub _ _).trans ?_
  linarith
end Split509

end
end
/-! ### Upstream module `Proof509/HTail.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

lemma Balanced.outer_affine (hb : Balanced q r) :
    ∃ B > 0, ∀ a u, a ≤ u → (∀ t ∈ Icc a u, B ≤ |t|) →
      2 * W (profile q r) ((a+u)/2) = W (profile q r) a + W (profile q r) u := by
  obtain ⟨A,hA⟩ := (body_compact hb.degree r).isBounded.exists_norm_le
  let B := max A 2 + 1
  have ha : A+1 ≤ B := add_le_add_left (le_max_left _ _) _
  have hb' : (2:ℝ)+1 ≤ B := add_le_add_left (le_max_right _ _) _
  refine ⟨B,by linarith,?_⟩
  intro a u hau hu
  let w := W (profile q r)
  have hc : Continuous w := hb.W_cont
  have H (x : ℝ) (hx : x ∈ Ioo a u) (δ : ℝ) (hδ : 0 < δ) :
      ∃ s ∈ Ioo 0 δ, π*w x = projectedAvg w x s := by
    obtain ⟨s,hs,hh⟩ := exists_between (lt_min hδ zero_lt_one)
    have hxl := hu x (Ioo_subset_Icc_self hx)
    have hh' (v : ℝ) (z : ℂ) (hz : z ∈ closedBall (xy x v) |s|) : A < |z.re| ∧ 2 < |z.re| := by
      have ht := Complex.abs_re_le_norm (xy x v-z)
      rw [Complex.sub_re,xy_re] at ht
      rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hs] at hz
      constructor <;> linarith [abs_sub_abs_le_abs_sub x z.re, hh.trans_le (min_le_right _ _)]
    have he : dev q r x s = 0 := by
      funext v
      have hg : circleAverage (green q r) (xy x v) s = profile q r x v := by
        apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
        exact fun z hz => green_harmonic hb.radius
          (fun h => (hh' v z hz).1.not_ge ((Complex.abs_re_le_norm z).trans (hA z h)))
      have hs' : circleAverage slitGreen (xy x v) s = G x v := by
        apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
        exact fun z hz => slit_harmonic (fun h => (hh' v z hz).2.not_ge h.2)
      have hr : (∫ θ in -π..π, angular (profile q r) x s v θ) = 2*π*profile q r x v :=
        (angular_avg _ _ _ _).trans (by rw [hg])
      have hR : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
        (angular_avg _ _ _ _).trans (by rw [hs'])
      rw [dev,hr,hR,sub_self,sub_self,sub_self];rfl
    have h := (hb.dev_int x s).2
    simp only [he, Pi.zero_apply, integral_zero] at h
    refine ⟨s,⟨hs,hh.trans_le (min_le_left _ _)⟩,?_⟩
    unfold w
    linarith
  have h₁ : ConvexOn ℝ (Icc a u) w := convex_from_projected hc (by
    intro x hx δ hδ
    obtain ⟨s,hs,he⟩ := H x hx δ hδ
    exact ⟨s,hs,he.le⟩)
  have h₂ : ConvexOn ℝ (Icc a u) (fun x => -w x) := convex_from_projected hc.neg (by
    intro x hx δ hδ
    obtain ⟨s,hs,he⟩ := H x hx δ hδ
    refine ⟨s,hs,?_⟩
    rw [projectedAvg,intervalIntegral.integral_neg,mul_neg,he];exact le_rfl)
  have hmid (f : ℝ → ℝ) (h : ConvexOn ℝ (Icc a u) f) : 2 * f ((a+u)/2) ≤ f a + f u := by
    have hh := h.2 (left_mem_Icc.mpr hau) (right_mem_Icc.mpr hau) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*a+1/2*u=(a+u)/2 by ring] at hh
    linarith
  exact le_antisymm (hmid _ h₁) (by
    change w a + w u ≤ 2*w _
    linarith [hmid _ h₂])

lemma Balanced.W_outside (hb : Balanced q r) : ∃ B > 0, ∀ x, B ≤ |x| → W (profile q r) x = 0 := by
  obtain ⟨B,hB,h⟩ := hb.outer_affine
  refine ⟨B,hB,?_⟩
  intro x hx
  let w := W (profile q r)
  rcases le_abs.mp hx with hx|hx
  · have hh : Tendsto w atTop (𝓝 0) := hb.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
    have hu : Tendsto (fun u : ℝ => (x+u)/2) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b;filter_upwards [eventually_ge_atTop (2*b-x)] with t ht;linarith
    have h1 := (hh.comp hu).const_mul (2:ℝ)
    have h2 := hh.const_add (w x)
    have he : (fun t => 2*w ((x+t)/2)) =ᶠ[atTop] (fun t => w x+w t) := by
      filter_upwards [eventually_ge_atTop x] with t ht
      exact h x t ht (fun z hz => (hx.trans hz.1).trans (le_abs_self z))
    exact (by simpa [w] using (tendsto_nhds_unique_of_eventuallyEq h1 h2 he).symm)
  · have hh : Tendsto w atBot (𝓝 0) := hb.W_zero.mono_left IsOrderBornology.atBot_le_cobounded
    have hu : Tendsto (fun u : ℝ => (u+x)/2) atBot atBot := by
      apply tendsto_atBot.2
      intro b;filter_upwards [eventually_le_atBot (2*b-x)] with t ht;linarith
    have h1 := (hh.comp hu).const_mul (2:ℝ)
    have h2 := hh.add_const (w x)
    have he : (fun t => 2*w ((t+x)/2)) =ᶠ[atBot] (fun t => w t+w x) := by
      filter_upwards [eventually_le_atBot x] with t ht
      exact h t x ht (fun z hz => by linarith [hz.2,neg_le_abs z])
    exact (by simpa [w] using (tendsto_nhds_unique_of_eventuallyEq h1 h2 he).symm)

theorem Balanced.H_tail (hb : Balanced q r) (p : ℝ) :
    ∃ K > 0, ∀ x s, K + Real.exp (s+1) ≤ |x| → H (profile q r) p x s = - W (profile q r) p := by
  obtain ⟨B,hB,h⟩ := hb.W_outside
  obtain ⟨D,hD,hd⟩ := hb.decay
  refine ⟨B+D+1,by positivity,?_⟩
  intro x s hx
  have hw := h x (by linarith [exp_pos (s+1)])
  have he : (fun y => hinge (profile q r) G x y s) = fun _ => 0 := by
    funext y
    have hu : |x| ≤ exp (G x y) + 1 := by
      exact (show |x| ≤ ‖xy x y‖ by simpa using Complex.abs_re_le_norm (xy x y)).trans
        (radial_slit _)
    have hg : s+1 ≤ G x y := exp_le_exp.mp (by linarith)
    have hh : D/(1+x^2+y^2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [exp_pos (s+1),sq_abs x,sq_nonneg (|x|-1)]
    have hf := (abs_le.mp ((hd x y).trans hh)).1
    rw [hinge,max_eq_right (by linarith : s - profile q r x y ≤ 0),
      max_eq_right (by linarith : s-G x y ≤ 0),sub_self]
  rw [H,he,integral_zero,deficit,hw,sub_zero,zero_sub]
end Split509

end
end
/-! ### Upstream module `Proof509/HBounds.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

lemma Balanced.H_eq_clip (hb : Balanced q r) (p x s : ℝ) :
    H (profile q r) p x s = (∫ y, clippedDiff (profile q r) x s y) - W (profile q r) p := by
  rw [hb.clipped_exact p x s,add_sub_cancel_right]

theorem Balanced.H_bound (hb : Balanced q r) (p : ℝ) :
    ∃ C>0, ∀ x s, |H (profile q r) p x s| ≤ C := by
  obtain ⟨B,hB,hh⟩ := hb.base
  let C := ∫ y : ℝ, B * (1+y^2)⁻¹
  have hc : 0 ≤ C := integral_nonneg (fun _ => by positivity)
  refine ⟨C + |W (profile q r) p| + 1,by positivity,?_⟩
  intro x s
  have hh' : |∫ y, clippedDiff (profile q r) x s y| ≤ C := by
    rw [←Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul B) ?_
    exact Eventually.of_forall fun y => (abs_max_sub_max_le_abs _ _ _).trans (hh x y)
  rw [hb.H_eq_clip]
  exact (abs_sub _ _).trans (by linarith)

end Split509

end
end
/-! ### Upstream module `Proof509/WeakAdjoint.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {k f g A L M : Test} {a b C δ : ℝ} {q : ℂ[X]} {r p : ℝ}

lemma smear_parity_mul (hk : Parity k b) (hf : Parity f a) : Parity (smear k f) (a*b) := by
  intro u
  rw [smear_eq,← integral_reflect (fun v => f v * k (reflect u - v)),smear_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : reflect u - reflect v = reflect (u-v) := by
    ext <;> simp [reflect]
    ring
  rw [he,hk,hf]
  ring

lemma int_upper (hf : Integrable f) : Integrable f upperVolume :=
  hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

lemma adj_term (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (he : ∀u,k (-u) = k u)
    (pk : Parity k a) (ha : a*a=1) (hf : Integrable f) (cf : HasCompactSupport f)
    (pf : Parity f a) (hg : Continuous g) (pg : Parity g 1) (hb : ∀ u,‖g u‖ ≤ C) :
    Integrable (fun u => g u * smear k f u) upperVolume ∧
    Integrable (fun u => f u * smear k g u) upperVolume ∧
    (∫u, g u * smear k f u ∂upperVolume) = ∫u, f u * smear k g u ∂upperVolume := by
  have hi : Integrable (g * smear k f) :=
    (hg.mul (smear_smooth hk hc hf.locallyIntegrable).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := g) (smear_compact hc cf))
  have hi' : Integrable (f * smear k g) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
    · exact hf.integrableOn.mul_continuousOn
        (smear_smooth hk hc hg.locallyIntegrable).continuous.continuousOn cf.isCompact
    intro u hu
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hu,zero_mul]
  have h₁ := even_double hi (by simpa only [one_mul,ha] using pg.mul (smear_parity_mul pk pf))
  have h₂ := even_double hi' (by simpa only [one_mul,ha] using pf.mul (smear_parity_mul pk pg))
  have hh : (∫u,(g*smear k f) u) = ∫u,(f*smear k g) u := smear_adj hk.continuous hc he hf hg hb
  refine ⟨int_upper hi,int_upper hi',?_⟩
  rw [h₁,h₂] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

def Phi (q : ℂ[X]) (r p : ℝ) (k : Test) : Test := smear k (evenExt (weight q r p))

lemma Kernel.Phi_smooth (hk : Kernel k δ) (hb : Balanced q r) (p : ℝ) :
    ContDiff ℝ ∞ (Phi q r p k) :=
  smear_smooth hk.smooth hk.compact (weight_even hb p).locallyIntegrable

lemma Kernel.Phi_parity (hk : Kernel k δ) (q : ℂ[X]) (r p : ℝ) :
    Parity (Phi q r p k) 1 :=
  smear_parity hk.refl (parity_evenExt _)

lemma Kernel.Phi_nonpos (hk : Kernel k δ) (hb : Balanced q r)
    (hs : StarInput (profile q r) p) (u : Pt) : Phi q r p k u ≤ 0 :=
  integral_nonpos fun _ => mul_nonpos_of_nonpos_of_nonneg (hb.H_nonpos hs _ _) (hk.nonneg _)

lemma Kernel.Phi_bound (hk : Kernel k δ)
    (hc : ∀ x s, |H (profile q r) p x s| ≤ C) (u : Pt) : |Phi q r p k u| ≤ C := by
  rw [←Real.norm_eq_abs,Phi,smear_shift]
  exact hk.avg (fun _ _ => hc _ _)

lemma Raw.smooth (ht : Raw A L M) (hk : Kernel k δ) :
    TensorTest (smear k A) (smear k L) (smear k M) :=
  ⟨smear_smooth hk.smooth hk.compact ht.ia.locallyIntegrable,
    smear_smooth hk.smooth hk.compact ht.il.locallyIntegrable,
    smear_smooth hk.smooth hk.compact ht.im.locallyIntegrable,
    smear_compact hk.compact ht.ka,smear_compact hk.compact ht.kl,smear_compact hk.compact ht.km⟩

/-- Duality applied after mollification; derivatives have been transferred off
the possibly discontinuous compactly supported tensor onto the regularized weight. -/
theorem Raw.adjoint (ht : Raw A L M) (hb : Balanced q r) (p : ℝ) (hk : Kernel k δ) :
    (∫ z, pull (green q r) (smear k A) (smear k L) (smear k M) z) -
    (∫ z, pull slitGreen (smear k A) (smear k L) (smear k M) z) =
    ∫ u, A u * ds (ds (Phi q r p k)) u - L u * dx (ds (Phi q r p k)) u +
      M u * dx (dx (Phi q r p k)) u ∂upperVolume := by
  have hT := ht.smooth hk
  have ha := ((smear_parity hk.refl ht.pa).ds (hT.a.differentiable (by simp))).zero
  have hl := (smear_parity hk.refl ht.pl).zero
  have h0 := hT.duality hb p ha hl
  have h1 : (∫ u, weight q r p u * curl (smear k A) (smear k L) (smear k M) u ∂upperVolume) =
      ∫ u, evenExt (weight q r p) u * curl (smear k A) (smear k L) (smear k M) u ∂upperVolume :=
    integral_congr_ae (by filter_upwards [upper_evenExt (weight q r p)] with u h; rw [h])
  rw [h0,h1]
  obtain ⟨C,_,hC⟩ := hb.H_bound p
  have hc : ∀u, ‖evenExt (weight q r p) u‖ ≤ C := fun _ => hC _ _
  have hg := weight_even hb p
  have he := parity_evenExt (weight q r p)
  have hkx := dx_inf hk.smooth
  have hks := ds_inf hk.smooth
  have kx := hk.refl.dx (hk.smooth.differentiable (by simp))
  have ks := hk.refl.ds (hk.smooth.differentiable (by simp))
  have kss : Parity (ds (ds k)) 1 := by
    simpa only [neg_neg] using ks.ds (hks.differentiable (by simp))
  obtain ⟨ia,ja,ea⟩ := adj_term (ds_inf hks) (compact_ds (compact_ds hk.compact))
    (invert_even_twice hk.smooth hk.inv (0,1) (0,1)) kss (by norm_num) ht.ia ht.ka ht.pa hg he hc
  obtain ⟨il,jl,el⟩ := adj_term (dx_inf hks) (compact_dx (compact_ds hk.compact))
    (invert_even_twice hk.smooth hk.inv (0,1) (1,0)) (ks.dx (hks.differentiable (by simp)))
    (by norm_num) ht.il ht.kl ht.pl hg he hc
  obtain ⟨im,jm,em⟩ := adj_term (dx_inf hkx) (compact_dx (compact_dx hk.compact))
    (invert_even_twice hk.smooth hk.inv (1,0) (1,0)) (kx.dx (hkx.differentiable (by simp)))
    (by norm_num) ht.im ht.km ht.pm hg he hc
  rw [curl,← dxds (hT.l.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))]
  simp only [Phi,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,
    smear_s hk.smooth hk.compact ht.ia.locallyIntegrable,
    smear_s hks (compact_ds hk.compact) ht.ia.locallyIntegrable,
    smear_s hk.smooth hk.compact ht.il.locallyIntegrable,
    smear_x hks (compact_ds hk.compact) ht.il.locallyIntegrable,
    smear_x hk.smooth hk.compact ht.im.locallyIntegrable,
    smear_x hkx (compact_dx hk.compact) ht.im.locallyIntegrable,
    smear_s hk.smooth hk.compact hg.locallyIntegrable,
    smear_x hk.smooth hk.compact hg.locallyIntegrable,
    smear_s hks (compact_ds hk.compact) hg.locallyIntegrable,
    smear_x hks (compact_ds hk.compact) hg.locallyIntegrable,
    smear_x hkx (compact_dx hk.compact) hg.locallyIntegrable]
  rw [integral_add (ia.sub' il) im,integral_sub ia il,ea,el,em,
    integral_add (ja.sub' jl) jm,integral_sub ja jl]

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakExhaust.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The two-dimensional cutoff is constant away from three transition layers.
The support of horizontal derivatives is placed in the range of constant H. -/
structure Exhaust (p K C S : ℝ) (χ : Test) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  pole : (p,0) ∉ tsupport χ
  nonneg : ∀u, 0 ≤ χ u
  le_one : ∀u, χ u ≤ 1
  edge : ∀x, ds χ (x,0) = 0
  core : ∀u, 2/S ≤ ‖u-(p,0)‖ → |u.1| ≤ K * exp S → |u.2| ≤ S → χ u = 1
  lip : ∀ x s t, 3 ≤ |x| ∨ 3 ≤ min s t → |χ (x,s)-χ (x,t)| ≤ C * |s-t|
  layers : ∀u : Pt, 0 ≤ u.2 →
    (dx χ u = 0 ∧ ds χ u = 0 ∧ dx (dx χ) u = 0 ∧ dx (ds χ) u = 0 ∧ ds (ds χ) u = 0) ∨
    (1/S ≤ ‖u-(p,0)‖ ∧ ‖u-(p,0)‖ ≤ 2/S ∧
      |dx χ u| ≤ C*S ∧ |ds χ u| ≤ C*S ∧ |dx (dx χ) u| ≤ C*S^2 ∧
      |dx (ds χ) u| ≤ C*S^2 ∧ |ds (ds χ) u| ≤ C*S^2) ∨
    (K * exp S ≤ |u.1| ∧ |u.1| ≤ 2*(K * exp S) ∧ u.2 ≤ S+1 ∧
      |dx χ u| ≤ C/(K * exp S) ∧ |ds χ u| ≤ C ∧ |dx (dx χ) u| ≤ C/(K * exp S)^2 ∧
      |dx (ds χ) u| ≤ C/(K * exp S) ∧ |ds (ds χ) u| ≤ C) ∨
    (|u.1| ≤ K * exp S ∧ S ≤ u.2 ∧ u.2 ≤ S+1 ∧
      dx χ u = 0 ∧ |ds χ u| ≤ C ∧ dx (dx χ) u = 0 ∧ dx (ds χ) u = 0 ∧ |ds (ds χ) u| ≤ C)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/RegFlux.lean` -/

section

/-!
Double-curl identity for the graph tensor, in divergence form. The correction
by a curl makes the flux through a confocal boundary depend only on the jump
of a first derivative, without differentiating singular coordinates.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f g φ : Test} {z : ℝ × ℝ}

lemma dx_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u * g u) z = f z * dx g z + g z * dx f z := by
  simp only [dx,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma ds_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u * g u) z = f z * ds g z + g z * ds f z := by
  simp only [ds,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma dx_sum (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u + g u) z = dx f z + dx g z := by
  simp only [dx,fderiv_fun_add hf hg,add_apply]

lemma ds_sum (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u + g u) z = ds f z + ds g z := by
  simp only [ds,fderiv_fun_add hf hg,add_apply]

lemma dx_minus (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u - g u) z = dx f z - dx g z := by
  simp only [dx,fderiv_fun_sub hf hg,sub_apply]

lemma ds_minus (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u - g u) z = ds f z - ds g z := by
  simp only [ds,fderiv_fun_sub hf hg,sub_apply]

def rawX (f φ : Test) : Test := fun z =>
  ds f z * ds f z * dx φ z - dx f z * ds f z * ds φ z +
    (dx f z * ds (ds f) z - ds f z * ds (dx f) z) * φ z
def rawS (f φ : Test) : Test := fun z =>
  dx f z * dx f z * ds φ z - ds f z * dx f z * dx φ z +
    (ds f z * dx (dx f) z - dx f z * dx (ds f) z) * φ z

lemma dx_two (hf : ContDiffAt ℝ 3 f z) : ContDiffAt ℝ 2 (dx f) z :=
  dx_smooth (hf.of_le (by norm_num))
lemma ds_two (hf : ContDiffAt ℝ 3 f z) : ContDiffAt ℝ 2 (ds f) z :=
  ds_smooth (hf.of_le (by norm_num))
lemma dx_one (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (dx f) z :=
  dx_smooth (hf.of_le (by norm_num))
lemma ds_one (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (ds f) z :=
  ds_smooth (hf.of_le (by norm_num))

lemma rawX_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (rawX f φ) z := by
  have ha := dx_one (hf.of_le (by norm_num))
  have hu := ds_one (hf.of_le (by norm_num))
  exact (((hu.mul hu).mul (dx_one hφ)).sub ((ha.mul hu).mul (ds_one hφ))).add
    (((ha.mul (ds_one (ds_two hf))).sub
      (hu.mul (ds_one (dx_two hf)))).mul (hφ.of_le (by norm_num)))

lemma rawS_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (rawS f φ) z := by
  have ha := dx_one (hf.of_le (by norm_num))
  have hu := ds_one (hf.of_le (by norm_num))
  exact (((ha.mul ha).mul (ds_one hφ)).sub ((hu.mul ha).mul (dx_one hφ))).add
    (((hu.mul (dx_one (dx_two hf))).sub
      (ha.mul (dx_one (ds_two hf)))).mul (hφ.of_le (by norm_num)))

set_option maxHeartbeats 800000 in
lemma raw_div (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    dx (rawX f φ) z + ds (rawS f φ) z = action f φ z - density f z * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (dx_one (dx_two hf)).differentiableAt one_ne_zero
  have h₄ := (dx_one (ds_two hf)).differentiableAt one_ne_zero
  have h₅ := (ds_one (dx_two hf)).differentiableAt one_ne_zero
  have h₆ := (ds_one (ds_two hf)).differentiableAt one_ne_zero
  have h₇ := (dx_one hφ).differentiableAt one_ne_zero
  have h₈ := (ds_one hφ).differentiableAt one_ne_zero
  have h₉ := hφ.differentiableAt (by norm_num)
  unfold rawX rawS action density
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul | apply DifferentiableAt.fun_sub | apply DifferentiableAt.fun_add) only [dx_sum,ds_sum,dx_minus,ds_minus,dx_mul,ds_mul]
  rw [mixed (ds_two hf),mixed (dx_two hf),← mixed (hf.of_le (by norm_num)),← mixed hφ]
  ring

def speed : Test := fun z => z.1 * (sinh z.2 / cosh z.2)
def curlTerm (f φ : Test) : Test := fun z =>
  (ds f z + speed z * dx f z) * dx f z * φ z
def fluxX (f φ : Test) : Test := fun z => rawX f φ z + ds (curlTerm f φ) z
def fluxS (f φ : Test) : Test := fun z => rawS f φ z - dx (curlTerm f φ) z

lemma speed_smooth (z : ℝ × ℝ) : ContDiffAt ℝ ⊤ speed z := by
  unfold speed;fun_prop (disch := exact (cosh_pos _).ne')

lemma curl_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 2 (curlTerm f φ) z :=
  (((ds_two hf).add (((speed_smooth z).of_le le_top).mul (dx_two hf))).mul (dx_two hf)).mul hφ

lemma fluxX_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (fluxX f φ) z :=
  (rawX_smooth hf hφ).add (ds_one (curl_smooth hf hφ))

lemma fluxS_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (fluxS f φ) z :=
  (rawS_smooth hf hφ).sub (dx_one (curl_smooth hf hφ))

theorem flux_div (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    dx (fluxX f φ) z + ds (fluxS f φ) z = action f φ z - density f z * φ z := by
  have hc := curl_smooth hf hφ
  unfold fluxX fluxS
  rw [dx_sum ((rawX_smooth hf hφ).differentiableAt one_ne_zero)
    ((ds_one hc).differentiableAt one_ne_zero),
    ds_minus ((rawS_smooth hf hφ).differentiableAt one_ne_zero)
    ((dx_one hc).differentiableAt one_ne_zero),mixed hc]
  linarith [raw_div hf hφ]

lemma fluxX_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    fluxX f φ z = ds f z ^ 2 * dx φ z + speed z * dx f z ^ 2 * ds φ z +
      (2 * dx f z * ds (ds f) z + ds speed z * dx f z ^ 2 +
        2 * speed z * dx f z * dx (ds f) z) * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (speed_smooth z).differentiableAt (by simp)
  have h₄ := hφ.differentiableAt (by norm_num)
  unfold fluxX curlTerm rawX
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul |
    apply DifferentiableAt.fun_add) only [ds_sum,ds_mul]
  rw [← mixed (hf.of_le (by norm_num))]
  ring

lemma fluxS_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    fluxS f φ z = dx f z ^ 2 * ds φ z -
      (2 * dx f z * ds f z + speed z * dx f z ^ 2) * dx φ z -
      (2 * dx f z * (dx (ds f) z + speed z * dx (dx f) z) + dx speed z * dx f z ^ 2) * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (speed_smooth z).differentiableAt (by simp)
  have h₄ := hφ.differentiableAt (by norm_num)
  unfold fluxS curlTerm rawS
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul |
    apply DifferentiableAt.fun_add) only [dx_sum,dx_mul]
  ring

def moving (f : Test) (z : ℝ × ℝ) := ds f z + speed z * dx f z
def movingH (f : Test) (z : ℝ × ℝ) := ds (ds f) z +
  2 * speed z * dx (ds f) z + (speed z)^2 * dx (dx f) z
def normal (f φ : Test) (z : ℝ × ℝ) := speed z * fluxS f φ z - fluxX f φ z

lemma normal_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    normal f φ z = -(moving f z)^2 * dx φ z -
      (2 * dx f z * movingH f z + (ds speed z + speed z * dx speed z) * dx f z ^ 2) * φ z := by
  rw [normal,fluxX_formula hf hφ,fluxS_formula hf hφ]
  unfold moving movingH
  ring

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegMoving.lean` -/

section

/-!
Rectify both confocal seams by (u,s) ↦ (2u cosh s,s). The x-component
of the ordinary divergence transforms into minus the normal flux. Unlike
b'(x), this speed remains bounded at both endpoints.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

def width (s : ℝ) := 2 * cosh s
def grid (z : ℝ × ℝ) : ℝ × ℝ := (z.1 * width z.2,z.2)

lemma width_pos (s : ℝ) : 0 < width s := mul_pos (by norm_num) (cosh_pos _)
lemma width_deriv (s : ℝ) : HasDerivAt width (2*sinh s) s :=
  (hasDerivAt_cosh s).const_mul 2

lemma grid_speed (u s : ℝ) : speed (grid (u,s)) = u * (2*sinh s) := by
  dsimp [speed,grid,width]
  have h := cosh_pos s
  field_simp

lemma grid_smooth : ContDiff ℝ ⊤ grid := by unfold grid width;fun_prop

lemma grid_upper (hu : |u| ≤ 1) (hs : 0 ≤ s) : b (u * width s) ≤ s := by
  have he : |u * width s| ≤ 2*cosh s := by
    rw [abs_mul,abs_of_pos (width_pos _)]
    exact mul_le_of_le_one_left (width_pos _).le hu
  by_cases h : |u * width s| ≤ 2
  · have hb : b (u * width s) = 0 := (slit_zero _).mpr (by simp only [slit,mem_ofPred_eq,xy_im,xy_re,true_and];exact h)
    exact hb ▸ hs
  have hb : cosh (b (u * width s)) = |u * width s|/2 := by
    rcases lt_abs.mp (not_le.mp h) with h'|h'
    · rw [b_right h'.le,abs_of_pos (by linarith : 0 < u*width s),cosh_arcosh (by linarith)]
    · rw [b_left (by linarith : u*width s ≤ -2),abs_of_neg (by linarith : u*width s < 0),
        cosh_arcosh (by linarith)]
  have hh := cosh_le_cosh.mp (by rw [hb];linarith : cosh (b (u * width s)) ≤ cosh s)
  rwa [abs_of_nonneg (show 0 ≤ b _ from G_nonneg _ 0),abs_of_nonneg hs] at hh

lemma grid_outer (hu : 1 ≤ |u|) : 2 ≤ |u*width s| := by
  rw [abs_mul,abs_of_pos (width_pos _)]
  exact le_trans (show 2 ≤ width s by unfold width;linarith [one_le_cosh s])
    (le_mul_of_one_le_left (width_pos _).le hu)

lemma grid_edge (hu : |u| = 1) (hs : 0 ≤ s) : b (u*width s) = s := by
  refine le_antisymm (grid_upper hu.le hs) ?_
  have h := upper_abscissa (x := u*width s) le_rfl
  rw [abs_mul,hu,one_mul,abs_of_pos (width_pos _),width] at h
  have hh := cosh_le_cosh.mp (by unfold width;linarith : cosh s ≤ cosh (b (u*width s)))
  rwa [abs_of_nonneg (show 0 ≤ b _ from G_nonneg _ 0),abs_of_nonneg hs] at hh

lemma grid_lower (hu : 1 < |u|) (s : ℝ) : s < b (u*width s) := by
  by_contra! h
  have he := upper_abscissa h
  rw [abs_mul,abs_of_pos (width_pos _)] at he
  exact not_lt.mpr he (lt_mul_of_one_lt_left (width_pos _) hu)

lemma grid_curve (u s : ℝ) :
    HasDerivAt (fun t => grid (u,t)) (speed (grid (u,s)),1) s := by
  rw [grid_speed]
  exact ((width_deriv s).const_mul u).prodMk (hasDerivAt_id' s)

lemma grid_move (hf : DifferentiableAt ℝ f (grid (u,s))) :
    HasDerivAt (fun t => f (grid (u,t))) (moving f (grid (u,s))) s := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt s (f := fun t => grid (u,t)) (grid_curve u s)
  rw [show ((speed (grid (u,s)),1) : ℝ × ℝ) = (0,1) + speed (grid (u,s)) • ((1,0) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul] at hd
  exact hd

lemma grid_accel (u s : ℝ) :
    ds speed (grid (u,s)) + speed (grid (u,s)) * dx speed (grid (u,s)) = u * width s := by
  have he : (fun t => speed (grid (u,t))) = fun t => u * (2*sinh t) := funext (grid_speed u)
  have h := grid_move ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  rw [he] at h
  exact h.unique (((hasDerivAt_sinh s).const_mul 2).const_mul u)

lemma grid_second (hf : ContDiffAt ℝ 2 f (grid (u,s))) :
    HasDerivAt (fun t => moving f (grid (u,t)))
      (movingH f (grid (u,s)) + (u * width s) * dx f (grid (u,s))) s := by
  have ha := grid_move ((dx_one hf).differentiableAt one_ne_zero)
  have hu := grid_move ((ds_one hf).differentiableAt one_ne_zero)
  have hs := grid_move ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  convert! hu.add (hs.fun_mul ha) using 1
  unfold moving movingH
  rw [← mixed hf, grid_accel]
  ring

lemma grid_high_H (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s) :
    movingH (high p) (grid (u,s)) = 0 := by
  have hx : 2 < |u * width s| := by
    rw [abs_mul,hu,one_mul,abs_of_pos (width_pos _),width]
    linarith [one_lt_cosh.mpr hs.ne']
  have hb : deriv b (u * width s) * speed (grid (u,s)) = 1 := by
    have he : b ∘ (fun t => u*width t) =ᶠ[𝓝 s] id := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact grid_edge hu ht.le
    have h := ((b_smooth hx).differentiableAt (by simp)).hasDerivAt.comp s
      (h := fun t => u * width t) ((width_deriv s).const_mul u)
    rw [grid_speed]
    exact h.unique ((hasDerivAt_id s).congr_of_eventuallyEq he)
  have he := crease_high hp hp' hx
  unfold th at he
  rw [grid_edge hu hs.le] at he
  let a := dx (dx (high p)) (grid (u,s))
  let v := dx (ds (high p)) (grid (u,s))
  let d := ds (ds (high p)) (grid (u,s))
  let D := deriv b (u*width s)
  let C := speed (grid (u,s))
  change a + 2 * D * v + D^2 * d = 0 at he
  change D * C = 1 at hb
  change d + 2 * C * v + C^2 * a = 0
  linear_combination C^2*he - (2*C*v + (D*C+1)*d)*hb

lemma grid_jets (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s) :
    moving (high p) (grid (u,s)) = moving (low p) (grid (u,s)) ∧
      (u * width s) * dx (high p) (grid (u,s)) =
        movingH (low p) (grid (u,s)) + (u * width s) * dx (low p) (grid (u,s)) := by
  have he : (fun t => high p (grid (u,t))) =ᶠ[𝓝 s] fun t => low p (grid (u,t)) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    have h := low_trace hp hp' (grid_outer (s := t) hu.ge)
    rw [grid_edge hu ht.le] at h
    exact h
  have hh (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 (high p) (grid (u,t)) :=
    (high_smooth hp hp' (grid_upper hu.le ht.le) (.inr ht.ne')).of_le le_top
  have hl (t : ℝ) : ContDiffAt ℝ 2 (low p) (grid (u,t)) :=
    (low_smooth hp hp' (grid_outer hu.ge) t).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hd : (fun t => moving (high p) (grid (u,t))) =ᶠ[𝓝 s] fun t => moving (low p) (grid (u,t)) := by
    filter_upwards [lt_mem_nhds hs,he.deriv] with t ht ht'
    rw [← (grid_move ((hh t ht).differentiableAt (by norm_num))).deriv,ht',
      (grid_move ((hl t).differentiableAt (by norm_num))).deriv]
  refine ⟨hd.eq_of_nhds,?_⟩
  have h := (grid_second (hh s hs)).unique ((grid_second (hl s)).congr_of_eventuallyEq hd)
  rwa [grid_high_H hp hp' hu hs,zero_add] at h

theorem grid_jump (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s)
    (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    normal (high p) φ (grid (u,s)) - normal (low p) φ (grid (u,s)) =
      -(u*width s) * (dx (high p) (grid (u,s)) - dx (low p) (grid (u,s)))^2 *
        φ (grid (u,s)) := by
  have hh : ContDiffAt ℝ 3 (high p) (grid (u,s)) :=
    (high_smooth hp hp' (grid_upper hu.le hs.le) (.inr hs.ne')).of_le le_top
  have hl : ContDiffAt ℝ 3 (low p) (grid (u,s)) :=
    (low_smooth hp hp' (grid_outer hu.ge) s).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨he,h⟩ := grid_jets hp hp' hu hs
  rw [normal_formula hh hφ,normal_formula hl hφ,grid_accel,he,grid_high_H hp hp' hu hs]
  linear_combination -2 * dx (low p) (grid (u,s)) * φ (grid (u,s)) * h

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegBottom.lean` -/

section

open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

lemma dx_horizontal (hf : DifferentiableAt ℝ f (x,s)) :
    HasDerivAt (fun t => f (t,s)) (dx f (x,s)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ s))

lemma dx_zero (hf : DifferentiableAt ℝ f (x,0))
    (he : ∀ᶠ t in 𝓝 x, f (t,0) = 0) : dx f (x,0) = 0 :=
  (dx_horizontal hf).unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he)

lemma ds_even (hf : DifferentiableAt ℝ f (x,0))
    (he : ∀ t, f (x,-t) = f (x,t)) : ds f (x,0) = 0 := by
  have hd := ds_vertical hf
  have ht : HasDerivAt (fun t => f (x,t)) (ds f (x,0)) (-(0:ℝ)) := by rw [neg_zero];exact hd
  have h := ht.comp (h := fun t => -t) (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hh := hd.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  linarith

lemma speed_zero (x : ℝ) : speed (x,0) = 0 := by simp [speed]
lemma speed_dx_zero (x : ℝ) : dx speed (x,0) = 0 :=
  dx_zero ((speed_smooth _).differentiableAt (by simp)) (Eventually.of_forall speed_zero)

lemma bottom_zero (hf : ContDiffAt ℝ 3 f (x,0)) (hφ : ContDiffAt ℝ 2 φ (x,0))
    (he : ds φ (x,0) = 0)
    (hj : dx f (x,0) = 0 ∨ ds f (x,0) = 0 ∧ dx (ds f) (x,0) = 0) :
    fluxS f φ (x,0) = 0 := by
  rw [fluxS_formula hf hφ,speed_zero,speed_dx_zero,he]
  rcases hj with h|⟨h,h'⟩
  · rw [h];ring
  · rw [h,h'];ring

lemma pole_hi_even (hp : p < x) (t : ℝ) :
    high p (x,-t) = high p (x,t) := by
  simp [high,hp.not_gt,axisP,focus,distP,htSq,tanh_eq_sinh_div_cosh,neg_div]

lemma b_inner (hx : |x| < 2) : b x = 0 := (slit_zero _).mpr (by simp [slit,hx.le])

lemma bottom_high (hp : -2 < p) (hp' : p < 2) (hx : |x| < 2) (hn : x ≠ p)
    (hφ : ContDiffAt ℝ 2 φ (x,0)) (he : ds φ (x,0) = 0) :
    fluxS (high p) φ (x,0) = 0 := by
  have hf := high_smooth hp hp' (b_inner hx).le (.inl hn)
  apply bottom_zero (hf.of_le le_top) hφ he
  rcases lt_or_gt_of_ne hn with h|h
  · left
    apply dx_zero (hf.differentiableAt (by simp))
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx),gt_mem_nhds h]
      with t ht ht'
    rw [← F_high hp hp' (b_inner ht).le,transplant_zero hp ht'.le]
  · right
    refine ⟨ds_even (hf.differentiableAt (by simp)) (pole_hi_even h),?_⟩
    apply dx_zero ((ds_two (hf.of_le le_top)).differentiableAt (by norm_num))
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx),lt_mem_nhds h]
      with t ht ht'
    exact ds_even ((high_smooth hp hp' (b_inner ht).le (.inl ht'.ne')).differentiableAt
      (by simp)) (pole_hi_even ht')

lemma bottom_low (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|)
    (hφ : ContDiffAt ℝ 2 φ (x,0)) (he : ds φ (x,0) = 0) :
    fluxS (low p) φ (x,0) = 0 := by
  have hf := (low_smooth hp hp' hx.le 0).of_le
    (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  apply bottom_zero hf hφ he
  rcases lt_abs.mp hx with h|h
  · right
    have hu (t : ℝ) (ht : 2 < t) : ds (low p) (t,0) = 0 :=
      ds_even ((low_smooth hp hp' (ht.le.trans (le_abs_self _)) 0).differentiableAt
        (by simp)) (by simp [low,show ¬t<0 by linarith])
    refine ⟨hu x h,?_⟩
    apply dx_zero ((ds_two hf).differentiableAt (by norm_num))
    filter_upwards [lt_mem_nhds h] with t ht
    exact hu t ht
  · left
    apply dx_zero (hf.differentiableAt (by norm_num))
    filter_upwards [gt_mem_nhds (show x < 0 by linarith)] with t ht
    simp [low,ht]

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegGrid.lean` -/

section

/-!
Change of variables and compact support for the confocal flux. The transformed
strips are rectangles in (u,s), so their divergence theorem needs only the
ordinary one-dimensional fundamental theorem, including on the two rays.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

def across (f φ : Test) : Test := fun z => -normal f φ (grid z)
def along (f φ : Test) : Test := fun z => width z.2 * fluxS f φ (grid z)

lemma normal_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (normal f φ) z :=
  (((speed_smooth z).of_le le_top).mul (fluxS_smooth hf hφ)).sub (fluxX_smooth hf hφ)

lemma across_smooth (hf : ContDiffAt ℝ 3 f (grid z)) (hφ : ContDiffAt ℝ 2 φ (grid z)) :
    ContDiffAt ℝ 1 (across f φ) z :=
  ((normal_smooth hf hφ).fun_comp z (grid_smooth.contDiffAt.of_le le_top)).neg

lemma along_smooth (hf : ContDiffAt ℝ 3 f (grid z)) (hφ : ContDiffAt ℝ 2 φ (grid z)) :
    ContDiffAt ℝ 1 (along f φ) z :=
  (show ContDiffAt ℝ 1 (fun t : ℝ × ℝ => width t.2) z from contDiffAt_const.mul contDiffAt_snd.cosh).mul
    ((fluxS_smooth hf hφ).fun_comp z (grid_smooth.contDiffAt.of_le le_top))

lemma grid_horizontal (h : DifferentiableAt ℝ f (grid (u,s))) :
    HasDerivAt (fun t => f (grid (t,s))) (width s * dx f (grid (u,s))) u := by
  have hh : HasDerivAt (fun t => grid (t,s)) (width s,0) u := by
    simpa [grid] using (((hasDerivAt_id' u).mul_const (width s)).prodMk (hasDerivAt_const _ s))
  have hd := h.hasFDerivAt.comp_hasDerivAt u (f := fun t => grid (t,s)) hh
  rw [show ((width s,0) : ℝ × ℝ) = width s • ((1,0) : ℝ × ℝ)
    by ext <;> simp,map_smul] at hd
  exact hd

lemma across_dx (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    dx (across f φ) (u,s) =
      -(width s * dx (normal f φ) (grid (u,s))) :=
  (dx_horizontal ((across_smooth hf hφ).differentiableAt one_ne_zero)).unique
    (grid_horizontal ((normal_smooth hf hφ).differentiableAt one_ne_zero)).neg

lemma along_ds (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    ds (along f φ) (u,s) =
      2 * sinh s * fluxS f φ (grid (u,s)) + width s * moving (fluxS f φ) (grid (u,s)) :=
  (ds_vertical ((along_smooth hf hφ).differentiableAt one_ne_zero)).unique
    ((width_deriv _).fun_mul (grid_move ((fluxS_smooth hf hφ).differentiableAt one_ne_zero)))

lemma width_speed (u s : ℝ) : width s * dx speed (grid (u,s)) = 2*sinh s := by
  have h := grid_horizontal ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  simp only [grid_speed] at h
  simpa only [one_mul] using h.unique ((hasDerivAt_id' u).mul_const (2*sinh s))

theorem grid_div (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    dx (across f φ) (u,s) + ds (along f φ) (u,s) =
      width s * (action f φ (grid (u,s)) - density f (grid (u,s))*φ (grid (u,s))) := by
  have h₁ := (speed_smooth (grid (u,s))).differentiableAt (by simp)
  have h₂ := (fluxS_smooth hf hφ).differentiableAt one_ne_zero
  have h₃ := (fluxX_smooth hf hφ).differentiableAt one_ne_zero
  rw [across_dx hf hφ,along_ds hf hφ,← flux_div hf hφ]
  unfold normal
  rw [dx_minus (h₁.fun_mul h₂) h₃,dx_mul h₁ h₂,moving,← width_speed u]
  ring

lemma ev_dx_zero (he : f =ᶠ[𝓝 z] 0) : dx f =ᶠ[𝓝 z] 0 := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
  change fderiv ℝ f w (1,0) = 0
  rw [hw];simp

lemma ev_ds_zero (he : f =ᶠ[𝓝 z] 0) : ds f =ᶠ[𝓝 z] 0 := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
  change fderiv ℝ f w (0,1) = 0
  rw [hw];simp

lemma action_zero (he : φ =ᶠ[𝓝 z] 0) (f : Test) : action f φ z = 0 := by
  simp only [action, (ev_ds_zero (ev_ds_zero he)).eq_of_nhds,
    (ev_dx_zero (ev_ds_zero he)).eq_of_nhds,(ev_dx_zero (ev_dx_zero he)).eq_of_nhds,
    Pi.zero_apply,mul_zero,sub_zero,add_zero]

lemma flux_zero (he : φ =ᶠ[𝓝 z] 0) (f : Test) :
    fluxX f φ =ᶠ[𝓝 z] 0 ∧ fluxS f φ =ᶠ[𝓝 z] 0 := by
  have hh : curlTerm f φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with v hv
    simp [curlTerm,hv]
  apply Filter.eventually_and.mp
  filter_upwards [he,ev_dx_zero he,ev_ds_zero he,ev_dx_zero hh,ev_ds_zero hh] with v h h₁ h₂ h₃ h₄
  simp [fluxX,fluxS,h,h₁,h₂,h₃,h₄,rawX,rawS]

lemma grid_zero (he : grid z ∉ tsupport φ) (f : Test) :
    across f φ =ᶠ[𝓝 z] 0 ∧ along f φ =ᶠ[𝓝 z] 0 := by
  obtain ⟨h₁,h₂⟩ := flux_zero (notMem_tsupport_iff_eventuallyEq.mp he) f
  apply Filter.eventually_and.mp
  filter_upwards [(grid_smooth.continuous.tendsto z).eventually h₁,
    (grid_smooth.continuous.tendsto z).eventually h₂] with w h₁ h₂
  simp [across,normal,along,h₁,h₂]

lemma grid_norm (z : ℝ × ℝ) : ‖z‖ ≤ ‖grid z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  apply max_le_max _ le_rfl
  change ‖z.1‖ ≤ ‖z.1 * width z.2‖
  rw [norm_mul, Real.norm_eq_abs (width _),abs_of_pos (width_pos _)]
  exact le_mul_of_one_le_right (norm_nonneg _) (by unfold width;linarith [one_le_cosh z.2])

lemma grid_compact (hk : HasCompactSupport φ) : IsCompact (grid ⁻¹' tsupport φ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    ((isClosed_tsupport φ).preimage grid_smooth.continuous) ?_
  intro z hz
  rw [mem_closedBall,_root_.dist_zero_right]
  exact (grid_norm z).trans (hR _ hz)

lemma across_compact (hk : HasCompactSupport φ) (f : Test) : HasCompactSupport (across f φ) :=
  HasCompactSupport.of_support_subset_isCompact (grid_compact hk)
    (fun z hz => by by_contra he; exact hz (grid_zero he f).1.eq_of_nhds)

lemma along_compact (hk : HasCompactSupport φ) (f : Test) : HasCompactSupport (along f φ) :=
  HasCompactSupport.of_support_subset_isCompact (grid_compact hk)
    (fun z hz => by by_contra he; exact hz (grid_zero he f).2.eq_of_nhds)

def cell (p : ℝ) (T : Test → Test) : Test :=
  fun z => if |z.1| ≤ 1 then T (high p) z else T (low p) z

def xa (φ : Test) (f : Test) : Test := dx (across f φ)
def sa (φ : Test) (f : Test) : Test := ds (along f φ)
def scaled (φ : Test) (f : Test) : Test := fun z => width z.2 * action f φ (grid z)

lemma branch_cell (p : ℝ) (φ : Test) (u : ℝ) (hs : 0 ≤ s) :
    cell p (scaled φ) (u,s) =
      width s * action (branch p (grid (u,s))) φ (grid (u,s)) := by
  dsimp only [cell,scaled,branch,grid]
  by_cases hu : |u| ≤ 1
  · rw [if_pos hu,if_pos (grid_upper hu hs)]
  · rw [if_neg hu,if_neg (not_le.mpr (grid_lower (not_le.mp hu) s))]

lemma upperVolume_eq : upperVolume = volume.restrict {z : ℝ × ℝ | 0 ≤ z.2} := by
  have he : {z : ℝ × ℝ | 0 ≤ z.2} = univ ×ˢ Ici 0 := by ext; simp
  rw [he,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

lemma smooth_high_grid (hp : -2 < p) (hp' : p < 2) (hp0 : (p,0) ∉ tsupport φ)
    (h : grid z ∈ tsupport φ) (hz : 0 ≤ z.2) (hu : |z.1| ≤ 1) :
    ContDiffAt ℝ 3 (high p) (grid z) := by
  have hn : z.1*width z.2 ≠ p ∨ z.2 ≠ 0 := by
    by_contra! h'
    have h₀ : grid z = (p,0) := Prod.ext h'.1 h'.2
    exact hp0 (h₀ ▸ h)
  exact (high_smooth hp hp' (grid_upper hu hz) hn).of_le le_top

lemma smooth_low_grid (hp : -2 < p) (hp' : p < 2) (hu : 1 ≤ |z.1|) :
    ContDiffAt ℝ 3 (low p) (grid z) :=
  (low_smooth hp hp' (grid_outer hu) z.2).of_le
    (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))

lemma cell_integrable (hp : -2 < p) (hp' : p < 2) (hk : HasCompactSupport φ)
    (hp0 : (p,0) ∉ tsupport φ) {T : Test → Test}
    (ht : ∀ {f z}, ContDiffAt ℝ 3 f (grid z) → ContinuousAt (T f) z)
    (ht0 : ∀ f z, grid z ∉ tsupport φ → T f z = 0) :
    Integrable (cell p T) upperVolume := by
  let K := grid ⁻¹' tsupport φ
  have hh : IsCompact K := grid_compact hk
  let U := {z : ℝ × ℝ | 0 ≤ z.2}
  have hU : IsClosed U := isClosed_le continuous_const continuous_snd
  let I := {z : ℝ × ℝ | |z.1| ≤ 1}
  let J := {z : ℝ × ℝ | 1 ≤ |z.1|}
  have hI : IsClosed I := isClosed_le continuous_fst.abs continuous_const
  have hJ : IsClosed J := isClosed_le continuous_const continuous_fst.abs
  have hi : ContinuousOn (T (high p)) ((K ∩ U) ∩ I) := fun _ hz =>
    (ht (smooth_high_grid hp hp' hp0 hz.1.1 hz.1.2 hz.2)).continuousWithinAt
  have hj : ContinuousOn (T (low p)) ((K ∩ U) ∩ J) := fun _ hz =>
    (ht (smooth_low_grid hp hp' hz.2)).continuousWithinAt
  have hk' := hh.inter_right hU
  have ha : IntegrableOn (cell p T) ((K ∩ U) ∩ I) :=
    (hi.integrableOn_compact (hk'.inter_right hI)).congr_fun
      (fun _ hz => (if_pos hz.2).symm) (hk'.inter_right hI).measurableSet
  have hb : IntegrableOn (cell p T) ((K ∩ U) ∩ Iᶜ) := by
    have hs : (K ∩ U) ∩ Iᶜ ⊆ (K ∩ U) ∩ J :=
      fun z hz => ⟨hz.1,(not_le.mp (show ¬ |z.1| ≤ 1 from hz.2)).le⟩
    exact ((hj.integrableOn_compact (hk'.inter_right hJ)).mono_set hs).congr_fun
      (fun _ hz => (if_neg hz.2).symm) (hk'.measurableSet.inter hI.measurableSet.compl)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ ?_
  · rw [IntegrableOn,upperVolume_eq,Measure.restrict_restrict hh.measurableSet]
    exact (ha.union hb).mono_set (by tauto_set)
  · intro z hz
    unfold cell; split_ifs <;> exact ht0 _ z hz

lemma xa_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) : Integrable (cell p (xa φ)) upperVolume :=
  cell_integrable hp hp' hk hp0 (fun {f z} h =>
    (dx_smooth (n:=0) ((across_smooth h hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (fun f z hz => (ev_dx_zero (grid_zero hz f).1).eq_of_nhds)

lemma sa_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) : Integrable (cell p (sa φ)) upperVolume :=
  cell_integrable hp hp' hk hp0 (fun {f z} h =>
    (ds_smooth (n:=0) ((along_smooth h hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (fun f z hz => (ev_ds_zero (grid_zero hz f).2).eq_of_nhds)

lemma action_cts (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContinuousAt (action f φ) z := by
  have ha := (dx_two hf).continuousAt
  have hb := (ds_two hf).continuousAt
  have hc := (ds_smooth (n:=0) ((ds_one hφ).of_le (by norm_num))).continuousAt
  have hd := (dx_smooth (n:=0) ((ds_one hφ).of_le (by norm_num))).continuousAt
  have he := (dx_smooth (n:=0) ((dx_one hφ).of_le (by norm_num))).continuousAt
  exact (((ha.pow 2).mul hc).sub (((continuousAt_const.mul ha).mul hb).mul hd)).add
    ((hb.pow 2).mul he)

lemma scaled_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    Integrable (cell p (scaled φ)) upperVolume := by
  refine cell_integrable hp hp' hk hp0 ?_ ?_
  · intro f z h
    exact (show ContinuousAt (fun t : ℝ × ℝ => width t.2) z from
      by unfold width; fun_prop).mul
      ((action_cts h hf.contDiffAt).comp grid_smooth.continuous.continuousAt)
  · intro f z hz
    rw [scaled,action_zero (notMem_tsupport_iff_eventuallyEq.mp hz) f,mul_zero]

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegPositive.lean` -/

section

/-!
Rectangular divergence theorem for the two confocal charts.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f φ : Test}

lemma ne_ae (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]

lemma strictly_pos : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ici 0), 0 < s := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae (ne_ae 0)] with s h h'
  exact lt_of_le_of_ne h (Ne.symm h')

lemma upper_pos : ∀ᵐ z ∂upperVolume, 0 < z.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    (Eventually.of_forall fun _ => strictly_pos)

lemma along_vanish (hk : HasCompactSupport φ)
    (hi : IntegrableOn (fun s => sa φ f (u,s)) (Ici 0))
    (hd : ∀ s ∈ Ici (0:ℝ), ContDiffAt ℝ 1 (along f φ) (u,s))
    (h₀ : fluxS f φ (grid (u,0)) = 0) : (∫ s in Ici 0, sa φ f (u,s)) = 0 := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (f':=fun t => sa φ f (u,t))
    (fun s hs => ds_vertical ((hd s hs).differentiableAt one_ne_zero))
    (hi.mono_set Ioi_subset_Ici_self) (compact_limits (slice_s (along_compact hk f) u)).2
  simpa only [along,h₀,mul_zero,sub_zero] using h

lemma sa_zero (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (he : ∀ x, ds φ (x,0)=0) :
    (∫ z, cell p (sa φ) z ∂upperVolume) = 0 := by
  have hi := sa_int hp hp' hf hk hp0
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae,ne_ae 1,ne_ae (-1),ne_ae (p / 2)] with u h hu₁ hu₂ hu₃
  have hneq : |u| ≠ 1 := by rw [ne_eq,abs_eq (by norm_num : (0:ℝ) ≤ 1)];tauto
  by_cases hu : |u| ≤ 1
  · simp only [cell,if_pos hu] at h ⊢
    have hx : |u * width 0| < 2 := by simp [width,abs_mul];linarith [lt_of_le_of_ne hu hneq]
    have hn : u * width 0 ≠ p := by simp [width];exact fun h' => hu₃ (by linarith)
    refine along_vanish hk h ?_ (bottom_high hp hp' hx hn hf.contDiffAt (he _))
    exact fun s hs => along_smooth
      ((high_smooth hp hp' (grid_upper hu hs) (by
        by_cases h : s = 0
        · exact .inl (by rw [h];exact hn)
        · exact .inr h)).of_le le_top) hf.contDiffAt
  · simp only [cell,if_neg hu] at h ⊢
    have hx : 2 < |u * width 0| := by simp [width,abs_mul];linarith [not_le.mp hu]
    refine along_vanish hk h ?_ (bottom_low hp hp' hx hf.contDiffAt (he _))
    exact fun _ _ => along_smooth (smooth_low_grid hp hp' (not_le.mp hu).le) hf.contDiffAt

lemma integral_three {a c d : ℝ → ℝ} (hi : Integrable d)
    (hl : HasCompactSupport c)
    (hc : ∀ t, 1 ≤ |t| → ContinuousAt c t)
    (hac : ∀ t, |t| ≤ 1 → HasDerivAt a (d t) t)
    (hcc : ∀ t, 1 < |t| → HasDerivAt c (d t) t) :
    (∫ t, d t) = c (-1) - a (-1) + a 1 - c 1 := by
  obtain ⟨hl,hr⟩ := compact_limits hl
  have h₁ := integral_Iic_of_hasDerivAt_of_tendsto (a := -1) (f':=d)
    (hc _ (by norm_num)).continuousWithinAt
    (fun t ht => hcc t (lt_abs.mpr (.inr (by change t < -1 at ht;linarith)))) hi.integrableOn hl
  have h₂ := integral_Ioi_of_hasDerivAt_of_tendsto (a := 1) (f':=d)
    (hc _ (by norm_num)).continuousWithinAt
    (fun t ht => hcc t (lt_abs.mpr (.inl ht))) hi.integrableOn hr
  have hle : (-1:ℝ) ≤ 1 := by norm_num
  have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=a) (f':=d) hle
    (fun t ht => (hac t (abs_le.mpr ht)).continuousAt.continuousWithinAt)
    (fun t ht => hac t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)) hi.intervalIntegrable
  rw [intervalIntegral.integral_of_le hle] at h₃
  rw [← intervalIntegral.integral_Iic_add_Ioi (b:=1) hi.integrableOn hi.integrableOn,
    ← Iic_union_Ioc_eq_Iic hle,setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hi.integrableOn hi.integrableOn,h₁,h₂,h₃]
  ring

lemma across_int_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hn : ∀ z, 0 ≤ φ z) (hs : 0 < s)
    (hi : Integrable (fun u => cell p (xa φ) (u,s))) :
    0 ≤ ∫ u, cell p (xa φ) (u,s) := by
  have hl (u : ℝ) (hu : 1 ≤ |u|) := dx_horizontal
    ((across_smooth (z:=(u,s)) (smooth_low_grid hp hp' hu)
      hf.contDiffAt).differentiableAt one_ne_zero)
  have he := integral_three (a := fun u => across (high p) φ (u,s)) hi
    (slice_x (across_compact hk (low p)) s) (fun u hu => (hl u hu).continuousAt)
    (fun u hu => by
      simp only [cell,if_pos hu,xa]
      exact dx_horizontal ((across_smooth
        ((high_smooth hp hp' (grid_upper hu hs.le) (.inr hs.ne')).of_le le_top)
        hf.contDiffAt).differentiableAt one_ne_zero))
    (fun u hu => by simp only [cell,if_neg hu.not_ge,xa];exact hl u hu.le)
  rw [he]
  have h₁ := grid_jump hp hp' (u:=-1) (by norm_num) hs hf.contDiffAt
  have h₂ := grid_jump hp hp' (u:=1) (by norm_num) hs hf.contDiffAt
  have h₃ : 0 ≤ normal (high p) φ (grid (-1,s)) - normal (low p) φ (grid (-1,s)) := by
    rw [h₁,neg_one_mul,neg_neg]
    exact mul_nonneg (mul_nonneg (width_pos _).le (sq_nonneg _)) (hn _)
  have h₄ : normal (high p) φ (grid (1,s)) - normal (low p) φ (grid (1,s)) ≤ 0 := by
    rw [h₂,one_mul,neg_mul,neg_mul,neg_nonpos]
    exact mul_nonneg (mul_nonneg (width_pos _).le (sq_nonneg _)) (hn _)
  unfold across
  linarith

theorem xa_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, cell p (xa φ) z ∂upperVolume := by
  have hi := xa_int hp hp' hf hk hp0
  rw [integral_prod _ hi,integral_integral_swap (f:=fun u s=>cell p (xa φ) (u,s)) hi]
  apply integral_nonneg_of_ae
  filter_upwards [hi.prod_left_ae,strictly_pos] with s hI hs
  exact across_int_nonneg hp hp' hf hk hn hs hI

lemma cell_le (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hn : ∀ z, 0 ≤ φ z) (u : ℝ) (hs : 0 < s) :
    cell p (xa φ) (u,s) + cell p (sa φ) (u,s) ≤ cell p (scaled φ) (u,s) := by
  have hh (f : Test) (h : ContDiffAt ℝ 3 f (grid (u,s))) (hd : 0 ≤ density f (grid (u,s))) :
      xa φ f (u,s) + sa φ f (u,s) ≤ scaled φ f (u,s) := by
    rw [xa,sa,grid_div h hf.contDiffAt]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hd (hn _))) (width_pos _).le
  by_cases hu : |u| ≤ 1
  · simp only [cell,if_pos hu]
    exact hh _ ((high_smooth hp hp' (grid_upper hu hs.le) (.inr hs.ne')).of_le le_top)
      (high_nonneg hp hp' (grid_upper hu hs.le) hs)
  · simp only [cell,if_neg hu]
    exact hh _ (smooth_low_grid hp hp' (not_le.mp hu).le)
      (low_nonneg hp hp' (grid_outer (not_le.mp hu).le) s)

theorem scaled_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z)
    (he : ∀ x, ds φ (x,0)=0) : 0 ≤ ∫ z, cell p (scaled φ) z ∂upperVolume := by
  have hx := xa_int hp hp' hf hk hp0
  have hs := sa_int hp hp' hf hk hp0
  refine le_trans ?_ (integral_mono_ae (hx.add hs) (scaled_int hp hp' hf hk hp0) ?_)
  · rw [integral_add' hx hs, sa_zero hp hp' hf hk hp0 he,add_zero]
    exact xa_nonneg hp hp' hf hk hp0 hn
  · filter_upwards [upper_pos] with z hz
    exact cell_le hp hp' hf hn z.1 hz

lemma action_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    Integrable (fun z => action (branch p z) φ z) upperVolume := by
  obtain ⟨C,_,hb⟩ := coeff_bound hp hp' hk.isCompact hp0
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ) ?_
    (fun z h => action_zero (notMem_tsupport_iff_eventuallyEq.mp h) _)
  let μ := upperVolume.restrict (tsupport φ)
  have hc : ∀ᵐ z ∂μ, ‖A p z‖ ≤ C ∧ ‖L p z‖ ≤ C ∧ ‖M p z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hk.isCompact.measurableSet,
       ae_restrict_of_ae upper_pos] with z hz hs
    exact hb z hz hs.le
  have h₁ : Integrable (ds (ds φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (ds_smooth (n:=0) ((ds_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_ds (compact_ds hk))
  have h₂ : Integrable (dx (ds φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (dx_smooth (n:=0) ((ds_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_dx (compact_ds hk))
  have h₃ : Integrable (dx (dx φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (dx_smooth (n:=0) ((dx_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_dx (compact_dx hk))
  exact ((h₁.bdd_mul (measurable_A p).aestronglyMeasurable (hc.mono fun _ h => h.1)).sub
    (h₂.bdd_mul (measurable_L p).aestronglyMeasurable (hc.mono fun _ h => h.2.1))).add
    (h₃.bdd_mul (measurable_M p).aestronglyMeasurable (hc.mono fun _ h => h.2.2))

lemma scaled_eq (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    (∫ z, cell p (scaled φ) z ∂upperVolume) =
      ∫ z, action (branch p z) φ z ∂upperVolume := by
  have hi := scaled_int hp hp' hf hk hp0
  have ha := action_int hp hp' hf hk hp0
  rw [integral_prod _ hi,integral_integral_swap (f:=fun u s=>cell p (scaled φ) (u,s)) hi,
    integral_prod _ ha,integral_integral_swap (f:=fun x s=>action (branch p (x,s)) φ (x,s)) ha]
  apply integral_congr_ae
  filter_upwards [strictly_pos] with s hs
  simp_rw [branch_cell p φ _ hs.le, grid]
  rw [integral_const_mul,
    Measure.integral_comp_mul_right (fun x => action (branch p (x,s)) φ (x,s)) (width s),
    abs_of_pos (inv_pos.mpr (width_pos _)),smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (width_pos s).ne',one_mul]

/-- Distributional nonnegativity of the *actual* graph tensor, including the
singular part on both seams and zero boundary flux under even testing. -/
theorem positive (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z)
    (he : ∀ x, ds φ (x,0)=0) :
    0 ≤ ∫ z, (A p z * ds (ds φ) z - L p z * dx (ds φ) z + M p z * dx (dx φ) z) ∂upperVolume := by
  have h := scaled_nonneg hp hp' hf hk hp0 hn he
  rw [scaled_eq hp hp' hf hk hp0] at h
  exact h

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/WeakMollifier.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- A separable normalized mollifier in the two coordinates, preserving
reflection across the axis as well as central inversion. -/
theorem exists_kernel {δ : ℝ} (hd : 0 < δ) : ∃ k : Test, Kernel k δ := by
  let f : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩
  let g : Test := fun u => f u.1 * f u.2
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hg : ContDiff ℝ ∞ g :=
    (hf.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have hz (u : Pt) (hu : δ ≤ ‖u‖) : g u = 0 := by
    rw [Prod.norm_def] at hu
    rcases le_max_iff.mp hu with h|h
    · have h' : f u.1 = 0 := f.zero_of_le_dist (by rw [_root_.dist_zero_right];exact h)
      simp [g,h']
    have h' : f u.2 = 0 := f.zero_of_le_dist (by rw [_root_.dist_zero_right];exact h)
    simp [g,h']
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pt) δ) ?_
    intro u hu
    rw [mem_closedBall,_root_.dist_zero_right]
    exact le_of_not_gt (fun h => hu (hz _ h.le))
  have hn : 0 ≤ g := fun _ => mul_nonneg f.nonneg f.nonneg
  have h0 : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
  have hi : 0 < ∫u,g u := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 0) hc hn (by simp [g,h0])
  refine ⟨fun u => g u / ∫v,g v, hg.div_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact HasCompactSupport.mul_right (f' := fun _ => (∫v,g v)⁻¹) hc
  · intro u; simp [reflect,g,f.neg]
  · intro u; simp [g,f.neg]
  · intro u; exact div_nonneg (hn _) hi.le
  · rw [integral_div,div_self hi.ne']
  · intro u hu; simp [hz u hu]

theorem kernel_sequence : ∃ k : ℕ → Test, ∃ δ : ℕ → ℝ,
    (∀n, Kernel (k n) (δ n)) ∧ Tendsto δ atTop (𝓝 0) := by
  choose k hk using (fun n : ℕ => exists_kernel (show 0 < 1 / ((n:ℝ)+1) by positivity))
  exact ⟨k,_,hk,tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/GreenGrad.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

lemma grad_inverse_decay {f g : ℂ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    (he : ∀ᶠ z : ℂ in cobounded ℂ, g z = Real.log ‖z‖ + f z⁻¹) :
    ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
      ‖fderiv ℝ g z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let C := ‖fderiv ℝ f 0‖ + 1
  have hc : ‖fderiv ℝ f 0‖ < C := lt_add_one _
  have hn := (hf.continuousAt_fderiv (by norm_num)).norm
  refine ⟨C,(norm_nonneg _).trans_lt hc,?_⟩
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have he' : ∀ᶠ z : ℂ in cobounded ℂ,
      g =ᶠ[𝓝 z] ((fun u : ℂ => Real.log ‖u‖) + f ∘ Inv.inv) := by
    have hb : IsBounded {z : ℂ | g z = Real.log ‖z‖ + f z⁻¹}ᶜ := by
      rw [isBounded_def,compl_compl]; exact he
    obtain ⟨A,hA⟩ := hb.exists_norm_le
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop A)] with z hz
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with u hu
    by_contra h
    exact (hA u h).not_gt hu
  filter_upwards [he',ht.eventually (hn.eventually (gt_mem_nhds hc)),
    ht.eventually (hf.eventually (by norm_num)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz hC hdf hz'
  have hu : z ≠ 0 := norm_pos_iff.mp hz'
  have hd : DifferentiableAt ℝ (fun u : ℂ => Real.log ‖u‖) z :=
    (differentiableAt_id.norm ℂ hu).log (norm_ne_zero_iff.mpr hu)
  have hinv := (hasDerivAt_inv hu).hasFDerivAt.restrictScalars ℝ
  have hdf' := hdf.differentiableAt (by norm_num)
  rw [hz.fderiv_eq, fderiv_add hd (hdf'.comp z hinv.differentiableAt),
    add_sub_cancel_left, fderiv_comp _ hdf' hinv.differentiableAt, hinv.fderiv]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (sq_nonneg _)).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg,norm_inv,norm_pow,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  exact hC.le

lemma Balanced.green_grad (hb : Balanced q r) : ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
    ‖fderiv ℝ (green q r) z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let f (z : ℂ) := (q.natDegree : ℝ)⁻¹ * (log ‖q.reverse.eval z‖ - log (r^q.natDegree))
  have hq : q.reverse.eval 0 ≠ 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact norm_pos_iff.mp (by rw [hb.leading];exact pow_pos hb.radius _)
  have hc : ContDiffAt ℝ 1 (fun z => q.reverse.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q.reverse 0 (mem_univ _)).contDiffAt.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_const.mul (((hc.norm ℂ hq).log (norm_ne_zero_iff.mpr hq)).sub contDiffAt_const)
  apply grad_inverse_decay hf
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hb.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  filter_upwards [ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_inv₀_cobounded.eventually (hc.continuousAt.eventually_ne hq)] with z hv hz hn
  let _ : Invertible z := invertibleOfNonzero (norm_pos_iff.mp hz)
  have he : q.reverse.eval z⁻¹ * z^q.natDegree = q.eval z := by
    simpa only [eval₂_id,invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℂ) z q
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb.degree
  unfold f green
  rw [max_eq_right hv,←he,norm_mul,norm_pow,
    log_mul (norm_ne_zero_iff.mpr hn) (by positivity),log_pow]
  field_simp
  ring
end Split509

end
end
/-! ### Upstream module `Proof509/RegTail.lean` -/

section

/-!
Tail bounds from a single analytic germ in the compressed coordinates
(v,w)=(x·exp(−2s),exp(−2s)). Both coordinates shrink uniformly over
the entire confocal upper region, even on its two boundary arcs.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
variable {p x s : ℝ}

def compress (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 * exp (-u.2)^2, exp (-u.2)^2)
def farR (u : ℝ × ℝ) := 1 + u.2 + 2*u.1/(1+u.2)
def farD (p : ℝ) (u : ℝ × ℝ) :=
  √(farR u ^ 2 - (p+2) * (2*u.1+(2-p)*u.2))
def farA (p : ℝ) (u : ℝ × ℝ) := (farR u + farD p u) / (p+2)
def germ (p : ℝ) (u : ℝ × ℝ) :=
  log (farA p u + √(farA p u ^ 2 - u.2))
def asym (p : ℝ) (u : ℝ × ℝ) := u.2 + germ p (compress u)

lemma farR_eq (x s : ℝ) :
    farR (compress (x,s)) = exp (-s) * focus x s := by
  dsimp only [compress,farR,focus]
  rw [cosh_eq,exp_neg]
  have he := exp_pos s
  field_simp

lemma farD_eq (p : ℝ) (hb : b x ≤ s) :
    farD p (compress (x,s)) = exp (-s) * distP p x s := by
  have he : 0 ≤ distP p x s := sqrt_nonneg _
  have hh : distP p x s ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  rw [farD,farR_eq,show (exp (-s) * focus x s)^2 -
      (p+2) * (2*(compress (x,s)).1+(2-p)*(compress (x,s)).2) =
      (exp (-s)*distP p x s)^2 by
    rw [mul_pow,mul_pow,← focus_sq,hh]; unfold compress; dsimp;ring]
  exact Real.sqrt_sq (by positivity)

lemma farA_eq (p : ℝ) (hb : b x ≤ s) :
    farA p (compress (x,s)) = exp (-s) * axisP p x s := by
  rw [farA,farR_eq,farD_eq p hb,axisP];ring

lemma high_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s) :
    high p (x,s) = asym p (x,s) := by
  have h := axisP_large hp hp' hb (.inr hs.ne')
  have hk : axisP p x s + √(axisP p x s^2-1) ≠ 0 := by positivity
  have he : farA p (compress (x,s)) ^ 2 - (compress (x,s)).2 =
      exp (-s)^2 * (axisP p x s ^ 2 - 1) := by
    rw [farA_eq p hb]; dsimp [compress];ring
  rw [← F_high hp hp' hb,F_axis hb,asym,germ,he,farA_eq p hb,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (exp_pos _).le,← mul_add,Real.log_mul (exp_pos _).ne' hk,log_exp,arcosh]
  simp

lemma germ_smooth (hp : -2 < p) : ContDiffAt ℝ ⊤ (germ p) 0 := by
  have h : 0 < p+2 := by linarith
  have hR : ContDiffAt ℝ ⊤ farR 0 := by
    unfold farR;fun_prop (disch := norm_num)
  have hD : ContDiffAt ℝ ⊤ (farD p) 0 := by
    unfold farD;fun_prop (disch := norm_num [farR])
  have hA : ContDiffAt ℝ ⊤ (farA p) 0 := (hR.add hD).div_const _
  have hp0 : 0 < farA p 0 := by norm_num [farA,farR,farD];positivity
  have hx : 0 < farA p 0 ^ 2 - (0 : ℝ × ℝ).2 := by simp;positivity
  exact ContDiffAt.log (hA.add (((hA.pow 2).sub contDiffAt_snd).sqrt hx.ne'))
    (add_pos_of_pos_of_nonneg hp0 (sqrt_nonneg _)).ne'

lemma compress_bound (hb : b x ≤ s) : ‖compress (x,s)‖ ≤ 2 * exp (-s) := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have he := exp_pos (-s)
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [Prod.norm_def]
  dsimp only [compress,Real.norm_eq_abs]
  rw [abs_mul,abs_of_nonneg (sq_nonneg (exp (-s))),max_le_iff]
  constructor
  · have hh : |x| * exp (-s) ≤ 2 := by
      have hb' := mul_le_mul_of_nonneg_right (upper_abscissa hb) he.le
      rw [cosh_eq,show 2*((exp s + exp (-s))/2) * exp (-s) =
        exp s * exp (-s) + exp (-s) * exp (-s) by ring,← exp_add,add_neg_cancel,exp_zero] at hb'
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh he.le]
  · nlinarith

lemma asym_smooth (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ContDiffAt ℝ ⊤ (asym p) (x,s) :=
  contDiffAt_snd.add (h.fun_comp (x,s) (f := compress) (by unfold compress;fun_prop))

lemma high_d_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    fderiv ℝ (high p) (x,s) = fderiv ℝ (asym p) (x,s) := by
  have ha := high_smooth hp hp' hb (.inr hs.ne')
  have ht : Tendsto (fun t => (x,t)) (𝓝[>] s) (𝓝 (x,s)) :=
    (show ContinuousAt (fun t => (x,t)) s by fun_prop).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.continuousAt_fderiv (by simp)).tendsto.comp ht)
    (((asym_smooth h).continuousAt_fderiv (by simp)).tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  have he : high p =ᶠ[𝓝 (x,t)] asym p := by
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd (hb.trans_lt ht)] with u hu
    exact high_asym hp hp' hu.le ((G_nonneg u.1 0).trans_lt hu)
  exact he.fderiv_eq

lemma asym_dx (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    dx (asym p) (x,s) = fderiv ℝ (germ p) (compress (x,s)) (exp (-s)^2,0) := by
  have ht : HasDerivAt (fun t => compress (t,s)) (exp (-s)^2,0) x := by
    simpa [compress] using
      (((hasDerivAt_id' x).mul_const (exp (-s)^2)).prodMk (hasDerivAt_const _ (exp (-s)^2)))
  have he := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x ht).const_add s
  exact ((asym_smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x (l := asym p) ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ s)) |>.unique he

lemma asym_ds (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ds (asym p) (x,s) - 1 = fderiv ℝ (germ p) (compress (x,s)) ((-2:ℝ) • compress (x,s)) := by
  have ht : HasDerivAt (fun t => compress (x,t)) ((-2:ℝ) • compress (x,s)) s := by
    have hu := ((hasDerivAt_id' s).neg.exp).pow 2
    convert! (hu.const_mul x).prodMk hu using 1
    ext <;> simp [compress] <;> ring
  have he := (hasDerivAt_id' s).add ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ht)
  rw [(ds_vertical ((asym_smooth h).differentiableAt (by simp))).unique he]
  ring

theorem high_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ R : ℝ, ∀ {x s : ℝ}, R ≤ s → b x ≤ s →
      DifferentiableAt ℝ (high p) (x,s) ∧ |dx (high p) (x,s)| ≤ C * exp (-s)^2 ∧
        |ds (high p) (x,s)-1| ≤ C * exp (-s) := by
  let C := ‖fderiv ℝ (germ p) 0‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hs := germ_smooth hp
  have he : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ),
      ContDiffAt ℝ ⊤ (germ p) u ∧ ‖fderiv ℝ (germ p) u‖ < C :=
    (hs.eventually (by simp)).and ((hs.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ (germ p) 0‖ < C by unfold C; linarith)))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto (fun s => 2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε)))
  refine ⟨4*C, by positivity, R, ?_⟩
  intro x s hs' hb
  obtain ⟨hs,hsm⟩ := hR s hs'
  have hu := compress_bound hb
  obtain ⟨hg,hd⟩ := h (y := compress (x,s)) (by rw [_root_.dist_zero_right];exact hu.trans_lt hsm)
  have heq := high_d_asym hp hp' hb hs hg
  refine ⟨(high_smooth hp hp' hb (.inr hs.ne')).differentiableAt (by simp),?_,?_⟩
  · rw [show dx (high p) (x,s) = dx (asym p) (x,s) by rw [dx,heq];rfl,
      asym_dx hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_zero,abs_of_nonneg (sq_nonneg (exp (-s))),max_eq_left (sq_nonneg (exp (-s)))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [show ds (high p) (x,s) = ds (asym p) (x,s) by rw [ds,heq];rfl,
      asym_ds hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    exact (mul_le_mul hd.le (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) hc.le).trans (by ring_nf;exact le_rfl)

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RefEnergy.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

lemma preDisk_bound (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    preDisk p T ⊆ ann (max 1 ((T+4)/ratio p)) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  intro w hw
  refine ⟨hw.1, le_max_of_le_right ((le_div_iff₀ ha).mpr ?_)⟩
  linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]

lemma ref_int (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ (refC p) z‖ ^ 2) (closedBall 0 T) := by
  apply IntegrableOn.mono_set _ (closedBall_subset_ball (show T < T+1 by linarith))
  apply IntegrableOn.congr_set_ae _ (preDisk_image hp _).symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  apply Integrable.congr ((ann_int (le_max_left 1 _)).mono_set (preDisk_bound hp hp' (T+1)))
  filter_upwards [ae_restrict_mem (preDisk_meas p (T+1))] with w hw
  exact (jouk_energy hp hw.1).symm

lemma ref_energy_eq (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = energyBall (refC p) R := by
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,_root_.dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  have hi : jouk p '' preDisk p R =ᵐ[volume] closedBall 0 R := by
    refine (preDisk_image hp _).trans ?_
    filter_upwards [hs] with z hz
    simp [Metric.mem_ball, Metric.mem_closedBall, lt_iff_le_and_ne,hz]
  rw [ref_energy hp, energyBall, setIntegral_congr_set hi.symm,
    integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact (setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)).symm

lemma local_energy_eq (hf : LocallyLipschitz f) (T : ℝ) :
    pairing (planeOf f) (planeOf f) T = energyBall f T := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local (heq.mono (closedBall_subset_closedBall (show T ≤ T+1 by linarith))) hv]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  simp only [he.gradient_eq]
end Split509

end
end
/-! ### Upstream module `Proof509/FluxSlit.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

def logN (z : ℂ) := log ‖z‖
def focal (p : ℝ) (u : ℂ) := (‖1-((-2:ℝ):ℂ)*u‖ + ‖1-(p:ℂ)*u‖) / (p+2)
def far (p : ℝ) (u : ℂ) := log (focal p u + √(focal p u ^ 2 - ‖u‖^2))

lemma focal_pos (hp : -2 < p) : 0 < focal p 0 := by
  simp only [focal, mul_zero, sub_zero, norm_one]
  exact div_pos (by norm_num) (by linarith)

lemma far_smooth (hp : -2 < p) : ContDiffAt ℝ 1 (far p) 0 := by
  have hc : ContDiffAt ℝ 1 (focal p) 0 := by
    unfold focal
    apply ContDiffAt.div_const
    apply ContDiffAt.add <;> apply ContDiffAt.norm ℂ <;> first | fun_prop | simp
  have hd : 0 < focal p 0 ^ 2 - ‖(0:ℂ)‖^2 := by
    simpa using pow_pos (focal_pos hp) 2
  exact (hc.add (((hc.pow 2).sub (contDiffAt_id.norm_sq ℝ)).sqrt hd.ne')).log
    (add_pos (focal_pos hp) (Real.sqrt_pos.mpr hd)).ne'

lemma ref_repr (hp : -2 < p) (hz : z ≠ 0) (hf : 0 < focal p z⁻¹) :
    refC p z = log ‖z‖ + far p z⁻¹ := by
  have h0 := norm_pos_iff.mpr hz
  have he (a : ℝ) : ‖z - a‖ = ‖z‖ * ‖1 - (a:ℂ)*z⁻¹‖ := by
    rw [← norm_mul, mul_sub, mul_one, mul_comm z ((a:ℂ)*z⁻¹), mul_assoc,
      inv_mul_cancel₀ hz, mul_one]
  have hu : U p z.re z.im = refC p z := by
    rw [U_is_slit hp, to_plane];rfl
  have hs : (‖z‖ * focal p z⁻¹)^2 - 1 = ‖z‖ ^2 * (focal p z⁻¹^2 - ‖z⁻¹‖^2) := by
    rw [norm_inv, mul_pow, mul_sub, inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [← hu, U, to_plane, he, he, ← mul_add, mul_div_assoc, arcosh]
  change log (‖z‖ * focal p z⁻¹ + √((‖z‖ * focal p z⁻¹)^2 - 1)) = _
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le, ← mul_add,
    Real.log_mul h0.ne' (by positivity)]
  rfl

lemma ref_decay (hp : -2 < p) : ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ,
    DifferentiableAt ℝ (refC p) z ∧ |refC p z - logN z| ≤ C ∧
    ‖fderiv ℝ (refC p) z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C := by
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have hc : Continuous (focal p) := by unfold focal; fun_prop
  have he : ∀ᶠ z : ℂ in cobounded ℂ, refC p z = log ‖z‖ + far p z⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
      ht.eventually (hc.continuousAt.eventually (lt_mem_nhds (focal_pos hp)))] with z hz h
    exact ref_repr hp (norm_pos_iff.mp hz) h
  obtain ⟨C,hC,hgrad⟩ := grad_inverse_decay (far_smooth hp) he
  let D := |far p 0| + 1
  have hD : |far p 0| < D := lt_add_one _
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,hgrad, ht.eventually ((far_smooth hp).continuousAt.abs.eventually
    (gt_mem_nhds hD)), (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
    (eventually_gt_atTop D)] with z he hg hD' hz
  have hm : |refC p z - logN z| ≤ D := by rw [he, logN, add_sub_cancel_left]; exact hD'.le
  have hpz : refC p z ≠ 0 := by
    change D < logN z at hz
    linarith [(abs_le.mp hm).1]
  exact ⟨(((slit_off.harmonic _ hpz).1.differentiableAt (by norm_num)).comp z
    (show DifferentiableAt ℝ (scaleOut p) z by unfold scaleOut; fun_prop)),
    hm.trans (le_max_right _ _),hg.trans (le_max_left _ _)⟩

lemma ref_two : refC 2 = slitGreen := by
  ext z
  norm_num [refC, scaleOut, midpoint, ratio]

variable {f : ℂ → ℝ} {e : ℂ} {C : ℝ}

lemma dir_bound (h : ‖fderiv ℝ f z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C) (he : ‖e‖ ≤ 1) :
    |ed e f z - ed e logN z| * ‖z‖^2 ≤ C := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f z - fderiv ℝ logN z).le_opNorm e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)

lemma dir_log (hz : 0 < ‖z‖) (e : ℂ) :
    ed e logN z * ‖z‖^2 = z.re * e.re + z.im * e.im := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient, real_inner_smul_left]
  simp
  field_simp

lemma dir_log_bd (hz : 0 < ‖z‖) (he : ‖e‖ ≤ 1) : |ed e logN z| * ‖z‖ ≤ 1 := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient]
  refine (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)) hz.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

def pr : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

@[simp] lemma pr_apply (z : ℂ) : pr z = (z.re:ℂ) := rfl
lemma pr_norm (z : ℂ) : ‖pr z‖ = |z.re| := by rw [pr_apply,Complex.norm_real,Real.norm_eq_abs]

lemma pr_log (h : 1 ≤ |z.re|) (he : ‖e‖ ≤ 1) :
    |ed (pr e) logN (pr z) - ed e logN z| * ‖z‖^2 ≤ z.im^2 + |z.im| := by
  have hz : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (h.trans (Complex.abs_re_le_norm _))
  have hz' : 0 < ‖pr z‖ := by rw [pr_norm]; linarith
  have hu := dir_log hz' (pr e)
  have he' := dir_log_bd hz' (e:=pr e) (by rw [pr_norm]; exact (Complex.abs_re_le_norm _).trans he)
  have hh := (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ ‖pr z‖ by rwa [pr_norm])).trans he'
  have heq : ‖z‖^2 = ‖pr z‖^2 + z.im ^2 := by rw [pr_norm, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← abs_of_nonneg (sq_nonneg ‖z‖), ← abs_mul, sub_mul, dir_log hz, heq, mul_add, hu]
  simp only [pr_apply,Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg z.im)]
    exact mul_le_of_le_one_left (sq_nonneg _) hh
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans he)

end Flux
end Split509

end
end
/-! ### Upstream module `Proof509/FluxAxis.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma off_seam (hb : Balanced q r) {u : ℝ → ℝ} (hu : Continuous u) :
    ∀ᵐ z : ℂ, 0 < green q r z → green q r z ≠ u z.re := by
  let H := fun x => exp ((q.natDegree:ℝ)*u x + log (r^q.natDegree))
  have hm : ∀ᵐ w : ℝ × ℝ, sample q w.1 w.2 ≠ H w.1 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · have hs : Continuous (fun w : ℝ × ℝ => sample q w.1 w.2) :=
        (q.continuous.comp (by unfold xy; fun_prop)).norm
      have hH : Continuous H := by unfold H; fun_prop
      exact (measurableSet_eq_fun hs.measurable (hH.comp continuous_fst).measurable).compl
    · filter_upwards with x
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hb.degree x (H x)).measure_zero volume
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hm] with z hz
  intro hg he
  simp only [Complex.measurableEquivRealProd_apply, sample, to_plane, H, ← he] at hz
  have hn : (q.natDegree:ℝ) ≠ 0 := by exact_mod_cast hb.degree
  have ht : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge (fun h => hg.ne' (green_zero h))
  apply hz
  rw [green, max_eq_right ht.le, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_add_cancel,
    exp_log ((pow_pos hb.radius _).trans ht)]

lemma lower_geometry {C g : ℝ} (hC : 0 < C) (hR : 2*C+1 ≤ ‖z‖) (h1 : 3 ≤ g)
    (h2 : |g - logN z| * ‖z‖^2 ≤ C) (h3 : g < b z.re) :
    3 < |z.re| ∧ ‖z‖ ≤ 2*|z.re| ∧ z.im^2 ≤ 2*C ∧ |z.im| ≤ C+1 ∧
    |g-b z.re| * ‖z‖^2 ≤ C := by
  have hz : 1 ≤ ‖z‖ := by linarith
  have hx := b_small (show 0 < b z.re by linarith)
  have hx' : 3 < |z.re| := by linarith [Real.add_one_le_exp (b z.re)]
  have hp := (exp_pos (b z.re)).trans_le hx
  have hl := (le_log_iff_exp_le hp).mpr hx
  have hr := Complex.abs_re_le_norm z
  have hk := log_le_log hp hr
  have ha : (log ‖z‖ - g) * ‖z‖^2 ≤ C := by
    rw [show log ‖z‖ - g = -(g - logN z) by unfold logN; ring]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)).trans h2
  have he : (‖z‖-|z.re|)*‖z‖ ≤ C := by
    have ht := (le_div_iff₀ (zero_lt_one.trans_le hz)).mp
      (log_tangent hp (zero_lt_one.trans_le hz))
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg z),
      mul_le_mul_of_nonneg_right (h3.le.trans hl) (sq_nonneg ‖z‖)]
  have hi : z.im^2 ≤ 2*C := by
    have hs : ‖z‖^2 = |z.re|^2 + z.im^2 := by rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (‖z‖-|z.re|)]
  refine ⟨hx', ?_, hi, ?_, ?_⟩
  · linarith [le_mul_of_one_le_right (sub_nonneg.mpr hr) hz]
  · nlinarith [sq_nonneg (|z.im|-1), sq_abs z.im]
  · rw [abs_of_neg (sub_neg.mpr h3)]
    exact (mul_le_mul_of_nonneg_right (by linarith : -(g-b z.re) ≤ log ‖z‖ - g)
      (sq_nonneg _)).trans ha

def axis (p : ℝ) : ℂ → ℝ := refC p ∘ pr

lemma b_axis (z : ℂ) : b z.re = axis 2 z := by
  rw [axis, Function.comp_apply, ref_two, b, G, xy_zero, pr_apply]

lemma u_axis (hp : -2 < p) (z : ℂ) : U p z.re 0 = axis p z := by
  rw [U_is_slit hp, xy_zero]; rfl

lemma axis_decay {C D : ℝ} (h : 3 < |z.re|) (hR : ‖z‖ ≤ 2*|z.re|)
    (hi : z.im^2 ≤ 2*C) (hi' : |z.im| ≤ C+1)
    (hd : DifferentiableAt ℝ (refC p) (pr z))
    (hf : ‖fderiv ℝ (refC p) (pr z) - fderiv ℝ logN (pr z)‖ * ‖pr z‖^2 ≤ D)
    {e : ℂ} (he : ‖e‖ ≤ 1) :
    |ed e (axis p) z - ed e logN z| * ‖z‖^2 ≤ 4*D + 3*C + 1 := by
  have hh := pr_log (by linarith : 1 ≤ |z.re|) he
  have hp : ‖pr e‖ ≤ 1 := by rw [pr_norm]; exact (Complex.abs_re_le_norm e).trans he
  have ha : ed e (axis p) z = ed (pr e) (refC p) (pr z) := by
    rw [ed, axis, fderiv_comp _ hd pr.differentiableAt,pr.hasFDerivAt.fderiv]; rfl
  have ht := dir_bound hf hp
  have hsq : ‖z‖^2 ≤ 4*‖pr z‖^2 := by
    rw [pr_norm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hR 2]
  rw [ha]
  have hu := abs_sub_le (ed (pr e) (refC p) (pr z)) (ed (pr e) logN (pr z)) (ed e logN z)
  have hv := mul_le_mul_of_nonneg_left hsq (abs_nonneg (ed (pr e) (refC p) (pr z) - ed (pr e) logN (pr z)))
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖z‖)]

end Flux
end Split509

end
end
/-! ### Upstream module `Proof509/GraphContinuity.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

/-- The nonnegative half-plane reflected back into itself. -/
def foldY (u : Pt) : Pt := (u.1,|u.2|)

lemma foldY_cont : Continuous foldY := continuous_fst.prodMk continuous_snd.abs

lemma smooth_fold (hp : -2 < p) (hp' : p < 2) (hs : 0 ≤ s)
    (hx : x ≠ p) (he : |x| ≠ 2) (hn : 0 < s → s ≠ b x) :
    ∃ B : Test, ContDiffAt ℝ ∞ B (x,s) ∧
      ∀ᶠ u in 𝓝 ((x,s) : Pt), Chart.branch p (foldY u) = B := by
  rcases lt_or_gt_of_ne he with hi|ho
  · have hb := Chart.b_inner hi
    refine ⟨Chart.high p,(Chart.high_smooth hp hp' (show b x ≤ s by rwa [hb])
      (.inl hx)).of_le (by simp),?_⟩
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds hi)] with u hu
    exact if_pos (show b u.1 ≤ |u.2| by rw [Chart.b_inner hu];exact abs_nonneg _)
  have heq : s ≠ b x := fun h => hn (h.symm ▸ Chart.b_pos ho) h
  have hc : Continuous (fun u : Pt => b u.1) := b_continuous.comp continuous_fst
  rcases heq.lt_or_gt with hl|hu
  · refine ⟨Chart.low p,Chart.low_smooth hp hp' ho.le s,?_⟩
    have hh : |s| < b x := by rwa [abs_of_nonneg hs]
    filter_upwards [continuousAt_snd.abs.eventually_lt hc.continuousAt hh] with u hu
    exact if_neg hu.not_ge
  refine ⟨Chart.high p,(Chart.high_smooth hp hp' hu.le (.inl hx)).of_le (by simp),?_⟩
  have hh : b x < |s| := by rwa [abs_of_nonneg hs]
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_snd.abs hh] with u hv
  exact if_pos hv.le

lemma cut_cont_at (hp : -2 < p) (hp' : p < 2) (hs : 0 ≤ s)
    (hx : x ≠ p) (he : |x| ≠ 2) (hn : 0 < s → s ≠ b x) (hc : Continuous χ) :
    ContinuousAt (cutA χ p) (x,s) ∧ ContinuousAt (cutM χ p) (x,s) ∧
      (0 < s → ContinuousAt (cutL χ p) (x,s)) := by
  obtain ⟨B,hB,hb⟩ := smooth_fold hp hp' hs hx he hn
  have hf : ContinuousAt (fderiv ℝ B) (foldY (x,s)) := by
    simpa [foldY,abs_of_nonneg hs] using hB.continuousAt_fderiv (by simp)
  have hD : ContinuousAt (fun u => fderiv ℝ (Chart.branch p (foldY u)) (foldY u)) (x,s) := by
    refine (hf.comp foldY_cont.continuousAt).congr ?_
    filter_upwards [hb] with u hu
    simp [hu]
  have hX := hD.clm_apply (continuousAt_const (y := ((1,0) : Pt)))
  have hY := hD.clm_apply (continuousAt_const (y := ((0,1) : Pt)))
  have ht := (hc.comp foldY_cont).continuousAt (x := (x,s))
  refine ⟨ht.mul (hX.pow 2),ht.mul (hY.pow 2),fun ht' => ?_⟩
  refine (ht.mul (((continuousAt_const (y := (2:ℝ))).mul hX).mul hY)).congr ?_
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds ht')] with u hu
  simp only [Function.comp_apply,cutL,oddExt,if_neg hu.ne',if_neg hu.not_gt,
    one_mul,Pi.mul_apply,Chart.L,dx,ds,foldY]

lemma off_axis_singular (p : ℝ) : ∀ᵐ z : ℂ, z.re ≠ p ∧ |z.re| ≠ 2 := by
  have hh (t : ℝ) : ∀ᵐ z : ℂ, z.re ≠ t := by
    rw [ae_iff]
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet)
    change volume _ = ((volume:Measure ℝ).prod volume) _ at h
    rw [Measure.prod_prod,measure_singleton,zero_mul] at h
    simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
      mem_prod,mem_univ,and_true,mem_singleton_iff] using h
  filter_upwards [hh p,hh 2,hh (-2)] with z hz h₁ h₂
  exact ⟨hz,by rcases abs_choice z.re with h|h <;> rw [h] <;> grind⟩

lemma off_slit_seam : ∀ᵐ z : ℂ, 0 < slitGreen z → slitGreen z ≠ b z.re := by
  filter_upwards [im_ne_zero] with z hz
  intro _ he
  have h : G z.re z.im = G z.re 0 := by simpa [G,b,to_plane] using he
  have hh := height_of_G z.re z.im
  rw [h,height_of_G,abs_zero] at hh
  exact hz (abs_eq_zero.mp hh.symm)

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f l : Test}

lemma Kernel.support_smear {k : Test} {δ X : ℝ} (hk : Kernel k δ)
    (hX : ∀ u ∈ tsupport f, ‖u‖ ≤ X) {u : Pt} (hu : X+δ < ‖u‖) : smear k f u = 0 := by
  rw [smear_shift]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with v
  by_cases hv : δ ≤ ‖v‖
  · simp [hk.support _ hv]
  by_cases hf : f (u-v) = 0
  · simp [hf]
  have ht := norm_sub_norm_le u v
  linarith [hX (u-v) (subset_tsupport _ hf)]

lemma Energy.smear_graph_range (hh : Energy h) (hf : HasCompactSupport f)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ T : ℝ, ∀ n z, z ∉ closedBall (0:ℂ) T → atGraph h (smear (k n) f) z = 0 := by
  obtain ⟨X,hX⟩ := hf.isCompact.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hd.bddAbove_range
  obtain ⟨Y,hY⟩ := hh.growth.large (X+D)
  refine ⟨X+D+Y,fun n z hz => (hK n).support_smear hX ?_⟩
  have hb : δ n ≤ D := hD (mem_range_self n)
  by_contra! hu
  have hl := hu.trans (add_le_add_right hb X)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hl
  have ht : planeOf h z.re z.im ≤ X+D := by
    rw [planeOf,to_plane]
    exact (le_abs_self _).trans hl.2
  exact hz (mem_closedBall.mpr (by rw [_root_.dist_zero_right]; exact
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hl.1 (hY _ _ ht))))

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/GraphDominated.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f : Test} {C : ℝ}

lemma Energy.smear_graph_dominated (hh : Energy h) (hf : HasCompactSupport f)
    (hi : Integrable f) (hB : ∀u, ‖f u‖ ≤ C)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0))
    {w : ℂ → ℝ} (hw : ∀ T, IntegrableOn w (closedBall 0 T)) :
    ∃ B : ℂ → ℝ, Integrable B ∧ ∀ n z, ‖atGraph h (smear (k n) f) z * w z‖ ≤ B z := by
  obtain ⟨T,hT⟩ := hh.smear_graph_range hf hK hd
  refine ⟨(closedBall 0 T).indicator (fun z => C * ‖w z‖),
    IntegrableOn.integrable_indicator ((hw T).norm.const_mul C) measurableSet_closedBall,?_⟩
  intro n z
  by_cases hz : z ∈ closedBall (0:ℂ) T
  · rw [indicator_of_mem hz,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hK n).bound hi C hB _) (norm_nonneg _)
  rw [indicator_of_notMem hz,hT n z hz,zero_mul,norm_zero]

lemma Energy.smear_graph_lim (hh : Energy h) (hp : -2 < p) (hp' : p < 2)
    (hoff : ∀ᵐ z : ℂ, 0 < h z → h z ≠ b z.re)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, pull h (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) atTop
      (𝓝 (∫ z, atGraph h χ z * pull h (Chart.A p) (Chart.L p) (Chart.M p) z)) := by
  have t := cutRaw hp hp' hc hk hp0
  obtain ⟨C,_,hb⟩ := cutBound hp hp' hc hk hp0
  obtain ⟨U,hU,bU⟩ := hh.smear_graph_dominated t.ka t.ia (fun u => (hb u).1)
    hK hd (w := 1) (fun _ => integrableOn_const measure_closedBall_lt_top.ne)
  obtain ⟨V,hV,bV⟩ := hh.smear_graph_dominated t.kl t.il (fun u => (hb u).2.1)
    hK hd hh.ed_on
  obtain ⟨W,hW,bW⟩ := hh.smear_graph_dominated t.km t.im (fun u => (hb u).2.2)
    hK hd hh.energy
  refine tendsto_integral_of_dominated_convergence (U+V+W) ?_ ((hU.add hV).add hW) ?_ ?_
  · intro n
    let j := hK n
    exact (hh.pull_int
      (smear_smooth j.smooth j.compact t.ia.locallyIntegrable).continuous (smear_compact j.compact t.ka)
      (smear_smooth j.smooth j.compact t.il.locallyIntegrable).continuous (smear_compact j.compact t.kl)
      (smear_smooth j.smooth j.compact t.im.locallyIntegrable).continuous
        (smear_compact j.compact t.km)).aestronglyMeasurable
  · intro n
    filter_upwards with z
    simp only [pull,Pi.add_apply,Pi.mul_apply]
    have ha := bU n z
    simp only [Pi.one_apply,mul_one] at ha
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ha (bV n z))) (bW n z))
  filter_upwards [off_axis_singular p,hoff] with z hx hz
  obtain ⟨hA,hM,hL⟩ := cut_cont_at hp hp' (hh.nonneg z) hx.1 hx.2 hz hc.continuous
  have a := smear_lim t.ia hK hd hA
  have d := (smear_lim t.im hK hd hM).mul_const (‖∇ h z‖ ^ 2)
  have e : Tendsto (fun n => smear (k n) (cutL χ p) (z.re,h z) * ed 1 h z) atTop
      (𝓝 (χ (z.re,h z) * Chart.L p (z.re,h z) * ed 1 h z)) := by
    rcases (hh.nonneg z).eq_or_lt with he|he
    · simp [hh.ed_zero z he.symm]
    have hh' := (smear_lim t.il hK hd (hL he)).mul_const (ed 1 h z)
    simpa only [cutL,oddExt,if_neg he.ne',if_neg he.not_gt,one_mul,
      abs_of_pos he,Pi.mul_apply] using hh'
  have ha := (a.add e).add d
  simp only [pull,Pi.add_apply,Pi.mul_apply,atGraph,mul_add,←mul_assoc]
  simpa only [cutA,cutM,evenExt,Pi.mul_apply,abs_of_nonneg (hh.nonneg z)] using ha

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/GraphLimit.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f : Test} {C : ℝ}

lemma Energy.smear_graph_pull (hh : Energy h) (hp : -2 < p) (hp' : p < 2)
    (hoff : ∀ᵐ z : ℂ, 0 < h z → h z ≠ b z.re)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) {U : ℂ → ℝ}
    (hU : pull h (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume] U) :
    Tendsto (fun n => ∫ z, pull h (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) atTop
      (𝓝 (∫ z, atGraph h χ z * U z)) := by
  have he : (∫ z, atGraph h χ z * U z) =
      (∫ z, atGraph h χ z * pull h (Chart.A p) (Chart.L p) (Chart.M p) z) := by
    refine integral_congr_ae ?_
    filter_upwards [hU] with z hz
    rw [hz]
  rw [he]
  exact hh.smear_graph_lim hp hp' hoff hc hk hp0 hK hd

theorem graph_limit_of_pull (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (_hs : StarInput (profile q r) p) {χ : Test} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    {k : ℕ → Test} {δ : ℕ → ℝ} (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0))
    (ht : pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (trialC q r p) z‖ ^ 2)
    (hu : pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (refC p) z‖ ^ 2) :
    Tendsto (fun n => (∫ z, pull (green q r) (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) -
      (∫ z, pull slitGreen (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z)) atTop
      (𝓝 ((∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^ 2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^ 2))) :=
  ((green_energy hb).smear_graph_pull hp hp' (Flux.off_seam hb b_continuous)
    hc hk hp0 hK hd ht).sub (slit_energy.smear_graph_pull hp hp' off_slit_seam hc hk hp0 hK hd hu)

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/FluxLower.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma derivative_size {R u v C : ℝ} (hR : 1 ≤ R) (hv : |v| * R ≤ 1) (h : |u-v| * R^2 ≤ C) :
    |u| * R ≤ C + 1 := by
  have h0 := zero_le_one.trans hR
  have hc := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) (abs_nonneg (u-v))
  have hk := abs_sub_le u v 0
  simp only [sub_zero] at hk
  linarith [mul_le_mul_of_nonneg_right hk h0]

lemma deriv_shift {u v w R A B : ℝ} (ha : |u-v| *R^2 ≤ A) (hb : |w-v| *R^2 ≤ B) :
    |u-w| *R^2 ≤ A+B := by
  rw [abs_sub_comm w v] at hb
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le u v w) (sq_nonneg R)]

/-- Bound the derivative error caused by the multiplier g / b. -/
lemma quot_err {R g a b dg da db dt L A B C D E : ℝ}
    (hR : 1 ≤ R) (hb : 1 ≤ b) (ha : |a/b| ≤ A)
    (hg : |g-b| * R^2 ≤ B) (h1 : |dg-L| * R^2 ≤ C) (h2 : |da-L| * R^2 ≤ D)
    (h3 : |db-L| * R^2 ≤ E) (h4 : |L| * R ≤ 1)
    (he : b*dt + (g*a/b)*db = g*da + a*dg) :
    |dt-L| * R^2 ≤ D + (B*(D+1) + A*(C+E) + B*A*(E+1)) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hj : 0 ≤ B := le_trans (by positivity) hg
  have hg' : |(g-b)/b| * R^2 ≤ B := by
    rw [abs_div, abs_of_pos hb']
    exact (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hb) (sq_nonneg _)).trans hg
  have hda := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h2)
  have hdb := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h3)
  have hdg := deriv_shift h1 h3
  have h5 : dt-da = ((g-b)/b) * da + (a/b) * (dg-db) - ((g-b)/b)*(a/b)*db := by
    field_simp at he ⊢
    linear_combination he
  have he' : |dt-da| *R^2 ≤ B*(D+1) + A*(C+E) + B*A*(E+1) := by
    rw [h5]
    refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
    rw [add_mul,add_mul,abs_mul,abs_mul,abs_mul,abs_mul]
    have hda' := mul_le_mul hg' hda (abs_nonneg _) hj
    have hdb' := mul_le_mul (mul_le_mul hg' ha (abs_nonneg _) hj) hdb (abs_nonneg _) (mul_nonneg hj h0)
    have hdg' := mul_le_mul ha hdg (by positivity) h0
    linarith
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le dt da L) (sq_nonneg R)]

lemma left_err {g a b : ℂ → ℝ} (hg : DifferentiableAt ℝ g z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (hb' : b z ≠ 0) (e : ℂ) :
    b z * ed e (g*a/b) z + (g z * a z / b z) * ed e b z =
    g z * ed e a z + a z * ed e g z := by
  have he : b * (g*a/b) =ᶠ[𝓝 z] g*a := by
    filter_upwards [hb.continuousAt.eventually_ne hb'] with w hw
    simp only [Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ hw]
  have h : ed e (b * (g*a/b)) z = ed e (g*a) z := by rw [ed,ed,he.fderiv_eq]
  rw [ed_product e hb (show DifferentiableAt ℝ (g*a/b) z by
    rw [div_eq_mul_inv]; exact (hg.mul ha).mul (hb.inv hb')),ed_product e hg ha] at h
  exact h

lemma tail_norm {P : ℂ → Prop} (h : ∀ᶠ z : ℂ in cobounded ℂ, P z) :
    ∃ B : ℝ, ∀ z : ℂ, B < ‖z‖ → P z := by
  have hb : IsBounded {z : ℂ | P z}ᶜ := by
    rw [isBounded_def, compl_compl]; exact h
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  exact ⟨B, fun z hz => by by_contra ht; exact (hB z ht).not_gt hz⟩

lemma tail_green (hb : Balanced q r) : Tendsto (green q r) (cobounded ℂ) atTop := by
  obtain ⟨C,_,h⟩ := hb.green_decay
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [h, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
      (eventually_ge_atTop (A+C))] with z hz hz' hA
  change A + C ≤ log ‖z‖ at hA
  have hu := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hz' (n:=2))).trans hz
  linarith [(abs_le.mp hu).1]

lemma lower_decay (hb : Balanced q r) (hp : -2 < p) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z < b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,hm⟩ := ref_decay hp
  obtain ⟨N,hN,hn⟩ := ref_decay (show (-2:ℝ) < 2 by norm_num)
  obtain ⟨T,hT⟩ := tail_norm (hm.and hn)
  let A := 1 + (M+N)
  let D := 4*M + 3*B + 1
  let E := 4*N + 3*B + 1
  let K := D + (B*(D+1) + A*(C+E) + B*A*(E+1))
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < E := by unfold E; positivity
  have ha : 0 < A := by unfold A; positivity
  have hK : D ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hd.trans_le hK,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop 3),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*B+1)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2*T))] with z h1 h2 hg hR ht
  intro hl e hle
  obtain ⟨hx,hx',hi,hi',hgb⟩ := lower_geometry hB hR hg h1 hl
  obtain ⟨⟨hf,hf',hf''⟩,⟨hb0,hb0',hb0''⟩⟩ := hT (pr z) (by rw [pr_norm]; linarith)
  have hdy := axis_decay hx hx' hi hi' hf hf'' hle
  have hdb := axis_decay hx hx' hi hi' hb0 hb0'' hle
  have hdc := dir_bound h2 hle
  have hr : 1 ≤ ‖z‖ := by linarith
  have hbl : 1 ≤ axis 2 z := by rw [← b_axis]; linarith
  have hbl' := zero_lt_one.trans_le hbl
  have hq : |axis p z / axis 2 z| ≤ A := by
    have hu : |axis p z - axis 2 z| ≤ M+N :=
      (abs_sub_le (refC p (pr z)) (logN (pr z)) (refC 2 (pr z))).trans
        (add_le_add hf' (by rwa [abs_sub_comm]))
    rw [abs_div, abs_of_pos hbl', div_le_iff₀ hbl']
    unfold A
    rw [add_mul, one_mul]
    have h := abs_sub_le (axis p z) (axis 2 z) 0
    rw [sub_zero, sub_zero, abs_of_pos hbl'] at h
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ M+N) hbl]
  have hev : ∀ᶠ w : ℂ in 𝓝 z, green q r w < b w.re :=
    (green_continuous q hb.radius).continuousAt.eventually_lt
      (b_continuous.comp Complex.continuous_re).continuousAt hl
  by_cases hx2 : z.re < -2
  · have heq : trialC q r p =ᶠ[𝓝 z] (green q r * axis p / axis 2) := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (gt_mem_nhds hx2)] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_pos hw', u_axis hp, b_axis]
      rfl
    have hdg := ((green_off hb.radius).harmonic z (by linarith)).1.differentiableAt (by norm_num)
    have hleft := left_err hdg (hf.comp z pr.differentiableAt) (hb0.comp z pr.differentiableAt) hbl'.ne' e
    rw [b_axis] at hgb
    have heq' : ed e (trialC q r p) z = ed e (green q r * axis p / axis 2) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact quot_err hr hbl hq hgb hdc hdy hdb (dir_log_bd (zero_lt_one.trans_le hr) hle) hleft
  · have hx2' : -2 < z.re := by
      exact lt_of_le_of_ne (not_lt.mp hx2) (by intro h; rw [← h] at hx; norm_num at hx)
    have heq : trialC q r p =ᶠ[𝓝 z] axis p := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds hx2')] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_neg (not_lt.mpr hw'.le), u_axis hp]
    have heq' : ed e (trialC q r p) z = ed e (axis p) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact hdy.trans hK

end Flux
end Split509

end
end
/-! ### Upstream module `Proof509/FluxUpper.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma high_scalar {C M D R u v x y a t : ℝ} (hR : 1 ≤ R) (hD : 0 < D) (hM : 0 < M)
    (hu : |u-v| * R^2 ≤ C) (hv : |v| * R ≤ 1) (hx : |x| ≤ M * t^2)
    (hy : |y-1| ≤ M * t) (ha : |a| ≤ 1) (ht : 0 < t) (ht' : t * R ≤ D) :
    |x*a+y*u-v| * R^2 ≤ M * D^2 + M * D * (C+1) + C := by
  have hr := zero_le_one.trans hR
  have h1 := (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg x) ha).trans hx)
    (sq_nonneg R))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le hr) ht' 2) hM.le
  have h3 := mul_le_mul_of_nonneg_right hy hr
  have h4 := mul_le_mul_of_nonneg_left ht' hM.le
  have h5 := mul_le_mul (show |y-1| * R ≤ M*D by linarith) (derivative_size hR hv hu)
    (mul_nonneg (abs_nonneg _) hr) (mul_nonneg hM.le hD.le)
  rw [show x*a+y*u-v = x*a+(y-1)*u+(u-v) by ring]
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
  rw [abs_mul, abs_mul]
  linarith

lemma upper_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, b z.re < green q r z →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,T,hm⟩ := Chart.high_tail hp hp'
  refine ⟨M * exp B ^ 2 + M * exp B * (C+1) + C, by positivity,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop T),
    (tail_green hb).eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z h1 h2 hg hg' hR
  intro hl e hle
  obtain ⟨hd,hx,hs⟩ := hm hg hl.le
  have hev : ∀ᶠ w : ℂ in 𝓝 z, b w.re < green q r w :=
    (b_continuous.comp Complex.continuous_re).continuousAt.eventually_lt
      (green_continuous q hb.radius).continuousAt hl
  have heq : trialC q r p =ᶠ[𝓝 z] atGraph (green q r) (Chart.high p) := by
    filter_upwards [hev] with w hw
    exact Chart.F_high hp hp' hw.le
  have hdir : ed e (trialC q r p) z = ed e (atGraph (green q r) (Chart.high p)) z :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
  have hdg := ((green_off hb.radius).harmonic z hg'.ne').1.differentiableAt (by norm_num)
  rw [hdir, ed_graph_diff e hd hdg]
  have hpos := zero_lt_one.trans_le hR
  refine high_scalar hR (exp_pos _) hM (dir_bound h2 hle) (dir_log_bd hpos hle) hx hs
    ((Complex.abs_re_le_norm _).trans hle) (exp_pos _) ?_
  have h := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR (n:=2))).trans h1
  have hl' : -green q r z + log ‖z‖ ≤ B := by linarith [(abs_le.mp h).1]
  simpa only [exp_add,exp_log hpos] using exp_le_exp.mpr hl'

lemma trial_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨K,hK,hk⟩ := upper_decay hb hp hp'
  obtain ⟨L,_,hl⟩ := lower_decay hb hp
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hk,hl] with z h1 h2
  intro hz e he
  rcases hz.lt_or_gt with h|h
  · exact (h2 h e he).trans (le_max_right _ _)
  · exact (h1 h e he).trans (le_max_left _ _)

lemma square_scalar {C D R u v a : ℝ} (hR : 1 ≤ R) (ha : |a| * R ≤ 1)
    (hu : |u-a| * R^2 ≤ C) (hv : |v-a| * R^2 ≤ D) :
    |u^2-v^2| * R^3 ≤ (C+D) * (C+D+2) := by
  have hr := zero_le_one.trans hR
  have hh : |u+v| * R ≤ C+D+2 := by
    linarith [mul_le_mul_of_nonneg_right (abs_add_le u v) hr, derivative_size hR ha hu,
      derivative_size hR ha hv]
  have hd := deriv_shift hu hv
  have h := mul_le_mul hd hh (by positivity) (le_trans (by positivity) hd)
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul]
  linarith

theorem energy_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    |‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2| * ‖z‖ ^ 3 ≤ C := by
  obtain ⟨K,hK,hk⟩ := trial_decay hb hp hp'
  obtain ⟨L,hL,hl⟩ := ref_decay hp
  refine ⟨2 * ((K+L) * (K+L+2)), by positivity,?_⟩
  filter_upwards [hk,hl,tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop 1)] with z h1 h2 hR
  intro hz
  have h (e : ℂ) (he : ‖e‖ ≤ 1) :=
    square_scalar hR (dir_log_bd (zero_lt_one.trans_le hR) he) (h1 hz e he)
      (dir_bound h2.2.2 he)
  rw [norm_ed, norm_ed, add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans (by
    rw [add_mul,two_mul]; exact add_le_add (h 1 (by simp)) (h Complex.I (by simp)))

lemma integrable_inf {C R a : ℝ} (hR : 1 ≤ R) (ha : |a| * R^3 ≤ C) :
    |a| ≤ 8*C * (1+R^2)^(-(3:ℝ)/2) := by
  have hr := zero_lt_one.trans_le hR
  have hh : (1+R^2)^((3:ℝ)/2) ≤ (2*R)^3 := by
    refine le_trans (rpow_le_rpow (by positivity) (show 1+R^2 ≤ (2*R)^2 by nlinarith)
      (by norm_num : (0:ℝ) ≤ 3/2)) ?_
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*(3/2) = 3 by norm_num,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by linarith)

end Flux
open Flux
variable {q : ℂ[X]} {r p : ℝ}

/-- At infinity the O(1/r) common radial derivative cancels, leaving an
absolutely integrable O(1/r³) difference of squared gradient norms. -/
theorem Balanced.energy_diff_int (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    Integrable (fun z : ℂ => ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2) := by
  obtain ⟨C,_,h⟩ := energy_decay hb hp hp'
  obtain ⟨T,hT⟩ := tail_norm (h.and (((tail_green hb).eventually (eventually_gt_atTop 0)).and
    (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1))))
  have hloc := (local_grad_sq_integrable (hb.trial_local hp hp' hs) T).sub (ref_int hp hp' T)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0:ℂ) T)]
  refine IntegrableOn.union hloc ?_
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-(3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex];norm_num)
  refine ((hi.const_mul (8*C)).integrableOn (s:=(closedBall (0:ℂ) T)ᶜ)).mono' ?_ ?_
  · exact (((meas_grad _).norm.pow_const 2).sub ((meas_grad _).norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
    ae_restrict_of_ae (off_seam hb b_continuous)] with z hz hne
  have ht : T < ‖z‖ := by simpa [mem_closedBall] using hz
  obtain ⟨hv,hg,hR⟩ := hT z ht
  rw [Real.norm_eq_abs]
  exact integrable_inf hR (hv (hne hg))

end Split509

end
end
/-! ### Upstream module `Proof509/FluxLimit.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma re_ne (p : ℝ) : ∀ᵐ z : ℂ, z.re ≠ p := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (((measurableSet_singleton p).prod (MeasurableSet.univ (α:=ℝ))).nullMeasurableSet)
  change volume _ = ((volume:Measure ℝ).prod volume) _ at h
  rw [Measure.prod_prod,measure_singleton,zero_mul] at h
  simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
    mem_prod,mem_univ,and_true,mem_singleton_iff] using h

lemma graph_diff_bound (hb : Balanced q r) {χ : ℕ → Test} (hbχ : ∀ n u, |χ n u| ≤ 1)
    (hl : ∃ C>0, ∀ n x s t, 3 ≤ |x| ∨ 3 ≤ min s t →
      |χ n (x,s)-χ n (x,t)| ≤ C * |s-t|) :
    ∃ B > (0:ℝ), ∀ n z, |atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z| ≤
      B/(1+‖z‖^2) := by
  obtain ⟨C,hC,h⟩ := hl
  obtain ⟨D,hD,hh⟩ := hb.decay
  obtain ⟨T,hT⟩ := tail_norm ((tail_green hb).eventually (eventually_ge_atTop 3))
  let R := max T (exp 3 + 1)
  have hr : 0 < R := (show 0 < exp 3 + 1 by positivity).trans_le (le_max_right _ _)
  let B := max (2*(1+R^2)) (C*D)
  refine ⟨B, (show 0 < C*D by positivity).trans_le (le_max_right _ _),?_⟩
  intro n z
  rcases le_or_gt ‖z‖ R with hz|hz
  · rw [le_div_iff₀ (by positivity)]
    have hu : |atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hbχ n _) (hbχ n _)).trans (by norm_num))
    exact (mul_le_mul hu (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) _)
      (by positivity) (by norm_num)).trans (le_max_left _ _)
  have hg := hT z ((le_max_left _ _).trans_lt hz)
  have hs : 3 ≤ slitGreen z := by
    apply exp_le_exp.mp
    linarith [(le_max_right _ _).trans_lt hz,radial_slit z]
  have hh' := hh z.re z.im
  simp only [profile, G, to_plane] at hh'
  have he : 1 + z.re^2 + z.im^2 = 1 + ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  rw [he] at hh'
  apply (h n z.re _ _ (Or.inr (le_min hg hs))).trans
  refine (mul_le_mul_of_nonneg_left hh' hC.le).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

lemma ref_radial (hp : -2 < p) (hp' : p < 2) :
    Integrable (fun z : ℂ => (1 + ‖z‖^2)⁻¹ * ‖∇ (refC p) z‖ ^ 2) := by
  obtain ⟨D,hD,h⟩ := ref_decay hp
  obtain ⟨T,hT⟩ := tail_norm (h.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)))
  have hc : Continuous (fun z : ℂ => (1 + ‖z‖^2)⁻¹) := by fun_prop (disch := intro; positivity)
  have hloc := IntegrableOn.continuousOn_mul hc.continuousOn (ref_int hp hp' T)
    (isCompact_closedBall _ _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0:ℂ) T)]
  refine IntegrableOn.union hloc ?_
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-(3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex];norm_num)
  refine ((hi.const_mul (8*(2*(D+1)^2))).integrableOn (s:=(closedBall (0:ℂ) T)ᶜ)).mono'
    (hc.measurable.mul ((meas_grad _).norm.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
  obtain ⟨⟨_,_,hd⟩,hR⟩ := hT z (by simpa [mem_closedBall] using hz)
  rw [Real.norm_eq_abs]
  refine integrable_inf hR ?_
  have h1 (e : ℂ) (he : ‖e‖ ≤ 1) : ed e (refC p) z ^ 2 * ‖z‖^2 ≤ (D+1)^2 := by
    have hu := derivative_size hR (dir_log_bd (zero_lt_one.trans_le hR) he) (dir_bound hd he)
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) hu 2
  have he : ‖∇ (refC p) z‖ ^ 2 * ‖z‖^2 ≤ 2*(D+1)^2 := by
    rw [norm_ed, add_mul, two_mul]
    exact add_le_add (h1 1 (by simp)) (h1 Complex.I (by simp))
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+‖z‖^2)⁻¹ * ‖∇ (refC p) z‖^2),mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  have hu := mul_le_mul he (by nlinarith : ‖z‖ ≤ 1+‖z‖^2) (norm_nonneg _) (by positivity)
  linarith

end Flux
namespace Weak
open scoped ContDiff
open Flux
variable {q : ℂ[X]} {r p : ℝ}

/-- The two individual energies diverge at infinity. Take the limit after
subtraction, controlling the mismatch of the graph cutoffs by quadratic
decay, with no derivative restriction at the singular point. -/
theorem physical_limit (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {χ : ℕ → Test}
    (hc : ∀ n, ContDiff ℝ ∞ (χ n)) (hk : ∀ n, HasCompactSupport (χ n))
    (hbχ : ∀ n u, |χ n u| ≤ 1) (hl : ∃ C>0, ∀ n x s t, 3 ≤ |x| ∨ 3 ≤ min s t →
      |χ n (x,s)-χ n (x,t)| ≤ C * |s-t|)
    (ht : ∀ u, u ≠ (p,0) → Tendsto (fun n => χ n u) atTop (𝓝 1)) :
    Tendsto (fun n => (∫ z, atGraph (green q r) (χ n) z * ‖∇ (trialC q r p) z‖ ^2) -
      (∫ z, atGraph slitGreen (χ n) z * ‖∇ (refC p) z‖ ^2)) atTop
      (𝓝 (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2)) := by
  obtain ⟨B,hB,he⟩ := graph_diff_bound hb hbχ hl
  let T := fun z : ℂ => ‖∇ (trialC q r p) z‖ ^2
  let U := fun z : ℂ => ‖∇ (refC p) z‖ ^2
  let f := fun n z => atGraph (green q r) (χ n) z * T z
  let g := fun n z => atGraph slitGreen (χ n) z * U z
  have hf (n : ℕ) : Integrable (f n) :=
    (green_energy hb).weighted_int (hc n).continuous (hk n)
      (local_grad_sq_integrable (hb.trial_local hp hp' hs))
  have hg (n : ℕ) : Integrable (g n) :=
    slit_energy.weighted_int (hc n).continuous (hk n) (ref_int hp hp')
  have hd : Integrable (T-U) := hb.energy_diff_int hp hp' hs
  have hlim : Tendsto (fun n => ∫ z, (f n - g n) z) atTop (𝓝 (∫ z, (T-U) z)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((hf n).sub (hg n)).aestronglyMeasurable)
      (hd.norm.add ((ref_radial hp hp').const_mul B)) ?_ ?_
    · intro n
      filter_upwards with z
      have hu : 0 ≤ U z := sq_nonneg _
      have h₁ : |atGraph (green q r) (χ n) z| ≤ 1 := hbχ _ _
      have h₂ := he n z
      change ‖atGraph (green q r) (χ n) z * T z - atGraph slitGreen (χ n) z * U z‖ ≤
        ‖T z-U z‖ + B * ((1+‖z‖^2)⁻¹ * U z)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show atGraph (green q r) (χ n) z * T z - atGraph slitGreen (χ n) z * U z =
          atGraph (green q r) (χ n) z * (T z-U z) +
          (atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z) * U z by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hu, ← mul_assoc B, ← div_eq_mul_inv]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h₁)
        (mul_le_mul_of_nonneg_right h₂ hu)
    filter_upwards [re_ne p] with z hz
    have hu (w : ℝ) : (z.re,w) ≠ (p,0) := fun h => hz (congrArg Prod.fst h)
    have h := ((ht _ (hu (green q r z))).mul_const (T z)).sub
        ((ht _ (hu (slitGreen z))).mul_const (U z))
    rw [one_mul,one_mul] at h
    exact h
  refine hlim.congr' ?_
  filter_upwards with n
  exact integral_sub (hf n) (hg n)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/FluxPull.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma local_diff_ae {f : ℂ → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ z : ℂ, DifferentiableAt ℝ f z := by
  have h (n : ℕ) : ∀ᵐ z : ℂ, ‖z‖ < n → DifferentiableAt ℝ f z := by
    obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:ℂ) n)
    obtain ⟨v,hv,heq⟩ := hL.extend_real
    filter_upwards [hv.ae_differentiableAt (μ := volume)] with z hz
    intro ht
    apply hz.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ht)] with w hw
    exact heq (by rw [Metric.mem_closedBall,_root_.dist_zero_right];exact hw.le)
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact hz n hn

lemma pull_point {h v : ℂ → ℝ} (hh : DifferentiableAt ℝ h z)
    (hf : DifferentiableAt ℝ (Chart.branch p (z.re,h z)) (z.re,h z))
    (he : v =ᶠ[𝓝 z] atGraph h (Chart.branch p (z.re,h z))) :
    pull h (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ v z‖ ^2 := by
  rw [he.gradient_eq, norm_ed, ed_graph_diff 1 hf hh, ed_graph_diff Complex.I hf hh,
    Complex.one_re,Complex.I_re]
  simp only [pull,Pi.add_apply,Pi.mul_apply,atGraph,Chart.A,Chart.L,Chart.M,norm_ed]
  ring

lemma slit_point (hp : -2 < p) (hp' : p < 2) (hz : z.im ≠ 0) :
    pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ (refC p) z‖ ^2 := by
  have he (w : ℂ) : b w.re ≤ slitGreen w := by
    have hu : b w.re ≤ G w.re w.im := vertical_mono (by simp) _
    rwa [G,to_plane] at hu
  have hh : z ∉ slit := fun h => hz h.1
  apply pull_point ((slit_harmonic hh).1.differentiableAt (by simp))
  · simp only [Chart.branch,if_pos (he z)]
    exact (Chart.high_smooth hp hp' (he z) (.inr (mt (slit_zero z).mp hh))).differentiableAt (by simp)
  · simp only [Chart.branch,if_pos (he z)]
    filter_upwards with w
    have ht := transplant_slit p w.re w.im
    rw [G,to_plane,U_is_slit hp,to_plane,Chart.F_high hp hp' (he w)] at ht
    exact ht.symm

lemma trial_point (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hd : DifferentiableAt ℝ (green q r) z) (hx : z.re ≠ p) (hx' : |z.re| ≠ 2)
    (hseam : 0 < green q r z → green q r z ≠ b z.re) :
    pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ (trialC q r p) z‖ ^2 := by
  have hn := (green_energy hb).nonneg
  have hb0 {x : ℝ} (h : |x| ≤ 2) : b x = 0 := (slit_zero _).mpr (by simp [slit,h])
  have hg := green_continuous q hb.radius
  have ha := b_continuous.comp Complex.continuous_re
  rcases le_or_gt (b z.re) (green q r z) with he|he
  · have hh : ∀ᶠ w : ℂ in 𝓝 z, b w.re ≤ green q r w := by
      rcases lt_or_eq_of_le he with h|h
      · exact (ha.continuousAt.eventually_lt hg.continuousAt h).mono (fun _ hw => hw.le)
      have hi : |z.re| < 2 := lt_of_not_ge (fun ht =>
        hseam ((Chart.b_pos (ht.lt_of_ne hx'.symm)).trans_eq h) h.symm)
      filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hi)] with w hw
      rw [hb0 hw.le]
      exact hn w
    refine pull_point hd ?_ ?_
    · simp only [Chart.branch,if_pos he]
      exact (Chart.high_smooth hp hp' he (.inl hx)).differentiableAt (by simp)
    · simp only [Chart.branch,if_pos he]
      filter_upwards [hh] with w hw
      exact Chart.F_high hp hp' hw
  · have hh : ∀ᶠ w : ℂ in 𝓝 z, green q r w < b w.re :=
      hg.continuousAt.eventually_lt ha.continuousAt he
    have hs (w : ℂ) (hw : green q r w < b w.re) : 2 ≤ |w.re| := by
      by_contra! h
      rw [hb0 h.le] at hw
      exact (hn w).not_gt hw
    refine pull_point hd ?_ ?_
    · simp only [Chart.branch,if_neg he.not_ge]
      exact (Chart.low_smooth hp hp' (hs z he) _).differentiableAt (by simp)
    · simp only [Chart.branch,if_neg he.not_ge]
      filter_upwards [hh] with w hw
      exact Chart.F_low hp hp' (hs w hw) (hn w) hw.le

end Flux
namespace Weak
open Flux
variable {q : ℂ[X]} {r p : ℝ}

theorem trial_pull (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (trialC q r p) z‖ ^ 2 := by
  filter_upwards [local_diff_ae (green_local_lipschitz q hb.radius),re_ne p,re_ne 2,re_ne (-2),
    off_seam hb b_continuous] with z hd hz h₁ h₂ hs
  exact trial_point hb hp hp' hd hz (by rw [ne_eq,abs_eq (by norm_num : (0:ℝ) ≤ 2)]; tauto) hs

theorem ref_pull (hp : -2 < p) (hp' : p < 2) :
    pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (refC p) z‖ ^ 2 := by
  filter_upwards [im_ne_zero] with z hz
  exact slit_point hp hp' hz

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/GraphPull.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

theorem graph_limit (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {χ : Test} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    {k : ℕ → Test} {δ : ℕ → ℝ} (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (∫ z, pull (green q r) (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) -
      (∫ z, pull slitGreen (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z)) atTop
      (𝓝 ((∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^ 2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^ 2))) :=
  graph_limit_of_pull hb hp hp' hs hc hk hp0 hK hd (trial_pull hb hp hp') (ref_pull hp hp')

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/WeakError.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {χ f g k : Test} {δ K C S : ℝ}

lemma dx_neg (f : Test) : dx (-f) = -dx f := by
  ext u;rw [dx,fderiv_neg];rfl

lemma ds_neg (f : Test) : ds (-f) = -ds f := by
  ext u;rw [ds,fderiv_neg];rfl

lemma prod_dx (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (f*g) = f * dx g + g * dx f :=
  funext fun _ => Chart.dx_mul (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

lemma prod_ds (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ds (f*g) = f * ds g + g * ds f :=
  funext fun _ => Chart.ds_mul (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

lemma sum_dx (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (f+g) = dx f + dx g :=
  funext fun _ => Chart.dx_sum (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

def act (p : ℝ) (f : Test) : Test := fun u => Chart.A p u * ds (ds f) u -
    Chart.L p u * dx (ds f) u + Chart.M p u * dx (dx f) u

/-- Error terms where one or both derivatives hit the cutoff. -/
def err (p : ℝ) (χ f : Test) : Test := fun u =>
    Chart.A p u * (ds (ds χ) u * f u + 2 * ds χ u * ds f u) -
    Chart.L p u * (dx (ds χ) u * f u + dx χ u * ds f u + ds χ u * dx f u) +
    Chart.M p u * (dx (dx χ) u * f u + 2 * dx χ u * dx f u)

lemma act_neg (p : ℝ) (f : Test) : act p (-f) = -act p f := by
  ext u; simp only [act,dx_neg,ds_neg,Pi.neg_apply];ring

lemma act_mul (p : ℝ) (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (u : Pt) :
    act p (χ*f) u = χ u * act p f u + err p χ f u := by
  have hs₁ : ContDiff ℝ ∞ (χ * ds f) := hc.mul (ds_inf hf)
  have hs₂ : ContDiff ℝ ∞ (f * ds χ) := hf.mul (ds_inf hc)
  have hx₁ : ContDiff ℝ ∞ (χ * dx f) := hc.mul (dx_inf hf)
  have hx₂ : ContDiff ℝ ∞ (f * dx χ) := hf.mul (dx_inf hc)
  rw [act,prod_ds hc hf,prod_dx hc hf,
    ds_sum hs₁ hs₂,
    sum_dx hs₁ hs₂,
    sum_dx hx₁ hx₂,
    prod_ds hc (ds_inf hf),prod_ds hf (ds_inf hc),prod_dx hc (ds_inf hf),
    prod_dx hf (ds_inf hc),prod_dx hc (dx_inf hf),prod_dx hf (dx_inf hc)]
  simp only [act,err,Pi.add_apply,Pi.mul_apply]
  ring

lemma act_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hp0 : (p,0) ∉ tsupport f) :
    Integrable (act p f) upperVolume :=
  Chart.action_int hp hp' (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hk hp0

lemma Exhaust.action (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) (hk : Kernel k δ) :
    Integrable (act p (χ * Phi q r p k)) upperVolume ∧
    (∫u, act p (χ * Phi q r p k) u ∂upperVolume) ≤ 0 := by
  have hf := hk.Phi_smooth hb p
  let f := χ * Phi q r p k
  have hc : ContDiff ℝ ∞ f := he.smooth.mul hf
  have hh : HasCompactSupport f := he.compact.mul_right
  have hp0 : (p,0) ∉ tsupport f := fun h => he.pole (tsupport_mul_subset_left h)
  have hn : ∀u, 0 ≤ (-f) u := fun u => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (he.nonneg u) (hk.Phi_nonpos hb hs u))
  have hz : ∀x, ds (-f) (x,0)=0 := by
    intro x
    have hu := ((hk.Phi_parity q r p).ds (hf.differentiable (by simp))).zero x
    rw [ds_neg,Pi.neg_apply]
    unfold f
    rw [prod_ds he.smooth hf,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,he.edge,hu]
    ring
  have hpos : 0 ≤ ∫u, act p (-f) u ∂upperVolume :=
    Chart.positive hp hp' (hc.neg.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
      hh.neg (by simpa using hp0) hn hz
  rw [act_neg,integral_neg',neg_nonneg] at hpos
  exact ⟨act_int hp hp' hc hh hp0,hpos⟩

lemma inte_comp (hf : Integrable f) (hk : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun u => f u * g u) upperVolume := by
  apply int_upper
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · exact hf.integrableOn.mul_continuousOn hg.continuousOn hk.isCompact
  intro u hu
  rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]

lemma Exhaust.raw_upper (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) (hk : Kernel k δ)
    {J : Test} (hJ : Integrable J upperVolume)
    (hj : ∀u : Pt, 0 < u.2 → |err p χ (Phi q r p k) u| ≤ J u) :
    (∫ z, pull (green q r) (smear k (cutA χ p)) (smear k (cutL χ p)) (smear k (cutM χ p)) z) -
    (∫ z, pull slitGreen (smear k (cutA χ p)) (smear k (cutL χ p)) (smear k (cutM χ p)) z) ≤
    ∫ u, J u ∂upperVolume := by
  have ht := cutRaw hp hp' he.smooth he.compact he.pole
  obtain ⟨hi,hn⟩ := he.action hb hp hp' hs hk
  rw [ht.adjoint hb p hk]
  have hf := hk.Phi_smooth hb p
  have ia := inte_comp ht.ia ht.ka (ds_inf (ds_inf hf)).continuous
  have il := inte_comp ht.il ht.kl (dx_inf (ds_inf hf)).continuous
  have im := inte_comp ht.im ht.km (dx_inf (dx_inf hf)).continuous
  refine le_trans (integral_mono_ae ((ia.sub il).add im) (hi.add hJ) ?_) ?_
  · filter_upwards [Chart.upper_pos] with u hu
    have h₀ : cutA χ p u = χ u * Chart.A p u := by simp [cutA,evenExt,abs_of_pos hu]
    have h₁ : cutL χ p u = χ u * Chart.L p u := by
      simp [cutL,oddExt,abs_of_pos hu,hu.ne',hu.not_gt]
    have h₂ : cutM χ p u = χ u * Chart.M p u := by simp [cutM,evenExt,abs_of_pos hu]
    simp only [Pi.add_apply,act_mul p he.smooth hf,h₀,h₁,h₂]
    have hh := (abs_le.mp (hj u hu)).1
    unfold act
    linarith
  rw [integral_add' hi hJ]
  exact add_le_of_nonpos_left hn

/-- Compactly cut actual graph energy is at most the integrated error bound,
provided the latter is uniform for all sufficiently narrow mollifiers. -/
theorem Exhaust.graph_upper (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) {d : ℝ} (hd : 0 < d)
    {J : Test} (hJ : Integrable J upperVolume)
    (hj : ∀{k : Test} {δ : ℝ}, Kernel k δ → δ < d →
      ∀u : Pt, 0 < u.2 → |err p χ (Phi q r p k) u| ≤ J u) :
    (∫z,atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
    (∫z,atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ ∫u,J u ∂upperVolume := by
  obtain ⟨k,δ,hk,hδ⟩ := kernel_sequence
  refine le_of_tendsto (graph_limit hb hp hp' hs he.smooth he.compact he.pole hk hδ) ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with n hn
  exact he.raw_upper hb hp hp' hs (hk n) hJ (hj (hk n) hn)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakWindow.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

namespace Weak

variable {k f : Test} {C δ d : ℝ} {w : Pt} {q : ℂ[X]} {r p : ℝ}

/-- Convolution preserves local Lipschitz bounds, independently of the size
of the derivatives of the kernel. -/
lemma Kernel.window (hk : Kernel k δ) (hf : LocallyIntegrable f) (hd : δ < d)
    (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d, |f u - f v| ≤ C * dist u v)
    {u : Pt} (hu : dist u w < d - δ) : ‖smear k f u - smear k f w‖ ≤ C * dist u w := by
  rw [smear_shift,smear_shift,←integral_sub (hk.int_shift hf u) (hk.int_shift hf w)]
  simp only [←sub_mul]
  refine hk.avg (f := fun t => f (u-t)-f (w-t)) ?_
  intro t ht
  have ht' : dist (w-t) w ≤ d := by simpa [dist_eq_norm] using ht.le.trans hd.le
  have hu' : dist (u-t) w ≤ d :=
    (dist_triangle (u-t) (w-t) w).trans (by
      rw [dist_sub_right]
      have h : dist (w-t) w = ‖t‖ := by simp
      linarith)
  rw [←dist_sub_right u w t]
  exact hl _ hu' _ ht'

lemma Kernel.ders (hk : Kernel k δ) (hf : LocallyIntegrable f) (hd : δ < d)
    (hc : 0 ≤ C) (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d, |f u - f v| ≤ C * dist u v) :
    |dx (smear k f) w| ≤ C ∧ |ds (smear k f) w| ≤ C := by
  have h := (smear_smooth hk.smooth hk.compact hf).differentiable (by simp)
  have he := sub_pos.mpr hd
  constructor
  · rw [← Real.norm_eq_abs]
    apply (dx_eq h w.1 w.2).le_of_lip' hc
    filter_upwards [Metric.ball_mem_nhds w.1 he] with t ht
    have hu : dist (t,w.2) w = ‖t-w.1‖ := by rw [Prod.dist_eq];simp [dist_eq_norm]
    rw [←hu]
    exact hk.window hf hd hl (by rw [hu,←dist_eq_norm];exact ht)
  · rw [← Real.norm_eq_abs]
    apply (ds_eq h w.1 w.2).le_of_lip' hc
    filter_upwards [Metric.ball_mem_nhds w.2 he] with t ht
    have hu : dist (w.1,t) w = ‖t-w.2‖ := by rw [Prod.dist_eq];simp [dist_eq_norm]
    rw [←hu]
    exact hk.window hf hd hl (by rw [hu,←dist_eq_norm];exact ht)

def foldPt (w : Pt) : Pt := (w.1,|w.2|)

lemma fold_nonexp (u v : Pt) : dist (foldPt u) (foldPt v) ≤ dist u v := by
  simp only [foldPt,Prod.dist_eq,Real.dist_eq]
  exact max_le_max le_rfl (abs_abs_sub_abs_le_abs_sub _ _)

lemma fold_fix (w : Pt) (hw : 0 ≤ w.2) : foldPt w = w := by
  simp [foldPt,abs_of_nonneg hw]

lemma Kernel.weight_ders (hk : Kernel k δ) (hb : Balanced q r) (hw : 0 ≤ w.2) (hd : δ < d)
    (hc : 0 ≤ C) (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d,
      |weight q r p u - weight q r p v| ≤ C * dist u v) :
    |dx (Phi q r p k) w| ≤ C ∧ |ds (Phi q r p k) w| ≤ C := by
  apply hk.ders (weight_even hb p).locallyIntegrable hd hc
  intro u hu v hv
  have hm (t : Pt) (ht : t ∈ closedBall w d) : foldPt t ∈ closedBall w d := by
    exact mem_closedBall.mpr ((show dist (foldPt t) w ≤ dist t w from
      by simpa only [fold_fix w hw] using fold_nonexp t w).trans (mem_closedBall.mp ht))
  exact (hl _ (hm u hu) _ (hm v hv)).trans (mul_le_mul_of_nonneg_left (fold_nonexp u v) hc)

lemma Kernel.weight_val (hk : Kernel k δ) (hw : 0 ≤ w.2) (hd : δ < d)
    (hl : ∀u ∈ closedBall w d, 0 ≤ u.2 → |weight q r p u| ≤ C) :
    |Phi q r p k w| ≤ C := by
  rw [←Real.norm_eq_abs,Phi,smear_shift]
  apply hk.avg
  intro t ht
  have hh : dist (w-t) w ≤ d := by simpa [dist_eq_norm] using ht.le.trans hd.le
  have hm : dist (foldPt (w-t)) w ≤ d :=
    (show dist (foldPt (w-t)) w ≤ dist (w-t) w by
      simpa only [fold_fix w hw] using fold_nonexp (w-t) w).trans hh
  exact hl _ (mem_closedBall.mpr hm) (abs_nonneg _)

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/RegPole.lean` -/

section

/-!
Sharp Green gradient estimate and O(1/r) bound on the actual quadratic
tensor at the pole. Only the open upper half-plane is needed for weak tests.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric InnerProductSpace
noncomputable section
namespace Split509.Chart
variable {p x s : ℝ} {z : ℂ}

lemma log_norm_bound (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ => log ‖w‖) z‖ = ‖z‖⁻¹ := by
  have hp := norm_pos_iff.mpr hz
  have h : HasGradientAt (fun w : ℂ => log ‖w‖) ((‖z‖^2)⁻¹ • z) z := by
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hp)
  rw [h.hasFDerivAt.fderiv,LinearIsometryEquiv.norm_map,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

lemma slit_branch (hz : z ∉ slit) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W z ∧ W z ≠ 0 ∧
      ∀ᶠ u in 𝓝 z, u * W u = W u^2 + 1 ∧ slitGreen u = log ‖W u‖ := by
  obtain ⟨d,hd,hw⟩ := outside_branch hz
  have hne : z^2-4 ≠ 0 := by
    intro he
    have hd0 : d = 0 := by apply sq_eq_zero_iff.mp; rw [hd,he]
    rw [hd0,add_zero,norm_div] at hw
    have he' : ‖z‖^2 = 4 := by rw [← norm_pow,sub_eq_zero.mp he]; norm_num
    norm_num at hw
    nlinarith
  let R := fun u : ℂ => (u^2-4)/(z^2-4)
  have he : R z = 1 := div_self hne
  have ha : AnalyticAt ℂ R z := by unfold R; fun_prop
  have hl := ha.clog (he.symm ▸ Complex.one_mem_slitPlane)
  let D := fun u => d * Complex.exp (Complex.log (R u) / 2)
  let W := fun u : ℂ => (u + D u)/2
  have hD : AnalyticAt ℂ D z := analyticAt_const.mul (hl.div_const.cexp)
  have hW : AnalyticAt ℂ W z := (analyticAt_id.add hD).div_const
  have h0 : 1 < ‖W z‖ := by simpa [W,D,he] using hw
  refine ⟨W,hW,norm_pos_iff.mp (by linarith),?_⟩
  filter_upwards [hW.continuousAt.norm.eventually (lt_mem_nhds h0),
    ha.continuousAt.eventually_ne (show R z ≠ 0 by rw [he]; norm_num)] with u hu hur
  have hsq : D u ^ 2 = u^2-4 := by
    unfold D
    rw [mul_pow,hd,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log hur]
    unfold R
    field_simp
  have h : u * W u = W u^2 + 1 := by unfold W;linear_combination -hsq / 4
  exact ⟨h,slit_formula hu.le h⟩

theorem slit_deriv_bound (hz : z ∉ slit) :
    ‖fderiv ℝ slitGreen z‖ ^ 2 * (‖z+2‖ * ‖z-2‖) ≤ 1 := by
  obtain ⟨W,hW,h0,he⟩ := slit_branch hz
  have hh : (fun t => t * W t) =ᶠ[𝓝 z] fun t => W t^2+1 := he.mono (fun _ hu => hu.1)
  have hl : slitGreen =ᶠ[𝓝 z] (fun w : ℂ => log ‖w‖) ∘ W := he.mono (fun _ hu => hu.2)
  have hd := hW.differentiableAt
  have hd' := ((hasDerivAt_id' z).fun_mul hd.hasDerivAt).unique
    (((hd.hasDerivAt.pow 2).add_const 1).congr_of_eventuallyEq hh)
  norm_num at hd'
  have hu : (2 * W z - z) * deriv W z = W z := by linear_combination -hd'
  have hv : (2 * W z - z) ^ 2 = (z + 2)*(z - 2) := by
    linear_combination -4 * hh.eq_of_nhds
  have he' : (‖z+2‖ * ‖z-2‖) * ‖deriv W z‖^2 = ‖W z‖^2 := by
    rw [← norm_mul,← hv, norm_pow, ← mul_pow,← norm_mul,hu]
  have hg : DifferentiableAt ℝ (fun w : ℂ => log ‖w‖) (W z) :=
    (differentiableAt_id.norm ℂ h0).log (norm_ne_zero_iff.mpr h0)
  rw [hl.fderiv_eq, fderiv_comp _ hg (hd.restrictScalars ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2) (by positivity))
  rw [log_norm_bound h0,hd.fderiv_restrictScalars ℝ,ContinuousLinearMap.norm_restrictScalars,
    ← norm_deriv_eq_norm_fderiv,mul_pow, mul_assoc, mul_comm (‖deriv W z‖^2),he',
    inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))]

def poleMap (p : ℝ) (u : ℝ × ℝ) :=
  conformal (ratio p)⁻¹ (midpoint p)
    (xy u.1 (√(4 * cosh u.2^2-u.1^2) * tanh u.2))

lemma poleMap_form (p x s : ℝ) (hs : 0 ≤ s) :
    poleMap p (x,s) = (xy x (height x s) - (midpoint p:ℂ)) / (ratio p : ℂ) := by
  have ht : 0 ≤ tanh s := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hs) (cosh_pos _).le
  simp only [poleMap,conformal,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul,
    height, Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq ht]

lemma poleMap_at (hp : -2 < p) : poleMap p (p,0) = 2 := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [poleMap_form _ _ _ le_rfl,height,tanh_zero]
  simp only [OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_pow,mul_zero,
    Real.sqrt_zero,xy_zero,div_eq_iff ha']
  unfold midpoint ratio;push_cast;ring

lemma poleMap_smooth (hp : -2 < p) (hp' : p < 2) :
    ContDiffAt ℝ ⊤ (poleMap p) (p,0) := by
  have he : 0 < 4 * cosh 0 ^ 2 - p^2 := by rw [cosh_zero];nlinarith
  have ht : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ =>
      √(4 * cosh u.2^2-u.1^2) * tanh u.2) (p,0) := by
    simp only [tanh_eq_sinh_div_cosh]
    fun_prop (disch := first | exact he.ne' | exact (cosh_pos _).ne')
  have hx : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ => (u.1:ℂ)) (p,0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
  have hy : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ =>
      ((√(4 * cosh u.2^2-u.1^2) * tanh u.2 : ℝ):ℂ)) (p,0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht
  exact ((hx.add (hy.mul contDiffAt_const)).sub contDiffAt_const).const_smul _

lemma poleMap_high (hp : -2 < p) (hp' : p < 2) (hb : b x < s) :
    high p =ᶠ[𝓝 (x,s)] slitGreen ∘ poleMap p := by
  filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd hb] with u hu
  have hs : 0 ≤ u.2 := (G_nonneg u.1 0).trans hu.le
  change b u.1 < u.2 at hu
  rw [← Prod.eta u,← F_high hp hp' hu.le,F,if_pos hu.le,U_is_slit hp,
    Function.comp_apply,poleMap_form _ _ _ hs]

lemma poleMap_out (hp : -2 < p) (hp' : p < 2) (hb : b x < s) :
    poleMap p (x,s) ∉ slit := by
  have hs : 0 < s := (G_nonneg x 0).trans_lt hb
  intro h
  have hzero := (slit_zero _).mpr h
  change (slitGreen ∘ poleMap p) (x,s) = 0 at hzero
  rw [← (poleMap_high hp hp' hb).eq_of_nhds,← F_high hp hp' hb.le,F_axis hb.le] at hzero
  exact (arcosh_pos (axisP_large hp hp' hb.le (.inr hs.ne'))).ne' hzero

lemma poleMap_dist (hp : -2 < p) (hp' : p < 2) {k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hx : x^2+k^2 ≤ 4) (hb : b x ≤ s) :
    k * ‖(x,s)-(p,0)‖ ≤ ‖poleMap p (x,s)-2‖ := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have h₁ := G_near (v := height x s) hx
  rw [G_height hb] at h₁
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (midpoint p : ℂ)+2*(ratio p : ℂ) = p := by
    unfold midpoint ratio;push_cast;ring
  have h₂ : poleMap p (x,s)-2 = (xy x (height x s)-(p:ℂ))/(ratio p:ℂ) := by
    rw [poleMap_form _ _ _ hs]
    conv_rhs => rw [← he]
    field_simp;ring
  rw [h₂,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  suffices hh : k * ‖(x,s)-(p,0)‖ ≤ ‖xy x (height x s)-(p:ℂ)‖ from
    (le_div_iff₀ ha).mpr ((mul_le_of_le_one_right (by positivity)
      (by unfold ratio;linarith)).trans hh)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero, Real.norm_eq_abs,abs_of_nonneg hs]
  rw [mul_max_of_nonneg _ _ hk.le,max_le_iff]
  constructor
  · have h := Complex.abs_re_le_norm (xy x (height x s)-(p:ℂ))
    rw [Complex.sub_re,xy_re,Complex.ofReal_re] at h
    exact (mul_le_of_le_one_left (abs_nonneg _) hk').trans h
  · have h := Complex.abs_im_le_norm (xy x (height x s)-(p:ℂ))
    rw [Complex.sub_im,xy_im,Complex.ofReal_im,sub_zero] at h
    rw [mul_comm];exact h₁.trans h

lemma poleMap_bound (hp : -2 < p) (hp' : p < 2) {k D : ℝ} (hk : 0 < k)
    (hk' : k ≤ 1) (hx : x^2+k^2 ≤ 4) (hb : b x < s)
    (h₁ : 1 ≤ ‖poleMap p (x,s)+2‖)
    (h₂ : DifferentiableAt ℝ (poleMap p) (x,s))
    (h₃ : ‖fderiv ℝ (poleMap p) (x,s)‖ ≤ D) :
    ‖fderiv ℝ (high p) (x,s)‖ ^ 2 ≤ D^2 / (k * ‖(x,s)-(p,0)‖) := by
  have hs : 0 < s := (G_nonneg x 0).trans_lt hb
  have hn : 0 < ‖(x,s)-(p,0)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simp [hs.ne']))
  have hw := poleMap_out hp hp' hb
  have h₄ := (slit_harmonic hw).1.differentiableAt (by norm_num)
  rw [(poleMap_high hp hp' hb).fderiv_eq, fderiv_comp _ h₄ h₂]
  let w := poleMap p (x,s)
  have he : ‖fderiv ℝ slitGreen w‖^2 * (k * ‖(x,s)-(p,0)‖) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (slit_deriv_bound hw)
    exact (poleMap_dist hp hp' hk hk' hx hb.le).trans (le_mul_of_one_le_left (norm_nonneg _) h₁)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))) 2)
  rw [mul_pow,le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) he

theorem coeff_pole (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), 0 < z.2 →
      |A p z| ≤ C/‖z-(p,0)‖ ∧ |L p z| ≤ C/‖z-(p,0)‖ ∧ |M p z| ≤ C/‖z-(p,0)‖ := by
  let k := min 1 (√(4-p^2)/2)
  have hh : 0 < 4-p^2 := by nlinarith
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hk' : k ≤ 1 := min_le_left _ _
  have hx : p^2+k^2 < 4 := by
    have hu := min_le_right 1 (√(4-p^2)/2)
    change k ≤ _ at hu
    nlinarith [sq_sqrt hh.le]
  have h := poleMap_smooth hp hp'
  let D := ‖fderiv ℝ (poleMap p) (p,0)‖ + 1
  have hd : 0 < D := by unfold D;positivity
  have hh₁ : ∀ᶠ z in 𝓝 (p,(0:ℝ)), 1 < ‖poleMap p z + 2‖ :=
    (h.continuousAt.add continuousAt_const).norm.eventually
      (lt_mem_nhds (show 1 < ‖poleMap p (p,0) + 2‖ by rw [poleMap_at hp];norm_num))
  have hh₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), z.1^2+k^2 < 4 :=
    (show ContinuousAt (fun z : ℝ × ℝ => z.1^2+k^2) (p,0) by fun_prop).eventually
      (gt_mem_nhds hx)
  have hh₃ : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), ‖fderiv ℝ (poleMap p) z‖ < D :=
    (h.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(2*D^2)/k,by positivity,?_⟩
  filter_upwards [hh₁,hh₂,hh₃,h.eventually (by simp)] with z h₁ h₂ h₃ h₄ hs
  have h₅ : |z.1| ≤ 2 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg k]
  have hb : b z.1 < z.2 := lt_of_eq_of_lt ((slit_zero _).mpr (by simp [slit,h₅])) hs
  have ht := poleMap_bound hp hp' hk hk' h₂.le hb h₁.le
    (h₄.differentiableAt (by simp)) h₃.le
  rw [show 2*D^2/k/‖z-(p,0)‖ = 2*(D^2/(k * ‖z-(p,0)‖)) by ring]
  apply tensor_norm
  rw [branch,if_pos hb.le]
  exact ht

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/WeakTiny.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509

namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {k : Test} {S δ : ℝ}

/-- The apparent pole in the tensor is first order, whereas the weight vanishes
to second order. The estimates are uniform for every mollifier small enough. -/
theorem tiny_coeff (hp : -2 < p) (hp' : p < 2) :
    ∃ B > (0:ℝ), ∀ᶠ S : ℝ in atTop, ∀u : Pt, 0 < u.2 → 1/S ≤ ‖u-(p,0)‖ →
    ‖u-(p,0)‖ ≤ 2/S → |Chart.A p u| ≤ B*S ∧ |Chart.L p u| ≤ B*S ∧ |Chart.M p u| ≤ B*S := by
  obtain ⟨B,hB,h⟩ := Chart.coeff_pole hp hp'
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨B,hB,?_⟩
  have ht : Tendsto (fun S : ℝ => 2 / S) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with S hS hs u hu hlo hhi
  have he := hh (y := u) (by rw [dist_eq_norm]; exact hhi.trans_lt hs) hu
  have hb : B / ‖u-(p,0)‖ ≤ B*S :=
    (div_le_div_of_nonneg_left hB.le (by positivity) hlo).trans (by simp [div_eq_mul_inv])
  exact ⟨he.1.trans hb,he.2.1.trans hb,he.2.2.trans hb⟩

theorem tiny_Phi (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ}, Kernel k δ → δ < 1/S →
    ∀u : Pt, 0 < u.2 → ‖u-(p,0)‖ ≤ 2/S →
    |Phi q r p k u| ≤ C/S^2 ∧ |dx (Phi q r p k) u| ≤ C/S ∧ |ds (Phi q r p k) u| ≤ C/S := by
  obtain ⟨C,hC,d,hd,h⟩ := hb.H_lip hs hp hp'
  obtain ⟨_,_,_,hD,h₀⟩ := hb.H_quad hs hp hp'
  have hz : weight q r p (p,0) = 0 := by
    simpa [weight] using h₀ p 0 (by simpa using hD.le) le_rfl hD.le
  refine ⟨9*C,by positivity,?_⟩
  have ht : Tendsto (fun S : ℝ => 3 / S) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with S hS hh k δ hk hδ u hu hhi
  have hi (w : Pt) (hw : w ∈ closedBall u (1/S)) : w ∈ closedBall (p,(0:ℝ)) (3/S) := by
    rw [←dist_eq_norm] at hhi
    apply mem_closedBall.mpr
    exact (dist_triangle w u (p,0)).trans
      ((add_le_add (mem_closedBall.mp hw) hhi).trans (by exact le_of_eq (by ring)))
  have hl := h (3/S) (by positivity) (le_of_lt hh)
  have he := hk.weight_ders (p := p) hb hu.le hδ (show 0 ≤ C*(3/S) by positivity)
    (fun v hv w hw => hl v (hi v hv) w (hi w hw))
  have hL : C * (3/S) ≤ 9*C/S := by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith) hS.le
  refine ⟨hk.weight_val hu.le hδ ?_,he.1.trans hL,he.2.trans hL⟩
  intro v hv _
  have ht' : |weight q r p v - weight q r p (p,0)| ≤ C * (3/S) * dist v (p,0) :=
    hl v (hi v hv) (p,0) (mem_closedBall_self (by positivity))
  rw [hz,sub_zero] at ht'
  exact ht'.trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp (hi v hv))
    (by positivity : 0 ≤ C * (3/S))).trans (by exact le_of_eq (by ring)))

end Weak
end Split509

end
end
/-! ### Upstream module `Proof509/WeakTinyError.lean` -/

noncomputable section
namespace Split509

namespace Weak

variable {p B C D S : ℝ} {χ f : Test} {u : Pt}

lemma tiny_err (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hS : 0 < S)
    (h₁ : |Chart.A p u| ≤ B*S ∧ |Chart.L p u| ≤ B*S ∧ |Chart.M p u| ≤ B*S)
    (h₂ : |dx χ u| ≤ C*S ∧ |ds χ u| ≤ C*S ∧ |dx (dx χ) u| ≤ C*S^2 ∧
      |dx (ds χ) u| ≤ C*S^2 ∧ |ds (ds χ) u| ≤ C*S^2)
    (h₃ : |f u| ≤ D/S^2 ∧ |dx f u| ≤ D/S ∧ |ds f u| ≤ D/S) :
    |err p χ f u| ≤ 9*B*C*D*S := by
  obtain ⟨ha,hl,hm⟩ := h₁
  obtain ⟨hx,hs,hxx,hxs,hss⟩ := h₂
  obtain ⟨hv,hr,ht⟩ := h₃
  have one {a : ℝ} (h : |a| ≤ C*S^2) : |a*f u| ≤ C*D := by
    rw [abs_mul]
    exact (mul_le_mul h hv (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))
  have two {a b : ℝ} (h : |a| ≤ C*S) (h' : |b| ≤ D/S) : |a*b| ≤ C*D := by
    rw [abs_mul]
    exact (mul_le_mul h h' (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))
  have cross {a b c : ℝ} (h : |a| ≤ C*S^2)
      (h' : |b| ≤ C*S) (h'' : |c| ≤ D/S) : |a*f u + 2*b*c| ≤ 3*C*D := by
    rw [mul_assoc (2:ℝ)]
    apply (abs_add_le _ _).trans
    rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [one h,two h' h'']
  have mix : |dx (ds χ) u * f u + dx χ u * ds f u + ds χ u * dx f u| ≤ 3*C*D :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (one hxs) (two hx ht))) (two hs hr)).trans (le_of_eq (by ring)))
  unfold err
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul ha (cross hss hs ht) (abs_nonneg _) (by positivity))
    (mul_le_mul hl mix (abs_nonneg _) (by positivity)))
    (mul_le_mul hm (cross hxx hx hr) (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end Weak
end Split509

end
/-! ### Upstream module `Proof509/RegLeft.lean` -/

section

/-!
Left tail of the transplanted tensor. The cancellation in A,L is exposed
by differentiating the trace in x and subtracting the common asymptotic
slope 1. Keeping the resulting extra factor 1/b(x) in L is essential.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s R : ℝ}

lemma b_d_bound (hx : 4 ≤ |x|) : |deriv b x| * |x| ≤ 2 := by
  have hx' : 2 < |x| := by linarith
  have hn : xy x 0 ∉ slit := by simp [slit,hx']
  have hu := slit_deriv_bound hn
  have hr : ‖xy x 0‖ = |x| := by simp
  have ha := norm_sub_norm_le (xy x 0) 2
  have hb := norm_sub_norm_le (xy x 0) (-2)
  rw [hr] at ha hb
  norm_num only [norm_neg,sub_neg_eq_add,Complex.norm_ofNat] at ha hb
  have hv : |x| ^ 2 ≤ 4 * (‖xy x 0 + 2‖ * ‖xy x 0 - 2‖) := by
    have hh := mul_le_mul (by linarith : |x|/2 ≤ ‖xy x 0 + 2‖)
      (by linarith : |x|/2 ≤ ‖xy x 0 - 2‖) (by positivity) (norm_nonneg _)
    linarith
  have hd : |deriv b x| ≤ ‖fderiv ℝ slitGreen (xy x 0)‖ := by
    rw [b_dx hx',ed,← Real.norm_eq_abs]
    simpa using (fderiv ℝ slitGreen (xy x 0)).le_opNorm 1
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) hv (by positivity)
    (sq_nonneg _))
  linarith

lemma b_big (T : ℝ) (hx : exp T + 1 ≤ |x|) : T ≤ b x := by
  apply exp_le_exp.mp
  have hh := upper_abscissa (x:=x) le_rfl
  rw [cosh_eq] at hh
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ b x from G_nonneg x 0))]

lemma b_small_exp (x : ℝ) : |x| * exp (-b x) ≤ 2 ∧ b x * exp (-b x) ≤ 1 := by
  have hh := upper_abscissa (x:=x) le_rfl
  have hb : 0 ≤ b x := G_nonneg _ 0
  rw [cosh_eq] at hh
  rw [exp_neg]
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hb),add_one_le_exp (b x)]
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (b x)]

lemma high_value_bound (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {x s : ℝ}, T ≤ s → b x ≤ s → |high p (x,s)-s| ≤ C := by
  let C := |germ p 0| + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((germ_smooth hp).continuousAt.abs.eventually
      (gt_mem_nhds (show |germ p 0| < C by unfold C;linarith)))
  have ht : Tendsto (fun s => 2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε)))
  refine ⟨C,hc,T,?_⟩
  intro x s hs hb
  have h' := h (y := compress (x,s)) (by rw [_root_.dist_zero_right];exact (compress_bound hb).trans_lt (hT s hs).2)
  rw [high_asym hp hp' hb (hT s hs).1,asym];dsimp only;rw [add_sub_cancel_left]
  exact h'.le

lemma trace_bounds (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (1:ℝ), ∃ R > (1:ℝ), ∀ {x : ℝ}, R ≤ |x| →
      4 ≤ |x| ∧ 1 ≤ b x ∧ |high p (x,b x) - b x| ≤ C ∧
        |dx (high p) (x,b x)| * |x| * b x ≤ C ∧ |ds (high p) (x,b x) - 1| * b x ≤ C := by
  obtain ⟨A,hA,T,hT⟩ := high_tail hp hp'
  obtain ⟨B,hB,S,hS⟩ := high_value_bound hp hp'
  let t := max (max T S) 1
  refine ⟨2*A+B+1,by linarith,max 4 (exp t + 1),by linarith [le_max_left (4:ℝ) (exp t + 1)],?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  obtain ⟨⟨ht,hs⟩,hb⟩ := (and_congr_left' max_le_iff).mp (max_le_iff.mp (b_big t hx'))
  have hb' : 0 ≤ b x := by linarith
  obtain ⟨_,h₁,h₂⟩ := hT ht le_rfl
  obtain ⟨he,hf⟩ := b_small_exp x
  refine ⟨hx,hb,(hS hs le_rfl).trans (by linarith),?_,?_⟩
  · have hh := mul_le_mul he hf (by positivity) (by norm_num)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) hb').trans ?_
    linarith [mul_le_mul_of_nonneg_left hh hA.le]
  · exact (mul_le_mul_of_nonneg_right h₂ hb').trans
      (by linarith [mul_le_mul_of_nonneg_left hf hA.le])

lemma low_left_jet (hp : -2 < p) (hp' : p < 2) (hx : x ≤ -2) (s : ℝ) :
    dx (low p) (x,s) = s * deriv (leftSlope p) x ∧ ds (low p) (x,s) = leftSlope p x := by
  have hd := (low_smooth hp hp' (le_abs'.mpr (.inl hx)) s).differentiableAt (by simp)
  have he : x < 0 := by linarith
  constructor
  · apply (dx_horizontal hd).unique
    refine (((leftSlope_smooth hp hx).differentiableAt (by simp)).hasDerivAt.const_mul s).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds he] with t ht
    exact if_pos ht
  · rw [← (ds_vertical hd).deriv];simp [low,he]

lemma low_right_jet (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ x) (s : ℝ) :
    dx (low p) (x,s) = dx (low p) (x,b x) ∧ ds (low p) (x,s) = 0 := by
  have hd (t : ℝ) := (low_smooth hp hp' (hx.trans (le_abs_self _)) t).differentiableAt (by simp)
  have he : 0 < x := by linarith
  constructor
  · apply (dx_horizontal (hd s)).unique
    refine (dx_horizontal (hd (b x))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds he] with t ht
    simp [low,ht.not_gt]
  · rw [← (ds_vertical (hd s)).deriv];simp [low,he.not_gt]

lemma to_one {a v C : ℝ} (hv : 1 ≤ v) (ha : |a - 1| * v ≤ C) : |a| ≤ C + 1 := by
  have hh := (le_mul_of_one_le_right (abs_nonneg _) hv).trans ha
  linarith [abs_sub_abs_le_abs_sub a 1,abs_one (α:=ℝ)]

lemma weighted_sum {a v d X B C : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hd : |d| * X ≤ 2) (ha : |a| * X * B ≤ C) (hv : |v| * B ≤ 2*C) :
    |a + d*v| * X * B ≤ 5*C := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_add_le a (d*v)) hX) hB).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul hd hv (by positivity) (by norm_num)]

lemma low_left_scale (hp : -2 < p) (hp' : p < 2) (hx : x ≤ -2)
    (hs : 0 ≤ s) (hu : s ≤ b x) : |dx (low p) (x,s)| ≤ |dx (low p) (x,b x)| := by
  rw [(low_left_jet hp hp' hx s).1,(low_left_jet hp hp' hx (b x)).1,abs_mul,abs_mul,
    abs_of_nonneg hs,abs_of_nonneg (hs.trans hu)]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

lemma low_bounds (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (1:ℝ), ∃ R > (1:ℝ), ∀ {x s : ℝ}, R ≤ |x| → 0 ≤ s → s < b x →
      |dx (low p) (x,s)| * |x| ≤ 5*C ∧ |ds (low p) (x,s)| ≤ 2*C ∧
        (|dx (low p) (x,s)| * |x| * b x ≤ 5*C ∨ ds (low p) (x,s) = 0) := by
  obtain ⟨C,hC,R,hR,h⟩ := trace_bounds hp hp'
  refine ⟨C,hC,R,hR,?_⟩
  intro x s hx hs hu
  obtain ⟨h₁,hb,hh,hd,hv⟩ := h hx
  have hb' : 0 ≤ b x := by linarith
  have h₀ : 2 < |x| := by linarith
  have he := (crease_traces hp hp' h₀).1
  unfold td at he
  have he' : dx (low p) (x,b x) = dx (high p) (x,b x) +
      deriv b x * (ds (high p) (x,b x) - ds (low p) (x,b x)) := by linear_combination -he
  rcases le_abs'.mp h₀.le with h₂|h₂
  · have hslope : |leftSlope p x - 1| * b x ≤ C := by
      rw [low_trace hp hp' h₀.le,low,if_pos (show x < 0 by linarith)] at hh
      rw [← abs_of_nonneg hb',← abs_mul,mul_comm,mul_sub,mul_one]
      exact hh
    have hu' : |ds (high p) (x,b x) - leftSlope p x| * b x ≤ 2*C := by
      rw [show ds (high p) (x,b x) - leftSlope p x =
         (ds (high p) (x,b x)-1)-(leftSlope p x-1) by ring]
      exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hb').trans (by linarith)
    have hx' : |dx (low p) (x,s)| * |x| * b x ≤ 5*C := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (low_left_scale hp hp' h₂ hs hu.le) (abs_nonneg _)) hb').trans ?_
      rw [he',(low_left_jet hp hp' h₂ (b x)).2]
      exact weighted_sum (abs_nonneg _) hb' (b_d_bound h₁) hd hu'
    refine ⟨(le_mul_of_one_le_right (by positivity) hb).trans hx',?_,.inl hx'⟩
    rw [(low_left_jet hp hp' h₂ s).2]
    linarith [to_one hb hslope]
  · have hz := low_right_jet hp hp' h₂ s
    refine ⟨?_,by rw [hz.2,abs_zero];linarith,.inr hz.2⟩
    rw [hz.1,he',(low_right_jet hp hp' h₂ (b x)).2,sub_zero]
    simpa using weighted_sum (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num) (b_d_bound h₁)
      (by rw [mul_one];exact (le_mul_of_one_le_right (by positivity) hb).trans hd :
        |dx (high p) (x,b x)| * |x| * 1 ≤ C)
      (by rw [mul_one];linarith [to_one hb hv] : |ds (high p) (x,b x)| * 1 ≤ 2*C)

theorem lower_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ R > (1:ℝ), ∀ {x s : ℝ}, R ≤ |x| → 0 ≤ s → s < b x →
      |A p (x,s)| ≤ C / |x|^2 ∧ |L p (x,s)| ≤ C / (|x| * b x) ∧ |M p (x,s)| ≤ C := by
  obtain ⟨C,hC,R,hR,h⟩ := low_bounds hp hp'
  have hc : 0 < C := by linarith
  refine ⟨25*C^2,by positivity,R,hR,?_⟩
  intro x s hx hs hu
  obtain ⟨ha,hv,hl⟩ := h hx hs hu
  have hx' : 0 < |x| := by linarith
  have hb : 0 < b x := hs.trans_lt hu
  simp only [A,L,M,branch,if_neg hu.not_ge,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans (by ring_nf;exact le_rfl)
  · rw [le_div_iff₀ (by positivity)]
    rcases hl with h'|h'
    · have hhh := mul_le_mul h' hv (by positivity) (by positivity)
      linarith [sq_nonneg C]
    rw [h'];simp;positivity
  · exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (by nlinarith [sq_nonneg C])

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegLayers.lean` -/

section

/-!
Estimates on the two remote transition layers of the energy cutoff.
-/
open _root_.Set _root_.Real _root_.Filter _root_.Topology _root_.MeasureTheory Metric
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s R K S : ℝ}

lemma width_far (hK : 10 ≤ K) (hS : 1 ≤ S) (hx : K * exp S ≤ |x|) :
    S + 1 < b x := by
  have he : exp 1 ≤ 4 := by
    have hh := exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  have he' : exp S * exp 1 ≤ exp S * 4 := mul_le_mul_of_nonneg_left he (exp_pos S).le
  by_contra! h
  have hw := upper_abscissa h
  rw [cosh_eq,exp_add] at hw
  linarith [exp_le_one_iff.mpr (show -(S + 1) ≤ 0 by linarith),add_one_le_exp S,
    mul_le_mul_of_nonneg_right hK (exp_pos S).le]

theorem side_tail (hp : -2 < p) (hp' : p < 2) {K:ℝ} (hK : 10 ≤ K) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ u : Pt, K * exp S ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ S+1 →
      |A p u| ≤ C/(K * exp S)^2 ∧ |L p u| ≤ C/(K * exp S) ∧ |M p u| ≤ C := by
  obtain ⟨C,hC,R,_,h⟩ := lower_tail hp hp'
  have hk : 1 ≤ K := by linarith
  have hk' : 0 < K := by linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with S hS hR
  rintro ⟨x,s⟩ hx hs hu
  have hw := width_far hK hS hx
  have hh : R ≤ |x| := (hR.trans (le_mul_of_one_le_left (exp_pos S).le hk)).trans hx
  obtain ⟨ha,hl,hm⟩ := h hh hs (lt_of_le_of_lt hu hw)
  refine ⟨ha.trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hx 2)),
    hl.trans (div_le_div_of_nonneg_left hC.le (by positivity)
      (hx.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))),hm⟩

lemma high_layer (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {x s : ℝ}, S ≤ s → b x ≤ s →
      |A p (x,s)| ≤ C/(exp S * S) ∧ |L p (x,s)| ≤ C/(exp S * S) := by
  obtain ⟨D,hD,T,h⟩ := high_tail hp hp'
  refine ⟨D^2+2*D*(D+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T] with S hS hT
  intro x s hs hb
  obtain ⟨_,ha,hv⟩ := h (hT.trans hs) hb
  have hs' : 0 ≤ s := by linarith
  have hS' : 0 < S := by linarith
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs')
  have hv' : |ds (high p) (x,s)| ≤ D + 1 := by
    linarith [mul_le_of_le_one_right hD.le ht,abs_sub_abs_le_abs_sub (ds (high p) (x,s)) 1,
      abs_one (α:=ℝ)]
  have ha' : |dx (high p) (x,s)| ≤ D := ha.trans (mul_le_of_le_one_right hD.le
    (by nlinarith [exp_pos (-s)]))
  have hu : exp S * S ≤ exp s ^ 2 := by
    rw [sq]
    exact mul_le_mul (exp_le_exp.mpr hs) (by linarith [add_one_le_exp s]) hS'.le (exp_pos _).le
  have ha'' : |dx (high p) (x,s)| * (exp S * S) ≤ D := by
    rw [exp_neg,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)] at ha
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ha
  simp only [A,L,branch,if_pos hb,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul ha' ha'' (by positivity) hD.le,sq_nonneg D]
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul ha'' hv' (by positivity) hD.le,sq_nonneg D]

theorem top_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ u : Pt, S ≤ u.2 →
      |A p u| ≤ C/(exp S * S) ∧ |L p u| ≤ C/(exp S * S) := by
  obtain ⟨D,hD,h⟩ := high_layer hp hp'
  obtain ⟨C,hC,R,_,hl⟩ := lower_tail hp hp'
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with S ht hS hR
  rintro ⟨x,s⟩ hs
  change S ≤ s at hs
  rcases le_or_gt (b x) s with hb|hb
  · obtain ⟨ha,hl⟩ := ht hs hb
    have hh := div_le_div_of_nonneg_right (by linarith : D ≤ C+D)
      (by positivity : 0 ≤ exp S * S)
    exact ⟨ha.trans hh,hl.trans hh⟩
  have hx := (exp_le_exp.mpr (hs.trans hb.le)).trans
    (b_small ((hS.trans_le hs).trans hb))
  obtain ⟨ha,hl,_⟩ := hl (hR.trans hx) (hS.le.trans hs) hb
  have hh := div_le_div_of_nonneg_right (by linarith : C ≤ C+D)
    (by positivity : 0 ≤ exp S * S)
  refine ⟨ha.trans ((div_le_div_of_nonneg_left hC.le (by positivity) ?_).trans hh),
    hl.trans ((div_le_div_of_nonneg_left hC.le (by positivity) ?_).trans hh)⟩
  · rw [sq]
    exact mul_le_mul hx (by linarith [add_one_le_exp S]) hS.le (abs_nonneg x)
  exact mul_le_mul hx (hs.trans hb.le) hS.le (abs_nonneg x)

end Split509.Chart

end
end
/-! ### Upstream module `Proof509/RegError.lean` -/

/-!
Sharp pointwise estimates of the product-rule errors in the two far layers.
-/
noncomputable section
namespace Split509.Weak

lemma side_err {p B C D R : ℝ} {χ f : Test} {u : Pt}
    (hB:0<B) (hC:0<C) (_hD:0<D) (hR:0<R)
    (h₁ : |Chart.A p u| ≤ B/R^2 ∧ |Chart.L p u| ≤ B/R ∧ |Chart.M p u| ≤ B)
    (h₂ : |dx χ u| ≤ C/R ∧ |ds χ u| ≤ C ∧ |dx (dx χ) u| ≤ C/R^2 ∧
      |dx (ds χ) u| ≤ C/R ∧ |ds (ds χ) u| ≤ C)
    (h₃ : |f u| ≤ D) (h₄ : dx f u = 0 ∧ ds f u = 0) : |err p χ f u| ≤ (3*B*C*D)/R^2 := by
  obtain ⟨ha,hl,hm⟩ := h₁
  obtain ⟨_,_,hxx,hxs,hss⟩ := h₂
  simp only [err,h₄.1,h₄.2,mul_zero,add_zero]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ B/R^2 * (C * D) + B/R * (C/R * D) + B * (C/R^2 * D) := by gcongr
    _ = _ := by ring

lemma top_err {p B C D E R : ℝ} {χ f : Test} {u : Pt}
    (hB:0<B) (hC:0<C) (_hD:0<D) (_hE:0<E) (hR:0<R)
    (h₁ : |Chart.A p u| ≤ B/R ∧ |Chart.L p u| ≤ B/R)
    (h₂ : dx χ u = 0 ∧ |ds χ u| ≤ C ∧ dx (dx χ) u = 0 ∧
      dx (ds χ) u = 0 ∧ |ds (ds χ) u| ≤ C)
    (h₃ : |f u| ≤ D) (h₄ : |dx f u| ≤ E ∧ |ds f u| ≤ E) :
    |err p χ f u| ≤ (B*C*(D+3*E))/R := by
  obtain ⟨ha,hl⟩ := h₁
  obtain ⟨hx,hs,hxx,hxs,hss⟩ := h₂
  obtain ⟨hfx,hfs⟩ := h₄
  simp only [err,hx,hxx,hxs,mul_zero,zero_mul,add_zero,zero_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (Chart.L p u)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ B/R * (C * D + 2*C*E) + B/R * (C*E) := by gcongr
    _ = _ := by ring

end Split509.Weak

end
/-! ### Upstream module `Proof509/FluxKernel.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

variable {x x₁ x₂ s t : ℝ} {h : ℂ → ℝ}

def kernel (x t : ℝ) : ℝ := (|x|+1) / ((|x|+1)^2 + t^2)
def kernelMass := ∫ t : ℝ, (1+t^2)⁻¹

lemma kernel_eq (x : ℝ) : kernel x = fun t => (|x|+1)⁻¹ * (1+(t/(|x|+1))^2)⁻¹ := by
  ext t; unfold kernel
  have ha : 0 < |x|+1 := by positivity
  field_simp

lemma kernel_int (x : ℝ) : Integrable (kernel x) := by
  rw [kernel_eq]
  exact ((integrable_comp_div_iff (fun t : ℝ => (1+t^2)⁻¹)
    (show |x|+1 ≠ 0 by positivity)).mpr integrable_inv_one_add_sq).const_mul _

lemma kernel_integral (x : ℝ) : (∫ t, kernel x t) = kernelMass := by
  rw [kernel_eq,integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),
    abs_of_pos (by positivity : 0 < |x|+1), smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  rfl

lemma kernel_bound {C : ℝ} (hc : 0 < C) (hx : |x₁-x| ≤ 1) (hz : 1 ≤ ‖xy x₁ t‖)
    (hd : ‖fderiv ℝ h (xy x₁ t) - fderiv ℝ logN (xy x₁ t)‖ * ‖xy x₁ t‖^2 ≤ C) :
    |ed 1 h (xy x₁ t)| ≤ 10*(C+1) * kernel x t := by
  let R := ‖xy x₁ t‖
  have hr : 0 < R := zero_lt_one.trans_le hz
  have h1 := dir_bound hd (e:=1) (by simp)
  have he : ed 1 logN (xy x₁ t) * R^2 = x₁ := by simpa [R] using dir_log hr 1
  have hx' : |x₁| ≤ |x|+1 := by linarith [abs_sub_abs_le_abs_sub x₁ x]
  have hx'' : |x| ≤ |x₁|+1 := by
    rw [abs_sub_comm] at hx
    linarith [abs_sub_abs_le_abs_sub x x₁]
  have hx0 : |x₁| ≤ R := by simpa using Complex.abs_re_le_norm (xy x₁ t)
  have hk : (|x|+1)^2 + t^2 ≤ 10*R^2 := by
    have hu : |x| + 1 ≤ 3*R := by change 1 ≤ R at hz; linarith
    have ht : t^2 ≤ R^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) (by simpa using Complex.abs_im_le_norm (xy x₁ t)) 2
    nlinarith [pow_le_pow_left₀ (by positivity) hu 2]
  have hv : |ed 1 h (xy x₁ t)| * R^2 ≤ (C+1) * (|x|+1) := by
    rw [← abs_of_nonneg (sq_nonneg ‖xy x₁ t‖), ← abs_mul, sub_mul, he] at h1
    have hg := abs_sub_le (ed 1 h (xy x₁ t)*R^2) x₁ 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg R)] at hg
    linarith [mul_nonneg hc.le (abs_nonneg x)]
  rw [kernel, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans (by linarith)

lemma xy_deriv (x t : ℝ) : HasDerivAt (fun w : ℝ => xy w t) 1 x := by
  have hx := Complex.ofRealCLM.hasFDerivAt (x:=x)
  simpa [xy] using (hx.hasDerivAt.add_const ((t:ℂ)*Complex.I))

lemma xy_near {w : ℝ} (hx : |x₁-x| ≤ 1) (hw : |w-x| ≤ 1) (t : ℝ) :
    ‖xy x₁ t‖ ≤ ‖xy w t‖ + 2 := by
  have ht := norm_le_norm_sub_add (xy x₁ t) (xy w t)
  have he : ‖xy x₁ t - xy w t‖ = |x₁-w| := by
    rw [xy,xy,add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  rw [he] at ht
  rw [abs_sub_comm] at hw
  linarith [abs_sub_le x₁ x w]

lemma horizontal_one (hc : Continuous h) {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ z : ℂ in cobounded ℂ, DifferentiableAt ℝ h z ∧
      ‖fderiv ℝ h z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C) :
    ∃ S : ℝ, ∀ {s x x₁ x₂ : ℝ}, S ≤ s → |x₁-x| ≤ 1 → |x₂-x| ≤ 1 → ∀ t,
      |max (h (xy x₁ t)) s - max (h (xy x₂ t)) s| ≤
        10*(C+1) * kernel x t * |x₁-x₂| := by
  obtain ⟨T,hT⟩ := tail_norm (he.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:ℂ) (T+2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨S,?_⟩
  intro s x x₁ x₂ hs h₁ h₂ t
  have hk : 0 ≤ kernel x t := by unfold kernel; positivity
  by_cases h0 : h (xy x₁ t) ≤ s ∧ h (xy x₂ t) ≤ s
  · rw [max_eq_right h0.1,max_eq_right h0.2,sub_self,abs_zero]; positivity
  have hlarge (w : ℝ) (hw : w ∈ Icc (x-1) (x+1)) : T < ‖xy w t‖ := by
    by_contra! hsmall
    have ht : |w-x| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    have hh (u : ℝ) (hu : |u-x| ≤ 1) : h (xy u t) ≤ s := by
      have h := hS (xy u t) (by rw [Metric.mem_closedBall,_root_.dist_zero_right]; linarith [xy_near hu ht t])
      rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans (h.trans hs)
    exact h0 ⟨hh _ h₁,hh _ h₂⟩
  have hd (w : ℝ) (hw : w ∈ Icc (x-1) (x+1)) :
      HasDerivAt (fun a => h (xy a t)) (ed 1 h (xy w t)) w :=
    (hT _ (hlarge w hw)).1.1.hasFDerivAt.comp_hasDerivAt w (xy_deriv w t)
  have hem (u : ℝ) (hu : |u-x| ≤ 1) : u ∈ Icc (x-1) (x+1) :=
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [←Real.norm_eq_abs, ←Real.norm_eq_abs (x₁-x₂)]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun a => h (xy a t))
    (fun w hw => (hd w hw).differentiableAt) ?_ (convex_Icc _ _) (hem _ h₂) (hem _ h₁)
  intro w hw
  rw [(hd w hw).deriv,Real.norm_eq_abs]
  have htw := hT _ (hlarge w hw)
  exact kernel_bound hC (abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩) htw.2 htw.1.2

lemma horizontal_H (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {s x x₁ x₂ : ℝ}, T ≤ s → |x₁-x| ≤ 1 → |x₂-x| ≤ 1 →
      |H (profile q r) p x₁ s - H (profile q r) p x₂ s| ≤ C * |x₁-x₂| := by
  obtain ⟨B,hB,h⟩ := hb.green_grad
  have he : ∀ᶠ z : ℂ in cobounded ℂ, DifferentiableAt ℝ (green q r) z ∧
      ‖fderiv ℝ (green q r) z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ B := by
    filter_upwards [h, (tail_green hb).eventually (eventually_gt_atTop 0)] with z hz hg
    exact ⟨((green_off hb.radius).harmonic z hg.ne').1.differentiableAt (by norm_num),hz⟩
  obtain ⟨T,ht⟩ := horizontal_one (green_continuous q hb.radius) hB he
  obtain ⟨A,hA,h'⟩ := ref_decay (show (-2:ℝ) < 2 by norm_num)
  rw [ref_two] at h'
  obtain ⟨R,hr⟩ := horizontal_one slit_continuous hA (h'.mono fun _ hz => ⟨hz.1,hz.2.2⟩)
  let C := 10*(B+1)+10*(A+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C*(|kernelMass|+1),by positivity,max T R,?_⟩
  intro s x x₁ x₂ hs h₁ h₂
  rw [←add_sub_add_right_eq_sub _ _ (W (profile q r) p),←hb.clipped_exact,←hb.clipped_exact,
    ←integral_sub (hb.clipped_int x₁ s) (hb.clipped_int x₂ s), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hb.clipped_int x₁ s).sub (hb.clipped_int x₂ s)).norm
    ((kernel_int x).const_mul (C*|x₁-x₂|)) ?_).trans ?_)
  · intro t
    simp only [Pi.sub_apply,Real.norm_eq_abs,clippedDiff,profile,G]
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    apply (add_le_add (ht ((le_max_left _ _).trans hs) h₁ h₂ t)
      (hr ((le_max_right _ _).trans hs) h₁ h₂ t)).trans
    unfold C
    exact le_of_eq (by ring)
  · rw [integral_const_mul, kernel_integral, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_add_one _).le) hc.le) (abs_nonneg _)

end Flux
end Split509

end
end
/-! ### Upstream module `Proof509/FluxLip.lean` -/

/-! ### Upstream module `Proof509/FluxRadius.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509
namespace Flux
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

variable {a c x t s v S C D : ℝ}

def e2 (s : ℝ) : ℝ := exp (2*s)

lemma e2_mono : Monotone e2 :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))

lemma e2_log (hc : 0 < c) : e2 (log c) = c^2 := by
  rw [e2, two_mul, exp_add, exp_log hc,sq]

lemma e2_radius (hc : 1 ≤ c) (hC : 0 < C) (h : |a - log c| * c^2 ≤ C) :
    |e2 a - c^2| ≤ 2*e2 C*C := by
  have hc' := zero_lt_one.trans_le hc
  have hr := e2_log hc'
  have hu := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hc (n:=2))).trans h
  have hA : e2 a ≤ e2 C * c^2 := by
    have hh := e2_mono (show a ≤ C + log c by linarith [(abs_le.mp hu).2])
    unfold e2 at hh
    rw [mul_add,exp_add] at hh
    rw [←hr]; exact hh
  have haux (u v : ℝ) : e2 u - e2 v ≤ 2*(u-v)*e2 u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*v-2*u)) (exp_pos (2*u)).le
    rw [exp_sub,div_mul_cancel₀ _ (exp_pos _).ne'] at h'
    unfold e2; linarith
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg c)).trans h
  have h₂ := (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg c)).trans h
  have hC' : 1 ≤ e2 C := one_le_exp_iff.mpr (by positivity)
  rw [abs_le]
  constructor
  · have hh := haux (log c) a
    rw [hr] at hh
    linarith [le_mul_of_one_le_left hC.le hC']
  by_cases ha : a ≤ log c
  · have hh := e2_mono ha
    rw [hr] at hh
    exact (sub_nonpos.mpr hh).trans (by unfold e2; positivity)
  have hh := haux a (log c)
  rw [hr] at hh
  linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (not_le.mp ha).le),
    mul_le_mul_of_nonneg_left h₁ (by unfold e2; positivity : 0 ≤ e2 C)]

lemma near_radii (hb : Balanced q r) :
    ∃ D > (0:ℝ), ∃ T : ℝ, ∀ {s v : ℝ}, T ≤ s → s ≤ v → ∀ {x t : ℝ},
    clippedDiff (profile q r) x s t ≠ clippedDiff (profile q r) x v t →
      e2 s - D ≤ x^2+t^2 ∧ x^2+t^2 ≤ e2 v + D := by
  obtain ⟨C,hC,h⟩ := hb.green_decay
  obtain ⟨R,hR⟩ := tail_norm (h.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 3)))
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    ((green_continuous q hb.radius).max slit_continuous).continuousOn
  let D := 2*e2 C*C + 2*e2 4*4
  have hD : 0 < D := by unfold D e2; positivity
  refine ⟨D,hD,T,?_⟩
  intro s v hT' hsv x t hd
  let z := xy x t
  change max (green q r z) s - max (slitGreen z) s ≠ max (green q r z) v - max (slitGreen z) v at hd
  have htop : s < max (green q r z) (slitGreen z) := by
    by_contra! hsmall
    rw [max_le_iff] at hsmall
    rw [max_eq_right hsmall.1,max_eq_right hsmall.2,max_eq_right (hsmall.1.trans hsv),
      max_eq_right (hsmall.2.trans hsv)] at hd
    exact hd (by ring)
  have hbot : min (green q r z) (slitGreen z) ≤ v := by
    by_contra! hlarge
    rw [lt_min_iff] at hlarge
    rw [max_eq_left (hsv.trans hlarge.1.le),max_eq_left (hsv.trans hlarge.2.le),
      max_eq_left hlarge.1.le,max_eq_left hlarge.2.le] at hd
    exact hd rfl
  have hzr : R < ‖z‖ := by
    by_contra! hzr
    have hv := hT z (by rwa [mem_closedBall,_root_.dist_zero_right])
    rw [Real.norm_eq_abs] at hv
    exact htop.not_ge ((le_abs_self _).trans (hv.trans hT'))
  obtain ⟨hg,hz⟩ := hR z hzr
  have h₁ := abs_le.mp (e2_radius (by linarith : 1 ≤ ‖z‖) hC hg)
  have h₂ := abs_le.mp (e2_radius (by linarith : 1 ≤ ‖z‖) (by norm_num : (0:ℝ)<4) (slit_decay z hz))
  have hs : ‖z‖ ^2 = x^2 + t^2 := by simpa [z] using xy_dist x t 0
  rw [← hs]
  have h₃ : 0 ≤ 2*e2 C*C := by unfold e2; positivity
  have h₄ : 0 ≤ 2*e2 4*4 := by unfold e2; positivity
  unfold D
  constructor
  · rcases lt_max_iff.mp htop with ha|ha <;> linarith [e2_mono ha.le]
  rcases min_le_iff.mp hbot with ha|ha <;> linarith [e2_mono ha]

lemma mismatch_cover {f : ℝ → ℝ} (hD : 0 < D)
    (h : ∀ t w, f t ≠ 0 → f w ≠ 0 → t^2 - w^2 ≤ D) :
    ∃ E : Set ℝ, IsCompact E ∧ volume.real E ≤ 4 * (D+1) ∧ ∀ t ∉ E, f t = 0 := by
  by_cases hn : ∀ t, f t = 0
  · exact ⟨∅,isCompact_empty, by simp; positivity,fun t _ => hn t⟩
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  let I := fun c => Icc (c-(D+1)) (c+(D+1))
  have hi (c : ℝ) : volume.real (I c) = 2*(D+1) := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  refine ⟨I |w| ∪ I (-|w|),isCompact_Icc.union isCompact_Icc,
    (measureReal_union_le _ _).trans (by rw [hi,hi];linarith),?_⟩
  intro t ht
  by_contra ht'
  have hu (a b : ℝ) (ha : f a ≠ 0) (hb : f b ≠ 0) : |a| ≤ |b| + (D+1) := by
    by_contra! h'
    have h'' : 1 ≤ |a| + |b| := by linarith [abs_nonneg b]
    have hi := le_mul_of_one_le_right (show 0 ≤ |a|-|b| by linarith) h''
    nlinarith [h a b ha hb,sq_abs a,sq_abs b]
  have h₁ := hu t w ht' hw
  have h₂ := hu w t hw ht'
  apply ht
  rcases le_total 0 t with hh|hh
  · rw [abs_of_nonneg hh] at h₁ h₂
    exact .inl ⟨by linarith, by linarith⟩
  rw [abs_of_nonpos hh] at h₁ h₂
  exact .inr ⟨by linarith, by linarith⟩

lemma e2_chain {f : ℝ → ℝ} (h : ∀ s v, S ≤ s → s ≤ v → e2 v - e2 s ≤ 1 →
    |f s-f v| ≤ C * (v-s)) (hs : S ≤ s) (hv : s ≤ v) : |f s-f v| ≤ C * (v-s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (e2 v - e2 s)
  induction n generalizing s with
  | zero =>
    exact h s v hs hv (by norm_num at hn; linarith)
  | succ n ih =>
    by_cases hsmall : e2 v - e2 s ≤ 1
    · exact h s v hs hv hsmall
    have hc : Continuous e2 := by unfold e2; fun_prop
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hv hc.continuousOn
      (show e2 s + 1 ∈ Icc (e2 s) (e2 v) from ⟨by linarith,by linarith⟩)
    have h1 := h s u hs hu.1 (by linarith)
    have h2 := ih (hs.trans hu.1) hu.2 (by push_cast at hn; linarith)
    exact (abs_sub_le (f s) (f u) (f v)).trans (by linarith)

lemma vertical_strong (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {s v : ℝ}, T ≤ s → T ≤ v → ∀ x : ℝ,
      |H (profile q r) p x s - H (profile q r) p x v| ≤ C * |s-v| := by
  obtain ⟨D,hD,T,h⟩ := near_radii hb
  let B := 2*D+1
  have hB : 0 < B := by unfold B; positivity
  let C := 8*(B+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,T,?_⟩
  intro s v hs hv x
  have hsmall (u w : ℝ) (hu : T ≤ u) (hw : u ≤ w) (he : e2 w - e2 u ≤ 1) :
      |H (profile q r) p x u - H (profile q r) p x w| ≤ C * (w-u) := by
    let f := fun t => clippedDiff (profile q r) x u t - clippedDiff (profile q r) x w t
    obtain ⟨E,hE,hvol,hoff⟩ := mismatch_cover (f:=f) hB (by
      intro a b ha hb'
      have h₁ := h hu hw (x:=x) (t:=a) (sub_ne_zero.mp ha)
      have h₂ := h hu hw (x:=x) (t:=b) (sub_ne_zero.mp hb')
      unfold B
      linarith)
    rw [←add_sub_add_right_eq_sub _ _ (W (profile q r) p),←hb.clipped_exact,←hb.clipped_exact,
      ←integral_sub (hb.clipped_int x u) (hb.clipped_int x w), ← Real.norm_eq_abs,
      ←setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
    refine (norm_setIntegral_le_of_norm_le_const (C:=2*|u-w|) hE.measure_lt_top ?_).trans ?_
    · intro t _
      dsimp only [f,clippedDiff]
      rw [Real.norm_eq_abs,sub_sub_sub_comm]
      apply (abs_sub _ _).trans
      rw [two_mul,max_comm _ u,max_comm _ w,max_comm (G x t) u,max_comm (G x t) w]
      exact add_le_add (abs_max_sub_max_le_abs _ _ _) (abs_max_sub_max_le_abs _ _ _)
    · apply (mul_le_mul_of_nonneg_left hvol (show 0 ≤ 2*|u-w| by positivity)).trans
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hw)]
      unfold C
      exact le_of_eq (by ring)
  rcases le_total s v with hu|hu
  · rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact e2_chain (f:=H (profile q r) p x) hsmall hs hu
  rw [abs_sub_comm (H _ _ _ _), abs_of_nonneg (sub_nonneg.mpr hu)]
  exact e2_chain (f:=H (profile q r) p x) hsmall hv hu

end Flux
open Flux
variable {q : ℂ[X]} {r : ℝ}

/-- On unit boxes at sufficiently large heights, the clipped potential has a
uniform Lipschitz bound in both variables. In the vertical direction, a change
of level affects only two short intervals, by the quadratic decay at infinity. -/
theorem Balanced.H_tail_lip2 (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ S > (0:ℝ), ∀ (x s : ℝ), S ≤ s →
    ∀ u ∈ closedBall (x,s) 1, ∀ v ∈ closedBall (x,s) 1,
      |H (profile q r) p u.1 u.2 - H (profile q r) p v.1 v.2| ≤
        C * |u.1-v.1| + C * |u.2-v.2| := by
  obtain ⟨A,hA,T,h₁⟩ := horizontal_H hb p
  obtain ⟨B,hB,R,h₂⟩ := vertical_strong hb p
  refine ⟨max A B, hA.trans_le (le_max_left _ _), max 1 (max T R + 1),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x s hs u hu v hv
  have hk (w : ℝ × ℝ) (h : w ∈ closedBall (x,s) 1) :
      |w.1-x| ≤ 1 ∧ max T R ≤ w.2 := by
    simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] at h
    exact ⟨h.1,by linarith [(abs_le.mp h.2).1,(le_max_right 1 (max T R + 1)).trans hs]⟩
  obtain ⟨hu₁,hu₂⟩ := hk u hu
  obtain ⟨hv₁,hv₂⟩ := hk v hv
  apply (abs_sub_le _ (H (profile q r) p v.1 u.2) _).trans
  refine add_le_add ((h₁ ((le_max_left _ _).trans hu₂) hu₁ hv₁).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) ?_
  have h := h₂ ((le_max_right _ _).trans hu₂) ((le_max_right _ _).trans hv₂) v.1
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end Split509

end
end
/-! ### Upstream module `Proof509/FluxPhi.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509.Weak

variable {q : ℂ[X]} {r : ℝ}

/-- The two side strips are beyond the horizontal support of the *derivative*
even after reflecting and smoothing at any radius less than one. -/
theorem side_Phi (hb : Balanced q r) (p : ℝ) :
    ∃ K : ℝ, 10 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ},
      Kernel k δ → δ < 1 → ∀ u : Pt, K * exp S ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ S+1 →
      dx (Phi q r p k) u = 0 ∧ ds (Phi q r p k) u = 0 := by
  obtain ⟨B,hB,h⟩ := hb.H_tail p
  refine ⟨B + exp 3 + 10, by linarith [exp_pos 3],?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  intro k δ hk hd u hx h0 hs
  have he (w : Pt) (hw : w ∈ closedBall u 1) :
      weight q r p w = - W (profile q r) p := by
    simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] at hw
    have hu : |u.1| ≤ |w.1|+1 := by
      have hh := abs_sub_abs_le_abs_sub u.1 w.1
      rw [abs_sub_comm u.1] at hh
      linarith [hw.1]
    have hz : exp (w.2+1) ≤ exp S * exp 3 := by
      rw [← exp_add, exp_le_exp]
      linarith [(abs_le.mp hw.2).2]
    have ht := le_mul_of_one_le_right (show 0 ≤ B+10 by positivity) (one_le_exp_iff.mpr hS)
    exact h _ _ (by linarith)
  have hl : ∀ a ∈ closedBall u 1, ∀ b ∈ closedBall u 1,
      |weight q r p a - weight q r p b| ≤ 0 * dist a b := by
    intro a ha b hb'
    simp [he a ha, he b hb']
  simpa only [abs_nonpos_iff] using hk.weight_ders hb h0 hd (le_refl 0) hl

/-- Uniform derivative control along the upper edge, independent of the mollifier. -/
theorem top_Phi (hb : Balanced q r) (p : ℝ) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ}, Kernel k δ → δ < 1 →
      ∀ u : Pt, S ≤ u.2 → |dx (Phi q r p k) u| ≤ C ∧ |ds (Phi q r p k) u| ≤ C := by
  obtain ⟨C,hC,T,hT,hl⟩ := hb.H_tail_lip2 p
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with S hS
  intro k δ hk hd u hu
  apply hk.weight_ders hb (by linarith) hd (by positivity)
  intro a ha b hb'
  refine (hl u.1 u.2 (hS.trans hu) a ha b hb').trans ?_
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  linarith [mul_le_mul_of_nonneg_left (le_max_left |a.1-b.1| |a.2-b.2|) hC.le,
    mul_le_mul_of_nonneg_left (le_max_right |a.1-b.1| |a.2-b.2|) hC.le]

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/FluxBoxes.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
noncomputable section
namespace Split509.Weak

private def box (a b c d B : ℝ) : Test :=
  (Icc a b ×ˢ Icc c d).indicator (fun _ => B)

private lemma box_nonneg (a b c d : ℝ) {B : ℝ} (hB : 0 ≤ B) (u : Pt) :
    0 ≤ box a b c d B u := indicator_nonneg (fun _ _ => hB) _

private lemma box_int (a b c d B : ℝ) : Integrable (box a b c d B) := by
  exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

private lemma box_eval {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (B : ℝ) :
    (∫ u, box a b c d B u) = (b-a)*(d-c)*B := by
  rw [box,integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
    smul_eq_mul,Measure.volume_eq_prod,Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc a b) * volume.real (Icc c d) * B = _
  rw [Real.volume_real_Icc_of_le hab,Real.volume_real_Icc_of_le hcd]

private lemma box_mid {K B S : ℝ} (hK : 1 ≤ K) (hB : 0 < B) (hS : 1 ≤ S) :
    ((2*(K * exp S) - -(2*(K * exp S)))*(S+1-0)) * (B/(K*exp S)^2) ≤ 16*B/S := by
  have hk := zero_lt_one.trans_le hK
  have hs := zero_lt_one.trans_le hS
  have hu : S^2/2 ≤ exp S := by simpa using Real.pow_div_factorial_le_exp S hs.le 2
  have h : (S+1)*S ≤ 4*(K*exp S) := by
    nlinarith [le_mul_of_one_le_left (exp_pos S).le hK]
  field_simp
  nlinarith

theorem error_majorant {p K B S : ℝ} (hK : 1 ≤ K) (hB : 0 < B) (hS : 1 ≤ S) :
    ∃ J : Test, Integrable J upperVolume ∧ (∫ u, J u ∂upperVolume) ≤ (100*B*(1+K))/S ∧
    ∀ u : Pt, 0 ≤ u.2 → 0 ≤ J u ∧
      (‖u-(p,0)‖ ≤ 2/S → B*S ≤ J u) ∧
      (|u.1| ≤ 2*(K * exp S) → u.2 ≤ S+1 → B/(K * exp S)^2 ≤ J u) ∧
      (|u.1| ≤ K * exp S → S ≤ u.2 → u.2 ≤ S+1 → B/(exp S * S) ≤ J u) := by
  let R := K * exp S
  let J₁ := box (p-2/S) (p+2/S) 0 (2/S) (B*S)
  let J₂ := box (-(2*R)) (2*R) 0 (S+1) (B/R^2)
  let J₃ := box (-R) R S (S+1) (B/(exp S * S))
  have hk := zero_lt_one.trans_le hK
  have hs := zero_lt_one.trans_le hS
  have hr : 0 < R := by unfold R; positivity
  have h₁ (u : Pt) : 0 ≤ J₁ u := box_nonneg _ _ _ _ (by positivity) _
  have h₂ (u : Pt) : 0 ≤ J₂ u := box_nonneg _ _ _ _ (by positivity) _
  have h₃ (u : Pt) : 0 ≤ J₃ u := box_nonneg _ _ _ _ (by positivity) _
  have hi₁ : Integrable J₁ := box_int _ _ _ _ _
  have hi₂ : Integrable J₂ := box_int _ _ _ _ _
  have hi₃ : Integrable J₃ := box_int _ _ _ _ _
  have hi := (hi₁.add hi₂).add hi₃
  have hle : upperVolume ≤ volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨J₁ + J₂ + J₃, hi.mono_measure hle,?_,?_⟩
  · have hnn : 0 ≤ᵐ[volume] J₁ + J₂ + J₃ :=
      Eventually.of_forall fun u => add_nonneg (add_nonneg (h₁ u) (h₂ u)) (h₃ u)
    apply (integral_mono_measure hle hnn hi).trans
    have e₁ : (∫ u, J₁ u) = 8*B/S := by
      unfold J₁
      rw [box_eval (by linarith [show 0 < 2/S by positivity]) (by positivity)]
      field_simp; ring
    have e₂ : (∫ u, J₂ u) ≤ 16*B/S := by
      unfold J₂
      rw [box_eval (by linarith) (by linarith)]
      exact box_mid hK hB hS
    have e₃ : (∫ u, J₃ u) = 2*K*B/S := by
      unfold J₃ R
      rw [box_eval (by linarith [show 0 < K * exp S by positivity]) (by linarith)]
      field_simp; ring
    rw [integral_add' (hi₁.add hi₂) hi₃,integral_add' hi₁ hi₂,e₁,e₃]
    refine (add_le_add_left (add_le_add_right e₂ _) _).trans ?_
    field_simp
    nlinarith [mul_pos hB hk]
  intro u hu
  simp only [Pi.add_apply]
  refine ⟨add_nonneg (add_nonneg (h₁ u) (h₂ u)) (h₃ u),?_,?_,?_⟩
  · intro hn
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,max_le_iff,
      abs_le] at hn
    have h : J₁ u = B*S := indicator_of_mem
      (show u ∈ Icc (p-2/S) (p+2/S) ×ˢ Icc 0 (2/S) from
        ⟨⟨by linarith [hn.1.1],by linarith [hn.1.2]⟩,hu,hn.2.2⟩) _
    linarith [h₂ u,h₃ u]
  · intro hx hv
    have h : J₂ u = B/R^2 := indicator_of_mem
      (show u ∈ Icc (-(2*R)) (2*R) ×ˢ Icc 0 (S+1) from ⟨abs_le.mp hx,hu,hv⟩) _
    change B / R^2 ≤ _
    linarith [h₁ u,h₃ u]
  · intro hx ht hv
    have h : J₃ u = B/(exp S * S) := indicator_of_mem
      (show u ∈ Icc (-R) R ×ˢ Icc S (S+1) from ⟨abs_le.mp hx,ht,hv⟩) _
    linarith [h₁ u,h₂ u]

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/FluxExhaust.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509.Weak

variable {q : ℂ[X]} {r p : ℝ}

/-- No relation among the chosen cutoff shapes is required from one
radius to the next. The plateau and the fixed Lipschitz bound suffice. -/
theorem energy_of_exhaust (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {K C D : ℝ} (hK : 1 ≤ K) (hC : 0 < C)
    (h : ∀ᶠ S : ℝ in atTop, ∃ χ : Test, Exhaust p K C S χ ∧
      (∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ D/S) :
    (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2) ≤ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let S := fun n : ℕ => (n:ℝ) + N
  have ht : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlarge (n : ℕ) : N ≤ S n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose χ hχ herr using fun n => hN _ (hlarge n)
  have he (u : Pt) (hu : u ≠ (p,0)) : Tendsto (fun n => χ n u) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have ht' : Tendsto (fun n => 2 / S n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ht
    filter_upwards [ht'.eventually (ge_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hu))),
      ht.eventually (eventually_ge_atTop |u.1|),ht.eventually (eventually_ge_atTop |u.2|)]
      with n h₁ h₂ h₃
    exact ((hχ n).core u h₁ (h₂.trans ((by linarith [add_one_le_exp (S n)] : S n ≤ exp (S n)).trans
      (le_mul_of_one_le_left (exp_pos _).le hK))) h₃).symm
  have hlim := physical_limit hb hp hp' hs (χ:=χ) (fun n => (hχ n).smooth)
    (fun n => (hχ n).compact) (fun n u => by rw [abs_of_nonneg ((hχ n).nonneg u)]; exact (hχ n).le_one u)
    ⟨C,hC,fun n => (hχ n).lip⟩ he
  have hsmall : Tendsto (fun n => D / S n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ht
  exact le_of_tendsto_of_tendsto hlim hsmall (Eventually.of_forall herr)

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/Curtain.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}

lemma d_inf (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (show ContDiff ℝ (∞+1) f by simpa using hf).deriv'

lemma hder (hf : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by simp) _).hasDerivAt

lemma dflat {v : ℝ} (he : f =ᶠ[𝓝 x] fun _ => v) :
    deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  rw [he.deriv_eq, he.deriv.deriv_eq]
  simp

lemma ramp_c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

lemma ramp_b : ∃ B > 0, ∀ x, |deriv smoothTransition x| ≤ B ∧
    |deriv (deriv smoothTransition) x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (d_inf ramp_c).continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (d_inf (d_inf ramp_c)).continuous.continuousOn
  refine ⟨|B|+|D|+1,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · simp only [Real.norm_eq_abs] at hB hD
    exact ⟨(hB _ hx).trans (by linarith [le_abs_self B,abs_nonneg D]),
      (hD _ hx).trans (by linarith [le_abs_self D,abs_nonneg B])⟩
  have he : ∃ v, smoothTransition =ᶠ[𝓝 x] fun _ => (v : ℝ) := by
    rcases not_and_or.mp hx with ha|ha
    · exact ⟨0,(gt_mem_nhds (not_le.mp ha) : Iio (0:ℝ) ∈ 𝓝 x).mono
        (fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy))⟩
    exact ⟨1,(lt_mem_nhds (not_le.mp ha) : Ioi (1:ℝ) ∈ 𝓝 x).mono
        (fun _ hy => smoothTransition.one_of_one_le (le_of_lt hy))⟩
  obtain ⟨_,he⟩ := he
  rw [(dflat he).1,(dflat he).2,abs_zero]
  constructor <;> positivity

def strip (c x : ℝ) : ℝ := smoothTransition (c+1-x)+smoothTransition (c+1+x)-1

lemma strip_smooth (c : ℝ) : ContDiff ℝ ∞ (strip c) :=
  ((ramp_c.comp (f := fun x => c+1-x) (by fun_prop)).add
    (ramp_c.comp (f := fun x => c+1+x) (by fun_prop))).sub contDiff_const

lemma strip_one (h : |x| ≤ c) : strip c x = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [strip,smoothTransition.one_of_one_le (by linarith),smoothTransition.one_of_one_le
    (by linarith)]
  norm_num

lemma strip_zero (hc : 0 ≤ c) (h : c+1 ≤ |x|) : strip c x = 0 := by
  unfold strip
  rcases le_abs.mp h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.one_of_one_le (by linarith)];ring
  rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)];ring

lemma strip_range (hc : 0 ≤ c) (x : ℝ) : 0 ≤ strip c x ∧ strip c x ≤ 1 := by
  unfold strip
  constructor
  · rcases le_total 0 x with h|h
    · linarith [smoothTransition.one_of_one_le (show 1 ≤ c+1+x by linarith),
        smoothTransition.nonneg (c+1-x)]
    linarith [smoothTransition.one_of_one_le (show 1 ≤ c+1-x by linarith),
      smoothTransition.nonneg (c+1+x)]
  linarith [smoothTransition.le_one (c+1+x),smoothTransition.le_one (c+1-x)]

lemma strip_d (c : ℝ) : deriv (strip c) = fun x =>
    -deriv smoothTransition (c+1-x)+deriv smoothTransition (c+1+x) := by
  ext x
  have h := ((hder ramp_c _).comp x ((hasDerivAt_id' x).const_sub (c+1))).add
    ((hder ramp_c _).comp x ((hasDerivAt_id' x).const_add (c+1)))
  unfold strip
  simpa only [Pi.add_apply,mul_neg_one,mul_one,Function.comp_def] using (h.sub_const 1).deriv

lemma strip_dd (c x : ℝ) : deriv (deriv (strip c)) x =
    deriv (deriv smoothTransition) (c+1-x)+deriv (deriv smoothTransition) (c+1+x) := by
  rw [strip_d]
  have h := ((hder (d_inf ramp_c) _).comp x ((hasDerivAt_id' x).const_sub (c+1))).neg.add
    ((hder (d_inf ramp_c) _).comp x ((hasDerivAt_id' x).const_add (c+1)))
  simpa only [Pi.add_def,Pi.neg_def,mul_neg_one,neg_neg,mul_one,Function.comp_def] using h.deriv

lemma strip_b : ∃ B ≥ 1, ∀ c x, |deriv (strip c) x| ≤ B ∧
    |deriv (deriv (strip c)) x| ≤ B := by
  obtain ⟨B,hB,hu⟩ := ramp_b
  refine ⟨B+B+1,by linarith,fun c x => ?_⟩
  rw [strip_dd,strip_d]
  constructor
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [(hu (c+1-x)).1,(hu (c+1+x)).1])
  exact (abs_add_le _ _).trans (by linarith [(hu (c+1-x)).2,(hu (c+1+x)).2])

def window (p a c x : ℝ) : ℝ := strip c (a*(x-p))

lemma window_smooth (p a c : ℝ) : ContDiff ℝ ∞ (window p a c) :=
  (strip_smooth c).comp (f := fun x => a*(x-p)) (by fun_prop)

lemma window_d (p a c : ℝ) : deriv (window p a c) =
    fun x => deriv (strip c) (a*(x-p)) * a := by
  ext x
  have h := (hder (strip_smooth c) _).comp x (((hasDerivAt_id' x).sub_const p).const_mul a)
  unfold window
  simpa only [Function.comp_def,mul_one] using h.deriv

lemma window_dd (p a c x : ℝ) : deriv (deriv (window p a c)) x =
    deriv (deriv (strip c)) (a*(x-p)) * a^2 := by
  rw [window_d]
  have h := (hder (d_inf (strip_smooth c)) _).comp x (((hasDerivAt_id' x).sub_const p).const_mul a)
  simpa only [Function.comp_def,mul_one,mul_assoc,sq] using (h.mul_const a).deriv

lemma window_flat (h : |a*(x-p)| < c) : deriv (window p a c) x = 0 ∧
    deriv (deriv (window p a c)) x = 0 := by
  refine dflat (v := 1) ?_
  have hA : Continuous (fun x => |a*(x-p)|) := by fun_prop
  filter_upwards [hA.continuousAt.eventually (gt_mem_nhds h)] with u hu
  exact strip_one hu.le

lemma window_b (ha : 0 ≤ a)
    (hb : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (p c x : ℝ) :
    |deriv (window p a c) x| ≤ B*a ∧ |deriv (deriv (window p a c)) x| ≤ B*a^2 := by
  rw [window_dd,window_d,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg a)]
  exact ⟨mul_le_mul_of_nonneg_right (hb _ _).1 ha,mul_le_mul_of_nonneg_right
    (hb _ _).2 (sq_nonneg _)⟩

lemma window_lip (hb : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (c s t : ℝ) : |window 0 1 c s-window 0 1 c t| ≤ B * |s-t| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (convex_univ).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (window_smooth 0 1 c).differentiable (by simp) x)
    (fun x _ => by simpa only [Real.norm_eq_abs,mul_one] using
      (window_b zero_le_one hb 0 c x).1) (mem_univ t) (mem_univ s)

end Curtain
end Split509.Weak

end
end
/-! ### Upstream module `Proof509/CurtainJet.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
variable {g : ℝ → ℝ} {w h : Test} {u : Pt}

def rect (f g : ℝ → ℝ) : Test := fun u => f u.1 * g u.2

lemma rect_c (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (rect f g) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

lemma rect_x (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (rect f g) = rect (deriv f) g := by
  ext ⟨x,s⟩
  exact (dx_eq ((rect_c hf hg).differentiable (by simp)) x s).unique
    ((hder hf x).mul_const (g s))

lemma rect_s (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ds (rect f g) = rect f (deriv g) := by
  ext ⟨x,s⟩
  exact (ds_eq ((rect_c hf hg).differentiable (by simp)) x s).unique
    ((hder hg s).const_mul (f x))

lemma sub_x (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h) :
    dx (w-h) = dx w-dx h := by
  ext ⟨x,s⟩
  exact (dx_eq ((hw.sub hh).differentiable (by simp)) x s).unique
    ((dx_eq (hw.differentiable (by simp)) x s).sub (dx_eq (hh.differentiable (by simp)) x s))

lemma sub_s (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h) :
    ds (w-h) = ds w-ds h := by
  ext ⟨x,s⟩
  exact (ds_eq ((hw.sub hh).differentiable (by simp)) x s).unique
    ((ds_eq (hw.differentiable (by simp)) x s).sub (ds_eq (hh.differentiable (by simp)) x s))

def zeroJet (w : Test) (u : Pt) :=
  dx w u = 0 ∧ ds w u = 0 ∧ dx (dx w) u = 0 ∧ dx (ds w) u = 0 ∧ ds (ds w) u = 0

def jetBound (w : Test) (u : Pt) (C a b : ℝ) :=
  |dx w u| ≤ C*a ∧ |ds w u| ≤ C*b ∧ |dx (dx w) u| ≤ C*a^2 ∧
  |dx (ds w) u| ≤ C*a*b ∧ |ds (ds w) u| ≤ C*b^2

lemma zero_jet {v : ℝ} (he : w =ᶠ[𝓝 u] fun _ => v) : zeroJet w u := by
  have hx : dx w =ᶠ[𝓝 u] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with a ha
    rw [dx,ha];simp
  have hs : ds w =ᶠ[𝓝 u] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with a ha
    rw [ds,ha];simp
  refine ⟨hx.eq_of_nhds, hs.eq_of_nhds,?_,?_,?_⟩
  · rw [dx,hx.fderiv_eq]; simp
  · rw [dx,hs.fderiv_eq]; simp
  · rw [ds,hs.fderiv_eq]; simp

lemma jet_sub_zero (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zw : zeroJet w u) (zh : zeroJet h u) : zeroJet (w-h) u := by
  obtain ⟨a,b,c,d,e⟩ := zw
  obtain ⟨A,B,C,D,E⟩ := zh
  simp only [zeroJet,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    a,b,c,d,e,A,B,C,D,E,sub_zero,and_self]

lemma jet_sub_right (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zh : zeroJet h u) (bw : jetBound w u C a b) : jetBound (w-h) u C a b := by
  obtain ⟨i,j,k,l,m⟩ := zh
  simpa only [jetBound,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    i,j,k,l,m,sub_zero] using bw

lemma jet_sub_left (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zw : zeroJet w u) (bh : jetBound h u C a b) : jetBound (w-h) u C a b := by
  obtain ⟨i,j,k,l,m⟩ := zw
  simpa only [jetBound,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    i,j,k,l,m,zero_sub,abs_neg] using bh

def box (p a b c : ℝ) := rect (window p a 1) (window 0 b c)

lemma box_c (p a b c : ℝ) : ContDiff ℝ ∞ (box p a b c) :=
  rect_c (window_smooth _ _ _) (window_smooth _ _ _)

lemma box_b (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (p : ℝ) (u : Pt) : jetBound (box p a b c) u (B^2) a b := by
  have hf := window_smooth p a 1
  have hg := window_smooth 0 b c
  simp only [jetBound,box,rect_x hf hg,rect_s hf hg,rect_x (d_inf hf) hg,
    rect_x hf (d_inf hg),rect_s hf (d_inf hg),rect,abs_mul]
  have hx : |window p a 1 u.1| ≤ B*1 := by
    obtain ⟨hn,h⟩ := strip_range zero_le_one (a*(u.1-p))
    rw [window,abs_of_nonneg hn,mul_one];exact h.trans hB
  have hy : |window 0 b c u.2| ≤ B*1 := by
    obtain ⟨hn,h⟩ := strip_range hc (b*(u.2-0))
    rw [window,abs_of_nonneg hn,mul_one];exact h.trans hB
  obtain ⟨h₁,h₂⟩ := window_b ha hu p 1 u.1
  obtain ⟨h₃,h₄⟩ := window_b hb hu 0 c u.2
  have ht {x y a b : ℝ} (h : |x| ≤ B*a) (h' : |y| ≤ B*b) :
      |x| * |y| ≤ B^2*a*b := by
    calc
      _ ≤ B*a*(B*b) := mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
      _ = _ := by ring
  exact ⟨by simpa only [mul_one] using ht h₁ hy,by simpa only [mul_one] using ht hx h₃,
    by simpa only [mul_one] using ht h₂ hy,ht h₁ h₃,by simpa only [mul_one] using ht hx h₄⟩

lemma box_range (hc : 0 ≤ c) (p a b : ℝ) (u : Pt) :
    0 ≤ box p a b c u ∧ box p a b c u ≤ 1 := by
  obtain ⟨hl,hu⟩ := strip_range zero_le_one (a*(u.1-p))
  obtain ⟨hl',hu'⟩ := strip_range hc (b*(u.2-0))
  exact ⟨mul_nonneg hl hl',(mul_le_one₀ hu hl' hu')⟩

lemma box_inside (h : |a*(u.1-p)| ≤ 1) (h' : |b*u.2| ≤ c) :
    box p a b c u = 1 := by
  rw [box,rect,window,window,sub_zero,strip_one h,strip_one h',one_mul]

lemma box_outside (hc : 0 ≤ c) (h : 2 ≤ |a*(u.1-p)| ∨ c+1 ≤ |b*u.2|) :
    box p a b c u = 0 := by
  rw [box,rect,window,window,sub_zero]
  rcases h with h|h
  · rw [strip_zero zero_le_one (show 1+1 ≤ |a*(u.1-p)| by linarith),zero_mul]
  rw [strip_zero hc h,mul_zero]

lemma box_edge (hc : 0 < c) (p a b x : ℝ) : ds (box p a b c) (x,0) = 0 := by
  rw [box,rect_s (window_smooth _ _ _) (window_smooth _ _ _),rect]
  have h := (window_flat (a := b) (p := 0) (x := 0)
    (show |b*(0-0)| < c by simpa using hc)).1
  change _ * deriv (window 0 b c) 0 = 0
  rw [h,mul_zero]

lemma box_dx_flat (h : |a*(u.1-p)| < 1) :
    dx (box p a b c) u = 0 ∧ dx (dx (box p a b c)) u = 0 ∧ dx (ds (box p a b c)) u = 0 := by
  have hf := window_smooth p a 1
  have hg := window_smooth 0 b c
  obtain ⟨h₁,h₂⟩ := window_flat h
  simp only [box,rect_x hf hg,rect_s hf hg,rect_x (d_inf hf) hg,rect_x hf (d_inf hg),
    rect,h₁,h₂,zero_mul,and_self]

end Curtain
end Split509.Weak

end
end
/-! ### Upstream module `Proof509/CurtainWall.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
variable {g : ℝ → ℝ} {w h : Test} {u : Pt}

def large (R S : ℝ) := Split509.Weak.Curtain.box 0 R⁻¹ 1 S
def hole (p S : ℝ) := Split509.Weak.Curtain.box p S S 1
def wall (p R S : ℝ) := large R S - hole p S

lemma wall_c (p R S : ℝ) : ContDiff ℝ ∞ (wall p R S) :=
  (box_c _ _ _ _).sub (box_c _ _ _ _)

lemma gap_norm (u : Pt) (p : ℝ) : ‖u-(p,0)‖ = max |u.1-p| |u.2| := by
  simp [Prod.norm_def]

lemma large_one (hR : 0 < R) (hx : |u.1| ≤ R) (hy : |u.2| ≤ S) :
    large R S u = 1 := by
  refine box_inside ?_ (by simpa using hy)
  rw [sub_zero, abs_mul,abs_of_pos (inv_pos.mpr hR),inv_mul_le_iff₀ hR,mul_one]
  exact hx

lemma large_zero (hR : 0 < R) (hS : 0 ≤ S) (h : 2*R ≤ |u.1| ∨ S+1 ≤ |u.2|) :
    large R S u = 0 := by
  apply box_outside hS
  rw [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hR),le_inv_mul_iff₀ hR,one_mul,mul_comm R]
  exact h

lemma hole_one (hS : 0 < S) (h : ‖u-(p,0)‖ ≤ 1/S) : hole p S u = 1 := by
  rw [gap_norm,max_le_iff] at h
  refine box_inside ?_ ?_ <;> rw [abs_mul,abs_of_pos hS,mul_comm]
  · exact (le_div_iff₀ hS).mp h.1
  · exact (le_div_iff₀ hS).mp h.2

lemma hole_zero (hS : 0 < S) (h : 2/S ≤ ‖u-(p,0)‖) : hole p S u = 0 := by
  apply box_outside zero_le_one
  rw [abs_mul,abs_mul,abs_of_pos hS,show (1:ℝ)+1 = 2 by norm_num]
  rw [gap_norm,le_max_iff] at h
  exact h.imp (fun a => by rw [mul_comm];exact (div_le_iff₀ hS).mp a)
    (fun a => by rw [mul_comm];exact (div_le_iff₀ hS).mp a)

lemma small_box (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S)
    (h : ‖u-(p,0)‖ ≤ 2/S) : |u.1| < R ∧ |u.2| < S := by
  rw [gap_norm,max_le_iff] at h
  have hh : 2/S ≤ 1 := (div_le_one (by linarith)).mpr hS
  exact ⟨by linarith [abs_sub_abs_le_abs_sub u.1 p,h.1],by linarith [h.2]⟩

lemma large_eq_one (hR : 0 < R) (hx : |u.1| < R) (hy : |u.2| < S) :
    large R S =ᶠ[𝓝 u] fun _ => 1 := by
  filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds hx),
    continuousAt_snd.abs.eventually (gt_mem_nhds hy)] with v hv hw
  exact large_one hR hv.le hw.le

lemma large_eq_zero (hR : 0 < R) (hS : 0 ≤ S)
    (h : 2*R < |u.1| ∨ S+1 < |u.2|) : large R S =ᶠ[𝓝 u] fun _ => 0 := by
  rcases h with hx|hy
  · filter_upwards [continuousAt_fst.abs.eventually (lt_mem_nhds hx)] with v hv
    exact large_zero hR hS (.inl hv.le)
  filter_upwards [continuousAt_snd.abs.eventually (lt_mem_nhds hy)] with v hv
  exact large_zero hR hS (.inr hv.le)

lemma hole_eq_zero (hS : 0 < S) (h : 2/S < ‖u-(p,0)‖) :
    hole p S =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [(continuousAt_id.sub continuousAt_const).norm.eventually
    (lt_mem_nhds h)] with v hv
  exact hole_zero hS hv.le

lemma wall_eq_zero (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S)
    (h : ‖u-(p,0)‖ < 1/S) : wall p R S =ᶠ[𝓝 u] fun _ => 0 := by
  have hh : 0 < S := by linarith
  obtain ⟨hx,hy⟩ := small_box hp hR hS (h.le.trans
    (div_le_div_of_nonneg_right (by norm_num) hh.le))
  filter_upwards [large_eq_one (by linarith : 0 < R) hx hy,
    (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds h)] with v hv hw
  rw [wall,Pi.sub_apply,hole_one (u := v) hh hw.le,hv,sub_self]

lemma wall_range (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) (u : Pt) :
    0 ≤ wall p R S u ∧ wall p R S u ≤ 1 := by
  obtain ⟨hl,hu⟩ : 0 ≤ large R S u ∧ large R S u ≤ 1 :=
    box_range (by linarith : 0 ≤ S) _ _ _ _
  obtain ⟨hl',hu'⟩ : 0 ≤ hole p S u ∧ hole p S u ≤ 1 := box_range zero_le_one _ _ _ _
  rw [wall,Pi.sub_apply]
  refine ⟨sub_nonneg.mpr ?_,by linarith⟩
  rcases le_total (2/S) ‖u-(p,0)‖ with h|h
  · rw [hole_zero (by linarith : 0 < S) h];exact hl
  obtain ⟨hx,hy⟩ := small_box hp hR hS h
  rw [large_one (by linarith : 0 < R) hx.le hy.le]
  exact hu'

lemma wall_pole (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) :
    (p,0) ∉ tsupport (wall p R S) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  exact wall_eq_zero hp hR hS (by rw [sub_self,norm_zero];exact one_div_pos.mpr (by linarith))

lemma wall_compact (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) :
    HasCompactSupport (wall p R S) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Pt) (2*R+S+1))
  intro u hu
  rw [mem_closedBall,_root_.dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_contra! h
  have ha : 2*R < |u.1| ∨ S+1 < |u.2| := by
    rcases lt_max_iff.mp h with h|h
    · exact .inl (by linarith)
    exact .inr (by linarith)
  have he : 2/S ≤ ‖u-(p,0)‖ := by
    by_contra! hh
    obtain ⟨hx,hy⟩ := small_box hp hR hS hh.le
    rcases ha with h|h <;> linarith
  exact hu (by rw [wall,Pi.sub_apply,(large_eq_zero (by linarith : 0 < R)
    (by linarith : 0 ≤ S) ha).eq_of_nhds,hole_zero (by linarith : 0 < S) he,sub_self])

lemma wall_core (hR : 3 ≤ R) (hS : 2 ≤ S) (h : 2/S ≤ ‖u-(p,0)‖)
    (hx : |u.1| ≤ R) (hy : |u.2| ≤ S) : wall p R S u = 1 := by
  rw [wall,Pi.sub_apply,large_one (by linarith : 0 < R) hx hy,
    hole_zero (by linarith : 0 < S) h,sub_zero]

lemma wall_edge (p R x : ℝ) (hS : 2 ≤ S) : ds (wall p R S) (x,0) = 0 := by
  rw [wall,large,hole,sub_s (box_c _ _ _ _) (box_c _ _ _ _),Pi.sub_apply,
    box_edge (by linarith : 0 < S),box_edge zero_lt_one,sub_zero]

lemma wall_lip (hp : |p| < 2) (hS : 2 ≤ S) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (R x s t : ℝ) (hx : 3 ≤ |x| ∨ 3 ≤ min s t) :
    |wall p R S (x,s)-wall p R S (x,t)| ≤ B^2 * |s-t| := by
  have he (y : ℝ) (hy : 3 ≤ |x| ∨ 3 ≤ y) : hole p S (x,y) = 0 := by
    apply hole_zero (by linarith)
    by_contra! h
    obtain ⟨h₁,_⟩ := small_box hp (R := 3) le_rfl hS h.le
    change |x| < 3 at h₁
    have hc : 2/S ≤ 1 := (div_le_one (by linarith)).mpr hS
    rw [gap_norm] at h
    have ht : |y| < 1 := (le_max_right _ _).trans_lt (h.trans_le hc)
    exact hy.elim h₁.not_ge (fun h => by linarith [le_abs_self y])
  rw [wall, Pi.sub_apply,Pi.sub_apply,he s (hx.imp_right (fun h => (le_min_iff.mp h).1)),
    he t (hx.imp_right (fun h => (le_min_iff.mp h).2)),sub_zero,sub_zero,
    large,Split509.Weak.Curtain.box,rect,rect]

  simp only [← mul_sub, abs_mul]
  have hw : |window 0 R⁻¹ 1 x| ≤ 1 := by
    obtain ⟨hl,hu⟩ := strip_range zero_le_one (R⁻¹*(x-0))
    rw [window,abs_of_nonneg hl];exact hu
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ((window_lip hu S s t).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)))

end Curtain
end Split509.Weak

end
end
/-! ### Upstream module `Proof509/CurtainExhaust.lean` -/

section

open _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
lemma wall_layers (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (u : Pt) (hs : 0 ≤ u.2) : zeroJet (wall p R S) u ∨
    (1/S ≤ ‖u-(p,0)‖ ∧ ‖u-(p,0)‖ ≤ 2/S ∧
      |dx (wall p R S) u| ≤ B^2*S ∧ |ds (wall p R S) u| ≤ B^2*S ∧
      |dx (dx (wall p R S)) u| ≤ B^2*S^2 ∧ |dx (ds (wall p R S)) u| ≤ B^2*S^2 ∧
      |ds (ds (wall p R S)) u| ≤ B^2*S^2) ∨
    (R ≤ |u.1| ∧ |u.1| ≤ 2*R ∧ u.2 ≤ S+1 ∧ |dx (wall p R S) u| ≤ B^2/R ∧
      |ds (wall p R S) u| ≤ B^2 ∧ |dx (dx (wall p R S)) u| ≤ B^2/R^2 ∧
      |dx (ds (wall p R S)) u| ≤ B^2/R ∧ |ds (ds (wall p R S)) u| ≤ B^2) ∨
    (|u.1| ≤ R ∧ S ≤ u.2 ∧ u.2 ≤ S+1 ∧ dx (wall p R S) u = 0 ∧
      |ds (wall p R S) u| ≤ B^2 ∧ dx (dx (wall p R S)) u = 0 ∧
      dx (ds (wall p R S)) u = 0 ∧ |ds (ds (wall p R S)) u| ≤ B^2) := by
  have hr : 0 < R := by linarith
  have hσ : 0 < S := by linarith
  have hc : ContDiff ℝ ∞ (large R S) := box_c _ _ _ _
  have hd : ContDiff ℝ ∞ (hole p S) := box_c _ _ _ _
  rcases lt_or_ge ‖u-(p,0)‖ (1/S) with h|h
  · exact .inl (zero_jet (wall_eq_zero hp hR hS h))
  rcases le_or_gt ‖u-(p,0)‖ (2/S) with hn|hn
  · obtain ⟨hx,hy⟩ := small_box hp hR hS hn
    have hz := zero_jet (large_eq_one hr hx hy)
    have ht : jetBound (wall p R S) u (B^2) S S :=
      jet_sub_left hc hd hz (box_b hσ.le hσ.le zero_le_one hB hu p u)
    exact .inr (.inl ⟨h,hn,ht.1,ht.2.1,ht.2.2.1,by simpa only [mul_assoc,sq] using
      ht.2.2.2.1,ht.2.2.2.2⟩)
  have hz := zero_jet (hole_eq_zero hσ hn)
  by_cases ho : 2*R < |u.1| ∨ S+1 < |u.2|
  · exact .inl (jet_sub_zero hc hd (zero_jet (large_eq_zero hr hσ.le ho)) hz)
  push Not at ho
  obtain ⟨hx,hy⟩ := ho
  have hτ : u.2 ≤ S+1 := (le_abs_self _).trans hy
  have ht : jetBound (wall p R S) u (B^2) R⁻¹ 1 :=
    jet_sub_right hc hd hz (box_b (inv_pos.mpr hr).le zero_le_one hσ.le hB hu 0 u)
  simp only [jetBound,mul_one,one_pow,inv_pow,←div_eq_mul_inv] at ht
  rcases le_or_gt R |u.1| with ha|ha
  · exact .inr (.inr (.inl ⟨ha,hx,hτ,ht⟩))
  rcases lt_or_ge u.2 S with hy'|hy'
  · exact .inl (jet_sub_zero hc hd (zero_jet
      (large_eq_one hr ha (by rwa [abs_of_nonneg hs]))) hz)
  have he : |R⁻¹*(u.1-0)| < 1 := by
    rwa [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]
  obtain ⟨ha₁,ha₂,ha₃⟩ := box_dx_flat (b := 1) (c := S) (u := u) he
  refine .inr (.inr (.inr ⟨ha.le,hy',hτ,?_,ht.2.1,?_,?_,ht.2.2.2.2⟩))
  · rw [wall,sub_x hc hd,Pi.sub_apply,hz.1,sub_zero];exact ha₁
  · rw [wall,sub_x hc hd,sub_x (dx_inf hc) (dx_inf hd),Pi.sub_apply,
      hz.2.2.1,sub_zero];exact ha₂
  rw [wall,sub_s hc hd,sub_x (ds_inf hc) (ds_inf hd),Pi.sub_apply,
      hz.2.2.2.1,sub_zero];exact ha₃

end Curtain

/-- Smooth compact exhaustion adapted to the pole and the two tails. -/
theorem exists_exhaust {p : ℝ} (hp : -2 < p) (hp' : p < 2) {K:ℝ} (hK : 1 ≤ K) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∃ χ : Test, Exhaust p K C S χ := by
  obtain ⟨B,hB,hu⟩ := Curtain.strip_b
  have h : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  refine ⟨B^2,by nlinarith,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with S hS
  have hR : 3 ≤ K*exp S := by
    exact (show 3 ≤ exp S by linarith [add_one_le_exp S]).trans
      (le_mul_of_one_le_left (exp_pos S).le hK)
  refine ⟨Curtain.wall p (K*exp S) S,Curtain.wall_c _ _ _,Curtain.wall_compact h hR hS,
    Curtain.wall_pole h hR hS,fun u => (Curtain.wall_range h hR hS u).1,
    fun u => (Curtain.wall_range h hR hS u).2,fun x => Curtain.wall_edge _ _ x hS,
    fun _ => Curtain.wall_core hR hS,Curtain.wall_lip h hS hB hu _,
    Curtain.wall_layers h hR hS hB hu⟩

end Split509.Weak

end
end
/-! ### Upstream module `Proof509/WeakConclusion.lean` -/

section

/-!
The planar energy comparison. The proof uses compact cutoffs in the (x,s)
half-plane, transferring the derivatives onto the smoothed clipped potential
before applying positivity of the actual graph tensor. The error constants
below are uniform in the mollification parameter. Thus we first remove the
mollifier and only afterwards remove the physical graph cutoffs.
-/
open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace _root_.NNReal
noncomputable section
namespace Split509

namespace Weak

variable {q : ℂ[X]} {r p : ℝ}

/-- The apparent pole costs O(1/S), as does the top edge of the rectangle.
The vertical sides, placed where the clipped potential is constant, cost
only O(S exp(-S)). None of these estimates assumes a smooth level set. -/
theorem finite_comparison (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ C>0, ∃ D : ℝ, ∀ᶠ S : ℝ in atTop,
      ∃ χ : Test, Exhaust p K C S χ ∧
        (∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
        (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ D/S := by
  obtain ⟨K,hK,hsφ⟩ := side_Phi hb p
  have hk : 1 ≤ K := by linarith
  obtain ⟨C,hC,hex⟩ := exists_exhaust hp hp' hk
  obtain ⟨D,hD,hh⟩ := hb.H_bound p
  obtain ⟨E,hE,htφ⟩ := top_Phi hb p
  obtain ⟨F,hF,hpφ⟩ := tiny_Phi hb hp hp' hs
  obtain ⟨A,hA,hpA⟩ := tiny_coeff hp hp'
  obtain ⟨X,hX,hsA⟩ := Chart.side_tail hp hp' hK
  obtain ⟨T,hT,htA⟩ := Chart.top_tail hp hp'
  let B := max (9*A*C*F) (max (3*X*C*D) (T*C*(D+3*E)))
  have hb₁ : 9*A*C*F ≤ B := le_max_left _ _
  have hb₂ : 3*X*C*D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ : T*C*(D+3*E) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb₁
  refine ⟨K,hk,C,hC,100*B*(1+K),?_⟩
  filter_upwards [eventually_ge_atTop 1,hex,hsφ,htφ,hpφ,hpA,hsA,htA]
    with S hS hχ hside htop htiny htinyA hsideA htopA
  obtain ⟨χ,he⟩ := hχ
  have hS' := zero_lt_one.trans_le hS
  obtain ⟨J,hJ,hj,hbox⟩ := error_majorant (p:=p) hk hB hS
  refine ⟨χ,he,le_trans (he.graph_upper hb hp hp' hs (d := 1/S) (by positivity) hJ ?_) hj⟩
  intro k δ hkernel hδ u hu
  have hd : δ < 1 := hδ.trans_le (one_div_le_one_div_of_le zero_lt_one hS |>.trans (by norm_num))
  have hf := hkernel.Phi_bound hh u
  obtain ⟨h0,h₁,h₂,h₃⟩ := hbox u hu.le
  rcases he.layers u hu.le with ⟨hx,hy,hxx,hxy,hyy⟩|⟨hl,hr,hjet⟩|⟨hl,hr,ht,hjet⟩|⟨hx,hl,hr,hjet⟩
  · simpa [err,hx,hy,hxx,hxy,hyy] using h0
  · exact (tiny_err hA hC hF hS' (htinyA u hu hl hr) hjet (htiny hkernel hδ u hu hr)).trans
      ((mul_le_mul_of_nonneg_right hb₁ hS'.le).trans (h₁ hr))
  · have hR : 0 < K * exp S := mul_pos (zero_lt_one.trans_le hk) (exp_pos _)
    exact (side_err hX hC hD hR (hsideA u hl hu.le ht) hjet hf (hside hkernel hd u hl hu.le ht)).trans
      ((div_le_div_of_nonneg_right hb₂ (sq_nonneg _)).trans (h₂ hr ht))
  · have hR : 0 < exp S * S := by positivity
    exact (top_err hT hC hD hE hR (htopA u hl) hjet hf (htop hkernel hd u hl)).trans
      ((div_le_div_of_nonneg_right hb₃ hR.le).trans (h₃ hx hl hr))

end Weak
open Weak
variable {q : ℂ[X]} {r p : ℝ}

/-- The actual transplanted energy comparison on the plane, as a single
integrable difference rather than a difference of two divergent integrals. -/
theorem Balanced.energy_nonpos (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2) ≤ 0 := by
  obtain ⟨_,hK,_,hC,_,h⟩ := Weak.finite_comparison hb hp hp' hs
  exact energy_of_exhaust hb hp hp' hs hK hC h

end Split509

end
end
/-! ### Upstream module `Proof509/DiskAssembly.lean` -/

section

open _root_.Polynomial _root_.Real _root_.Set Metric _root_.Filter _root_.Topology _root_.MeasureTheory Bornology
open scoped Gradient _root_.NNReal _root_.ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

def energyGap (q : ℂ[X]) (r p : ℝ) (z : ℂ) :=
  ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2

def EnergyComparison : Prop :=
  ∀ {q : ℂ[X]} {r p : ℝ}, Balanced q r → -2 < p → p < 2 → StarInput (profile q r) p →
    Integrable (energyGap q r p) ∧ (∫ z, energyGap q r p z) ≤ 0

lemma Balanced.gap_eq (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) (T : ℝ) :
    (∫ z in closedBall 0 T, energyGap q r p z) =
    pairing (trial (profile q r) p) (trial (profile q r) p) T - pairing (U p) (U p) T := by
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf (trialC q r p) = trial (profile q r) p := by
    ext x y;simp [planeOf,trialC,trial,profile]
  rw [←hu, local_energy_eq hl,ref_energy_eq hp]
  exact integral_sub (local_grad_sq_integrable hl T) (ref_int hp hp' T)

lemma Balanced.trial_comparison (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (hi : Integrable (energyGap q r p)) (he : (∫ z, energyGap q r p z) ≤ 0)
    (hd : 0 < d) :
    ∀ᶠ T in atTop, pairing (trial (profile q r) p) (trial (profile q r) p) T ≤ 2*π*(log T - log (ratio p) + d) := by
  have hm (T : ℝ) : MeasurableSet (closedBall (0:ℂ) T) := measurableSet_closedBall
  have hmono : Monotone (fun T => closedBall (0:ℂ) T) := fun _ _ hab => closedBall_subset_closedBall hab
  have hu : ⋃ T, closedBall (0:ℂ) T = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    exact ⟨‖z‖,by rw [Metric.mem_closedBall,_root_.dist_zero_right]⟩
  have ht := tendsto_setIntegral_of_monotone hm hmono (hi.integrableOn (s := ⋃ T, closedBall (0:ℂ) T))
  rw [hu,setIntegral_univ] at ht
  have hh := (ht.add (slit_limit hp hp')).eventually_lt_const
    ((show (∫ z, energyGap q r p z) + 0 ≤ 0 by simpa using he).trans_lt
      (show 0 < 2 * π * d by positivity))
  filter_upwards [hh] with T ht'
  rw [hb.gap_eq hp hp' hs,referenceEnergy] at ht'
  linarith

variable {o w : ℂ}
theorem direct_side_bound (H : EnergyComparison) (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hr : 0 < r) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile (pulled q o w) r) p)
    (hb : Balanced (pulled q o w) r) :
    cap (side q r o w p) ≤ r * ratio p := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hw0 := norm_pos_iff.mp hw'
  have ha : 0 < ratio p := by unfold ratio;linarith
  refine le_trans (cap_upper_local (side_compact hn r o w p) o w hw' ha ?_) (by rw [hw])
  intro d hd
  let v := trialC (pulled q o w) r p
  let P := fun z : ℂ => log ‖z‖ - log (ratio p) - d ≤ v z
  have hbd : IsBounded {z | P z}ᶜ := by
    rw [isBounded_def, compl_compl]
    exact trial_lower_at_infinity hm hn hr o hw hp hp' hd
  obtain ⟨B,hB⟩ := hbd.exists_norm_le
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf v = trial (profile (pulled q o w) r) p := by
    ext x y;simp [v,planeOf,trialC,trial,profile]
  refine ⟨v,B+1,hl,?_,?_,?_⟩
  · intro z hz
    have hx : ((z-o)/w).re ≤ p := hz.2
    have hz' := (pulled_body (q:=q) (r:=r) (z:=z) (o:=o) hw0).mpr hz.1
    unfold v trialC
    rw [green_zero hz',transplant_zero hp hx]
    exact hd.le
  · intro z hz
    by_contra ht'
    exact (hB z ht').not_gt (by linarith)

  · rw [hu]
    obtain ⟨hi,he⟩ := H hb hp hp' hs
    exact (hb.trial_comparison hp hp' hs hi he hd).frequently

theorem split_of_energy (H : EnergyComparison) : BodySplit := by
  intro q r hm hn hr
  rcases normalized_split hm hn hr with hd | ⟨o,w,p,hw,hp,hp',h₁,h₂,hl,hh⟩
  · exact Or.inl hd
  right
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have hL := direct_side_bound H hm hn hr hw hp hp' hl h₁
  have hR := direct_side_bound H hm hn hr ((norm_neg w).trans hw)
    (by linarith : -2 < -p) (by linarith) hh h₂
  unfold ratio at hL hR
  have hu := union_sides q r o w p
  have hc := cap_body hm hn hr
  have na : (side q r o w p).Nonempty := by
    by_contra! h
    rw [h,empty_union] at hu
    rw [← hu,hc] at hR
    nlinarith
  have nb : (side q r o (-w) (-p)).Nonempty := by
    by_contra! h
    rw [h,union_empty] at hu
    rw [← hu,hc] at hL
    nlinarith
  have ca := side_compact hn r o w p
  have cb := side_compact hn r o (-w) (-p)
  have sep : Disjoint (closedConvexHull ℝ (side q r o w p))
      (closedConvexHull ℝ (side q r o (-w) (-p))) := by
    have hgap := fun z hz => strict_cut (z := z) hn hr hw' hl hz
    refine disjoint_left.mpr fun z ha hb => ?_
    have h₁ := hull_strict ca na (o := o) (w := w) (p := p)
      (fun u h => lt_of_le_of_ne h.2 (hgap u h.1)) z ha
    have h₂ := hull_strict cb nb (o := o) (w := -w) (p := -p)
      (fun u h => lt_of_le_of_ne h.2 (by rw [coord_neg,ne_eq,neg_inj]; exact hgap u h.1)) z hb
    rw [coord_neg] at h₂
    linarith
  refine ⟨⟨_,_⟩,⟨na,nb,ca,cb,sep.mono subset_closedConvexHull
    subset_closedConvexHull,hu⟩,sep,?_⟩
  change cap (side q r o w p) + cap (side q r o (-w) (-p)) ≤ r
  linarith

theorem erdos_509_of_energy (H : EnergyComparison) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_body_split (split_of_energy H)

end Split509

end
end
/-! ### Upstream module `Proof509/Erdos509.lean` -/

section

/- The structure and final statement below are adapted from
   FormalConjectures/ErdosProblems/509.lean, © 2025 The Formal Conjectures
   Authors, Apache-2.0. See LICENSE and NOTICE. The proof does not
   import or assume the Formal Conjectures theorem. -/

open _root_.Polynomial
noncomputable section

namespace Split509

/-- The integrated comparison for the actual polynomial and reference graphs. -/
theorem energyComparison_verified : EnergyComparison := by
  intro q r p hb hp hp' hs
  exact ⟨hb.energy_diff_int hp hp' hs, hb.energy_nonpos hp hp' hs⟩

theorem erdos_509 :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_energy energyComparison_verified

end Split509

section

variable {M : Type u} [MetricSpace M]

/-- The generic metric-space cover in the Formal Conjectures statement. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  C : ι → M
  R : ι → ℝ
  h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i)
  h_summable : Summable (fun i : ι => R i)
  h_bdd : ∑' i, R i ≤ r
  h_pos : ∀ i, 0 < R i

/-- Field-by-field, checked conversion to the generic cover. -/
def ofComplexCover {S : Set ℂ} {r : ℝ} {ι : Type}
    (c : Split509.BoundedDiscCover S r ι) : BoundedDiscCover S r ι :=
  ⟨c.C, c.R, c.h_cover, c.h_summable, c.h_bdd, c.h_pos⟩

/-- Erdős Problem 509, in the formulation of Formal Conjectures. -/
theorem erdos_509 : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  intro f hm hn
  obtain ⟨ι, ⟨c⟩⟩ := Split509.erdos_509 f hm hn
  exact ⟨ι, ⟨ofComplexCover c⟩⟩

end

end
end
/-! ### Upstream module `Proof509/Sharp.lean` -/

/-! ### Upstream module `Solution.lean` -/

/-!
# Solution of Erdős #509

The closed-disc theorem and its sharpness are proved in the imported
development. This file spells out the finite-cover conclusion in Mathlib
terms; its proof converts the same discs without any additional hypotheses.
-/

#print axioms erdos_509
-- 'Erdos509.erdos_509' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos509
