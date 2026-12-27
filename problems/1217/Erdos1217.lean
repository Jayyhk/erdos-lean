import Mathlib

namespace Erdos1217

/-
# Erdős Problem 1217

Let $A=\{a_1<a_2<\cdots\}$ be an infinite sequence of positive integers with positive lower
logarithmic density.

Must there exist a sequence $n_1<\cdots$ such that
\[a_{n_i}\mid a_{n_{i+1}}\]
for all $i\geq 1$ and
\[\limsup_{x\to \infty}\frac{1}{\log\log x}\sum_{a_{n_i}<x}1 \geq \limsup_{x\to \infty} \frac{1}{\log\log x}\sum_{a_n<x}\frac{1}{a_n\log a_n}?\]

The answer is **yes**: `erdos_1217` constructs such a divisibility chain for every such sequence.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1217.lean`), with Codex and GPT-5.6
Sol as formal authors; the 13 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_1217` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos164.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 164.
https://www.erdosproblems.com/forum/thread/164

Formal authors:
- Codex
- Boris Alexeev

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos164.md
-/

open scoped _root_.Topology

noncomputable section

namespace Erdos164

noncomputable def analyticSeries (s : ℝ) : ℝ :=
  ∑' q : { q : ℕ // 2 ≤ q },
    ArithmeticFunction.vonMangoldt q / Real.rpow ((q : ℕ) : ℝ) s

noncomputable def zetaSeries (s : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / Real.rpow (((n + 1 : ℕ) : ℝ)) s

lemma analyticSeries_eq_neg_deriv_zetaSeries_div_zetaSeries {s : ℝ} (hs : 1 < s) :
    analyticSeries s = -deriv zetaSeries s / zetaSeries s := by
  have hs' : 1 < (s : ℂ).re := by
    simpa using hs
  let e : ℕ ≃ { q : ℕ // 2 ≤ q } :=
    { toFun := fun n => ⟨n + 2, by omega⟩
      invFun := fun q => q.1 - 2
      left_inv := by
        intro n
        simp
      right_inv := by
        rintro ⟨q, hq⟩
        apply Subtype.ext
        exact Nat.sub_add_cancel hq }
  have hzeta_complex {x : ℝ} (hx : 1 < x) :
      ((zetaSeries x : ℝ) : ℂ) = LSeries 1 (x : ℂ) := by
    have hx' : 1 < (x : ℂ).re := by
      simpa using hx
    calc
      ((zetaSeries x : ℝ) : ℂ)
          = ∑' n : ℕ, ((1 / Real.rpow (((n + 1 : ℕ) : ℝ)) x : ℝ) : ℂ) := by
              rw [zetaSeries, Complex.ofReal_tsum]
      _ = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (x : ℂ) := by
            refine tsum_congr fun n ↦ ?_
            have hpow :
                ((((n + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) = (↑n + 1 : ℂ) ^ (x : ℂ) := by
              simpa using (Complex.ofReal_cpow (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ))) x)
            simpa using congrArg (fun z : ℂ => (1 : ℂ) / z) hpow
      _ = riemannZeta (x : ℂ) := by
            symm
            exact zeta_eq_tsum_one_div_nat_add_one_cpow hx'
      _ = LSeries 1 (x : ℂ) := by
            symm
            exact LSeries_one_eq_riemannZeta hx'
  have hzeta_event :
      zetaSeries =ᶠ[𝓝 s] fun x : ℝ => (LSeries 1 (x : ℂ)).re := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ?_
    refine ⟨{x : ℝ | 1 < x}, (isOpen_lt continuous_const continuous_id).mem_nhds hs, ?_⟩
    intro x hx
    simpa using congrArg Complex.re (hzeta_complex hx)
  have habs : LSeries.abscissaOfAbsConv 1 < (s : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    simpa using hs
  have hL1_deriv :
      HasDerivAt (fun x : ℝ => (LSeries 1 (x : ℂ)).re) (deriv (LSeries 1) (s : ℂ)).re s := by
    simpa [LSeries_deriv habs] using (LSeries_hasDerivAt (f := 1) habs).real_of_complex
  have hzeta_deriv : deriv zetaSeries s = (deriv (LSeries 1) (s : ℂ)).re := by
    rw [Filter.EventuallyEq.deriv_eq hzeta_event]
    exact hL1_deriv.deriv
  have hzeta_val : zetaSeries s = (LSeries 1 (s : ℂ)).re := by
    simpa using congrArg Complex.re (hzeta_complex hs)
  have hzeta_pos : 0 < zetaSeries s := by
    rw [hzeta_val, LSeries_one_eq_riemannZeta hs']
    exact riemannZeta_re_pos_of_one_lt hs
  have hzeta_ne : zetaSeries s ≠ 0 := hzeta_pos.ne'
  have hanalytic_complex :
      ((analyticSeries s : ℝ) : ℂ) =
        LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) := by
    calc
      ((analyticSeries s : ℝ) : ℂ)
          = ∑' n : ℕ,
              ((ArithmeticFunction.vonMangoldt (n + 2 : ℕ) /
                Real.rpow (((n + 2 : ℕ) : ℝ)) s : ℝ) : ℂ) := by
                  rw [analyticSeries, Complex.ofReal_tsum,
                    ← e.tsum_eq
                      (fun q : { q : ℕ // 2 ≤ q } =>
                        (((ArithmeticFunction.vonMangoldt q : ℝ) /
                          Real.rpow ((q : ℕ) : ℝ) s : ℝ) : ℂ))]
                  simp [e]
      _ = ∑' n : ℕ,
            LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) (n + 2) := by
              refine tsum_congr fun n ↦ ?_
              have hn : (n + 2 : ℕ) ≠ 0 := by omega
              rw [LSeries.term_of_ne_zero hn]
              have hpow :
                  ((((n + 2 : ℕ) : ℝ) ^ s : ℝ) : ℂ) = (↑n + 2 : ℂ) ^ (s : ℂ) := by
                simpa using (Complex.ofReal_cpow (by positivity : 0 ≤ (((n + 2 : ℕ) : ℝ))) s)
              simpa using
                congrArg
                  (fun z : ℂ => (ArithmeticFunction.vonMangoldt (n + 2 : ℕ) : ℂ) / z) hpow
      _ = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) := by
            symm
            rw [LSeries]
            have hsum :
                LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) := by
              simpa using ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
            have htail := hsum.sum_add_tsum_nat_add 2
            have hinit :
                ∑ i ∈ Finset.range 2,
                  LSeries.term
                      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) i = 0 := by
              rw [Finset.sum_range_succ, Finset.sum_range_one]
              simp [LSeries.term_def, ArithmeticFunction.vonMangoldt_apply_one]
            simpa [hinit] using htail.symm
  have hmain_complex :
      ((analyticSeries s : ℝ) : ℂ) =
        -deriv (LSeries 1) (s : ℂ) / LSeries 1 (s : ℂ) := by
    calc
      ((analyticSeries s : ℝ) : ℂ)
          = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) :=
            hanalytic_complex
      _ = -deriv (LSeries 1) (s : ℂ) / LSeries 1 (s : ℂ) := by
            simpa using ArithmeticFunction.LSeries_vonMangoldt_eq hs'
  have hmain_re :
      analyticSeries s = (-deriv (LSeries 1) (s : ℂ) / LSeries 1 (s : ℂ)).re := by
    simpa using congrArg Complex.re hmain_complex
  have hquot :
      (-deriv (LSeries 1) (s : ℂ) / LSeries 1 (s : ℂ)).re =
        -deriv zetaSeries s / zetaSeries s := by
    rw [← hzeta_complex hs, Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, hzeta_deriv, mul_zero, zero_div, add_zero]
    field_simp [hzeta_ne]
  exact hmain_re.trans hquot

lemma zetaSeries_ge_one_div_sub_add_one_half {s : ℝ} (hs : 1 < s) :
    zetaSeries s ≥ 1 / (s - 1) + (1 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-s)
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sub_ne : s - 1 ≠ 0 := by linarith
  have hconv : ConvexOn ℝ (Set.Ioi 0) f := by
    refine (strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ)) ?_ ?_).convexOn
    · intro x hx
      exact (Real.continuousAt_rpow_const x (-s) (Or.inl hx.ne')).continuousWithinAt
    · intro x hx
      rw [show (deriv^[2] f) x = (deriv^[2] fun y : ℝ => y ^ (-s)) x by rfl]
      rw [Real.iter_deriv_rpow_const (-s) x 2]
      rw [descPochhammer_succ_eval, descPochhammer_succ_eval]
      have hcoeff : 0 < (-s) * (-s - 1) := by
        nlinarith
      have hpow : 0 < x ^ (-s - 2) := Real.rpow_pos_of_pos hx _
      simpa using mul_pos hcoeff hpow
  have hsecant (n : ℕ) :
      ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x ≤
        (f (n + 1) + f (n + 2)) / 2 := by
    have a_eq : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by norm_num
    have b_eq : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by norm_num
    have hle : (((n + 1 : ℕ) : ℝ)) ≤ (((n + 2 : ℕ) : ℝ)) := by norm_num
    have hpos1 : 0 < (((n + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_pos n
    have hpos2 : 0 < (((n + 2 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_pos (n + 1)
    have hf_int :
        IntervalIntegrable f MeasureTheory.volume (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) := by
      refine (continuousOn_of_forall_continuousAt fun x hx => ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hpos1 hx.1
      exact Real.continuousAt_rpow_const x (-s) (Or.inl hx_pos.ne')
    have hlin_int :
        IntervalIntegrable
          (fun x : ℝ => (((n + 2 : ℕ) : ℝ) - x) * f (n + 1) + (x - (n + 1 : ℝ)) * f (n + 2))
          MeasureTheory.volume (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) := by
      refine (ContinuousOn.intervalIntegrable ?_)
      intro x hx
      fun_prop
    have hba : (((n + 2 : ℕ) : ℝ)) - (((n + 1 : ℕ) : ℝ)) = 1 := by norm_num
    have hpoint :
        ∀ x ∈ Set.Icc (((n + 1 : ℕ) : ℝ)) ((n + 2 : ℕ) : ℝ),
          f x ≤ (((n + 2 : ℕ) : ℝ) - x) * f (n + 1) + (x - (n + 1 : ℝ)) * f (n + 2) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt1
      · norm_num
      rcases eq_or_lt_of_le hx.2 with rfl | hlt2
      · norm_num
      have haux := hconv.secant_mono_aux1 hpos1 hpos2 hlt1 hlt2
      have htwo : (2 : ℝ) - 1 = 1 := by norm_num
      simpa [htwo, mul_comm, add_comm, add_left_comm, add_assoc,
        Nat.cast_add, Nat.cast_one] using haux
    have hmain :
        ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x ≤
          ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
            ((((n + 2 : ℕ) : ℝ) - x) * f (n + 1) + (x - (n + 1 : ℝ)) * f (n + 2)) := by
      exact intervalIntegral.integral_mono_on hle hf_int hlin_int hpoint
    have hsub1_int :
        IntervalIntegrable (fun x : ℝ => (((n + 2 : ℕ) : ℝ) - x)) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) := by
      exact (by fun_prop : Continuous fun x : ℝ => (((n + 2 : ℕ) : ℝ) - x)).intervalIntegrable _ _
    have hsub2_int :
        IntervalIntegrable (fun x : ℝ => x - (((n + 1 : ℕ) : ℝ)) ) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) := by
      exact (by fun_prop : Continuous fun x : ℝ => x - (((n + 1 : ℕ) : ℝ))).intervalIntegrable _ _
    have hmul1_int :
        IntervalIntegrable
          (fun x : ℝ => ((((n + 2 : ℕ) : ℝ) - x) * f (n + 1))) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) :=
      hsub1_int.mul_const (f (n + 1))
    have hmul2_int :
        IntervalIntegrable
          (fun x : ℝ => ((x - (((n + 1 : ℕ) : ℝ))) * f (n + 2)) ) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) :=
      hsub2_int.mul_const (f (n + 2))
    have h_id_int :
        IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) := by
      exact (by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable _ _
    have hconst1_int :
        IntervalIntegrable (fun _ : ℝ => (((n + 1 : ℕ) : ℝ))) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) :=
      intervalIntegrable_const
    have hconst2_int :
        IntervalIntegrable (fun _ : ℝ => (((n + 2 : ℕ) : ℝ))) MeasureTheory.volume
          (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)) :=
      intervalIntegrable_const
    calc
      ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x
          ≤ ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
              ((((n + 2 : ℕ) : ℝ) - x) * f (n + 1) + (x - (n + 1 : ℝ)) * f (n + 2)) := hmain
      _ = (f (n + 1) + f (n + 2)) / 2 := by
          have hadd :
              ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
                  ((((n + 2 : ℕ) : ℝ) - x) * f (n + 1) + (x - (n + 1 : ℝ)) * f (n + 2))
                =
              (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
                  (((n + 2 : ℕ) : ℝ) - x) * f (n + 1)) +
                ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
                  (x - (((n + 1 : ℕ) : ℝ))) * f (n + 2) := by
            simpa using intervalIntegral.integral_add hmul1_int hmul2_int
          rw [hadd]
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
          rw [intervalIntegral.integral_sub hconst2_int h_id_int,
            intervalIntegral.integral_sub h_id_int hconst1_int,
            intervalIntegral.integral_const, intervalIntegral.integral_const,
            integral_id]
          norm_num [a_eq, b_eq]
          ring_nf
  have hterm_bound (n : ℕ) :
      ZetaAsymptotics.term (n + 1) s ≤
        (1 / (2 * s)) * (f (n + 1) - f (n + 2)) := by
    have hpos1 : 0 < (((n + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_pos n
    have hpos2 : 0 < (((n + 2 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_pos (n + 1)
    have hterm :=
      ZetaAsymptotics.term_of_lt (n := n + 1) (by positivity) hs
    have hint :
        ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x =
          1 / (s - 1) *
            (1 / ((n + 1 : ℝ) ^ (s - 1)) - 1 / ((n + 2 : ℝ) ^ (s - 1))) := by
      change ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-s) =
          1 / (s - 1) *
            (1 / ((n + 1 : ℝ) ^ (s - 1)) - 1 / ((n + 2 : ℝ) ^ (s - 1)))
      rw [integral_rpow]
      · rw [show -s + 1 = -(s - 1) by ring]
        rw [div_neg, ← neg_div, mul_comm, mul_one_div, neg_sub]
        have h1 : (((n + 1 : ℕ) : ℝ) ^ (-(s - 1))) = 1 / (((n + 1 : ℕ) : ℝ) ^ (s - 1)) := by
          simpa [one_div] using
            (Real.rpow_neg (show 0 ≤ (n + 1 : ℝ) by positivity) (y := s - 1))
        have h2 : (((n + 2 : ℕ) : ℝ) ^ (-(s - 1))) = 1 / (((n + 2 : ℕ) : ℝ) ^ (s - 1)) := by
          simpa [one_div] using
            (Real.rpow_neg (show 0 ≤ (n + 2 : ℝ) by positivity) (y := s - 1))
        rw [h1, h2]
        norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
      · refine Or.inr ⟨by linarith, ?_⟩
        exact Set.notMem_uIcc_of_lt hpos1 hpos2
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (((n + 2 : ℕ) : ℝ)) := by
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
    have ha_ne : (((n + 1 : ℕ) : ℝ)) ^ s ≠ 0 := (Real.rpow_pos_of_pos hpos1 s).ne'
    have hb_ne : (((n + 2 : ℕ) : ℝ)) ^ s ≠ 0 := (Real.rpow_pos_of_pos hpos2 s).ne'
    have ha_sub :
        1 / (((n + 1 : ℕ) : ℝ) ^ (s - 1)) =
          (((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ s) := by
      rw [Real.rpow_sub hpos1 s 1, Real.rpow_one]
      field_simp [ha_ne]
    have hb_sub :
        1 / (((n + 2 : ℕ) : ℝ) ^ (s - 1)) =
          (((n + 2 : ℕ) : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ s) := by
      rw [Real.rpow_sub hpos2 s 1, Real.rpow_one]
      field_simp [hb_ne]
    have halg :
        1 / (s - 1) *
            (1 / (((n + 1 : ℕ) : ℝ) ^ (s - 1)) - 1 / (((n + 2 : ℕ) : ℝ) ^ (s - 1))) -
          (((n + 1 : ℕ) : ℝ) / s) *
            (1 / (((n + 1 : ℕ) : ℝ) ^ s) - 1 / (((n + 2 : ℕ) : ℝ) ^ s)) =
        (1 / s) *
          (1 / (s - 1) *
              (1 / (((n + 1 : ℕ) : ℝ) ^ (s - 1)) - 1 / (((n + 2 : ℕ) : ℝ) ^ (s - 1))) -
            1 / (((n + 2 : ℕ) : ℝ) ^ s)) := by
      rw [ha_sub, hb_sub]
      field_simp [hs_ne, hs_sub_ne, ha_ne, hb_ne]
      rw [← hcast]
      ring
    have hrepr :
        ZetaAsymptotics.term (n + 1) s =
          (1 / s) *
            ((∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x) - 1 / (((n + 2 : ℕ) : ℝ) ^ s)) := by
      rw [hterm, hcast, hint]
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using halg
    have hs_nonneg : 0 ≤ 1 / s := by positivity
    have hmid :
        (1 / s) *
            ((∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x) - 1 / (((n + 2 : ℕ) : ℝ) ^ s))
          ≤
        (1 / s) * ((((f (n + 1) + f (n + 2)) / 2) - 1 / (((n + 2 : ℕ) : ℝ) ^ s))) := by
      have hsub :
          (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x) -
              1 / ((((n + 2 : ℕ) : ℝ)) ^ s)
            ≤
          ((f (n + 1) + f (n + 2)) / 2) - 1 / ((((n + 2 : ℕ) : ℝ)) ^ s) := by
        exact sub_le_sub_right (hsecant n) (1 / ((((n + 2 : ℕ) : ℝ)) ^ s))
      exact mul_le_mul_of_nonneg_left hsub hs_nonneg
    have hb_f : 1 / ((((n + 2 : ℕ) : ℝ)) ^ s) = f (n + 2) := by
      simpa [f, one_div] using
        (Real.rpow_neg (show 0 ≤ (((n + 2 : ℕ) : ℝ)) by positivity) (y := s)).symm
    calc
      ZetaAsymptotics.term (n + 1) s
          = (1 / s) *
              ((∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), f x) -
                1 / ((((n + 2 : ℕ) : ℝ)) ^ s)) := hrepr
      _ ≤ (1 / s) * (((f (n + 1) + f (n + 2)) / 2) - 1 / ((((n + 2 : ℕ) : ℝ)) ^ s)) := hmid
      _ = (1 / (2 * s)) * (f (n + 1) - f (n + 2)) := by
          rw [hb_f]
          ring
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ ZetaAsymptotics.term (n + 1) s := by
    intro n
    exact ZetaAsymptotics.term_nonneg (n + 1) s
  have hterm_tsum :
      ZetaAsymptotics.termTSum s ≤ 1 / (2 * s) := by
    have htel :
        ∀ N : ℕ, ∑ i ∈ Finset.range N, (f (i + 1) - f (i + 2)) = f 1 - f (N + 1) := by
      intro N
      induction N with
      | zero =>
          simp
      | succ N hN =>
          rw [Finset.sum_range_succ, hN]
          have hcast : f (((N : ℝ) + 2)) = f ((((N + 1 : ℕ) : ℝ) + 1)) := by
            congr 1
            norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
          rw [hcast]
          ring
    have hsum_range : ∀ N : ℕ,
        ∑ i ∈ Finset.range N, ZetaAsymptotics.term (i + 1) s ≤ 1 / (2 * s) := by
      intro N
      calc
        ∑ i ∈ Finset.range N, ZetaAsymptotics.term (i + 1) s
            ≤ ∑ i ∈ Finset.range N, (1 / (2 * s)) * (f (i + 1) - f (i + 2)) := by
                exact Finset.sum_le_sum fun i hi => hterm_bound i
        _ = (1 / (2 * s)) * (f 1 - f (N + 1)) := by
              rw [← Finset.mul_sum, htel N]
        _ ≤ 1 / (2 * s) := by
              have hf_nonneg : 0 ≤ f (N + 1) := Real.rpow_nonneg (by positivity) _
              have hfac_nonneg : 0 ≤ 1 / (2 * s) := by positivity
              have hsub : f 1 - f (N + 1) ≤ 1 := by
                simpa [f] using sub_le_self (f 1) hf_nonneg
              have hm := mul_le_mul_of_nonneg_left hsub hfac_nonneg
              simpa [f, div_eq_mul_inv] using hm
    have htsum :=
      Real.tsum_le_of_sum_range_le hterm_nonneg hsum_range
    simpa [ZetaAsymptotics.termTSum] using htsum
  have hzt :
      ZetaAsymptotics.termTSum s = 1 / (s - 1) - (1 / s) * zetaSeries s := by
    simpa [ZetaAsymptotics.termTSum, zetaSeries] using ZetaAsymptotics.termTSum_of_lt hs
  rw [hzt] at hterm_tsum
  have : 1 / (s - 1) - (1 / s) * zetaSeries s ≤ 1 / (2 * s) := hterm_tsum
  have hs_nonneg : 0 ≤ s := hs_pos.le
  have hs_two_ne : (2 : ℝ) * s ≠ 0 := by positivity
  have hs_ne' : s ≠ 0 := hs_pos.ne'
  have hs_sub_pos : 0 < s - 1 := by linarith
  have hs_sub_ne' : s - 1 ≠ 0 := hs_sub_pos.ne'
  have hgoal : 1 / (s - 1) + (1 / 2 : ℝ) ≤ zetaSeries s := by
    have hmul := (mul_le_mul_of_nonneg_left this hs_nonneg)
    have hs_eq : s * (1 / (s - 1) - (1 / s) * zetaSeries s) ≤ s * (1 / (2 * s)) := hmul
    have hs_rhs : s * (1 / (2 * s)) = (1 / 2 : ℝ) := by
      field_simp [hs_two_ne]
    have hs_lhs : s * (1 / (s - 1) - (1 / s) * zetaSeries s) = s / (s - 1) - zetaSeries s := by
      field_simp [hs_ne']
    have hs_frac : s / (s - 1) = 1 + 1 / (s - 1) := by
      field_simp [hs_sub_ne']
      ring
    rw [hs_lhs, hs_rhs] at hs_eq
    rw [hs_frac] at hs_eq
    linarith
  simpa using hgoal

open _root_.Filter _root_.Asymptotics _root_.MeasureTheory
lemma zetaSeries_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt zetaSeries (deriv zetaSeries s) s := by
  have hs' : 1 < (s : ℂ).re := by
    simpa using hs
  have hzeta_complex {x : ℝ} (hx : 1 < x) :
      ((zetaSeries x : ℝ) : ℂ) = LSeries 1 (x : ℂ) := by
    have hx' : 1 < (x : ℂ).re := by
      simpa using hx
    calc
      ((zetaSeries x : ℝ) : ℂ)
          = ∑' n : ℕ, ((1 / Real.rpow (((n + 1 : ℕ) : ℝ)) x : ℝ) : ℂ) := by
              rw [zetaSeries, Complex.ofReal_tsum]
      _ = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (x : ℂ) := by
            refine tsum_congr fun n ↦ ?_
            have hpow :
                ((((n + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) = (↑n + 1 : ℂ) ^ (x : ℂ) := by
              simpa using (Complex.ofReal_cpow (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ))) x)
            simpa using congrArg (fun z : ℂ => (1 : ℂ) / z) hpow
      _ = riemannZeta (x : ℂ) := by
            symm
            exact zeta_eq_tsum_one_div_nat_add_one_cpow hx'
      _ = LSeries 1 (x : ℂ) := by
            symm
            exact LSeries_one_eq_riemannZeta hx'
  have hzeta_event :
      zetaSeries =ᶠ[nhds s] fun x : ℝ => (LSeries 1 (x : ℂ)).re := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ?_
    refine ⟨{x : ℝ | 1 < x},
      (isOpen_lt continuous_const continuous_id).mem_nhds (by simpa using hs), ?_⟩
    intro x hx
    simpa using congrArg Complex.re (hzeta_complex hx)
  have habs : LSeries.abscissaOfAbsConv 1 < (s : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    simpa using hs
  have hL1_deriv :
      HasDerivAt (fun x : ℝ => (LSeries 1 (x : ℂ)).re) (deriv (LSeries 1) (s : ℂ)).re s := by
    simpa [LSeries_deriv habs] using (LSeries_hasDerivAt (f := 1) habs).real_of_complex
  have hzeta_has : HasDerivAt zetaSeries (deriv (LSeries 1) (s : ℂ)).re s := by
    exact hL1_deriv.congr_of_eventuallyEq hzeta_event
  have hzeta_deriv : deriv zetaSeries s = (deriv (LSeries 1) (s : ℂ)).re := by
    rw [Filter.EventuallyEq.deriv_eq hzeta_event]
    exact hL1_deriv.deriv
  simpa [hzeta_deriv] using hzeta_has

lemma zetaSeries_term_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / Real.rpow (((n + 1 : ℕ) : ℝ)) s) := by
  have hs' : 1 < (s : ℂ).re := by
    simpa using hs
  let full : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / Real.rpow ((n : ℝ)) s
  have hLs : LSeriesSummable 1 (s : ℂ) := LSeriesSummable_one_iff.mpr hs'
  have hsum_full : Summable full := by
    simpa [full, LSeries.norm_term_eq, Real.norm_eq_abs] using hLs.norm
  have hfull_zero :
      ∀ n ∉ Set.range (fun m : ℕ => m + 1), full n = 0 := by
    intro n hn
    rcases n with _ | n
    · simp [full]
    · exfalso
      exact hn ⟨n, rfl⟩
  have hsucc_inj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b h
    exact Nat.succ.inj (by simpa [Nat.succ_eq_add_one] using h)
  have hsub : Summable (full ∘ fun n : ℕ => n + 1) :=
    (Function.Injective.summable_iff hsucc_inj hfull_zero).2 hsum_full
  refine hsub.congr ?_
  intro n
  simp [full]

lemma summable_vonMangoldt_div_rpow_if {v : ℝ} (hv : 0 < v) {P : ℕ → Prop}
    [DecidablePred P]
    (hP : ∀ {q : ℕ}, P q → 2 ≤ q) :
    Summable (fun q : ℕ =>
      if _hq : P q then
        ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + v)
      else
        0) := by
  have hvhalf : 0 < v / 2 := by
    linarith
  have hmajorant : Summable (fun q : ℕ => (2 / v) * (((q : ℝ) ^ (1 + v / 2))⁻¹)) := by
    have hbase : Summable (fun q : ℕ => (((q : ℝ) ^ (1 + v / 2))⁻¹)) := by
      exact (Real.summable_nat_rpow_inv).2 (by linarith)
    exact hbase.mul_left (2 / v)
  refine Summable.of_nonneg_of_le
    (f := fun q : ℕ => (2 / v) * (((q : ℝ) ^ (1 + v / 2))⁻¹)) ?_ ?_ hmajorant
  · intro q
    by_cases hq : P q
    · have hqpos : 0 < (q : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_two (hP hq)
      have hqpow : 0 < Real.rpow (q : ℝ) (1 + v) := Real.rpow_pos_of_pos hqpos _
      simpa [hq] using
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hqpow.le :
          0 ≤ ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + v))
    · simp [hq]
  · intro q
    by_cases hq : P q
    · have hq2 : 2 ≤ q := hP hq
      have hq0 : 0 ≤ (q : ℝ) := by positivity
      have hqpos : 0 < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hq2
      have hqpow : 0 < Real.rpow (q : ℝ) (1 + v) := Real.rpow_pos_of_pos hqpos _
      have hlog : ArithmeticFunction.vonMangoldt q ≤ Real.log (q : ℝ) := by
        simpa using ArithmeticFunction.vonMangoldt_le_log (n := q)
      have hlog' : Real.log (q : ℝ) ≤ (q : ℝ) ^ (v / 2) / (v / 2) :=
        Real.log_le_rpow_div hq0 hvhalf
      have hmain :
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + v) ≤
            (2 / v) * (((q : ℝ) ^ (1 + v / 2))⁻¹) := by
        have h1 :
            ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + v) ≤
              Real.log (q : ℝ) / Real.rpow (q : ℝ) (1 + v) :=
          div_le_div_of_nonneg_right hlog hqpow.le
        refine h1.trans ?_
        have h2 :
            Real.log (q : ℝ) / Real.rpow (q : ℝ) (1 + v) ≤
              ((q : ℝ) ^ (v / 2) / (v / 2)) / Real.rpow (q : ℝ) (1 + v) :=
          div_le_div_of_nonneg_right hlog' hqpow.le
        refine h2.trans ?_
        have hcalc :
            ((q : ℝ) ^ (v / 2) / (v / 2)) / Real.rpow (q : ℝ) (1 + v) =
              (2 / v) * (((q : ℝ) ^ (1 + v / 2))⁻¹) := by
          have hsplit :
              Real.rpow (q : ℝ) (1 + v) = (q : ℝ) ^ (1 + v / 2) * (q : ℝ) ^ (v / 2) := by
            simpa [show (1 + v : ℝ) = (1 + v / 2) + (v / 2) by ring] using
              (Real.rpow_add hqpos (1 + v / 2) (v / 2))
          rw [hsplit]
          field_simp [hv.ne', hqpos.ne']
        exact le_of_eq hcalc
      simpa [hq] using hmain
    · have hcoef : 0 ≤ 2 / v := by positivity
      have hpow : 0 ≤ (((q : ℝ) ^ (1 + v / 2))⁻¹) := by positivity
      simpa [hq] using (mul_nonneg hcoef hpow :
        0 ≤ (2 / v) * (((q : ℝ) ^ (1 + v / 2))⁻¹))

/-- The model kernel `X^{-t}` is integrable on `(0,\infty)` as soon as `X > 1`. -/
lemma integrableOn_rpow_neg_Ioi {X : ℝ} (hX : 1 < X) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.rpow X (-t)) (Set.Ioi (0 : ℝ)) := by
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  refine (MeasureTheory.IntegrableOn.congr_fun
    (integrableOn_exp_mul_Ioi (a := -Real.log X) (by linarith [Real.log_pos hX]) 0)
    ?_ measurableSet_Ioi)
  intro t ht
  change Real.exp ((-Real.log X) * t) = Real.rpow X (-t)
  simp [Real.rpow_def_of_pos hX0]

end Erdos164

end
end

/-! ### Upstream module `ErdosProblems/Erdos1217/Basic.lean` -/

section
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
# Erdős Problem 1217: elementary definitions

This file records the quantities occurring literally in Problem 1217.  The
public cutoff is real and half open: `positiveBelow x` is the finite set of
positive natural numbers whose real casts are strictly smaller than `x`.

The ratios are formed in `ℝ`; only the complete normalized term is embedded
in `ℝ≥0∞`.  Consequently values at the finitely many small cutoffs, where one
of the logarithmic denominators vanishes or is negative, are harmless and are
sent to zero by `ENNReal.ofReal`.
-/

open _root_.Filter
/-- Positive natural numbers in the real half-open interval `[1,x)`. -/
noncomputable def positiveBelow (x : ℝ) : Finset ℕ :=
  Finset.Ico 1 ⌈x⌉₊

/-- Positive natural numbers in the natural half-open interval `[1,x)`. -/
def positiveBelowNat (x : ℕ) : Finset ℕ :=
  Finset.Ico 1 x

@[simp]
lemma mem_positiveBelowNat_iff {x n : ℕ} :
    n ∈ positiveBelowNat x ↔ 1 ≤ n ∧ n < x := by
  simp [positiveBelowNat]

@[simp]
lemma positiveBelow_natCast (x : ℕ) :
    positiveBelow (x : ℝ) = positiveBelowNat x := by
  simp [positiveBelow, positiveBelowNat]

/-- The weight `1 / (n log n)`, with its irrelevant singular values set to zero. -/
noncomputable def doublyHarmonicWeight (n : ℕ) : ℝ :=
  if 2 ≤ n then ((n : ℝ) * Real.log n)⁻¹ else 0

@[simp] lemma doublyHarmonicWeight_one : doublyHarmonicWeight 1 = 0 := by
  simp [doublyHarmonicWeight]

lemma doublyHarmonicWeight_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    doublyHarmonicWeight n = ((n : ℝ) * Real.log n)⁻¹ := by
  simp [doublyHarmonicWeight, hn]

/-- The logarithmic (harmonic) mass of `A ∩ [1,x)`. -/
noncomputable def harmonicMass (A : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (positiveBelow x).filter (fun n ↦ n ∈ A), (n : ℝ)⁻¹

/-- Natural-cutoff version of `harmonicMass`. -/
noncomputable def harmonicMassNat (A : Set ℕ) (x : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (positiveBelowNat x).filter (fun n ↦ n ∈ A), (n : ℝ)⁻¹

/-- The doubly harmonic mass `∑_{n∈A, 1≤n<x} 1/(n log n)`. -/
noncomputable def weightedMass (A : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (positiveBelow x).filter (fun n ↦ n ∈ A), doublyHarmonicWeight n

/-- Natural-cutoff version of `weightedMass`. -/
noncomputable def weightedMassNat (A : Set ℕ) (x : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (positiveBelowNat x).filter (fun n ↦ n ∈ A), doublyHarmonicWeight n

/-- The number of distinct values of `c` in the real half-open interval `[1,x)`. -/
noncomputable def chainCount (c : ℕ → ℕ) (x : ℝ) : ℕ := by
  classical
  exact ((positiveBelow x).filter (fun n ↦ n ∈ Set.range c)).card

/-- Natural-cutoff version of `chainCount`. -/
noncomputable def chainCountNat (c : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((positiveBelowNat x).filter (fun n ↦ n ∈ Set.range c)).card

/-- The normalized logarithmic-density term at real cutoff `x`. -/
noncomputable def lowerLogDensityTerm (A : Set ℕ) (x : ℝ) : ENNReal :=
  ENNReal.ofReal (harmonicMass A x / Real.log x)

/-- Natural-cutoff version of `lowerLogDensityTerm`. -/
noncomputable def lowerLogDensityTermNat (A : Set ℕ) (x : ℕ) : ENNReal :=
  ENNReal.ofReal (harmonicMassNat A x / Real.log x)

/-- The normalized doubly harmonic term at real cutoff `x`. -/
noncomputable def weightedTerm (A : Set ℕ) (x : ℝ) : ENNReal :=
  ENNReal.ofReal (weightedMass A x / Real.log (Real.log x))

/-- Natural-cutoff version of `weightedTerm`. -/
noncomputable def weightedTermNat (A : Set ℕ) (x : ℕ) : ENNReal :=
  ENNReal.ofReal (weightedMassNat A x / Real.log (Real.log x))

/-- The normalized number of values of `c` below real cutoff `x`. -/
noncomputable def chainTerm (c : ℕ → ℕ) (x : ℝ) : ENNReal :=
  ENNReal.ofReal ((chainCount c x : ℝ) / Real.log (Real.log x))

/-- Natural-cutoff version of `chainTerm`. -/
noncomputable def chainTermNat (c : ℕ → ℕ) (x : ℕ) : ENNReal :=
  ENNReal.ofReal ((chainCountNat c x : ℝ) / Real.log (Real.log x))

/-- Lower logarithmic density, with the exact real cutoff used in the problem. -/
noncomputable def lowerLogDensity (A : Set ℕ) : ENNReal :=
  Filter.liminf (lowerLogDensityTerm A) Filter.atTop

/-- Natural-cutoff lower logarithmic density. -/
noncomputable def lowerLogDensityNat (A : Set ℕ) : ENNReal :=
  Filter.liminf (lowerLogDensityTermNat A) Filter.atTop

/-- The right-hand limsup in Problem 1217. -/
noncomputable def weightedRate (A : Set ℕ) : ENNReal :=
  Filter.limsup (weightedTerm A) Filter.atTop

/-- Natural-cutoff version of `weightedRate`. -/
noncomputable def weightedRateNat (A : Set ℕ) : ENNReal :=
  Filter.limsup (weightedTermNat A) Filter.atTop

/-- The left-hand limsup in Problem 1217 for the values of `c`. -/
noncomputable def chainRate (c : ℕ → ℕ) : ENNReal :=
  Filter.limsup (chainTerm c) Filter.atTop

/-- Natural-cutoff version of `chainRate`. -/
noncomputable def chainRateNat (c : ℕ → ℕ) : ENNReal :=
  Filter.limsup (chainTermNat c) Filter.atTop

/-! ## Elementary identities and order properties -/

@[simp]
lemma harmonicMass_natCast (A : Set ℕ) (x : ℕ) :
    harmonicMass A (x : ℝ) = harmonicMassNat A x := by
  classical
  simp [harmonicMass, harmonicMassNat]

@[simp]
lemma weightedMass_natCast (A : Set ℕ) (x : ℕ) :
    weightedMass A (x : ℝ) = weightedMassNat A x := by
  classical
  simp [weightedMass, weightedMassNat]

@[simp]
lemma chainCount_natCast (c : ℕ → ℕ) (x : ℕ) :
    chainCount c (x : ℝ) = chainCountNat c x := by
  classical
  simp [chainCount, chainCountNat]

@[simp]
lemma lowerLogDensityTerm_natCast (A : Set ℕ) (x : ℕ) :
    lowerLogDensityTerm A (x : ℝ) = lowerLogDensityTermNat A x := by
  simp [lowerLogDensityTerm, lowerLogDensityTermNat]

@[simp]
lemma weightedTerm_natCast (A : Set ℕ) (x : ℕ) :
    weightedTerm A (x : ℝ) = weightedTermNat A x := by
  simp [weightedTerm, weightedTermNat]

@[simp]
lemma chainTerm_natCast (c : ℕ → ℕ) (x : ℕ) :
    chainTerm c (x : ℝ) = chainTermNat c x := by
  simp [chainTerm, chainTermNat]

/-! ## Logarithmic denominators at infinity -/

lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

lemma eventually_log_log_natCast_pos :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
  (tendsto_log_log_natCast_atTop.eventually_gt_atTop 0)

/-! The normalized quantities are nonnegative by construction. -/

end

/-! ### Upstream module `ErdosProblems/Erdos1217/AnalyticWeight.lean` -/

section
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, Codex
-/

/-!
# The invariant ABLLPSTT weight

This file constructs the measure on the positive integers used in the solution of Erdős
Problem 1217.  In the notation of the paper, for `n > 1` it is

`nuLambda n = ∫ s in (1,∞), log n / (zeta(s) * n^s)`,

while `nuLambda 1 = 1` and `nuLambda 0 = 0`.  The main result is the exact incoming
identity `tsum_incomingWeight`, which is the row-normalisation identity for the adjoint
upward Markov chain.
-/

open _root_.Set _root_.Filter _root_.MeasureTheory

noncomputable section

/-- The reciprocal of the real Dirichlet series for the Riemann zeta function. -/
noncomputable def inverseZeta (s : ℝ) : ℝ := 1 / Erdos164.zetaSeries s

/-- The integrand defining the invariant ABLLPSTT weight. -/
noncomputable def nuLambdaIntegrand (n : ℕ) (s : ℝ) : ℝ :=
  Real.log (n : ℝ) / (Erdos164.zetaSeries s * Real.rpow (n : ℝ) s)

/-- The invariant ABLLPSTT weight.  The exceptional value at `1` is the mass entering from
the pole of zeta at `s = 1`; the value at `0` is set to zero. -/
noncomputable def nuLambda (n : ℕ) : ℝ :=
  if n = 1 then 1
  else if 2 ≤ n then ∫ s in Ioi (1 : ℝ), nuLambdaIntegrand n s
  else 0

/-- The contribution of the multiplier `q` to the incoming mass at `n`. -/
noncomputable def incomingWeight (n q : ℕ) : ℝ :=
  nuLambda (n * q) * ArithmeticFunction.vonMangoldt q /
    Real.log ((n * q : ℕ) : ℝ)

/-- The summed incoming density before integrating in the zeta parameter. -/
noncomputable def incomingIntegrand (n : ℕ) (s : ℝ) : ℝ :=
  (Erdos164.analyticSeries s / Erdos164.zetaSeries s) * Real.rpow (n : ℝ) (-s)

/-- One nonnegative summand of `incomingIntegrand`, indexed by a multiplier at least two. -/
noncomputable def incomingPiece (n : ℕ) (q : {q : ℕ // 2 ≤ q}) (s : ℝ) : ℝ :=
  inverseZeta s * Real.rpow (n : ℝ) (-s) *
    (ArithmeticFunction.vonMangoldt q.1 / Real.rpow (q.1 : ℝ) s)

lemma zetaSeries_pos {s : ℝ} (hs : 1 < s) : 0 < Erdos164.zetaSeries s := by
  have h := Erdos164.zetaSeries_ge_one_div_sub_add_one_half hs
  have hsub : 0 < s - 1 := sub_pos.mpr hs
  have : 0 < 1 / (s - 1) + (1 / 2 : ℝ) := by positivity
  exact this.trans_le h

lemma zetaSeries_ge_one {s : ℝ} (hs : 1 < s) : 1 ≤ Erdos164.zetaSeries s := by
  rw [Erdos164.zetaSeries]
  have hsum := Erdos164.zetaSeries_term_summable hs
  have hnonneg (k : ℕ) :
      0 ≤ 1 / Real.rpow (((k + 1 : ℕ) : ℝ)) s :=
    one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  have hle := hsum.sum_le_tsum ({0} : Finset ℕ) (fun k hk ↦ hnonneg k)
  simpa using hle

lemma inverseZeta_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ inverseZeta s := by
  exact one_div_nonneg.mpr (zetaSeries_pos hs).le

lemma analyticSeries_nonneg {s : ℝ} :
    0 ≤ Erdos164.analyticSeries s := by
  rw [Erdos164.analyticSeries]
  exact tsum_nonneg fun q ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (by positivity : 0 ≤ (q.1 : ℝ)) _)

lemma inverseZeta_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt inverseZeta
      (Erdos164.analyticSeries s / Erdos164.zetaSeries s) s := by
  have hzpos := zetaSeries_pos hs
  have hz := Erdos164.zetaSeries_hasDerivAt hs
  have hinv := hz.inv hzpos.ne'
  rw [Erdos164.analyticSeries_eq_neg_deriv_zetaSeries_div_zetaSeries hs]
  unfold inverseZeta
  simp only [one_div]
  have heq :
      (-deriv Erdos164.zetaSeries s / Erdos164.zetaSeries s) /
          Erdos164.zetaSeries s =
        -deriv Erdos164.zetaSeries s / Erdos164.zetaSeries s ^ 2 := by
    field_simp [hzpos.ne']
  rw [heq]
  exact hinv

lemma inverseZeta_deriv_nonneg {s : ℝ} (hs : 1 < s) :
    0 ≤ Erdos164.analyticSeries s / Erdos164.zetaSeries s := by
  exact div_nonneg analyticSeries_nonneg (zetaSeries_pos hs).le

@[simp] lemma nuLambda_zero : nuLambda 0 = 0 := by simp [nuLambda]

@[simp] lemma nuLambda_one : nuLambda 1 = 1 := by simp [nuLambda]

lemma nuLambda_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    nuLambda n = ∫ s in Ioi (1 : ℝ), nuLambdaIntegrand n s := by
  simp [nuLambda, hn, ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hn)]

lemma nuLambdaIntegrand_nonneg {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 < s) :
    0 ≤ nuLambdaIntegrand n s := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  exact div_nonneg (Real.log_nonneg hnreal)
    (mul_nonneg (zetaSeries_pos hs).le (Real.rpow_nonneg (by positivity) _))

lemma nuLambdaIntegrand_le_model {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 < s) :
    nuLambdaIntegrand n s ≤
      Real.log (n : ℝ) / Real.rpow (n : ℝ) s := by
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn))
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hpow : 0 < Real.rpow (n : ℝ) s := Real.rpow_pos_of_pos hnp _
  rw [nuLambdaIntegrand, div_eq_mul_inv, div_eq_mul_inv]
  have hz : 1 ≤ Erdos164.zetaSeries s := zetaSeries_ge_one hs
  have hmul : Real.rpow (n : ℝ) s ≤
      Erdos164.zetaSeries s * Real.rpow (n : ℝ) s := by
    nlinarith [hpow]
  simpa only [one_div] using
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpow hmul) hlog

lemma zetaSeries_le_one_add_inv_sub_one {s : ℝ} (hs : 1 < s) :
    Erdos164.zetaSeries s ≤ 1 + 1 / (s - 1) := by
  let f : ℝ → ℝ := fun x ↦ Real.rpow x (-s)
  have hfanti : AntitoneOn f (Ici (1 : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
      (fun x hx ↦ lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hx)
  have hfint : IntegrableOn f (Ioi (1 : ℝ)) := by
    exact integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hfnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (le_trans (by norm_num) hx.le) _
  have hfanti' : AntitoneOn f (Ici (((1 : ℕ) : ℝ))) := by simpa using hfanti
  have hfint' : IntegrableOn f (Ioi (((1 : ℕ) : ℝ))) := by simpa using hfint
  have hfnonneg' : ∀ x ∈ Ioi (((1 : ℕ) : ℝ)), 0 ≤ f x := by simpa using hfnonneg
  have htail := hfanti'.tsum_comp_add_le_integral (f := f) 1 hfint' hfnonneg'
  norm_num at htail
  have hint : ∫ x in Ioi (1 : ℝ), f x = 1 / (s - 1) := by
    change ∫ x in Ioi (1 : ℝ), x ^ (-s) = _
    rw [integral_Ioi_rpow_of_lt (a := -s) (c := 1) (by linarith) (by norm_num),
      Real.one_rpow]
    field_simp [show -s + 1 ≠ 0 by linarith, show s - 1 ≠ 0 by linarith]
    ring
  have hsum := Erdos164.zetaSeries_term_summable hs
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Erdos164.zetaSeries]
  have hconvert :
      (∑' n : ℕ, 1 / Real.rpow (((n + 1 + 1 : ℕ) : ℝ)) s) =
        ∑' n : ℕ, f (n + 1 + 1 : ℕ) := by
    apply tsum_congr
    intro n
    simp only [f, one_div]
    simpa only [one_div, Real.rpow_eq_pow] using
      (Real.rpow_neg (by positivity : 0 ≤ ((n + 1 + 1 : ℕ) : ℝ)) s).symm
  calc
    (∑' n : ℕ, 1 / Real.rpow (((n + 1 : ℕ) : ℝ)) s) =
        ∑ i ∈ Finset.range 1, 1 / Real.rpow (((i + 1 : ℕ) : ℝ)) s +
          ∑' i : ℕ, 1 / Real.rpow (((i + 1 + 1 : ℕ) : ℝ)) s := hsplit.symm
    _ = 1 + ∑' i : ℕ, 1 / Real.rpow (((i + 1 + 1 : ℕ) : ℝ)) s := by simp
    _ ≤ 1 + 1 / (s - 1) := by
      rw [hconvert]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        add_le_add_left (htail.trans_eq hint) 1

lemma tendsto_zetaSeries_atTop :
    Tendsto Erdos164.zetaSeries atTop (nhds 1) := by
  have hupper : Tendsto (fun s : ℝ ↦ 1 + 1 / (s - 1)) atTop (nhds 1) := by
    have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [eventually_ge_atTop (b + 1)] with s hs
      linarith
    have hinv : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsub
    simpa only [one_div, add_zero] using (tendsto_const_nhds.add hinv :
      Tendsto (fun s : ℝ ↦ 1 + (s - 1)⁻¹) atTop (nhds (1 + 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact zetaSeries_ge_one hs
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact zetaSeries_le_one_add_inv_sub_one hs

lemma tendsto_inverseZeta_atTop : Tendsto inverseZeta atTop (nhds 1) := by
  have hconst : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have h := hconst.div tendsto_zetaSeries_atTop (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun s : ℝ ↦ 1 / Erdos164.zetaSeries s) atTop (nhds 1)
  convert h using 1
  · funext s
    rfl
  · norm_num

lemma inverseZeta_le_sub_one {s : ℝ} (hs : 1 < s) : inverseZeta s ≤ s - 1 := by
  have hsub : 0 < s - 1 := sub_pos.mpr hs
  have hzlower : 1 / (s - 1) ≤ Erdos164.zetaSeries s := by
    have h := Erdos164.zetaSeries_ge_one_div_sub_add_one_half hs
    linarith
  have hrecip := one_div_le_one_div_of_le (one_div_pos.mpr hsub) hzlower
  simpa [inverseZeta, one_div_div] using hrecip

lemma tendsto_inverseZeta_one_right :
    Tendsto inverseZeta (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) := by
  have hright : Tendsto (fun s : ℝ ↦ s - 1)
      (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s - 1) 1 :=
      continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 1)
    have h : Tendsto (fun s : ℝ ↦ s - 1) (nhds 1) (nhds (1 - 1)) := hcont.tendsto
    convert h.mono_left (show nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 from inf_le_left) using 1
    all_goals norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact inverseZeta_nonneg hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact inverseZeta_le_sub_one hs

lemma zetaSeries_one : Erdos164.zetaSeries 1 = 0 := by
  rw [Erdos164.zetaSeries, tsum_eq_zero_of_not_summable]
  have hshift : ¬ Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    simpa using mt (_root_.summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast
  simpa [Real.rpow_one] using hshift

@[simp] lemma inverseZeta_one : inverseZeta 1 = 0 := by
  simp [inverseZeta, zetaSeries_one]

lemma inverseZeta_continuousWithinAt_one :
    ContinuousWithinAt inverseZeta (Ici (1 : ℝ)) 1 := by
  rw [ContinuousWithinAt, inverseZeta_one]
  have hright : Tendsto (fun s : ℝ ↦ s - 1)
      (nhdsWithin (1 : ℝ) (Ici 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s - 1) 1 :=
      continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 1)
    have h : Tendsto (fun s : ℝ ↦ s - 1) (nhds 1) (nhds (1 - 1)) := hcont.tendsto
    convert h.mono_left (show nhdsWithin (1 : ℝ) (Ici 1) ≤ nhds 1 from inf_le_left) using 1
    all_goals norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h | hs
    · subst s; simp
    · exact inverseZeta_nonneg hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h | hs
    · subst s; simp
    · exact inverseZeta_le_sub_one hs

lemma inverseZetaDeriv_integrable :
    IntegrableOn
      (fun s : ℝ ↦ Erdos164.analyticSeries s / Erdos164.zetaSeries s) (Ioi 1) := by
  exact integrableOn_Ioi_deriv_of_nonneg inverseZeta_continuousWithinAt_one
    (fun s hs ↦ inverseZeta_hasDerivAt hs)
    (fun s hs ↦ inverseZeta_deriv_nonneg hs) tendsto_inverseZeta_atTop

lemma integral_inverseZetaDeriv :
    ∫ s in Ioi (1 : ℝ), Erdos164.analyticSeries s / Erdos164.zetaSeries s = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg inverseZeta_continuousWithinAt_one
    (fun s hs ↦ inverseZeta_hasDerivAt hs)
    (fun s hs ↦ inverseZeta_deriv_nonneg hs) tendsto_inverseZeta_atTop

private lemma modelIntegrableAux {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun s : ℝ ↦ Real.log (n : ℝ) / Real.rpow (n : ℝ) s) (Ioi 1) := by
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hbase := (Erdos164.integrableOn_rpow_neg_Ioi hnreal).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hcongr :
      (fun s : ℝ ↦ Real.log (n : ℝ) / Real.rpow (n : ℝ) s) =
        fun s : ℝ ↦ Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s) := by
    funext s
    rw [div_eq_mul_inv]
    congr 1
    exact (Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)) s).symm
  rw [hcongr]
  exact hbase.const_mul _

private lemma nuLambdaIntegrableAux {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (nuLambdaIntegrand n) (Ioi (1 : ℝ)) := by
  have hmodel := modelIntegrableAux hn
  refine hmodel.mono' ?_ ?_
  · refine (continuousOn_of_forall_continuousAt fun s hs ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi
    have hz := (Erdos164.zetaSeries_hasDerivAt hs).continuousAt
    have hpow := Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)
    exact continuousAt_const.div (hz.mul hpow.continuousAt)
      (mul_ne_zero (zetaSeries_pos hs).ne' (Real.rpow_pos_of_pos (by positivity) _).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (nuLambdaIntegrand_nonneg hn hs)]
    exact nuLambdaIntegrand_le_model hn hs

lemma incomingIntegrand_one (s : ℝ) :
    incomingIntegrand 1 s = Erdos164.analyticSeries s / Erdos164.zetaSeries s := by
  simp [incomingIntegrand]

lemma incomingIntegrand_nonneg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 1 < s) :
    0 ≤ incomingIntegrand n s := by
  exact mul_nonneg (inverseZeta_deriv_nonneg hs)
    (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _)

lemma incomingIntegrand_integrable {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (incomingIntegrand n) (Ioi (1 : ℝ)) := by
  rcases hn.eq_or_lt with rfl | hn
  · convert inverseZetaDeriv_integrable using 1
    funext s
    simp [incomingIntegrand]
  · have hderiv := inverseZetaDeriv_integrable
    refine hderiv.mono' ?_ ?_
    · exact hderiv.1.mul
        (((Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)).comp
          continuous_neg).aestronglyMeasurable.mono_measure (Measure.restrict_le_self))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (incomingIntegrand_nonneg hn.le hs), incomingIntegrand]
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
      have hpow : Real.rpow (n : ℝ) (-s) ≤ 1 := by
        exact Real.rpow_le_one_of_one_le_of_nonpos hnreal
          (neg_nonpos.mpr (le_trans (by norm_num) hs.le))
      exact mul_le_of_le_one_right (inverseZeta_deriv_nonneg hs) hpow

lemma nuLambdaIntegrand_eq (n : ℕ) {s : ℝ} (hs : 1 < s) :
    nuLambdaIntegrand n s =
      inverseZeta s * (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) := by
  by_cases hn : n = 0
  · subst n
    simp [nuLambdaIntegrand, inverseZeta]
  · have hnp : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hz := (zetaSeries_pos hs).ne'
    rw [nuLambdaIntegrand, inverseZeta]
    have hpow : 1 / Real.rpow (n : ℝ) s = Real.rpow (n : ℝ) (-s) :=
      by simpa only [one_div, Real.rpow_eq_pow] using (Real.rpow_neg hnp.le s).symm
    rw [div_mul_eq_div_mul_one_div, hpow]
    field_simp [hz]

lemma rpowNeg_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.rpow (n : ℝ) (-t))
      (Real.log (n : ℝ) * (-1) * Real.rpow (n : ℝ) (-s)) s := by
  exact (hasDerivAt_id s).neg.const_rpow (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn))

lemma tendsto_rpowNeg_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun s : ℝ ↦ Real.rpow (n : ℝ) (-s)) atTop (nhds 0) := by
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  exact (tendsto_rpow_atBot_of_base_gt_one (n : ℝ) hnreal).comp tendsto_neg_atTop_atBot

lemma integral_incomingIntegrand {n : ℕ} (hn : 1 ≤ n) :
    ∫ s in Ioi (1 : ℝ), incomingIntegrand n s = nuLambda n := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [incomingIntegrand_one, nuLambda_one, integral_inverseZetaDeriv]
  · have hn2 : 2 ≤ n := by omega
    have hu := fun s (hs : s ∈ Ioi (1 : ℝ)) ↦ inverseZeta_hasDerivAt hs
    have hv := fun s (_hs : s ∈ Ioi (1 : ℝ)) ↦ rpowNeg_hasDerivAt hn.le s
    have huv' : IntegrableOn
        (fun s : ℝ ↦ inverseZeta s *
          (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s))) (Ioi 1) := by
      have hnu := (nuLambdaIntegrableAux hn2).neg
      refine hnu.congr_fun ?_ measurableSet_Ioi
      intro s hs
      change -nuLambdaIntegrand n s = _
      rw [nuLambdaIntegrand_eq n hs]
      ring
    have hu'v : IntegrableOn
        (fun s : ℝ ↦ (Erdos164.analyticSeries s / Erdos164.zetaSeries s) *
          Real.rpow (n : ℝ) (-s)) (Ioi 1) := incomingIntegrand_integrable hn.le
    have hzero : Tendsto
        (fun s : ℝ ↦ inverseZeta s * Real.rpow (n : ℝ) (-s))
        (nhdsWithin (1 : ℝ) (Ioi 1)) (nhds 0) := by
      convert tendsto_inverseZeta_one_right.mul
        (((Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)).comp
          continuous_neg).continuousAt.tendsto.mono_left inf_le_left) using 1 <;> simp
    have hinfty : Tendsto
        (fun s : ℝ ↦ inverseZeta s * Real.rpow (n : ℝ) (-s)) atTop (nhds 0) := by
      convert tendsto_inverseZeta_atTop.mul (tendsto_rpowNeg_atTop hn2) using 1
      all_goals norm_num
    have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinfty
    rw [nuLambda_of_two_le hn2]
    have hleft :
        (∫ s in Ioi (1 : ℝ), inverseZeta s *
          (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s))) =
          -(∫ s in Ioi (1 : ℝ), nuLambdaIntegrand n s) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change inverseZeta s * (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s)) =
        -(nuLambdaIntegrand n s)
      rw [nuLambdaIntegrand_eq n hs]
      ring
    have hright :
        (∫ s in Ioi (1 : ℝ),
          (Erdos164.analyticSeries s / Erdos164.zetaSeries s) * Real.rpow (n : ℝ) (-s)) =
          ∫ s in Ioi (1 : ℝ), incomingIntegrand n s := by rfl
    rw [hleft, hright] at hparts
    linarith

lemma summable_vonMangoldt_div_rpow_subtype {s : ℝ} (hs : 1 < s) :
    Summable (fun q : {q : ℕ // 2 ≤ q} ↦
      ArithmeticFunction.vonMangoldt q.1 / Real.rpow (q.1 : ℝ) s) := by
  let F : ℕ → ℝ := fun q ↦
    if 2 ≤ q then ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) s else 0
  have hfull : Summable F := by
    simpa [F, show 1 + (s - 1) = s by ring] using
      (Erdos164.summable_vonMangoldt_div_rpow_if
        (v := s - 1) (by linarith) (P := fun q ↦ 2 ≤ q) (fun h ↦ h))
  exact (hfull.comp_injective Subtype.val_injective).congr fun q ↦ by simp [F, q.2]

lemma tsum_incomingPiece {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 1 < s) :
    (∑' q : {q : ℕ // 2 ≤ q}, incomingPiece n q s) = incomingIntegrand n s := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  calc
    (∑' q : {q : ℕ // 2 ≤ q}, incomingPiece n q s) =
        inverseZeta s * Real.rpow (n : ℝ) (-s) *
          (∑' q : {q : ℕ // 2 ≤ q},
            ArithmeticFunction.vonMangoldt q.1 / Real.rpow (q.1 : ℝ) s) := by
      simp only [incomingPiece]
      rw [tsum_mul_left]
    _ = inverseZeta s * Real.rpow (n : ℝ) (-s) * Erdos164.analyticSeries s := by
      rfl
    _ = incomingIntegrand n s := by
      rw [incomingIntegrand, inverseZeta]
      field_simp [(zetaSeries_pos hs).ne']

lemma incomingPiece_nonneg {n : ℕ} (hn : 1 ≤ n) (q : {q : ℕ // 2 ≤ q})
    {s : ℝ} (hs : 1 < s) : 0 ≤ incomingPiece n q s := by
  exact mul_nonneg
    (mul_nonneg (inverseZeta_nonneg hs) (Real.rpow_nonneg (by positivity) _))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _))

lemma incomingPiece_continuousOn {n : ℕ} (hn : 1 ≤ n) (q : {q : ℕ // 2 ≤ q}) :
    ContinuousOn (incomingPiece n q) (Ioi (1 : ℝ)) := by
  intro s hs
  have hinv := (inverseZeta_hasDerivAt hs).continuousAt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))
  have hncont := (Real.continuous_const_rpow hn0).comp
      continuous_neg
  have hq0 : (q.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two q.2))
  have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two q.2)
  have hqcont := Real.continuous_const_rpow hq0
  exact
    ((hinv.mul hncont.continuousAt).mul
      (continuousAt_const.div hqcont.continuousAt
        (Real.rpow_pos_of_pos hqpos _).ne')).continuousWithinAt

lemma integral_incomingPiece {n : ℕ} (hn : 1 ≤ n) (q : {q : ℕ // 2 ≤ q}) :
    (∫ s in Ioi (1 : ℝ), incomingPiece n q s) = incomingWeight n q.1 := by
  have hnq2 : 2 ≤ n * q.1 := by
    calc 2 = 1 * 2 := by norm_num
         _ ≤ n * q.1 := Nat.mul_le_mul hn q.2
  have hnqgt : 1 < n * q.1 := lt_of_lt_of_le Nat.one_lt_two hnq2
  have hlog : Real.log ((n * q.1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hnqgt)).ne'
  rw [incomingWeight, nuLambda_of_two_le hnq2]
  rw [div_eq_mul_inv, ← MeasureTheory.integral_mul_const,
    ← MeasureTheory.integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [nuLambdaIntegrand, incomingPiece, inverseZeta]
  simp only [Real.rpow_eq_pow]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two q.2)
  have hlog' : Real.log ((n : ℝ) * (q.1 : ℝ)) ≠ 0 := by
    simpa only [Nat.cast_mul] using hlog
  rw [Nat.cast_mul,
    Real.mul_rpow hnpos.le hqpos.le, Real.rpow_neg hnpos.le s]
  field_simp [hlog, hlog', (zetaSeries_pos hs).ne',
    (Real.rpow_pos_of_pos hnpos s).ne', (Real.rpow_pos_of_pos hqpos s).ne']

lemma tsum_integral_incomingPiece {n : ℕ} (hn : 1 ≤ n) :
    (∑' q : {q : ℕ // 2 ≤ q}, ∫ s in Ioi (1 : ℝ), incomingPiece n q s) =
      ∫ s in Ioi (1 : ℝ), incomingIntegrand n s := by
  let μ := volume.restrict (Ioi (1 : ℝ))
  have hmeas (q : {q : ℕ // 2 ≤ q}) :
      AEStronglyMeasurable (incomingPiece n q) μ :=
    (incomingPiece_continuousOn hn q).aestronglyMeasurable measurableSet_Ioi
  have hsummable {s : ℝ} (hs : 1 < s) : Summable (fun q : {q : ℕ // 2 ≤ q} ↦
      incomingPiece n q s) := by
    simpa [incomingPiece] using
      (summable_vonMangoldt_div_rpow_subtype hs).mul_left
        (inverseZeta s * Real.rpow (n : ℝ) (-s))
  have henorm (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) :
      (∑' q : {q : ℕ // 2 ≤ q}, ‖incomingPiece n q s‖ₑ) =
        ‖incomingIntegrand n s‖ₑ := by
    rw [Real.enorm_of_nonneg (incomingIntegrand_nonneg hn hs),
      ← tsum_incomingPiece hn hs, ENNReal.ofReal_tsum_of_nonneg]
    · apply tsum_congr
      intro q
      rw [Real.enorm_of_nonneg (incomingPiece_nonneg hn q hs)]
    · intro q
      exact incomingPiece_nonneg hn q hs
    · exact hsummable hs
  have hfinite :
      (∑' q : {q : ℕ // 2 ≤ q}, ∫⁻ s, ‖incomingPiece n q s‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun q ↦ (hmeas q).enorm)]
    have heq :
        (∫⁻ s, ∑' q : {q : ℕ // 2 ≤ q}, ‖incomingPiece n q s‖ₑ ∂μ) =
          ∫⁻ s, ‖incomingIntegrand n s‖ₑ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact henorm s hs
    rw [heq]
    exact (incomingIntegrand_integrable hn).2.ne
  have hswap := integral_tsum hmeas hfinite
  have hleft :
      (∫ s, ∑' q : {q : ℕ // 2 ≤ q}, incomingPiece n q s ∂μ) =
        ∫ s in Ioi (1 : ℝ), incomingIntegrand n s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tsum_incomingPiece hn hs
  simpa [μ] using hswap.symm.trans hleft

/-- Exact source-invariance on positive integers, in the natural subtype indexing used by
`analyticSeries`. -/
theorem tsum_incomingWeight_subtype {n : ℕ} (hn : 1 ≤ n) :
    (∑' q : {q : ℕ // 2 ≤ q}, incomingWeight n q.1) = nuLambda n := by
  calc
    (∑' q : {q : ℕ // 2 ≤ q}, incomingWeight n q.1) =
        ∑' q : {q : ℕ // 2 ≤ q}, ∫ s in Ioi (1 : ℝ), incomingPiece n q s := by
          apply tsum_congr
          intro q
          exact (integral_incomingPiece hn q).symm
    _ = ∫ s in Ioi (1 : ℝ), incomingIntegrand n s := tsum_integral_incomingPiece hn
    _ = nuLambda n := integral_incomingIntegrand hn

lemma modelIntegrable {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun s : ℝ ↦ Real.log (n : ℝ) / Real.rpow (n : ℝ) s) (Ioi 1) :=
  modelIntegrableAux hn

lemma nuLambdaIntegrable {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (nuLambdaIntegrand n) (Ioi (1 : ℝ)) :=
  nuLambdaIntegrableAux hn

lemma nuLambda_nonneg (n : ℕ) : 0 ≤ nuLambda n := by
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · have : n = 0 := by omega
    simp [this]
  · simp
  · have hn2 : 2 ≤ n := by omega
    rw [nuLambda_of_two_le hn2]
    exact integral_nonneg_of_ae <| ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      nuLambdaIntegrand_nonneg hn2 hs

lemma nuLambdaIntegrand_pos {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 < s) :
    0 < nuLambdaIntegrand n s := by
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  exact div_pos (Real.log_pos hnreal)
    (mul_pos (zetaSeries_pos hs)
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hnreal) s))

lemma nuLambda_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nuLambda n := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · have hn2 : 2 ≤ n := by omega
    rw [nuLambda_of_two_le hn2]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        (nuLambdaIntegrand_nonneg hn2 hs)) (nuLambdaIntegrable hn2)).2 ?_
    have hsubset : Ioo (1 : ℝ) 2 ⊆ Function.support (nuLambdaIntegrand n) ∩ Ioi 1 := by
      intro s hs
      exact ⟨ne_of_gt (nuLambdaIntegrand_pos hn2 hs.1), hs.1⟩
    have hmeasure : volume (Ioo (1 : ℝ) 2) = 1 := by norm_num
    calc
      0 < volume (Ioo (1 : ℝ) 2) := by rw [hmeasure]; norm_num
      _ ≤ volume (Function.support (nuLambdaIntegrand n) ∩ Ioi 1) := measure_mono hsubset

lemma summable_incomingWeight_subtype {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : {q : ℕ // 2 ≤ q} ↦ incomingWeight n q.1) := by
  by_contra hsum
  have hz := tsum_eq_zero_of_not_summable hsum
  rw [tsum_incomingWeight_subtype hn] at hz
  exact (nuLambda_pos hn).ne' hz

lemma hasSum_incomingWeight_subtype {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun q : {q : ℕ // 2 ≤ q} ↦ incomingWeight n q.1) (nuLambda n) := by
  rw [← tsum_incomingWeight_subtype hn]
  exact (summable_incomingWeight_subtype hn).hasSum

lemma integral_sub_one_mul_rpowNeg {n : ℕ} (hn : 2 ≤ n) :
    ∫ s in Ioi (1 : ℝ), (s - 1) * Real.rpow (n : ℝ) (-s) =
      1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  let L : ℝ := Real.log (n : ℝ)
  let F : ℝ → ℝ := fun s ↦ -((s - 1) / L + 1 / L ^ 2) * Real.rpow (n : ℝ) (-s)
  let g : ℝ → ℝ := fun s ↦ (s - 1) * Real.rpow (n : ℝ) (-s)
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hL : 0 < L := Real.log_pos hnreal
  have hderiv (s : ℝ) : HasDerivAt F (g s) s := by
    have hA : HasDerivAt (fun t : ℝ ↦ -((t - 1) / L + 1 / L ^ 2)) (-1 / L) s := by
      have hA0 := (((hasDerivAt_id s).sub_const 1).div_const L).add_const
        (1 / L ^ 2) |>.neg
      change HasDerivAt (fun t : ℝ ↦ -((t - 1) / L + 1 / L ^ 2)) (-(1 / L)) s at hA0
      exact hA0.congr_deriv (by ring)
    have hB := rpowNeg_hasDerivAt (le_trans (by decide : 1 ≤ 2) hn) s
    have hval :
        (-1 / L) * Real.rpow (n : ℝ) (-s) +
            (-((s - 1) / L + 1 / L ^ 2)) *
              (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s)) =
          (s - 1) * Real.rpow (n : ℝ) (-s) := by
      have hlogne : Real.log (n : ℝ) ≠ 0 := by simpa only [L] using hL.ne'
      field_simp [hL.ne', hlogne]
      ring
    have hprod := hA.mul hB
    change HasDerivAt
      (fun t : ℝ ↦ -((t - 1) / L + 1 / L ^ 2) * Real.rpow (n : ℝ) (-t))
      ((-1 / L) * Real.rpow (n : ℝ) (-s) +
        (-((s - 1) / L + 1 / L ^ 2)) *
          (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s))) s at hprod
    exact hprod.congr_deriv hval
  have hg_nonneg (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) : 0 ≤ g s := by
    exact mul_nonneg (sub_nonneg.mpr hs.le) (Real.rpow_nonneg (by positivity) _)
  have hB : Tendsto (fun s : ℝ ↦ Real.rpow (n : ℝ) (-s)) atTop (nhds 0) :=
    tendsto_rpowNeg_atTop hn
  have hSB : Tendsto (fun s : ℝ ↦ s * Real.rpow (n : ℝ) (-s)) atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) L hL
    convert h using 1
    funext s
    rw [Real.rpow_eq_pow, Real.rpow_one,
      Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ))]
    congr 1
    dsimp only [L]
    ring_nf
  have hFtop : Tendsto F atTop (nhds 0) := by
    have haffine : Tendsto
        (fun s : ℝ ↦ -((s - 1) / L + 1 / L ^ 2) * Real.rpow (n : ℝ) (-s))
        atTop (nhds 0) := by
      have hdecomp : (fun s : ℝ ↦ -((s - 1) / L + 1 / L ^ 2) *
          Real.rpow (n : ℝ) (-s)) =
          fun s ↦ (-1 / L) * (s * Real.rpow (n : ℝ) (-s)) +
            (1 / L - 1 / L ^ 2) * Real.rpow (n : ℝ) (-s) := by
        funext s
        ring
      rw [hdecomp]
      convert (tendsto_const_nhds.mul hSB).add (tendsto_const_nhds.mul hB) using 1
      all_goals ring_nf
    exact haffine
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg
    ((hderiv 1).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s) hg_nonneg hFtop
  simpa [F, g, L, Real.rpow_eq_pow, Real.rpow_neg_one] using hFTC

lemma sqSharpModel_integrable_and_integral {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun s : ℝ ↦ (s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)) (Ioi 1) ∧
      (∫ s in Ioi (1 : ℝ), (s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)) =
        2 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
  let L : ℝ := Real.log (n : ℝ)
  let F : ℝ → ℝ := fun s ↦
    -((s - 1) ^ 2 / L + 2 * (s - 1) / L ^ 2 + 2 / L ^ 3) *
      Real.rpow (n : ℝ) (-s)
  let g : ℝ → ℝ := fun s ↦ (s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hL : 0 < L := Real.log_pos hnreal
  have hderiv (s : ℝ) : HasDerivAt F (g s) s := by
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ -((t - 1) ^ 2 / L + 2 * (t - 1) / L ^ 2 + 2 / L ^ 3))
        (-(2 * (s - 1) / L + 2 / L ^ 2)) s := by
      have hpoly0 := (((((hasDerivAt_id s).sub_const 1).pow 2).div_const L).add
        ((((hasDerivAt_id s).sub_const 1).const_mul 2).div_const (L ^ 2))).add_const
          (2 / L ^ 3) |>.neg
      refine (hpoly0.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
      · intro t
        simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, id_eq]
      · norm_num
    have hB := rpowNeg_hasDerivAt (le_trans (by decide : 1 ≤ 2) hn) s
    have hval :
        (-(2 * (s - 1) / L + 2 / L ^ 2)) * Real.rpow (n : ℝ) (-s) +
            (-((s - 1) ^ 2 / L + 2 * (s - 1) / L ^ 2 + 2 / L ^ 3)) *
              (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s)) =
          (s - 1) ^ 2 * Real.rpow (n : ℝ) (-s) := by
      have hlogne : Real.log (n : ℝ) ≠ 0 := by simpa only [L] using hL.ne'
      field_simp [hL.ne', hlogne]
      ring
    have hprod := hpoly.mul hB
    change HasDerivAt
      (fun t : ℝ ↦
        -((t - 1) ^ 2 / L + 2 * (t - 1) / L ^ 2 + 2 / L ^ 3) *
          Real.rpow (n : ℝ) (-t))
      ((-(2 * (s - 1) / L + 2 / L ^ 2)) * Real.rpow (n : ℝ) (-s) +
        (-((s - 1) ^ 2 / L + 2 * (s - 1) / L ^ 2 + 2 / L ^ 3)) *
          (Real.log (n : ℝ) * -1 * Real.rpow (n : ℝ) (-s))) s at hprod
    exact hprod.congr_deriv hval
  have hg_nonneg (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) : 0 ≤ g s := by
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hB := tendsto_rpowNeg_atTop hn
  have hSB : Tendsto (fun s : ℝ ↦ s * Real.rpow (n : ℝ) (-s)) atTop (nhds 0) := by
    convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 L hL using 1
    funext s
    rw [Real.rpow_eq_pow, Real.rpow_one,
      Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ))]
    congr 1
    dsimp only [L]
    ring_nf
  have hS2B : Tendsto (fun s : ℝ ↦ s ^ 2 * Real.rpow (n : ℝ) (-s)) atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 L hL
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [Real.rpow_eq_pow, Real.rpow_two s,
      Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ))]
    congr 1
    dsimp only [L]
    ring_nf
  have hFtop : Tendsto F atTop (nhds 0) := by
    have hdecomp : F = fun s ↦
        (-1 / L) * (s ^ 2 * Real.rpow (n : ℝ) (-s)) +
        (2 / L - 2 / L ^ 2) * (s * Real.rpow (n : ℝ) (-s)) +
        (-1 / L + 2 / L ^ 2 - 2 / L ^ 3) * Real.rpow (n : ℝ) (-s) := by
      funext s
      dsimp [F]
      ring
    rw [hdecomp]
    convert ((tendsto_const_nhds.mul hS2B).add (tendsto_const_nhds.mul hSB)).add
      (tendsto_const_nhds.mul hB) using 1
    all_goals ring_nf
  have hint : IntegrableOn g (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg ((hderiv 1).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s) hg_nonneg hFtop
  refine ⟨hint, ?_⟩
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg
    ((hderiv 1).continuousAt.continuousWithinAt) (fun s hs ↦ hderiv s) hg_nonneg hFtop
  simpa [F, g, L, Real.rpow_eq_pow, Real.rpow_neg_one, div_eq_mul_inv, mul_inv_rev,
    mul_assoc] using hFTC

lemma inverseZeta_lower {s : ℝ} (hs : 1 < s) :
    (s - 1) / s ≤ inverseZeta s := by
  have hspos : 0 < s := lt_trans zero_lt_one hs
  have hupper := zetaSeries_le_one_add_inv_sub_one hs
  have hzpos := zetaSeries_pos hs
  have hden : 1 + 1 / (s - 1) = s / (s - 1) := by
    field_simp [sub_ne_zero.mpr hs.ne']
    ring
  have hrecip := one_div_le_one_div_of_le hzpos hupper
  have : 1 / (s / (s - 1)) = (s - 1) / s := by field_simp [hspos.ne', sub_ne_zero.mpr hs.ne']
  change (s - 1) / s ≤ 1 / Erdos164.zetaSeries s
  rw [← this, ← hden]
  exact hrecip

lemma sharpDifference_pointwise {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 < s) :
    0 ≤ Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) -
        nuLambdaIntegrand n s ∧
    Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) -
        nuLambdaIntegrand n s ≤
      Real.log (n : ℝ) * ((s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)) := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn))
  have hpow : 0 ≤ Real.rpow (n : ℝ) (-s) := Real.rpow_nonneg (by positivity) _
  have hu := inverseZeta_le_sub_one hs
  have hl := inverseZeta_lower hs
  rw [nuLambdaIntegrand_eq n hs]
  have hC : 0 ≤ Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s) :=
    mul_nonneg hlog.le hpow
  constructor
  · calc
      0 ≤ ((s - 1) - inverseZeta s) *
          (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) :=
        mul_nonneg (sub_nonneg.mpr hu) hC
      _ = Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) -
          inverseZeta s * (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) := by ring
  · have hspos : 0 < s := lt_trans zero_lt_one hs
    have halg : (s - 1) - inverseZeta s ≤ (s - 1) ^ 2 := by
      calc
        (s - 1) - inverseZeta s ≤ (s - 1) - (s - 1) / s := by linarith
        _ ≤ (s - 1) ^ 2 := by
          have heq : (s - 1) - (s - 1) / s = (s - 1) ^ 2 / s := by
            field_simp [hspos.ne']
          rw [heq]
          apply (div_le_iff₀ hspos).2
          nlinarith [sq_nonneg (s - 1)]
    calc
      Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) -
          inverseZeta s * (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) =
        ((s - 1) - inverseZeta s) *
          (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) := by ring
      _ ≤ (s - 1) ^ 2 *
          (Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s)) :=
        mul_le_mul_of_nonneg_right halg hC
      _ = Real.log (n : ℝ) * ((s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)) := by ring

/-- Uniform pointwise discrepancy estimate from the paper. -/
theorem nuLambda_error_bound {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ doublyHarmonicWeight n - nuLambda n ∧
      doublyHarmonicWeight n - nuLambda n ≤
        2 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn))
  have hnu := nuLambdaIntegrable hn
  have hsq := sqSharpModel_integrable_and_integral hn
  have hsharp : IntegrableOn
      (fun s : ℝ ↦ Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)))
      (Ioi 1) := by
    have hbase := modelIntegrable hn
    have hmajor := hbase.add (hsq.1.const_mul (Real.log (n : ℝ)))
    refine hmajor.mono' ?_ ?_
    · exact (continuous_const.mul
        ((continuous_id.sub continuous_const).mul
          ((Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)).comp
            continuous_neg))).aestronglyMeasurable.mono_measure (Measure.restrict_le_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have ht : 0 ≤ s - 1 := sub_nonneg.mpr hs.le
      have hpow : 0 ≤ Real.rpow (n : ℝ) (-s) := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg (mul_nonneg hlog.le (mul_nonneg ht hpow))]
      change Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) ≤
        Real.log (n : ℝ) / Real.rpow (n : ℝ) s +
          Real.log (n : ℝ) * ((s - 1) ^ 2 * Real.rpow (n : ℝ) (-s))
      have hbase : Real.log (n : ℝ) / Real.rpow (n : ℝ) s =
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s) := by
        rw [div_eq_mul_inv]
        congr 1
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)) s).symm
      rw [hbase]
      have htineq : s - 1 ≤ 1 + (s - 1) ^ 2 := by
        nlinarith [sq_nonneg ((s - 1) - (1 / 2 : ℝ))]
      have hC : 0 ≤ Real.log (n : ℝ) * Real.rpow (n : ℝ) (-s) :=
        mul_nonneg hlog.le hpow
      nlinarith [mul_le_mul_of_nonneg_right htineq hC]
  have hdiffInt := hsharp.sub hnu
  have hnonneg : 0 ≤ ∫ s in Ioi (1 : ℝ),
      Real.log (n : ℝ) * ((s - 1) * Real.rpow (n : ℝ) (-s)) -
        nuLambdaIntegrand n s := by
    exact integral_nonneg_of_ae (μ := volume.restrict (Ioi (1 : ℝ)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦
        (sharpDifference_pointwise hn hs).1)
  have hupper := setIntegral_mono_ae_restrict hdiffInt (hsq.1.const_mul (Real.log (n : ℝ)))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦
      (sharpDifference_pointwise hn hs).2)
  rw [doublyHarmonicWeight, if_pos hn, nuLambda_of_two_le hn]
  have hsharpEval :
      (∫ s in Ioi (1 : ℝ), Real.log (n : ℝ) *
        ((s - 1) * Real.rpow (n : ℝ) (-s))) =
        ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by
    rw [integral_const_mul, integral_sub_one_mul_rpowNeg hn]
    field_simp [hlog.ne', (by positivity : (n : ℝ) ≠ 0)]
  rw [integral_sub hsharp hnu, hsharpEval] at hnonneg
  have hupper' :
      (∫ s in Ioi (1 : ℝ), Real.log (n : ℝ) *
          ((s - 1) * Real.rpow (n : ℝ) (-s))) -
          ∫ s in Ioi (1 : ℝ), nuLambdaIntegrand n s ≤
        ∫ s in Ioi (1 : ℝ), Real.log (n : ℝ) *
          ((s - 1) ^ 2 * Real.rpow (n : ℝ) (-s)) := by
    rw [← integral_sub hsharp hnu]
    exact hupper
  rw [hsharpEval] at hupper'
  constructor
  · exact hnonneg
  · refine hupper'.trans_eq ?_
    rw [integral_const_mul, hsq.2]
    field_simp [hlog.ne', (by positivity : (n : ℝ) ≠ 0)]

/-- The sharp comparison used in the moment estimates.  It is intentionally stated on
`n ≥ 2`, since the exceptional normalizing mass is `nuLambda 1 = 1` whereas the literal
doubly harmonic weight vanishes at `1`. -/
theorem nuLambda_le_doublyHarmonicWeight {n : ℕ} (hn : 2 ≤ n) :
    nuLambda n ≤ doublyHarmonicWeight n :=
  sub_nonneg.mp (nuLambda_error_bound hn).1

/-- The elementary comparison series which controls the total error between the invariant
weight and `1 / (n log n)`. -/
theorem summable_inv_mul_log_sq_from_two :
    Summable (fun n : ℕ =>
      if 2 ≤ n then 1 / ((n : ℝ) * (Real.log n) ^ 2) else 0) := by
  let f : ℕ → ℝ := fun n =>
    if 2 ≤ n then 1 / ((n : ℝ) * (Real.log n) ^ 2) else 0
  have hf_nonneg : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [f, if_pos hn]
    positivity
  have hf_mono : ∀ᶠ n in atTop, f (n + 1) ≤ f n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [f, if_pos hn, if_pos (by omega : 2 ≤ n + 1)]
    gcongr
    · exact mul_pos (Nat.cast_pos.mpr (by omega))
        (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
    · omega
    · omega
  apply (summable_condensed_iff_of_eventually_nonneg hf_nonneg hf_mono).mp
  have hsquare : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := by
    exact Real.summable_one_div_nat_pow.2 (by norm_num)
  refine (hsquare.mul_left (1 / (Real.log 2) ^ 2)).congr ?_
  intro k
  rcases k with _ | k
  · simp [f]
  · have hpow : 2 ≤ 2 ^ (k + 1) := by
      exact Nat.one_lt_pow (by norm_num) (by omega)
    simp only [f, if_pos hpow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    field_simp

/-- The discrepancy is absolutely summable after removing the exceptional value `n = 1`. -/
theorem summable_nuLambda_discrepancy :
    Summable (fun n : ℕ =>
      if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0) := by
  apply Summable.of_nonneg_of_le
  · intro n
    split_ifs with hn
    · exact (nuLambda_error_bound hn).1
    · exact le_rfl
  · intro n
    split_ifs with hn
    · exact (nuLambda_error_bound hn).2
    · positivity
  · refine (summable_inv_mul_log_sq_from_two.mul_left 2).congr ?_
    intro n
    by_cases hn : 2 ≤ n
    · simp only [if_pos hn]
      ring
    · have hsmall : n = 0 ∨ n = 1 := by omega
      rcases hsmall with rfl | rfl <;> norm_num

/-- A finite-set form of the uniform discrepancy estimate. -/
theorem finite_sum_nuLambda_discrepancy_le_tsum (S : Finset ℕ) :
    ∑ n ∈ S, (if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0) ≤
      ∑' n : ℕ, (if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0) := by
  exact summable_nuLambda_discrepancy.sum_le_tsum S fun n _ ↦ by
    split_ifs with hn
    · exact (nuLambda_error_bound hn).1
    · exact le_rfl

end
end

/-! ### Upstream module `ErdosProblems/Erdos1217/Density.lean` -/

section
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
# Erdős Problem 1217: the density transfer

This file proves the Abel-summation implication used to pass from positive
lower logarithmic density to positive doubly-harmonic upper density.  The
strong form keeps the sharp constant:

`lowerLogDensity A ≤ weightedRate A`.
-/

open _root_.Filter _root_.MeasureTheory _root_.Finset
lemma lowerLogDensity_le_lowerLogDensityNat (A : Set ℕ) :
    lowerLogDensity A ≤ lowerLogDensityNat A := by
  unfold lowerLogDensity lowerLogDensityNat
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop).liminf_le_liminf_comp
      (u := lowerLogDensityTerm A)
  have hterm : (fun N : ℕ ↦ lowerLogDensityTerm A (N : ℝ)) =
      lowerLogDensityTermNat A := by
    funext N
    simp [lowerLogDensityTerm, lowerLogDensityTermNat, harmonicMass, harmonicMassNat,
      positiveBelow, positiveBelowNat]
  rw [← hterm]
  simpa [Function.comp_def] using h

lemma weightedRateNat_le_weightedRate (A : Set ℕ) :
    weightedRateNat A ≤ weightedRate A := by
  unfold weightedRateNat weightedRate
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop).limsup_comp_le_limsup
      (u := weightedTerm A)
  have hterm : (fun N : ℕ ↦ weightedTerm A (N : ℝ)) = weightedTermNat A := by
    funext N
    simp [weightedTerm, weightedTermNat, weightedMass, weightedMassNat,
      positiveBelow, positiveBelowNat]
  rw [← hterm]
  simpa [Function.comp_def] using h

private lemma tendsto_log_ratio_of_ratio {l : Filter ι} {u v : ι → ℝ}
    (huv : Tendsto (fun i ↦ u i / v i) l (nhds 1))
    (hv : Tendsto v l atTop) (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hv_pos : ∀ᶠ i in l, 0 < v i) :
    Tendsto (fun i ↦ Real.log (u i) / Real.log (v i)) l (nhds 1) := by
  have hlogratio : Tendsto (fun i ↦ Real.log (u i / v i)) l (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp huv
  have hsmall : Tendsto (fun i ↦ Real.log (u i / v i) / Real.log (v i)) l (nhds 0) :=
    hlogratio.div_atTop (Real.tendsto_log_atTop.comp hv)
  have hmain := hsmall.add_const 1
  have heq : (fun i ↦ Real.log (u i / v i) / Real.log (v i) + 1) =ᶠ[l]
      fun i ↦ Real.log (u i) / Real.log (v i) := by
    filter_upwards [hu_pos, hv_pos, hv.eventually (eventually_gt_atTop 1)]
      with i hui hvi hvi1
    rw [Real.log_div hui.ne' hvi.ne']
    have hlogv : Real.log (v i) ≠ 0 := (Real.log_pos hvi1).ne'
    field_simp
    ring
  simpa only [zero_add] using hmain.congr' heq

private lemma tendsto_log_log_ceil_div :
    Tendsto (fun x : ℝ ↦
      Real.log (Real.log (⌈x⌉₊ : ℝ)) / Real.log (Real.log x)) atTop (nhds 1) := by
  have hceil : Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ) / x) atTop (nhds 1) :=
    tendsto_nat_ceil_div_atTop
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (⌈x⌉₊ : ℝ) / Real.log x)
      atTop (nhds 1) := by
    apply tendsto_log_ratio_of_ratio hceil tendsto_id
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact_mod_cast Nat.ceil_pos.mpr hx
    · exact eventually_gt_atTop 0
  apply tendsto_log_ratio_of_ratio hlog (Real.tendsto_log_atTop.comp tendsto_id)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact Real.log_pos <| hx.trans_le (Nat.le_ceil x)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact Real.log_pos hx

private noncomputable def ceilLogLogFactor (x : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.log (Real.log (⌈x⌉₊ : ℝ)) / Real.log (Real.log x))

private lemma tendsto_ceilLogLogFactor :
    Tendsto ceilLogLogFactor atTop (nhds 1) := by
  change Tendsto (fun x : ℝ ↦ ENNReal.ofReal
    (Real.log (Real.log (⌈x⌉₊ : ℝ)) / Real.log (Real.log x))) atTop (nhds 1)
  simpa using ENNReal.tendsto_ofReal tendsto_log_log_ceil_div

private lemma weightedTerm_eq_factor_mul_eventually (A : Set ℕ) :
    ∀ᶠ x : ℝ in atTop,
      weightedTerm A x = ceilLogLogFactor x * weightedTermNat A ⌈x⌉₊ := by
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hceilTop : Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hloglogceil : Tendsto (fun x : ℝ ↦ Real.log (Real.log (⌈x⌉₊ : ℝ)))
      atTop atTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hceilTop)
  filter_upwards [hloglog.eventually (eventually_gt_atTop 0),
    hloglogceil.eventually (eventually_gt_atTop 0)] with x hx hceilx
  have hmass : weightedMass A x = weightedMassNat A ⌈x⌉₊ := by
    simp [weightedMass, weightedMassNat, positiveBelow, positiveBelowNat]
  rw [weightedTerm, weightedTermNat, hmass, ceilLogLogFactor]
  rw [← ENNReal.ofReal_mul (div_nonneg hceilx.le hx.le)]
  apply congrArg ENNReal.ofReal
  field_simp [hx.ne', hceilx.ne']

lemma weightedRate_le_weightedRateNat (A : Set ℕ) :
    weightedRate A ≤ weightedRateNat A := by
  let q : ℝ → ENNReal := ceilLogLogFactor
  let u : ℝ → ENNReal := fun x ↦ weightedTermNat A ⌈x⌉₊
  have hq : Tendsto q atTop (nhds 1) := tendsto_ceilLogLogFactor
  have hq_limsup : Filter.limsup q atTop = 1 := hq.limsup_eq
  have hu : Filter.limsup u atTop ≤ weightedRateNat A := by
    have h := (tendsto_nat_ceil_atTop :
      Tendsto (fun x : ℝ ↦ ⌈x⌉₊) atTop atTop).limsup_comp_le_limsup
        (u := weightedTermNat A)
    simpa [u, weightedRateNat, Function.comp_def] using h
  have hprod : Filter.limsup (q * u) atTop ≤
      Filter.limsup q atTop * Filter.limsup u atTop := by
    apply ENNReal.limsup_mul_le'
    · left
      simp [hq_limsup]
    · left
      simp [hq_limsup]
  unfold weightedRate
  calc
    Filter.limsup (weightedTerm A) atTop = Filter.limsup (q * u) atTop := by
      apply Filter.limsup_congr
      filter_upwards [weightedTerm_eq_factor_mul_eventually A] with x hx
      simpa [q, u, Pi.mul_apply] using hx
    _ ≤ Filter.limsup q atTop * Filter.limsup u atTop := hprod
    _ = Filter.limsup u atTop := by rw [hq_limsup, one_mul]
    _ ≤ weightedRateNat A := hu

/-- Real and natural half-open cutoffs give the same weighted limsup. -/
theorem weightedRate_eq_weightedRateNat (A : Set ℕ) :
    weightedRate A = weightedRateNat A :=
  le_antisymm (weightedRate_le_weightedRateNat A) (weightedRateNat_le_weightedRate A)

private lemma chainTerm_eq_factor_mul_eventually (c : ℕ → ℕ) :
    ∀ᶠ x : ℝ in atTop,
      chainTerm c x = ceilLogLogFactor x * chainTermNat c ⌈x⌉₊ := by
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hceilTop : Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hloglogceil : Tendsto (fun x : ℝ ↦ Real.log (Real.log (⌈x⌉₊ : ℝ)))
      atTop atTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hceilTop)
  filter_upwards [hloglog.eventually (eventually_gt_atTop 0),
    hloglogceil.eventually (eventually_gt_atTop 0)] with x hx hceilx
  have hcount : chainCount c x = chainCountNat c ⌈x⌉₊ := by
    simp [chainCount, chainCountNat, positiveBelow, positiveBelowNat]
  rw [chainTerm, chainTermNat, hcount, ceilLogLogFactor]
  rw [← ENNReal.ofReal_mul (div_nonneg hceilx.le hx.le)]
  apply congrArg ENNReal.ofReal
  field_simp [hx.ne', hceilx.ne']

lemma chainRate_le_chainRateNat (c : ℕ → ℕ) : chainRate c ≤ chainRateNat c := by
  let q : ℝ → ENNReal := ceilLogLogFactor
  let u : ℝ → ENNReal := fun x ↦ chainTermNat c ⌈x⌉₊
  have hq : Tendsto q atTop (nhds 1) := tendsto_ceilLogLogFactor
  have hq_limsup : Filter.limsup q atTop = 1 := hq.limsup_eq
  have hu : Filter.limsup u atTop ≤ chainRateNat c := by
    have h := (tendsto_nat_ceil_atTop :
      Tendsto (fun x : ℝ ↦ ⌈x⌉₊) atTop atTop).limsup_comp_le_limsup
        (u := chainTermNat c)
    simpa [u, chainRateNat, Function.comp_def] using h
  have hprod : Filter.limsup (q * u) atTop ≤
      Filter.limsup q atTop * Filter.limsup u atTop := by
    apply ENNReal.limsup_mul_le'
    · left
      simp [hq_limsup]
    · left
      simp [hq_limsup]
  unfold chainRate
  calc
    Filter.limsup (chainTerm c) atTop = Filter.limsup (q * u) atTop := by
      apply Filter.limsup_congr
      filter_upwards [chainTerm_eq_factor_mul_eventually c] with x hx
      simpa [q, u, Pi.mul_apply] using hx
    _ ≤ Filter.limsup q atTop * Filter.limsup u atTop := hprod
    _ = Filter.limsup u atTop := by rw [hq_limsup, one_mul]
    _ ≤ chainRateNat c := hu

lemma chainRateNat_le_chainRate (c : ℕ → ℕ) : chainRateNat c ≤ chainRate c := by
  unfold chainRateNat chainRate
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop).limsup_comp_le_limsup
      (u := chainTerm c)
  have hterm : (fun N : ℕ ↦ chainTerm c (N : ℝ)) = chainTermNat c := by
    funext N
    simp [chainTerm, chainTermNat, chainCount, chainCountNat, positiveBelow, positiveBelowNat]
  rw [← hterm]
  simpa [Function.comp_def] using h

/-- Real and natural half-open cutoffs give the same chain-count limsup. -/
theorem chainRate_eq_chainRateNat (c : ℕ → ℕ) : chainRate c = chainRateNat c :=
  le_antisymm (chainRate_le_chainRateNat c) (chainRateNat_le_chainRate c)

private noncomputable def harmonicCoeff (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

private lemma harmonicCoeff_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ harmonicCoeff A n := by
  simp only [harmonicCoeff]
  split_ifs <;> positivity

private lemma sum_harmonicCoeff_Icc (A : Set ℕ) (N : ℕ) :
    ∑ n ∈ Icc 0 N, harmonicCoeff A n = harmonicMassNat A (N + 1) := by
  classical
  rw [harmonicMassNat, positiveBelowNat]
  rw [sum_filter]
  change (∑ n ∈ Icc 0 N, if n ∈ A then (n : ℝ)⁻¹ else 0) =
    ∑ n ∈ Ico 1 (N + 1), if n ∈ A then (n : ℝ)⁻¹ else 0
  symm
  refine sum_subset ?_ ?_
  · intro n hn
    simp only [mem_Ico] at hn
    simp only [mem_Icc]
    omega
  · intro n hn hnot
    simp only [mem_Icc] at hn
    simp only [mem_Ico, not_and_or, not_lt] at hnot
    have hn0 : n = 0 := by omega
    subst n
    simp

private noncomputable def partialHarmonicMass (A : Set ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, harmonicCoeff A n

private lemma finite_abel_inv_log (A : Set ℕ) {m N : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    ∑ n ∈ Ioc m N, (Real.log (n : ℝ))⁻¹ * harmonicCoeff A n =
      (Real.log (N : ℝ))⁻¹ * partialHarmonicMass A N -
        (Real.log (m : ℝ))⁻¹ * partialHarmonicMass A m +
          ∫ t in Set.Ioc (m : ℝ) N,
            partialHarmonicMass A t / (t * Real.log t ^ 2) := by
  have hAbel := sum_mul_eq_sub_sub_integral_mul'
    (c := harmonicCoeff A) (f := fun t : ℝ ↦ (Real.log t)⁻¹) hmN
    (fun t ht ↦ by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ht2 : (2 : ℝ) ≤ t := hmR.trans ht.1
      exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ht2 : (2 : ℝ) ≤ t := hmR.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog : Real.log t ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one ?_ ?_)
        · linarith
        · linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hIntegral :
      ∫ t in Set.Ioc (m : ℝ) N,
          deriv (fun t : ℝ ↦ (Real.log t)⁻¹) t * partialHarmonicMass A t =
        - ∫ t in Set.Ioc (m : ℝ) N,
          partialHarmonicMass A t / (t * Real.log t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    rw [Real.deriv_inv_log_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have hIntegral' :
      ∫ t in Set.Ioc (m : ℝ) N,
          deriv (fun t : ℝ ↦ (Real.log t)⁻¹) t *
            ∑ k ∈ Icc 0 ⌊t⌋₊, harmonicCoeff A k =
        - ∫ t in Set.Ioc (m : ℝ) N,
          (∑ k ∈ Icc 0 ⌊t⌋₊, harmonicCoeff A k) /
            (t * Real.log t ^ 2) := by
    simpa only [partialHarmonicMass] using hIntegral
  rw [hAbel]
  simp only [partialHarmonicMass, Nat.floor_natCast]
  rw [hIntegral']
  ring

private lemma integral_inv_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (t * Real.log t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  apply intervalIntegral.integral_deriv_eq_sub'
      (fun t : ℝ ↦ Real.log (Real.log t))
  · funext t
    rw [Real.deriv_log_log_apply]
    ring
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact Real.differentiableAt_log_log
      (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ha.trans_le ht.1]
    have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (ha.trans_le ht.1))
    exact ContinuousAt.continuousWithinAt <|
      continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlog)

/-- Finite Abel summation in the precise form needed for the density passage. -/
private lemma weightedMassNat_lower_of_harmonic (A : Set ℕ) {M N : ℕ} {d : ℝ}
    (hM : 2 ≤ M) (hMN : M ≤ N) (hd : 0 ≤ d)
    (hH : ∀ K, M ≤ K → d * Real.log K ≤ harmonicMassNat A K) :
    d * (Real.log (Real.log N) - Real.log (Real.log M)) -
        harmonicMassNat A (M + 1) / Real.log M ≤ weightedMassNat A (N + 1) := by
  classical
  let c : ℕ → ℝ := harmonicCoeff A
  have hMreal : (1 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 2) hM)
  have hNreal : (1 : ℝ) < N := hMreal.trans_le (by exact_mod_cast hMN)
  have habel := finite_abel_inv_log A hM hMN
  have hsum (K : ℕ) : ∑ k ∈ Icc 0 K, c k = harmonicMassNat A (K + 1) := by
    exact sum_harmonicCoeff_Icc A K
  have hsum_nonneg (K : ℕ) : 0 ≤ ∑ k ∈ Icc 0 K, c k :=
    sum_nonneg fun k hk ↦ harmonicCoeff_nonneg A k
  have hweighted :
      ∑ k ∈ Ioc M N, (Real.log (k : ℝ))⁻¹ * c k ≤ weightedMassNat A (N + 1) := by
    rw [weightedMassNat, positiveBelowNat]
    calc
      ∑ k ∈ Ioc M N, (Real.log (k : ℝ))⁻¹ * c k =
          ∑ k ∈ Ioc M N,
            if k ∈ A then doublyHarmonicWeight k else 0 := by
              apply sum_congr rfl
              intro k hk
              have hk2 : 2 ≤ k := hM.trans (mem_Ioc.mp hk).1.le
              simp only [c, harmonicCoeff, doublyHarmonicWeight, if_pos hk2]
              by_cases hkA : k ∈ A
              · simp only [if_pos hkA]
                rw [mul_inv]
                ring
              · simp only [if_neg hkA, mul_zero]
      _ ≤ ∑ k ∈ Ico 1 (N + 1),
            if k ∈ A then doublyHarmonicWeight k else 0 := by
              refine sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro k hk
                rw [mem_Ioc] at hk
                rw [mem_Ico]
                omega
              · intro k hk hkn
                split_ifs
                · simp only [doublyHarmonicWeight]
                  split_ifs <;> positivity
                · exact le_rfl
      _ = ∑ k ∈ (Ico 1 (N + 1)).filter (fun k ↦ k ∈ A),
            doublyHarmonicWeight k := by
              rw [sum_filter]
      _ = _ := rfl
  have hkernel_integrable : IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ 2))
      (Set.Icc (M : ℝ) N) := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have ht1 : 1 < t := hMreal.trans_le ht.1
    have ht0 : t ≠ 0 := by positivity
    have hlog : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.log_pos ht1))
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) (mul_ne_zero ht0 hlog)
  have hpositive_integrable : IntervalIntegrable
      (fun t : ℝ ↦ partialHarmonicMass A t / (t * Real.log t ^ 2)) volume M N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hMN)]
    simpa only [partialHarmonicMass, c, div_eq_mul_inv, one_mul, mul_comm] using
      integrableOn_mul_sum_Icc (m := 0) c (by positivity) hkernel_integrable
  have hmodel_integrable : IntervalIntegrable (fun t : ℝ ↦ d * (1 / (t * Real.log t)))
      volume M N := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le (by exact_mod_cast hMN)] at ht
    have ht0 : t ≠ 0 := by linarith [hMreal.trans_le ht.1]
    have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (hMreal.trans_le ht.1))
    exact ContinuousAt.continuousWithinAt <| continuousAt_const.mul <|
      continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlog)
  have hintegral : d * (Real.log (Real.log N) - Real.log (Real.log M)) ≤
      ∫ t in M..N, partialHarmonicMass A t / (t * Real.log t ^ 2) := by
    rw [← integral_inv_mul_log hMreal (by exact_mod_cast hMN),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast hMN)
      hmodel_integrable hpositive_integrable ?_
    intro t ht
    have ht1 : 1 < t := hMreal.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hfloor : M ≤ ⌊t⌋₊ := by
      exact Nat.le_floor ht.1
    have hK : M ≤ ⌊t⌋₊ + 1 := hfloor.trans (Nat.le_succ _)
    have htK : t ≤ (⌊t⌋₊ + 1 : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
    have hlog_le : Real.log t ≤ Real.log (⌊t⌋₊ + 1 : ℕ) :=
      Real.log_le_log ht0 htK
    have hmass : d * Real.log t ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
      rw [hsum]
      exact (mul_le_mul_of_nonneg_left hlog_le hd).trans (hH _ hK)
    have hden : 0 < t * Real.log t ^ 2 := mul_pos ht0 (sq_pos_of_pos hlogt)
    have heq : d * (1 / (t * Real.log t)) =
        d * Real.log t / (t * Real.log t ^ 2) := by
      field_simp
    rw [heq, partialHarmonicMass]
    exact div_le_div_of_nonneg_right hmass hden.le
  have hpartial_nat (K : ℕ) : partialHarmonicMass A K = harmonicMassNat A (K + 1) := by
    simp only [partialHarmonicMass, Nat.floor_natCast, sum_harmonicCoeff_Icc]
  rw [hpartial_nat N, hpartial_nat M,
    ← intervalIntegral.integral_of_le (by exact_mod_cast hMN)] at habel
  have hboundary : 0 ≤ (Real.log (N : ℝ))⁻¹ * harmonicMassNat A (N + 1) :=
    mul_nonneg (inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (by omega : N ≠ 0))))) (by simpa [hsum] using hsum_nonneg N)
  calc
    d * (Real.log (Real.log N) - Real.log (Real.log M)) -
          harmonicMassNat A (M + 1) / Real.log M
        ≤ (Real.log (N : ℝ))⁻¹ * harmonicMassNat A (N + 1) -
            (Real.log (M : ℝ))⁻¹ * harmonicMassNat A (M + 1) +
              ∫ t in M..N, partialHarmonicMass A t / (t * Real.log t ^ 2) := by
          rw [div_eq_mul_inv]
          nlinarith [hintegral, hboundary]
    _ = ∑ k ∈ Ioc M N, (Real.log (k : ℝ))⁻¹ * c k := habel.symm
    _ ≤ _ := hweighted

private lemma log_log_succ_le_add_one {N : ℕ} (hN : 3 ≤ N) :
    Real.log (Real.log (N + 1 : ℕ)) ≤ Real.log (Real.log N) + 1 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hsuccpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hNsq : N + 1 ≤ N ^ 2 := by nlinarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogsucc : 0 < Real.log (N + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
  have hlog : Real.log (N + 1 : ℕ) ≤ 2 * Real.log N := by
    calc
      Real.log (N + 1 : ℕ) ≤ Real.log ((N : ℝ) ^ 2) := by
        apply Real.log_le_log hsuccpos
        exact_mod_cast hNsq
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  calc
    Real.log (Real.log (N + 1 : ℕ)) ≤ Real.log (2 * Real.log N) :=
      Real.log_le_log hlogsucc hlog
    _ = Real.log 2 + Real.log (Real.log N) := by rw [Real.log_mul] <;> positivity
    _ ≤ Real.log (Real.log N) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma lowerLogDensityNat_le_weightedRateNat (A : Set ℕ) :
    lowerLogDensityNat A ≤ weightedRateNat A := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
  have hrs : (s : ℝ) < (r : ℝ) := by exact_mod_cast hs
  have hrlower : (r : ENNReal) <
      Filter.liminf (lowerLogDensityTermNat A) atTop := by
    simpa [lowerLogDensityNat] using hr
  have heventual := eventually_lt_of_lt_liminf hrlower
  rcases eventually_atTop.mp heventual with ⟨M₀, hM₀⟩
  let M : ℕ := max M₀ 3
  have hM3 : 3 ≤ M := le_max_right _ _
  have hM2 : 2 ≤ M := (by omega : 2 ≤ 3).trans hM3
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hH : ∀ K, M ≤ K → (r : ℝ) * Real.log K ≤ harmonicMassNat A K := by
    intro K hMK
    have hterm := hM₀ K (hM₀M.trans hMK)
    have hratio : (r : ℝ) < harmonicMassNat A K / Real.log K := by
      simpa [lowerLogDensityTermNat] using hterm
    have hlogK : 0 < Real.log (K : ℝ) :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 3) (hM3.trans hMK)))
    exact ((lt_div_iff₀ hlogK).mp hratio).le
  let C : ℝ := (r : ℝ) * Real.log (Real.log M) +
    harmonicMassNat A (M + 1) / Real.log M
  have hgap : 0 < (r : ℝ) - (s : ℝ) := sub_pos.mpr hrs
  have hloglog : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlarge : ∀ᶠ N : ℕ in atTop,
      (C + (s : ℝ)) / ((r : ℝ) - (s : ℝ)) < Real.log (Real.log N) :=
    hloglog.eventually_gt_atTop _
  have hden_event : ∀ᶠ N : ℕ in atTop,
      0 < Real.log (Real.log (N + 1 : ℕ)) :=
    (hloglog.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)
  have hterms : ∀ᶠ N : ℕ in atTop,
      (s : ENNReal) ≤ weightedTermNat A (N + 1) := by
    filter_upwards [hlarge, hden_event, eventually_ge_atTop M] with N hlargeN hden hMN
    have hN3 : 3 ≤ N := hM3.trans hMN
    have hfinite := weightedMassNat_lower_of_harmonic A hM2 hMN
      (show 0 ≤ (r : ℝ) by positivity) hH
    have hshift := log_log_succ_le_add_one hN3
    have hthreshold : C + (s : ℝ) <
        ((r : ℝ) - (s : ℝ)) * Real.log (Real.log N) := by
      nlinarith [(div_lt_iff₀ hgap).mp hlargeN]
    have hmass : (s : ℝ) * Real.log (Real.log (N + 1 : ℕ)) ≤
        weightedMassNat A (N + 1) := by
      have hs0 : (0 : ℝ) ≤ s := by positivity
      have hpre : (s : ℝ) * Real.log (Real.log (N + 1 : ℕ)) ≤
          (r : ℝ) * (Real.log (Real.log N) - Real.log (Real.log M)) -
            harmonicMassNat A (M + 1) / Real.log M := by
        dsimp [C] at hthreshold
        nlinarith [mul_le_mul_of_nonneg_left hshift hs0]
      exact hpre.trans hfinite
    have hratio : (s : ℝ) ≤
        weightedMassNat A (N + 1) / Real.log (Real.log (N + 1 : ℕ)) :=
      (le_div_iff₀ hden).2 hmass
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hratio
  have hs_shift : (s : ENNReal) ≤
      Filter.limsup (fun N : ℕ ↦ weightedTermNat A (N + 1)) atTop :=
    Filter.le_limsup_of_frequently_le' hterms.frequently
  have hsubsequence := (tendsto_add_atTop_nat 1).limsup_comp_le_limsup
    (u := weightedTermNat A)
  have hsubsequence' :
      Filter.limsup (fun N : ℕ ↦ weightedTermNat A (N + 1)) atTop ≤
        weightedRateNat A := hsubsequence
  exact hs_shift.trans hsubsequence'

/-- Abel summation transfers lower logarithmic density to doubly-harmonic
upper density, with no loss in the constant. -/
theorem lowerLogDensity_le_weightedRate (A : Set ℕ) :
    lowerLogDensity A ≤ weightedRate A :=
  (lowerLogDensity_le_lowerLogDensityNat A).trans <|
    (lowerLogDensityNat_le_weightedRateNat A).trans (weightedRateNat_le_weightedRate A)

/-- In particular, positive lower logarithmic density implies positive
doubly-harmonic upper density. -/
theorem weightedRate_pos_of_lowerLogDensity_pos {A : Set ℕ}
    (hA : 0 < lowerLogDensity A) : 0 < weightedRate A :=
  hA.trans_le (lowerLogDensity_le_weightedRate A)

end

/-! ### Upstream module `ErdosProblems/Erdos1217/MarkovChain.lean` -/

section
open scoped _root_.ENNReal _root_.NNReal _root_.Topology

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set

namespace UpwardChain

abbrev Multiplier := {q : ℕ // 2 ≤ q}

/-- Abstract data needed to form the upward chain.  The `incoming` identity is the
stationarity/adjoint identity proved analytically for the measure used in Problem 1217. -/
structure Data where
  nu : ℕ → ℝ
  nu_one : nu 1 = 1
  nu_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < nu n
  incoming : ∀ {n : ℕ}, 1 ≤ n →
    HasSum (fun q : Multiplier ↦
      nu (n * q.1) * ArithmeticFunction.vonMangoldt q.1 /
        Real.log (n * q.1)) (nu n)

variable (D : Data)

namespace Data

/-- The real-valued probability of multiplying `n` by `q`. -/
noncomputable def weight (n : ℕ) (q : Multiplier) : ℝ :=
  D.nu (n * q.1) * ArithmeticFunction.vonMangoldt q.1 /
      Real.log ((n : ℝ) * (q.1 : ℝ)) / D.nu n

lemma weight_nonneg {n : ℕ} (hn : 1 ≤ n) (q : Multiplier) :
    0 ≤ D.weight n q := by
  have hnq : 1 < n * q.1 := by
    have htwo : 1 * 2 ≤ n * q.1 := Nat.mul_le_mul hn q.2
    exact (by omega : 1 < 2).trans_le htwo
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (2 : ℝ) ≤ q.1 := by exact_mod_cast q.2
  have hnqR : (1 : ℝ) < (n : ℝ) * (q.1 : ℝ) :=
    (by norm_num : (1 : ℝ) < 1 * 2).trans_le
      (mul_le_mul hnR hqR (by positivity) (by positivity))
  exact div_nonneg
    (div_nonneg
      (mul_nonneg (D.nu_pos hnq.le).le ArithmeticFunction.vonMangoldt_nonneg)
      (Real.log_pos hnqR).le)
    (D.nu_pos hn).le

lemma hasSum_weight_one {n : ℕ} (hn : 1 ≤ n) :
    HasSum (D.weight n) 1 := by
  have h := (D.incoming hn).mul_right (D.nu n)⁻¹
  have h' : HasSum (D.weight n) (D.nu n * (D.nu n)⁻¹) :=
    h.congr_fun fun q ↦ by simp only [weight, div_eq_mul_inv, mul_assoc]
  simpa only [mul_inv_cancel₀ (ne_of_gt (D.nu_pos hn))] using h'

/-- Distribution of the multiplier at a positive state.  The arbitrary `n = 0`
row is never reached from the initial state `1`. -/
noncomputable def multiplierPMF (n : ℕ) : PMF Multiplier := by
  by_cases hn : 1 ≤ n
  · refine ⟨fun q ↦ ENNReal.ofReal (D.weight n q), ?_⟩
    apply ENNReal.hasSum_coe.mpr
    rw [← Real.toNNReal_one]
    exact (D.hasSum_weight_one hn).toNNReal (D.weight_nonneg hn)
  · exact PMF.pure ⟨2, le_rfl⟩

@[simp] lemma multiplierPMF_apply_of_pos {n : ℕ} (hn : 1 ≤ n) (q : Multiplier) :
    D.multiplierPMF n q = ENNReal.ofReal (D.weight n q) := by
  simp only [multiplierPMF, hn, ↓reduceDIte]
  rfl

lemma nu_mul_weight {n : ℕ} (hn : 1 ≤ n) (q : Multiplier) :
    D.nu n * D.weight n q =
      D.nu (n * q.1) * ArithmeticFunction.vonMangoldt q.1 /
        Real.log (n * q.1) := by
  rw [weight]
  field_simp [ne_of_gt (D.nu_pos hn)]

/-- Distribution of the next state. -/
noncomputable def nextPMF (n : ℕ) : PMF ℕ :=
  (D.multiplierPMF n).map fun q ↦ n * q.1

lemma nextPMF_apply_mul {n : ℕ} (hn : 1 ≤ n) (q : Multiplier) :
    D.nextPMF n (n * q.1) = D.multiplierPMF n q := by
  rw [nextPMF, PMF.map_apply, tsum_eq_single q]
  · simp
  · intro r hr
    split_ifs with h
    · have : r = q := Subtype.ext (Nat.mul_left_cancel (by omega) h.symm)
      exact (hr this).elim
    · rfl

/-- The time-homogeneous upward transition kernel. -/
noncomputable def transitionKernel : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n ↦ (D.nextPMF n).toMeasure

instance : IsMarkovKernel D.transitionKernel := by
  refine ⟨fun n ↦ ?_⟩
  change IsProbabilityMeasure (D.nextPMF n).toMeasure
  infer_instance

/-- Ionescu--Tulcea kernels, written in the history-dependent interface expected
by `Kernel.trajMeasure`; only the final coordinate is used. -/
noncomputable def stepKernel (k : ℕ) :
    Kernel ((i : Finset.Iic k) → ℕ) ℕ :=
  D.transitionKernel.comap (fun x ↦ x ⟨k, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)

instance (k : ℕ) : IsMarkovKernel (D.stepKernel k) := by
  dsimp [stepKernel]
  infer_instance

/-- Law of the infinite upward trajectory starting at `1`. -/
noncomputable def pathMeasure : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (Measure.dirac 1) D.stepKernel

instance : IsProbabilityMeasure D.pathMeasure := by
  dsimp [pathMeasure]
  infer_instance

/-- A single allowed upward step. -/
def IsStep (m n : ℕ) : Prop := m < n ∧ m ∣ n

lemma nextPMF_support {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ (D.nextPMF n).support) :
    n < m ∧ n ∣ m := by
  rw [nextPMF, PMF.mem_support_map_iff] at hm
  obtain ⟨q, hq, rfl⟩ := hm
  have hnlt : n < n * 2 := by
    simpa only [mul_one] using
      (mul_lt_mul_of_pos_left (by omega : (1 : ℕ) < 2) (by omega : 0 < n))
  exact ⟨hnlt.trans_le (Nat.mul_le_mul_left n q.2), dvd_mul_right _ _⟩

lemma nextPMF_apply_eq_zero_of_not_mem_properDivisors {m n : ℕ}
    (hn : n ≠ 0) (hm : m ∉ n.properDivisors) :
    D.nextPMF m n = 0 := by
  cases m with
  | zero =>
      simp [nextPMF, multiplierPMF, hn]
  | succ m =>
      rw [PMF.apply_eq_zero_iff]
      intro hsupport
      exact hm (Nat.mem_properDivisors.mpr
        ⟨(D.nextPMF_support (by omega) hsupport).2,
          (D.nextPMF_support (by omega) hsupport).1⟩)

lemma ofReal_nu_mul_nextPMF_of_mem_properDivisors {m n : ℕ}
    (hm : m ∈ n.properDivisors) :
    ENNReal.ofReal (D.nu m) * D.nextPMF m n =
      ENNReal.ofReal (D.nu n * ArithmeticFunction.vonMangoldt (n / m) /
        Real.log n) := by
  have hmpos : 1 ≤ m := Nat.pos_of_mem_properDivisors hm
  have hq : 2 ≤ n / m := by
    have := Nat.one_lt_div_of_mem_properDivisors hm
    omega
  let q : Multiplier := ⟨n / m, hq⟩
  have hmul : m * q.1 = n := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hm).1
  rw [← hmul, D.nextPMF_apply_mul hmpos q,
    D.multiplierPMF_apply_of_pos hmpos,
    ← ENNReal.ofReal_mul (D.nu_pos hmpos).le,
    D.nu_mul_weight hmpos]
  have hdiv : m * (n / m) / m = n / m := by
    rw [Nat.mul_comm, Nat.mul_div_left _ (by omega)]
  rw [hdiv]
  simp [q, Nat.cast_mul]

lemma sum_properDivisors_incoming {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ n.properDivisors,
      D.nu n * ArithmeticFunction.vonMangoldt (n / m) / Real.log n) =
        D.nu n := by
  let F : ℕ → ℝ := fun q ↦
    D.nu n * ArithmeticFunction.vonMangoldt q / Real.log n
  have hn0 : n ≠ 0 := by omega
  have hlog : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  calc
    (∑ m ∈ n.properDivisors,
        D.nu n * ArithmeticFunction.vonMangoldt (n / m) / Real.log n) =
        ∑ m ∈ n.properDivisors, F (n / m) := by rfl
    _ = ∑ m ∈ insert n n.properDivisors, F (n / m) := by
      rw [Finset.sum_insert Nat.self_notMem_properDivisors]
      rw [Nat.div_self (by omega)]
      simp [F]
    _ = ∑ m ∈ n.divisors, F (n / m) := by
      rw [Nat.insert_self_properDivisors hn0]
    _ = ∑ q ∈ n.divisors, F q := by
      rw [← Nat.sum_divisorsAntidiagonal (fun _ q ↦ F q),
        Nat.sum_divisorsAntidiagonal' (fun _ q ↦ F q)]
    _ = ∑ q ∈ n.divisors,
        D.nu n * (ArithmeticFunction.vonMangoldt q / Real.log n) := by
      simp only [F]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = D.nu n * ((∑ q ∈ n.divisors,
        ArithmeticFunction.vonMangoldt q) / Real.log n) := by
      rw [← Finset.mul_sum, Finset.sum_div]
    _ = D.nu n := by
      rw [ArithmeticFunction.vonMangoldt_sum]
      field_simp

/-- The adjoint balance identity: if the incoming mass at every positive
predecessor `m` is `ν(m)`, then the total one-step incoming mass at `n` is
`ν(n)`. -/
lemma predecessor_balance {n : ℕ} (hn : 2 ≤ n) :
    ∑' m : ℕ, ENNReal.ofReal (D.nu m) * D.nextPMF m n =
      ENNReal.ofReal (D.nu n) := by
  rw [tsum_eq_sum (s := n.properDivisors)]
  · have hterms :
        (∑ m ∈ n.properDivisors,
          ENNReal.ofReal (D.nu m) * D.nextPMF m n) =
          ∑ m ∈ n.properDivisors,
            ENNReal.ofReal (D.nu n * ArithmeticFunction.vonMangoldt (n / m) /
              Real.log n) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact D.ofReal_nu_mul_nextPMF_of_mem_properDivisors hm
    rw [hterms]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [D.sum_properDivisors_incoming hn]
    · intro m hm
      exact div_nonneg
        (mul_nonneg (D.nu_pos (by omega)).le
          ArithmeticFunction.vonMangoldt_nonneg)
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
  · intro m hm
    rw [D.nextPMF_apply_eq_zero_of_not_mem_properDivisors (by omega) hm,
      mul_zero]

@[simp] lemma transitionKernel_apply (n : ℕ) :
    D.transitionKernel n = (D.nextPMF n).toMeasure := rfl

lemma transitionKernel_isStep {n : ℕ} (hn : 1 ≤ n) :
    D.transitionKernel n {m | IsStep n m} = 1 := by
  rw [transitionKernel_apply, PMF.toMeasure_apply_eq_one_iff]
  · intro m hm
    exact D.nextPMF_support hn hm
  · exact (Set.to_countable {m | IsStep n m}).measurableSet

/-- The finite-time laws, equivalently obtained by repeatedly composing the
transition kernel.  Keeping them as PMFs makes all countable recurrences literal
`tsum` identities. -/
noncomputable def statePMF (D : Data) (k : ℕ) : PMF ℕ :=
  Nat.rec (PMF.pure 1) (fun _ p ↦ p.bind D.nextPMF) k

@[simp] lemma statePMF_zero : D.statePMF 0 = PMF.pure 1 := rfl

@[simp] lemma statePMF_succ (k : ℕ) :
    D.statePMF (k + 1) = (D.statePMF k).bind D.nextPMF := rfl

/-- Chapman--Kolmogorov recurrence at a singleton. -/
lemma statePMF_succ_apply (k n : ℕ) :
    D.statePMF (k + 1) n =
      ∑' m : ℕ, D.statePMF k m * D.nextPMF m n := by
  simp only [statePMF_succ, PMF.bind_apply]

lemma statePMF_support_pos {k n : ℕ} (hn : n ∈ (D.statePMF k).support) :
    1 ≤ n := by
  induction k generalizing n with
  | zero =>
      have : n = 1 := by simpa [statePMF] using hn
      omega
  | succ k ih =>
      rw [statePMF_succ, PMF.mem_support_bind_iff] at hn
      obtain ⟨m, hm, hmn⟩ := hn
      exact (D.nextPMF_support (ih hm) hmn).1.le.trans' (ih hm)

lemma statePMF_support_time_lt {k n : ℕ} (hn : n ∈ (D.statePMF k).support) :
    k < n := by
  induction k generalizing n with
  | zero => exact D.statePMF_support_pos hn
  | succ k ih =>
      rw [statePMF_succ, PMF.mem_support_bind_iff] at hn
      obtain ⟨m, hm, hmn⟩ := hn
      have hmpos := D.statePMF_support_pos hm
      have hmn' := (D.nextPMF_support hmpos hmn).1
      exact Nat.succ_le_of_lt (ih hm) |>.trans_lt hmn'

lemma statePMF_apply_eq_zero_of_le_time {k n : ℕ} (hn : n ≤ k) :
    D.statePMF k n = 0 := by
  rw [PMF.apply_eq_zero_iff]
  exact fun hmem ↦ (not_lt_of_ge hn) (D.statePMF_support_time_lt hmem)

/-- A state with `Ω(n)` prime factors can occur only in the first `Ω(n)`
positive-multiplier steps. -/
lemma statePMF_support_time_le_cardFactors {k n : ℕ}
    (hn : n ∈ (D.statePMF k).support) :
    k ≤ ArithmeticFunction.cardFactors n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      rw [statePMF_succ, PMF.mem_support_bind_iff] at hn
      obtain ⟨m, hm, hmn⟩ := hn
      rw [nextPMF, PMF.mem_support_map_iff] at hmn
      obtain ⟨q, hq, rfl⟩ := hmn
      have hmpos := D.statePMF_support_pos hm
      have hk := ih hm
      have hqpos : 0 < q.1 := by omega
      rw [ArithmeticFunction.cardFactors_mul (by omega) hqpos.ne']
      have hOmegaq : 0 < ArithmeticFunction.cardFactors q.1 :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
      omega

lemma statePMF_apply_eq_zero_of_cardFactors_lt {k n : ℕ}
    (hn : ArithmeticFunction.cardFactors n < k) :
    D.statePMF k n = 0 := by
  rw [PMF.apply_eq_zero_iff]
  exact fun hmem ↦ (not_le_of_gt hn) (D.statePMF_support_time_le_cardFactors hmem)

/-- Total mass of all finite-time visits to `n`.  Strict upward motion makes
these events disjoint on the eventual path measure. -/
noncomputable def hitMass (n : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, D.statePMF k n

lemma hitMass_eq_finite_sum (n : ℕ) :
    D.hitMass n =
      ∑ k ∈ Finset.range (ArithmeticFunction.cardFactors n + 1), D.statePMF k n := by
  rw [hitMass, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact D.statePMF_apply_eq_zero_of_cardFactors_lt hk

@[simp] lemma hitMass_one : D.hitMass 1 = 1 := by
  rw [D.hitMass_eq_finite_sum]
  simp [statePMF]

@[simp] lemma hitMass_zero : D.hitMass 0 = 0 := by
  rw [D.hitMass_eq_finite_sum]
  simp [statePMF]

/-- The visit-mass recurrence obtained by summing Chapman--Kolmogorov in time. -/
lemma hitMass_recurrence (n : ℕ) :
    D.hitMass n = (if n = 1 then 1 else 0) +
      ∑' m : ℕ, D.hitMass m * D.nextPMF m n := by
  change (∑' k : ℕ, D.statePMF k n) = (if n = 1 then 1 else 0) +
    ∑' m : ℕ, (∑' k : ℕ, D.statePMF k m) * D.nextPMF m n
  have hsplit :
      (∑' k : ℕ, D.statePMF k n) =
        D.statePMF 0 n + ∑' k : ℕ, D.statePMF (k + 1) n :=
    tsum_eq_zero_add' (f := fun k : ℕ ↦ D.statePMF k n) ENNReal.summable
  calc
    _ = D.statePMF 0 n + ∑' k : ℕ, D.statePMF (k + 1) n := hsplit
    _ = (if n = 1 then 1 else 0) +
        ∑' k : ℕ, ∑' m : ℕ, D.statePMF k m * D.nextPMF m n := by
      simp only [statePMF_zero, PMF.pure_apply, statePMF_succ_apply]
      split_ifs <;> rfl
    _ = (if n = 1 then 1 else 0) +
        ∑' m : ℕ, ∑' k : ℕ, D.statePMF k m * D.nextPMF m n := by
      rw [ENNReal.tsum_comm]
    _ = _ := by
      congr 1
      apply tsum_congr
      intro m
      rw [← ENNReal.tsum_mul_right]

/-- Exact hitting mass.  This is the algebraic heart of the upward-chain
construction: the von Mangoldt divisor sum makes `ν` the unique incoming
solution when the chain starts from `1`. -/
theorem hitMass_eq_ofReal_nu {n : ℕ} (hn : 1 ≤ n) :
    D.hitMass n = ENNReal.ofReal (D.nu n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn1 : n = 1
      · subst n
        simp [D.nu_one]
      · have hn2 : 2 ≤ n := by omega
        rw [D.hitMass_recurrence, if_neg hn1, zero_add,
          ← D.predecessor_balance hn2]
        apply tsum_congr
        intro m
        by_cases hm : m ∈ n.properDivisors
        · rw [ih m (Nat.mem_properDivisors.mp hm).2
              (Nat.pos_of_mem_properDivisors hm)]
        · rw [D.nextPMF_apply_eq_zero_of_not_mem_properDivisors (by omega) hm,
            mul_zero, mul_zero]

/-- Marginal law of the coordinate at time `k` under the Ionescu--Tulcea
trajectory. -/
noncomputable def coordinateMeasure (k : ℕ) : Measure ℕ :=
  D.pathMeasure.map fun ω ↦ ω k

lemma coordinateMeasure_succ (k : ℕ) :
    D.coordinateMeasure (k + 1) =
      D.transitionKernel ∘ₘ D.coordinateMeasure k := by
  let last : ((i : Finset.Iic k) → ℕ) → ℕ :=
    fun x ↦ x ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  have hpair :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ ℕ) (μ₀ := Measure.dirac (1 : ℕ))
      (κ := D.stepKernel) (a := k)
  have hsnd := congrArg Measure.snd hpair
  rw [Measure.snd_compProd,
    Measure.snd_map_prodMk (by fun_prop : Measurable (fun x : ℕ → ℕ ↦
      Preorder.frestrictLe k x))] at hsnd
  have hcomp :
      D.stepKernel k ∘ₘ D.pathMeasure.map
          (Preorder.frestrictLe k) =
        D.transitionKernel ∘ₘ D.coordinateMeasure k := by
    calc
      _ = (D.transitionKernel ∘ₖ Kernel.deterministic last (by fun_prop)) ∘ₘ
          D.pathMeasure.map (Preorder.frestrictLe k) := by
            rw [Kernel.comp_deterministic_eq_comap]
            rfl
      _ = D.transitionKernel ∘ₘ
          (Kernel.deterministic last (by fun_prop) ∘ₘ
            D.pathMeasure.map (Preorder.frestrictLe k)) :=
        Measure.comp_assoc.symm
      _ = D.transitionKernel ∘ₘ
          (D.pathMeasure.map (Preorder.frestrictLe k)).map last := by
        rw [Measure.deterministic_comp_eq_map]
      _ = D.transitionKernel ∘ₘ D.coordinateMeasure k := by
        rw [coordinateMeasure, Measure.map_map]
        · rfl
        · fun_prop
        · fun_prop
  change D.stepKernel k ∘ₘ D.pathMeasure.map (Preorder.frestrictLe k) =
    D.coordinateMeasure (k + 1) at hsnd
  rw [hcomp] at hsnd
  exact hsnd.symm

@[simp] lemma coordinateMeasure_zero :
    D.coordinateMeasure 0 = Measure.dirac 1 := by
  rw [coordinateMeasure, pathMeasure, Kernel.trajMeasure,
    Measure.map_comp _ _ (by fun_prop)]
  have hmap :
      (Kernel.traj D.stepKernel 0).map (fun x : ℕ → ℕ ↦ x 0) =
        Kernel.deterministic
          (fun x : (i : Finset.Iic 0) → ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (by fun_prop) := by
    have h := Kernel.traj_map_frestrictLe_of_le
      (X := fun _ : ℕ ↦ ℕ) (κ := D.stepKernel) (a := 0) (b := 0) le_rfl
    have hm := congrArg
      (fun K : Kernel ((i : Finset.Iic 0) → ℕ) ((i : Finset.Iic 0) → ℕ) ↦
        K.map (fun x ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)) h
    rw [← Kernel.map_comp_right _ (by fun_prop) (by fun_prop),
      Kernel.deterministic_map (by fun_prop) (by fun_prop)] at hm
    simpa [Function.comp_def] using hm
  rw [hmap, Measure.deterministic_comp_eq_map, Measure.map_map]
  · simp
  · fun_prop
  · fun_prop

lemma transitionKernel_comp_toMeasure (p : PMF ℕ) :
    D.transitionKernel ∘ₘ p.toMeasure = (p.bind D.nextPMF).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs D.transitionKernel.aemeasurable,
    PMF.toMeasure_bind_apply p D.nextPMF s hs, lintegral_countable']
  simp only [transitionKernel_apply, PMF.toMeasure_apply_singleton,
    measurableSet_singleton, mul_comm]

/-- Every coordinate of the Ionescu--Tulcea trajectory has the recursively
defined finite-time PMF as its law. -/
lemma coordinateMeasure_eq_statePMF_toMeasure (k : ℕ) :
    D.coordinateMeasure k = (D.statePMF k).toMeasure := by
  induction k with
  | zero => rw [coordinateMeasure_zero, statePMF_zero, PMF.toMeasure_pure]
  | succ k ih =>
      rw [coordinateMeasure_succ, ih, statePMF_succ,
        transitionKernel_comp_toMeasure]

lemma statePMF_toMeasure_ae_pos (k : ℕ) :
    ∀ᵐ n ∂(D.statePMF k).toMeasure, 1 ≤ n := by
  change {n : ℕ | 1 ≤ n} ∈ ae (D.statePMF k).toMeasure
  rw [mem_ae_iff]
  have hcompl : {n : ℕ | 1 ≤ n}ᶜ = {0} := by
    ext n
    simp
  rw [hcompl, PMF.toMeasure_apply_singleton]
  · exact D.statePMF_apply_eq_zero_of_le_time (Nat.zero_le k)
  · measurability

lemma pathMeasure_ae_initial :
    ∀ᵐ ω ∂D.pathMeasure, ω 0 = 1 := by
  apply (ae_map_iff (μ := D.pathMeasure) (f := fun ω : ℕ → ℕ ↦ ω 0)
    (p := fun n : ℕ ↦ n = 1)
    ((by fun_prop : Measurable (fun ω : ℕ → ℕ ↦ ω 0)).aemeasurable)
    (by measurability)).mp
  rw [← coordinateMeasure, coordinateMeasure_zero]
  simp

lemma pathMeasure_ae_isStep (k : ℕ) :
    ∀ᵐ ω ∂D.pathMeasure, IsStep (ω k) (ω (k + 1)) := by
  let last : ((i : Finset.Iic k) → ℕ) → ℕ :=
    fun x ↦ x ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  let μk : Measure ((i : Finset.Iic k) → ℕ) :=
    D.pathMeasure.map (Preorder.frestrictLe k)
  have hlast : μk.map last = D.coordinateMeasure k := by
    simp only [μk]
    rw [coordinateMeasure, Measure.map_map]
    · rfl
    · fun_prop
    · fun_prop
  have hpos : ∀ᵐ x ∂μk, 1 ≤ last x := by
    apply ae_of_ae_map (by fun_prop)
    rw [hlast, D.coordinateMeasure_eq_statePMF_toMeasure]
    exact D.statePMF_toMeasure_ae_pos k
  have hrows : ∀ᵐ x ∂μk, ∀ᵐ n ∂D.stepKernel k x, IsStep (last x) n := by
    filter_upwards [hpos] with x hx
    change {n : ℕ | IsStep (last x) n} ∈ ae (D.stepKernel k x)
    rw [mem_ae_iff_prob_eq_one (by measurability)]
    change D.transitionKernel (last x) {n | IsStep (last x) n} = 1
    exact D.transitionKernel_isStep hx
  have hprod :
      ∀ᵐ z ∂(μk ⊗ₘ D.stepKernel k), IsStep (last z.1) z.2 :=
    Measure.ae_compProd_of_ae_ae (by measurability) hrows
  have hpair :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ ℕ) (μ₀ := Measure.dirac (1 : ℕ))
      (κ := D.stepKernel) (a := k)
  change μk ⊗ₘ D.stepKernel k =
    D.pathMeasure.map (fun x ↦ (Preorder.frestrictLe k x, x (k + 1))) at hpair
  rw [hpair] at hprod
  exact (ae_map_iff (by fun_prop) (by measurability)).mp hprod

/-- The path properties supplied by the abstract upward chain. -/
def IsGoodPath (ω : ℕ → ℕ) : Prop :=
  ω 0 = 1 ∧ ∀ k, IsStep (ω k) (ω (k + 1))

lemma pathMeasure_ae_good :
    ∀ᵐ ω ∂D.pathMeasure, IsGoodPath ω := by
  filter_upwards [D.pathMeasure_ae_initial,
    ae_all_iff.mpr D.pathMeasure_ae_isStep] with ω hzero hstep
  exact ⟨hzero, hstep⟩

lemma IsGoodPath.strictMono {ω : ℕ → ℕ} (hω : IsGoodPath ω) : StrictMono ω :=
  strictMono_nat_of_lt_succ fun k ↦ (hω.2 k).1

/-- The measurable event that the trajectory visits `n` at some finite time. -/
def hitEvent (n : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∃ k, ω k = n}

lemma pathMeasure_apply_coordinate_eq (k n : ℕ) :
    D.pathMeasure {ω : ℕ → ℕ | ω k = n} = D.statePMF k n := by
  calc
    _ = D.coordinateMeasure k {n} := by
      rw [coordinateMeasure,
        Measure.map_apply (by fun_prop) (MeasurableSet.singleton n)]
      rfl
    _ = (D.statePMF k).toMeasure {n} := by
      rw [D.coordinateMeasure_eq_statePMF_toMeasure]
    _ = _ := PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton n)

/-- Since paths are almost surely strictly increasing, the mass of ever
visiting `n` is the sum of its finite-coordinate masses. -/
lemma pathMeasure_hitEvent (n : ℕ) :
    D.pathMeasure (hitEvent n) = D.hitMass n := by
  let E : ℕ → Set (ℕ → ℕ) := fun k ↦ {ω | ω k = n}
  have hE : hitEvent n = ⋃ k, E k := by
    ext ω
    simp [hitEvent, E]
  have hdisj : Pairwise (fun k l ↦ AEDisjoint D.pathMeasure (E k) (E l)) := by
    intro k l hkl
    rw [AEDisjoint, measure_eq_zero_iff_ae_notMem]
    filter_upwards [D.pathMeasure_ae_good] with ω hω
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
    intro hk hl
    exact hkl (hω.strictMono.injective (hk.trans hl.symm))
  rw [hE, measure_iUnion₀ hdisj]
  · exact tsum_congr fun k ↦ D.pathMeasure_apply_coordinate_eq k n
  · intro k
    exact (by measurability : MeasurableSet (E k)).nullMeasurableSet

/-- Exact probability that the trajectory ever visits a positive state. -/
theorem pathMeasure_hitEvent_eq_ofReal_nu {n : ℕ} (hn : 1 ≤ n) :
    D.pathMeasure (hitEvent n) = ENNReal.ofReal (D.nu n) :=
  (D.pathMeasure_hitEvent n).trans (D.hitMass_eq_ofReal_nu hn)

end Data

end UpwardChain

end

/-! ### Upstream module `ErdosProblems/Erdos1217/ReverseFatou.lean` -/

section
/-!
# A uniform-second-moment reverse Fatou lemma

This file isolates the measure-theoretic compactness argument used in the
proof of Erdős problem 1217.  Ordinary Fatou gives the inequality in the
opposite direction.  A uniform second-moment bound supplies uniform
integrability, and truncation then gives the reverse inequality for `limsup`.
-/

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped _root_.ENNReal _root_.MeasureTheory

private lemma nnreal_le_min_add_sq_div (x c : NNReal) (hc : 0 < c) :
    x ≤ min x c + x ^ 2 / c := by
  by_cases hxc : x ≤ c
  · rw [min_eq_left hxc]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (le_of_not_ge hxc)]
    have htail : x ≤ x ^ 2 / c := by
      rw [le_div_iff₀ hc]
      simpa [pow_two] using mul_le_mul_right (le_of_not_ge hxc) x
    exact htail.trans (le_add_of_nonneg_left (by positivity))

private lemma ennreal_le_min_add_sq_div {x c : ℝ≥0∞} (hx : x ≠ ∞)
    (hc : c ≠ 0) (hctop : c ≠ ∞) : x ≤ min x c + x ^ 2 / c := by
  lift x to NNReal using hx
  lift c to NNReal using hctop
  have hc' : 0 < c := pos_iff_ne_zero.mpr (by simpa using hc)
  rw [← ENNReal.coe_min, ← ENNReal.coe_pow, ← ENNReal.coe_div hc'.ne']
  exact_mod_cast nnreal_le_min_add_sq_div x c hc'

/-- The quantitative truncation estimate behind the reverse-Fatou argument.
The hypotheses say that all values are finite and the second moments are
bounded by the same finite number `M`. -/
lemma lintegral_le_truncated_add_secondMoment_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    (hfinite : ∀ n ω, X n ω ≠ ∞) {M c : ℝ≥0∞}
    (hsecond : ∀ n, ∫⁻ ω, (X n ω) ^ 2 ∂μ ≤ M)
    (hc : c ≠ 0) (hctop : c ≠ ∞) (n : ℕ) :
    (∫⁻ ω, X n ω ∂μ) ≤ (∫⁻ ω, min (X n ω) c ∂μ) + M / c := by
  calc
    (∫⁻ ω, X n ω ∂μ) ≤
        ∫⁻ ω, min (X n ω) c + (X n ω) ^ 2 / c ∂μ :=
      lintegral_mono fun ω => ennreal_le_min_add_sq_div (hfinite n ω) hc hctop
    _ = (∫⁻ ω, min (X n ω) c ∂μ) + (∫⁻ ω, (X n ω) ^ 2 ∂μ) / c := by
      rw [lintegral_add_left ((hX n).min measurable_const)]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const _ ((hX n).pow_const 2)]
    _ ≤ (∫⁻ ω, min (X n ω) c ∂μ) + M / c := by
      gcongr
      exact hsecond n

/-- Reverse Fatou for nonnegative random variables with uniformly bounded
second moments.  The probability-space assumption is only used to make every
constant truncation integrable. -/
theorem limsup_lintegral_le_lintegral_limsup_of_uniform_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    (hfinite : ∀ n ω, X n ω ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hsecond : ∀ n, ∫⁻ ω, (X n ω) ^ 2 ∂μ ≤ M) :
    limsup (fun n => ∫⁻ ω, X n ω ∂μ) atTop ≤
      ∫⁻ ω, limsup (fun n => X n ω) atTop ∂μ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε htarget
  let c : ℝ≥0∞ := M / (ε : ℝ≥0∞) + 1
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
  have hc0 : c ≠ 0 := by
    dsimp [c]
    positivity
  have hctop : c ≠ ∞ := by
    dsimp [c]
    finiteness
  have htail : M / c ≤ (ε : ℝ≥0∞) := by
    rw [ENNReal.div_le_iff hc0 hctop]
    dsimp [c]
    calc
      M ≤ M + (ε : ℝ≥0∞) := le_add_of_nonneg_right (by positivity)
      _ = (ε : ℝ≥0∞) * (M / (ε : ℝ≥0∞) + 1) := by
        rw [mul_add, mul_one, ENNReal.mul_div_cancel hε0 ENNReal.coe_ne_top]
  have hseq : ∀ n,
      (∫⁻ ω, X n ω ∂μ) ≤ (∫⁻ ω, min (X n ω) c ∂μ) + M / c :=
    fun n => lintegral_le_truncated_add_secondMoment_div X hX hfinite hsecond hc0 hctop n
  calc
    limsup (fun n => ∫⁻ ω, X n ω ∂μ) atTop ≤
        limsup (fun n => (∫⁻ ω, min (X n ω) c ∂μ) + M / c) atTop :=
      limsup_le_limsup (Eventually.of_forall hseq)
    _ = limsup (fun n => ∫⁻ ω, min (X n ω) c ∂μ) atTop + M / c := by
      exact limsup_add_const atTop (fun n => ∫⁻ ω, min (X n ω) c ∂μ) (M / c)
        (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (∫⁻ ω, limsup (fun n => min (X n ω) c) atTop ∂μ) + M / c := by
      gcongr
      refine limsup_lintegral_le (fun _ : Ω => c) (fun n => (hX n).min measurable_const)
        (fun n => ae_of_all μ fun ω => min_le_right _ _) ?_
      simp [hctop]
    _ ≤ (∫⁻ ω, limsup (fun n => X n ω) atTop ∂μ) + M / c := by
      gcongr
      exact limsup_le_limsup (Eventually.of_forall fun n => min_le_left (X n ω) c)
    _ ≤ (∫⁻ ω, limsup (fun n => X n ω) atTop ∂μ) + ε :=
      add_le_add (le_refl _) htail

/-- If the integral of a nonnegative function is at least `δ`, some point has
value at least `δ`.  The conclusion can avoid any prescribed null set. -/
lemma exists_ge_of_le_lintegral_away_null
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ≥0∞} {δ : ℝ≥0∞} {N : Set Ω}
    (hδtop : δ ≠ ∞) (hδ : δ ≤ ∫⁻ ω, f ω ∂μ) (hN : μ N = 0) :
    ∃ ω ∉ N, δ ≤ f ω := by
  by_cases hint : (∫⁻ ω, f ω ∂μ) = ∞
  · by_contra! h
    have hae : ∀ᵐ ω ∂μ, f ω ≤ δ := by
      filter_upwards [compl_mem_ae_iff.2 hN] with ω hω
      exact (h ω hω).le
    have hle : (∫⁻ ω, f ω ∂μ) ≤ δ := by
      calc
        (∫⁻ ω, f ω ∂μ) ≤ ∫⁻ _ : Ω, δ ∂μ := lintegral_mono_ae hae
        _ = δ := by simp
    exact hδtop (top_unique (hint ▸ hle))
  · obtain ⟨ω, hωN, hω⟩ := exists_notMem_null_lintegral_le hint hN
    exact ⟨ω, hωN, hδ.trans hω⟩

/-- Extraction from the reverse-Fatou conclusion. -/
theorem exists_limsup_ge_of_uniform_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    (hfinite : ∀ n ω, X n ω ≠ ∞) {M δ : ℝ≥0∞} (hM : M ≠ ∞)
    (hsecond : ∀ n, ∫⁻ ω, (X n ω) ^ 2 ∂μ ≤ M)
    (hmean : δ ≤ limsup (fun n => ∫⁻ ω, X n ω ∂μ) atTop)
    (hδtop : δ ≠ ∞) {N : Set Ω} (hN : μ N = 0) :
    ∃ ω ∉ N, δ ≤ limsup (fun n => X n ω) atTop := by
  apply exists_ge_of_le_lintegral_away_null hδtop
    (hmean.trans (limsup_lintegral_le_lintegral_limsup_of_uniform_secondMoment
      X hX hfinite hM hsecond)) hN

end

/-! ### Upstream module `ErdosProblems/Erdos1217/Moments.lean` -/

section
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
# The moment argument for Erdős Problem 1217

This file isolates the probabilistic part of the ABLLPSTT argument.  The
random variable `visitedCount A X ω` counts the elements of `A ∩ [1,X)`
visited by the path `ω`.  Its first moment is the sum of the hitting
probabilities.  Strict upward divisibility gives the deterministic square
bound

`visitedCount² ≤ ∑ (2 * Ω(n) + 1) 1_{ω hits n}`.

The last theorem packages the reverse-Fatou extraction.  It is deliberately
stated for an arbitrary probability law on paths; `UpwardChain.Data.pathMeasure`
is the intended application, with hitting probabilities supplied by
`UpwardChain.Data.hitMass` and then identified with `nuLambda`.
-/

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped BigOperators _root_.ENNReal ArithmeticFunction.Omega

noncomputable section

section

attribute [local instance] Classical.propDecidable

/-- The event that a path visits the state `n`. -/
def hitEvent (n : ℕ) : Set (ℕ → ℕ) :=
  { ω | ∃ k, ω k = n }

lemma measurableSet_hitEvent (n : ℕ) : MeasurableSet (hitEvent n) := by
  have hcoord (k : ℕ) : MeasurableSet {ω : ℕ → ℕ | ω k = n} :=
    (measurableSet_singleton n).preimage (measurable_pi_apply k)
  simpa only [hitEvent, Set.mem_ofPred_eq, Set.iUnion_ofPred] using
    (MeasurableSet.iUnion hcoord)

/-- States of `A ∩ [1,X)` visited by a path. -/
noncomputable def visitedBelow (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (positiveBelowNat X).filter fun n ↦ n ∈ A ∧ ω ∈ hitEvent n

/-- Number of states of `A ∩ [1,X)` visited by a path. -/
noncomputable def visitedCount (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) : ℕ :=
  (visitedBelow A X ω).card

@[simp] lemma mem_visitedBelow_iff {A : Set ℕ} {X n : ℕ} {ω : ℕ → ℕ} :
    n ∈ visitedBelow A X ω ↔ 1 ≤ n ∧ n < X ∧ n ∈ A ∧ ω ∈ hitEvent n := by
  simp [visitedBelow, and_assoc]

lemma visitedCount_eq_sum_indicator (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) :
    visitedCount A X ω =
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then 1 else 0 := by
  classical
  rw [visitedCount, visitedBelow, Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnA : n ∈ A <;> by_cases hh : ω ∈ hitEvent n <;> simp [hnA, hh]

lemma measurable_visitedCount (A : Set ℕ) (X : ℕ) :
    Measurable (visitedCount A X) := by
  classical
  have hind (n : ℕ) : Measurable fun ω : ℕ → ℕ ↦
      if ω ∈ hitEvent n then (1 : ℕ) else 0 :=
    measurable_const.ite (measurableSet_hitEvent n) measurable_const
  have hsum : Measurable fun ω : ℕ → ℕ ↦
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then 1 else 0 := by
    fun_prop
  have heq : visitedCount A X = fun ω : ℕ → ℕ ↦
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then 1 else 0 := by
    funext ω
    exact visitedCount_eq_sum_indicator A X ω
  rw [heq]
  exact hsum

/-- ENNReal-valued count, the form convenient for `lintegral`. -/
def visitedCountENNReal (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) : ENNReal :=
  visitedCount A X ω

lemma measurable_visitedCountENNReal (A : Set ℕ) (X : ℕ) :
    Measurable (visitedCountENNReal A X) := by
  exact (measurable_of_countable fun n : ℕ ↦ (n : ENNReal)).comp
    (measurable_visitedCount A X)

lemma visitedCountENNReal_eq_sum_indicator (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) :
    visitedCountENNReal A X ω =
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then (1 : ENNReal) else 0 := by
  rw [visitedCountENNReal, visitedCount_eq_sum_indicator]
  push_cast
  rfl

/-- The first moment is the finite sum of the hitting probabilities. -/
theorem lintegral_visitedCountENNReal
    {mu : Measure (ℕ → ℕ)} (A : Set ℕ) (X : ℕ) (v : ℕ → ENNReal)
    (hhit : ∀ n, mu (hitEvent n) = v n) :
    (∫⁻ ω, visitedCountENNReal A X ω ∂mu) =
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A), v n := by
  rw [show (fun ω ↦ visitedCountENNReal A X ω) = fun ω ↦
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then (1 : ENNReal) else 0 by
    funext ω
    exact visitedCountENNReal_eq_sum_indicator A X ω]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    have hfun : (fun a : ℕ → ℕ ↦ if a ∈ hitEvent n then (1 : ENNReal) else 0) =
        (hitEvent n).indicator (fun _ ↦ (1 : ENNReal)) := by
      funext a
      simp only [Set.indicator_apply]
    rw [hfun]
    calc
      (∫⁻ a, (hitEvent n).indicator (fun _ ↦ (1 : ENNReal)) a ∂mu) =
          mu (hitEvent n) := by
        change (∫⁻ a, (hitEvent n).indicator (1 : (ℕ → ℕ) → ENNReal) a ∂mu) = _
        exact lintegral_indicator_one (μ := mu) (measurableSet_hitEvent n)
      _ = v n := hhit n
  · intro n hn
    exact measurable_const.ite (measurableSet_hitEvent n) measurable_const

/-! ## The deterministic square bound -/

/-- Among distinct natural times, the sum of `2k+1` dominates the square of
their number. -/
lemma card_sq_le_sum_two_mul_add_one (s : Finset ℕ) :
    s.card ^ 2 ≤ ∑ k ∈ s, (2 * k + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
      by_cases hs : s.Nonempty
      · let m := s.max' hs
        have hm : m ∈ s := s.max'_mem hs
        have hsub : s.erase m ⊂ s := Finset.erase_ssubset hm
        have hih := ih (s.erase m) hsub
        have heraseRange : s.erase m ⊆ Finset.range m := by
          intro k hk
          rw [Finset.mem_range]
          exact s.lt_max'_of_mem_erase_max' hs hk
        have hcard : (s.erase m).card ≤ m := by
          simpa using Finset.card_le_card heraseRange
        have hcardEq : s.card = (s.erase m).card + 1 := by
          have hspos : 0 < s.card := Finset.card_pos.mpr hs
          rw [Finset.card_erase_of_mem hm]
          omega
        have hsumEq : (∑ k ∈ s, (2 * k + 1)) =
            (∑ k ∈ s.erase m, (2 * k + 1)) + (2 * m + 1) := by
          simp only [Finset.sum_erase_add _ _ hm]
        rw [hcardEq, hsumEq]
        calc
          ((s.erase m).card + 1) ^ 2 =
              (s.erase m).card ^ 2 + (2 * (s.erase m).card + 1) := by ring
          _ ≤ (∑ k ∈ s.erase m, (2 * k + 1)) + (2 * m + 1) :=
            Nat.add_le_add hih (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp

/-- Positivity and strict upward divisibility of a path. -/
def IsStrictDivisibilityPath (ω : ℕ → ℕ) : Prop :=
  (∀ k, 0 < ω k) ∧ (∀ k, ω k ∣ ω (k + 1) ∧ ω k < ω (k + 1))

lemma IsStrictDivisibilityPath.strictMono {ω : ℕ → ℕ}
    (hω : IsStrictDivisibilityPath ω) : StrictMono ω :=
  strictMono_nat_of_lt_succ fun k ↦ (hω.2 k).2

/-- The first time at which a path hits `n`; it is used only when `n` is
actually hit. -/
noncomputable def firstHitTime (ω : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ k, ω k = n then Nat.find h else 0

lemma firstHitTime_spec {ω : ℕ → ℕ} {n : ℕ} (hn : ω ∈ hitEvent n) :
    ω (firstHitTime ω n) = n := by
  have hex : ∃ k, ω k = n := by simpa only [hitEvent, Set.mem_ofPred_eq] using hn
  rw [firstHitTime, dif_pos hex]
  exact Nat.find_spec hex

lemma firstHitTime_injective_on {ω : ℕ → ℕ} :
    Set.InjOn (firstHitTime ω) {n | ω ∈ hitEvent n} := by
  intro m hm n hn hmn
  rw [← firstHitTime_spec hm, ← firstHitTime_spec hn]
  exact congrArg ω hmn

/-- The prime-factor rank bounds the first hitting time along a strict
divisibility path. -/
lemma firstHitTime_le_cardFactors {ω : ℕ → ℕ}
    (hω : IsStrictDivisibilityPath ω) {n : ℕ} (hn : ω ∈ hitEvent n) :
    firstHitTime ω n ≤ Ω n := by
  have hindex : ∀ j, j ≤ Ω (ω j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hlt : Ω (ω j) < Ω (ω (j + 1)) := by
          obtain ⟨c, hc⟩ := (hω.2 j).1
          have hcOne : 1 < c := by
            by_contra hc'
            have hcLe : c ≤ 1 := Nat.le_of_not_gt hc'
            have hnextPos := hω.1 (j + 1)
            have hstrict := (hω.2 j).2
            interval_cases c <;> simp_all
          rw [hc]
          rw [ArithmeticFunction.cardFactors_mul (hω.1 j).ne' (by omega : c ≠ 0)]
          have hcOmega : 0 < Ω c :=
            ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hcOne
          omega
        omega
  simpa only [firstHitTime_spec hn] using hindex (firstHitTime ω n)

/-- The deterministic second-moment estimate: the square of the number of
visited states is charged to the prime-factor rank of each visited state. -/
theorem visitedCount_sq_le_sum_cardFactors (A : Set ℕ) (X : ℕ)
    {ω : ℕ → ℕ} (hω : IsStrictDivisibilityPath ω) :
    (visitedCount A X ω) ^ 2 ≤
      ∑ n ∈ visitedBelow A X ω, (2 * Ω n + 1) := by
  let S := visitedBelow A X ω
  let T := S.image (firstHitTime ω)
  have hinj : Set.InjOn (firstHitTime ω) S := by
    apply firstHitTime_injective_on.mono
    intro n hn
    exact (mem_visitedBelow_iff.mp hn).2.2.2
  have hcard : T.card = S.card := by
    exact Finset.card_image_of_injOn hinj
  calc
    (visitedCount A X ω) ^ 2 = S.card ^ 2 := rfl
    _ = T.card ^ 2 := by rw [hcard]
    _ ≤ ∑ k ∈ T, (2 * k + 1) := card_sq_le_sum_two_mul_add_one T
    _ = ∑ n ∈ S, (2 * firstHitTime ω n + 1) := by
      exact Finset.sum_image hinj
    _ ≤ ∑ n ∈ S, (2 * Ω n + 1) := by
      apply Finset.sum_le_sum
      intro n hn
      have htime := firstHitTime_le_cardFactors hω
        ((mem_visitedBelow_iff.mp hn).2.2.2)
      omega

/-- The deterministic square bound with a fixed summation set and hit
indicators, ready to integrate. -/
theorem visitedCountENNReal_sq_le_sum_hitIndicators (A : Set ℕ) (X : ℕ)
    {ω : ℕ → ℕ} (hω : IsStrictDivisibilityPath ω) :
    (visitedCountENNReal A X ω) ^ 2 ≤
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then ((2 * Ω n + 1 : ℕ) : ENNReal) else 0 := by
  have hnat := visitedCount_sq_le_sum_cardFactors A X hω
  have hcast : ((visitedCount A X ω) ^ 2 : ℕ) ≤
      ∑ n ∈ visitedBelow A X ω, (2 * Ω n + 1) := hnat
  have hsum : (∑ n ∈ visitedBelow A X ω, (2 * Ω n + 1)) =
      ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
        if ω ∈ hitEvent n then (2 * Ω n + 1) else 0 := by
    rw [visitedBelow]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnA : n ∈ A <;> by_cases hhit : ω ∈ hitEvent n <;>
      simp [hnA, hhit]
  rw [hsum] at hcast
  change ((visitedCount A X ω : ℕ) : ENNReal) ^ 2 ≤ _
  exact_mod_cast hcast

/-- The Omega-weighted sum of hitting masses at cutoff `X`. -/
def omegaHitMoment (A : Set ℕ) (X : ℕ) (v : ℕ → ENNReal) : ENNReal :=
  ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
    ((2 * Ω n + 1 : ℕ) : ENNReal) * v n

/-- Integrated second-moment bound from exact hitting probabilities and an
almost-sure strict divisibility path. -/
theorem lintegral_visitedCountENNReal_sq_le_omegaHitMoment
    {mu : Measure (ℕ → ℕ)} (A : Set ℕ) (X : ℕ) (v : ℕ → ENNReal)
    (hhit : ∀ n, mu (hitEvent n) = v n)
    (hpath : ∀ᵐ ω ∂mu, IsStrictDivisibilityPath ω) :
    (∫⁻ ω, (visitedCountENNReal A X ω) ^ 2 ∂mu) ≤ omegaHitMoment A X v := by
  calc
    (∫⁻ ω, (visitedCountENNReal A X ω) ^ 2 ∂mu) ≤
        ∫⁻ ω, ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A),
          if ω ∈ hitEvent n then ((2 * Ω n + 1 : ℕ) : ENNReal) else 0 ∂mu :=
      lintegral_mono_ae (hpath.mono fun ω hω ↦
        visitedCountENNReal_sq_le_sum_hitIndicators A X hω)
    _ = omegaHitMoment A X v := by
      rw [lintegral_finsetSum]
      · unfold omegaHitMoment
        apply Finset.sum_congr rfl
        intro n hn
        have hfun : (fun a : ℕ → ℕ ↦
            if a ∈ hitEvent n then ((2 * Ω n + 1 : ℕ) : ENNReal) else 0) =
            (hitEvent n).indicator
              (fun _ ↦ ((2 * Ω n + 1 : ℕ) : ENNReal)) := by
          funext a
          simp only [Set.indicator_apply]
        rw [hfun, lintegral_indicator (measurableSet_hitEvent n)]
        simp only [setLIntegral_const, hhit n]
      · intro n hn
        exact measurable_const.ite (measurableSet_hitEvent n) measurable_const

/-! ## Normalization and reverse-Fatou extraction -/

/-- Natural-cutoff normalized count of the states of `A` visited by a path. -/
def visitedTermNat (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) : ENNReal :=
  ENNReal.ofReal
    ((visitedCount A X ω : ℝ) / Real.log (Real.log (X : ℝ)))

lemma measurable_visitedTermNat (A : Set ℕ) (X : ℕ) :
    Measurable (visitedTermNat A X) := by
  unfold visitedTermNat
  apply ENNReal.measurable_ofReal.comp
  exact ((measurable_of_countable fun n : ℕ ↦ (n : ℝ)).comp
    (measurable_visitedCount A X)).div_const _

lemma visitedTermNat_ne_top (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) :
    visitedTermNat A X ω ≠ ∞ := by
  simp [visitedTermNat]

lemma visitedTermNat_eq_div (A : Set ℕ) {X : ℕ}
    (hX : 0 < Real.log (Real.log (X : ℝ))) (ω : ℕ → ℕ) :
    visitedTermNat A X ω = visitedCountENNReal A X ω /
      ENNReal.ofReal (Real.log (Real.log (X : ℝ))) := by
  rw [visitedTermNat, ENNReal.ofReal_div_of_pos hX]
  simp [visitedCountENNReal]

/-- Normalized first moment at cutoffs where the double logarithm is
positive. -/
theorem lintegral_visitedTermNat
    {mu : Measure (ℕ → ℕ)} (A : Set ℕ) {X : ℕ}
    (hX : 0 < Real.log (Real.log (X : ℝ))) (v : ℕ → ENNReal)
    (hhit : ∀ n, mu (hitEvent n) = v n) :
    (∫⁻ ω, visitedTermNat A X ω ∂mu) =
      (∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A), v n) /
        ENNReal.ofReal (Real.log (Real.log (X : ℝ))) := by
  have hfun : (fun ω ↦ visitedTermNat A X ω) = fun ω ↦
      visitedCountENNReal A X ω /
        ENNReal.ofReal (Real.log (Real.log (X : ℝ))) := by
    funext ω
    exact visitedTermNat_eq_div A hX ω
  rw [hfun]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_visitedCountENNReal A X),
    lintegral_visitedCountENNReal (mu := mu) A X v hhit]

/-- The normalized second moment is controlled by `omegaHitMoment`. -/
theorem lintegral_visitedTermNat_sq_le
    {mu : Measure (ℕ → ℕ)} (A : Set ℕ) {X : ℕ}
    (hX : 0 < Real.log (Real.log (X : ℝ))) (v : ℕ → ENNReal)
    (hhit : ∀ n, mu (hitEvent n) = v n)
    (hpath : ∀ᵐ ω ∂mu, IsStrictDivisibilityPath ω) :
    (∫⁻ ω, (visitedTermNat A X ω) ^ 2 ∂mu) ≤
      omegaHitMoment A X v /
        (ENNReal.ofReal (Real.log (Real.log (X : ℝ)))) ^ 2 := by
  simp_rw [visitedTermNat_eq_div A hX]
  simp_rw [div_eq_mul_inv]
  simp_rw [mul_pow]
  rw [lintegral_mul_const _ ((measurable_visitedCountENNReal A X).pow_const 2)]
  rw [← ENNReal.inv_pow]
  simpa only [mul_comm] using mul_le_mul_right
    (lintegral_visitedCountENNReal_sq_le_omegaHitMoment A X v hhit hpath)
    ((ENNReal.ofReal (Real.log (Real.log (X : ℝ))) ^ 2)⁻¹)

lemma visitedBelow_subset_range_inter (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) :
    ↑(visitedBelow A X ω) ⊆ Set.range ω ∩ A := by
  intro n hn
  have hn' := mem_visitedBelow_iff.mp hn
  constructor
  · rcases hn'.2.2.2 with ⟨k, hk⟩
    exact ⟨k, hk⟩
  · exact hn'.2.2.1

lemma visitedCount_le_ncard_range_inter (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ)
    (hfinite : (Set.range ω ∩ A).Finite) :
    visitedCount A X ω ≤ (Set.range ω ∩ A).ncard := by
  rw [visitedCount]
  simpa using Set.ncard_le_ncard (visitedBelow_subset_range_inter A X ω) hfinite

/-- A path meeting `A` only finitely often has normalized visit count tending
to zero. -/
theorem tendsto_visitedTermNat_zero_of_finite_range_inter
    (A : Set ℕ) (ω : ℕ → ℕ) (hfinite : (Set.range ω ∩ A).Finite) :
    Tendsto (fun X ↦ visitedTermNat A X ω) atTop (nhds 0) := by
  let C : ℝ := ((Set.range ω ∩ A).ncard : ℝ)
  have hbound (X : ℕ) : (visitedCount A X ω : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast visitedCount_le_ncard_range_inter A X ω hfinite
  have hreal : Tendsto
      (fun X : ℕ ↦ (visitedCount A X ω : ℝ) /
        Real.log (Real.log (X : ℝ))) atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_log_log_natCast_pos] with X hX
      exact div_nonneg (by positivity) hX.le
    · filter_upwards [eventually_log_log_natCast_pos] with X hX
      exact div_le_div_of_nonneg_right (hbound X) hX.le
    · exact tendsto_log_log_natCast_atTop.const_div_atTop C
  simpa only [visitedTermNat, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal

/-- A positive limsup of normalized visits forces infinitely many visited
elements of `A`. -/
theorem infinite_range_inter_of_pos_le_limsup_visitedTermNat
    {A : Set ℕ} {ω : ℕ → ℕ} {δ : ENNReal} (hδ : 0 < δ)
    (hle : δ ≤ limsup (fun X ↦ visitedTermNat A X ω) atTop) :
    (Set.range ω ∩ A).Infinite := by
  by_contra hnot
  have hfinite : (Set.range ω ∩ A).Finite := Set.not_infinite.mp hnot
  have hzero := (tendsto_visitedTermNat_zero_of_finite_range_inter A ω hfinite).limsup_eq
  rw [hzero] at hle
  exact (not_lt_of_ge hle) hδ

/-- Uniform second moments give a finite uniform bound for first moments. -/
theorem limsup_lintegral_le_one_add_of_uniform_secondMoment
    {Sample : Type*} [MeasurableSpace Sample] {mu : Measure Sample} [IsProbabilityMeasure mu]
    (Z : ℕ → Sample → ENNReal) (hZ : ∀ n, Measurable (Z n))
    (hfinite : ∀ n ω, Z n ω ≠ ∞) {M : ENNReal}
    (hsecond : ∀ n, ∫⁻ ω, (Z n ω) ^ 2 ∂mu ≤ M) :
    limsup (fun n ↦ ∫⁻ ω, Z n ω ∂mu) atTop ≤ 1 + M := by
  have hfirst (n : ℕ) : (∫⁻ ω, Z n ω ∂mu) ≤ 1 + M := by
    have htrunc : (∫⁻ ω, min (Z n ω) 1 ∂mu) ≤ 1 := by
      calc
        (∫⁻ ω, min (Z n ω) 1 ∂mu) ≤ ∫⁻ _ : Sample, 1 ∂mu :=
          lintegral_mono fun ω ↦ min_le_right _ _
        _ = 1 := by simp
    have htail := lintegral_le_truncated_add_secondMoment_div Z hZ hfinite
      hsecond one_ne_zero (by simp) n
    exact htail.trans (by
      simpa only [div_one, add_comm] using add_le_add_right htrunc M)
  exact limsup_le_of_le (hf := by isBoundedDefault) (Eventually.of_forall hfirst)

/-- An eventual uniform second-moment bound forces every target below the
limsup of the first moments to be finite. -/
theorem target_ne_top_of_le_limsup_lintegral_of_eventually_secondMoment
    {Sample : Type*} [MeasurableSpace Sample]
    {mu : Measure Sample} [IsProbabilityMeasure mu]
    (Z : ℕ → Sample → ENNReal) (hZ : ∀ n, Measurable (Z n))
    (hfinite : ∀ n ω, Z n ω ≠ ∞) (N₀ : ℕ) {M δ : ENNReal}
    (hM : M ≠ ∞)
    (hsecond : ∀ n, N₀ ≤ n → ∫⁻ ω, (Z n ω) ^ 2 ∂mu ≤ M)
    (hmean : δ ≤ limsup (fun n ↦ ∫⁻ ω, Z n ω ∂mu) atTop) :
    δ ≠ ∞ := by
  let Y : ℕ → Sample → ENNReal := fun n ω ↦ Z (n + N₀) ω
  have hYsecond : ∀ n, ∫⁻ ω, (Y n ω) ^ 2 ∂mu ≤ M := fun n ↦
    hsecond (n + N₀) (Nat.le_add_left N₀ n)
  have hYlim : limsup (fun n ↦ ∫⁻ ω, Y n ω ∂mu) atTop ≤ 1 + M :=
    limsup_lintegral_le_one_add_of_uniform_secondMoment Y
      (fun n ↦ hZ (n + N₀)) (fun n ω ↦ hfinite (n + N₀) ω) hYsecond
  have hshift : limsup (fun n ↦ ∫⁻ ω, Y n ω ∂mu) atTop =
      limsup (fun n ↦ ∫⁻ ω, Z n ω ∂mu) atTop := by
    exact limsup_nat_add (fun n ↦ ∫⁻ ω, Z n ω ∂mu) N₀
  exact ne_top_of_le_ne_top (by finiteness : 1 + M ≠ ∞)
    (hmean.trans (hshift ▸ hYlim))

/-- Reverse-Fatou extraction when the uniform square bound starts only at a
fixed natural cutoff. -/
theorem exists_limsup_ge_of_eventually_uniform_secondMoment
    {Sample : Type*} [MeasurableSpace Sample]
    {mu : Measure Sample} [IsProbabilityMeasure mu]
    (Z : ℕ → Sample → ENNReal) (hZ : ∀ n, Measurable (Z n))
    (hfinite : ∀ n ω, Z n ω ≠ ∞) (N₀ : ℕ) {M δ : ENNReal}
    (hM : M ≠ ∞)
    (hsecond : ∀ n, N₀ ≤ n → ∫⁻ ω, (Z n ω) ^ 2 ∂mu ≤ M)
    (hmean : δ ≤ limsup (fun n ↦ ∫⁻ ω, Z n ω ∂mu) atTop)
    (hδ : δ ≠ ∞) {N : Set Sample} (hN : mu N = 0) :
    ∃ ω ∉ N, δ ≤ limsup (fun n ↦ Z n ω) atTop := by
  let Y : ℕ → Sample → ENNReal := fun n ω ↦ Z (n + N₀) ω
  have hYsecond : ∀ n, ∫⁻ ω, (Y n ω) ^ 2 ∂mu ≤ M := fun n ↦
    hsecond (n + N₀) (Nat.le_add_left N₀ n)
  have hYmean : δ ≤ limsup (fun n ↦ ∫⁻ ω, Y n ω ∂mu) atTop := by
    rw [limsup_nat_add (fun n ↦ ∫⁻ ω, Z n ω ∂mu) N₀]
    exact hmean
  obtain ⟨ω, hωN, hω⟩ := exists_limsup_ge_of_uniform_secondMoment
    Y (fun n ↦ hZ (n + N₀)) (fun n ω ↦ hfinite (n + N₀) ω)
    hM hYsecond hYmean hδ hN
  refine ⟨ω, hωN, ?_⟩
  rw [← limsup_nat_add (fun n ↦ Z n ω) N₀]
  exact hω

/-- Eventual version of the extraction theorem.  This is the form used with
an asymptotic Omega estimate, and avoids treating the finitely many small
cutoffs separately. -/
theorem exists_path_with_limsup_visitedTermNat_ge_of_eventually_secondMoment
    {mu : Measure (ℕ → ℕ)} [IsProbabilityMeasure mu]
    (A : Set ℕ) (N₀ : ℕ) {M : ENNReal} (hM : M ≠ ∞)
    (hsecond : ∀ X, N₀ ≤ X →
      ∫⁻ ω, (visitedTermNat A X ω) ^ 2 ∂mu ≤ M)
    (hmean : weightedRateNat A ≤
      limsup (fun X ↦ ∫⁻ ω, visitedTermNat A X ω ∂mu) atTop)
    {N : Set (ℕ → ℕ)} (hN : mu N = 0) :
    ∃ ω ∉ N, weightedRateNat A ≤
      limsup (fun X ↦ visitedTermNat A X ω) atTop := by
  have hrate : weightedRateNat A ≠ ∞ :=
    target_ne_top_of_le_limsup_lintegral_of_eventually_secondMoment
      (fun X ω ↦ visitedTermNat A X ω) (measurable_visitedTermNat A)
      (fun X ω ↦ visitedTermNat_ne_top A X ω) N₀ hM hsecond hmean
  exact exists_limsup_ge_of_eventually_uniform_secondMoment
    (fun X ω ↦ visitedTermNat A X ω) (measurable_visitedTermNat A)
    (fun X ω ↦ visitedTermNat_ne_top A X ω) N₀ hM hsecond hmean hrate hN

/-- Positive target rate upgrades the extracted path to one meeting `A`
infinitely often. -/
theorem exists_infinite_path_with_limsup_visitedTermNat_ge_of_eventually_secondMoment
    {mu : Measure (ℕ → ℕ)} [IsProbabilityMeasure mu]
    (A : Set ℕ) (N₀ : ℕ) {M : ENNReal} (hM : M ≠ ∞)
    (hsecond : ∀ X, N₀ ≤ X →
      ∫⁻ ω, (visitedTermNat A X ω) ^ 2 ∂mu ≤ M)
    (hmean : weightedRateNat A ≤
      limsup (fun X ↦ ∫⁻ ω, visitedTermNat A X ω ∂mu) atTop)
    (hpos : 0 < weightedRateNat A)
    {N : Set (ℕ → ℕ)} (hN : mu N = 0) :
    ∃ ω ∉ N, weightedRateNat A ≤
        limsup (fun X ↦ visitedTermNat A X ω) atTop ∧
      (Set.range ω ∩ A).Infinite := by
  obtain ⟨ω, hωN, hωrate⟩ :=
    exists_path_with_limsup_visitedTermNat_ge_of_eventually_secondMoment
      A N₀ hM hsecond hmean hN
  exact ⟨ω, hωN, hωrate,
    infinite_range_inter_of_pos_le_limsup_visitedTermNat hpos hωrate⟩

end

end
end

/-! ### Upstream module `BoundedGaps/Maynard/PrimeMertens.lean` -/

noncomputable section

/-!
# A bounded-error prime Mertens estimate

This proves the arithmetic input needed by the `kappa = 1` specialization of
GGPY2009, Lemma 4.  The von Mangoldt harmonic sum is compared with
`log (n !) / n`; the contribution from non-prime prime powers is then removed
using its summability in pinned Mathlib.
-/

namespace BoundedGaps.Maynard

open _root_.Finset _root_.Nat _root_.Real _root_.ArithmeticFunction

noncomputable def mangoldtHarmonicSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)

noncomputable def primeLogHarmonicSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)

private noncomputable def mangoldtFloorAverage (n : ℕ) : ℝ :=
  (∑ d ∈ Ioc 0 n,
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ)

private noncomputable def nonprimeMangoldtHarmonicSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n,
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)

theorem sum_Ioc_log_eq_log_factorial (n : ℕ) :
    (∑ m ∈ Ioc 0 n, Real.log m) = Real.log n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ,
        Nat.cast_mul, Real.log_mul]
      · ring
      · exact_mod_cast Nat.succ_ne_zero n
      · exact_mod_cast Nat.factorial_ne_zero n

theorem sum_Ioc_log_eq_mangoldt_floor (n : ℕ) :
    (∑ m ∈ Ioc 0 n, Real.log m) =
      ∑ d ∈ Ioc 0 n,
        ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
  calc
    (∑ m ∈ Ioc 0 n, Real.log m) =
        ∑ m ∈ Ioc 0 n,
          (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) m := by
      apply sum_congr rfl
      intro m hm
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
    _ = _ := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
      ArithmeticFunction.vonMangoldt n

private theorem floorAverage_le_harmonic {n : ℕ} (hn : 0 < n) :
    mangoldtFloorAverage n ≤ mangoldtHarmonicSum n := by
  unfold mangoldtFloorAverage mangoldtHarmonicSum
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hfloor : ((n / d : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hdPos)]
    norm_cast
    simpa only [one_mul] using Nat.div_mul_le_self n d
  calc
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) =
        ArithmeticFunction.vonMangoldt d * (((n / d : ℕ) : ℝ) / n) := by
      ring
    _ ≤ ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d / (d : ℝ) := by ring

private theorem harmonic_le_floorAverage_add_psi {n : ℕ} (hn : 0 < n) :
    mangoldtHarmonicSum n ≤ mangoldtFloorAverage n + Chebyshev.psi n / n := by
  unfold mangoldtHarmonicSum mangoldtFloorAverage
  calc
    (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
        ∑ d ∈ Ioc 0 n,
          (ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
            ArithmeticFunction.vonMangoldt d / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
      have hmod := Nat.mod_lt n hdPos
      have hdecomp := Nat.div_add_mod n d
      have hnd : n ≤ (n / d + 1) * d := by
        calc
          n = d * (n / d) + n % d := hdecomp.symm
          _ ≤ d * (n / d) + d := Nat.add_le_add_left hmod.le _
          _ = (n / d + 1) * d := by
            rw [Nat.add_mul, one_mul, Nat.mul_comm (n / d) d]
      have hfloor : (1 : ℝ) / d ≤
          ((n / d : ℕ) : ℝ) / n + 1 / n := by
        calc
          (1 : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) / n := by
            rw [div_le_div_iff₀ (by exact_mod_cast hdPos) (by exact_mod_cast hn)]
            norm_cast
            simpa only [one_mul] using hnd
          _ = ((n / d : ℕ) : ℝ) / n + 1 / n := by
            push_cast
            ring
      calc
        ArithmeticFunction.vonMangoldt d / (d : ℝ) =
            ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) := by ring
        _ ≤ ArithmeticFunction.vonMangoldt d *
            (((n / d : ℕ) : ℝ) / n + 1 / n) :=
          mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
            ArithmeticFunction.vonMangoldt d / (n : ℝ) := by ring
    _ = (∑ d ∈ Ioc 0 n,
          ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ) +
        Chebyshev.psi n / n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      congr 2
      simp [Chebyshev.psi]

private theorem log_sub_one_le_floorAverage {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ mangoldtFloorAverage n := by
  have hsum := sum_Ioc_log_eq_mangoldt_floor n
  have hfactorial := sum_Ioc_log_eq_log_factorial n
  have hstirling := Stirling.le_log_factorial_stirling hn.ne'
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    nlinarith [Real.pi_gt_three]
  have hbasic : (n : ℝ) * Real.log n - n ≤ Real.log n ! := by
    linarith
  unfold mangoldtFloorAverage
  rw [← hsum, hfactorial]
  apply (le_div_iff₀ (by exact_mod_cast hn)).2
  nlinarith

private theorem floorAverage_le_log {n : ℕ} (hn : 0 < n) :
    mangoldtFloorAverage n ≤ Real.log n := by
  have hsum := sum_Ioc_log_eq_mangoldt_floor n
  have hfactorial := sum_Ioc_log_eq_log_factorial n
  have hfacReal : (n ! : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlogFac : Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by simp only [Set.mem_Ioi]; positivity)
      (by simp only [Set.mem_Ioi]; positivity) hfacReal
  rw [Real.log_pow] at hlogFac
  unfold mangoldtFloorAverage
  rw [← hsum, hfactorial]
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  nlinarith

theorem abs_mangoldtHarmonicSum_sub_log_le (n : ℕ) :
    |mangoldtHarmonicSum n - Real.log n| ≤ Real.log 4 + 4 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
      have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_nonneg (by norm_num)
      linarith
    simpa [mangoldtHarmonicSum] using hC
  have hlowerFloor := log_sub_one_le_floorAverage hn
  have hupperFloor := floorAverage_le_log hn
  have hfloorLe := floorAverage_le_harmonic hn
  have hharmonicUpper := harmonic_le_floorAverage_add_psi hn
  have hpsi := Chebyshev.psi_le_const_mul_self
    (show (0 : ℝ) ≤ n by positivity)
  have hpsiDiv : Chebyshev.psi n / n ≤ Real.log 4 + 4 := by
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    simpa [mul_comm] using hpsi
  rw [abs_le]
  constructor
  · have hC : (1 : ℝ) ≤ Real.log 4 + 4 := by
      have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_nonneg (by norm_num)
      linarith
    linarith
  · linarith

private theorem mangoldtHarmonicSum_eq_prime_add_nonprime (n : ℕ) :
    mangoldtHarmonicSum n =
      primeLogHarmonicSum n + nonprimeMangoldtHarmonicSum n := by
  classical
  unfold mangoldtHarmonicSum primeLogHarmonicSum
    nonprimeMangoldtHarmonicSum
  calc
    (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
        ∑ d ∈ Ioc 0 n,
          ((if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ) +
            (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hp : d.Prime <;> simp [hp]
    _ = (∑ d ∈ Ioc 0 n,
          (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) +
        ∑ d ∈ Ioc 0 n,
          (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ) := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      calc
        (∑ d ∈ Ioc 0 n,
            (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) =
            ∑ p ∈ (Ioc 0 n).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
          simp only [ite_div, zero_div, Finset.sum_filter]
        _ = ∑ p ∈ Nat.primesLE n,
              ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
          apply Finset.sum_congr
          · rw [Nat.primesLE_eq_filter_Icc_one]
            ext p
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hp, hpn⟩, hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mpr hp, hpn⟩, hprime⟩
            · rintro ⟨⟨hp, hpn⟩, hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mp hp, hpn⟩, hprime⟩
          · intro p hp
            rfl
        _ = ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime
            (Nat.prime_of_mem_primesLE hp)]

private theorem summable_nonprimeMangoldtTerm :
    Summable fun n : ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hcast : ∀ n : ℕ, (n : ZMod 1) = 0 :=
    fun n => Subsingleton.elim _ _
  simpa [ArithmeticFunction.vonMangoldt.residueClass, hcast] using
    (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
      (0 : ZMod 1))

theorem exists_uniform_abs_primeLogHarmonicSum_sub_log :
    ∃ C : ℝ, ∀ n : ℕ,
      |primeLogHarmonicSum n - Real.log n| ≤ C := by
  let f : ℕ → ℝ := fun d =>
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
  refine ⟨Real.log 4 + 4 + ∑' d : ℕ, f d, fun n => ?_⟩
  have hfNonneg (d : ℕ) : 0 ≤ f d := by
    unfold f
    split_ifs <;> positivity
  have hfSummable : Summable f := summable_nonprimeMangoldtTerm
  have hnonprimeNonneg : 0 ≤ nonprimeMangoldtHarmonicSum n := by
    change 0 ≤ ∑ d ∈ Ioc 0 n, f d
    exact Finset.sum_nonneg fun d hd => hfNonneg d
  have hnonprimeLe : nonprimeMangoldtHarmonicSum n ≤ ∑' d : ℕ, f d := by
    change (∑ d ∈ Ioc 0 n, f d) ≤ ∑' d : ℕ, f d
    exact hfSummable.sum_le_tsum (Ioc 0 n) fun d hd => hfNonneg d
  have hsplit := mangoldtHarmonicSum_eq_prime_add_nonprime n
  have heq : primeLogHarmonicSum n - Real.log n =
      (mangoldtHarmonicSum n - Real.log n) -
        nonprimeMangoldtHarmonicSum n := by
    rw [hsplit]
    ring
  rw [heq]
  calc
    |(mangoldtHarmonicSum n - Real.log n) -
        nonprimeMangoldtHarmonicSum n| ≤
        |mangoldtHarmonicSum n - Real.log n| +
          |nonprimeMangoldtHarmonicSum n| := abs_sub _ _
    _ ≤ (Real.log 4 + 4) + (∑' d : ℕ, f d) := by
      apply add_le_add (abs_mangoldtHarmonicSum_sub_log_le n)
      rwa [abs_of_nonneg hnonprimeNonneg]

end BoundedGaps.Maynard

end
/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697PrimeHarmonic.lean` -/

section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Reciprocal-prime Mertens estimate for Erdős Problem 697

The pinned analytic dependency proves Mertens' estimate with logarithmic
prime weights.  Finite Abel summation removes that logarithm here.  The
result is the bounded-error form

`∑_{p ≤ x} 1/p = log (log x) + O(1)`,

with all constants quantified and no additional assumptions.
-/

open _root_.MeasureTheory _root_.Set
namespace Erdos697.PrimeHarmonic

noncomputable section

/-- The reciprocal-prime sum up to a natural endpoint. -/
def sum (x : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE x, (1 : ℝ) / p

/-- Abel summation converts the logarithmically weighted prime sum into the
ordinary reciprocal-prime sum. -/
theorem sum_eq_primeLogHarmonic_abel {x : ℕ} (hx : 2 ≤ x) :
    sum x =
      BoundedGaps.Maynard.primeLogHarmonicSum x / Real.log (x : ℝ) +
        ∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2) := by
  classical
  let c : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hCumulative (m : ℕ) :
      (∑ n ∈ Finset.Icc 0 m, c n) =
        BoundedGaps.Maynard.primeLogHarmonicSum m := by
    unfold BoundedGaps.Maynard.primeLogHarmonicSum
    calc
      (∑ n ∈ Finset.Icc 0 m, c n) =
          ∑ n ∈ (Finset.Icc 0 m).filter Nat.Prime,
            Real.log (n : ℝ) / (n : ℝ) := by
              simp [c, Finset.sum_filter]
      _ = ∑ p ∈ Nat.primesLE m,
            Real.log (p : ℝ) / (p : ℝ) := by
              rw [Nat.primesLE_eq_filter_Icc_zero]
  have hWeighted :
      (∑ n ∈ Finset.Icc 0 x, (Real.log (n : ℝ))⁻¹ * c n) = sum x := by
    unfold sum
    calc
      (∑ n ∈ Finset.Icc 0 x, (Real.log (n : ℝ))⁻¹ * c n) =
          ∑ n ∈ (Finset.Icc 0 x).filter Nat.Prime,
            (1 : ℝ) / n := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro n hn
              by_cases hp : n.Prime
              · have hlog : Real.log (n : ℝ) ≠ 0 := hp.log_ne_zero
                simp [c, hp]
                field_simp
              · simp [c, hp]
      _ = ∑ p ∈ Nat.primesLE x, (1 : ℝ) / p := by
            rw [Nat.primesLE_eq_filter_Icc_zero]
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hDifferentiable : ∀ t ∈ Set.Icc (2 : ℝ) (x : ℝ),
      DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t := by
    intro t ht
    exact Real.differentiableAt_inv_log (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.1])
  have hDerivIntegrable : IntegrableOn
      (deriv fun t : ℝ => (Real.log t)⁻¹)
      (Set.Icc (2 : ℝ) (x : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousWithinAt.congr ?_
        (fun _ _ => Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one ?_ ?_)
      · linarith [ht.1]
      · linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hAbel := sum_mul_eq_sub_integral_mul₁ c
    (f := fun t : ℝ => (Real.log t)⁻¹)
    (by norm_num [c]) (by norm_num [c]) (x : ℝ)
    hDifferentiable hDerivIntegrable
  rw [← intervalIntegral.integral_of_le hxReal] at hAbel
  have hIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ),
          deriv (fun u : ℝ => (Real.log u)⁻¹) t *
            ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
        -(∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    change deriv (fun u : ℝ => (Real.log u)⁻¹) t *
        (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
      -(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
        (t * Real.log t ^ 2))
    rw [hCumulative, Real.deriv_inv_log_apply]
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    field_simp
  rw [Nat.floor_natCast, hWeighted, hCumulative, hIntegral] at hAbel
  calc
    sum x =
        (Real.log (x : ℝ))⁻¹ *
            BoundedGaps.Maynard.primeLogHarmonicSum x -
          -(∫ t in (2 : ℝ)..(x : ℝ),
            BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
              (t * Real.log t ^ 2)) := hAbel
    _ = BoundedGaps.Maynard.primeLogHarmonicSum x /
          Real.log (x : ℝ) +
        ∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2) := by
      simp only [div_eq_mul_inv]
      ring

private theorem intervalIntegrable_primeLogHarmonic_div
    {x : ℕ} (hx : 2 ≤ x) :
    IntervalIntegrable
      (fun t : ℝ =>
        BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
          (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
  classical
  let c : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hCumulative (m : ℕ) :
      (∑ n ∈ Finset.Icc 0 m, c n) =
        BoundedGaps.Maynard.primeLogHarmonicSum m := by
    unfold BoundedGaps.Maynard.primeLogHarmonicSum
    calc
      (∑ n ∈ Finset.Icc 0 m, c n) =
          ∑ n ∈ (Finset.Icc 0 m).filter Nat.Prime,
            Real.log (n : ℝ) / (n : ℝ) := by
              simp [c, Finset.sum_filter]
      _ = ∑ p ∈ Nat.primesLE m,
            Real.log (p : ℝ) / (p : ℝ) := by
              rw [Nat.primesLE_eq_filter_Icc_zero]
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hDerivIntegrable : IntegrableOn
      (deriv fun t : ℝ => (Real.log t)⁻¹)
      (Set.Icc (2 : ℝ) (x : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousWithinAt.congr ?_
        (fun _ _ => Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one ?_ ?_)
      · linarith [ht.1]
      · linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hProductIntegrable : IntegrableOn
      (fun t : ℝ =>
        deriv (fun u : ℝ => (Real.log u)⁻¹) t *
          ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)
      (Set.Icc (2 : ℝ) (x : ℝ)) :=
    integrableOn_mul_sum_Icc c (a := (2 : ℝ)) (b := (x : ℝ))
      (m := 0) (by norm_num) hDerivIntegrable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxReal]
  apply hProductIntegrable.neg.congr_fun _ measurableSet_Icc
  intro t ht
  change -(deriv (fun u : ℝ => (Real.log u)⁻¹) t *
      (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)) = _
  rw [hCumulative, Real.deriv_inv_log_apply]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1])
      (by linarith [ht.1])
  field_simp

/-- Mertens' reciprocal-prime theorem with one uniform absolute constant. -/
theorem exists_uniform_abs_sum_sub_log_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
      |sum x - Real.log (Real.log (x : ℝ))| ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    BoundedGaps.Maynard.exists_uniform_abs_primeLogHarmonicSum_sub_log
  let C : ℝ :=
    |1 - Real.log (Real.log 2)| +
      C₀ / Real.log 2 + (C₀ + Real.log 2) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀nonneg : 0 ≤ C₀ := by
    exact (abs_nonneg
      (BoundedGaps.Maynard.primeLogHarmonicSum 2 - Real.log 2)).trans
        (hC₀ 2)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hCnonneg, ?_⟩
  intro x hx
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxOne : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hxOne
  rw [sum_eq_primeLogHarmonic_abel hx]
  let E : ℕ → ℝ := fun n =>
    BoundedGaps.Maynard.primeLogHarmonicSum n - Real.log n
  have hE (n : ℕ) : |E n| ≤ C₀ := hC₀ n
  let B : ℝ := C₀ + Real.log 2
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hsplitEndpoint :
      BoundedGaps.Maynard.primeLogHarmonicSum x /
          Real.log (x : ℝ) =
        1 + E x / Real.log (x : ℝ) := by
    dsimp [E]
    field_simp
    ring
  have hfloorLogError (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
      |Real.log (⌊t⌋₊ : ℝ) - Real.log t| ≤ Real.log 2 := by
    have hfloorNat : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht.1
    have hfloorPos : (0 : ℝ) < ⌊t⌋₊ := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
    have htPos : 0 < t := by linarith [ht.1]
    have hfloorLe : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have htLt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have haddLe : (⌊t⌋₊ : ℝ) + 1 ≤ 2 * (⌊t⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊t⌋₊ + 1 ≤ 2 * ⌊t⌋₊ by omega)
    have htLe : t ≤ 2 * (⌊t⌋₊ : ℝ) := (le_of_lt htLt).trans haddLe
    have hlogFloorLe : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
      Real.strictMonoOn_log.monotoneOn
        (by simp only [Set.mem_Ioi]; exact hfloorPos)
        (by simp only [Set.mem_Ioi]; exact htPos) hfloorLe
    have htwoFloorPos : 0 < 2 * (⌊t⌋₊ : ℝ) := mul_pos (by norm_num) hfloorPos
    have hlogTLe : Real.log t ≤ Real.log (2 * (⌊t⌋₊ : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn
        (by simp only [Set.mem_Ioi]; exact htPos)
        (by simp only [Set.mem_Ioi]; exact htwoFloorPos) htLe
    rw [abs_of_nonpos (sub_nonpos.mpr hlogFloorLe)]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hfloorPos.ne'] at hlogTLe
    linarith
  have hFloorNumerator (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
      |BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ - Real.log t| ≤ B := by
    have htri := abs_sub_le
      (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊)
      (Real.log (⌊t⌋₊ : ℝ)) (Real.log t)
    dsimp [B]
    exact htri.trans (add_le_add (hC₀ ⌊t⌋₊) (hfloorLogError t ht))
  have hMainIntegrable : IntervalIntegrable
      (fun t : ℝ => Real.log t / (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 hlog)
    fun_prop
  have hErrorIntegrable : IntervalIntegrable
      (fun t : ℝ =>
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
    convert (intervalIntegrable_primeLogHarmonic_div hx).sub hMainIntegrable using 1
    ext t
    ring
  have hIntegralSplit :
      (∫ t in (2 : ℝ)..(x : ℝ),
        BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
          (t * Real.log t ^ 2)) =
      (∫ t in (2 : ℝ)..(x : ℝ),
        (Real.log t) / (t * Real.log t ^ 2)) +
      (∫ t in (2 : ℝ)..(x : ℝ),
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add hMainIntegrable hErrorIntegrable]
    · apply intervalIntegral.integral_congr
      intro t _
      ring
  have hMainIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ),
        Real.log t / (t * Real.log t ^ 2)) =
      Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) := by
    calc
      (∫ t in (2 : ℝ)..(x : ℝ),
          Real.log t / (t * Real.log t ^ 2)) =
          ∫ t in (2 : ℝ)..(x : ℝ), t⁻¹ / Real.log t := by
            apply intervalIntegral.integral_congr
            intro t _
            by_cases ht0 : t = 0
            · simp [ht0]
            by_cases hlog : Real.log t = 0
            · simp [hlog]
            field_simp
      _ = Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) :=
        integral_inv_div_log (a := (2 : ℝ)) (b := (x : ℝ))
          (by norm_num) hxOne
  have hKernelIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ), (t * Real.log t ^ 2)⁻¹) =
        (Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹ := by
    calc
      (∫ t in (2 : ℝ)..(x : ℝ), (t * Real.log t ^ 2)⁻¹) =
          ∫ t in (2 : ℝ)..(x : ℝ), t⁻¹ / Real.log t ^ 2 := by
            apply intervalIntegral.integral_congr
            intro t _
            by_cases ht0 : t = 0
            · simp [ht0]
            by_cases hlog : Real.log t = 0
            · simp [hlog]
            field_simp
      _ = (Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹ :=
        integral_inv_div_log_sq (a := (2 : ℝ)) (b := (x : ℝ))
          (by norm_num) hxOne
  have hKernelIntegrable : IntervalIntegrable
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹)
      volume (2 : ℝ) (x : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 hlog)
    fun_prop
  have hErrorIntegral :
      |∫ t in (2 : ℝ)..(x : ℝ),
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2)| ≤ B / Real.log 2 := by
    have hMajorant := hKernelIntegrable.const_mul B
    have hPointwise (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
        ‖(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)‖ ≤
          B * (t * Real.log t ^ 2)⁻¹ := by
      have htOne : 1 < t := by linarith [ht.1]
      have hdenPos : 0 < t * Real.log t ^ 2 :=
        mul_pos (by linarith [ht.1]) (sq_pos_of_pos (Real.log_pos htOne))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenPos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hFloorNumerator t ht)
        (inv_nonneg.mpr hdenPos.le)
    calc
      |∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)| =
          ‖∫ t in (2 : ℝ)..(x : ℝ),
            (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
              Real.log t) / (t * Real.log t ^ 2)‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ∫ t in (2 : ℝ)..(x : ℝ),
          ‖(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hxReal
      _ ≤ ∫ t in (2 : ℝ)..(x : ℝ),
          B * (t * Real.log t ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hxReal hErrorIntegrable.norm
              hMajorant hPointwise
      _ = B * ((Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹) := by
            rw [intervalIntegral.integral_const_mul, hKernelIntegral]
      _ ≤ B / Real.log 2 := by
            have hinvx : 0 ≤ (Real.log (x : ℝ))⁻¹ := inv_nonneg.mpr hlogx.le
            have := mul_le_mul_of_nonneg_left
              (sub_le_self (Real.log 2)⁻¹ hinvx) hBnonneg
            simpa [div_eq_mul_inv] using this
  have hEndpointError : |E x / Real.log (x : ℝ)| ≤ C₀ / Real.log 2 := by
    rw [abs_div, abs_of_pos hlogx]
    apply div_le_div₀ hC₀nonneg (hE x) hlog2
    exact Real.strictMonoOn_log.monotoneOn
      (by simp only [Set.mem_Ioi]; norm_num)
      (by simp only [Set.mem_Ioi]; positivity)
      (by exact_mod_cast hx)
  rw [hsplitEndpoint, hIntegralSplit, hMainIntegral]
  have hrewrite :
      1 + E x / Real.log (x : ℝ) +
          (Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) +
            (∫ t in (2 : ℝ)..(x : ℝ),
              (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
                Real.log t) / (t * Real.log t ^ 2))) -
          Real.log (Real.log (x : ℝ)) =
        (1 - Real.log (Real.log 2)) +
          E x / Real.log (x : ℝ) +
          (∫ t in (2 : ℝ)..(x : ℝ),
            (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
              Real.log t) / (t * Real.log t ^ 2)) := by ring
  rw [hrewrite]
  calc
    |(1 - Real.log (Real.log 2)) + E x / Real.log (x : ℝ) +
        (∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2))| ≤
      |1 - Real.log (Real.log 2)| + |E x / Real.log (x : ℝ)| +
        |∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |1 - Real.log (Real.log 2)| + C₀ / Real.log 2 +
        B / Real.log 2 := by linarith
    _ = C := by rfl

end

end Erdos697.PrimeHarmonic

end

/-! ### Upstream module `ErdosProblems/Erdos1217/OmegaBound.lean` -/

section
/-!
# Omega bounds for Erdős Problem 1217

This file supplies the elementary number-theoretic estimates used in the
second-moment argument.  In particular, strict divisibility increases the
number of prime factors (with multiplicity), and the model stationary weight
`1 / (n * log n)` contracts on taking a nontrivial multiple.
-/

open scoped BigOperators ArithmeticFunction.Omega
open _root_.Filter

namespace OmegaBound

noncomputable section

/-- Nonnegativity of the summand in the weighted Omega moment. -/
theorem omegaLogKernel_nonneg (n : ℕ) :
    0 ≤ (Ω n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp
  · have hn2 : 2 ≤ n := by omega
    positivity

/-! ## A finite first moment for `Ω` -/

private theorem cardFactors_eq_sum_prime_power_divisors (n : ℕ) :
    Ω n = ∑ p ∈ n.primeFactors,
      ((Finset.Ico 1 n).filter fun i ↦ p ^ i ∣ n).card := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  rw [Finsupp.sum]
  apply Finset.sum_congr
  · exact Nat.support_factorization n
  · intro p hp
    exact Nat.factorization_eq_card_pow_dvd n
      (Nat.prime_of_mem_primeFactors hp)

private theorem cardFactors_le_prime_power_occurrences
    {X n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    Ω n ≤ ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
      ∑ i ∈ Finset.Ico 1 X, if p ^ i ∣ n then 1 else 0 := by
  rw [cardFactors_eq_sum_prime_power_divisors]
  have hnData := Finset.mem_Icc.mp hn
  have hpf :
      n.primeFactors ⊆ (Finset.Icc 2 X).filter Nat.Prime := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨hprime.two_le,
          (Nat.le_of_dvd hnData.1
            (Nat.dvd_of_mem_primeFactors hp)).trans hnData.2⟩,
        hprime⟩
  calc
    (∑ p ∈ n.primeFactors,
      ((Finset.Ico 1 n).filter fun i ↦ p ^ i ∣ n).card) ≤
        ∑ p ∈ n.primeFactors,
          ∑ i ∈ Finset.Ico 1 X, if p ^ i ∣ n then 1 else 0 := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.card_eq_sum_ones]
            simp only [Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.Ico_subset_Ico_right hnData.2
            · intro i hi hnot
              split_ifs <;> omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpf (by
      intro p hp hnot
      exact Finset.sum_nonneg fun i hi ↦ by split_ifs <;> omega)

private theorem sum_cardFactors_le_sum_prime_powers (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, Ω n ≤
      ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        ∑ i ∈ Finset.Ico 1 X, X / (p ^ i) := by
  let Ns := Finset.Icc 1 X
  let Ps := (Finset.Icc 2 X).filter Nat.Prime
  let Is := Finset.Ico 1 X
  have hpoint :
      ∀ n ∈ Ns,
        Ω n ≤
          ∑ p ∈ Ps, ∑ i ∈ Is, if p ^ i ∣ n then 1 else 0 := by
    intro n hn
    exact cardFactors_le_prime_power_occurrences
      (by simpa [Ns] using hn)
  calc
    ∑ n ∈ Ns, Ω n ≤
        ∑ n ∈ Ns,
          ∑ p ∈ Ps, ∑ i ∈ Is, if p ^ i ∣ n then 1 else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ p ∈ Ps,
          ∑ i ∈ Is, ∑ n ∈ Ns, if p ^ i ∣ n then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ p ∈ Ps, ∑ i ∈ Is, X / (p ^ i) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro i hi
      have hNs : Ns = Finset.Ioc 0 X := by
        ext n
        simp [Ns]
        omega
      rw [hNs, Finset.sum_boole]
      exact Nat.Ioc_filter_dvd_card_eq_div X (p ^ i)

private theorem sum_inv_prime_powers_le
    {p X : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.Ico 1 X, (1 : ℝ) / (p : ℝ) ^ i ≤ 2 / p := by
  have hp0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hp1 : (1 : ℝ) / p < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt
  have hgeom :=
    geom_sum_Ico_le_of_lt_one (m := 1) (n := X) hp0 hp1
  have heq :
      ((1 : ℝ) / p) ^ 1 / (1 - (1 : ℝ) / p) =
        1 / ((p : ℝ) - 1) := by
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpR]
  have hlast : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpminus : (0 : ℝ) < p - 1 := by linarith
    apply (div_le_div_iff₀ hpminus hpR).2
    linarith
  calc
    ∑ i ∈ Finset.Ico 1 X, (1 : ℝ) / (p : ℝ) ^ i =
        ∑ i ∈ Finset.Ico 1 X, ((1 : ℝ) / p) ^ i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [one_div_pow]
    _ ≤ ((1 : ℝ) / p) ^ 1 / (1 - (1 : ℝ) / p) := hgeom
    _ = 1 / ((p : ℝ) - 1) := heq
    _ ≤ 2 / p := hlast

/-- A finite first-moment bound for `Ω`, expressed using the reciprocal-prime
sum already estimated by Mertens' theorem. -/
theorem sum_cardFactors_le_primeHarmonic (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, Ω n : ℝ) ≤
      (X : ℝ) * 2 * Erdos697.PrimeHarmonic.sum X := by
  have hnat := sum_cardFactors_le_sum_prime_powers X
  have hcast :
      (∑ n ∈ Finset.Icc 1 X, Ω n : ℝ) ≤
        ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          ∑ i ∈ Finset.Ico 1 X,
            ((X / (p ^ i) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (∑ n ∈ Finset.Icc 1 X, Ω n : ℝ) ≤ _ := hcast
    _ ≤ ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        ∑ i ∈ Finset.Ico 1 X, (X : ℝ) / (p : ℝ) ^ i := by
      gcongr with p hp i hi
      simpa only [Nat.cast_pow] using
        (Nat.cast_div_le (α := ℝ) (m := X) (n := p ^ i))
    _ ≤ ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
        (X : ℝ) * (2 / p) := by
      apply Finset.sum_le_sum
      intro p hp
      have h := sum_inv_prime_powers_le (X := X) (Finset.mem_filter.mp hp).2
      calc
        ∑ i ∈ Finset.Ico 1 X, (X : ℝ) / (p : ℝ) ^ i =
            (X : ℝ) * ∑ i ∈ Finset.Ico 1 X,
              (1 : ℝ) / (p : ℝ) ^ i := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ ≤ (X : ℝ) * (2 / p) := by gcongr
    _ = (X : ℝ) * 2 * Erdos697.PrimeHarmonic.sum X := by
      unfold Erdos697.PrimeHarmonic.sum
      have hset : (Finset.Icc 2 X).filter Nat.Prime = Nat.primesLE X := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hp2, hpX⟩, hp⟩
          exact ⟨hpX, hp⟩
        · rintro ⟨hpX, hp⟩
          exact ⟨⟨hp.two_le, hpX⟩, hp⟩
      rw [hset, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

/-! ## Mertens on powers of two -/

/-- A fixed nonnegative bounded-error constant in reciprocal-prime Mertens. -/
def mertensError : ℝ :=
  Classical.choose Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log

theorem mertensError_nonneg : 0 ≤ mertensError :=
  (Classical.choose_spec
    Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log).1

theorem abs_primeHarmonic_sub_log_log_le {X : ℕ} (hX : 2 ≤ X) :
    |Erdos697.PrimeHarmonic.sum X -
        Real.log (Real.log (X : ℝ))| ≤ mertensError :=
  (Classical.choose_spec
    Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log).2 X hX

theorem primeHarmonic_two_pow_le (k : ℕ) :
    Erdos697.PrimeHarmonic.sum (2 ^ (k + 1)) ≤
      Real.log (k + 1 : ℕ) + mertensError := by
  have hpow2 : 2 ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    have hkpow : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact (show 1 * 2 ≤ 2 ^ k * 2 from Nat.mul_le_mul_right 2 hkpow)
  have hM := abs_primeHarmonic_sub_log_log_le hpow2
  rw [abs_le] at hM
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    all_goals norm_num
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hinnerpos : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hpow2)
  have hinnerle :
      Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) ≤ (k + 1 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hk0
        norm_num
        exact hlog2le
      _ = ((k + 1 : ℕ) : ℝ) := by ring
  have hloglogle :
      Real.log (Real.log (((2 ^ (k + 1) : ℕ) : ℝ))) ≤
        Real.log (k + 1 : ℕ) :=
    Real.log_le_log hinnerpos hinnerle
  linarith

/-! ## Dyadic decomposition of the weighted Omega moment -/

/-- The summand in the second moment. -/
def omegaLogKernel (n : ℕ) : ℝ :=
  (Ω n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)))

/-- The weighted Omega moment below a half-open natural cutoff. -/
def omegaLogSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 2 N, omegaLogKernel n

/-- The `k`-th dyadic block, namely `2^k ≤ n < 2^(k+1)`. -/
def omegaLogBlock (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), omegaLogKernel n

theorem omegaLogKernel_nonneg' (n : ℕ) : 0 ≤ omegaLogKernel n :=
  omegaLogKernel_nonneg n

private theorem omegaLogKernel_le_on_block {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) :
    omegaLogKernel n ≤
      (Ω n : ℝ) *
        (1 / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2))) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpowR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (pow_pos (by norm_num : 0 < (2 : ℕ)) k)
      (Finset.mem_Ico.mp hn).1)
  have hcast : (((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ)) := by
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hlogpow :
      Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlogle : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← hlogpow]
    exact Real.log_le_log hpowR hcast
  have hdenpos :
      0 < (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by
    positivity
  have hdenle :
      (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) ≤
        (n : ℝ) * Real.log (n : ℝ) := by
    exact mul_le_mul hcast hlogle (by positivity) hnR.le
  unfold omegaLogKernel
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hdenpos hdenle) (by positivity)

/-- Explicit Mertens bound for one dyadic block of the weighted Omega
moment. -/
theorem omegaLogBlock_le (k : ℕ) (hk : 1 ≤ k) :
    omegaLogBlock k ≤
      (4 / Real.log 2) *
        ((Real.log (k + 1 : ℕ) + mertensError) / (k : ℝ)) := by
  let D : ℝ := (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2))
  let X : ℕ := 2 ^ (k + 1)
  have hD : 0 ≤ 1 / D := by
    dsimp [D]
    positivity
  have hsubset : Finset.Ico (2 ^ k) X ⊆ Finset.Icc 1 X := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (by
          intro hn0
          subst n
          have : 0 < 2 ^ k := pow_pos (by norm_num) k
          omega), hn'.2.le⟩
  have hsumOmega :
      (∑ n ∈ Finset.Ico (2 ^ k) X, Ω n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, (Ω n : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun n hn hnot ↦ by positivity)
  have hfirst := sum_cardFactors_le_primeHarmonic X
  have hM := primeHarmonic_two_pow_le k
  have hMnonneg : 0 ≤ Erdos697.PrimeHarmonic.sum X := by
    unfold Erdos697.PrimeHarmonic.sum
    positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  calc
    omegaLogBlock k ≤
        ∑ n ∈ Finset.Ico (2 ^ k) X, (Ω n : ℝ) * (1 / D) := by
      unfold omegaLogBlock
      apply Finset.sum_le_sum
      intro n hn
      exact omegaLogKernel_le_on_block hk (by simpa [X] using hn)
    _ = (∑ n ∈ Finset.Ico (2 ^ k) X, (Ω n : ℝ)) * (1 / D) := by
      rw [Finset.sum_mul]
    _ ≤ (∑ n ∈ Finset.Icc 1 X, (Ω n : ℝ)) * (1 / D) := by
      exact mul_le_mul_of_nonneg_right hsumOmega hD
    _ ≤ ((X : ℝ) * 2 * Erdos697.PrimeHarmonic.sum X) * (1 / D) := by
      exact mul_le_mul_of_nonneg_right hfirst hD
    _ = (4 / Real.log 2) *
          (Erdos697.PrimeHarmonic.sum X / (k : ℝ)) := by
      dsimp [X, D]
      push_cast
      rw [pow_succ]
      field_simp
      ring
    _ ≤ (4 / Real.log 2) *
          ((Real.log (k + 1 : ℕ) + mertensError) / (k : ℝ)) := by
      have hconst : 0 ≤ 4 / Real.log (2 : ℝ) := by positivity
      gcongr

/-- Dyadic blocks partition the natural interval from `2` to
`2^(K+1)`. -/
theorem omegaLogSum_two_pow_eq_sum_blocks (K : ℕ) :
    omegaLogSum (2 ^ (K + 1)) =
      ∑ k ∈ Finset.Ico 1 (K + 1), omegaLogBlock k := by
  induction K with
  | zero => simp [omegaLogSum, omegaLogBlock]
  | succ K ih =>
      change
        (∑ n ∈ Finset.Ico 2 (2 ^ (K + 2)), omegaLogKernel n) =
          ∑ k ∈ Finset.Ico 1 (K + 2), omegaLogBlock k
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 1)]
      rw [← ih]
      unfold omegaLogSum omegaLogBlock
      rw [Finset.sum_Ico_consecutive]
      · simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ))
          (show 1 ≤ K + 1 by omega)
      · exact Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) (by omega)

/-- The explicit constant in the dyadic weighted-Omega bound. -/
def omegaMomentConstant : ℝ :=
  (4 / Real.log 2) * (1 + mertensError)

theorem omegaMomentConstant_nonneg : 0 ≤ omegaMomentConstant := by
  unfold omegaMomentConstant
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact mul_nonneg (div_nonneg (by norm_num) hlog2.le)
    (by linarith [mertensError_nonneg])

private theorem sum_Ico_one_div_eq_harmonic (K : ℕ) :
    (∑ k ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / k) =
      (harmonic K : ℝ) := by
  have hset : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by
    ext k
    simp
  rw [hset, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

private theorem harmonic_cast_le_one_add_log_succ (K : ℕ) :
    (harmonic K : ℝ) ≤ 1 + Real.log (K + 1 : ℕ) := by
  by_cases hK : K = 0
  · simp [hK]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hle : (K : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast Nat.le_succ K
  calc
    (harmonic K : ℝ) ≤ 1 + Real.log (K : ℝ) := harmonic_le_one_add_log K
    _ ≤ 1 + Real.log (K + 1 : ℕ) := by
      gcongr

/-- The weighted Omega moment has squared-double-logarithmic growth along
powers of two.  This nonnegative dyadic form is the one used in the
second-moment argument; arbitrary cutoffs are dominated by the next power of
two. -/
theorem omegaLogSum_two_pow_le (K : ℕ) :
    omegaLogSum (2 ^ (K + 1)) ≤
      omegaMomentConstant * (1 + Real.log (K + 1 : ℕ)) ^ 2 := by
  rw [omegaLogSum_two_pow_eq_sum_blocks]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ 4 / Real.log (2 : ℝ) := by positivity
  have hB : 0 ≤ 1 + mertensError := by
    linarith [mertensError_nonneg]
  have hpoint : ∀ k ∈ Finset.Ico 1 (K + 1),
      (4 / Real.log 2) *
          ((Real.log (k + 1 : ℕ) + mertensError) / (k : ℝ)) ≤
        (4 / Real.log 2) *
          ((1 + mertensError) * (1 + Real.log (K + 1 : ℕ)) *
            (1 / (k : ℝ))) := by
    intro k hk
    have hkData := Finset.mem_Ico.mp hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hkData.1
    have hKpos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hlogk : 0 ≤ Real.log (k + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
    have hlogK : 0 ≤ Real.log (K + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
    have hkK : (k + 1 : ℕ) ≤ K + 1 := by omega
    have hlogle : Real.log (k + 1 : ℕ) ≤ Real.log (K + 1 : ℕ) :=
      Real.log_le_log hk1pos (by exact_mod_cast hkK)
    have hnum :
        Real.log (k + 1 : ℕ) + mertensError ≤
          (1 + mertensError) * (1 + Real.log (K + 1 : ℕ)) := by
      nlinarith [mertensError_nonneg]
    apply mul_le_mul_of_nonneg_left _ hA
    calc
      (Real.log (k + 1 : ℕ) + mertensError) / (k : ℝ) ≤
          ((1 + mertensError) * (1 + Real.log (K + 1 : ℕ))) /
            (k : ℝ) := div_le_div_of_nonneg_right hnum hkpos.le
      _ = (1 + mertensError) * (1 + Real.log (K + 1 : ℕ)) *
            (1 / (k : ℝ)) := by ring
  calc
    (∑ k ∈ Finset.Ico 1 (K + 1), omegaLogBlock k) ≤
        ∑ k ∈ Finset.Ico 1 (K + 1),
          (4 / Real.log 2) *
            ((Real.log (k + 1 : ℕ) + mertensError) / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact omegaLogBlock_le k (Finset.mem_Ico.mp hk).1
    _ ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
        (4 / Real.log 2) *
          ((1 + mertensError) * (1 + Real.log (K + 1 : ℕ)) *
            (1 / (k : ℝ))) := Finset.sum_le_sum hpoint
    _ = omegaMomentConstant * (1 + Real.log (K + 1 : ℕ)) *
          (∑ k ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / k) := by
      unfold omegaMomentConstant
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = omegaMomentConstant * (1 + Real.log (K + 1 : ℕ)) *
          (harmonic K : ℝ) := by rw [sum_Ico_one_div_eq_harmonic]
    _ ≤ omegaMomentConstant * (1 + Real.log (K + 1 : ℕ)) *
          (1 + Real.log (K + 1 : ℕ)) := by
      apply mul_le_mul_of_nonneg_left (harmonic_cast_le_one_add_log_succ K)
      exact mul_nonneg omegaMomentConstant_nonneg
        (add_nonneg zero_le_one
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))))
    _ = omegaMomentConstant * (1 + Real.log (K + 1 : ℕ)) ^ 2 := by ring

/-- Every natural cutoff is dominated by the dyadic cutoff immediately above
it.  Together with `omegaLogSum_two_pow_le`, this is the arbitrary-cutoff
interface used by applications. -/
theorem omegaLogSum_le_next_two_pow (N : ℕ) :
    omegaLogSum N ≤ omegaLogSum (2 ^ (Nat.log 2 N + 1)) := by
  unfold omegaLogSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hnData := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr
      ⟨hnData.1, hnData.2.trans (Nat.lt_pow_succ_log_self (by norm_num) N)⟩
  · intro n hn hnot
    exact omegaLogKernel_nonneg' n

/-- An explicit arbitrary-cutoff consequence, retaining the harmless natural
dyadic logarithm. -/
theorem omegaLogSum_le (N : ℕ) :
    omegaLogSum N ≤
      omegaMomentConstant *
        (1 + Real.log (Nat.log 2 N + 1 : ℕ)) ^ 2 := by
  exact (omegaLogSum_le_next_two_pow N).trans
    (omegaLogSum_two_pow_le (Nat.log 2 N))

private theorem binaryLogScale_cast_le_three_mul_log {N : ℕ} (hN : 4 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hpowNat : 2 ^ Nat.log 2 N ≤ N :=
    Nat.pow_log_le_self 2 (by omega)
  have hpowPos : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ) := by positivity
  have hlogPow :
      Real.log (((2 ^ Nat.log 2 N : ℕ) : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hpowPos (by exact_mod_cast hpowNat)
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogPart : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow] at hlogPow
    have hnonneg : (0 : ℝ) ≤ Nat.log 2 N := by positivity
    have hhalf : ((Nat.log 2 N : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) := by
      calc
        ((Nat.log 2 N : ℕ) : ℝ) / 2 =
            ((Nat.log 2 N : ℕ) : ℝ) * (1 / 2 : ℝ) := by ring
        _ ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlogTwo hnonneg
        _ ≤ Real.log (N : ℝ) := by simpa using hlogPow
    linarith
  have hlogTwoStrict : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogNOne : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4N : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog4N := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4N
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at hlog4N
    linarith
  push_cast
  linarith

/-- The standard eventually-`O((log log N)^2)` formulation of the weighted
Omega estimate. -/
theorem exists_omegaLogSum_le_log_log_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      omegaLogSum N ≤ C * (Real.log (Real.log (N : ℝ))) ^ 2 := by
  have hLL : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ N : ℕ in atTop,
      1 + Real.log (3 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    hLL.eventually (eventually_ge_atTop (1 + Real.log (3 : ℝ)))
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨4 * omegaMomentConstant,
    mul_nonneg (by norm_num) omegaMomentConstant_nonneg,
    max 4 N₁, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left 4 N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right 4 N₁).trans hN
  let L : ℝ := Real.log (Real.log (N : ℝ))
  have hL : 1 + Real.log (3 : ℝ) ≤ L := hN₁ N hNN₁
  have hlogNpos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 4) hN4)
  have hscalePos : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  have hscale := binaryLogScale_cast_le_three_mul_log hN4
  have hthreeLogPos : 0 < 3 * Real.log (N : ℝ) := by positivity
  have hlogScale :
      Real.log (Nat.log 2 N + 1 : ℕ) ≤
        Real.log (3 * Real.log (N : ℝ)) :=
    Real.log_le_log hscalePos hscale
  have hsplit :
      Real.log (3 * Real.log (N : ℝ)) = Real.log 3 + L := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hlogNpos.ne']
  have hlinear :
      1 + Real.log (Nat.log 2 N + 1 : ℕ) ≤ 2 * L := by
    rw [hsplit] at hlogScale
    linarith
  have hLnonneg : 0 ≤ L := by
    have hlog3nonneg : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have hscaleLogNonneg :
      0 ≤ 1 + Real.log (Nat.log 2 N + 1 : ℕ) := by
    have : 0 ≤ Real.log (Nat.log 2 N + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N + 1))
    linarith
  calc
    omegaLogSum N ≤
        omegaMomentConstant *
          (1 + Real.log (Nat.log 2 N + 1 : ℕ)) ^ 2 := omegaLogSum_le N
    _ ≤ omegaMomentConstant * (2 * L) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ omegaMomentConstant_nonneg
      nlinarith
    _ = (4 * omegaMomentConstant) *
          (Real.log (Real.log (N : ℝ))) ^ 2 := by
      dsimp [L]
      ring

end

end OmegaBound

end

/-! ### Upstream module `ErdosProblems/Erdos1217/Reindex.lean` -/

/-!
# Erdős Problem 1217: deterministic reindexing

This file contains the order-theoretic bookkeeping used after a sample path
has been selected.  An infinite set of hitting times is enumerated by
`Nat.nth`; passing to these times preserves both strict increase and a
step-by-step divisibility relation.  Finally, a strictly increasing sequence
of values in the range of another strictly increasing sequence has a unique
strictly increasing sequence of preimage indices.
-/

/-! ## Enumerating the visits to a set -/

/-- The index of the `i`th visit of `c` to `A`. -/
noncomputable def hitIndex (A : Set ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.nth (fun k ↦ c k ∈ A) i

/-- The set of hitting times of `A` by `c`. -/
def hitTimes (A : Set ℕ) (c : ℕ → ℕ) : Set ℕ :=
  {k | c k ∈ A}

lemma hitIndex_strictMono {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) :
    StrictMono (hitIndex A c) := by
  exact Nat.nth_strictMono hinf

lemma hitIndex_mem {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) (i : ℕ) :
    c (hitIndex A c i) ∈ A := by
  exact Nat.nth_mem_of_infinite hinf i

lemma range_hitIndex {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) :
    Set.range (hitIndex A c) = hitTimes A c := by
  exact Nat.range_nth_of_infinite hinf

/-- Infinitely many distinct visited values in `A` imply infinitely many
hitting times.  This is the form naturally produced by the counting
argument. -/
lemma hitTimes_infinite_of_range_inter {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (Set.range c ∩ A).Infinite) :
    (hitTimes A c).Infinite := by
  intro hfin
  apply hinf
  apply (hfin.image c).subset
  rintro y ⟨⟨i, rfl⟩, hi⟩
  exact ⟨i, hi, rfl⟩

/-- The values selected at the hitting times are exactly the visited values
which belong to `A`. -/
lemma range_hitSubsequence {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) :
    Set.range (fun i ↦ c (hitIndex A c i)) = Set.range c ∩ A := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨hitIndex A c i, rfl⟩, hitIndex_mem hinf i⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have hi' : i ∈ Set.range (hitIndex A c) := by
      rw [range_hitIndex hinf]
      exact hi
    rcases hi' with ⟨j, rfl⟩
    exact ⟨j, rfl⟩

/-- A divisibility relation between consecutive terms propagates to every
ordered pair of indices. -/
lemma dvd_of_step_dvd {c : ℕ → ℕ} (hstep : ∀ i, c i ∣ c (i + 1))
    {i j : ℕ} (hij : i ≤ j) : c i ∣ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hij ih => exact ih.trans (hstep j)

/-- Passing to the successive hitting times preserves stepwise divisibility. -/
lemma hitSubsequence_step_dvd {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) (hstep : ∀ i, c i ∣ c (i + 1)) (i : ℕ) :
    c (hitIndex A c i) ∣ c (hitIndex A c (i + 1)) := by
  apply dvd_of_step_dvd hstep
  exact (hitIndex_strictMono hinf).monotone (Nat.le_succ i)

/-- Passing to the successive hitting times preserves strict increase. -/
lemma hitSubsequence_strictMono {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) (hc : StrictMono c) :
    StrictMono (fun i ↦ c (hitIndex A c i)) :=
  hc.comp (hitIndex_strictMono hinf)

/-- The selected values are precisely the values of `c` at hitting times.
In particular, they all lie in `A`. -/
lemma hitSubsequence_mem {A : Set ℕ} {c : ℕ → ℕ}
    (hinf : (hitTimes A c).Infinite) (i : ℕ) :
    c (hitIndex A c i) ∈ A :=
  hitIndex_mem hinf i

/-! ## Recovering indices in an ambient increasing sequence -/

/-- The unique index in `a` at which the value `d i` occurs. -/
noncomputable def rangeIndex (a d : ℕ → ℕ)
    (hd : ∀ i, d i ∈ Set.range a) (i : ℕ) : ℕ :=
  Classical.choose (hd i)

lemma rangeIndex_spec (a d : ℕ → ℕ) (hd : ∀ i, d i ∈ Set.range a) (i : ℕ) :
    a (rangeIndex a d hd i) = d i :=
  Classical.choose_spec (hd i)

/-- If both the ambient sequence and the selected values are strictly
increasing, their preimage indices are strictly increasing. -/
lemma rangeIndex_strictMono {a d : ℕ → ℕ} (ha : StrictMono a)
    (hd : ∀ i, d i ∈ Set.range a) (hdmono : StrictMono d) :
    StrictMono (rangeIndex a d hd) := by
  intro i j hij
  apply (ha.lt_iff_lt).mp
  rw [rangeIndex_spec a d hd i, rangeIndex_spec a d hd j]
  exact hdmono hij

/-- A bundled existence form convenient for the final theorem. -/
theorem exists_strictMono_indices {a d : ℕ → ℕ} (ha : StrictMono a)
    (hd : ∀ i, d i ∈ Set.range a) (hdmono : StrictMono d) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, a (n i) = d i := by
  refine ⟨rangeIndex a d hd, rangeIndex_strictMono ha hd hdmono, ?_⟩
  exact rangeIndex_spec a d hd

/-! ### Upstream module `ErdosProblems/Erdos1217/Resolution.lean` -/

section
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
# Resolution of Erdős Problem 1217

This file assembles the analytic invariant weight, its upward Markov chain,
the first- and second-moment estimates, reverse Fatou, and the deterministic
enumeration of visits.  The resulting theorem is the stronger set-valued
form: positive weighted logarithmic rate alone produces a divisibility chain
with at least the same rate.
-/

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped BigOperators _root_.ENNReal ArithmeticFunction.Omega

noncomputable section

section

attribute [local instance] Classical.propDecidable

/-! ## The analytic weight as upward-chain data -/

/-- The ABLLPSTT invariant weight, bundled with its row-normalization identity. -/
noncomputable def nuLambdaData : UpwardChain.Data where
  nu := nuLambda
  nu_one := nuLambda_one
  nu_pos := nuLambda_pos
  incoming := by
    intro n hn
    simpa only [incomingWeight, Nat.cast_mul] using
      (hasSum_incomingWeight_subtype hn)

private noncomputable def nuLambdaMassNat (A : Set ℕ) (X : ℕ) : ℝ :=
  ∑ n ∈ (positiveBelowNat X).filter (fun n ↦ n ∈ A), nuLambda n

private noncomputable def nuLambdaMeanTerm (A : Set ℕ) (X : ℕ) : ENNReal :=
  ENNReal.ofReal
    (nuLambdaMassNat A X / Real.log (Real.log (X : ℝ)))

private noncomputable def discrepancyTotal : ℝ :=
  ∑' n : ℕ,
    if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0

private lemma discrepancyTotal_nonneg : 0 ≤ discrepancyTotal := by
  exact tsum_nonneg fun n ↦ by
    split_ifs with hn
    · exact (nuLambda_error_bound hn).1
    · exact le_rfl

private lemma nuLambdaMassNat_nonneg (A : Set ℕ) (X : ℕ) :
    0 ≤ nuLambdaMassNat A X := by
  exact Finset.sum_nonneg fun n _ ↦ (nuLambda_nonneg n)

private lemma weightedMassNat_le_nuLambdaMassNat_add (A : Set ℕ) (X : ℕ) :
    weightedMassNat A X ≤ nuLambdaMassNat A X + discrepancyTotal := by
  let S := (positiveBelowNat X).filter (fun n ↦ n ∈ A)
  have hpoint (n : ℕ) (hn : n ∈ S) :
      doublyHarmonicWeight n ≤ nuLambda n +
        (if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0) := by
    have hnpos : 1 ≤ n := (mem_positiveBelowNat_iff.mp
      (Finset.mem_filter.mp hn).1).1
    rcases hnpos.eq_or_lt with rfl | hnlt
    · simp [nuLambda_one]
    · simp only [if_pos (by omega : 2 ≤ n)]
      linarith
  calc
    weightedMassNat A X = ∑ n ∈ S, doublyHarmonicWeight n := rfl
    _ ≤ ∑ n ∈ S, (nuLambda n +
        (if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0)) :=
      Finset.sum_le_sum hpoint
    _ = nuLambdaMassNat A X +
        ∑ n ∈ S, (if 2 ≤ n then doublyHarmonicWeight n - nuLambda n else 0) := by
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ nuLambdaMassNat A X + discrepancyTotal := by
      simpa only [discrepancyTotal, add_comm] using
        add_le_add_right (finite_sum_nuLambda_discrepancy_le_tsum S)
          (nuLambdaMassNat A X)

private lemma weightedTermNat_le_nuLambdaMeanTerm_add (A : Set ℕ) {X : ℕ}
    (hX : 0 < Real.log (Real.log (X : ℝ))) :
    weightedTermNat A X ≤ nuLambdaMeanTerm A X +
      ENNReal.ofReal (discrepancyTotal / Real.log (Real.log (X : ℝ))) := by
  have hquot := div_le_div_of_nonneg_right
    (weightedMassNat_le_nuLambdaMassNat_add A X) hX.le
  rw [weightedTermNat, nuLambdaMeanTerm]
  refine (ENNReal.ofReal_le_ofReal hquot).trans_eq ?_
  rw [add_div]
  exact ENNReal.ofReal_add
    (div_nonneg (nuLambdaMassNat_nonneg A X) hX.le)
    (div_nonneg discrepancyTotal_nonneg hX.le)

private lemma tendsto_discrepancyTerm_zero :
    Tendsto (fun X : ℕ ↦ ENNReal.ofReal
      (discrepancyTotal / Real.log (Real.log (X : ℝ)))) atTop (nhds 0) := by
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (tendsto_log_log_natCast_atTop.const_div_atTop discrepancyTotal)

private theorem weightedRateNat_le_limsup_nuLambdaMeanTerm (A : Set ℕ) :
    weightedRateNat A ≤ limsup (nuLambdaMeanTerm A) atTop := by
  let e : ℕ → ENNReal := fun X ↦ ENNReal.ofReal
    (discrepancyTotal / Real.log (Real.log (X : ℝ)))
  have hle : ∀ᶠ X : ℕ in atTop,
      weightedTermNat A X ≤ nuLambdaMeanTerm A X + e X := by
    filter_upwards [eventually_log_log_natCast_pos] with X hX
    exact weightedTermNat_le_nuLambdaMeanTerm_add A hX
  calc
    weightedRateNat A = limsup (weightedTermNat A) atTop := rfl
    _ ≤ limsup (fun X ↦ nuLambdaMeanTerm A X + e X) atTop :=
      limsup_le_limsup hle
    _ = limsup (nuLambdaMeanTerm A) atTop := by
      have he : Tendsto e atTop (nhds 0) := by
        simpa only [e] using tendsto_discrepancyTerm_zero
      exact ENNReal.limsup_add_of_right_tendsto_zero he _

private lemma lintegral_visitedTermNat_eq_nuLambdaMeanTerm
    {μ : Measure (ℕ → ℕ)} (A : Set ℕ) {X : ℕ}
    (hX : 0 < Real.log (Real.log (X : ℝ)))
    (hhit : ∀ n, μ (hitEvent n) = ENNReal.ofReal (nuLambda n)) :
    (∫⁻ ω, visitedTermNat A X ω ∂μ) = nuLambdaMeanTerm A X := by
  rw [lintegral_visitedTermNat A hX _ hhit]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [← ENNReal.ofReal_div_of_pos hX]
    rfl
  · intro n hn
    exact nuLambda_nonneg n

private theorem weightedRateNat_le_limsup_lintegral_visitedTermNat
    {μ : Measure (ℕ → ℕ)} (A : Set ℕ)
    (hhit : ∀ n, μ (hitEvent n) = ENNReal.ofReal (nuLambda n)) :
    weightedRateNat A ≤
      limsup (fun X ↦ ∫⁻ ω, visitedTermNat A X ω ∂μ) atTop := by
  refine (weightedRateNat_le_limsup_nuLambdaMeanTerm A).trans_eq ?_
  apply limsup_congr
  filter_upwards [eventually_log_log_natCast_pos] with X hX
  exact (lintegral_visitedTermNat_eq_nuLambdaMeanTerm A hX hhit).symm

/-! ## A uniform normalized second moment -/

private lemma omegaHitMoment_nuLambda_le (A : Set ℕ) (X : ℕ) :
    omegaHitMoment A X (fun n ↦ ENNReal.ofReal (nuLambda n)) ≤
      1 + 3 * ENNReal.ofReal (OmegaBound.omegaLogSum X) := by
  let S := (positiveBelowNat X).filter (fun n ↦ n ∈ A)
  have hpoint (n : ℕ) (hn : n ∈ S) :
      ((2 * Ω n + 1 : ℕ) : ENNReal) * ENNReal.ofReal (nuLambda n) ≤
        (if n = 1 then 1 else
          3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n)) := by
    have hnpos : 1 ≤ n :=
      (mem_positiveBelowNat_iff.mp (Finset.mem_filter.mp hn).1).1
    by_cases hn1 : n = 1
    · subst n
      simp [nuLambda_one]
    · have hn2 : 2 ≤ n := by omega
      rw [if_neg hn1]
      have hOmega : 1 ≤ Ω n :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
      have hnu : ENNReal.ofReal (nuLambda n) ≤
          ENNReal.ofReal (doublyHarmonicWeight n) :=
        ENNReal.ofReal_le_ofReal (nuLambda_le_doublyHarmonicWeight hn2)
      calc
        ((2 * Ω n + 1 : ℕ) : ENNReal) * ENNReal.ofReal (nuLambda n) ≤
            ((3 * Ω n : ℕ) : ENNReal) *
              ENNReal.ofReal (doublyHarmonicWeight n) := by
          exact mul_le_mul
            (by exact_mod_cast (show 2 * Ω n + 1 ≤ 3 * Ω n by omega))
            hnu bot_le bot_le
        _ = 3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n) := by
          rw [OmegaBound.omegaLogKernel,
            doublyHarmonicWeight_of_two_le hn2]
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Ω n : ℝ))]
          norm_num
          ring
  calc
    omegaHitMoment A X (fun n ↦ ENNReal.ofReal (nuLambda n)) =
        ∑ n ∈ S, ((2 * Ω n + 1 : ℕ) : ENNReal) *
          ENNReal.ofReal (nuLambda n) := rfl
    _ ≤ ∑ n ∈ S, (if n = 1 then 1 else
          3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n)) :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ n ∈ positiveBelowNat X, (if n = 1 then 1 else
          3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro n hn hnot
        split_ifs <;> positivity
    _ ≤ 1 + 3 * ENNReal.ofReal (OmegaBound.omegaLogSum X) := by
      rw [positiveBelowNat]
      by_cases hX : X ≤ 1
      · have : X = 0 ∨ X = 1 := by omega
        rcases this with rfl | rfl <;> simp [OmegaBound.omegaLogSum]
      · apply le_of_eq
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < X)]
        simp only [if_pos]
        rw [show (∑ n ∈ Finset.Ico 2 X,
            (if n = 1 then 1 else
              3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n))) =
              ∑ n ∈ Finset.Ico 2 X,
                3 * ENNReal.ofReal (OmegaBound.omegaLogKernel n) by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [Finset.mem_Ico] at hn
          simp [show n ≠ 1 by omega]]
        rw [← Finset.mul_sum]
        congr 1
        rw [OmegaBound.omegaLogSum,
          ENNReal.ofReal_sum_of_nonneg (fun n _ ↦
            OmegaBound.omegaLogKernel_nonneg' n)]

private lemma exists_eventual_secondMoment_bound
    {μ : Measure (ℕ → ℕ)} (A : Set ℕ)
    (hhit : ∀ n, μ (hitEvent n) = ENNReal.ofReal (nuLambda n))
    (hpath : ∀ᵐ ω ∂μ, IsStrictDivisibilityPath ω) :
    ∃ N₀ : ℕ, ∃ M : ENNReal, M ≠ ∞ ∧ ∀ X, N₀ ≤ X →
      ∫⁻ ω, (visitedTermNat A X ω) ^ 2 ∂μ ≤ M := by
  obtain ⟨C, hC, N₂, hOmega⟩ :=
    OmegaBound.exists_omegaLogSum_le_log_log_sq
  have hLL : Tendsto (fun X : ℕ ↦ Real.log (Real.log (X : ℝ))) atTop atTop :=
    tendsto_log_log_natCast_atTop
  have hev : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (Real.log (X : ℝ)) :=
    hLL.eventually (eventually_ge_atTop 1)
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let M : ENNReal := 1 + 3 * ENNReal.ofReal C
  refine ⟨max N₁ N₂, M, ?_, ?_⟩
  · dsimp [M]
    finiteness
  · intro X hX
    have hXN₁ : N₁ ≤ X := (le_max_left N₁ N₂).trans hX
    have hXN₂ : N₂ ≤ X := (le_max_right N₁ N₂).trans hX
    let L : ℝ := Real.log (Real.log (X : ℝ))
    have hL : 1 ≤ L := hN₁ X hXN₁
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    let l : ENNReal := ENNReal.ofReal L
    have hl1 : 1 ≤ l := by simpa [l, ENNReal.one_le_ofReal] using hL
    have hl0 : l ≠ 0 := ne_of_gt (zero_lt_one.trans_le hl1)
    have hltop : l ≠ ∞ := by simp [l]
    have hOmegaReal : OmegaBound.omegaLogSum X ≤ C * L ^ 2 := by
      simpa only [L] using hOmega X hXN₂
    have hOmegaENN : ENNReal.ofReal (OmegaBound.omegaLogSum X) ≤
        ENNReal.ofReal C * l ^ 2 := by
      refine (ENNReal.ofReal_le_ofReal hOmegaReal).trans_eq ?_
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hLpos.le]
    have hnum : 1 + 3 * ENNReal.ofReal (OmegaBound.omegaLogSum X) ≤
        M * l ^ 2 := by
      calc
        _ ≤ 1 + 3 * (ENNReal.ofReal C * l ^ 2) := by gcongr
        _ ≤ l ^ 2 + 3 * (ENNReal.ofReal C * l ^ 2) := by
          gcongr
          exact one_le_pow₀ hl1
        _ = M * l ^ 2 := by
          dsimp [M]
          ring
    calc
      (∫⁻ ω, (visitedTermNat A X ω) ^ 2 ∂μ) ≤
          omegaHitMoment A X (fun n ↦ ENNReal.ofReal (nuLambda n)) /
            (ENNReal.ofReal L) ^ 2 :=
        lintegral_visitedTermNat_sq_le A hLpos _ hhit hpath
      _ ≤ (1 + 3 * ENNReal.ofReal (OmegaBound.omegaLogSum X)) / l ^ 2 := by
        simpa only [l] using
          ENNReal.div_le_div_right (omegaHitMoment_nuLambda_le A X) _
      _ ≤ (M * l ^ 2) / l ^ 2 := ENNReal.div_le_div_right hnum _
      _ = M := by
        rw [ENNReal.mul_div_cancel_right]
        · exact pow_ne_zero _ hl0
        · exact ENNReal.pow_ne_top hltop

/-! ## Deterministic passage from a selected path to its chain -/

lemma visitedBelow_eq_filter_range_inter (A : Set ℕ) (X : ℕ) (ω : ℕ → ℕ) :
    visitedBelow A X ω =
      (positiveBelowNat X).filter (fun n ↦ n ∈ Set.range ω ∩ A) := by
  ext n
  simp only [mem_visitedBelow_iff, Finset.mem_filter, mem_positiveBelowNat_iff,
    Set.mem_inter_iff, Set.mem_range, hitEvent, Set.mem_ofPred_eq]
  aesop

lemma visitedCount_eq_chainCountNat_of_range
    {A : Set ℕ} {X : ℕ} {ω d : ℕ → ℕ}
    (hrange : Set.range d = Set.range ω ∩ A) :
    visitedCount A X ω = chainCountNat d X := by
  rw [visitedCount, visitedBelow_eq_filter_range_inter, chainCountNat]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  rw [hrange]

lemma visitedTermNat_eq_chainTermNat_of_range
    {A : Set ℕ} {X : ℕ} {ω d : ℕ → ℕ}
    (hrange : Set.range d = Set.range ω ∩ A) :
    visitedTermNat A X ω = chainTermNat d X := by
  rw [visitedTermNat, chainTermNat, visitedCount_eq_chainCountNat_of_range hrange]

lemma limsup_visitedTermNat_eq_chainRateNat_of_range
    {A : Set ℕ} {ω d : ℕ → ℕ}
    (hrange : Set.range d = Set.range ω ∩ A) :
    limsup (fun X ↦ visitedTermNat A X ω) atTop = chainRateNat d := by
  unfold chainRateNat
  congr 1
  funext X
  exact visitedTermNat_eq_chainTermNat_of_range hrange

lemma UpwardChain.Data.IsGoodPath.isStrictDivisibilityPath
    {ω : ℕ → ℕ} (hω : UpwardChain.Data.IsGoodPath ω) :
    IsStrictDivisibilityPath ω := by
  have hpos : ∀ k, 0 < ω k := by
    intro k
    induction k with
    | zero => rw [hω.1]; exact Nat.zero_lt_one
    | succ k ih => exact ih.trans (hω.2 k).1
  exact ⟨hpos, fun k ↦ ⟨(hω.2 k).2, (hω.2 k).1⟩⟩

lemma UpwardChain.Data.pathMeasure_ae_strictDivisibilityPath
    (D : UpwardChain.Data) :
    ∀ᵐ ω ∂D.pathMeasure, IsStrictDivisibilityPath ω :=
  D.pathMeasure_ae_good.mono fun _ hω ↦ hω.isStrictDivisibilityPath

private lemma nuLambdaData_pathMeasure_hit (n : ℕ) :
    nuLambdaData.pathMeasure (hitEvent n) = ENNReal.ofReal (nuLambda n) := by
  rcases n with _ | n
  · change nuLambdaData.pathMeasure (UpwardChain.Data.hitEvent 0) =
      ENNReal.ofReal (nuLambda 0)
    rw [nuLambdaData.pathMeasure_hitEvent, nuLambdaData.hitMass_zero]
    simp
  · change nuLambdaData.pathMeasure (UpwardChain.Data.hitEvent (n + 1)) =
      ENNReal.ofReal (nuLambda (n + 1))
    simpa only [nuLambdaData] using
      (nuLambdaData.pathMeasure_hitEvent_eq_ofReal_nu
        (show 1 ≤ n + 1 by omega))

/-! ## The strong set-valued resolution -/

/-- Positive doubly-harmonic upper rate produces an increasing divisibility
chain in the set with at least the same rate.  This is the strengthened form
of the affirmative resolution of Erdős Problem 1217. -/
theorem exists_divisibility_chain_of_weightedRate_pos
    {A : Set ℕ} (hA : 0 < weightedRate A) :
    ∃ d : ℕ → ℕ, StrictMono d ∧
      (∀ i, d i ∈ A) ∧
      (∀ i, d i ∣ d (i + 1)) ∧
      weightedRate A ≤ chainRate d := by
  let D : UpwardChain.Data := nuLambdaData
  have hhit : ∀ n, D.pathMeasure (hitEvent n) =
      ENNReal.ofReal (nuLambda n) := by
    intro n
    simpa only [D] using nuLambdaData_pathMeasure_hit n
  have hpath : ∀ᵐ ω ∂D.pathMeasure, IsStrictDivisibilityPath ω :=
    D.pathMeasure_ae_strictDivisibilityPath
  obtain ⟨N₀, M, hM, hsecond⟩ :=
    exists_eventual_secondMoment_bound A hhit hpath
  have hmean : weightedRateNat A ≤
      limsup (fun X ↦ ∫⁻ ω, visitedTermNat A X ω ∂D.pathMeasure) atTop :=
    weightedRateNat_le_limsup_lintegral_visitedTermNat A hhit
  have hposNat : 0 < weightedRateNat A := by
    rwa [weightedRate_eq_weightedRateNat A] at hA
  let Nbad : Set (ℕ → ℕ) := {ω | ¬ IsStrictDivisibilityPath ω}
  have hNbad : D.pathMeasure Nbad = 0 := by
    have hgood : {ω | IsStrictDivisibilityPath ω} ∈ ae D.pathMeasure := hpath
    rw [mem_ae_iff] at hgood
    simpa only [Nbad, Set.compl_ofPred, not_not] using hgood
  obtain ⟨ω, hωbad, hωrate, hωinf⟩ :=
    exists_infinite_path_with_limsup_visitedTermNat_ge_of_eventually_secondMoment
      A N₀ hM hsecond hmean hposNat hNbad
  have hω : IsStrictDivisibilityPath ω := by
    simpa only [Nbad, Set.mem_ofPred_eq, not_not] using hωbad
  have hinf : (hitTimes A ω).Infinite :=
    hitTimes_infinite_of_range_inter hωinf
  let d : ℕ → ℕ := fun i ↦ ω (hitIndex A ω i)
  have hrange : Set.range d = Set.range ω ∩ A := by
    simpa only [d] using range_hitSubsequence hinf
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · exact hitSubsequence_strictMono hinf hω.strictMono
  · intro i
    exact hitSubsequence_mem hinf i
  · intro i
    exact hitSubsequence_step_dvd hinf (fun j ↦ (hω.2 j).1) i
  · calc
      weightedRate A = weightedRateNat A := weightedRate_eq_weightedRateNat A
      _ ≤ limsup (fun X ↦ visitedTermNat A X ω) atTop := hωrate
      _ = chainRateNat d :=
        limsup_visitedTermNat_eq_chainRateNat_of_range hrange
      _ = chainRate d := (chainRate_eq_chainRateNat d).symm

end

end
end

/-! ### Upstream module `ErdosProblems/Erdos1217.lean` -/

/-!
# Erdős Problem 1217

Let `a : ℕ → ℕ` be a strictly increasing sequence of positive integers whose
range has positive lower logarithmic density.  We prove that `a` has a strictly
increasing subsequence of indices whose values form a divisibility chain and whose
normalized upper counting rate is at least the normalized doubly harmonic rate of
the original range.

In fact, the proof uses the stronger theorem of Alexeev, Barreto, Li, Lichtman,
Price, Shah, Tang, and Tao: positive doubly harmonic upper rate alone produces a
chain attaining that rate.  The lower logarithmic density assumption is used only
to establish positivity of the doubly harmonic rate.

Source: Theorem 1.6 of Alexeev--Barreto--Li--Lichtman--Price--Shah--Tang--Tao,
*Primitive sets and von Mangoldt chains: Erdős Problem #1196 and beyond* (2026).
The detailed mathematical proof and Leanization plan are in `tex/1217.tex`.
-/

/-- The strengthened sequence form of the resolution: positive doubly harmonic
upper rate suffices, without an assumption on lower logarithmic density. -/
theorem exists_divisibility_subsequence_of_weightedRate_pos
    {a : ℕ → ℕ} (ha : StrictMono a)
    (hweighted : 0 < weightedRate (Set.range a)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ i, a (n i) ∣ a (n (i + 1))) ∧
      weightedRate (Set.range a) ≤ chainRate (a ∘ n) := by
  obtain ⟨d, hdmono, hdmem, hddiv, hrate⟩ :=
    exists_divisibility_chain_of_weightedRate_pos (A := Set.range a) hweighted
  obtain ⟨n, hnmono, hnd⟩ := exists_strictMono_indices ha hdmem hdmono
  refine ⟨n, hnmono, ?_, ?_⟩
  · intro i
    rw [hnd i, hnd (i + 1)]
    exact hddiv i
  · have hcomp : a ∘ n = d := by
      funext i
      exact hnd i
    rw [hcomp]
    exact hrate

/-- The affirmative resolution of Erdős Problem 1217. -/
theorem erdos_1217 :
      ∀ (a : ℕ → ℕ), StrictMono a → (∀ i, 0 < a i) →
        0 < lowerLogDensity (Set.range a) →
        ∃ n : ℕ → ℕ, StrictMono n ∧
          (∀ i, a (n i) ∣ a (n (i + 1))) ∧
          weightedRate (Set.range a) ≤ chainRate (a ∘ n) := by
  refine Iff.mp ?_ trivial
  constructor
  · intro _ a ha _hapos hlog
    exact exists_divisibility_subsequence_of_weightedRate_pos ha
      (weightedRate_pos_of_lowerLogDensity_pos hlog)
  · intro _
    trivial

#print axioms erdos_1217
-- 'Erdos1217.erdos_1217' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1217
