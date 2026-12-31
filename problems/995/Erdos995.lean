import Mathlib

namespace Erdos995

/-
# Erdős Problem 995

Let $n_1<n_2<\cdots$ be a lacunary sequence of integers and $f\in L^2([0,1])$ with $\int_0^1 f = 0$.
Is it true that, for almost all $\alpha$,
\[\sum_{k\leq N}f(\{\alpha n_k\})=o(N\sqrt{\log\log N})?\]

The answer is **no**. `erdos_995` shows that for some lacunary sequence and some $f \in L^2([0,1])$
with mean zero, it is not the case that this holds for almost all $\alpha$.

Formalised by Sigurd Høystad in `saasom/Erdos995` (`Erdos/Problem995/Final.lean`); the 4 modules
forming its import closure are flattened here in dependency order, with the `module` and `public`
keywords removed. The final theorem `erdos_995` is upstream's `erdos995_disproof` with its statement
written out. No mathematical content is changed.

Declarations that `erdos_995` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos/Problem995/Defs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Statement and definitions adapted from google-deepmind/formal-conjectures.
Copyright 2025–2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Erdős Problem 995 — Core Definitions

At upstream revision `599cfdfc8758de33186b134b3da34563305b7e9c` of
`google-deepmind/formal-conjectures`, `partialSum` has the same defining expression.
We restate `IsLacunary` with explicit coercions and package the proposition of
`Erdos995.erdos_995` as the local definition `Erdos995Statement`.
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Asymptotics _root_.Set

/-- A sequence `n : ℕ → ℕ` is lacunary (Hadamard lacunary) if there exists `c > 1`
such that `c * n k < n (k + 1)` eventually. Matches `FormalConjectures`'s `IsLacunary`. -/
def IsLacunary (n : ℕ → ℕ) : Prop :=
  ∃ c > (1 : ℝ), ∀ᶠ k in Filter.atTop, c * (n k : ℝ) < (n (k + 1) : ℝ)

/-- The `N`-th partial sum `∑_{k=0}^{N-1} f({α n_k})` of fractional-part dilations. -/
noncomputable def partialSum (n : ℕ → ℕ) (f : ℝ → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f (Int.fract (α * (n k : ℝ)))

/-- Erdős Problem #995 as formalized in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/995.lean`): does every lacunary integer sequence `n`
and every mean-zero `f ∈ L²([0, 1])` satisfy `∑_{k < N} f({α n_k}) = o(N √(log log N))`
for Lebesgue-a.e. `α ∈ [0, 1]`? -/
def Erdos995Statement : Prop :=
  ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      partialSum n f α =o[Filter.atTop] fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))

end
end

/-! ### Upstream module `Erdos/Problem995/Upper.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdős Problem 995 — Universal `o(N √(log N))` Upper Bound
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Asymptotics _root_.Set _root_.Finset
section

local notation "unitVol" => volume.restrict (Icc (0 : ℝ) 1)

/-- Positive integer dilation modulo one preserves Lebesgue measure on the unit interval. -/
theorem measurePreserving_fract_mul (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (fun x : ℝ => Int.fract (x * n)) unitVol unitVol := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  let r : AddCircle (1 : ℝ) → ℝ := fun y => (AddCircle.equivIco 1 0 y : ℝ)
  have hq : MeasurePreserving q unitVol volume := by
    simpa [q, restrict_Ioc_eq_restrict_Icc] using AddCircle.measurePreserving_mk 1 0
  have hr : Measurable r :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hrq (x : ℝ) : r (q x) = Int.fract x := by
    simp [r, q, AddCircle.coe_equivIco_mk_apply]
  have hret : r ∘ q =ᵐ[unitVol] id := by
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico]
      with x hx using (hrq x).trans (Int.fract_eq_self.mpr hx)
  have hp : MeasurePreserving r volume unitVol := by
    refine ⟨hr, ?_⟩
    rw [← hq.map_eq, Measure.map_map hr hq.measurable, Measure.map_congr hret, Measure.map_id]
  have hm : MeasurePreserving (fun y : AddCircle (1 : ℝ) => n • y) volume volume := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h | h
    · convert MeasurePreserving.id (volume : Measure (AddCircle (1 : ℝ))) using 1
      funext y
      simp [← h]
    · exact (AddCircle.ergodic_nsmul h).1
  have he (x : ℝ) : n • q x = q (x * n) := by
    change n • (x : AddCircle (1 : ℝ)) = ↑(x * ↑n)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_comm]
  convert hp.comp (hm.comp hq) using 1
  funext x
  exact ((congrArg r (he x)).trans (hrq _)).symm

end

end
end

/-! ### Upstream module `Erdos/Problem995/Lower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Dyadic counterexamples

Group binary digits into words, with a power-of-two base chosen separately for each stage.
Each stage tests consecutive disjoint words for a zero. Grouping these tests by trial
lets one hit contribute to every term in the second half of a dyadic partial sum.
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Asymptotics _root_.Set
open scoped _root_.ENNReal _root_.Topology

section

local notation "μ₁" => volume.restrict (Icc (0 : ℝ) 1)

noncomputable def dilate (n : ℕ) (x : ℝ) : ℝ := Int.fract (x * n)

private lemma dilate_mul (m n : ℕ) (x : ℝ) :
    dilate m (dilate n x) = dilate (n * m) x := by
  obtain ⟨z, hz⟩ := Int.fract_mul_natCast (x * (n : ℝ)) m
  simp only [dilate, Nat.cast_mul, ← mul_assoc]
  rw [show Int.fract (x * n) * m = Int.fract (x * n * m) + ↑z by linarith,
    Int.fract_add_intCast, Int.fract_fract]

private lemma measurable_dilate (n : ℕ) : Measurable (dilate n) := by
  exact measurable_fract.comp (measurable_id.mul_const _)

/-- The first digit is zero and the remaining fractional part belongs to a prescribed set. -/
private lemma first_digit (d : ℕ) (hd : 0 < d) {E : Set ℝ} (hE : MeasurableSet E) :
    (μ₁).real (dilate d ⁻¹' E ∩ Ico 0 (d : ℝ)⁻¹) = (d : ℝ)⁻¹ * (μ₁).real E := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  rw [← restrict_Ico_eq_restrict_Icc, measureReal_restrict_apply ((hE.preimage
    (measurable_dilate d)).inter measurableSet_Ico), measureReal_restrict_apply hE]
  rw [inter_eq_left.mpr (inter_subset_right.trans (Ico_subset_Ico_right hle))]
  have eq : dilate d ⁻¹' E ∩ Ico 0 (d : ℝ)⁻¹ = (· * (d : ℝ)) ⁻¹' (E ∩ Ico 0 1) := by
    ext x
    have he : x ∈ Ico 0 (d : ℝ)⁻¹ ↔ x * (d : ℝ) ∈ Ico 0 1 := by
      simp only [mem_Ico, mul_nonneg_iff_of_pos_right hpos]
      rw [← one_div, lt_div_iff₀ hpos]
    by_cases hx : x ∈ Ico 0 (d : ℝ)⁻¹
    · simp [hx, he.mp hx, dilate, Int.fract_eq_self.mpr (he.mp hx)]
    · exact iff_of_false (fun h => hx h.2) (fun h => hx (he.mpr h.2))
  rw [eq, measureReal_def, Real.volume_preimage_mul_right hpos.ne', ENNReal.toReal_mul,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- No zero word among the first `l` base-`d` digits of the fractional part. -/
private def miss (d l : ℕ) : Set ℝ :=
  {x | ∀ j < l, (d : ℝ)⁻¹ ≤ dilate (d ^ j) x}

private lemma measurable_miss (d l : ℕ) : MeasurableSet (miss d l) := by
  simp only [miss, ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_dilate _))

private lemma measure_miss (d : ℕ) (hd : 0 < d) (l : ℕ) :
    (μ₁).real (miss d l) = (1 - (d : ℝ)⁻¹) ^ l := by
  induction l with
  | zero => simp [miss, measureReal_def, Measure.restrict_apply]
  | succ l ih =>
    let E := dilate d ⁻¹' miss d l
    have hE : MeasurableSet E := (measurable_miss d l).preimage (measurable_dilate d)
    have he : (μ₁).real E = (μ₁).real (miss d l) :=
      congrArg ENNReal.toReal ((measurePreserving_fract_mul d hd).measure_preimage
        (measurable_miss d l).nullMeasurableSet)
    have hsets : miss d (l + 1) =ᵐ[μ₁] (E \ (E ∩ Ico 0 (d : ℝ)⁻¹) : Set ℝ) := by
      rw [← restrict_Ico_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico]
        with x hx
      have he' : x ∈ E ↔ ∀ j < l, (d : ℝ)⁻¹ ≤ dilate (d ^ (j + 1)) x := by
        simp only [E, mem_preimage, miss, mem_ofPred_eq, dilate_mul, pow_succ']
      have h0 : dilate (d ^ 0) x = x := by simp [dilate, Int.fract_eq_self.mpr hx]
      apply propext
      change (∀ j < l + 1, _ ≤ dilate (d ^ j) x) ↔ x ∈ E ∧ ¬(x ∈ E ∧ x ∈ Ico 0 _)
      simp only [he', mem_Ico, hx.1, true_and]
      constructor
      · intro hall
        exact ⟨fun j hj => hall (j + 1) (by omega),
          fun h => (not_lt.mpr (h0 ▸ hall 0 (by omega))) h.2⟩
      · rintro ⟨ht, hfirst⟩ (_ | j) hj
        · rw [h0]
          exact le_of_not_gt fun h => hfirst ⟨ht, h⟩
        · exact ht j (by omega)
    rw [measureReal_congr hsets, measureReal_sdiff inter_subset_left (hE.inter measurableSet_Ico),
      he, first_digit d hd (measurable_miss d l), ih, pow_succ]
    ring

/-- Stage height can dominate the gauge at every trial endpoint while its
squared height times the support measure stays summable. -/
private lemma choose_stage_scale (b : ℕ → ℝ)
    (hb : b =o[atTop] fun N => Real.sqrt (Real.log N)) (s a : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ j < (s + 1) * r ^ 2,
      4 * (s + 1 : ℝ) * (2 : ℝ) ^ s * max 1 (b (2 ^ (a + j + 1))) ≤ r := by
  let W : ℝ := 4 * (s + 1 : ℝ) * 2 ^ s
  let C : ℝ := a + s + 2
  have hW : 0 < W := by dsimp [W]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨z, hz⟩ := eventually_atTop.1 (hb.def (show 0 < (W * C)⁻¹ by positivity))
  let M := 1 + ∑ i ∈ Finset.range z, |b i|
  have hM : 1 ≤ M := by
    dsimp [M]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨v, hv⟩ := exists_nat_ge (W * M)
  let r := 2 ^ (v + 2)
  have hrv : v + 2 ≤ r := Nat.lt_two_pow_self.le
  have hr : 2 ≤ r := by omega
  have hr' : W * M ≤ r := hv.trans (by exact_mod_cast (show v ≤ r by omega))
  refine ⟨r, hr, ?_⟩
  intro j hj
  change W * max 1 _ ≤ _
  rw [mul_max_of_nonneg _ _ hW.le, mul_one, max_le_iff]
  refine ⟨(le_mul_of_one_le_right hW.le hM).trans hr', ?_⟩
  let N := 2 ^ (a + j + 1)
  by_cases hzN : N < z
  · have hbM := Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg (b i))
        (Finset.mem_range.mpr hzN)
    apply le_trans _ hr'
    apply mul_le_mul_of_nonneg_left _ hW.le
    change b N ≤ M
    dsimp [M]
    linarith [le_abs_self (b N)]
  have hbound := hz N (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hj' : (j : ℝ) ≤ (s + 1 : ℝ) * (r : ℝ) ^ 2 := by exact_mod_cast hj.le
  have hsq : Real.log (N : ℝ) ≤ (C * r) ^ 2 := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (a : ℝ) + j + 1 :=
        mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      _ ≤ ((a + s + 2 : ℝ) * (r : ℝ) ^ 2) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (a : ℝ) + 1)
          (show 0 ≤ (r : ℝ) ^ 2 - 1 by nlinarith)]
      _ ≤ _ := by
        have hc1 : 1 ≤ C := by
          dsimp [C]
          linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
        change C * _ ≤ _
        have hCC : 0 ≤ C ^ 2 - C := by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hc1)]
        nlinarith [mul_nonneg hCC (sq_nonneg (r : ℝ))]
  have hroot : Real.sqrt (Real.log N) ≤ C * r :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
  have hbN := (le_abs_self (b N)).trans (hbound.trans
    (mul_le_mul_of_nonneg_left hroot (by positivity)))
  change W * b N ≤ r
  calc
    _ ≤ W * ((W * C)⁻¹ * (C * r)) := mul_le_mul_of_nonneg_left hbN hW.le
    _ = _ := by field_simp

/-- Stage `s` consists of the dyadic trials with indices from `cut s` up to `cut (s+1)`. -/
private structure Schedule where
  cut : ℕ → ℕ
  scale : ℕ → ℕ
  start : cut 0 = 0
  large : ∀ s, 2 ≤ scale s
  next : ∀ s, cut (s + 1) = cut s + (s + 1) * (scale s) ^ 2

namespace Schedule

private def trials (p : Schedule) (s : ℕ) := (s + 1) * (p.scale s) ^ 2
private def width (p : Schedule) (s : ℕ) : ℕ := 2 ^ (p.cut (s + 1))
private def base (p : Schedule) (s : ℕ) := p.width s * (p.scale s) ^ 2
private theorem width_pos (p : Schedule) (s : ℕ) : 0 < p.width s := pow_pos (by decide) _
private theorem base_large (p : Schedule) (s : ℕ) : 2 ≤ p.base s := by
  have := p.large s
  have := p.width_pos s
  dsimp [base]; nlinarith
private theorem strict (p : Schedule) : StrictMono p.cut := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [p.next]
  have := p.large s
  exact Nat.lt_add_of_pos_right (by positivity)
private theorem exists_stage (p : Schedule) (t : ℕ) : ∃ s, t < p.cut (s + 1) :=
  ⟨t, (Nat.lt_succ_self t).trans_le (p.strict.id_le _)⟩

private def stage (p : Schedule) (t : ℕ) := Nat.find (p.exists_stage t)
private lemma stage_lt (p : Schedule) (t : ℕ) : t < p.cut (p.stage t + 1) :=
  Nat.find_spec (p.exists_stage t)
private lemma stage_eq (p : Schedule) {s t : ℕ} (h₁ : p.cut s ≤ t) (h₂ : t < p.cut (s + 1)) :
    p.stage t = s := by
  apply le_antisymm (Nat.find_min' (p.exists_stage t) h₂)
  by_contra! h
  exact (p.stage_lt t).not_ge ((p.strict.monotone h).trans h₁)

/-- First dilation in a trial. Adjacent trials shift the digit window by its full width. -/
private def startTerm (p : Schedule) : ℕ → ℕ
  | 0 => 1
  | t + 1 => p.startTerm t * p.base (p.stage t) ^ p.width (p.stage t)

private lemma startTerm_pos (p : Schedule) (t : ℕ) : 0 < p.startTerm t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    have hb := p.base_large (p.stage t)
    exact Nat.mul_pos ih (pow_pos (by omega) _)

private lemma startTerm_add (p : Schedule) (s j : ℕ) (hj : j ≤ p.trials s) :
    p.startTerm (p.cut s + j) = p.startTerm (p.cut s) * p.base s ^ (j * p.width s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : p.cut s + j < p.cut (s + 1) := by rw [p.next]; unfold trials at hj; omega
    rw [Nat.add_succ, startTerm, p.stage_eq (Nat.le_add_right _ _) hj', ih (by omega),
      Nat.succ_mul, pow_add, Nat.mul_assoc]

private def seq (p : Schedule) (k : ℕ) :=
  let t := Nat.log 2 k
  p.startTerm t * p.base (p.stage t) ^ (k - 2 ^ t)

private lemma seq_pos (p : Schedule) (k : ℕ) : 0 < p.seq k := by
  have := p.base_large (p.stage (Nat.log 2 k))
  exact Nat.mul_pos (p.startTerm_pos _) (pow_pos (by omega) _)

private lemma seq_block (p : Schedule) {t k : ℕ} (hl : 2 ^ t ≤ k) (hu : k < 2 ^ (t + 1)) :
    p.seq k = p.startTerm t * p.base (p.stage t) ^ (k - 2 ^ t) := by
  simp only [seq, Nat.log_eq_of_pow_le_of_lt_pow hl hu]

private lemma lacunary (p : Schedule) : IsLacunary p.seq := by
  refine ⟨3 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  let t := Nat.log 2 k
  have hl : 2 ^ t ≤ k := Nat.pow_log_le_self _ (by omega)
  have hu : k < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb := p.base_large (p.stage t)
  have h : 2 * p.seq k ≤ p.seq (k + 1) := by
    rw [p.seq_block hl hu]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hu) with h | h
    · rw [p.seq_block (Nat.le_succ_of_le hl) h,
        show k + 1 - 2 ^ t = (k - 2 ^ t) + 1 by omega, pow_succ]
      nlinarith only [Nat.mul_le_mul_left (p.startTerm t * p.base (p.stage t) ^ (k - 2 ^ t)) hb]
    · change k + 1 = _ at h
      rw [h]
      simp only [seq, Nat.log_pow (by decide : 1 < 2), Nat.sub_self, pow_zero, Nat.mul_one,
        startTerm]
      have hw : 2 ^ t ≤ p.width (p.stage t) :=
        Nat.pow_le_pow_right (by decide) (p.stage_lt t).le
      have he : k - 2 ^ t + 1 ≤ p.width (p.stage t) := by rw [pow_succ] at h; omega
      have hpow := Nat.pow_le_pow_right (by omega : 0 < p.base (p.stage t)) he
      rw [pow_succ] at hpow
      calc
        _ ≤ p.startTerm t * (p.base (p.stage t) ^ (k - 2 ^ t) * p.base (p.stage t)) := by
          nlinarith only [Nat.mul_le_mul_left (p.startTerm t * p.base (p.stage t) ^ (k - 2 ^ t)) hb]
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have h' : (2 : ℝ) * p.seq k ≤ p.seq (k + 1) := by exact_mod_cast h
  have hp : (0 : ℝ) < p.seq k := by exact_mod_cast p.seq_pos k
  linarith

private def spike (p : Schedule) (s : ℕ) := (miss (p.base s) (2 * p.width s))ᶜ
private noncomputable def height (p : Schedule) (s : ℕ) : ℝ := p.scale s / (2 : ℝ) ^ s
private def offset (p : Schedule) (s : ℕ) := p.startTerm (p.cut s) * p.base s ^ p.width s
private def failure (p : Schedule) (s : ℕ) :=
  dilate (p.offset s) ⁻¹' miss (p.base s) (p.trials s * p.width s)

private lemma ae_success (p : Schedule) : ∀ᵐ x ∂μ₁, ∀ᶠ s in atTop, x ∉ p.failure s := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' s : ℕ, Real.exp (-s)))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) Real.summable_exp_neg_nat]
  apply ENNReal.tsum_le_tsum
  intro s
  have hd := p.base_large s
  have hoff : 0 < p.offset s := Nat.mul_pos (p.startTerm_pos _) (pow_pos (by omega) _)
  rw [← ofReal_measureReal (measure_ne_top μ₁ (p.failure s))]
  apply ENNReal.ofReal_le_ofReal
  have he : (μ₁).real (p.failure s) = (μ₁).real (miss (p.base s) (p.trials s * p.width s)) :=
    congrArg ENNReal.toReal ((measurePreserving_fract_mul _ hoff).measure_preimage
      (measurable_miss ..).nullMeasurableSet)
  rw [he, measure_miss _ (by omega)]
  have hn : p.trials s * p.width s = (s + 1) * p.base s := by unfold trials base; ring
  rw [hn]
  have hp : (0 : ℝ) < p.base s := by exact_mod_cast (show 0 < p.base s by omega)
  have hr : ((s + 1 : ℕ) : ℝ) / (((s + 1) * p.base s : ℕ) : ℝ) = (p.base s : ℝ)⁻¹ := by
    push_cast
    field_simp
  have hle : s + 1 ≤ (s + 1) * p.base s := Nat.le_mul_of_pos_right _ (by omega)
  have hu := Real.one_sub_div_pow_le_exp_neg
    (show ((s + 1 : ℕ) : ℝ) ≤ (((s + 1) * p.base s : ℕ) : ℝ) by exact_mod_cast hle)
  rw [hr] at hu
  exact hu.trans (Real.exp_le_exp.mpr (by push_cast; linarith))

private lemma energy (p : Schedule) (s : ℕ) :
    p.height s ^ 2 * (μ₁).real (p.spike s) ≤ 2 * (1 / 4 : ℝ) ^ s := by
  have hd := p.base_large s
  have hp : (0 : ℝ) < p.base s := by exact_mod_cast (show 0 < p.base s by omega)
  have hr := p.large s
  have hw := p.width_pos s
  have hinv : (p.base s : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p.base s by omega))
  have hb := one_add_mul_le_pow (a := -(p.base s : ℝ)⁻¹) (by linarith) (2 * p.width s)
  rw [spike, measureReal_compl (measurable_miss ..), measure_miss _ (by omega)]
  have hμ : (μ₁).real univ = 1 := by simp [measureReal_def]
  rw [hμ]
  simp only [← sub_eq_add_neg] at hb
  calc
    _ ≤ p.height s ^ 2 * ((2 * p.width s : ℕ) * (p.base s : ℝ)⁻¹) := by
      gcongr
      linarith
    _ = _ := by
      unfold height base
      push_cast
      rw [div_pow, ← pow_mul, mul_comm s 2, pow_mul]
      norm_num
      have hr' : (p.scale s : ℝ) ≠ 0 := by exact_mod_cast (show p.scale s ≠ 0 by omega)
      have hw' : (p.width s : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [div_pow]
      field_simp
      simp

/-- The square root of the sum of the squared spikes dominates each spike a.e.
Tonelli and the stage energy estimates put this function in `L²`. -/
private lemma spike_function (p : Schedule) : ∃ F : ℝ → ℝ, MemLp F 2 μ₁ ∧ (∀ x, 0 ≤ F x) ∧
    ∀ᵐ x ∂μ₁, ∀ s, x ∈ p.spike s → p.height s ≤ F x := by
  let g (s : ℕ) := (p.spike s).indicator (fun _ => ENNReal.ofReal (p.height s ^ 2))
  have hm s : Measurable (g s) := measurable_const.indicator (measurable_miss ..).compl
  let G x := ∑' s, g s x
  have hG : Measurable G := Measurable.tsum hm
  have hfin : (∫⁻ x, G x ∂μ₁) ≠ ⊤ := by
    rw [show (∫⁻ x, G x ∂μ₁) = _ from lintegral_tsum (fun s => (hm s).aemeasurable)]
    have hs : Summable fun s : ℕ => 2 * (1 / 4 : ℝ) ^ s :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' s : ℕ, 2 * (1 / 4 : ℝ) ^ s))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    apply ENNReal.tsum_le_tsum
    intro s
    rw [show (∫⁻ x, g s x ∂μ₁) = _ from
        lintegral_indicator_const (s := p.spike s) (measurable_miss ..).compl _,
      ← ofReal_measureReal (measure_ne_top μ₁ (p.spike s)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (p.energy s)
  refine ⟨fun x => Real.sqrt (G x).toReal, ?_, fun _ => Real.sqrt_nonneg _, ?_⟩
  · apply (memLp_two_iff_integrable_sq (hG.ennreal_toReal.sqrt.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using
      integrable_toReal_of_lintegral_ne_top hG.aemeasurable hfin
  · filter_upwards [ae_lt_top' hG.aemeasurable hfin] with x hx
    intro s hs
    have hle : g s x ≤ G x := ENNReal.le_tsum (f := fun s => g s x) s
    simp only [g, indicator_of_mem hs] at hle
    have := ENNReal.toReal_mono hx.ne hle
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at this
    exact Real.le_sqrt_of_sq_le this

/-- Dividing the hit position by the window width locates a trial. All its dilations
shift that hit into the support of the same spike. -/
private lemma hit (p : Schedule) {s : ℕ} {x : ℝ} (h : x ∉ p.failure s) :
    ∃ j < p.trials s, ∀ k, 2 ^ (p.cut s + j) ≤ k → k < 2 ^ (p.cut s + j + 1) →
      dilate (p.seq k) x ∈ p.spike s := by
  change ¬ ∀ i < p.trials s * p.width s, _ ≤ dilate _ (dilate (p.offset s) x) at h
  push Not at h
  obtain ⟨i, hi, hx⟩ := h
  let j := i / p.width s
  have hj : j < p.trials s := (Nat.div_lt_iff_lt_mul (p.width_pos _)).2 hi
  refine ⟨j, hj, ?_⟩
  intro k hl hu
  have hcut : p.cut s + j < p.cut (s + 1) := by rw [p.next]; exact Nat.add_lt_add_left hj _
  have hlen : 2 ^ (p.cut s + j) ≤ p.width s := Nat.pow_le_pow_right (by decide) hcut.le
  let u := k - 2 ^ (p.cut s + j)
  have hul : u < p.width s := by dsimp [u]; rw [pow_succ] at hu; omega
  let v := p.width s + i % p.width s - u
  have hrem := Nat.mod_lt i (p.width_pos s)
  have hv : v < 2 * p.width s := by dsimp [v]; omega
  intro hm
  have hno := hm v hv
  rw [dilate_mul] at hno hx
  have hindex : p.seq k * p.base s ^ v = p.offset s * p.base s ^ i := by
    rw [p.seq_block hl hu, p.stage_eq (s := s) (Nat.le_add_right _ _) hcut,
      p.startTerm_add s j hj.le]
    change (p.startTerm _ * _ ^ (j * p.width s)) * _ ^ u * _ ^ v =
      (p.startTerm _ * _ ^ p.width s) * _ ^ i
    simp only [Nat.mul_assoc, ← pow_add]
    congr 2
    have hh := Nat.div_add_mod i (p.width s)
    dsimp [j, v]
    rw [Nat.mul_comm (p.width s)] at hh
    omega
  exact (not_lt_of_ge (hindex ▸ hno)) hx

end Schedule

private lemma exists_schedule (b : ℕ → ℝ) (hb : b =o[atTop] fun N => Real.sqrt (Real.log N)) :
    ∃ p : Schedule, ∀ s j, j < p.trials s →
      4 * (s + 1 : ℝ) * max 1 (b (2 ^ (p.cut s + j + 1))) ≤ p.height s := by
  choose R hR hbound using choose_stage_scale b hb
  let a : ℕ → ℕ := Nat.rec 0 (fun s prev => prev + (s + 1) * (R s prev) ^ 2)
  let p : Schedule := ⟨a, fun s => R s (a s), rfl, fun _ => hR _ _, fun _ => rfl⟩
  refine ⟨p, fun s j hj => (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)).2 ?_⟩
  have h := hbound s (a s) j hj
  change 4 * _ * _ * _ ≤ _
  convert h using 1
  ring

/-- A single exceptional null set works for all requested heights and all starting indices. -/
theorem exists_large_partialSums (b : ℕ → ℝ) (hb : b =o[atTop] fun N => Real.sqrt (Real.log N)) :
    ∃ n, IsLacunary n ∧ ∃ f, MemLp f 2 μ₁ ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ᵐ x ∂μ₁, ∀ m K : ℕ, ∃ N ≥ K, 0 < N ∧
        (m : ℝ) * ((N : ℝ) * max 1 (b N)) ≤ partialSum n f x N := by
  obtain ⟨p, hscale⟩ := exists_schedule b hb
  obtain ⟨F, hF, hpos, hsp⟩ := p.spike_function
  let C := ∫ x, F x ∂μ₁
  let f x := F x - C
  have hfi := hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨p.seq, p.lacunary, f, hF.sub (memLp_const C), ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    simp [f, integral_sub hfi (integrable_const C), C, measureReal_def]
  have hd : ∀ᵐ x ∂μ₁, ∀ k s, dilate (p.seq k) x ∈ p.spike s → p.height s ≤ F (dilate (p.seq k) x) :=
    ae_all_iff.2 fun k =>
      (measurePreserving_fract_mul _ (p.seq_pos k)).quasiMeasurePreserving.ae hsp
  filter_upwards [p.ae_success, hd] with x hx hval
  intro m K
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hx
  obtain ⟨c, hc⟩ := exists_nat_ge C
  let s := s₀ + c + m + K
  have hm : m ≤ s := by dsimp [s]; omega
  have hC : C ≤ s := hc.trans (by exact_mod_cast (show c ≤ s by dsimp [s]; omega))
  obtain ⟨j, hj, hhit⟩ := p.hit (hs₀ s (by dsimp [s]; omega))
  let L := 2 ^ (p.cut s + j)
  let N := 2 ^ (p.cut s + j + 1)
  have hN : N = L + L := by dsimp [N, L]; rw [pow_succ]; omega
  have hK : K ≤ N := by
    calc
      K ≤ s := by dsimp [s]; omega
      _ ≤ p.cut s := p.strict.id_le s
      _ ≤ p.cut s + j + 1 := by omega
      _ ≤ N := Nat.lt_two_pow_self.le
  refine ⟨N, hK, by dsimp [N]; positivity, ?_⟩
  let g := max 1 (b N)
  have hg : 1 ≤ g := le_max_left _ _
  have hheight : 4 * (s + 1 : ℝ) * g ≤ p.height s := hscale s j hj
  have hterm : 2 * ((m : ℝ) * g + C) ≤ p.height s := by
    have hm' : (m : ℝ) ≤ s := by exact_mod_cast hm
    have hs' : (0 : ℝ) ≤ s := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ g by linarith),
      mul_nonneg hs' (sub_nonneg.mpr hg)]
  have hsum : (L : ℝ) * p.height s ≤ ∑ k ∈ Finset.range N, F (dilate (p.seq k) x) := by
    rw [hN, Finset.sum_range_add]
    apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => hpos _)
    calc
      _ = ∑ _k ∈ Finset.range L, p.height s := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => hval _ _ (hhit (L + k) (by change L ≤ _; omega)
        (by change L + k < N; rw [hN]; have := Finset.mem_range.mp hk; omega))
  change (m : ℝ) * ((N : ℝ) * g) ≤ ∑ k ∈ Finset.range N, (F (dilate (p.seq k) x) - C)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNr : (N : ℝ) = L + L := by exact_mod_cast hN
  rw [hNr]
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

end

end
end

/-! ### Upstream module `Erdos/Problem995/Final.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdős Problem 995 — Main Public Theorems
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Asymptotics _root_.Set
section

local notation "g₀" => (fun N : ℕ => Real.sqrt (Real.log (Real.log N)))

private lemma gauge_small : g₀ =o[atTop] fun N : ℕ => Real.sqrt (Real.log N) := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_rpow_atTop (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem erdos995_disproof : ¬ Erdos995Statement := by
  intro H
  obtain ⟨n, hn, f, hf, hmean, h⟩ := exists_large_partialSums g₀ gauge_small
  have : NeZero (volume (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨α, hα, hu⟩ := (h.and (H n hn f hf hmean)).exists
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu.def zero_lt_one)
  obtain ⟨N, hN, hpos, hlarge⟩ := hα 2 K
  have hub := hK N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * g₀ N),
    one_mul] at hub
  have hscale : (N : ℝ) * g₀ N ≤ N * max 1 (g₀ N) := by gcongr; exact le_max_right ..
  have hgt : 0 < (N : ℝ) * max 1 (g₀ N) := mul_pos (by exact_mod_cast hpos)
    (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  norm_num only [Nat.cast_ofNat] at hlarge
  linarith [le_abs_self (partialSum n f α N)]

end

end
end


/-- Erdős Problem 995: it is false that for every lacunary sequence `n` and every mean-zero `f` in
`L²([0, 1])` the sums `∑ k < N, f ({α n_k})` are `o(N √(log log N))` for almost every `α`. -/
theorem erdos_995 :
    ¬ ∀ n : ℕ → ℕ, IsLacunary n → ∀ f : ℝ → ℝ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∫ x in (0 : ℝ)..1, f x = 0 →
      ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        partialSum n f α =o[Filter.atTop] fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N)) :=
  erdos995_disproof

#print axioms erdos_995
-- 'Erdos995.erdos_995' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos995
