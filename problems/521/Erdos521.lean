import Mathlib

namespace Erdos521

/-
# Erdős Problem 521

Let $(\epsilon_k)_{k\geq 0}$ be independently uniformly chosen at random from $\{-1,1\}$. If $R_n$
counts the number of real roots of $f_n(z)=\sum_{0\leq k\leq n}\epsilon_kz^k$ then is it true that,
almost surely,
\[\lim_{n\to \infty}\frac{R_n}{\log n}=\frac{2}{\pi}?\]

The answer is **no**. `erdos_521` proves it, counting distinct real roots.

Formalised by William J. Blair (Star Fleet Math) in `williamjblair/lean-proofs`
(`starfleet/erdos-521/Research/LateFourthFinal.lean`); the 138 modules forming its import closure
are flattened here in dependency order, with the `module` and `public` keywords removed. Upstream
uses Lean 4.31.0; the proof is compiled here with Lean 4.33.1. The final theorem `erdos_521` writes
out upstream's `erdos_521_negative`. Eight proof steps were adjusted for that version. No
mathematical content is changed.

Declarations that `erdos_521` does not depend on have been removed.
-/
/-! ### Upstream module `Research/BallotReflection.lean` -/

section
open scoped BigOperators symmDiff

section

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The first `t` locations in a length-`n` path. -/
def pathPrefix (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i.val < t)

@[simp] lemma mem_pathPrefix {n t : ℕ} {i : Fin n} :
    i ∈ pathPrefix n t ↔ i.val < t := by
  simp [pathPrefix]

lemma pathPrefix_card {n t : ℕ} (ht : t ≤ n) : (pathPrefix n t).card = t := by
  by_cases htn : t < n
  · let x : Fin n := ⟨t, htn⟩
    have heq : pathPrefix n t = Finset.Iio x := by
      ext i
      simp only [mem_pathPrefix, Finset.mem_Iio]
      change i.val < t ↔ i.val < x.val
      rfl
    rw [heq, Fin.card_Iio]
  · have htn' : t = n := by omega
    subst t
    simp [pathPrefix]

/-- A finite subset records the down-step locations; this counts downs before time `t`. -/
def downPrefix {n : ℕ} (D : Finset (Fin n)) (t : ℕ) : ℕ :=
  (D ∩ pathPrefix n t).card

lemma downPrefix_le_card {n : ℕ} (D : Finset (Fin n)) (t : ℕ) :
    downPrefix D t ≤ D.card := by
  exact Finset.card_le_card Finset.inter_subset_left

lemma downPrefix_le_time {n : ℕ} (D : Finset (Fin n)) {t : ℕ} (ht : t ≤ n) :
    downPrefix D t ≤ t := by
  calc
    downPrefix D t = (D ∩ pathPrefix n t).card := rfl
    _ ≤ (pathPrefix n t).card := Finset.card_le_card Finset.inter_subset_right
    _ = t := pathPrefix_card ht

lemma downPrefix_succ {n : ℕ} (D : Finset (Fin n)) {t : ℕ} (ht : t < n) :
    downPrefix D (t + 1) = downPrefix D t + if (⟨t, ht⟩ : Fin n) ∈ D then 1 else 0 := by
  let x : Fin n := ⟨t, ht⟩
  have heq : D ∩ pathPrefix n (t + 1) =
      if x ∈ D then insert x (D ∩ pathPrefix n t) else D ∩ pathPrefix n t := by
    ext i
    simp only [Finset.mem_inter, mem_pathPrefix]
    by_cases hx : x ∈ D
    · rw [if_pos hx]
      simp only [Finset.mem_insert]
      by_cases hiD : i ∈ D
      · by_cases hix : i = x
        · subst i
          simp [hx, x]
        · have hval : i.val ≠ t := by
            intro hv
            apply hix
            apply Fin.ext
            exact hv
          simp [hiD, hix]
          omega
      · have hix : i ≠ x := by
          intro h
          subst i
          exact hiD hx
        simp [hiD, hix]
    · rw [if_neg hx]
      by_cases hiD : i ∈ D
      · have hix : i ≠ x := by
          intro h
          subst i
          exact hx hiD
        have hval : i.val ≠ t := by
          intro hv
          apply hix
          apply Fin.ext
          exact hv
        simp [hiD]
        omega
      · simp [hiD]
  rw [downPrefix, downPrefix, heq]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem]
    simp [x]
  · rfl

lemma downPrefix_succ_le {n : ℕ} (D : Finset (Fin n)) {t : ℕ} (ht : t < n) :
    downPrefix D (t + 1) ≤ downPrefix D t + 1 := by
  rw [downPrefix_succ D ht]
  split_ifs <;> omega

lemma downPrefix_le_succ {n : ℕ} (D : Finset (Fin n)) {t : ℕ} (ht : t < n) :
    downPrefix D t ≤ downPrefix D (t + 1) := by
  rw [downPrefix_succ D ht]
  split_ifs <;> omega

lemma downPrefix_length {n : ℕ} (D : Finset (Fin n)) : downPrefix D n = D.card := by
  have hp : pathPrefix n n = Finset.univ := by
    ext i
    simp
  simp [downPrefix, hp]

/-- Flip every step before time `t`. -/
def flipPrefix {n : ℕ} (D : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  D ∆ pathPrefix n t

@[simp] lemma mem_flipPrefix {n : ℕ} {D : Finset (Fin n)} {t : ℕ} {i : Fin n} :
    i ∈ flipPrefix D t ↔ (i ∈ D) ≠ (i.val < t) := by
  simp only [flipPrefix, Finset.mem_symmDiff, mem_pathPrefix]
  tauto

lemma flipPrefix_involutive {n : ℕ} (D : Finset (Fin n)) (t : ℕ) :
    flipPrefix (flipPrefix D t) t = D := by
  ext i
  rw [mem_flipPrefix, mem_flipPrefix]
  tauto

lemma downPrefix_flipPrefix_of_le {n : ℕ} (D : Finset (Fin n)) {u t : ℕ}
    (hu : u ≤ n) (hut : u ≤ t) :
    downPrefix (flipPrefix D t) u = u - downPrefix D u := by
  have heq : flipPrefix D t ∩ pathPrefix n u = pathPrefix n u \ D := by
    ext i
    simp only [Finset.mem_inter, mem_flipPrefix, mem_pathPrefix, Finset.mem_sdiff]
    by_cases hiD : i ∈ D <;> simp [hiD] <;> omega
  rw [downPrefix, heq, Finset.card_sdiff, pathPrefix_card hu]
  congr 1

lemma card_flipPrefix {n : ℕ} (D : Finset (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (flipPrefix D t).card = D.card + t - 2 * downPrefix D t := by
  have hdis : Disjoint (D \ pathPrefix n t) (pathPrefix n t \ D) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_sdiff.mp hi
    have hj' := Finset.mem_sdiff.mp hj
    exact hi'.2 hj'.1
  rw [flipPrefix, Finset.symmDiff_def, Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff, Finset.card_sdiff, pathPrefix_card ht]
  have h1 := downPrefix_le_card D t
  have h2 := downPrefix_le_time D ht
  simp only [downPrefix] at h1 h2 ⊢
  rw [Finset.inter_comm (pathPrefix n t) D]
  omega

/-- A down-step set is a nonnegative one-dimensional meander when every prefix has at most as
many down steps as up steps. -/
def IsMeander {n : ℕ} (D : Finset (Fin n)) : Prop :=
  ∀ t ≤ n, 2 * downPrefix D t ≤ t

/-- The endpoint is nonnegative. -/
def EndpointNonnegative {n : ℕ} (D : Finset (Fin n)) : Prop :=
  2 * D.card ≤ n

/-- The endpoint lies at least two units above the parity-minimal nonnegative endpoint. -/
def EndpointMargin {n : ℕ} (D : Finset (Fin n)) : Prop :=
  2 * (D.card + 1) ≤ n

abbrev BadEndpointPath (n : ℕ) :=
  {D : Finset (Fin n) // EndpointNonnegative D ∧ ¬ IsMeander D}

abbrev MarginPath (n : ℕ) :=
  {D : Finset (Fin n) // EndpointMargin D}

lemma IsMeander.endpointNonnegative {n : ℕ} {D : Finset (Fin n)}
    (h : IsMeander D) : EndpointNonnegative D := by
  have := h n le_rfl
  rwa [downPrefix_length] at this

lemma badEndpoint_exists_crossing {n : ℕ} (D : BadEndpointPath n) :
    ∃ t, t ≤ n ∧ t < 2 * downPrefix D.1 t := by
  have hnot := D.property.2
  rw [IsMeander] at hnot
  push_neg at hnot
  obtain ⟨t, htn, hbad⟩ := hnot
  exact ⟨t, htn, hbad⟩

noncomputable def firstBadCrossing {n : ℕ} (D : BadEndpointPath n) : ℕ :=
  Nat.find (badEndpoint_exists_crossing D)

lemma firstBadCrossing_spec {n : ℕ} (D : BadEndpointPath n) :
    firstBadCrossing D ≤ n ∧
      firstBadCrossing D < 2 * downPrefix D.1 (firstBadCrossing D) :=
  Nat.find_spec (badEndpoint_exists_crossing D)

lemma firstBadCrossing_min {n : ℕ} (D : BadEndpointPath n) {t : ℕ}
    (ht : t < firstBadCrossing D) :
    ¬(t ≤ n ∧ t < 2 * downPrefix D.1 t) :=
  Nat.find_min (badEndpoint_exists_crossing D) ht

lemma firstBadCrossing_pos {n : ℕ} (D : BadEndpointPath n) :
    0 < firstBadCrossing D := by
  have hs := (firstBadCrossing_spec D).2
  have hz : downPrefix D.1 0 = 0 := by simp [downPrefix, pathPrefix]
  by_contra h
  have heq : firstBadCrossing D = 0 := Nat.eq_zero_of_not_pos h
  rw [heq, hz] at hs
  omega

lemma firstBadCrossing_exact {n : ℕ} (D : BadEndpointPath n) :
    2 * downPrefix D.1 (firstBadCrossing D) = firstBadCrossing D + 1 := by
  let t := firstBadCrossing D
  have htpos : 0 < t := firstBadCrossing_pos D
  have htle : t ≤ n := (firstBadCrossing_spec D).1
  have hbad : t < 2 * downPrefix D.1 t := (firstBadCrossing_spec D).2
  have hpredlt : t - 1 < t := by omega
  have hpredn : t - 1 ≤ n := by omega
  have hsafe := firstBadCrossing_min D hpredlt
  have hpredsafe : 2 * downPrefix D.1 (t - 1) ≤ t - 1 := by
    by_contra h
    apply hsafe
    exact ⟨hpredn, by omega⟩
  have hstep : downPrefix D.1 t ≤ downPrefix D.1 (t - 1) + 1 := by
    have hlt : t - 1 < n := by omega
    have hs := downPrefix_succ_le D.1 hlt
    have heq : t - 1 + 1 = t := by omega
    rw [heq] at hs
    exact hs
  change 2 * downPrefix D.1 t = t + 1
  omega

lemma margin_exists_crossing {n : ℕ} (D : MarginPath n) :
    ∃ t, t ≤ n ∧ 2 * downPrefix D.1 t < t := by
  refine ⟨n, le_rfl, ?_⟩
  rw [downPrefix_length]
  exact lt_of_lt_of_le (by omega) D.property

noncomputable def firstGoodCrossing {n : ℕ} (D : MarginPath n) : ℕ :=
  Nat.find (margin_exists_crossing D)

lemma firstGoodCrossing_spec {n : ℕ} (D : MarginPath n) :
    firstGoodCrossing D ≤ n ∧
      2 * downPrefix D.1 (firstGoodCrossing D) < firstGoodCrossing D :=
  Nat.find_spec (margin_exists_crossing D)

lemma firstGoodCrossing_min {n : ℕ} (D : MarginPath n) {t : ℕ}
    (ht : t < firstGoodCrossing D) :
    ¬(t ≤ n ∧ 2 * downPrefix D.1 t < t) :=
  Nat.find_min (margin_exists_crossing D) ht

lemma firstGoodCrossing_pos {n : ℕ} (D : MarginPath n) :
    0 < firstGoodCrossing D := by
  have hs := (firstGoodCrossing_spec D).2
  omega

lemma firstGoodCrossing_exact {n : ℕ} (D : MarginPath n) :
    firstGoodCrossing D = 2 * downPrefix D.1 (firstGoodCrossing D) + 1 := by
  let t := firstGoodCrossing D
  have htpos : 0 < t := firstGoodCrossing_pos D
  have htle : t ≤ n := (firstGoodCrossing_spec D).1
  have hgood : 2 * downPrefix D.1 t < t := (firstGoodCrossing_spec D).2
  have hpredlt : t - 1 < t := by omega
  have hpredn : t - 1 ≤ n := by omega
  have hsafe := firstGoodCrossing_min D hpredlt
  have hpredsafe : t - 1 ≤ 2 * downPrefix D.1 (t - 1) := by
    by_contra h
    apply hsafe
    exact ⟨hpredn, by omega⟩
  have hstep : downPrefix D.1 (t - 1) ≤ downPrefix D.1 t := by
    have hlt : t - 1 < n := by omega
    have hs := downPrefix_le_succ D.1 hlt
    have heq : t - 1 + 1 = t := by omega
    rw [heq] at hs
    exact hs
  change t = 2 * downPrefix D.1 t + 1
  omega

lemma card_flip_firstBad {n : ℕ} (D : BadEndpointPath n) :
    (flipPrefix D.1 (firstBadCrossing D)).card = D.1.card - 1 := by
  rw [card_flipPrefix D.1 (firstBadCrossing_spec D).1]
  have hexact := firstBadCrossing_exact D
  have hcard := downPrefix_le_card D.1 (firstBadCrossing D)
  omega

lemma card_flip_firstGood {n : ℕ} (D : MarginPath n) :
    (flipPrefix D.1 (firstGoodCrossing D)).card = D.1.card + 1 := by
  rw [card_flipPrefix D.1 (firstGoodCrossing_spec D).1]
  have hexact := firstGoodCrossing_exact D
  omega

/-- Reflection through the first negative prefix sends a bad nonnegative-endpoint path to a path
whose endpoint has one extra unit of margin. -/
noncomputable def badToMargin {n : ℕ} (D : BadEndpointPath n) : MarginPath n :=
  ⟨flipPrefix D.1 (firstBadCrossing D), by
    rw [EndpointMargin, card_flip_firstBad]
    have hend := D.property.1
    rw [EndpointNonnegative] at hend
    have hcard := downPrefix_le_card D.1 (firstBadCrossing D)
    have hcross := (firstBadCrossing_spec D).2
    omega⟩

/-- Reflection through the first strictly positive prefix is the inverse construction. -/
noncomputable def marginToBad {n : ℕ} (D : MarginPath n) : BadEndpointPath n :=
  ⟨flipPrefix D.1 (firstGoodCrossing D), by
    constructor
    · rw [EndpointNonnegative, card_flip_firstGood]
      exact D.property
    · intro hmeander
      let t := firstGoodCrossing D
      have htle : t ≤ n := (firstGoodCrossing_spec D).1
      have hexact : t = 2 * downPrefix D.1 t + 1 := firstGoodCrossing_exact D
      have hflip := downPrefix_flipPrefix_of_le D.1 htle le_rfl
      have hsafe := hmeander t htle
      change 2 * downPrefix (flipPrefix D.1 t) t ≤ t at hsafe
      omega⟩

lemma firstGoodCrossing_badToMargin {n : ℕ} (D : BadEndpointPath n) :
    firstGoodCrossing (badToMargin D) = firstBadCrossing D := by
  let t := firstBadCrossing D
  apply (Nat.find_eq_iff (margin_exists_crossing (badToMargin D))).2
  constructor
  · constructor
    · exact (firstBadCrossing_spec D).1
    · have htle : t ≤ n := (firstBadCrossing_spec D).1
      have hexact : 2 * downPrefix D.1 t = t + 1 := firstBadCrossing_exact D
      have hflip := downPrefix_flipPrefix_of_le D.1 htle le_rfl
      change 2 * downPrefix (flipPrefix D.1 t) t < t
      omega
  · intro u hut
    intro hu
    rcases hu with ⟨hun, hupos⟩
    have hutle : u ≤ t := hut.le
    have hflip := downPrefix_flipPrefix_of_le D.1 hun hutle
    have hdu : downPrefix D.1 u ≤ u := downPrefix_le_time D.1 hun
    have hmin := firstBadCrossing_min D hut
    have hsafe : 2 * downPrefix D.1 u ≤ u := by
      by_contra h
      apply hmin
      exact ⟨hun, by omega⟩
    change 2 * downPrefix (flipPrefix D.1 t) u < u at hupos
    omega

lemma firstBadCrossing_marginToBad {n : ℕ} (D : MarginPath n) :
    firstBadCrossing (marginToBad D) = firstGoodCrossing D := by
  let t := firstGoodCrossing D
  apply (Nat.find_eq_iff (badEndpoint_exists_crossing (marginToBad D))).2
  constructor
  · constructor
    · exact (firstGoodCrossing_spec D).1
    · have htle : t ≤ n := (firstGoodCrossing_spec D).1
      have hexact : t = 2 * downPrefix D.1 t + 1 := firstGoodCrossing_exact D
      have hflip := downPrefix_flipPrefix_of_le D.1 htle le_rfl
      change t < 2 * downPrefix (flipPrefix D.1 t) t
      omega
  · intro u hut
    intro hu
    rcases hu with ⟨hun, hubad⟩
    have hutle : u ≤ t := hut.le
    have hflip := downPrefix_flipPrefix_of_le D.1 hun hutle
    have hdu : downPrefix D.1 u ≤ u := downPrefix_le_time D.1 hun
    have hmin := firstGoodCrossing_min D hut
    have hsafe : u ≤ 2 * downPrefix D.1 u := by
      by_contra h
      apply hmin
      exact ⟨hun, by omega⟩
    change u < 2 * downPrefix (flipPrefix D.1 t) u at hubad
    omega

/-- The reflection principle as an explicit equivalence between bad endpoint-nonnegative paths
and paths with endpoint margin. -/
noncomputable def badEndpointEquivMargin (n : ℕ) : BadEndpointPath n ≃ MarginPath n where
  toFun := badToMargin
  invFun := marginToBad
  left_inv D := by
    apply Subtype.ext
    change flipPrefix (flipPrefix D.1 (firstBadCrossing D))
      (firstGoodCrossing (badToMargin D)) = D.1
    rw [firstGoodCrossing_badToMargin]
    exact flipPrefix_involutive D.1 (firstBadCrossing D)
  right_inv D := by
    apply Subtype.ext
    change flipPrefix (flipPrefix D.1 (firstGoodCrossing D))
      (firstBadCrossing (marginToBad D)) = D.1
    rw [firstBadCrossing_marginToBad]
    exact flipPrefix_involutive D.1 (firstGoodCrossing D)

abbrev MeanderPath (n : ℕ) := {D : Finset (Fin n) // IsMeander D}
abbrev EndpointPath (n : ℕ) := {D : Finset (Fin n) // EndpointNonnegative D}
abbrev CentralPath (n : ℕ) := {D : Finset (Fin n) // D.card = n / 2}

/-- Endpoint-nonnegative paths split into meanders and bad paths. -/
noncomputable def endpointEquivMeanderSumBad (n : ℕ) :
    EndpointPath n ≃ MeanderPath n ⊕ BadEndpointPath n where
  toFun D := if h : IsMeander D.1 then Sum.inl ⟨D.1, h⟩
    else Sum.inr ⟨D.1, D.property, h⟩
  invFun x := match x with
    | Sum.inl D => ⟨D.1, D.property.endpointNonnegative⟩
    | Sum.inr D => ⟨D.1, D.property.1⟩
  left_inv D := by
    dsimp
    by_cases h : IsMeander D.1
    · rw [dif_pos h]
    · rw [dif_neg h]
  right_inv x := by
    rcases x with D | D
    · dsimp
      rw [dif_pos D.property]
    · dsimp
      rw [dif_neg D.property.2]

lemma centralPath_endpoint {n : ℕ} (D : CentralPath n) : EndpointNonnegative D.1 := by
  rw [EndpointNonnegative, D.property]
  omega

lemma endpoint_margin_or_central {n : ℕ} (D : EndpointPath n) :
    EndpointMargin D.1 ∨ D.1.card = n / 2 := by
  have hend := D.property
  change 2 * D.1.card ≤ n at hend
  change 2 * (D.1.card + 1) ≤ n ∨ D.1.card = n / 2
  by_cases h : 2 * (D.1.card + 1) ≤ n
  · exact Or.inl h
  · right
    omega

/-- Endpoint-nonnegative paths also split into paths with margin and parity-central paths. -/
noncomputable def endpointEquivMarginSumCentral (n : ℕ) :
    EndpointPath n ≃ MarginPath n ⊕ CentralPath n where
  toFun D := if h : EndpointMargin D.1 then Sum.inl ⟨D.1, h⟩
    else Sum.inr ⟨D.1, (endpoint_margin_or_central D).resolve_left h⟩
  invFun x := match x with
    | Sum.inl D => ⟨D.1, by
        rw [EndpointNonnegative]
        exact le_trans (by omega : 2 * D.1.card ≤ 2 * (D.1.card + 1)) D.property⟩
    | Sum.inr D => ⟨D.1, centralPath_endpoint D⟩
  left_inv D := by
    dsimp
    by_cases h : EndpointMargin D.1
    · rw [dif_pos h]
    · rw [dif_neg h]
  right_inv x := by
    rcases x with D | D
    · dsimp
      rw [dif_pos D.property]
    · dsimp
      have hnot : ¬ EndpointMargin D.1 := by
        intro hm
        rw [EndpointMargin, D.property] at hm
        omega
      rw [dif_neg hnot]

/-- Central paths are exactly subsets of the `n` locations of cardinality `n/2`. -/
def centralPathEquivPowerset (n : ℕ) :
    CentralPath n ≃ ↥(Finset.univ.powersetCard (n / 2) : Finset (Finset (Fin n))) where
  toFun D := ⟨D.1, by simp [D.property]⟩
  invFun D := ⟨D.1, by simpa using (Finset.mem_powersetCard.mp D.property).2⟩
  left_inv D := by rfl
  right_inv D := by apply Subtype.ext; rfl

/-- The one-dimensional reflection principle: nonnegative meanders of length `n` are counted by
the middle binomial coefficient. -/
theorem card_meanderPath (n : ℕ) :
    Fintype.card (MeanderPath n) = Nat.choose n (n / 2) := by
  let e₁ := endpointEquivMeanderSumBad n
  let e₂ := endpointEquivMarginSumCentral n
  let e₃ := badEndpointEquivMargin n
  have h₁ := Fintype.card_congr e₁
  have h₂ := Fintype.card_congr e₂
  have h₃ := Fintype.card_congr e₃
  simp only [Fintype.card_sum] at h₁ h₂
  have hmc : Fintype.card (MeanderPath n) = Fintype.card (CentralPath n) := by omega
  rw [hmc, Fintype.card_congr (centralPathEquivPowerset n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end

end

/-! ### Upstream module `Research/BallotBounds.lean` -/

/-- The normalized central binomial coefficient at even length. -/
noncomputable def evenCentralMass (k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k

/-- The normalized middle binomial coefficient at arbitrary length. -/
noncomputable def ballotMass (n : ℕ) : ℝ :=
  (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n

lemma evenCentralMass_succ (k : ℕ) :
    evenCentralMass (k + 1) =
      evenCentralMass k * ((2 * (k : ℝ) + 1) / (2 * (k + 1))) := by
  have hrec : ((k + 1) * Nat.centralBinom (k + 1) : ℕ) =
      2 * (2 * k + 1) * Nat.centralBinom k := Nat.succ_mul_centralBinom_succ k
  have hrecR : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast hrec
  norm_num at hrecR
  rw [evenCentralMass, evenCentralMass, pow_succ]
  field_simp
  nlinarith [hrecR]

lemma ratio_sq_lower (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) / (k + 1) ≤ ((2 * (k : ℝ) + 1) / (2 * (k + 1))) ^ 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  field_simp
  nlinarith

/-- A fully elementary Wallis-type lower bound, obtained from the exact central-binomial
recurrence. -/
lemma evenCentralMass_sq_lower_succ (k : ℕ) :
    1 / (4 * ((k + 1 : ℕ) : ℝ)) ≤ evenCentralMass (k + 1) ^ 2 := by
  induction k with
  | zero =>
      norm_num [evenCentralMass, Nat.centralBinom]
  | succ k ih =>
      rw [evenCentralMass_succ]
      have hk : 1 ≤ k + 1 := by omega
      have hratio := ratio_sq_lower (k + 1) hk
      have hid : 1 / (4 * (((k + 1) + 1 : ℕ) : ℝ)) =
          (1 / (4 * (((k + 1 : ℕ)) : ℝ))) *
            (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) := by
        norm_num
        field_simp
      rw [hid]
      calc
        (1 / (4 * (((k + 1 : ℕ)) : ℝ))) *
              (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ≤
            evenCentralMass (k + 1) ^ 2 *
              ((2 * (((k + 1 : ℕ)) : ℝ) + 1) /
                (2 * ((((k + 1 : ℕ)) : ℝ) + 1))) ^ 2 := by
          gcongr
        _ = (evenCentralMass (k + 1) *
              ((2 * (((k + 1 : ℕ)) : ℝ) + 1) /
                (2 * ((((k + 1 : ℕ)) : ℝ) + 1)))) ^ 2 := by ring

lemma evenCentralMass_sq_lower {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ)) ≤ evenCentralMass k ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    evenCentralMass_sq_lower_succ j

lemma ballotMass_even (k : ℕ) : ballotMass (2 * k) = evenCentralMass k := by
  rw [ballotMass, evenCentralMass, Nat.centralBinom_eq_two_mul_choose]
  have hdiv : 2 * k / 2 = k := by omega
  rw [hdiv, pow_mul]
  norm_num

lemma choose_odd_middle_mul (k : ℕ) :
    Nat.choose (2 * k) k * (2 * k + 1) = Nat.choose (2 * k + 1) k * (k + 1) := by
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  simpa only [hsub] using Nat.choose_mul_succ_eq (2 * k) k

lemma ballotMass_odd (k : ℕ) :
    ballotMass (2 * k + 1) =
      evenCentralMass k * ((2 * (k : ℝ) + 1) / (2 * (k + 1))) := by
  have hchoose := choose_odd_middle_mul k
  have hchooseR : (Nat.choose (2 * k) k : ℝ) * (2 * (k : ℝ) + 1) =
      (Nat.choose (2 * k + 1) k : ℝ) * (k + 1) := by
    exact_mod_cast hchoose
  rw [ballotMass, evenCentralMass, Nat.centralBinom_eq_two_mul_choose]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, pow_succ, pow_mul]
  norm_num
  field_simp
  nlinarith

lemma ballotMass_nonneg (n : ℕ) : 0 ≤ ballotMass n := by
  exact div_nonneg (by positivity) (by positivity)

/-- Uniform inverse-linear lower bound for the square of the one-dimensional ballot mass. -/
lemma ballotMass_sq_lower (n : ℕ) :
    1 / (16 * ((n : ℝ) + 1)) ≤ ballotMass n ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ballotMass_even]
    by_cases hk0 : k = 0
    · subst k
      norm_num [evenCentralMass, Nat.centralBinom]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hmain := evenCentralMass_sq_lower hk
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc
        1 / (16 * (((2 * k : ℕ) : ℝ) + 1)) ≤ 1 / (4 * (k : ℝ)) := by
          norm_num
          field_simp
          nlinarith
        _ ≤ evenCentralMass k ^ 2 := hmain
  · rw [ballotMass_odd]
    by_cases hk0 : k = 0
    · subst k
      norm_num [evenCentralMass, Nat.centralBinom]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hmain := evenCentralMass_sq_lower hk
      have hratio : (1 : ℝ) / 4 ≤
          ((2 * (k : ℝ) + 1) / (2 * (k + 1))) ^ 2 := by
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hk1 : (0 : ℝ) < k + 1 := by positivity
        field_simp
        nlinarith
      calc
        1 / (16 * ((((2 * k + 1 : ℕ)) : ℝ) + 1)) ≤
            (1 / (4 * (k : ℝ))) * ((1 : ℝ) / 4) := by
          norm_num
          field_simp
          nlinarith
        _ ≤ evenCentralMass k ^ 2 *
            ((2 * (k : ℝ) + 1) / (2 * (k + 1))) ^ 2 := by
          gcongr
        _ = (evenCentralMass k *
            ((2 * (k : ℝ) + 1) / (2 * (k + 1)))) ^ 2 := by ring

/-- Two one-dimensional meander masses whose lengths sum to `r+s` have a uniform
inverse-linear product lower bound. -/
lemma ballotMass_mul_lower (r s : ℕ) :
    1 / (16 * (((r + s : ℕ) : ℝ) + 1)) ≤ ballotMass r * ballotMass s := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hrs1 : (0 : ℝ) < (r + s : ℕ) + 1 := by positivity
  have hden : ((r : ℝ) + 1) * ((s : ℝ) + 1) ≤
      (((r + s : ℕ) : ℝ) + 1) ^ 2 := by
    norm_num
    nlinarith [mul_nonneg hr0 hs0, sq_nonneg ((r : ℝ) + s)]
  have hsq : (1 / (16 * (((r + s : ℕ) : ℝ) + 1))) ^ 2 ≤
      (ballotMass r * ballotMass s) ^ 2 := by
    calc
      (1 / (16 * (((r + s : ℕ) : ℝ) + 1))) ^ 2 ≤
          (1 / (16 * ((r : ℝ) + 1))) * (1 / (16 * ((s : ℝ) + 1))) := by
        field_simp
        nlinarith
      _ ≤ ballotMass r ^ 2 * ballotMass s ^ 2 := by
        gcongr
        · exact ballotMass_sq_lower r
        · exact ballotMass_sq_lower s
      _ = (ballotMass r * ballotMass s) ^ 2 := by ring
  exact (sq_le_sq₀ (by positivity)
    (mul_nonneg (ballotMass_nonneg r) (ballotMass_nonneg s))).mp hsq

/-! ### Upstream module `Research/AxisBallot.lean` -/

section

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Boolean functions are equivalent to their finite set of `false` locations. -/
def boolFunEquivFinset (α : Type*) [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun f := Finset.univ.filter (fun i ↦ f i = false)
  invFun D i := if i ∈ D then false else true
  left_inv f := by
    funext i
    cases h : f i <;> simp [h]
  right_inv D := by
    ext i
    simp

/-- Restrict a Boolean function to a finite set and its complement. -/
def splitBoolEquiv (α : Type*) [Fintype α] [DecidableEq α] (H : Finset α) :
    (α → Bool) ≃ ((H → Bool) × (↥(Hᶜ) → Bool)) where
  toFun f := (fun i ↦ f i, fun i ↦ f i)
  invFun fg i := if hi : i ∈ H then fg.1 ⟨i, hi⟩ else fg.2 ⟨i, by simpa using hi⟩
  left_inv f := by
    funext i
    by_cases hi : i ∈ H <;> simp [hi]
  right_inv fg := by
    apply Prod.ext <;> funext i
    · simp [i.property]
    · have hi : (i : α) ∉ H := Finset.mem_compl.mp i.property
      simp [hi]

/-- A sign assignment, split by a schedule `H`, is equivalently a pair of down-step sets indexed
in their inherited chronological orders. -/
def scheduleDownEquiv {n : ℕ} (H : Finset (Fin n)) :
    (Fin n → Bool) ≃
      (Finset (Fin H.card) × Finset (Fin (Hᶜ).card)) :=
  (splitBoolEquiv (Fin n) H).trans <|
    Equiv.prodCongr
      ((Equiv.piCongrLeft (fun _ : H ↦ Bool) (H.orderIsoOfFin rfl)).symm.trans
        (boolFunEquivFinset (Fin H.card)))
      ((Equiv.piCongrLeft (fun _ : ↥(Hᶜ) ↦ Bool) ((Hᶜ).orderIsoOfFin rfl)).symm.trans
        (boolFunEquivFinset (Fin (Hᶜ).card)))

/-- The increasing enumeration has exactly `j` schedule locations strictly before its `j`th
location. -/
lemma card_filter_lt_orderEmb {n : ℕ} (H : Finset (Fin n)) (j : Fin H.card) :
    (H.filter (fun x ↦ x < H.orderEmbOfFin rfl j)).card = j.val := by
  let e := H.orderEmbOfFin rfl
  have heq : Finset.image e (Finset.Iio j) =
      H.filter (fun x ↦ x < e j) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem H rfl k, e.strictMono hk⟩
    · rintro ⟨hxH, hxlt⟩
      let k : Fin H.card := (H.orderIsoOfFin rfl).symm ⟨x, hxH⟩
      have happ := (H.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxH⟩
      have hklt : k < j := by
        apply (H.orderIsoOfFin rfl).lt_iff_lt.mp
        rw [happ]
        exact hxlt
      refine ⟨k, hklt, ?_⟩
      exact congrArg Subtype.val happ
  rw [← heq, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

lemma orderEmb_val_lt_iff_rank_lt {n : ℕ} (H : Finset (Fin n)) (t : ℕ)
    (j : Fin H.card) :
    (H.orderEmbOfFin rfl j).val < t ↔
      j.val < (H.filter (fun x ↦ x.val < t)).card := by
  let e := H.orderEmbOfFin rfl
  let L := H.filter (fun x ↦ x < e j)
  let B := H.filter (fun x ↦ x.val < t)
  change (e j).val < t ↔ j.val < B.card
  have hLcard : L.card = j.val := by simpa [L, e] using card_filter_lt_orderEmb H j
  constructor
  · intro hjt
    have hsub : insert (e j) L ⊆ B := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxL
      · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem H rfl j, hjt⟩
      · have hx' := Finset.mem_filter.mp hxL
        exact Finset.mem_filter.mpr ⟨hx'.1, lt_trans hx'.2 hjt⟩
    have hnot : e j ∉ L := by simp [L]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hLcard] at hc
    exact hc
  · intro hj
    by_contra hnot
    have htle : t ≤ (e j).val := by omega
    have hsub : B ⊆ L := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx'.1, by
        change x.val < (e j).val
        omega⟩
    have hc := Finset.card_le_card hsub
    rw [hLcard] at hc
    omega

/-- Down-step set of the sign sequence compressed to schedule positions `A`. -/
def compressedDown {n : ℕ} (A : Finset (Fin n)) (S : Fin n → Bool) :
    Finset (Fin A.card) :=
  Finset.univ.filter (fun j ↦ S (A.orderEmbOfFin rfl j) = false)

@[simp] lemma mem_compressedDown {n : ℕ} (A : Finset (Fin n)) (S : Fin n → Bool)
    (j : Fin A.card) :
    j ∈ compressedDown A S ↔ S (A.orderEmbOfFin rfl j) = false := by
  simp [compressedDown]

/-- The compressed prefix down count equals the down count among schedule locations before global
time `t`. -/
lemma downPrefix_compressedDown {n : ℕ} (A : Finset (Fin n)) (S : Fin n → Bool)
    (t : ℕ) :
    downPrefix (compressedDown A S) (A.filter (fun x ↦ x.val < t)).card =
      ((A.filter (fun x ↦ x.val < t)).filter (fun x ↦ S x = false)).card := by
  let B := A.filter (fun x ↦ x.val < t)
  let q := B.card
  let e := A.orderEmbOfFin rfl
  let U := compressedDown A S ∩ pathPrefix A.card q
  let V := B.filter (fun x ↦ S x = false)
  have heq : Finset.image e U = V := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hjU, rfl⟩
      have hj := Finset.mem_inter.mp hjU
      have hjfalse : S (e j) = false := by simpa [e] using hj.1
      have hjrank : j.val < q := by simpa [U] using hj.2
      have hjtime : (e j).val < t := by
        apply (orderEmb_val_lt_iff_rank_lt A t j).mpr
        exact hjrank
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A rfl j, hjtime⟩, hjfalse⟩
    · intro hxV
      have hx := Finset.mem_filter.mp hxV
      have hxB := Finset.mem_filter.mp hx.1
      let j : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxB.1⟩
      have happ := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxB.1⟩
      have hjrank : j.val < q := by
        apply (orderEmb_val_lt_iff_rank_lt A t j).mp
        rw [show e j = x from congrArg Subtype.val happ]
        exact hxB.2
      refine ⟨j, ?_, congrArg Subtype.val happ⟩
      apply Finset.mem_inter.mpr
      constructor
      · apply (mem_compressedDown A S j).mpr
        rw [show e j = x from congrArg Subtype.val happ]
        exact hx.2
      · exact mem_pathPrefix.mpr hjrank
  have hc := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ e.injective] at hc
  simpa [downPrefix, B, q, U, V] using hc

@[simp] lemma mem_scheduleDownEquiv_fst {n : ℕ} (H : Finset (Fin n))
    (S : Fin n → Bool) (i : Fin H.card) :
    i ∈ (scheduleDownEquiv H S).1 ↔ S (H.orderEmbOfFin rfl i) = false := by
  simp [scheduleDownEquiv, splitBoolEquiv, boolFunEquivFinset]

@[simp] lemma mem_scheduleDownEquiv_snd {n : ℕ} (H : Finset (Fin n))
    (S : Fin n → Bool) (i : Fin (Hᶜ).card) :
    i ∈ (scheduleDownEquiv H S).2 ↔ S ((Hᶜ).orderEmbOfFin rfl i) = false := by
  simp [scheduleDownEquiv, splitBoolEquiv, boolFunEquivFinset]

lemma scheduleDownEquiv_fst_eq {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) :
    (scheduleDownEquiv H S).1 = compressedDown H S := by
  ext i
  simp

lemma scheduleDownEquiv_snd_eq {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) :
    (scheduleDownEquiv H S).2 = compressedDown Hᶜ S := by
  ext i
  simp

/-- For a fixed horizontal/vertical schedule, both compressed coordinate walks stay nonnegative. -/
def AxisGood {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) : Prop :=
  IsMeander (scheduleDownEquiv H S).1 ∧ IsMeander (scheduleDownEquiv H S).2

lemma AxisGood.horizontal_prefix {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : AxisGood H S) (t : ℕ) :
    2 * ((H.filter (fun x ↦ x.val < t)).filter (fun x ↦ S x = false)).card ≤
      (H.filter (fun x ↦ x.val < t)).card := by
  let q := (H.filter (fun x ↦ x.val < t)).card
  have hq : q ≤ H.card := Finset.card_filter_le _ _
  have hm := h.1 q hq
  rw [scheduleDownEquiv_fst_eq, downPrefix_compressedDown] at hm
  exact hm

lemma AxisGood.vertical_prefix {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : AxisGood H S) (t : ℕ) :
    2 * (((Hᶜ).filter (fun x ↦ x.val < t)).filter (fun x ↦ S x = false)).card ≤
      ((Hᶜ).filter (fun x ↦ x.val < t)).card := by
  let q := ((Hᶜ).filter (fun x ↦ x.val < t)).card
  have hq : q ≤ (Hᶜ).card := Finset.card_filter_le _ _
  have hm := h.2 q hq
  rw [scheduleDownEquiv_snd_eq, downPrefix_compressedDown] at hm
  exact hm

/-- The good sign assignments in a fixed schedule factor exactly into two one-dimensional
meanders. -/
noncomputable def goodSignsEquivMeanders {n : ℕ} (H : Finset (Fin n)) :
    {S : Fin n → Bool // AxisGood H S} ≃
      MeanderPath H.card × MeanderPath (Hᶜ).card where
  toFun S := (⟨(scheduleDownEquiv H S.1).1, S.property.1⟩,
    ⟨(scheduleDownEquiv H S.1).2, S.property.2⟩)
  invFun D := ⟨(scheduleDownEquiv H).symm (D.1.1, D.2.1), by
    rw [AxisGood, (scheduleDownEquiv H).apply_symm_apply]
    exact ⟨D.1.property, D.2.property⟩⟩
  left_inv S := by
    apply Subtype.ext
    exact (scheduleDownEquiv H).symm_apply_apply S.1
  right_inv D := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((scheduleDownEquiv H).apply_symm_apply (D.1.1, D.2.1))
    · exact congrArg Prod.snd ((scheduleDownEquiv H).apply_symm_apply (D.1.1, D.2.1))

lemma card_goodSigns {n : ℕ} (H : Finset (Fin n)) :
    Fintype.card {S : Fin n → Bool // AxisGood H S} =
      Nat.choose H.card (H.card / 2) * Nat.choose (Hᶜ).card ((Hᶜ).card / 2) := by
  rw [Fintype.card_congr (goodSignsEquivMeanders H), Fintype.card_prod,
    card_meanderPath, card_meanderPath]

lemma card_schedule_add_compl {n : ℕ} (H : Finset (Fin n)) : H.card + (Hᶜ).card = n := by
  have hle : H.card ≤ n := by simpa using Finset.card_le_univ H
  rw [Finset.card_compl, Fintype.card_fin]
  omega

lemma card_goodSigns_ratio {n : ℕ} (H : Finset (Fin n)) :
    (Fintype.card {S : Fin n → Bool // AxisGood H S} : ℝ) / (2 : ℝ) ^ n =
      ballotMass H.card * ballotMass (Hᶜ).card := by
  rw [card_goodSigns, ballotMass, ballotMass]
  push_cast
  have hp : (2 : ℝ) ^ H.card * (2 : ℝ) ^ (Hᶜ).card = (2 : ℝ) ^ n := by
    rw [← pow_add, card_schedule_add_compl H]
  rw (occs := .pos [1]) [← hp]
  ring

lemma card_goodSigns_ratio_lower {n : ℕ} (H : Finset (Fin n)) :
    1 / (16 * ((n : ℝ) + 1)) ≤
      (Fintype.card {S : Fin n → Bool // AxisGood H S} : ℝ) / (2 : ℝ) ^ n := by
  rw [card_goodSigns_ratio]
  convert ballotMass_mul_lower H.card (Hᶜ).card using 1
  rw [card_schedule_add_compl]

/-- All good schedule/sign pairs of a fixed total length. -/
abbrev AxisGoodPath (n : ℕ) :=
  {p : Finset (Fin n) × (Fin n → Bool) // AxisGood p.1 p.2}

/-- Separate a good path into its schedule and its good sign assignment. -/
def axisGoodEquivSigma (n : ℕ) :
    AxisGoodPath n ≃ Σ H : Finset (Fin n), {S : Fin n → Bool // AxisGood H S} where
  toFun p := ⟨p.1.1, p.1.2, p.property⟩
  invFun p := ⟨(p.1, p.2.1), p.2.property⟩
  left_inv p := by rfl
  right_inv p := by cases p; rfl

lemma card_axisGoodPath (n : ℕ) :
    Fintype.card (AxisGoodPath n) =
      ∑ H : Finset (Fin n), Fintype.card {S : Fin n → Bool // AxisGood H S} := by
  rw [Fintype.card_congr (axisGoodEquivSigma n), Fintype.card_sigma]

/-- A uniformly chosen schedule/sign axis walk stays in the quadrant with probability at least an
absolute constant times `1/(n+1)`. -/
lemma card_axisGoodPath_ratio_lower (n : ℕ) :
    1 / (16 * ((n : ℝ) + 1)) ≤
      (Fintype.card (AxisGoodPath n) : ℝ) / (4 : ℝ) ^ n := by
  let c : ℝ := 1 / (16 * ((n : ℝ) + 1))
  let P : ℝ := (2 : ℝ) ^ n
  have hpoint (H : Finset (Fin n)) : c ≤
      (Fintype.card {S : Fin n → Bool // AxisGood H S} : ℝ) / P :=
    card_goodSigns_ratio_lower H
  have hsum : (∑ H : Finset (Fin n), c) ≤
      ∑ H : Finset (Fin n),
        (Fintype.card {S : Fin n → Bool // AxisGood H S} : ℝ) / P := by
    exact Finset.sum_le_sum fun H hH ↦ hpoint H
  have hschedules : Fintype.card (Finset (Fin n)) = 2 ^ n := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hcard : (Fintype.card (AxisGoodPath n) : ℝ) =
      ∑ H : Finset (Fin n),
        (Fintype.card {S : Fin n → Bool // AxisGood H S} : ℝ) := by
    exact_mod_cast card_axisGoodPath n
  have hsum' : P * c ≤ (Fintype.card (AxisGoodPath n) : ℝ) / P := by
    rw [Finset.sum_const, Finset.card_univ, hschedules, nsmul_eq_mul] at hsum
    push_cast at hsum
    rw [← Finset.sum_div, ← hcard] at hsum
    simpa [P, mul_comm] using hsum
  have hP : 0 < P := by positivity
  have hp4 : (4 : ℝ) ^ n = P * P := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  change c ≤ (Fintype.card (AxisGoodPath n) : ℝ) / (4 : ℝ) ^ n
  rw [hp4]
  calc
    c = (P * c) / P := by field_simp
    _ ≤ ((Fintype.card (AxisGoodPath n) : ℝ) / P) / P := by
      exact div_le_div_of_nonneg_right hsum' hP.le
    _ = (Fintype.card (AxisGoodPath n) : ℝ) / (P * P) := by ring

end

/-! ### Upstream module `Research/Definitions.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology unitInterval

/-- The parameter `1/2` as an element of the unit interval. -/
noncomputable def half : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩

/-- One fair coin, represented by a Boolean.  `true` will encode `+1`. -/
noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false half

/-- The law of an infinite sequence of independent fair coins. -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

/-- Turn a Boolean coin into a real Rademacher sign. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The degree-`n` Littlewood polynomial associated with an infinite sign sequence. -/
noncomputable def littlewoodPolynomial (ω : ℕ → Bool) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (sign (ω k))

/-- Number of distinct real roots of the degree-`n` Littlewood polynomial. -/
noncomputable def realRootCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ)

/-- The assertion asked about in Erdős Problem 521.

The first few values at `n = 0, 1` are immaterial to the limit; Lean's totalized division and
logarithm make the displayed sequence defined there as well. -/
def Claim : Prop :=
  ∀ᵐ ω ∂rademacherMeasure,
    Tendsto (fun n : ℕ ↦ (realRootCount ω n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((2 : ℝ) / Real.pi))

end

/-! ### Upstream module `Research/FairPrefix.lean` -/

section
open _root_.MeasureTheory _root_.ProbabilityTheory
section

local instance fairCoin_isProbabilityMeasure_prefix : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

/-- Each atom of the fair Boolean law has real mass `1/2`. -/
lemma fairCoin_real_singleton (b : Bool) : fairCoin.real {b} = (1 : ℝ) / 2 := by
  cases b <;> simp [fairCoin, half] <;> norm_num

/-- Each atom of the fair Boolean law has `ENNReal` mass `2⁻¹`. -/
lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ENNReal)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simpa [Measure.real] using fairCoin_real_singleton b

/-- A finite product of fair Boolean laws is the uniform law on Boolean functions. -/
lemma pi_fairCoin_eq_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι ↦ fairCoin) =
      (PMF.uniformOfFintype (ι → Bool)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton]
  simp only [fairCoin_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  · rw [Nat.cast_pow]
    exact (@ENNReal.inv_pow (2 : ENNReal) (Fintype.card ι)).symm
  · measurability

/-- Exact cardinality formula for every event depending on a finite set of fair coordinates. -/
lemma rademacherMeasure_prefix_preimage (S : Finset ℕ) (E : Set (S → Bool)) :
    rademacherMeasure ((fun (ω : ℕ → Bool) (i : S) ↦ ω i) ⁻¹' E) =
      (E.ncard : ENNReal) / (2 ^ S.card : ℕ) := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  rw [← Measure.map_apply (by fun_prop) hE]
  unfold rademacherMeasure
  change (Measure.map S.restrict (Measure.infinitePi (fun _ : ℕ ↦ fairCoin))) E = _
  rw [Measure.infinitePi_map_restrict, pi_fairCoin_eq_uniform]
  rw [PMF.toMeasure_uniformOfFintype_apply E hE]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [Set.fintypeCard_eq_ncard]

end

end

/-! ### Upstream module `Research/ConeRecords.lean` -/

/-- The closed planar cone used in the record argument: `(u,v)` lies in it iff `u ≥ |v|`. -/
def InCone (z : ℝ × ℝ) : Prop := |z.2| ≤ z.1

lemma InCone.add {z w : ℝ × ℝ} (hz : InCone z) (hw : InCone w) : InCone (z + w) := by
  rw [InCone] at hz hw ⊢
  dsimp only [Prod.fst_add, Prod.snd_add]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

/-- Walk position after the first `n` increments (so `walk z 0 = 0`). -/
def walk (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  ∑ i ∈ Finset.range n, z i

/-- Time `n` is a cone record when every suffix ending at `n` lies in the cone. -/
def IsConeRecord (z : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ k < n, InCone (walk z n - walk z k)

/-- Only the suffixes beginning at or after time `a` are tested at time `b`. -/
def IsConeRecordAfter (z : ℕ → ℝ × ℝ) (a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → InCone (walk z b - walk z k)

/-- Exact deterministic record decomposition.  Once `a` is a cone record, checking that `b` is
a cone record only requires the fresh suffixes beginning at or after `a`. -/
lemma cone_record_decomposition (z : ℕ → ℝ × ℝ) {a b : ℕ} (hab : a < b) :
    IsConeRecord z a ∧ IsConeRecordAfter z a b ↔
      IsConeRecord z a ∧ IsConeRecord z b := by
  constructor
  · rintro ⟨ha, hbFresh⟩
    refine ⟨ha, ?_⟩
    intro k hkb
    by_cases hka : k < a
    · have hba := hbFresh a le_rfl hab
      have hak := ha k hka
      have hid : walk z b - walk z k =
          (walk z b - walk z a) + (walk z a - walk z k) := by
        abel
      rw [hid]
      exact hba.add hak
    · exact hbFresh k (Nat.le_of_not_gt hka) hkb
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    intro k hka hkb
    exact hb k hkb

/-! ### Upstream module `Research/ConeAbel.lean` -/

/-- Sum of the first `r + 1` terms of a real sequence. -/
def prefixSum (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), c i

/-- Finite Abel summation, in the form needed for the cone criterion. -/
lemma abel_sum_identity (c : ℕ → ℝ) (y : ℝ) : ∀ m : ℕ,
    (∑ i ∈ Finset.range (m + 1), c i * y ^ i) =
      (1 - y) * (∑ r ∈ Finset.range m, prefixSum c r * y ^ r) +
        prefixSum c m * y ^ m := by
  intro m
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [prefixSum, Finset.sum_range_succ]
      ring

/-- Nonnegative prefix sums give a nonnegative power sum on `[0,1]`. -/
lemma sum_mul_pow_nonneg_of_prefixSum_nonneg (c : ℕ → ℝ) {y : ℝ} {m : ℕ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hprefix : ∀ r ≤ m, 0 ≤ prefixSum c r) :
    0 ≤ ∑ i ∈ Finset.range (m + 1), c i * y ^ i := by
  rw [abel_sum_identity]
  have hsum : 0 ≤ ∑ r ∈ Finset.range m, prefixSum c r * y ^ r :=
    Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hprefix r (Finset.mem_range.mp hr).le) (pow_nonneg hy0 _)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hsum)
    (mul_nonneg (hprefix m le_rfl) (pow_nonneg hy0 _))

/-- If a prefix sum is positive, Abel summation makes the power sum strictly positive in `(0,1)`. -/
lemma sum_mul_pow_pos_of_prefixSum_nonneg (c : ℕ → ℝ) {y : ℝ} {m : ℕ}
    (hy0 : 0 < y) (hy1 : y < 1) (hprefix : ∀ r ≤ m, 0 ≤ prefixSum c r)
    (hstrict : ∃ r ≤ m, 0 < prefixSum c r) :
    0 < ∑ i ∈ Finset.range (m + 1), c i * y ^ i := by
  rw [abel_sum_identity]
  obtain ⟨r, hrm, hr⟩ := hstrict
  by_cases hreq : r = m
  · subst r
    have hlast : 0 < prefixSum c m * y ^ m := mul_pos hr (pow_pos hy0 _)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hy1.le)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hprefix i (Finset.mem_range.mp hi).le)
        (pow_nonneg hy0.le _))) hlast
  · have hrlt : r < m := lt_of_le_of_ne hrm hreq
    have hterm : 0 < prefixSum c r * y ^ r := mul_pos hr (pow_pos hy0 _)
    have hsum : 0 < ∑ i ∈ Finset.range m, prefixSum c i * y ^ i :=
      Finset.sum_pos' (fun i hi ↦ mul_nonneg (hprefix i (Finset.mem_range.mp hi).le)
        (pow_nonneg hy0.le _)) ⟨r, Finset.mem_range.mpr hrlt, hterm⟩
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hy1) hsum)
      (mul_nonneg (hprefix m le_rfl) (pow_nonneg hy0.le _))

/-- The zeroth prefix sum is the zeroth coefficient. -/
@[simp] lemma prefixSum_zero (c : ℕ → ℝ) : prefixSum c 0 = c 0 := by
  simp [prefixSum]

/-- Successive prefix sums differ by the new coefficient. -/
lemma prefixSum_succ (c : ℕ → ℝ) (r : ℕ) :
    prefixSum c (r + 1) = prefixSum c r + c (r + 1) := by
  simp [prefixSum, Finset.sum_range_succ]

private lemma exists_strict_prefix_of_pair_ne_zero (e o : ℕ → ℝ) {m : ℕ}
    (hplus : ∀ r ≤ m, 0 ≤ prefixSum (fun i ↦ e i + o i) r)
    (hminus : ∀ r ≤ m, 0 ≤ prefixSum (fun i ↦ e i - o i) r)
    (hne : ∃ i ≤ m, e i ≠ 0 ∨ o i ≠ 0) :
    (∃ r ≤ m, 0 < prefixSum (fun i ↦ e i + o i) r) ∨
      (∃ r ≤ m, 0 < prefixSum (fun i ↦ e i - o i) r) := by
  by_contra hstrict
  push_neg at hstrict
  obtain ⟨i, him, hei | hoi⟩ := hne
  · have hp (r : ℕ) (hr : r ≤ m) : prefixSum (fun j ↦ e j + o j) r = 0 :=
      le_antisymm (hstrict.1 r hr) (hplus r hr)
    have hm (r : ℕ) (hr : r ≤ m) : prefixSum (fun j ↦ e j - o j) r = 0 :=
      le_antisymm (hstrict.2 r hr) (hminus r hr)
    cases i with
    | zero =>
        have hp0 := hp 0 him
        have hm0 := hm 0 him
        simp only [prefixSum_zero] at hp0 hm0
        exact hei (by linarith)
    | succ r =>
        have hrm : r ≤ m := le_trans (Nat.le_succ r) him
        have hpNew := hp (r + 1) him
        have hpOld := hp r hrm
        have hmNew := hm (r + 1) him
        have hmOld := hm r hrm
        rw [prefixSum_succ] at hpNew hmNew
        exact hei (by linarith)
  · have hp (r : ℕ) (hr : r ≤ m) : prefixSum (fun j ↦ e j + o j) r = 0 :=
      le_antisymm (hstrict.1 r hr) (hplus r hr)
    have hm (r : ℕ) (hr : r ≤ m) : prefixSum (fun j ↦ e j - o j) r = 0 :=
      le_antisymm (hstrict.2 r hr) (hminus r hr)
    cases i with
    | zero =>
        have hp0 := hp 0 him
        have hm0 := hm 0 him
        simp only [prefixSum_zero] at hp0 hm0
        exact hoi (by linarith)
    | succ r =>
        have hrm : r ≤ m := le_trans (Nat.le_succ r) him
        have hpNew := hp (r + 1) him
        have hpOld := hp r hrm
        have hmNew := hm (r + 1) him
        have hmOld := hm r hrm
        rw [prefixSum_succ] at hpNew hmNew
        exact hoi (by linarith)

/-- Paired Abel criterion in a form that directly evaluates the polynomial.
If every prefix sum of `e+o` and `e-o` is nonnegative and some coefficient pair is nonzero,
then the paired polynomial is positive at every `x` with `0 < |x| < 1`. -/
lemma abel_pair_pos (e o : ℕ → ℝ) {m : ℕ} {x : ℝ}
    (hx0 : 0 < |x|) (hx1 : |x| < 1)
    (hplus : ∀ r ≤ m, 0 ≤ prefixSum (fun i ↦ e i + o i) r)
    (hminus : ∀ r ≤ m, 0 ≤ prefixSum (fun i ↦ e i - o i) r)
    (hne : ∃ i ≤ m, e i ≠ 0 ∨ o i ≠ 0) :
    0 < ∑ i ∈ Finset.range (m + 1), (e i + x * o i) * (x ^ 2) ^ i := by
  have hy0 : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx0)
  have hy1 : x ^ 2 < 1 := by
    have := (sq_lt_sq).mpr (show |x| < |(1 : ℝ)| by simpa using hx1)
    norm_num at this ⊢
    exact this
  have hp0 := sum_mul_pow_nonneg_of_prefixSum_nonneg (fun i ↦ e i + o i)
    hy0.le hy1.le hplus
  have hm0 := sum_mul_pow_nonneg_of_prefixSum_nonneg (fun i ↦ e i - o i)
    hy0.le hy1.le hminus
  obtain hp | hm := exists_strict_prefix_of_pair_ne_zero e o hplus hminus hne
  · have hp' := sum_mul_pow_pos_of_prefixSum_nonneg (fun i ↦ e i + o i)
      hy0 hy1 hplus hp
    have hwplus : 0 < (1 + x) / 2 :=
      div_pos (by linarith [neg_lt_of_abs_lt hx1]) (by norm_num)
    have hwminus : 0 ≤ (1 - x) / 2 :=
      (div_pos (by linarith [lt_of_abs_lt hx1]) (by norm_num)).le
    have hcomb : 0 < (1 + x) / 2 *
          (∑ i ∈ Finset.range (m + 1), (e i + o i) * (x ^ 2) ^ i) +
        (1 - x) / 2 *
          (∑ i ∈ Finset.range (m + 1), (e i - o i) * (x ^ 2) ^ i) :=
      add_pos_of_pos_of_nonneg (mul_pos hwplus hp') (mul_nonneg hwminus hm0)
    convert hcomb using 1 <;>
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i hi <;> ring
  · have hm' := sum_mul_pow_pos_of_prefixSum_nonneg (fun i ↦ e i - o i)
      hy0 hy1 hminus hm
    have hwplus : 0 ≤ (1 + x) / 2 :=
      (div_pos (by linarith [neg_lt_of_abs_lt hx1]) (by norm_num)).le
    have hwminus : 0 < (1 - x) / 2 :=
      div_pos (by linarith [lt_of_abs_lt hx1]) (by norm_num)
    have hcomb : 0 < (1 + x) / 2 *
          (∑ i ∈ Finset.range (m + 1), (e i + o i) * (x ^ 2) ^ i) +
        (1 - x) / 2 *
          (∑ i ∈ Finset.range (m + 1), (e i - o i) * (x ^ 2) ^ i) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hwplus hp0) (mul_pos hwminus hm')
    convert hcomb using 1 <;>
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i hi <;> ring

/-- The cone formulation of the paired Abel criterion (`u ≥ |v|`). -/
lemma abel_cone_criterion (e o : ℕ → ℝ) {m : ℕ} {x : ℝ}
    (hx0 : 0 < |x|) (hx1 : |x| < 1)
    (hcone : ∀ r ≤ m, |prefixSum o r| ≤ prefixSum e r)
    (hne : ∃ i ≤ m, e i ≠ 0 ∨ o i ≠ 0) :
    0 < ∑ i ∈ Finset.range (m + 1), (e i + x * o i) * (x ^ 2) ^ i := by
  apply abel_pair_pos e o hx0 hx1
  · intro r hr
    have h := hcone r hr
    rw [prefixSum]
    simp only [Finset.sum_add_distrib]
    rw [← prefixSum, ← prefixSum]
    linarith [(abs_le.mp h).1]
  · intro r hr
    have h := hcone r hr
    rw [prefixSum]
    simp only [Finset.sum_sub_distrib]
    rw [← prefixSum, ← prefixSum]
    exact sub_nonneg.mpr (le_trans (le_abs_self _) h)
  · exact hne

/-! ### Upstream module `Research/ConePolynomial.lean` -/

/-- Split a sum of even length into its even- and odd-indexed terms. -/
lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ n : ℕ,
    (∑ j ∈ Finset.range (2 * n), f j) =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp [add_assoc]

/-- Evaluation of an odd-length reflected polynomial, grouped into even/odd coefficient pairs. -/
lemma eval_reflect_odd_eq_pair_sum (p : Polynomial ℝ) (m : ℕ) (x : ℝ)
    (hdeg : p.natDegree ≤ 2 * m + 1) :
    (p.reflect (2 * m + 1)).eval x =
      ∑ i ∈ Finset.range (m + 1),
        (p.coeff (2 * m + 1 - 2 * i) + x * p.coeff (2 * m - 2 * i)) * (x ^ 2) ^ i := by
  have hrefdeg : (p.reflect (2 * m + 1)).natDegree < 2 * (m + 1) := by
    apply lt_of_le_of_lt Polynomial.natDegree_reflect_le
    simp only [max_eq_left hdeg]
    omega
  rw [Polynomial.eval_eq_sum_range' hrefdeg]
  rw [sum_range_even_odd]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < m + 1 := Finset.mem_range.mp hi
  have him : i ≤ m := by omega
  have hsub : 2 * m + 1 - (2 * i + 1) = 2 * m - 2 * i := by omega
  have heven : x ^ (2 * i) = (x ^ 2) ^ i := by rw [pow_mul]
  have hodd : x ^ (2 * i + 1) = x * (x ^ 2) ^ i := by
    rw [pow_add, heven, pow_one]
    ring
  rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect]
  rw [Polynomial.revAt_le (by omega : 2 * i ≤ 2 * m + 1)]
  rw [Polynomial.revAt_le (by omega : 2 * i + 1 ≤ 2 * m + 1)]
  rw [hsub, heven, hodd]
  ring

/-- Polynomial form of the Abel cone obstruction: a reflected polynomial whose paired prefix
sums lie in `u ≥ |v|` has no nonzero root in `(-1,1)`. -/
lemma eval_reflect_odd_pos_of_cone (p : Polynomial ℝ) (m : ℕ) {x : ℝ}
    (hdeg : p.natDegree ≤ 2 * m + 1)
    (hx0 : 0 < |x|) (hx1 : |x| < 1)
    (hcone : ∀ r ≤ m,
      |prefixSum (fun i ↦ p.coeff (2 * m - 2 * i)) r| ≤
        prefixSum (fun i ↦ p.coeff (2 * m + 1 - 2 * i)) r)
    (hne : ∃ i ≤ m,
      p.coeff (2 * m + 1 - 2 * i) ≠ 0 ∨ p.coeff (2 * m - 2 * i) ≠ 0) :
    0 < (p.reflect (2 * m + 1)).eval x := by
  rw [eval_reflect_odd_eq_pair_sum p m x hdeg]
  exact abel_cone_criterion
    (fun i ↦ p.coeff (2 * m + 1 - 2 * i))
    (fun i ↦ p.coeff (2 * m - 2 * i)) hx0 hx1 hcone hne

/-! ### Upstream module `Research/ConeRecord.lean` -/

@[simp] lemma sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> simp [sign]

/-- Coefficients of the finite Littlewood polynomial are the chosen signs through degree `n`. -/
lemma littlewoodPolynomial_coeff (ω : ℕ → Bool) (n k : ℕ) :
    (littlewoodPolynomial ω n).coeff k = if k ≤ n then sign (ω k) else 0 := by
  classical
  simp [littlewoodPolynomial, Polynomial.coeff_monomial]

lemma littlewoodPolynomial_natDegree_le (ω : ℕ → Bool) (n : ℕ) :
    (littlewoodPolynomial ω n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [littlewoodPolynomial_coeff]
  simp [Nat.not_le.mpr hk]

/-- The suffix-cone condition at odd degree `2m+1`.  It says that every terminal block of
coefficient pairs lies in the cone `u ≥ |v|`. -/
def SuffixCone (ω : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ r ≤ m,
    |prefixSum (fun i ↦ sign (ω (2 * m - 2 * i))) r| ≤
      prefixSum (fun i ↦ sign (ω (2 * m + 1 - 2 * i))) r

/-- A suffix-cone event forces the reflected odd-degree Littlewood polynomial to be positive
throughout the punctured interval `(-1,1)`. -/
lemma SuffixCone.reflect_eval_pos {ω : ℕ → Bool} {m : ℕ} (hcone : SuffixCone ω m)
    {x : ℝ} (hx0 : 0 < |x|) (hx1 : |x| < 1) :
    0 < ((littlewoodPolynomial ω (2 * m + 1)).reflect (2 * m + 1)).eval x := by
  apply eval_reflect_odd_pos_of_cone (littlewoodPolynomial ω (2 * m + 1)) m
    (littlewoodPolynomial_natDegree_le _ _) hx0 hx1
  · intro r hr
    have h1 (i : ℕ) : 2 * m - 2 * i ≤ 2 * m + 1 :=
      (Nat.sub_le _ _).trans (by omega)
    have h2 (i : ℕ) : 2 * m + 1 - 2 * i ≤ 2 * m + 1 := Nat.sub_le _ _
    simpa only [littlewoodPolynomial_coeff, if_pos (h1 _), if_pos (h2 _)] using hcone r hr
  · exact ⟨0, Nat.zero_le _, Or.inl (by simp [littlewoodPolynomial_coeff])⟩

/-- Therefore a suffix-cone Littlewood polynomial has no real roots outside `[-1,1]`. -/
lemma SuffixCone.no_exterior_root {ω : ℕ → Bool} {m : ℕ} (hcone : SuffixCone ω m)
    {y : ℝ} (hy : 1 < |y|) :
    (littlewoodPolynomial ω (2 * m + 1)).eval y ≠ 0 := by
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    norm_num at hy
  letI : Invertible y := invertibleOfNonzero hy0
  have hx0 : 0 < |y⁻¹| := abs_pos.mpr (inv_ne_zero hy0)
  have hx1 : |y⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hy
  have href := hcone.reflect_eval_pos hx0 hx1
  have hiff := Polynomial.eval₂_reflect_eq_zero_iff (RingHom.id ℝ) y (2 * m + 1)
    (littlewoodPolynomial ω (2 * m + 1)) (littlewoodPolynomial_natDegree_le _ _)
  intro hp
  apply ne_of_gt href
  apply hiff.mpr
  simpa using hp

/-! ### Upstream module `Research/RademacherRecords.lean` -/

/-- The planar increment formed from one consecutive pair of Rademacher coefficients. -/
def rademacherIncrement (ω : ℕ → Bool) (i : ℕ) : ℝ × ℝ :=
  (sign (ω (2 * i + 1)), sign (ω (2 * i)))

/-- A walk displacement is exactly the corresponding reversed suffix sum. -/
lemma walk_sub_eq_reverse_suffix (z : ℕ → ℝ × ℝ) {m r : ℕ} (hrm : r ≤ m) :
    walk z (m + 1) - walk z (m - r) =
      ∑ i ∈ Finset.range (r + 1), z (m - i) := by
  rw [walk, walk, ← Finset.sum_Ico_eq_sub z (by omega : m - r ≤ m + 1)]
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : m + 1 - (m - r) = r + 1 := by omega
  rw [hlen]
  rw [← Finset.sum_range_reflect (fun i ↦ z (m - i)) (r + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < r + 1 := Finset.mem_range.mp hi
  have hir : i ≤ r := by omega
  congr 1
  omega

/-- Every planar cone record gives exactly the coefficient suffix-cone condition used in F-002. -/
lemma coneRecord_implies_suffixCone {ω : ℕ → Bool} {m : ℕ}
    (hrec : IsConeRecord (rademacherIncrement ω) (m + 1)) : SuffixCone ω m := by
  intro r hrm
  have hk : m - r < m + 1 := by omega
  have h := hrec (m - r) hk
  rw [walk_sub_eq_reverse_suffix _ hrm] at h
  rw [InCone] at h
  change |(AddMonoidHom.snd ℝ ℝ)
      (∑ i ∈ Finset.range (r + 1), rademacherIncrement ω (m - i))| ≤
    (AddMonoidHom.fst ℝ ℝ)
      (∑ i ∈ Finset.range (r + 1), rademacherIncrement ω (m - i)) at h
  rw [map_sum, map_sum] at h
  change |∑ i ∈ Finset.range (r + 1), sign (ω (2 * (m - i)))| ≤
    ∑ i ∈ Finset.range (r + 1), sign (ω (2 * (m - i) + 1)) at h
  have heven : (∑ i ∈ Finset.range (r + 1), sign (ω (2 * m - 2 * i))) =
      ∑ i ∈ Finset.range (r + 1), sign (ω (2 * (m - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < r + 1 := Finset.mem_range.mp hi
    have hir : i ≤ r := by omega
    congr 2
    omega
  have hodd : (∑ i ∈ Finset.range (r + 1), sign (ω (2 * m + 1 - 2 * i))) =
      ∑ i ∈ Finset.range (r + 1), sign (ω (2 * (m - i) + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < r + 1 := Finset.mem_range.mp hi
    have hir : i ≤ r := by omega
    congr 2
    omega
  rw [prefixSum, prefixSum, heven, hodd]
  exact h

/-- Hence a cone-record time of the paired Rademacher walk produces an odd-degree Littlewood
polynomial with no exterior real root. -/
lemma coneRecord_no_exterior_root {ω : ℕ → Bool} {m : ℕ}
    (hrec : IsConeRecord (rademacherIncrement ω) (m + 1))
    {y : ℝ} (hy : 1 < |y|) :
    (littlewoodPolynomial ω (2 * m + 1)).eval y ≠ 0 :=
  (coneRecord_implies_suffixCone hrec).no_exterior_root hy

/-! ### Upstream module `Research/RecordProbability.lean` -/

section
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
section

local instance fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

local instance rademacherMeasure_isProbabilityMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

/-- The event that time `n` is a cone record for the paired Rademacher walk. -/
def coneRecordEvent (n : ℕ) : Set (ℕ → Bool) :=
  {ω | IsConeRecord (rademacherIncrement ω) n}

/-- Shifting the underlying Boolean sequence by an even number shifts the paired increments. -/
def pairShift (a : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun k ↦ ω (2 * a + k)

lemma rademacherIncrement_pairShift (a i : ℕ) (ω : ℕ → Bool) :
    rademacherIncrement (pairShift a ω) i = rademacherIncrement ω (a + i) := by
  ext <;> simp [rademacherIncrement, pairShift] <;> congr 2 <;> omega

lemma walk_shift (z : ℕ → ℝ × ℝ) (a n : ℕ) :
    walk (fun i ↦ z (a + i)) n = walk z (a + n) - walk z a := by
  rw [walk, walk, walk, ← Finset.sum_Ico_eq_sub z (by omega : a ≤ a + n)]
  rw [Finset.sum_Ico_eq_sum_range]
  simp

/-- Fresh record suffixes on `[a,a+n)` are the ordinary record event for the shifted walk. -/
lemma isConeRecordAfter_add_iff (z : ℕ → ℝ × ℝ) (a n : ℕ) :
    IsConeRecordAfter z a (a + n) ↔ IsConeRecord (fun i ↦ z (a + i)) n := by
  constructor
  · intro h k hk
    rw [walk_shift, walk_shift]
    have hh := h (a + k) (by omega) (by omega)
    have heq :
        (walk z (a + n) - walk z a) - (walk z (a + k) - walk z a) =
          walk z (a + n) - walk z (a + k) := by abel
    rw [heq]
    exact hh
  · intro h k hak hk
    have hkn : k - a < n := by omega
    have hh := h (k - a) hkn
    rw [walk_shift, walk_shift] at hh
    have hka : a + (k - a) = k := by omega
    rw [hka] at hh
    have heq :
        (walk z (a + n) - walk z a) - (walk z k - walk z a) =
          walk z (a + n) - walk z k := by abel
    rw [← heq]
    exact hh

lemma coneRecordAfter_pairShift_iff (ω : ℕ → Bool) (a n : ℕ) :
    IsConeRecordAfter (rademacherIncrement ω) a (a + n) ↔
      IsConeRecord (rademacherIncrement (pairShift a ω)) n := by
  rw [isConeRecordAfter_add_iff]
  have hfun : (fun i ↦ rademacherIncrement ω (a + i)) =
      rademacherIncrement (pairShift a ω) := by
    funext i
    exact (rademacherIncrement_pairShift a i ω).symm
  rw [hfun]

/-- Even-coordinate shifts preserve the iid Rademacher product law. -/
lemma measurePreserving_pairShift (a : ℕ) :
    MeasurePreserving (pairShift a) rademacherMeasure rademacherMeasure := by
  refine ⟨?_, ?_⟩
  · unfold pairShift
    fun_prop
  · unfold rademacherMeasure pairShift
    simpa only using
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ ↦ fairCoin) (f := fun k : ℕ ↦ 2 * a + k)
          (fun _ _ h ↦ Nat.add_left_cancel h))

/-- The fresh-suffix event between times `a` and `a+n`. -/
def freshConeRecordEvent (a n : ℕ) : Set (ℕ → Bool) :=
  {ω | IsConeRecordAfter (rademacherIncrement ω) a (a + n)}

lemma freshConeRecordEvent_eq_preimage (a n : ℕ) :
    freshConeRecordEvent a n = pairShift a ⁻¹' coneRecordEvent n := by
  ext ω
  exact coneRecordAfter_pairShift_iff ω a n

lemma rademacherIncrement_eq_of_prefix {ω η : ℕ → Bool} {n i : ℕ}
    (h : ∀ k < 2 * n, ω k = η k) (hi : i < n) :
    rademacherIncrement ω i = rademacherIncrement η i := by
  unfold rademacherIncrement
  congr 2
  · apply h
    omega
  · apply h
    omega

lemma walk_rademacher_eq_of_prefix {ω η : ℕ → Bool} {n t : ℕ}
    (h : ∀ k < 2 * n, ω k = η k) (ht : t ≤ n) :
    walk (rademacherIncrement ω) t = walk (rademacherIncrement η) t := by
  unfold walk
  apply Finset.sum_congr rfl
  intro i hi
  apply rademacherIncrement_eq_of_prefix h
  have := Finset.mem_range.mp hi
  omega

lemma isConeRecord_iff_of_prefix {ω η : ℕ → Bool} {n : ℕ}
    (h : ∀ k < 2 * n, ω k = η k) :
    IsConeRecord (rademacherIncrement ω) n ↔
      IsConeRecord (rademacherIncrement η) n := by
  have hn := walk_rademacher_eq_of_prefix h (t := n) le_rfl
  constructor <;> intro hr k hk
  · rw [← walk_rademacher_eq_of_prefix h (t := k) hk.le, ← hn]
    exact hr k hk
  · rw [walk_rademacher_eq_of_prefix h (t := k) hk.le, hn]
    exact hr k hk

/-- Cone-record events are finite-coordinate cylinder events and hence measurable. -/
lemma measurableSet_coneRecordEvent (n : ℕ) : MeasurableSet (coneRecordEvent n) := by
  let S := Finset.range (2 * n)
  let f : (ℕ → Bool) → (S → Bool) := fun ω i ↦ ω i
  let E : Set (S → Bool) := f '' coneRecordEvent n
  have hf : Measurable f := by fun_prop
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  suffices coneRecordEvent n = f ⁻¹' E by
    rw [this]
    exact hE.preimage hf
  ext ω
  constructor
  · intro hω
    exact ⟨ω, hω, rfl⟩
  · rintro ⟨η, hη, hηω⟩
    have hpref : ∀ k < 2 * n, η k = ω k := by
      intro k hk
      have hkS : k ∈ S := by simpa [S] using hk
      exact congrFun hηω ⟨k, hkS⟩
    exact (isConeRecord_iff_of_prefix hpref).mp hη

lemma measure_freshConeRecordEvent (a n : ℕ) :
    rademacherMeasure (freshConeRecordEvent a n) =
      rademacherMeasure (coneRecordEvent n) := by
  rw [freshConeRecordEvent_eq_preimage]
  exact (measurePreserving_pairShift a).measure_preimage
    (measurableSet_coneRecordEvent n).nullMeasurableSet

lemma freshConeRecord_iff_of_block {ω η : ℕ → Bool} {a n : ℕ}
    (h : ∀ k, 2 * a ≤ k → k < 2 * (a + n) → ω k = η k) :
    ω ∈ freshConeRecordEvent a n ↔ η ∈ freshConeRecordEvent a n := by
  rw [freshConeRecordEvent_eq_preimage]
  change IsConeRecord (rademacherIncrement (pairShift a ω)) n ↔
    IsConeRecord (rademacherIncrement (pairShift a η)) n
  apply isConeRecord_iff_of_prefix
  intro k hk
  apply h (2 * a + k)
  · omega
  · omega

/-- A record event and the fresh record test on a disjoint later block are independent. -/
lemma indep_coneRecordEvent_fresh (a n : ℕ) :
    IndepSet (coneRecordEvent a) (freshConeRecordEvent a n) rademacherMeasure := by
  let S := Finset.range (2 * a)
  let T := Finset.Ico (2 * a) (2 * (a + n))
  let f : (ℕ → Bool) → (S → Bool) := fun ω i ↦ ω i
  let g : (ℕ → Bool) → (T → Bool) := fun ω i ↦ ω i
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    have hlt : k < 2 * a := by simpa [S] using hkS
    have hle : 2 * a ≤ k := (Finset.mem_Ico.mp hkT).1
    omega
  have hcoord : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) rademacherMeasure := by
    unfold rademacherMeasure
    exact iIndepFun_infinitePi (X := fun _ b ↦ b) (by fun_prop)
  have hfg : IndepFun f g rademacherMeasure := by
    exact iIndepFun.indepFun_finset S T hST hcoord (by fun_prop)
  let E : Set (S → Bool) := f '' coneRecordEvent a
  let F : Set (T → Bool) := g '' freshConeRecordEvent a n
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  have hF : MeasurableSet F := Set.toFinite F |>.measurableSet
  have hAeq : coneRecordEvent a = f ⁻¹' E := by
    ext ω
    constructor
    · intro hω
      exact ⟨ω, hω, rfl⟩
    · rintro ⟨η, hη, hηω⟩
      have hpref : ∀ k < 2 * a, η k = ω k := by
        intro k hk
        have hkS : k ∈ S := by simpa [S] using hk
        exact congrFun hηω ⟨k, hkS⟩
      exact (isConeRecord_iff_of_prefix hpref).mp hη
  have hBeq : freshConeRecordEvent a n = g ⁻¹' F := by
    ext ω
    constructor
    · intro hω
      exact ⟨ω, hω, rfl⟩
    · rintro ⟨η, hη, hηω⟩
      have hblock : ∀ k, 2 * a ≤ k → k < 2 * (a + n) → η k = ω k := by
        intro k hklo hkhi
        have hkT : k ∈ T := by simpa [T, Finset.mem_Ico] using And.intro hklo hkhi
        exact congrFun hηω ⟨k, hkT⟩
      exact (freshConeRecord_iff_of_block hblock).mp hη
  rw [hAeq, hBeq]
  exact (indepFun_iff_indepSet_preimage (μ := rademacherMeasure) (by fun_prop) (by fun_prop)).mp
    hfg E F hE hF

lemma measure_inter_coneRecord_fresh (a n : ℕ) :
    rademacherMeasure (coneRecordEvent a ∩ freshConeRecordEvent a n) =
      rademacherMeasure (coneRecordEvent a) * rademacherMeasure (coneRecordEvent n) := by
  rw [(indep_coneRecordEvent_fresh a n).measure_inter_eq_mul,
    measure_freshConeRecordEvent]

/-- The deterministic record decomposition, pulled back to the Rademacher sample space. -/
lemma coneRecordEvent_inter_add (a n : ℕ) (hn : 0 < n) :
    coneRecordEvent a ∩ coneRecordEvent (a + n) =
      coneRecordEvent a ∩ freshConeRecordEvent a n := by
  ext ω
  simp only [mem_inter_iff, coneRecordEvent, freshConeRecordEvent, mem_setOf_eq]
  exact (cone_record_decomposition (rademacherIncrement ω) (by omega : a < a + n)).symm

/-- Exact record-event correlation at two distinct times. -/
lemma measure_inter_coneRecordEvent (a n : ℕ) (hn : 0 < n) :
    rademacherMeasure (coneRecordEvent a ∩ coneRecordEvent (a + n)) =
      rademacherMeasure (coneRecordEvent a) * rademacherMeasure (coneRecordEvent n) := by
  rw [coneRecordEvent_inter_add a n hn, measure_inter_coneRecord_fresh]

end

end

/-! ### Upstream module `Research/SecondMoment.lean` -/

section
open _root_.MeasureTheory _root_.Set
section FiniteSecondMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The finite union of a family of events. -/
def eventUnion (A : ι → Set Ω) (s : Finset ι) : Set Ω := ⋃ i ∈ s, A i

/-- Number (as a real) of events in `s` which occur at `ω`. -/
noncomputable def eventCount (A : ι → Set Ω) (s : Finset ι) (ω : Ω) : ℝ :=
  ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω

lemma measurableSet_eventUnion {A : ι → Set Ω} (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) : MeasurableSet (eventUnion A s) := by
  exact Finset.measurableSet_biUnion s hA

lemma measurable_eventCount {A : ι → Set Ω} (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) : Measurable (eventCount A s) := by
  apply Finset.measurable_fun_sum
  intro i hi
  exact measurable_const.indicator (hA i hi)

lemma eventCount_nonneg (A : ι → Set Ω) (s : Finset ι) (ω : Ω) :
    0 ≤ eventCount A s ω := by
  apply Finset.sum_nonneg
  intro i hi
  by_cases hω : ω ∈ A i <;> simp [eventCount, hω]

lemma eventCount_le_card (A : ι → Set Ω) (s : Finset ι) (ω : Ω) :
    eventCount A s ω ≤ s.card := by
  rw [eventCount]
  calc
    (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ≤ ∑ _i ∈ s, (1 : ℝ) := by
      gcongr with i hi
      by_cases hω : ω ∈ A i <;> simp [hω]
    _ = s.card := by simp

lemma integral_eventCount {A : ι → Set Ω} (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∫ ω, eventCount A s ω ∂μ = ∑ i ∈ s, μ.real (A i) := by
  change (∫ ω, ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_indicator_one (hA i hi)
  · intro i hi
    exact (integrable_const (1 : ℝ)).indicator (hA i hi)

lemma eventCount_sq (A : ι → Set Ω) (s : Finset ι) (ω : Ω) :
    eventCount A s ω ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [eventCount, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hiω : ω ∈ A i <;> by_cases hjω : ω ∈ A j <;> simp [hiω, hjω]

lemma integral_eventCount_sq {A : ι → Set Ω} (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∫ ω, eventCount A s ω ^ 2 ∂μ =
      ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j) := by
  simp_rw [eventCount_sq A s]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      exact integral_indicator_one ((hA i hi).inter (hA j hj))
    · intro j hj
      exact (integrable_const (1 : ℝ)).indicator ((hA i hi).inter (hA j hj))
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    exact (integrable_const (1 : ℝ)).indicator ((hA i hi).inter (hA j hj))

lemma eventUnion_indicator_mul_count (A : ι → Set Ω) (s : Finset ι) (ω : Ω) :
    (eventUnion A s).indicator (fun _ ↦ (1 : ℝ)) ω * eventCount A s ω =
      eventCount A s ω := by
  by_cases hω : ω ∈ eventUnion A s
  · simp [hω]
  · have hnone : ∀ i ∈ s, ω ∉ A i := by
      intro i hi hmem
      exact hω (Set.mem_iUnion₂.mpr ⟨i, hi, hmem⟩)
    rw [eventCount, Set.indicator_of_notMem hω]
    simp only [zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp [hnone i hi]

/-- Finite second-moment (Chung--Erdős) inequality for measurable events. -/
lemma finite_event_second_moment {A : ι → Set Ω} (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, μ.real (A i)) ^ 2 ≤
      μ.real (eventUnion A s) *
        (∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j)) := by
  let U : Ω → ℝ := (eventUnion A s).indicator (fun _ ↦ (1 : ℝ))
  let X : Ω → ℝ := eventCount A s
  have hUm : Measurable U := measurable_const.indicator (measurableSet_eventUnion s hA)
  have hXm : Measurable X := measurable_eventCount s hA
  have hUmem : MemLp U (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hUm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ eventUnion A s <;> simp [U, hω])
  have hXmem : MemLp X (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hXm.aestronglyMeasurable (s.card : ℝ) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (eventCount_nonneg A s ω)]
      exact_mod_cast eventCount_le_card A s ω)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ eventUnion A s <;> simp [U, hω] : 0 ≤ᵐ[μ] U)
    (ae_of_all _ fun ω ↦ eventCount_nonneg A s ω : 0 ≤ᵐ[μ] X) hUmem hXmem
  have hmul : (fun ω ↦ U ω * X ω) = X := by
    funext ω
    exact eventUnion_indicator_mul_count A s ω
  rw [hmul] at hholder
  have hUint : ∫ ω, U ω ^ (2 : ℝ) ∂μ = μ.real (eventUnion A s) := by
    have hpow : (fun ω ↦ U ω ^ (2 : ℝ)) = U := by
      funext ω
      by_cases hω : ω ∈ eventUnion A s <;> simp [U, hω]
    rw [hpow]
    exact integral_indicator_one (measurableSet_eventUnion s hA)
  have hXint : ∫ ω, X ω ^ (2 : ℝ) ∂μ =
      ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j) := by
    have hpow : (fun ω ↦ X ω ^ (2 : ℝ)) = fun ω ↦ X ω ^ (2 : ℕ) := by
      funext ω
      exact Real.rpow_two (X ω)
    rw [hpow]
    exact integral_eventCount_sq μ s hA
  have hU0 : 0 ≤ μ.real (eventUnion A s) := measureReal_nonneg
  have hS0 : 0 ≤ ∑ i ∈ s, μ.real (A i) := by positivity
  have hD0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j) := by positivity
  rw [hUint, hXint, show (1 : ℝ) / 2 = 1 / (2 : ℝ) by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  rw [integral_eventCount μ s hA] at hholder
  nlinarith [Real.sq_sqrt hU0, Real.sq_sqrt hD0,
    Real.sqrt_nonneg (μ.real (eventUnion A s)),
    Real.sqrt_nonneg (∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j))]

end FiniteSecondMoment

end

/-! ### Upstream module `Research/KochenStone.lean` -/

section
open _root_.MeasureTheory _root_.Set _root_.Filter
section KochenStone

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Union of all events from time `K` onward. -/
def eventTail (A : ℕ → Set Ω) (K : ℕ) : Set Ω :=
  ⋃ n : ℕ, ⋃ _h : K ≤ n, A n

/-- Event that infinitely many of the events `A n` occur. -/
def eventLimsup (A : ℕ → Set Ω) : Set Ω :=
  ⋂ K : ℕ, eventTail A K

lemma measurableSet_eventTail {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (K : ℕ) :
    MeasurableSet (eventTail A K) := by
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro h
  exact hA n

lemma eventTail_antitone (A : ℕ → Set Ω) : Antitone (eventTail A) := by
  intro K L hKL x hx
  simp only [eventTail, Set.mem_iUnion] at hx ⊢
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hKL.trans hn, hxn⟩

lemma eventUnion_Icc_subset_tail (A : ℕ → Set Ω) {K N : ℕ} :
    eventUnion A (Finset.Icc K N) ⊆ eventTail A K := by
  intro x hx
  simp only [eventUnion, Set.mem_iUnion] at hx
  obtain ⟨n, hnIcc, hxn⟩ := hx
  have hKn : K ≤ n := (Finset.mem_Icc.mp hnIcc).1
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hKn, hxn⟩⟩

/-- A convenient Kochen--Stone criterion.  If every tail contains a finite block whose sum of
pair intersections is at most `C` times the squared first moment, then infinitely many events
occur on a set of positive measure. -/
lemma kochenStone_of_finite_blocks {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    {C : ℝ} (hC : 0 < C)
    (hblock : ∀ K : ℕ, ∃ N ≥ K,
      let s := Finset.Icc K N
      let S := ∑ i ∈ s, μ.real (A i)
      let D := ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j)
      0 < S ∧ D ≤ C * S ^ 2) :
    0 < μ (eventLimsup A) := by
  have htailReal (K : ℕ) : 1 / C ≤ μ.real (eventTail A K) := by
    obtain ⟨N, hKN, hS, hD⟩ := hblock K
    let s := Finset.Icc K N
    let S := ∑ i ∈ s, μ.real (A i)
    let D := ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j)
    change 0 < S at hS
    change D ≤ C * S ^ 2 at hD
    have hsecond : S ^ 2 ≤ μ.real (eventUnion A s) * D := by
      exact finite_event_second_moment μ s (fun i hi ↦ hA i)
    have hmono : μ.real (eventUnion A s) ≤ μ.real (eventTail A K) :=
      measureReal_mono (eventUnion_Icc_subset_tail A)
    have hD0 : 0 ≤ D := by
      dsimp [D]
      positivity
    have htail0 : 0 ≤ μ.real (eventTail A K) := measureReal_nonneg
    have hsquare : 0 < S ^ 2 := sq_pos_of_pos hS
    have hchain : S ^ 2 ≤ (μ.real (eventTail A K) * C) * S ^ 2 :=
      calc
        S ^ 2 ≤ μ.real (eventUnion A s) * D := hsecond
        _ ≤ μ.real (eventTail A K) * D := mul_le_mul_of_nonneg_right hmono hD0
        _ ≤ μ.real (eventTail A K) * (C * S ^ 2) :=
          mul_le_mul_of_nonneg_left hD htail0
        _ = (μ.real (eventTail A K) * C) * S ^ 2 := by ring
    apply (div_le_iff₀ hC).2
    nlinarith
  have htailENN (K : ℕ) : ENNReal.ofReal (1 / C) ≤ μ (eventTail A K) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).2
    simpa only [measureReal_def] using htailReal K
  have hinter : μ (eventLimsup A) = ⨅ K : ℕ, μ (eventTail A K) := by
    exact (eventTail_antitone A).measure_iInter
      (fun K ↦ (measurableSet_eventTail hA K).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  rw [hinter]
  exact (ENNReal.ofReal_pos.mpr (div_pos one_pos hC)).trans_le (le_iInf htailENN)

end KochenStone

end

/-! ### Upstream module `Research/RecordRecurrence.lean` -/

/-! ### Upstream module `Research/DivergentTail.lean` -/

section
open _root_.Filter
/-- Divergence of nonnegative partial sums supplies the large-tail blocks required in F-008. -/
lemma tailLarge_of_partialSums_tendsto_atTop (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hdiv : Tendsto (fun N ↦ ∑ i ∈ Finset.range (N + 1), q i) atTop atTop) :
    ∀ K : ℕ, ∃ N ≥ K,
      let s := Finset.Icc K N
      let S := ∑ i ∈ s, q i
      let T := ∑ i ∈ Finset.range (N + 1), q i
      1 ≤ S ∧ T ≤ 2 * S := by
  intro K
  let E := ∑ i ∈ Finset.range K, q i
  obtain ⟨i, hi⟩ := (Filter.tendsto_atTop_atTop.mp hdiv) (2 * (E + 1))
  let N := max K i
  have hKN : K ≤ N := le_max_left _ _
  have hiN : i ≤ N := le_max_right _ _
  have hlarge : 2 * (E + 1) ≤ ∑ j ∈ Finset.range (N + 1), q j := hi N hiN
  refine ⟨N, hKN, ?_⟩
  let S := ∑ j ∈ Finset.Icc K N, q j
  let T := ∑ j ∈ Finset.range (N + 1), q j
  have hid : E + S = T := by
    dsimp [E, S, T]
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact Finset.sum_range_add_sum_Ico q (by omega)
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg fun j hj ↦ hq j
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun j hj ↦ hq j
  change 1 ≤ S ∧ T ≤ 2 * S
  constructor <;> nlinarith

end

/-! ### Upstream module `Research/Reduction.lean` -/

/-- Number of distinct real roots in the closed unit interval, written using `|x| ≤ 1`. -/
noncomputable def innerRootCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  Set.ncard (((littlewoodPolynomial ω n).rootSet ℝ) ∩ {x : ℝ | |x| ≤ 1})

lemma root_eval_eq_zero {p : Polynomial ℝ} {x : ℝ} (hx : x ∈ p.rootSet ℝ) :
    p.eval x = 0 := by
  rw [Polynomial.mem_rootSet] at hx
  simpa [Polynomial.aeval_def] using hx.2

/-- If a polynomial has no exterior roots, its total and inner real-root counts agree. -/
lemma innerRootCount_eq_realRootCount_of_no_exterior (ω : ℕ → Bool) (n : ℕ)
    (hno : ∀ x : ℝ, 1 < |x| → (littlewoodPolynomial ω n).eval x ≠ 0) :
    innerRootCount ω n = realRootCount ω n := by
  apply congrArg Set.ncard
  apply Set.Subset.antisymm Set.inter_subset_left
  intro x hx
  refine ⟨hx, ?_⟩
  by_contra hle
  have hlt : 1 < |x| := lt_of_not_ge hle
  exact hno x hlt (root_eval_eq_zero hx)

/-- At every paired cone-record time, the total root count equals the count in `[-1,1]`. -/
lemma coneRecord_innerRootCount_eq {ω : ℕ → Bool} {m : ℕ}
    (hrec : IsConeRecord (rademacherIncrement ω) (m + 1)) :
    innerRootCount ω (2 * m + 1) = realRootCount ω (2 * m + 1) := by
  apply innerRootCount_eq_realRootCount_of_no_exterior
  intro x hx
  exact coneRecord_no_exterior_root hrec hx

/-! ### Upstream module `Research/RademacherRecurrence.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
/-- Real-valued marginal mass of the time-`n` cone-record event. -/
noncomputable def coneRecordProbability (n : ℕ) : ℝ :=
  rademacherMeasure.real (coneRecordEvent n)

lemma coneRecordProbability_nonneg (n : ℕ) : 0 ≤ coneRecordProbability n :=
  measureReal_nonneg

lemma measureReal_inter_coneRecordEvent {i j : ℕ} (hij : i < j) :
    rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent j) =
      coneRecordProbability i * coneRecordProbability (j - i) := by
  have hpos : 0 < j - i := by omega
  have hadd : i + (j - i) = j := by omega
  have h := measure_inter_coneRecordEvent i (j - i) hpos
  rw [hadd] at h
  change (rademacherMeasure (coneRecordEvent i ∩ coneRecordEvent j)).toReal =
    (rademacherMeasure (coneRecordEvent i)).toReal *
      (rademacherMeasure (coneRecordEvent (j - i))).toReal
  rw [h, ENNReal.toReal_mul]

lemma measureReal_inter_coneRecordEvent_self (i : ℕ) :
    rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent i) =
      coneRecordProbability i := by
  simp [coneRecordProbability]

/-- A symmetric double sum splits into its diagonal plus twice its strict upper triangle. -/
lemma sum_square_eq_diag_add_two_upper {s : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) =
      (∑ i ∈ s, f i i) + 2 * (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j) := by
  classical
  let P := s ×ˢ s
  let D := P.filter (fun p ↦ p.1 = p.2)
  let U := P.filter (fun p ↦ p.1 < p.2)
  let L := P.filter (fun p ↦ p.2 < p.1)
  have hsplit : (∑ p ∈ P, f p.1 p.2) =
      (∑ p ∈ D, f p.1 p.2) + (∑ p ∈ U, f p.1 p.2) +
        (∑ p ∈ L, f p.1 p.2) := by
    calc
      (∑ p ∈ P, f p.1 p.2) = P.sum (fun p ↦
          ((if p.1 = p.2 then f p.1 p.2 else 0) +
            (if p.1 < p.2 then f p.1 p.2 else 0)) +
              (if p.2 < p.1 then f p.1 p.2 else 0)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · simp [hlt, hlt.ne, hlt.not_gt]
        · simp [heq]
        · simp [hgt, hgt.ne', hgt.not_gt]
      _ = (∑ p ∈ D, f p.1 p.2) + (∑ p ∈ U, f p.1 p.2) +
          (∑ p ∈ L, f p.1 p.2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [D, U, L, Finset.sum_filter]
  have hdiag : (∑ p ∈ D, f p.1 p.2) = ∑ i ∈ s, f i i := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p ∈ P ∧ p.1 = p.2 := by simpa [D] using hp
      exact (Finset.mem_product.mp hp'.1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ ∈ P ∧ p₁.1 = p₁.2 := by simpa [D] using hp₁
      have h2 : p₂ ∈ P ∧ p₂.1 = p₂.2 := by simpa [D] using hp₂
      apply Prod.ext
      · exact heq
      · simpa [h1.2, h2.2] using heq
    · intro i hi
      refine ⟨(i, i), ?_, rfl⟩
      simp [D, P, hi]
    · intro p hp
      have hp' : p ∈ P ∧ p.1 = p.2 := by simpa [D] using hp
      simp [hp'.2]
  have hlower : (∑ p ∈ L, f p.1 p.2) = ∑ p ∈ U, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hplt⟩
      rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
      simp [U, P, hp1, hp2, hplt]
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hplt⟩
      rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp [L, P, hp1, hp2, hplt]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
      rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
      simpa using hsymm p.1 hp1 p.2 hp2
  have hupper : (∑ p ∈ U, f p.1 p.2) =
      ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
    simpa only [U, P, Finset.sum_filter] using
      (Finset.sum_product' s s (fun i j ↦ if i < j then f i j else 0))
  rw [← Finset.sum_product', hsplit, hdiag, hlower, hupper]
  ring

/-- Positive lags from one row of an interval inject into the full lag range. -/
lemma sum_positive_lags_le_partialSum (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (K N i : ℕ) :
    (∑ j ∈ (Finset.Icc K N).filter (i < ·), q (j - i)) ≤
      ∑ d ∈ Finset.range (N + 1), q d := by
  classical
  let u := (Finset.Icc K N).filter (i < ·)
  let v := u.image (fun j ↦ j - i)
  have hinj : Set.InjOn (fun j ↦ j - i) (u : Set ℕ) := by
    intro x hx y hy hxy
    have hxlt : i < x := (Finset.mem_filter.mp hx).2
    have hylt : i < y := (Finset.mem_filter.mp hy).2
    change x - i = y - i at hxy
    omega
  have hsum : (∑ d ∈ v, q d) = ∑ j ∈ u, q (j - i) :=
    Finset.sum_image hinj
  have hsub : v ⊆ Finset.range (N + 1) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hju, rfl⟩
    have hjIcc := (Finset.mem_filter.mp hju).1
    have hjN := (Finset.mem_Icc.mp hjIcc).2
    simp only [Finset.mem_range]
    omega
  change (∑ j ∈ u, q (j - i)) ≤ ∑ d ∈ Finset.range (N + 1), q d
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd hdv ↦ hq d)

lemma sum_upper_record_products_le (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (K N : ℕ) :
    let s := Finset.Icc K N
    let S := ∑ i ∈ s, q i
    let T := ∑ d ∈ Finset.range (N + 1), q d
    (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), q i * q (j - i)) ≤ S * T := by
  dsimp only
  let s := Finset.Icc K N
  let T := ∑ d ∈ Finset.range (N + 1), q d
  calc
    (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), q i * q (j - i)) =
        ∑ i ∈ s, q i * (∑ j ∈ s.filter (i < ·), q (j - i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, q i * T := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (sum_positive_lags_le_partialSum q hq K N i) (hq i)
    _ = (∑ i ∈ s, q i) * T := by rw [Finset.sum_mul]

/-- The exact two-time law F-010 implies the aggregate correlation estimate needed by F-008. -/
lemma coneRecord_correlation_bound (K N : ℕ) (hKN : K ≤ N) :
    let s := Finset.Icc K N
    let S := ∑ i ∈ s, coneRecordProbability i
    let T := ∑ i ∈ Finset.range (N + 1), coneRecordProbability i
    (∑ i ∈ s, ∑ j ∈ s,
      rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent j)) ≤
        S + 2 * S * T := by
  dsimp only
  let s := Finset.Icc K N
  let S := ∑ i ∈ s, coneRecordProbability i
  let T := ∑ i ∈ Finset.range (N + 1), coneRecordProbability i
  let f := fun i j ↦ rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent j)
  have hsymm : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i := by
    intro i hi j hj
    simp only [f, inter_comm]
  have hsplit := sum_square_eq_diag_add_two_upper (s := s) hsymm
  have hdiag : (∑ i ∈ s, f i i) = S := by
    apply Finset.sum_congr rfl
    intro i hi
    exact measureReal_inter_coneRecordEvent_self i
  have hupper : (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j) =
      ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
        coneRecordProbability i * coneRecordProbability (j - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact measureReal_inter_coneRecordEvent (Finset.mem_filter.mp hj).2
  have hub : (∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
      coneRecordProbability i * coneRecordProbability (j - i)) ≤ S * T := by
    exact sum_upper_record_products_le coneRecordProbability coneRecordProbability_nonneg K N
  change (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ S + 2 * S * T
  rw [hsplit, hdiag, hupper]
  nlinarith

end

/-! ### Upstream module `Research/RademacherBallot.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Pair coordinate `j=0` is the even coefficient and `j=1` the odd coefficient. -/
def pairIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm n 2)).toEquiv

/-- Curry two Boolean coordinates at each time into a Boolean pair. -/
def uncurryPairBitsEquiv (n : ℕ) :
    (Fin n × Fin 2 → Bool) ≃ (Fin n → Bool × Bool) where
  toFun f i := (f (i, 0), f (i, 1))
  invFun f ij := Fin.cases (f ij.1).1 (fun _ ↦ (f ij.1).2) ij.2
  left_inv f := by
    funext ij
    rcases ij with ⟨i, j⟩
    fin_cases j <;> rfl
  right_inv f := by
    funext i
    apply Prod.ext <;> rfl

/-- Split a `2n`-bit prefix into its chronological `(even,odd)` coefficient pairs. -/
def bitsEquivPairs (n : ℕ) :
    (Fin (2 * n) → Bool) ≃ (Fin n → Bool × Bool) :=
  (Equiv.piCongrLeft (fun _ : Fin (2 * n) ↦ Bool) (pairIndexEquiv n)).symm.trans
    (uncurryPairBitsEquiv n)

lemma bitsEquivPairs_fst {n : ℕ} (x : Fin (2 * n) → Bool) (i : Fin n) :
    (bitsEquivPairs n x i).1 = x ⟨2 * i.val, by omega⟩ := by
  simp [bitsEquivPairs, uncurryPairBitsEquiv, pairIndexEquiv, finProdFinEquiv]

lemma bitsEquivPairs_snd {n : ℕ} (x : Fin (2 * n) → Bool) (i : Fin n) :
    (bitsEquivPairs n x i).2 = x ⟨2 * i.val + 1, by omega⟩ := by
  simp [bitsEquivPairs, uncurryPairBitsEquiv, pairIndexEquiv, finProdFinEquiv]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]
  omega

/-- Reversal of a finite index set. -/
def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Reverse a finite function. -/
def reverseFunEquiv (n : ℕ) (α : Type*) : (Fin n → α) ≃ (Fin n → α) where
  toFun f i := f i.rev
  invFun f i := f i.rev
  left_inv f := by
    funext i
    change f i.rev.rev = f i
    rw [Fin.rev_rev]
  right_inv f := by
    funext i
    change f i.rev.rev = f i
    rw [Fin.rev_rev]

@[simp] lemma reverseFunEquiv_apply {n : ℕ} {α : Type*} (f : Fin n → α) (i : Fin n) :
    reverseFunEquiv n α f i = f i.rev := rfl

/-- A coefficient pair `(even,odd)` is bijectively encoded by `(vertical?, sign)`: the transformed
axis step is horizontal exactly when `vertical? = false`, and its sign is the odd coefficient. -/
def coefficientPairAxisEquiv : (Bool × Bool) ≃ (Bool × Bool) where
  toFun p := (Bool.xor p.1 p.2, p.2)
  invFun p := (Bool.xor p.1 p.2, p.2)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Transpose a function of pairs into a pair of functions. -/
def pairFunctionsEquiv (n : ℕ) :
    (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun f i := (f.1 i, f.2 i)
  left_inv f := by
    funext i
    exact Prod.eta (f i)
  right_inv f := by rfl

/-- Exact bijection from a `2n`-coefficient prefix to a reversed axis schedule and sign sequence. -/
def bitsAxisEquiv (n : ℕ) :
    (Fin (2 * n) → Bool) ≃ (Finset (Fin n) × (Fin n → Bool)) :=
  (bitsEquivPairs n).trans <|
    (reverseFunEquiv n (Bool × Bool)).trans <|
      (Equiv.piCongrRight (fun _ ↦ coefficientPairAxisEquiv)).trans <|
        (pairFunctionsEquiv n).trans <|
          Equiv.prodCongr (boolFunEquivFinset (Fin n)) (Equiv.refl _)

lemma bitsAxisEquiv_sign {n : ℕ} (x : Fin (2 * n) → Bool) (j : Fin n) :
    (bitsAxisEquiv n x).2 j =
      x ⟨2 * j.rev.val + 1, by omega⟩ := by
  change (reverseFunEquiv n (Bool × Bool) (bitsEquivPairs n x) j).2 = _
  rw [reverseFunEquiv_apply, bitsEquivPairs_snd]

lemma bitsAxisEquiv_schedule {n : ℕ} (x : Fin (2 * n) → Bool) (j : Fin n) :
    j ∈ (bitsAxisEquiv n x).1 ↔
      x ⟨2 * j.rev.val, by omega⟩ = x ⟨2 * j.rev.val + 1, by omega⟩ := by
  simp [bitsAxisEquiv, pairFunctionsEquiv, coefficientPairAxisEquiv,
    boolFunEquivFinset, reverseFunEquiv]
  rw [bitsEquivPairs_fst, bitsEquivPairs_snd]
  constructor <;> intro h
  · simpa [Fin.rev] using h
  · simpa [Fin.rev] using h

/-- Extend a finite Boolean prefix by `false` outside its range. -/
def extendBits (n : ℕ) (x : Fin (2 * n) → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < 2 * n then x ⟨k, h⟩ else false

lemma extendBits_of_lt {n k : ℕ} (x : Fin (2 * n) → Bool) (hk : k < 2 * n) :
    extendBits n x k = x ⟨k, hk⟩ := by
  simp [extendBits, hk]

/-- Linear map sending the cone `u ≥ |v|` to the closed first quadrant. -/
def coneTransform (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.1 - z.2)

/-- Axis step encoded by a horizontal schedule and a sign. -/
def finiteAxisIncrement {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool)
    (j : Fin n) : ℝ × ℝ :=
  if j ∈ H then (2 * sign (S j), 0) else (0, 2 * sign (S j))

lemma sign_add_eq_zero_of_ne (a b : Bool) (h : a ≠ b) : sign b + sign a = 0 := by
  cases a <;> cases b <;> simp_all [sign]

lemma sign_sub_eq_two_mul_of_ne (a b : Bool) (h : a ≠ b) :
    sign b - sign a = 2 * sign b := by
  cases a <;> cases b <;> simp_all [sign] <;> norm_num

lemma sum_sign_eq_card_sub_false {α : Type*} [DecidableEq α]
    (A : Finset α) (S : α → Bool) :
    (∑ i ∈ A, sign (S i)) =
      (A.card : ℝ) - 2 * ((A.filter (fun i ↦ S i = false)).card : ℝ) := by
  have hpoint (i : α) : sign (S i) =
      1 - 2 * (if S i = false then (1 : ℝ) else 0) := by
    cases S i <;> norm_num [sign]
  calc
    (∑ i ∈ A, sign (S i)) =
        ∑ i ∈ A, (1 - 2 * (if S i = false then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = (A.card : ℝ) - 2 *
        ((A.filter (fun i ↦ S i = false)).card : ℝ) := by
      have hfalse : (∑ i ∈ A, if S i = false then (1 : ℝ) else 0) =
          ((A.filter (fun i ↦ S i = false)).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat, one_mul]
      rw [← Finset.mul_sum, hfalse]
      ring

/-- Position of the finite encoded axis walk after the first `t` reversed pairs. -/
def finiteAxisWalk {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) (t : ℕ) : ℝ × ℝ :=
  ∑ j ∈ pathPrefix n t, finiteAxisIncrement H S j

lemma finiteAxisWalk_fst {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) (t : ℕ) :
    (finiteAxisWalk H S t).1 =
      2 * ∑ j ∈ H.filter (fun j ↦ j.val < t), sign (S j) := by
  change (AddMonoidHom.fst ℝ ℝ)
      (∑ j ∈ pathPrefix n t, finiteAxisIncrement H S j) = _
  rw [map_sum]
  simp only [finiteAxisIncrement, apply_ite]
  change (∑ j ∈ pathPrefix n t, if j ∈ H then 2 * sign (S j) else 0) = _
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr
  · ext j
    simp [and_comm]
  · intro j hj
    ring

lemma finiteAxisWalk_snd {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) (t : ℕ) :
    (finiteAxisWalk H S t).2 =
      2 * ∑ j ∈ (Hᶜ).filter (fun j ↦ j.val < t), sign (S j) := by
  change (AddMonoidHom.snd ℝ ℝ)
      (∑ j ∈ pathPrefix n t, finiteAxisIncrement H S j) = _
  rw [map_sum]
  simp only [finiteAxisIncrement, apply_ite]
  change (∑ j ∈ pathPrefix n t, if j ∈ H then 0 else 2 * sign (S j)) = _
  have hrewrite : (∑ j ∈ pathPrefix n t, if j ∈ H then 0 else 2 * sign (S j)) =
      ∑ j ∈ pathPrefix n t, if j ∈ Hᶜ then 2 * sign (S j) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hH : j ∈ H <;> simp [hH]
  rw [hrewrite, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr
  · ext j
    simp [and_comm]
  · intro j hj
    ring

lemma coneTransform_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    coneTransform (∑ i ∈ s, f i) = ∑ i ∈ s, coneTransform (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coneTransform]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext <;> simp [coneTransform] <;> ring

lemma inCone_of_coneTransform_nonneg {z : ℝ × ℝ}
    (h₁ : 0 ≤ (coneTransform z).1) (h₂ : 0 ≤ (coneTransform z).2) : InCone z := by
  rw [InCone, abs_le]
  change -z.1 ≤ z.2 ∧ z.2 ≤ z.1
  change 0 ≤ z.1 + z.2 at h₁
  change 0 ≤ z.1 - z.2 at h₂
  constructor <;> linarith

lemma AxisGood.finiteAxisWalk_nonneg {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : AxisGood H S) (t : ℕ) :
    0 ≤ (finiteAxisWalk H S t).1 ∧ 0 ≤ (finiteAxisWalk H S t).2 := by
  let A := H.filter (fun j ↦ j.val < t)
  let B := (Hᶜ).filter (fun j ↦ j.val < t)
  have hA := h.horizontal_prefix t
  have hB := h.vertical_prefix t
  have hAR : 2 * ((A.filter (fun j ↦ S j = false)).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast hA
  have hBR : 2 * ((B.filter (fun j ↦ S j = false)).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast hB
  constructor
  · rw [finiteAxisWalk_fst, sum_sign_eq_card_sub_false]
    change 0 ≤ 2 * ((A.card : ℝ) - 2 * ((A.filter (fun j ↦ S j = false)).card : ℝ))
    nlinarith
  · rw [finiteAxisWalk_snd, sum_sign_eq_card_sub_false]
    change 0 ≤ 2 * ((B.card : ℝ) - 2 * ((B.filter (fun j ↦ S j = false)).card : ℝ))
    nlinarith

/-- The reversed transformed paired Rademacher increment is exactly the encoded axis step. -/
lemma coneTransform_rademacherIncrement {n : ℕ} (x : Fin (2 * n) → Bool) (j : Fin n) :
    coneTransform (rademacherIncrement (extendBits n x) j.rev.val) =
      finiteAxisIncrement (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2 j := by
  let a := x ⟨2 * j.rev.val, by omega⟩
  let b := x ⟨2 * j.rev.val + 1, by omega⟩
  have heven : extendBits n x (2 * j.rev.val) = a := extendBits_of_lt x (by omega)
  have hodd : extendBits n x (2 * j.rev.val + 1) = b := extendBits_of_lt x (by omega)
  have hsign : (bitsAxisEquiv n x).2 j = b := bitsAxisEquiv_sign x j
  have hschedule : j ∈ (bitsAxisEquiv n x).1 ↔ a = b := bitsAxisEquiv_schedule x j
  by_cases hj : j ∈ (bitsAxisEquiv n x).1
  · have heq : a = b := hschedule.mp hj
    rw [heq] at heven
    rw [finiteAxisIncrement, if_pos hj, hsign,
      rademacherIncrement, coneTransform, heven, hodd]
    ext <;> dsimp <;> ring
  · have hne : a ≠ b := fun h ↦ hj (hschedule.mpr h)
    have hsum : sign b + sign a = 0 := sign_add_eq_zero_of_ne a b hne
    have hdiff : sign b - sign a = 2 * sign b := sign_sub_eq_two_mul_of_ne a b hne
    rw [finiteAxisIncrement, if_neg hj, hsign,
      rademacherIncrement, coneTransform, heven, hodd]
    ext <;> dsimp
    · exact hsum
    · exact hdiff

lemma coneTransform_reverse_sum_eq_axisWalk {n t : ℕ} (x : Fin (2 * n) → Bool)
    (ht : t ≤ n) :
    coneTransform
        (∑ i ∈ Finset.range t, rademacherIncrement (extendBits n x) (n - 1 - i)) =
      finiteAxisWalk (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2 t := by
  rw [coneTransform_sum, finiteAxisWalk]
  refine Finset.sum_bij (fun i hi ↦ (⟨i, by
      have hit : i < t := Finset.mem_range.mp hi
      omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_pathPrefix]
    exact Finset.mem_range.mp hi
  · intro i₁ hi₁ i₂ hi₂ heq
    exact Fin.ext_iff.mp heq
  · intro j hj
    refine ⟨j.val, Finset.mem_range.mpr (mem_pathPrefix.mp hj), ?_⟩
    exact Fin.ext rfl
  · intro i hi
    let j : Fin n := ⟨i, by
      have hit : i < t := Finset.mem_range.mp hi
      omega⟩
    have hrev : j.rev.val = n - 1 - i := by
      simp [j, Fin.rev]
      omega
    rw [← hrev]
    exact coneTransform_rademacherIncrement x j

/-- Every finitely encoded axis-good path gives a cone record for its extended coefficient
sequence. -/
lemma axisGood_implies_coneRecord {n : ℕ} (x : Fin (2 * n) → Bool)
    (hgood : AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2) :
    IsConeRecord (rademacherIncrement (extendBits n x)) n := by
  intro k hkn
  let t := n - k
  have htpos : 0 < t := by omega
  have htle : t ≤ n := by omega
  let m := n - 1
  let r := t - 1
  have hrm : r ≤ m := by omega
  have hwalk := walk_sub_eq_reverse_suffix
    (rademacherIncrement (extendBits n x)) (m := m) (r := r) hrm
  have hmn : m + 1 = n := by omega
  have hmk : m - r = k := by omega
  have hrt : r + 1 = t := by omega
  rw [hmn, hmk, hrt] at hwalk
  rw [hwalk]
  apply inCone_of_coneTransform_nonneg
  · rw [coneTransform_reverse_sum_eq_axisWalk x htle]
    exact (hgood.finiteAxisWalk_nonneg t).1
  · rw [coneTransform_reverse_sum_eq_axisWalk x htle]
    exact (hgood.finiteAxisWalk_nonneg t).2

/-- View a `Fin (2n)` Boolean assignment as an assignment on the coordinate finset
`range (2n)`. -/
def bitsToRangePrefix {n : ℕ} (x : Fin (2 * n) → Bool) :
    (Finset.range (2 * n) : Finset ℕ) → Bool :=
  fun i ↦ x ⟨i.val, Finset.mem_range.mp i.property⟩

lemma bitsToRangePrefix_injective {n : ℕ} : Function.Injective (@bitsToRangePrefix n) := by
  intro x y h
  funext i
  have hi := congrFun h (⟨i.val, Finset.mem_range.mpr i.isLt⟩ :
    (Finset.range (2 * n) : Finset ℕ))
  exact hi

/-- Prefix assignment produced by a good schedule/sign path. -/
noncomputable def axisGoodPrefixMap (n : ℕ) :
    AxisGoodPath n → ((Finset.range (2 * n) : Finset ℕ) → Bool) :=
  fun p ↦ bitsToRangePrefix ((bitsAxisEquiv n).symm p.1)

lemma axisGoodPrefixMap_injective (n : ℕ) : Function.Injective (axisGoodPrefixMap n) := by
  intro p q hpq
  apply Subtype.ext
  apply (bitsAxisEquiv n).symm.injective
  exact bitsToRangePrefix_injective hpq

lemma axisGoodPrefixMap_mem_recordImage {n : ℕ} (p : AxisGoodPath n) :
    axisGoodPrefixMap n p ∈
      (fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n := by
  let x := (bitsAxisEquiv n).symm p.1
  refine ⟨extendBits n x, ?_, ?_⟩
  · exact axisGood_implies_coneRecord x (by
      simpa [x] using p.property)
  · funext i
    change extendBits n x i.val = x ⟨i.val, Finset.mem_range.mp i.property⟩
    exact extendBits_of_lt x (Finset.mem_range.mp i.property)

lemma coneRecordEvent_eq_prefix_preimage (n : ℕ) :
    coneRecordEvent n =
      (fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ⁻¹'
        ((fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
          coneRecordEvent n) := by
  let S := Finset.range (2 * n)
  let f : (ℕ → Bool) → (S → Bool) := fun ω i ↦ ω i
  let E : Set (S → Bool) := f '' coneRecordEvent n
  change coneRecordEvent n = f ⁻¹' E
  ext ω
  constructor
  · intro hω
    exact ⟨ω, hω, rfl⟩
  · rintro ⟨η, hη, hηω⟩
    have hpref : ∀ k < 2 * n, η k = ω k := by
      intro k hk
      have hkS : k ∈ S := by simpa [S] using hk
      exact congrFun hηω ⟨k, hkS⟩
    exact (isConeRecord_iff_of_prefix hpref).mp hη

lemma card_recordPrefixImage_lower (n : ℕ) :
    Fintype.card (AxisGoodPath n) ≤
      ((fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n).ncard := by
  let f := axisGoodPrefixMap n
  let E := (fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
    coneRecordEvent n
  have hsub : f '' (Set.univ : Set (AxisGoodPath n)) ⊆ E := by
    rintro y ⟨p, hp, rfl⟩
    exact axisGoodPrefixMap_mem_recordImage p
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite E)
  rw [Set.ncard_image_of_injective _ (axisGoodPrefixMap_injective n),
    Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  exact hcard

lemma coneRecordProbability_eq_prefixCard (n : ℕ) :
    coneRecordProbability n =
      (((fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n).ncard : ℝ) / (4 : ℝ) ^ n := by
  let S := Finset.range (2 * n)
  let E : Set (S → Bool) :=
    (fun (ω : ℕ → Bool) (i : S) ↦ ω i) '' coneRecordEvent n
  have hm := rademacherMeasure_prefix_preimage S E
  rw [← coneRecordEvent_eq_prefix_preimage n] at hm
  rw [coneRecordProbability, Measure.real, hm]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  change (E.ncard : ℝ) / ((2 ^ S.card : ℕ) : ℝ) = (E.ncard : ℝ) / (4 : ℝ) ^ n
  rw [show S.card = 2 * n by simp [S]]
  congr 1
  push_cast
  rw [pow_mul]
  norm_num

/-- Concrete inverse-linear lower bound for paired Rademacher cone-record probabilities. -/
lemma coneRecordProbability_lower (n : ℕ) :
    1 / (16 * ((n : ℝ) + 1)) ≤ coneRecordProbability n := by
  rw [coneRecordProbability_eq_prefixCard]
  have hc := card_recordPrefixImage_lower n
  have hcR : (Fintype.card (AxisGoodPath n) : ℝ) ≤
      (((fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n).ncard : ℝ) := by exact_mod_cast hc
  exact (card_axisGoodPath_ratio_lower n).trans
    (div_le_div_of_nonneg_right hcR (by positivity))

lemma coneRecordPartialSums_tendsto_atTop :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range (N + 1), coneRecordProbability i)
      atTop atTop := by
  let lower := fun N : ℕ ↦ (1 / 16 : ℝ) *
    ∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1))
  have hlower : Tendsto lower atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16)
    change Tendsto
      ((fun n : ℕ ↦ ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) ∘
        (fun N : ℕ ↦ N + 1)) atTop atTop
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_add_atTop_nat 1)
  apply tendsto_atTop_mono (f := lower) (g := fun N ↦
    ∑ i ∈ Finset.range (N + 1), coneRecordProbability i) ?_ hlower
  intro N
  dsimp [lower]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := coneRecordProbability_lower i
  calc
    (1 / 16 : ℝ) * (1 / ((i : ℝ) + 1)) = 1 / (16 * ((i : ℝ) + 1)) :=
      one_div_mul_one_div 16 ((i : ℝ) + 1)
    _ ≤ coneRecordProbability i := h

end

end

/-! ### Upstream module `Research/RademacherBallotExact.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

noncomputable local instance rademacherBallotExactDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma coneTransform_nonneg_of_inCone {z : ℝ × ℝ} (h : InCone z) :
    0 ≤ (coneTransform z).1 ∧ 0 ≤ (coneTransform z).2 := by
  rw [InCone, abs_le] at h
  change 0 ≤ z.1 + z.2 ∧ 0 ≤ z.1 - z.2
  constructor <;> linarith

lemma prefix_sign_nonneg_iff_false_card {α : Type*} [DecidableEq α]
    (A : Finset α) (S : α → Bool) :
    0 ≤ ∑ i ∈ A, sign (S i) ↔
      2 * (A.filter (fun i ↦ S i = false)).card ≤ A.card := by
  rw [sum_sign_eq_card_sub_false]
  constructor
  · intro h
    have hr : (2 * (A.filter (fun i ↦ S i = false)).card : ℝ) ≤ (A.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  · intro h
    have hr : (2 * (A.filter (fun i ↦ S i = false)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast h
    push_cast at hr ⊢
    linarith

lemma filter_before_rank_card {n : ℕ} (A : Finset (Fin n)) (q : ℕ) (hq : q ≤ A.card) :
    ∃ t ≤ n, (A.filter (fun j ↦ j.val < t)).card = q := by
  by_cases heq : q = A.card
  · refine ⟨n, le_rfl, ?_⟩
    simpa [heq] using A.filter_true_of_mem (fun j hj ↦ j.isLt)
  · have hlt : q < A.card := lt_of_le_of_ne hq heq
    let j : Fin A.card := ⟨q, hlt⟩
    refine ⟨(A.orderEmbOfFin rfl j).val, (A.orderEmbOfFin rfl j).isLt.le, ?_⟩
    simpa [j] using card_filter_lt_orderEmb A j

lemma axisGood_of_finiteAxisWalk_nonneg {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : ∀ t ≤ n, 0 ≤ (finiteAxisWalk H S t).1 ∧ 0 ≤ (finiteAxisWalk H S t).2) :
    AxisGood H S := by
  rw [AxisGood]
  constructor
  · rw [scheduleDownEquiv_fst_eq]
    intro q hq
    obtain ⟨t, htle, ht⟩ := filter_before_rank_card H q hq
    have hn := (h t htle).1
    rw [finiteAxisWalk_fst] at hn
    have hs : 0 ≤ ∑ j ∈ H.filter (fun j ↦ j.val < t), sign (S j) := by linarith
    rw [prefix_sign_nonneg_iff_false_card] at hs
    rw [← ht, downPrefix_compressedDown]
    exact hs
  · rw [scheduleDownEquiv_snd_eq]
    intro q hq
    obtain ⟨t, htle, ht⟩ := filter_before_rank_card Hᶜ q hq
    have hn := (h t htle).2
    rw [finiteAxisWalk_snd] at hn
    have hs : 0 ≤ ∑ j ∈ (Hᶜ).filter (fun j ↦ j.val < t), sign (S j) := by linarith
    rw [prefix_sign_nonneg_iff_false_card] at hs
    rw [← ht, downPrefix_compressedDown]
    exact hs

lemma coneRecord_implies_axisGood {n : ℕ} (x : Fin (2 * n) → Bool)
    (hrec : IsConeRecord (rademacherIncrement (extendBits n x)) n) :
    AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2 := by
  apply axisGood_of_finiteAxisWalk_nonneg
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    have hzero : pathPrefix n 0 = ∅ := by ext j; simp [mem_pathPrefix]
    simp [finiteAxisWalk, hzero]
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    let m := n - 1
    let r := t - 1
    have hrm : r ≤ m := by omega
    have hwalk := walk_sub_eq_reverse_suffix
      (rademacherIncrement (extendBits n x)) (m := m) (r := r) hrm
    have hmn : m + 1 = n := by omega
    have hmk : m - r = n - t := by omega
    have hrt : r + 1 = t := by omega
    rw [hmn, hmk, hrt] at hwalk
    have hk : n - t < n := by omega
    have hcone := hrec (n - t) hk
    rw [hwalk] at hcone
    have hnonneg := coneTransform_nonneg_of_inCone hcone
    rw [coneTransform_reverse_sum_eq_axisWalk x ht] at hnonneg
    exact hnonneg

lemma coneRecord_extend_iff_axisGood {n : ℕ} (x : Fin (2 * n) → Bool) :
    IsConeRecord (rademacherIncrement (extendBits n x)) n ↔
      AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2 :=
  ⟨coneRecord_implies_axisGood x, axisGood_implies_coneRecord x⟩

/-- Reindex a bit assignment on `Fin (2n)` as an assignment on the coordinate finset
`range (2n)`. -/
def rangeBitsEquiv (n : ℕ) :
    (Fin (2 * n) → Bool) ≃ ((Finset.range (2 * n) : Finset ℕ) → Bool) where
  toFun := bitsToRangePrefix
  invFun y j := y ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  left_inv x := by funext j; rfl
  right_inv y := by funext j; apply congrArg y; exact Subtype.ext rfl

/-- Good finite coefficient strings are exactly good axis paths. -/
def goodBitsEquivAxisGoodPath (n : ℕ) :
    {x : Fin (2 * n) → Bool // AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2} ≃
      AxisGoodPath n where
  toFun x := ⟨bitsAxisEquiv n x.1, x.property⟩
  invFun p := ⟨(bitsAxisEquiv n).symm p.1, by
    simpa using p.property⟩
  left_inv x := by apply Subtype.ext; exact (bitsAxisEquiv n).symm_apply_apply x.1
  right_inv p := by apply Subtype.ext; exact (bitsAxisEquiv n).apply_symm_apply p.1

lemma recordPrefixImage_eq_goodBits_image (n : ℕ) :
    (fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n =
      rangeBitsEquiv n ''
        {x : Fin (2 * n) → Bool |
          AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2} := by
  ext y
  constructor
  · rintro ⟨ω, hrec, rfl⟩
    let x : Fin (2 * n) → Bool := fun j ↦ ω j.val
    refine ⟨x, ?_, ?_⟩
    · apply (coneRecord_extend_iff_axisGood x).mp
      apply (isConeRecord_iff_of_prefix (ω := extendBits n x) (η := ω) ?_).mpr hrec
      intro k hk
      simp [x, extendBits, hk]
    · funext i
      rfl
  · rintro ⟨x, hgood, rfl⟩
    refine ⟨extendBits n x, ?_, ?_⟩
    · exact (coneRecord_extend_iff_axisGood x).mpr hgood
    · funext i
      exact extendBits_of_lt x (Finset.mem_range.mp i.property)

lemma card_recordPrefixImage_eq (n : ℕ) :
    ((fun (ω : ℕ → Bool) (i : (Finset.range (2 * n) : Finset ℕ)) ↦ ω i) ''
        coneRecordEvent n).ncard = Fintype.card (AxisGoodPath n) := by
  rw [recordPrefixImage_eq_goodBits_image,
    Set.ncard_image_of_injective _ (rangeBitsEquiv n).injective]
  change Nat.card
      {x : Fin (2 * n) → Bool //
        AxisGood (bitsAxisEquiv n x).1 (bitsAxisEquiv n x).2} = _
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (goodBitsEquivAxisGoodPath n)]

/-- The cone-record probability is exactly the quadrant-survival fraction, not merely bounded
below by it. -/
lemma coneRecordProbability_eq_axisGood_ratio (n : ℕ) :
    coneRecordProbability n =
      (Fintype.card (AxisGoodPath n) : ℝ) / (4 : ℝ) ^ n := by
  rw [coneRecordProbability_eq_prefixCard, card_recordPrefixImage_eq]

end

end

/-! ### Upstream module `Research/SharpBallotTerminal.lean` -/

lemma evenCentralMass_sq_upper (k : ℕ) :
    (2 * k + 1 : ℝ) * evenCentralMass k ^ 2 ≤ 1 := by
  induction k with
  | zero => norm_num [evenCentralMass, Nat.centralBinom]
  | succ k ih =>
      rw [evenCentralMass_succ]
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) + 1 by push_cast; ring]
      calc
        (2 * (↑k + 1) + 1) *
            (evenCentralMass k * ((2 * (k : ℝ) + 1) / (2 * (k + 1)))) ^ 2 ≤
          (2 * k + 1) * evenCentralMass k ^ 2 := by
            have hfac : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) ≤
                (2 * (k + 1)) ^ 2 := by nlinarith
            have he : 0 ≤ evenCentralMass k ^ 2 := sq_nonneg _
            field_simp
            nlinarith
        _ ≤ 1 := ih

lemma ballotMass_sq_upper_sharp (n : ℕ) :
    ballotMass n ^ 2 ≤ 1 / (n + 1 : ℝ) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ballotMass_even]
    rw [show (((2 * k : ℕ) : ℝ) + 1) = 2 * (k : ℝ) + 1 by push_cast; ring]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * k + 1))).2
    have h := evenCentralMass_sq_upper k
    nlinarith
  · have hodd : ballotMass (2 * k + 1) = evenCentralMass (k + 1) := by
      rw [ballotMass_odd, evenCentralMass_succ]
    rw [hodd]
    rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) + 2 by push_cast; ring]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * k + 2))).2
    have h := evenCentralMass_sq_upper (k + 1)
    push_cast at h
    nlinarith [sq_nonneg (evenCentralMass (k + 1))]

lemma ballotMass_sq_lower_sharp (n : ℕ) :
    1 / (2 * (n + 1 : ℝ)) ≤ ballotMass n ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ballotMass_even]
    by_cases hk : k = 0
    · subst k
      norm_num [evenCentralMass, Nat.centralBinom]
    · have h := evenCentralMass_sq_lower (Nat.one_le_iff_ne_zero.mpr hk)
      calc
        1 / (2 * ((2 * k : ℕ) + 1 : ℝ)) ≤ 1 / (4 * (k : ℝ)) := by
          have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
          apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((2 * k : ℕ) + 1))
            (by positivity : (0 : ℝ) < 4 * k)).2
          push_cast
          nlinarith
        _ ≤ evenCentralMass k ^ 2 := h
  · have hodd : ballotMass (2 * k + 1) = evenCentralMass (k + 1) := by
      rw [ballotMass_odd, evenCentralMass_succ]
    rw [hodd]
    have h := evenCentralMass_sq_lower (show 1 ≤ k + 1 by omega)
    convert h using 1 <;> push_cast <;> field_simp <;> ring

/-! ### Upstream module `Research/AxisCountExact.lean` -/

section

noncomputable local instance axisCountDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma sum_finsets_by_card (n : ℕ) (f : ℕ → ℕ) :
    (∑ H : Finset (Fin n), f H.card) =
      ∑ h ∈ Finset.range (n + 1), Nat.choose n h * f h := by
  let g : Finset (Fin n) → Fin (n + 1) := fun H ↦ ⟨H.card, by
    have := Finset.card_le_univ H
    simp only [Fintype.card_fin] at this
    omega⟩
  let F : ℕ → ℕ := fun h ↦
    ∑ H ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)), f H.card
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin n))) g
    (fun H ↦ f H.card)
  calc
    (∑ H : Finset (Fin n), f H.card) =
        ∑ j : Fin (n + 1),
          ∑ H ∈ (Finset.univ : Finset (Finset (Fin n))) with g H = j, f H.card :=
      hfib.symm
    _ = ∑ j : Fin (n + 1), F j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [F]
      apply Finset.sum_congr
      · ext H
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, g]
        exact Fin.ext_iff
      · intro H hH
        rfl
    _ = ∑ h ∈ Finset.range (n + 1), F h := Fin.sum_univ_eq_sum_range F (n + 1)
    _ = ∑ h ∈ Finset.range (n + 1), Nat.choose n h * f h := by
      apply Finset.sum_congr rfl
      intro h hh
      dsimp [F]
      calc
        (∑ H ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)), f H.card) =
            Nat.choose n h • f h := by
          simpa using Finset.sum_powersetCard h (Finset.univ : Finset (Fin n)) f
        _ = Nat.choose n h * f h := by simp [nsmul_eq_mul]

/-- Explicit schedule-cardinality convolution for the number of surviving axis paths. -/
def axisPathCountFormula (n : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (n + 1),
    Nat.choose n h * Nat.choose h (h / 2) * Nat.choose (n - h) ((n - h) / 2)

lemma card_axisGoodPath_eq_formula (n : ℕ) :
    Fintype.card (AxisGoodPath n) = axisPathCountFormula n := by
  rw [card_axisGoodPath]
  simp_rw [card_goodSigns]
  have hcompl (H : Finset (Fin n)) : Hᶜ.card = n - H.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  simp_rw [hcompl]
  simpa [axisPathCountFormula, mul_assoc] using
    (sum_finsets_by_card n
      (fun h ↦ Nat.choose h (h / 2) * Nat.choose (n - h) ((n - h) / 2)))

lemma axis_sum_range_even_odd (m : ℕ) (f : ℕ → ℕ) :
    (∑ h ∈ Finset.range (2 * m + 1), f h) =
      (∑ a ∈ Finset.range (m + 1), f (2 * a)) +
        ∑ a ∈ Finset.range m, f (2 * a + 1) := by
  rw [show 2 * m + 1 = (2 * m).succ by omega, Finset.sum_range_succ,
    sum_range_even_odd, Finset.sum_add_distrib, Finset.sum_range_succ]
  ring

lemma axis_sum_range_even_odd_succ (m : ℕ) (f : ℕ → ℕ) :
    (∑ h ∈ Finset.range (2 * m + 2), f h) =
      (∑ a ∈ Finset.range (m + 1), f (2 * a)) +
        ∑ a ∈ Finset.range (m + 1), f (2 * a + 1) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, sum_range_even_odd,
    Finset.sum_add_distrib]

lemma even_axis_summand (m a : ℕ) (ha : a ≤ m) :
    Nat.choose (2 * m) (2 * a) * Nat.choose (2 * a) a *
        Nat.choose (2 * m - 2 * a) (m - a) =
      Nat.choose (2 * m) m * Nat.choose m a * Nat.choose m a := by
  have h1 := Nat.choose_mul (n := 2 * m) (k := 2 * a) (s := a) (by omega)
  have h1' : Nat.choose (2 * m) (2 * a) * Nat.choose (2 * a) a =
      Nat.choose (2 * m) a * Nat.choose (2 * m - a) a := by
    simpa [show 2 * a - a = a by omega] using h1
  have h2 := Nat.choose_mul (n := 2 * m - a) (k := m) (s := a) ha
  have hsym : Nat.choose (2 * m - a) m = Nat.choose (2 * m - a) (m - a) := by
    calc
      Nat.choose (2 * m - a) m = Nat.choose (2 * m - a) (2 * m - a - m) :=
        (Nat.choose_symm (by omega : m ≤ 2 * m - a)).symm
      _ = Nat.choose (2 * m - a) (m - a) := by congr 1; omega
  rw [hsym] at h2
  have h2' : Nat.choose (2 * m - a) (m - a) * Nat.choose m a =
      Nat.choose (2 * m - a) a * Nat.choose (2 * m - 2 * a) (m - a) := by
    simpa only [show 2 * m - a - a = 2 * m - 2 * a by omega] using h2
  have h3 := Nat.choose_mul (n := 2 * m) (k := m) (s := a) ha
  have h3' : Nat.choose (2 * m) m * Nat.choose m a =
      Nat.choose (2 * m) a * Nat.choose (2 * m - a) (m - a) := h3
  calc
    _ = (Nat.choose (2 * m) a * Nat.choose (2 * m - a) a) *
        Nat.choose (2 * m - 2 * a) (m - a) := by rw [h1']
    _ = Nat.choose (2 * m) a *
        (Nat.choose (2 * m - a) a * Nat.choose (2 * m - 2 * a) (m - a)) := by ring
    _ = Nat.choose (2 * m) a *
        (Nat.choose (2 * m - a) (m - a) * Nat.choose m a) := by rw [← h2']
    _ = (Nat.choose (2 * m) a * Nat.choose (2 * m - a) (m - a)) *
        Nat.choose m a := by ring
    _ = (Nat.choose (2 * m) m * Nat.choose m a) * Nat.choose m a := by rw [← h3']
    _ = _ := by ring

lemma odd_axis_summand (m a : ℕ) (ha : a < m) :
    Nat.choose (2 * m) (2 * a + 1) * Nat.choose (2 * a + 1) a *
        Nat.choose (2 * m - (2 * a + 1)) ((2 * m - (2 * a + 1)) / 2) =
      Nat.choose (2 * m) m * Nat.choose m a * Nat.choose m (a + 1) := by
  have hfloor : (2 * m - (2 * a + 1)) / 2 = m - a - 1 := by omega
  rw [hfloor, show 2 * m - (2 * a + 1) = 2 * m - 2 * a - 1 by omega]
  have h1 := Nat.choose_mul (n := 2 * m) (k := 2 * a + 1) (s := a) (by omega)
  have h1' : Nat.choose (2 * m) (2 * a + 1) * Nat.choose (2 * a + 1) a =
      Nat.choose (2 * m) a * Nat.choose (2 * m - a) (a + 1) := by
    simpa only [show 2 * a + 1 - a = a + 1 by omega] using h1
  have h2 := Nat.choose_mul (n := 2 * m - a) (k := m) (s := a + 1) (by omega)
  have hsym : Nat.choose (2 * m - a) m = Nat.choose (2 * m - a) (m - a) := by
    calc
      Nat.choose (2 * m - a) m = Nat.choose (2 * m - a) (2 * m - a - m) :=
        (Nat.choose_symm (by omega : m ≤ 2 * m - a)).symm
      _ = Nat.choose (2 * m - a) (m - a) := by congr 1; omega
  rw [hsym] at h2
  have h2' : Nat.choose (2 * m - a) (m - a) * Nat.choose m (a + 1) =
      Nat.choose (2 * m - a) (a + 1) *
        Nat.choose (2 * m - 2 * a - 1) (m - a - 1) := by
    simpa only [show 2 * m - a - (a + 1) = 2 * m - 2 * a - 1 by omega,
      show m - (a + 1) = m - a - 1 by omega] using h2
  have h3 := Nat.choose_mul (n := 2 * m) (k := m) (s := a) (by omega)
  have h3' : Nat.choose (2 * m) m * Nat.choose m a =
      Nat.choose (2 * m) a * Nat.choose (2 * m - a) (m - a) := h3
  calc
    _ = (Nat.choose (2 * m) a * Nat.choose (2 * m - a) (a + 1)) *
        Nat.choose (2 * m - 2 * a - 1) (m - a - 1) := by rw [h1']
    _ = Nat.choose (2 * m) a *
        (Nat.choose (2 * m - a) (a + 1) *
          Nat.choose (2 * m - 2 * a - 1) (m - a - 1)) := by ring
    _ = Nat.choose (2 * m) a *
        (Nat.choose (2 * m - a) (m - a) * Nat.choose m (a + 1)) := by rw [← h2']
    _ = (Nat.choose (2 * m) a * Nat.choose (2 * m - a) (m - a)) *
        Nat.choose m (a + 1) := by ring
    _ = (Nat.choose (2 * m) m * Nat.choose m a) * Nat.choose m (a + 1) := by
      rw [← h3']
    _ = _ := by ring

lemma odd_total_axis_summand (m a : ℕ) (ha : a ≤ m) :
    Nat.choose (2 * m + 1) (2 * a) * Nat.choose (2 * a) a *
        Nat.choose (2 * m + 1 - 2 * a) ((2 * m + 1 - 2 * a) / 2) =
      Nat.choose (2 * m + 1) m * Nat.choose m a * Nat.choose (m + 1) a := by
  have hfloor : (2 * m + 1 - 2 * a) / 2 = m - a := by omega
  rw [hfloor]
  have h1 := Nat.choose_mul (n := 2 * m + 1) (k := 2 * a) (s := a) (by omega)
  have h1' : Nat.choose (2 * m + 1) (2 * a) * Nat.choose (2 * a) a =
      Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) a := by
    simpa only [show 2 * a - a = a by omega] using h1
  have h2 := Nat.choose_mul (n := 2 * m + 1 - a) (k := m + 1) (s := a) (by omega)
  have hsym₁ : Nat.choose (2 * m + 1 - a) (m + 1) =
      Nat.choose (2 * m + 1 - a) (m - a) := by
    calc
      Nat.choose (2 * m + 1 - a) (m + 1) =
          Nat.choose (2 * m + 1 - a) (2 * m + 1 - a - (m + 1)) :=
        (Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1 - a)).symm
      _ = Nat.choose (2 * m + 1 - a) (m - a) := by congr 1; omega
  have hsym₂ : Nat.choose (2 * m + 1 - 2 * a) (m + 1 - a) =
      Nat.choose (2 * m + 1 - 2 * a) (m - a) := by
    calc
      Nat.choose (2 * m + 1 - 2 * a) (m + 1 - a) =
          Nat.choose (2 * m + 1 - 2 * a)
            (2 * m + 1 - 2 * a - (m - a)) := by congr 1; omega
      _ = Nat.choose (2 * m + 1 - 2 * a) (m - a) :=
        Nat.choose_symm (by omega : m - a ≤ 2 * m + 1 - 2 * a)
  have h2norm : Nat.choose (2 * m + 1 - a) (m + 1) * Nat.choose (m + 1) a =
      Nat.choose (2 * m + 1 - a) a *
        Nat.choose (2 * m + 1 - 2 * a) (m + 1 - a) := by
    simpa only [show 2 * m + 1 - a - a = 2 * m + 1 - 2 * a by omega] using h2
  rw [hsym₁, hsym₂] at h2norm
  have h2' : Nat.choose (2 * m + 1 - a) (m - a) * Nat.choose (m + 1) a =
      Nat.choose (2 * m + 1 - a) a *
        Nat.choose (2 * m + 1 - 2 * a) (m - a) := h2norm
  have h3 := Nat.choose_mul (n := 2 * m + 1) (k := m) (s := a) ha
  have h3' : Nat.choose (2 * m + 1) m * Nat.choose m a =
      Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (m - a) := h3
  calc
    _ = (Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) a) *
        Nat.choose (2 * m + 1 - 2 * a) (m - a) := by rw [h1']
    _ = Nat.choose (2 * m + 1) a *
        (Nat.choose (2 * m + 1 - a) a *
          Nat.choose (2 * m + 1 - 2 * a) (m - a)) := by ring
    _ = Nat.choose (2 * m + 1) a *
        (Nat.choose (2 * m + 1 - a) (m - a) * Nat.choose (m + 1) a) := by rw [← h2']
    _ = (Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (m - a)) *
        Nat.choose (m + 1) a := by ring
    _ = (Nat.choose (2 * m + 1) m * Nat.choose m a) * Nat.choose (m + 1) a := by
      rw [← h3']
    _ = _ := by ring

lemma odd_total_axis_summand_odd (m a : ℕ) (ha : a ≤ m) :
    Nat.choose (2 * m + 1) (2 * a + 1) * Nat.choose (2 * a + 1) a *
        Nat.choose (2 * m + 1 - (2 * a + 1))
          ((2 * m + 1 - (2 * a + 1)) / 2) =
      Nat.choose (2 * m + 1) m * Nat.choose m a * Nat.choose (m + 1) (a + 1) := by
  have hfloor : (2 * m + 1 - (2 * a + 1)) / 2 = m - a := by omega
  rw [hfloor, show 2 * m + 1 - (2 * a + 1) = 2 * m - 2 * a by omega]
  have h1 := Nat.choose_mul (n := 2 * m + 1) (k := 2 * a + 1) (s := a) (by omega)
  have h1' : Nat.choose (2 * m + 1) (2 * a + 1) * Nat.choose (2 * a + 1) a =
      Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (a + 1) := by
    simpa only [show 2 * a + 1 - a = a + 1 by omega] using h1
  have h2 := Nat.choose_mul (n := 2 * m + 1 - a) (k := m + 1) (s := a + 1)
    (by omega)
  have hsym : Nat.choose (2 * m + 1 - a) (m + 1) =
      Nat.choose (2 * m + 1 - a) (m - a) := by
    calc
      Nat.choose (2 * m + 1 - a) (m + 1) =
          Nat.choose (2 * m + 1 - a) (2 * m + 1 - a - (m + 1)) :=
        (Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1 - a)).symm
      _ = Nat.choose (2 * m + 1 - a) (m - a) := by congr 1; omega
  rw [hsym] at h2
  have h2' : Nat.choose (2 * m + 1 - a) (m - a) * Nat.choose (m + 1) (a + 1) =
      Nat.choose (2 * m + 1 - a) (a + 1) *
        Nat.choose (2 * m - 2 * a) (m - a) := by
    simpa only [show 2 * m + 1 - a - (a + 1) = 2 * m - 2 * a by omega,
      show m + 1 - (a + 1) = m - a by omega] using h2
  have h3 := Nat.choose_mul (n := 2 * m + 1) (k := m) (s := a) ha
  have h3' : Nat.choose (2 * m + 1) m * Nat.choose m a =
      Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (m - a) := h3
  calc
    _ = (Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (a + 1)) *
        Nat.choose (2 * m - 2 * a) (m - a) := by rw [h1']
    _ = Nat.choose (2 * m + 1) a *
        (Nat.choose (2 * m + 1 - a) (a + 1) *
          Nat.choose (2 * m - 2 * a) (m - a)) := by ring
    _ = Nat.choose (2 * m + 1) a *
        (Nat.choose (2 * m + 1 - a) (m - a) * Nat.choose (m + 1) (a + 1)) := by
      rw [← h2']
    _ = (Nat.choose (2 * m + 1) a * Nat.choose (2 * m + 1 - a) (m - a)) *
        Nat.choose (m + 1) (a + 1) := by ring
    _ = (Nat.choose (2 * m + 1) m * Nat.choose m a) *
        Nat.choose (m + 1) (a + 1) := by rw [← h3']
    _ = _ := by ring

lemma choose_add_eq_sum_range (u v k : ℕ) :
    Nat.choose (u + v) k =
      ∑ a ∈ Finset.range (k + 1), Nat.choose u a * Nat.choose v (k - a) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma sum_choose_adjacent (m : ℕ) (hm : 0 < m) :
    (∑ a ∈ Finset.range m, Nat.choose m a * Nat.choose m (a + 1)) =
      Nat.choose (2 * m) (m - 1) := by
  rw [show 2 * m = m + m by omega, choose_add_eq_sum_range]
  rw [show m - 1 + 1 = m by omega]
  apply Finset.sum_congr rfl
  intro a ha
  have ham : a < m := Finset.mem_range.mp ha
  have hs : Nat.choose m (a + 1) = Nat.choose m (m - (a + 1)) :=
    (Nat.choose_symm (by omega : a + 1 ≤ m)).symm
  rw [hs]
  congr 2
  omega

lemma sum_choose_m_msucc_left (m : ℕ) :
    (∑ a ∈ Finset.range (m + 1), Nat.choose m a * Nat.choose (m + 1) a) =
      Nat.choose (2 * m + 1) m := by
  have hv := choose_add_eq_sum_range m (m + 1) (m + 1)
  rw [show m + (m + 1) = 2 * m + 1 by omega, Finset.sum_range_succ] at hv
  have hv' : Nat.choose (2 * m + 1) (m + 1) =
      ∑ a ∈ Finset.range (m + 1), Nat.choose m a * Nat.choose (m + 1) (m + 1 - a) := by
    simpa using hv
  have htop : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    calc
      Nat.choose (2 * m + 1) (m + 1) =
          Nat.choose (2 * m + 1) (2 * m + 1 - m) := by congr 1; omega
      _ = Nat.choose (2 * m + 1) m :=
        Nat.choose_symm (by omega : m ≤ 2 * m + 1)
  rw [htop] at hv'
  rw [hv']
  apply Finset.sum_congr rfl
  intro a ha
  have ham : a ≤ m := by have := Finset.mem_range.mp ha; omega
  have hs : Nat.choose (m + 1) a = Nat.choose (m + 1) (m + 1 - a) :=
    (Nat.choose_symm (by omega : a ≤ m + 1)).symm
  rw [hs]

lemma sum_choose_m_msucc_right (m : ℕ) :
    (∑ a ∈ Finset.range (m + 1), Nat.choose m a * Nat.choose (m + 1) (a + 1)) =
      Nat.choose (2 * m + 1) m := by
  rw [show 2 * m + 1 = m + (m + 1) by omega, choose_add_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a ha
  have ham : a ≤ m := by have := Finset.mem_range.mp ha; omega
  have hs : Nat.choose (m + 1) (a + 1) = Nat.choose (m + 1) (m + 1 - (a + 1)) :=
    (Nat.choose_symm (by omega : a + 1 ≤ m + 1)).symm
  rw [hs]
  congr 2
  omega

lemma axisPathCountFormula_even (m : ℕ) :
    axisPathCountFormula (2 * m) =
      Nat.choose (2 * m) m * Nat.choose (2 * m + 1) m := by
  by_cases hm : m = 0
  · subst m
    simp [axisPathCountFormula]
  unfold axisPathCountFormula
  rw [axis_sum_range_even_odd]
  have heven :
      (∑ a ∈ Finset.range (m + 1),
        Nat.choose (2 * m) (2 * a) * Nat.choose (2 * a) ((2 * a) / 2) *
          Nat.choose (2 * m - 2 * a) ((2 * m - 2 * a) / 2)) =
        Nat.choose (2 * m) m * Nat.choose (2 * m) m := by
    calc
      _ = ∑ a ∈ Finset.range (m + 1),
          Nat.choose (2 * m) m * Nat.choose m a * Nat.choose m a := by
        apply Finset.sum_congr rfl
        intro a ha
        have ham : a ≤ m := by have := Finset.mem_range.mp ha; omega
        simpa only [show (2 * a) / 2 = a by omega,
          show (2 * m - 2 * a) / 2 = m - a by omega] using
          even_axis_summand m a ham
      _ = Nat.choose (2 * m) m *
          (∑ a ∈ Finset.range (m + 1), (Nat.choose m a) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [Nat.sum_range_choose_sq]
  have hodd :
      (∑ a ∈ Finset.range m,
        Nat.choose (2 * m) (2 * a + 1) * Nat.choose (2 * a + 1) ((2 * a + 1) / 2) *
          Nat.choose (2 * m - (2 * a + 1)) ((2 * m - (2 * a + 1)) / 2)) =
        Nat.choose (2 * m) m * Nat.choose (2 * m) (m - 1) := by
    calc
      _ = ∑ a ∈ Finset.range m,
          Nat.choose (2 * m) m * Nat.choose m a * Nat.choose m (a + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ham : a < m := Finset.mem_range.mp ha
        simpa only [show (2 * a + 1) / 2 = a by omega] using odd_axis_summand m a ham
      _ = Nat.choose (2 * m) m *
          (∑ a ∈ Finset.range m, Nat.choose m a * Nat.choose m (a + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [sum_choose_adjacent m (Nat.pos_of_ne_zero hm)]
  rw [heven, hodd]
  have hp := Nat.choose_succ_succ (2 * m) (m - 1)
  have hms : m - 1 + 1 = m := by omega
  simp only [Nat.succ_eq_add_one, hms] at hp
  rw [show Nat.choose (2 * m + 1) m =
      Nat.choose (2 * m) m + Nat.choose (2 * m) (m - 1) by omega]
  ring

lemma axisPathCountFormula_odd (m : ℕ) :
    axisPathCountFormula (2 * m + 1) = 2 * (Nat.choose (2 * m + 1) m) ^ 2 := by
  unfold axisPathCountFormula
  rw [axis_sum_range_even_odd_succ]
  have heven :
      (∑ a ∈ Finset.range (m + 1),
        Nat.choose (2 * m + 1) (2 * a) * Nat.choose (2 * a) ((2 * a) / 2) *
          Nat.choose (2 * m + 1 - 2 * a) ((2 * m + 1 - 2 * a) / 2)) =
        (Nat.choose (2 * m + 1) m) ^ 2 := by
    calc
      _ = ∑ a ∈ Finset.range (m + 1),
          Nat.choose (2 * m + 1) m * Nat.choose m a * Nat.choose (m + 1) a := by
        apply Finset.sum_congr rfl
        intro a ha
        have ham : a ≤ m := by have := Finset.mem_range.mp ha; omega
        simpa only [show (2 * a) / 2 = a by omega] using
          odd_total_axis_summand m a ham
      _ = Nat.choose (2 * m + 1) m *
          (∑ a ∈ Finset.range (m + 1), Nat.choose m a * Nat.choose (m + 1) a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [sum_choose_m_msucc_left]; ring
  have hodd :
      (∑ a ∈ Finset.range (m + 1),
        Nat.choose (2 * m + 1) (2 * a + 1) *
          Nat.choose (2 * a + 1) ((2 * a + 1) / 2) *
          Nat.choose (2 * m + 1 - (2 * a + 1))
            ((2 * m + 1 - (2 * a + 1)) / 2)) =
        (Nat.choose (2 * m + 1) m) ^ 2 := by
    calc
      _ = ∑ a ∈ Finset.range (m + 1),
          Nat.choose (2 * m + 1) m * Nat.choose m a * Nat.choose (m + 1) (a + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ham : a ≤ m := by have := Finset.mem_range.mp ha; omega
        simpa only [show (2 * a + 1) / 2 = a by omega] using
          odd_total_axis_summand_odd m a ham
      _ = Nat.choose (2 * m + 1) m *
          (∑ a ∈ Finset.range (m + 1),
            Nat.choose m a * Nat.choose (m + 1) (a + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [sum_choose_m_msucc_right]; ring
  rw [heven, hodd]
  ring

/-- Exact count of quadrant-surviving paths at an even number of paired steps. -/
theorem card_axisGoodPath_even (m : ℕ) :
    Fintype.card (AxisGoodPath (2 * m)) =
      Nat.choose (2 * m) m * Nat.choose (2 * m + 1) m := by
  rw [card_axisGoodPath_eq_formula, axisPathCountFormula_even]

/-- Exact count of quadrant-surviving paths at an odd number of paired steps. -/
theorem card_axisGoodPath_odd (m : ℕ) :
    Fintype.card (AxisGoodPath (2 * m + 1)) =
      2 * (Nat.choose (2 * m + 1) m) ^ 2 := by
  rw [card_axisGoodPath_eq_formula, axisPathCountFormula_odd]

end

/-! ### Upstream module `Research/ConeSuffixDensity.lean` -/

section

noncomputable local instance coneSuffixDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- An unconstrained schedule/sign word of paired-step length `r`. -/
abbrev AxisWord (r : ℕ) := (Fin r → Bool) × (Fin r → Bool)

/-- Restriction of an axis path to its first `s` steps. -/
def axisPrefix {s r : ℕ} (p : AxisGoodPath (s + r)) :
    Finset (Fin s) × (Fin s → Bool) :=
  (Finset.univ.filter (fun i ↦ Fin.castAdd r i ∈ p.1.1),
    fun i ↦ p.1.2 (Fin.castAdd r i))

/-- The unconstrained final `r` steps of an axis path. -/
def axisSuffix {s r : ℕ} (p : AxisGoodPath (s + r)) : AxisWord r :=
  (fun i ↦ decide (Fin.natAdd s i ∈ p.1.1),
    fun i ↦ p.1.2 (Fin.natAdd s i))

lemma finiteAxisWalk_axisPrefix {s r : ℕ} (p : AxisGoodPath (s + r)) (t : ℕ)
    (ht : t ≤ s) :
    finiteAxisWalk (axisPrefix p).1 (axisPrefix p).2 t =
      finiteAxisWalk p.1.1 p.1.2 t := by
  apply Prod.ext
  · rw [finiteAxisWalk_fst, finiteAxisWalk_fst]
    congr 1
    apply Finset.sum_bij (fun i hi ↦ Fin.castAdd r i)
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨by simpa [axisPrefix] using hi.1, hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      exact Fin.castAdd_injective s r heq
    · intro j hj
      have hjt : j.val < t := (Finset.mem_filter.mp hj).2
      have hjs : j.val < s := lt_of_lt_of_le hjt ht
      let i : Fin s := ⟨j.val, hjs⟩
      have hji : Fin.castAdd r i = j := Fin.ext rfl
      refine ⟨i, ?_, hji⟩
      simp only [Finset.mem_filter]
      constructor
      · simp only [axisPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hji]
        exact (Finset.mem_filter.mp hj).1
      · exact hjt
    · intro i hi
      rfl
  · rw [finiteAxisWalk_snd, finiteAxisWalk_snd]
    congr 1
    apply Finset.sum_bij (fun i hi ↦ Fin.castAdd r i)
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨by simpa [axisPrefix] using hi.1, hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      exact Fin.castAdd_injective s r heq
    · intro j hj
      have hjt : j.val < t := (Finset.mem_filter.mp hj).2
      have hjs : j.val < s := lt_of_lt_of_le hjt ht
      let i : Fin s := ⟨j.val, hjs⟩
      have hji : Fin.castAdd r i = j := Fin.ext rfl
      refine ⟨i, ?_, hji⟩
      simp only [Finset.mem_filter]
      constructor
      · simp only [Finset.mem_compl, axisPrefix, Finset.mem_filter, Finset.mem_univ,
          true_and, not_iff_not]
        rw [hji]
        exact Finset.mem_compl.mp (Finset.mem_filter.mp hj).1
      · exact hjt
    · intro i hi
      rfl

/-- Prefixes of good axis paths remain good. -/
def axisGoodPrefix {s r : ℕ} (p : AxisGoodPath (s + r)) : AxisGoodPath s :=
  ⟨axisPrefix p, by
    apply axisGood_of_finiteAxisWalk_nonneg
    intro t ht
    rw [finiteAxisWalk_axisPrefix p t ht]
    exact p.property.finiteAxisWalk_nonneg t⟩

lemma axisGoodPrefix_suffix_injective (s r : ℕ) :
    Function.Injective (fun p : AxisGoodPath (s + r) ↦ (axisGoodPrefix p, axisSuffix p)) := by
  intro p q heq
  apply Subtype.ext
  apply Prod.ext
  · ext j
    apply Fin.addCases (motive := fun j : Fin (s + r) ↦ (j ∈ p.1.1 ↔ j ∈ q.1.1))
    · intro i
      have hp := congrArg (fun z ↦ (i ∈ z.1.1.1)) heq
      simpa [axisGoodPrefix, axisPrefix] using hp
    · intro i
      have hs := congrArg (fun z ↦ z.2.1 i) heq
      simpa [axisSuffix] using hs
  · funext j
    apply Fin.addCases (motive := fun j : Fin (s + r) ↦ p.1.2 j = q.1.2 j)
    · intro i
      have hp := congrArg (fun z ↦ z.1.1.2 i) heq
      simpa [axisGoodPrefix, axisPrefix] using hp
    · intro i
      have hs := congrArg (fun z ↦ z.2.2 i) heq
      simpa [axisSuffix] using hs

lemma card_axisWord (r : ℕ) : Fintype.card (AxisWord r) = 4 ^ r := by
  simp [AxisWord, Fintype.card_fun]
  rw [← mul_pow]
  norm_num

lemma card_axisGoodPath_even_to_odd (m : ℕ) :
    (m + 1) * Fintype.card (AxisGoodPath (2 * m + 1)) =
      2 * (2 * m + 1) * Fintype.card (AxisGoodPath (2 * m)) := by
  rw [card_axisGoodPath_even, card_axisGoodPath_odd]
  have h := Nat.choose_mul_succ_eq (2 * m) m
  have h' : Nat.choose (2 * m) m * (2 * m + 1) =
      Nat.choose (2 * m + 1) m * (m + 1) := by
    simpa only [show 2 * m + 1 - m = m + 1 by omega] using h
  calc
    (m + 1) * (2 * Nat.choose (2 * m + 1) m ^ 2) =
        2 * Nat.choose (2 * m + 1) m *
          (Nat.choose (2 * m + 1) m * (m + 1)) := by ring
    _ = 2 * Nat.choose (2 * m + 1) m *
          (Nat.choose (2 * m) m * (2 * m + 1)) := by rw [← h']
    _ = 2 * (2 * m + 1) *
          (Nat.choose (2 * m) m * Nat.choose (2 * m + 1) m) := by ring

lemma card_axisGoodPath_odd_to_even (m : ℕ) :
    (2 * m + 4) * Fintype.card (AxisGoodPath (2 * m + 2)) =
      4 * (2 * m + 3) * Fintype.card (AxisGoodPath (2 * m + 1)) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, card_axisGoodPath_even,
    card_axisGoodPath_odd]
  let D := Nat.choose (2 * m + 1) m
  let C := Nat.choose (2 * m + 2) (m + 1)
  let E := Nat.choose (2 * m + 3) (m + 1)
  have hsym : Nat.choose (2 * m + 1) (m + 1) = D := by
    dsimp [D]
    calc
      Nat.choose (2 * m + 1) (m + 1) =
          Nat.choose (2 * m + 1) (2 * m + 1 - m) := by congr 1; omega
      _ = Nat.choose (2 * m + 1) m := Nat.choose_symm (by omega)
  have hC : C = 2 * D := by
    calc
      C = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
        dsimp [C]
        simpa only [show 2 * m + 2 = (2 * m + 1) + 1 by omega] using
          Nat.choose_succ_succ' (2 * m + 1) m
      _ = D + D := by rw [hsym]
      _ = 2 * D := by ring
  have hmul := Nat.choose_mul_succ_eq (2 * m + 2) (m + 1)
  have hE : C * (2 * m + 3) = E * (m + 2) := by
    dsimp [C, E]
    simpa only [show 2 * m + 2 + 1 = 2 * m + 3 by omega,
      show 2 * m + 3 - (m + 1) = m + 2 by omega] using hmul
  change (2 * m + 4) * (C * E) = 4 * (2 * m + 3) * (2 * D ^ 2)
  calc
    (2 * m + 4) * (C * E) = 2 * C * (E * (m + 2)) := by ring
    _ = 2 * C * (C * (2 * m + 3)) := by rw [← hE]
    _ = 4 * (2 * m + 3) * (2 * D ^ 2) := by rw [hC]; ring

/-- Quadrant-survival mass among all unconstrained paired-step words. -/
noncomputable def axisGoodMass (n : ℕ) : ℝ :=
  (Fintype.card (AxisGoodPath n) : ℝ) / (4 : ℝ) ^ n

lemma axisGoodMass_even_to_odd (m : ℕ) :
    (2 * m + 2 : ℝ) * axisGoodMass (2 * m + 1) =
      (2 * m + 1 : ℝ) * axisGoodMass (2 * m) := by
  have hnat := card_axisGoodPath_even_to_odd m
  have hreal : (m + 1 : ℝ) * Fintype.card (AxisGoodPath (2 * m + 1)) =
      2 * (2 * m + 1 : ℝ) * Fintype.card (AxisGoodPath (2 * m)) := by
    exact_mod_cast hnat
  unfold axisGoodMass
  rw [show (4 : ℝ) ^ (2 * m + 1) = (4 : ℝ) ^ (2 * m) * 4 by
    rw [show 2 * m + 1 = (2 * m).succ by omega, pow_succ]]
  have hp : (0 : ℝ) < 4 ^ (2 * m) := by positivity
  field_simp
  nlinarith

lemma axisGoodMass_odd_to_even (m : ℕ) :
    (2 * m + 4 : ℝ) * axisGoodMass (2 * m + 2) =
      (2 * m + 3 : ℝ) * axisGoodMass (2 * m + 1) := by
  have hnat := card_axisGoodPath_odd_to_even m
  have hreal : (2 * m + 4 : ℝ) * Fintype.card (AxisGoodPath (2 * m + 2)) =
      4 * (2 * m + 3 : ℝ) * Fintype.card (AxisGoodPath (2 * m + 1)) := by
    exact_mod_cast hnat
  unfold axisGoodMass
  rw [show (4 : ℝ) ^ (2 * m + 2) = (4 : ℝ) ^ (2 * m + 1) * 4 by
    rw [show 2 * m + 2 = (2 * m + 1).succ by omega, pow_succ]]
  have hp : (0 : ℝ) < 4 ^ (2 * m + 1) := by positivity
  field_simp
  nlinarith

lemma axisGoodMass_nonneg (n : ℕ) : 0 ≤ axisGoodMass n := by
  unfold axisGoodMass
  positivity

lemma scaled_axisGoodMass_mono :
    Monotone (fun n : ℕ ↦ (n + 1 : ℝ) * axisGoodMass n) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hrec := axisGoodMass_even_to_odd m
    push_cast at *
    nlinarith
  · have hrec := axisGoodMass_odd_to_even m
    have hnonneg := axisGoodMass_nonneg (2 * m + 1)
    push_cast at *
    nlinarith

lemma axisGoodMass_scaled_le {s n : ℕ} (hsn : s ≤ n) :
    (s + 1 : ℝ) * axisGoodMass s ≤ (n + 1 : ℝ) * axisGoodMass n :=
  scaled_axisGoodMass_mono hsn

lemma card_axisGoodPath_pos (n : ℕ) : 0 < Fintype.card (AxisGoodPath n) := by
  rw [Fintype.card_pos_iff]
  let H : Finset (Fin n) := Finset.univ
  let S : Fin n → Bool := fun _ ↦ true
  refine ⟨⟨(H, S), ?_⟩⟩
  apply axisGood_of_finiteAxisWalk_nonneg
  intro t ht
  simp [finiteAxisWalk_fst, finiteAxisWalk_snd, H, S, sign]

lemma card_axisGoodPath_scaled_le (s r : ℕ) :
    (s + 1 : ℝ) * (4 : ℝ) ^ r * Fintype.card (AxisGoodPath s) ≤
      (s + r + 1 : ℝ) * Fintype.card (AxisGoodPath (s + r)) := by
  have h := axisGoodMass_scaled_le (show s ≤ s + r by omega)
  have hp : 0 ≤ (4 : ℝ) ^ (s + r) := by positivity
  have hm := mul_le_mul_of_nonneg_right h hp
  unfold axisGoodMass at hm
  rw [pow_add] at hm
  convert hm using 1 <;> push_cast
  · rfl
  · field_simp
  · field_simp

end

/-! ### Upstream module `Research/HorizontalMeanderTransfer.lean` -/

section

noncomputable local instance horizontalMeanderDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Axis schedule/sign paths for which only the horizontal compressed coordinate is a meander. -/
abbrev HorizontalGoodPath (n : ℕ) :=
  {p : Finset (Fin n) × (Fin n → Bool) //
    IsMeander (scheduleDownEquiv p.1 p.2).1}

/-- At fixed schedule, horizontal-good signs split into one meander and an unconstrained vertical
sign word. -/
noncomputable def horizontalGoodSignsEquiv {n : ℕ} (H : Finset (Fin n)) :
    {S : Fin n → Bool // IsMeander (scheduleDownEquiv H S).1} ≃
      MeanderPath H.card × Finset (Fin (Hᶜ).card) where
  toFun S := (⟨(scheduleDownEquiv H S.1).1, S.property⟩,
    (scheduleDownEquiv H S.1).2)
  invFun D := ⟨(scheduleDownEquiv H).symm (D.1.1, D.2), by
    rw [(scheduleDownEquiv H).apply_symm_apply]
    exact D.1.property⟩
  left_inv S := by
    apply Subtype.ext
    exact (scheduleDownEquiv H).symm_apply_apply S.1
  right_inv D := by
    have hz := (scheduleDownEquiv H).apply_symm_apply (D.1.1, D.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hz
    · change ((scheduleDownEquiv H) ((scheduleDownEquiv H).symm (D.1.1, D.2))).2 = D.2
      exact congrArg Prod.snd hz

lemma card_horizontalGoodSigns {n : ℕ} (H : Finset (Fin n)) :
    Fintype.card {S : Fin n → Bool // IsMeander (scheduleDownEquiv H S).1} =
      Nat.choose H.card (H.card / 2) * 2 ^ (Hᶜ).card := by
  rw [Fintype.card_congr (horizontalGoodSignsEquiv H), Fintype.card_prod,
    card_meanderPath]
  simp

/-- Separate a horizontal-good path into its schedule and constrained sign assignment. -/
def horizontalGoodEquivSigma (n : ℕ) :
    HorizontalGoodPath n ≃
      Σ H : Finset (Fin n),
        {S : Fin n → Bool // IsMeander (scheduleDownEquiv H S).1} where
  toFun p := ⟨p.1.1, p.1.2, p.property⟩
  invFun p := ⟨(p.1, p.2.1), p.2.property⟩
  left_inv p := by rfl
  right_inv p := by cases p; rfl

lemma card_horizontalGoodPath (n : ℕ) :
    Fintype.card (HorizontalGoodPath n) =
      ∑ H : Finset (Fin n),
        Nat.choose H.card (H.card / 2) * 2 ^ (Hᶜ).card := by
  rw [Fintype.card_congr (horizontalGoodEquivSigma n), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro H hH
  exact card_horizontalGoodSigns H

/-- Horizontal one-coordinate survival mass among all axis words. -/
noncomputable def horizontalGoodMass (n : ℕ) : ℝ :=
  (Fintype.card (HorizontalGoodPath n) : ℝ) / (4 : ℝ) ^ n

lemma horizontalGoodMass_eq_average_ballot (n : ℕ) :
    horizontalGoodMass n =
      (∑ H : Finset (Fin n), ballotMass H.card) / (2 : ℝ) ^ n := by
  rw [horizontalGoodMass, card_horizontalGoodPath]
  push_cast
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro H hH
  rw [ballotMass]
  have hcard := card_schedule_add_compl H
  have hp : (2 : ℝ) ^ H.card * (2 : ℝ) ^ (Hᶜ).card = (2 : ℝ) ^ n := by
    rw [← pow_add, hcard]
  rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
    rw [← mul_pow]; norm_num]
  rw [← hp]
  field_simp

/-- Group a sum over all finite subsets by their cardinality. -/
lemma sum_finsets_by_card_real (n : ℕ) (f : ℕ → ℝ) :
    (∑ H : Finset (Fin n), f H.card) =
      ∑ k : Fin (n + 1), (Nat.choose n k.val : ℝ) * f k.val := by
  let rank : Finset (Fin n) → Fin (n + 1) := fun H ↦
    ⟨H.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ H)⟩
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := rank) (f := fun H : Finset (Fin n) ↦ f H.card)]
  apply Finset.sum_congr rfl
  intro k hk
  have heq : (Finset.univ.filter fun H : Finset (Fin n) ↦ rank H = k) =
      Finset.powersetCard k.val Finset.univ := by
    ext H
    simp [rank, Fin.ext_iff]
  rw [heq]
  calc
    (∑ H ∈ Finset.powersetCard k.val Finset.univ, f H.card) =
        Nat.choose n k.val * f k.val := by
      simpa using Finset.sum_powersetCard k.val (Finset.univ : Finset (Fin n)) f
    _ = (Nat.choose n k.val : ℝ) * f k.val := by norm_cast

lemma choose_div_succ_eq (n k : ℕ) :
    (Nat.choose n k : ℝ) / (k + 1 : ℝ) =
      (Nat.choose (n + 1) (k + 1) : ℝ) / (n + 1 : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq n k
  have hreal : (n + 1 : ℝ) * Nat.choose n k =
      Nat.choose (n + 1) (k + 1) * (k + 1 : ℝ) := by exact_mod_cast hnat
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk : (0 : ℝ) < k + 1 := by positivity
  apply (div_eq_div_iff (ne_of_gt hk) (ne_of_gt hn)).2
  nlinarith

/-- The reciprocal-cardinality average of a uniform random subset is `O(1/n)`. -/
lemma sum_finsets_card_recip_le (n : ℕ) :
    (∑ H : Finset (Fin n), (1 : ℝ) / (H.card + 1 : ℝ)) ≤
      (2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
  have hgroup := sum_finsets_by_card_real n
    (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ))
  change (∑ H : Finset (Fin n),
    (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) H.card) ≤ _
  rw [hgroup]
  change (∑ k : Fin (n + 1),
    (fun j : ℕ ↦ (Nat.choose n j : ℝ) * (1 / (j + 1 : ℝ))) k.val) ≤ _
  have hfin := Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (Nat.choose n j : ℝ) * (1 / (j + 1 : ℝ))) (n + 1)
  rw [hfin]
  have hrewrite :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (1 / (k + 1 : ℝ))) =
      (1 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (Nat.choose n k : ℝ) * (1 / (k + 1 : ℝ)) =
        (Nat.choose n k : ℝ) / (k + 1 : ℝ) by ring,
      choose_div_succ_eq]
    ring
  rw [hrewrite]
  have htail :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℝ)) ≤
        (2 : ℝ) ^ (n + 1) := by
    have hsumNat := Nat.sum_range_choose (n + 1)
    have hsum :
        (∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ)) =
          (2 : ℝ) ^ (n + 1) := by exact_mod_cast hsumNat
    rw [Finset.sum_range_succ'] at hsum
    rw [← hsum]
    norm_num
  calc
    (1 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℝ) ≤
      (1 / (n + 1 : ℝ)) * (2 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left htail (div_nonneg (by norm_num) (by positivity))
    _ = (2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by ring

lemma horizontalGoodMass_sq_upper (n : ℕ) :
    horizontalGoodMass n ^ 2 ≤ 2 / (n + 1 : ℝ) := by
  rw [horizontalGoodMass_eq_average_ballot]
  let S : Finset (Finset (Fin n)) := Finset.univ
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := S) (f := fun H : Finset (Fin n) ↦ ballotMass H.card)
  have hsquares :
      (∑ H : Finset (Fin n), ballotMass H.card ^ 2) ≤
        (2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
    calc
      _ ≤ ∑ H : Finset (Fin n), (1 : ℝ) / (H.card + 1 : ℝ) := by
        apply Finset.sum_le_sum
        intro H hH
        exact ballotMass_sq_upper_sharp H.card
      _ ≤ _ := sum_finsets_card_recip_le n
  have hcard : (S.card : ℝ) = (2 : ℝ) ^ n := by
    dsimp [S]
    rw [Fintype.card_finset, Fintype.card_fin]
    norm_num
  have hsum :
      (∑ H : Finset (Fin n), ballotMass H.card) ^ 2 ≤
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) := by
    rw [hcard] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hsquares (by positivity))
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  calc
    (∑ H : Finset (Fin n), ballotMass H.card) ^ 2 ≤ _ := hsum
    _ = 2 / (n + 1 : ℝ) * ((2 : ℝ) ^ n) ^ 2 := by
      rw [show (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ]]
      field_simp

lemma ballotMass_lower_common (n : ℕ) (H : Finset (Fin n)) :
    1 / Real.sqrt (2 * (n + 1 : ℝ)) ≤ ballotMass H.card := by
  have hH : H.card ≤ n := by simpa using Finset.card_le_univ H
  have hc : 0 ≤ 1 / (2 * (n + 1 : ℝ)) := by positivity
  have hsqrt : (1 / Real.sqrt (2 * (n + 1 : ℝ))) ^ 2 =
      1 / (2 * (n + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  apply (sq_le_sq₀ (by positivity) (ballotMass_nonneg H.card)).1
  rw [hsqrt]
  calc
    1 / (2 * (n + 1 : ℝ)) ≤ 1 / (2 * (H.card + 1 : ℝ)) := by
      gcongr
    _ ≤ ballotMass H.card ^ 2 := ballotMass_sq_lower_sharp H.card

lemma horizontalGoodMass_sq_lower (n : ℕ) :
    1 / (2 * (n + 1 : ℝ)) ≤ horizontalGoodMass n ^ 2 := by
  rw [horizontalGoodMass_eq_average_ballot]
  let c : ℝ := 1 / Real.sqrt (2 * (n + 1 : ℝ))
  have hpoint (H : Finset (Fin n)) : c ≤ ballotMass H.card :=
    ballotMass_lower_common n H
  have hsum :
      (∑ _H : Finset (Fin n), c) ≤
        ∑ H : Finset (Fin n), ballotMass H.card :=
    Finset.sum_le_sum fun H hH ↦ hpoint H
  have hcard : (Fintype.card (Finset (Fin n)) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_finset, Fintype.card_fin]
    norm_num
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmean : c ≤
      (∑ H : Finset (Fin n), ballotMass H.card) / (2 : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    push_cast at hsum
    rw [hcard] at hsum
    apply (le_div_iff₀ hp).2
    simpa [mul_comm] using hsum
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hmean0 : 0 ≤
      (∑ H : Finset (Fin n), ballotMass H.card) / (2 : ℝ) ^ n := by
    exact div_nonneg (Finset.sum_nonneg fun H hH ↦ ballotMass_nonneg H.card) (by positivity)
  have hsquare := (sq_le_sq₀ hc0 hmean0).2 hmean
  have hcSq : c ^ 2 = 1 / (2 * (n + 1 : ℝ)) := by
    dsimp [c]
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  rw [hcSq] at hsquare
  exact hsquare

/-- Restrict a horizontal-good axis path to its first `s` global paired steps. -/
def horizontalAxisPrefix {s r : ℕ} (p : HorizontalGoodPath (s + r)) :
    Finset (Fin s) × (Fin s → Bool) :=
  (Finset.univ.filter (fun i ↦ Fin.castAdd r i ∈ p.1.1),
    fun i ↦ p.1.2 (Fin.castAdd r i))

/-- Its final `r` unconstrained axis steps. -/
def horizontalAxisSuffix {s r : ℕ} (p : HorizontalGoodPath (s + r)) : AxisWord r :=
  (fun i ↦ decide (Fin.natAdd s i ∈ p.1.1),
    fun i ↦ p.1.2 (Fin.natAdd s i))

lemma finiteAxisWalk_fst_horizontalPrefix {s r : ℕ} (p : HorizontalGoodPath (s + r))
    (t : ℕ) (ht : t ≤ s) :
    (finiteAxisWalk (horizontalAxisPrefix p).1 (horizontalAxisPrefix p).2 t).1 =
      (finiteAxisWalk p.1.1 p.1.2 t).1 := by
  rw [finiteAxisWalk_fst, finiteAxisWalk_fst]
  congr 1
  apply Finset.sum_bij (fun i hi ↦ Fin.castAdd r i)
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨by simpa [horizontalAxisPrefix] using hi.1, hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    exact Fin.castAdd_injective s r heq
  · intro j hj
    have hjt : j.val < t := (Finset.mem_filter.mp hj).2
    have hjs : j.val < s := lt_of_lt_of_le hjt ht
    let i : Fin s := ⟨j.val, hjs⟩
    have hji : Fin.castAdd r i = j := Fin.ext rfl
    refine ⟨i, ?_, hji⟩
    simp only [Finset.mem_filter]
    constructor
    · simp only [horizontalAxisPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hji]
      exact (Finset.mem_filter.mp hj).1
    · exact hjt
  · intro i hi
    rfl

lemma horizontalGood_fst_nonneg {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : IsMeander (scheduleDownEquiv H S).1) (t : ℕ) (ht : t ≤ n) :
    0 ≤ (finiteAxisWalk H S t).1 := by
  let q := (H.filter (fun x ↦ x.val < t)).card
  have hq : q ≤ H.card := Finset.card_filter_le _ _
  have hm := h q hq
  rw [scheduleDownEquiv_fst_eq, downPrefix_compressedDown] at hm
  rw [finiteAxisWalk_fst]
  have hsign := (prefix_sign_nonneg_iff_false_card
    (H.filter (fun x ↦ x.val < t)) S).2 hm
  positivity

lemma horizontalGood_of_fst_nonneg {n : ℕ} {H : Finset (Fin n)} {S : Fin n → Bool}
    (h : ∀ t ≤ n, 0 ≤ (finiteAxisWalk H S t).1) :
    IsMeander (scheduleDownEquiv H S).1 := by
  rw [scheduleDownEquiv_fst_eq]
  intro q hq
  obtain ⟨t, htle, ht⟩ := filter_before_rank_card H q hq
  have hn := h t htle
  rw [finiteAxisWalk_fst] at hn
  have hs : 0 ≤ ∑ j ∈ H.filter (fun j ↦ j.val < t), sign (S j) := by linarith
  rw [prefix_sign_nonneg_iff_false_card] at hs
  rw [← ht, downPrefix_compressedDown]
  exact hs

/-- Prefixes of horizontal-good paths remain horizontal-good. -/
def horizontalGoodPrefix {s r : ℕ} (p : HorizontalGoodPath (s + r)) :
    HorizontalGoodPath s :=
  ⟨horizontalAxisPrefix p, by
    apply horizontalGood_of_fst_nonneg
    intro t ht
    rw [finiteAxisWalk_fst_horizontalPrefix p t ht]
    exact horizontalGood_fst_nonneg p.property t (ht.trans (by omega))⟩

lemma horizontalGoodPrefix_suffix_injective (s r : ℕ) :
    Function.Injective (fun p : HorizontalGoodPath (s + r) ↦
      (horizontalGoodPrefix p, horizontalAxisSuffix p)) := by
  intro p q heq
  apply Subtype.ext
  apply Prod.ext
  · ext j
    apply Fin.addCases (motive := fun j : Fin (s + r) ↦ (j ∈ p.1.1 ↔ j ∈ q.1.1))
    · intro i
      have hp := congrArg (fun z ↦ (i ∈ z.1.1.1)) heq
      simpa [horizontalGoodPrefix, horizontalAxisPrefix] using hp
    · intro i
      have hs := congrArg (fun z ↦ z.2.1 i) heq
      simpa [horizontalAxisSuffix] using hs
  · funext j
    apply Fin.addCases (motive := fun j : Fin (s + r) ↦ p.1.2 j = q.1.2 j)
    · intro i
      have hp := congrArg (fun z ↦ z.1.1.2 i) heq
      simpa [horizontalGoodPrefix, horizontalAxisPrefix] using hp
    · intro i
      have hs := congrArg (fun z ↦ z.2.2 i) heq
      simpa [horizontalAxisSuffix] using hs

lemma card_horizontalGood_suffix_mem_le (s r : ℕ) (E : Finset (AxisWord r)) :
    Fintype.card {p : HorizontalGoodPath (s + r) // horizontalAxisSuffix p ∈ E} ≤
      Fintype.card (HorizontalGoodPath s) * E.card := by
  let f : {p : HorizontalGoodPath (s + r) // horizontalAxisSuffix p ∈ E} →
      HorizontalGoodPath s × E := fun p ↦
    (horizontalGoodPrefix p.1, ⟨horizontalAxisSuffix p.1, p.property⟩)
  have hcard := Fintype.card_le_of_injective f (by
    intro p q h
    apply Subtype.ext
    apply horizontalGoodPrefix_suffix_injective s r
    have hpref : horizontalGoodPrefix p.1 = horizontalGoodPrefix q.1 := congrArg Prod.fst h
    have hsuf : horizontalAxisSuffix p.1 = horizontalAxisSuffix q.1 :=
      congrArg (fun z ↦ z.2.1) h
    exact Prod.ext hpref hsuf)
  simpa [Fintype.card_prod, Fintype.card_coe] using hcard

lemma horizontalGoodPath_card_pos (n : ℕ) : 0 < Fintype.card (HorizontalGoodPath n) := by
  rw [Fintype.card_pos_iff]
  let H : Finset (Fin n) := Finset.univ
  let S : Fin n → Bool := fun _ ↦ true
  refine ⟨⟨(H, S), ?_⟩⟩
  apply horizontalGood_of_fst_nonneg
  intro t ht
  simp [finiteAxisWalk_fst, H, S, sign]

/-- Any event on the final `r` axis words pays only a square-root density factor when conditioning
on one compressed coordinate, rather than the linear factor for quadrant conditioning. -/
theorem horizontalGood_suffix_density_sq_le (s r : ℕ) (E : Finset (AxisWord r)) :
    ((Fintype.card {p : HorizontalGoodPath (s + r) //
          horizontalAxisSuffix p ∈ E} : ℝ) /
        Fintype.card (HorizontalGoodPath (s + r))) ^ 2 ≤
      (4 * (s + r + 1 : ℝ) / (s + 1 : ℝ)) *
        (((E.card : ℝ) / (4 : ℝ) ^ r) ^ 2) := by
  have hcardNat := card_horizontalGood_suffix_mem_le s r E
  have hcard :
      (Fintype.card {p : HorizontalGoodPath (s + r) //
        horizontalAxisSuffix p ∈ E} : ℝ) ≤
      Fintype.card (HorizontalGoodPath s) * E.card := by exact_mod_cast hcardNat
  have hden : (0 : ℝ) < Fintype.card (HorizontalGoodPath (s + r)) := by
    exact_mod_cast horizontalGoodPath_card_pos (s + r)
  have hmassPos : 0 < horizontalGoodMass (s + r) := by
    unfold horizontalGoodMass
    exact div_pos hden (by positivity)
  have hdensity :
      (Fintype.card {p : HorizontalGoodPath (s + r) //
          horizontalAxisSuffix p ∈ E} : ℝ) /
          Fintype.card (HorizontalGoodPath (s + r)) ≤
        (horizontalGoodMass s / horizontalGoodMass (s + r)) *
          ((E.card : ℝ) / (4 : ℝ) ^ r) := by
    apply (div_le_iff₀ hden).2
    calc
      (Fintype.card {p : HorizontalGoodPath (s + r) //
          horizontalAxisSuffix p ∈ E} : ℝ) ≤
        Fintype.card (HorizontalGoodPath s) * E.card := hcard
      _ = ((horizontalGoodMass s / horizontalGoodMass (s + r)) *
          ((E.card : ℝ) / (4 : ℝ) ^ r)) *
            Fintype.card (HorizontalGoodPath (s + r)) := by
        unfold horizontalGoodMass
        rw [pow_add]
        field_simp
  have hratioSq :
      (horizontalGoodMass s / horizontalGoodMass (s + r)) ^ 2 ≤
        4 * (s + r + 1 : ℝ) / (s + 1 : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hmassPos)).2
    have hlo := horizontalGoodMass_sq_lower (s + r)
    push_cast at hlo
    have hhi := horizontalGoodMass_sq_upper s
    have hfac : 0 ≤ 4 * (s + r + 1 : ℝ) / (s + 1 : ℝ) := by positivity
    calc
      horizontalGoodMass s ^ 2 ≤ 2 / (s + 1 : ℝ) := hhi
      _ = (4 * (s + r + 1 : ℝ) / (s + 1 : ℝ)) *
          (1 / (2 * (s + r + 1 : ℝ))) := by field_simp; norm_num
      _ ≤ (4 * (s + r + 1 : ℝ) / (s + 1 : ℝ)) *
          horizontalGoodMass (s + r) ^ 2 :=
        mul_le_mul_of_nonneg_left hlo hfac
  have hleft0 : 0 ≤
      (Fintype.card {p : HorizontalGoodPath (s + r) //
          horizontalAxisSuffix p ∈ E} : ℝ) /
        Fintype.card (HorizontalGoodPath (s + r)) := by positivity
  have hmassS0 : 0 ≤ horizontalGoodMass s := by
    unfold horizontalGoodMass
    positivity
  have hright0 : 0 ≤
      (horizontalGoodMass s / horizontalGoodMass (s + r)) *
        ((E.card : ℝ) / (4 : ℝ) ^ r) := by
    exact mul_nonneg (div_nonneg hmassS0 hmassPos.le) (by positivity)
  calc
    _ ≤ ((horizontalGoodMass s / horizontalGoodMass (s + r)) *
        ((E.card : ℝ) / (4 : ℝ) ^ r)) ^ 2 :=
      (sq_le_sq₀ hleft0 hright0).2 hdensity
    _ = (horizontalGoodMass s / horizontalGoodMass (s + r)) ^ 2 *
        (((E.card : ℝ) / (4 : ℝ) ^ r) ^ 2) := by ring
    _ ≤ (4 * (s + r + 1 : ℝ) / (s + 1 : ℝ)) *
        (((E.card : ℝ) / (4 : ℝ) ^ r) ^ 2) := by gcongr

end

/-! ### Upstream module `Research/AxisCoordinateCore.lean` -/

section

noncomputable local instance axisCoordinateCoreDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A schedule together with its horizontal compressed meander, forgetting all vertical signs. -/
abbrev HorizontalCore (n : ℕ) := Σ H : Finset (Fin n), MeanderPath H.card

/-- Full quadrant-good paths are horizontal cores decorated by a vertical meander. -/
noncomputable def axisGoodEquivHorizontalCore (n : ℕ) :
    AxisGoodPath n ≃ Σ c : HorizontalCore n, MeanderPath (c.1ᶜ).card where
  toFun p :=
    let d := goodSignsEquivMeanders p.1.1 ⟨p.1.2, p.property⟩
    ⟨⟨p.1.1, d.1⟩, d.2⟩
  invFun z :=
    let S := (goodSignsEquivMeanders z.1.1).symm (z.1.2, z.2)
    ⟨(z.1.1, S.1), S.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val
        ((goodSignsEquivMeanders p.1.1).symm_apply_apply ⟨p.1.2, p.property⟩)
  right_inv z := by
    cases z with
    | mk c v =>
      cases c with
      | mk H h =>
        have hz := (goodSignsEquivMeanders H).apply_symm_apply (h, v)
        change (⟨⟨H, ((goodSignsEquivMeanders H)
          ((goodSignsEquivMeanders H).symm (h, v))).1⟩,
          ((goodSignsEquivMeanders H)
            ((goodSignsEquivMeanders H).symm (h, v))).2⟩ :
          Σ c : HorizontalCore n, MeanderPath (c.1ᶜ).card) = ⟨⟨H, h⟩, v⟩
        rw [hz]

/-- One-coordinate-good paths are the same horizontal cores decorated by an arbitrary vertical
down-step set. -/
noncomputable def horizontalGoodEquivCore (n : ℕ) :
    HorizontalGoodPath n ≃ Σ c : HorizontalCore n, Finset (Fin (c.1ᶜ).card) where
  toFun p :=
    let d := horizontalGoodSignsEquiv p.1.1 ⟨p.1.2, p.property⟩
    ⟨⟨p.1.1, d.1⟩, d.2⟩
  invFun z :=
    let S := (horizontalGoodSignsEquiv z.1.1).symm (z.1.2, z.2)
    ⟨(z.1.1, S.1), S.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val
        ((horizontalGoodSignsEquiv p.1.1).symm_apply_apply ⟨p.1.2, p.property⟩)
  right_inv z := by
    cases z with
    | mk c v =>
      cases c with
      | mk H h =>
        have hz := (horizontalGoodSignsEquiv H).apply_symm_apply (h, v)
        change (⟨⟨H, ((horizontalGoodSignsEquiv H)
          ((horizontalGoodSignsEquiv H).symm (h, v))).1⟩,
          ((horizontalGoodSignsEquiv H)
            ((horizontalGoodSignsEquiv H).symm (h, v))).2⟩ :
          Σ c : HorizontalCore n, Finset (Fin (c.1ᶜ).card)) = ⟨⟨H, h⟩, v⟩
        rw [hz]

noncomputable def axisHorizontalCore {n : ℕ} (p : AxisGoodPath n) : HorizontalCore n :=
  (axisGoodEquivHorizontalCore n p).1

noncomputable def oneCoordinateHorizontalCore {n : ℕ}
    (p : HorizontalGoodPath n) : HorizontalCore n :=
  (horizontalGoodEquivCore n p).1

lemma card_sigma_core_mem {n : ℕ} (A : Finset (HorizontalCore n))
    (V : HorizontalCore n → Type*) [∀ c, Fintype (V c)] :
    Fintype.card {z : Σ c : HorizontalCore n, V c // z.1 ∈ A} =
      ∑ c ∈ A, Fintype.card (V c) := by
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv V (fun c ↦ c ∈ A)),
    Fintype.card_sigma]
  exact Finset.sum_attach A (fun c ↦ Fintype.card (V c))

lemma card_axisGood_core_mem (n : ℕ) (A : Finset (HorizontalCore n)) :
    Fintype.card {p : AxisGoodPath n // axisHorizontalCore p ∈ A} =
      ∑ c ∈ A, Nat.choose (c.1ᶜ).card ((c.1ᶜ).card / 2) := by
  let e := Equiv.subtypeEquiv (axisGoodEquivHorizontalCore n)
    (p := fun p ↦ axisHorizontalCore p ∈ A) (q := fun z ↦ z.1 ∈ A)
    (fun _ ↦ Iff.rfl)
  calc
    Fintype.card {p : AxisGoodPath n // axisHorizontalCore p ∈ A} =
        Fintype.card {z : Σ c : HorizontalCore n, MeanderPath (c.1ᶜ).card //
          z.1 ∈ A} := Fintype.card_congr e
    _ = ∑ c ∈ A, Fintype.card (MeanderPath (c.1ᶜ).card) :=
      card_sigma_core_mem A _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      exact card_meanderPath (c.1ᶜ).card

lemma card_horizontalGood_core_mem (n : ℕ) (A : Finset (HorizontalCore n)) :
    Fintype.card {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A} =
      ∑ c ∈ A, 2 ^ (c.1ᶜ).card := by
  let e := Equiv.subtypeEquiv (horizontalGoodEquivCore n)
    (p := fun p ↦ oneCoordinateHorizontalCore p ∈ A) (q := fun z ↦ z.1 ∈ A)
    (fun _ ↦ Iff.rfl)
  calc
    Fintype.card {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A} =
        Fintype.card {z : Σ c : HorizontalCore n, Finset (Fin (c.1ᶜ).card) //
          z.1 ∈ A} := Fintype.card_congr e
    _ = ∑ c ∈ A, Fintype.card (Finset (Fin (c.1ᶜ).card)) :=
      card_sigma_core_mem A _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      simp

lemma ballotMass_le_of_compl_balanced {n : ℕ} (H : Finset (Fin n))
    (hbal : n ≤ 4 * (Hᶜ).card) :
    ballotMass (Hᶜ).card ≤ 2 / Real.sqrt (n + 1 : ℝ) := by
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 hnpos
  have hright0 : 0 ≤ 2 / Real.sqrt (n + 1 : ℝ) := by positivity
  apply (sq_le_sq₀ (ballotMass_nonneg _) hright0).1
  have hsqrtSq : (Real.sqrt (n + 1 : ℝ)) ^ 2 = n + 1 := Real.sq_sqrt hnpos.le
  rw [div_pow, hsqrtSq]
  have hbalR : (n : ℝ) ≤ 4 * ((Hᶜ).card : ℝ) := by exact_mod_cast hbal
  calc
    ballotMass (Hᶜ).card ^ 2 ≤ 1 / ((Hᶜ).card + 1 : ℝ) :=
      ballotMass_sq_upper_sharp _
    _ ≤ 4 / (n + 1 : ℝ) := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < ((Hᶜ).card + 1 : ℝ))
        hnpos).2
      nlinarith
    _ = 2 ^ 2 / (n + 1 : ℝ) := by norm_num

/-- On schedules with at least one quarter vertical moves, imposing the second meander condition
costs at most `2/sqrt(n+1)` relative to imposing only horizontal survival, uniformly for every
family of horizontal cores. -/
theorem card_axisGood_core_mem_le_horizontal {n : ℕ} (A : Finset (HorizontalCore n))
    (hbal : ∀ c ∈ A, n ≤ 4 * (c.1ᶜ).card) :
    (Fintype.card {p : AxisGoodPath n // axisHorizontalCore p ∈ A} : ℝ) ≤
      (2 / Real.sqrt (n + 1 : ℝ)) *
        Fintype.card {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A} := by
  rw [card_axisGood_core_mem, card_horizontalGood_core_mem]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  have hb := ballotMass_le_of_compl_balanced c.1 (hbal c hc)
  have hp : (0 : ℝ) ≤ 2 ^ (c.1ᶜ).card := by positivity
  calc
    (Nat.choose (c.1ᶜ).card ((c.1ᶜ).card / 2) : ℝ) =
        ballotMass (c.1ᶜ).card * (2 : ℝ) ^ (c.1ᶜ).card := by
      unfold ballotMass
      field_simp
    _ ≤ (2 / Real.sqrt (n + 1 : ℝ)) * (2 : ℝ) ^ (c.1ᶜ).card :=
      mul_le_mul_of_nonneg_right hb hp

end

/-! ### Upstream module `Research/RademacherCharacteristic.lean` -/

lemma sum_bool_cexp_sign (a : ℝ) :
    (∑ b : Bool, Complex.exp (Complex.I * (a * sign b))) =
      2 * (Real.cos a : ℂ) := by
  rw [Fintype.sum_bool]
  rw [show sign true = (1 : ℝ) by simp [sign],
    show sign false = (-1 : ℝ) by simp [sign]]
  push_cast
  rw [show Complex.I * (↑a * (-1 : ℂ)) = (-a : ℂ) * Complex.I by ring,
    show Complex.I * (↑a * (1 : ℂ)) = (a : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-! ### Upstream module `Research/FiniteRademacherConcentration.lean` -/

section

noncomputable local instance finiteRademacherConcentrationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def finiteRademacherRealSum {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (e : ι → Bool) : ℝ :=
  ∑ i, sign (e i) * a i

noncomputable def finiteRademacherVariance {ι : Type*} [Fintype ι]
    (a : ι → ℝ) : ℝ :=
  ∑ i, (a i) ^ 2

lemma sum_bool_rexp_sign (x : ℝ) :
    (∑ b : Bool, Real.exp (sign b * x)) = 2 * Real.cosh x := by
  rw [Fintype.sum_bool]
  rw [show sign true = (1 : ℝ) by simp [sign],
    show sign false = (-1 : ℝ) by simp [sign]]
  rw [Real.cosh_eq]
  ring

lemma sum_rexp_finiteRademacherRealSum {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (lam : ℝ) :
    (∑ e : ι → Bool, Real.exp (lam * finiteRademacherRealSum a e)) =
      ∏ i : ι, 2 * Real.cosh (lam * a i) := by
  have hpoint (e : ι → Bool) :
      Real.exp (lam * finiteRademacherRealSum a e) =
        ∏ i : ι, Real.exp (sign (e i) * (lam * a i)) := by
    rw [← Real.exp_sum]
    congr 1
    unfold finiteRademacherRealSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ e : ι → Bool, Real.exp (lam * finiteRademacherRealSum a e)) =
        ∑ e : ι → Bool, ∏ i : ι,
          Real.exp (sign (e i) * (lam * a i)) := by
      apply Finset.sum_congr rfl
      intro e he
      exact hpoint e
    _ = ∏ i : ι, ∑ b : Bool, Real.exp (sign b * (lam * a i)) := by
      exact (Fintype.prod_sum
        (fun i : ι ↦ fun b : Bool ↦ Real.exp (sign b * (lam * a i)))).symm
    _ = ∏ i : ι, 2 * Real.cosh (lam * a i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact sum_bool_rexp_sign (lam * a i)

lemma finiteRademacher_mgf_bound {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (lam : ℝ) :
    (∑ e : ι → Bool, Real.exp (lam * finiteRademacherRealSum a e)) ≤
      (2 : ℝ) ^ Fintype.card ι *
        Real.exp (lam ^ 2 * finiteRademacherVariance a / 2) := by
  rw [sum_rexp_finiteRademacherRealSum]
  calc
    (∏ i : ι, 2 * Real.cosh (lam * a i)) ≤
        ∏ i : ι, 2 * Real.exp ((lam * a i) ^ 2 / 2) := by
      apply Finset.prod_le_prod
      · intro i hi
        positivity
      · intro i hi
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)
    _ = (2 : ℝ) ^ Fintype.card ι *
        Real.exp (lam ^ 2 * finiteRademacherVariance a / 2) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ]
      rw [← Real.exp_sum]
      congr 1
      unfold finiteRademacherVariance
      rw [Finset.mul_sum, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

noncomputable def finiteRademacherUpperTailProbability {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (T : ℝ) : ℝ :=
  (∑ e : ι → Bool,
    if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card ι

lemma finiteRademacherUpperTailProbability_le_mgf {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {T lam : ℝ} (hlam : 0 ≤ lam) :
    finiteRademacherUpperTailProbability a T ≤
      Real.exp (-lam * T + lam ^ 2 * finiteRademacherVariance a / 2) := by
  let D : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoint (e : ι → Bool) :
      (if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) ≤
        Real.exp (-lam * T) *
          Real.exp (lam * finiteRademacherRealSum a e) := by
    by_cases he : T ≤ finiteRademacherRealSum a e
    · rw [if_pos he, ← Real.exp_add]
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    · rw [if_neg he]
      positivity
  unfold finiteRademacherUpperTailProbability
  change (∑ e : ι → Bool,
    if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) / D ≤ _
  apply (div_le_iff₀ hD).2
  calc
    (∑ e : ι → Bool,
      if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) ≤
        ∑ e : ι → Bool,
          Real.exp (-lam * T) * Real.exp (lam * finiteRademacherRealSum a e) := by
      exact Finset.sum_le_sum fun e he ↦ hpoint e
    _ = Real.exp (-lam * T) *
        ∑ e : ι → Bool, Real.exp (lam * finiteRademacherRealSum a e) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-lam * T) *
        (D * Real.exp (lam ^ 2 * finiteRademacherVariance a / 2)) := by
      exact mul_le_mul_of_nonneg_left (by simpa [D] using finiteRademacher_mgf_bound a lam)
        (Real.exp_pos _).le
    _ = Real.exp (-lam * T + lam ^ 2 * finiteRademacherVariance a / 2) * D := by
      rw [Real.exp_add]
      ring

lemma finiteRademacherUpperTailProbability_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hV : 0 < finiteRademacherVariance a) :
    finiteRademacherUpperTailProbability a T ≤
      Real.exp (-(T ^ 2) / (2 * finiteRademacherVariance a)) := by
  have h := finiteRademacherUpperTailProbability_le_mgf a
    (T := T) (lam := T / finiteRademacherVariance a) (div_nonneg hT hV.le)
  convert h using 1
  field_simp
  ring

noncomputable def finiteRademacherAbsTailProbability {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (T : ℝ) : ℝ :=
  (∑ e : ι → Bool,
    if T ≤ |finiteRademacherRealSum a e| then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card ι

lemma finiteRademacherAbsTailProbability_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hV : 0 < finiteRademacherVariance a) :
    finiteRademacherAbsTailProbability a T ≤
      2 * Real.exp (-(T ^ 2) / (2 * finiteRademacherVariance a)) := by
  let D : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hD : 0 < D := by dsimp [D]; positivity
  have hneg (e : ι → Bool) :
      finiteRademacherRealSum (fun i ↦ -a i) e =
        -finiteRademacherRealSum a e := by
    unfold finiteRademacherRealSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hVneg : finiteRademacherVariance (fun i ↦ -a i) =
      finiteRademacherVariance a := by
    unfold finiteRademacherVariance
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hpoint (e : ι → Bool) :
      (if T ≤ |finiteRademacherRealSum a e| then (1 : ℝ) else 0) ≤
        (if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) +
          (if T ≤ finiteRademacherRealSum (fun i ↦ -a i) e then (1 : ℝ) else 0) := by
    rw [hneg]
    by_cases hp : 0 ≤ finiteRademacherRealSum a e
    · rw [abs_of_nonneg hp]
      split_ifs <;> norm_num
    · rw [abs_of_neg (lt_of_not_ge hp)]
      split_ifs <;> norm_num
  have hplus := finiteRademacherUpperTailProbability_le a hT hV
  have hminus := finiteRademacherUpperTailProbability_le (fun i ↦ -a i) hT (by simpa [hVneg] using hV)
  rw [hVneg] at hminus
  unfold finiteRademacherAbsTailProbability
  change (∑ e : ι → Bool,
    if T ≤ |finiteRademacherRealSum a e| then (1 : ℝ) else 0) / D ≤ _
  calc
    _ ≤ ((∑ e : ι → Bool,
          if T ≤ finiteRademacherRealSum a e then (1 : ℝ) else 0) +
        (∑ e : ι → Bool,
          if T ≤ finiteRademacherRealSum (fun i ↦ -a i) e then (1 : ℝ) else 0)) / D := by
      apply div_le_div_of_nonneg_right _ hD.le
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e he ↦ hpoint e
    _ = finiteRademacherUpperTailProbability a T +
        finiteRademacherUpperTailProbability (fun i ↦ -a i) T := by
      unfold finiteRademacherUpperTailProbability
      ring
    _ ≤ Real.exp (-(T ^ 2) / (2 * finiteRademacherVariance a)) +
        Real.exp (-(T ^ 2) / (2 * finiteRademacherVariance a)) :=
      add_le_add hplus hminus
    _ = _ := by ring

end

/-! ### Upstream module `Research/AxisScheduleTail.lean` -/

section

noncomputable local instance axisScheduleTailDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def finsetComplementEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃ Finset α where
  toFun A := Aᶜ
  invFun A := Aᶜ
  left_inv A := by simp
  right_inv A := by simp

/-- A Boolean word's false-set is the vertical schedule, so its complement is the horizontal
schedule. -/
noncomputable def boolEquivHorizontalSchedule (n : ℕ) :
    (Fin n → Bool) ≃ Finset (Fin n) :=
  (boolFunEquivFinset (Fin n)).trans (finsetComplementEquiv (Fin n))

@[simp] lemma boolEquivHorizontalSchedule_compl_card (n : ℕ) (e : Fin n → Bool) :
    ((boolEquivHorizontalSchedule n e)ᶜ).card =
      (Finset.univ.filter (fun i ↦ e i = false)).card := by
  simp [boolEquivHorizontalSchedule, finsetComplementEquiv, boolFunEquivFinset]

noncomputable def verticallyUnbalancedSchedules (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun H ↦ 4 * (Hᶜ).card < n

lemma finiteRademacher_ones_eq_card {n : ℕ} (e : Fin n → Bool) :
    finiteRademacherRealSum (fun _ : Fin n ↦ (1 : ℝ)) e =
      (n : ℝ) - 2 * ((Finset.univ.filter (fun i ↦ e i = false)).card : ℝ) := by
  unfold finiteRademacherRealSum
  simp only [mul_one]
  simpa using sum_sign_eq_card_sub_false (Finset.univ : Finset (Fin n)) e

lemma unbalanced_schedule_maps_to_tail {n : ℕ} (H : Finset (Fin n))
    (hH : H ∈ verticallyUnbalancedSchedules n) :
    (n : ℝ) / 2 ≤ finiteRademacherRealSum (fun _ : Fin n ↦ (1 : ℝ))
      ((boolEquivHorizontalSchedule n).symm H) := by
  rw [finiteRademacher_ones_eq_card]
  have hsmall : 4 * (Hᶜ).card < n := by
    simpa [verticallyUnbalancedSchedules] using hH
  have hcard := boolEquivHorizontalSchedule_compl_card n
    ((boolEquivHorizontalSchedule n).symm H)
  rw [(boolEquivHorizontalSchedule n).apply_symm_apply] at hcard
  rw [← hcard]
  have hsmallR : (4 : ℝ) * (Hᶜ).card < n := by exact_mod_cast hsmall
  push_cast
  nlinarith

lemma card_unbalancedSchedules_le_tail (n : ℕ) :
    (verticallyUnbalancedSchedules n).card ≤
      (Finset.univ.filter fun e : Fin n → Bool ↦
        (n : ℝ) / 2 ≤ finiteRademacherRealSum (fun _ : Fin n ↦ (1 : ℝ)) e).card := by
  apply Finset.card_le_card_of_injOn (f := fun H ↦ (boolEquivHorizontalSchedule n).symm H)
  · intro H hH
    simpa using unbalanced_schedule_maps_to_tail H hH
  · exact (boolEquivHorizontalSchedule n).symm.injective.injOn

lemma finiteRademacherVariance_ones (n : ℕ) :
    finiteRademacherVariance (fun _ : Fin n ↦ (1 : ℝ)) = n := by
  unfold finiteRademacherVariance
  simp

/-- Schedules with fewer than one quarter vertical moves have exponentially small uniform mass. -/
theorem verticallyUnbalancedSchedules_density_le (n : ℕ) (hn : 1 ≤ n) :
    ((verticallyUnbalancedSchedules n).card : ℝ) / (2 : ℝ) ^ n ≤
      Real.exp (-(n : ℝ) / 8) := by
  have hcardNat := card_unbalancedSchedules_le_tail n
  have hcard : ((verticallyUnbalancedSchedules n).card : ℝ) ≤
      ((Finset.univ.filter fun e : Fin n → Bool ↦
        (n : ℝ) / 2 ≤ finiteRademacherRealSum (fun _ : Fin n ↦ (1 : ℝ)) e).card : ℝ) := by
    exact_mod_cast hcardNat
  have hden : (0 : ℝ) < 2 ^ n := by positivity
  calc
    ((verticallyUnbalancedSchedules n).card : ℝ) / (2 : ℝ) ^ n ≤
        ((Finset.univ.filter fun e : Fin n → Bool ↦
          (n : ℝ) / 2 ≤ finiteRademacherRealSum (fun _ : Fin n ↦ (1 : ℝ)) e).card : ℝ) /
          (2 : ℝ) ^ n := div_le_div_of_nonneg_right hcard hden.le
    _ = finiteRademacherUpperTailProbability (fun _ : Fin n ↦ (1 : ℝ)) ((n : ℝ) / 2) := by
      unfold finiteRademacherUpperTailProbability
      congr 1
      · rw [Finset.card_filter]
        push_cast
        simp
        apply congrArg Finset.card
        ext e
        simp
      · simp
    _ ≤ Real.exp (-(((n : ℝ) / 2) ^ 2) /
          (2 * finiteRademacherVariance (fun _ : Fin n ↦ (1 : ℝ)))) := by
      apply finiteRademacherUpperTailProbability_le
      · positivity
      · rw [finiteRademacherVariance_ones]
        exact_mod_cast hn
    _ = Real.exp (-(n : ℝ) / 8) := by
      rw [finiteRademacherVariance_ones]
      congr 1
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      ring

abbrev VerticallyUnbalancedAxisPath (n : ℕ) :=
  {p : AxisGoodPath n // 4 * (p.1.1ᶜ).card < n}

lemma card_verticallyUnbalancedAxisPath_le (n : ℕ) :
    Fintype.card (VerticallyUnbalancedAxisPath n) ≤
      (verticallyUnbalancedSchedules n).card * 2 ^ n := by
  let f : VerticallyUnbalancedAxisPath n →
      (verticallyUnbalancedSchedules n) × (Fin n → Bool) := fun p ↦
    (⟨p.1.1.1, by simpa [verticallyUnbalancedSchedules] using p.property⟩, p.1.1.2)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z ↦ z.1.1) h
    · exact congrArg (fun z ↦ z.2) h
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun] using hc

/-- Under full quadrant conditioning, the schedules excluded by the one-coordinate comparison
still have exponentially small probability. -/
theorem verticallyUnbalancedAxisPath_density_le (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (VerticallyUnbalancedAxisPath n) : ℝ) /
        Fintype.card (AxisGoodPath n) ≤
      16 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  have hbadNat := card_verticallyUnbalancedAxisPath_le n
  have hbad : (Fintype.card (VerticallyUnbalancedAxisPath n) : ℝ) ≤
      (verticallyUnbalancedSchedules n).card * (2 : ℝ) ^ n := by
    exact_mod_cast hbadNat
  have hgood : (0 : ℝ) < Fintype.card (AxisGoodPath n) := by
    exact_mod_cast card_axisGoodPath_pos n
  have hpow : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hraw :
      (Fintype.card (VerticallyUnbalancedAxisPath n) : ℝ) / (4 : ℝ) ^ n ≤
        Real.exp (-(n : ℝ) / 8) := by
    calc
      _ ≤ ((verticallyUnbalancedSchedules n).card * (2 : ℝ) ^ n) /
          (4 : ℝ) ^ n := div_le_div_of_nonneg_right hbad hpow.le
      _ = ((verticallyUnbalancedSchedules n).card : ℝ) / (2 : ℝ) ^ n := by
        rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
          rw [← mul_pow]; norm_num]
        field_simp
      _ ≤ _ := verticallyUnbalancedSchedules_density_le n hn
  have hsurv := card_axisGoodPath_ratio_lower n
  have hsurv' : (1 / (16 * (n + 1 : ℝ))) * (4 : ℝ) ^ n ≤
      Fintype.card (AxisGoodPath n) := (le_div_iff₀ hpow).1 hsurv
  have hscale : (4 : ℝ) ^ n ≤
      16 * (n + 1 : ℝ) * Fintype.card (AxisGoodPath n) := by
    have hpos : 0 ≤ (16 * (n + 1 : ℝ)) := by positivity
    calc
      (4 : ℝ) ^ n = (16 * (n + 1 : ℝ)) *
          ((1 / (16 * (n + 1 : ℝ))) * (4 : ℝ) ^ n) := by field_simp
      _ ≤ (16 * (n + 1 : ℝ)) * Fintype.card (AxisGoodPath n) :=
        mul_le_mul_of_nonneg_left hsurv' hpos
  apply (div_le_iff₀ hgood).2
  calc
    (Fintype.card (VerticallyUnbalancedAxisPath n) : ℝ) ≤
        Real.exp (-(n : ℝ) / 8) * (4 : ℝ) ^ n :=
      (div_le_iff₀ hpow).1 hraw
    _ ≤ Real.exp (-(n : ℝ) / 8) *
        (16 * (n + 1 : ℝ) * Fintype.card (AxisGoodPath n)) :=
      mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
    _ = (16 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8)) *
        Fintype.card (AxisGoodPath n) := by ring

end

/-! ### Upstream module `Research/AxisCoordinateDensity.lean` -/

section

noncomputable local instance axisCoordinateDensityDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma horizontalGoodMass_le_two_div_sqrt (n : ℕ) :
    horizontalGoodMass n ≤ 2 / Real.sqrt (n + 1 : ℝ) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 hn
  have hmass0 : 0 ≤ horizontalGoodMass n := by
    unfold horizontalGoodMass
    positivity
  have hright0 : 0 ≤ 2 / Real.sqrt (n + 1 : ℝ) := by positivity
  apply (sq_le_sq₀ hmass0 hright0).1
  have hs := horizontalGoodMass_sq_upper n
  calc
    horizontalGoodMass n ^ 2 ≤ 2 / (n + 1 : ℝ) := hs
    _ ≤ 4 / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn.le
    _ = (2 / Real.sqrt (n + 1 : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn.le]
      norm_num

lemma axisGoodMass_pos (n : ℕ) : 0 < axisGoodMass n := by
  unfold axisGoodMass
  exact div_pos (by exact_mod_cast card_axisGoodPath_pos n) (by positivity)

/-- The product of the one-coordinate decoration cost and the ratio between one-coordinate and
quadrant survival masses is uniformly at most `64`. -/
lemma horizontal_to_axis_density_factor_le (n : ℕ) :
    (2 / Real.sqrt (n + 1 : ℝ)) *
        (horizontalGoodMass n / axisGoodMass n) ≤ 64 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 hn
  have hhor := horizontalGoodMass_le_two_div_sqrt n
  have haxis : 1 / (16 * (n + 1 : ℝ)) ≤ axisGoodMass n := by
    exact card_axisGoodPath_ratio_lower n
  have haxisPos := axisGoodMass_pos n
  rw [← mul_div_assoc]
  apply (div_le_iff₀ haxisPos).2
  have hfirst :
      (2 / Real.sqrt (n + 1 : ℝ)) * horizontalGoodMass n ≤
        4 / (n + 1 : ℝ) := by
    calc
      _ ≤ (2 / Real.sqrt (n + 1 : ℝ)) *
          (2 / Real.sqrt (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hhor (by positivity)
      _ = 4 / (n + 1 : ℝ) := by
        rw [← pow_two, div_pow, Real.sq_sqrt hn.le]
        norm_num
  calc
    (2 / Real.sqrt (n + 1 : ℝ)) * horizontalGoodMass n ≤
        4 / (n + 1 : ℝ) := hfirst
    _ = 64 * (1 / (16 * (n + 1 : ℝ))) := by field_simp; norm_num
    _ ≤ 64 * axisGoodMass n := mul_le_mul_of_nonneg_left haxis (by norm_num)

/-- Every balanced event depending only on the schedule and horizontal compressed meander has
quadrant-conditioned density at most 64 times its density under horizontal-only survival. -/
theorem axisGood_balanced_core_density_le_horizontal {n : ℕ}
    (A : Finset (HorizontalCore n))
    (hbal : ∀ c ∈ A, n ≤ 4 * (c.1ᶜ).card) :
    (Fintype.card {p : AxisGoodPath n // axisHorizontalCore p ∈ A} : ℝ) /
        Fintype.card (AxisGoodPath n) ≤
      64 * ((Fintype.card {p : HorizontalGoodPath n //
          oneCoordinateHorizontalCore p ∈ A} : ℝ) /
        Fintype.card (HorizontalGoodPath n)) := by
  have hcompare := card_axisGood_core_mem_le_horizontal A hbal
  have haxisCard : (0 : ℝ) < Fintype.card (AxisGoodPath n) := by
    exact_mod_cast card_axisGoodPath_pos n
  have hhorCard : (0 : ℝ) < Fintype.card (HorizontalGoodPath n) := by
    exact_mod_cast horizontalGoodPath_card_pos n
  have hpow : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hfactor := horizontal_to_axis_density_factor_le n
  have heq :
      ((2 / Real.sqrt (n + 1 : ℝ)) *
          Fintype.card {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A}) /
          Fintype.card (AxisGoodPath n) =
        ((2 / Real.sqrt (n + 1 : ℝ)) *
          (horizontalGoodMass n / axisGoodMass n)) *
          (Fintype.card {p : HorizontalGoodPath n //
              oneCoordinateHorizontalCore p ∈ A} /
            Fintype.card (HorizontalGoodPath n)) := by
    unfold horizontalGoodMass axisGoodMass
    field_simp
  calc
    _ ≤ ((2 / Real.sqrt (n + 1 : ℝ)) *
          Fintype.card {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A}) /
          Fintype.card (AxisGoodPath n) :=
      div_le_div_of_nonneg_right hcompare haxisCard.le
    _ = _ := heq
    _ ≤ 64 * (Fintype.card {p : HorizontalGoodPath n //
          oneCoordinateHorizontalCore p ∈ A} /
        Fintype.card (HorizontalGoodPath n)) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)

end

/-! ### Upstream module `Research/AxisTerminalCoordinateTransfer.lean` -/

section
set_option maxHeartbeats 2000000

section

noncomputable local instance axisTerminalCoordinateDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma card_subtype_eq_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Fintype.card {x : α // P x} = (Finset.univ.filter P).card :=
  Fintype.card_subtype P

/-- Generic terminal-event transfer for events determined by the horizontal coordinate core.
Balanced schedules pay the uniform factor `64`, one-coordinate survival pays the square-root
terminal factor, and unbalanced schedules are left as the explicit exponential error. -/
theorem axisGood_horizontal_terminal_event_density_le
    (s r : ℕ) (hsr : 1 ≤ s + r) (E : Finset (AxisWord r))
    (Q : HorizontalCore (s + r) → Prop)
    (EA : AxisGoodPath (s + r) → Prop)
    (haxis : ∀ p, EA p ↔ Q (axisHorizontalCore p))
    (hhorizontal : ∀ p : HorizontalGoodPath (s + r),
      horizontalAxisSuffix p ∈ E ↔ Q (oneCoordinateHorizontalCore p)) :
    (Fintype.card {p : AxisGoodPath (s + r) // EA p} : ℝ) /
        Fintype.card (AxisGoodPath (s + r)) ≤
      128 * Real.sqrt ((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
          ((E.card : ℝ) / (4 : ℝ) ^ r) +
        16 * (s + r + 1 : ℝ) * Real.exp (-(s + r : ℝ) / 8) := by
  let n := s + r
  let A : Finset (HorizontalCore n) := Finset.univ.filter fun c ↦
    Q c ∧ n ≤ 4 * (c.1ᶜ).card
  let X : Finset (AxisGoodPath n) := Finset.univ.filter EA
  let G : Finset (AxisGoodPath n) := Finset.univ.filter fun p ↦ axisHorizontalCore p ∈ A
  let B : Finset (AxisGoodPath n) := Finset.univ.filter fun p ↦ 4 * (p.1.1ᶜ).card < n
  let Y : Finset (HorizontalGoodPath n) := Finset.univ.filter fun p ↦
    oneCoordinateHorizontalCore p ∈ A
  let Z : Finset (HorizontalGoodPath n) := Finset.univ.filter fun p ↦
    horizontalAxisSuffix p ∈ E
  have hbal : ∀ c ∈ A, n ≤ 4 * (c.1ᶜ).card := by
    intro c hc
    simpa [A] using (Finset.mem_filter.mp hc).2.2
  have hXsub : X ⊆ G ∪ B := by
    intro p hp
    rw [Finset.mem_union]
    have hpX : EA p := by simpa [X] using hp
    by_cases hbad : 4 * (p.1.1ᶜ).card < n
    · exact Or.inr (by simp [B, hbad])
    · left
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      change axisHorizontalCore p ∈
        Finset.univ.filter (fun c ↦ Q c ∧ n ≤ 4 * (c.1ᶜ).card)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (haxis p).mp hpX, ?_⟩
      have hcoreSchedule : (axisHorizontalCore p).1 = p.1.1 := by
        rfl
      rw [hcoreSchedule]
      omega
  have hXcard : X.card ≤ G.card + B.card :=
    (Finset.card_le_card hXsub).trans (Finset.card_union_le G B)
  have hYsub : Y ⊆ Z := by
    intro p hp
    have hpA : oneCoordinateHorizontalCore p ∈ A := by simpa [Y] using hp
    have hQ : Q (oneCoordinateHorizontalCore p) := by
      exact (Finset.mem_filter.mp hpA).2.1
    simpa [Z] using (hhorizontal p).mpr hQ
  have hYcard : Y.card ≤ Z.card := Finset.card_le_card hYsub
  have hA := axisGood_balanced_core_density_le_horizontal (n := n) A hbal
  have hGcard : G.card = Fintype.card
      {p : AxisGoodPath n // axisHorizontalCore p ∈ A} := by
    rw [card_subtype_eq_filter]
  have hYcardEq : Y.card = Fintype.card
      {p : HorizontalGoodPath n // oneCoordinateHorizontalCore p ∈ A} := by
    rw [card_subtype_eq_filter]
  have hZcard : Z.card = Fintype.card
      {p : HorizontalGoodPath n // horizontalAxisSuffix p ∈ E} := by
    rw [card_subtype_eq_filter]
  have hXcardEq : X.card = Fintype.card {p : AxisGoodPath n // EA p} := by
    rw [card_subtype_eq_filter]
  have hBcard : B.card = Fintype.card (VerticallyUnbalancedAxisPath n) := by
    rw [card_subtype_eq_filter]
  rw [← hGcard, ← hYcardEq] at hA
  have hgoodPos : (0 : ℝ) < Fintype.card (AxisGoodPath n) := by
    exact_mod_cast card_axisGoodPath_pos n
  have hhorizPos : (0 : ℝ) < Fintype.card (HorizontalGoodPath n) := by
    exact_mod_cast horizontalGoodPath_card_pos n
  have hYdensity : (Y.card : ℝ) / Fintype.card (HorizontalGoodPath n) ≤
      (Z.card : ℝ) / Fintype.card (HorizontalGoodPath n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hYcard) hhorizPos.le
  have hcore : (G.card : ℝ) / Fintype.card (AxisGoodPath n) ≤
      64 * ((Z.card : ℝ) / Fintype.card (HorizontalGoodPath n)) := by
    exact hA.trans (mul_le_mul_of_nonneg_left hYdensity (by norm_num))
  have hsquare := horizontalGood_suffix_density_sq_le s r E
  rw [← hZcard] at hsquare
  let d : ℝ := (Z.card : ℝ) / Fintype.card (HorizontalGoodPath n)
  let p : ℝ := (E.card : ℝ) / (4 : ℝ) ^ r
  let R : ℝ := (n + 1 : ℝ) / (s + 1 : ℝ)
  have hR : 0 ≤ R := by dsimp [R, n]; positivity
  have hd : 0 ≤ d := by
    dsimp [d]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp : 0 ≤ p := by
    dsimp [p]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hsquare' : d ^ 2 ≤ 4 * R * p ^ 2 := by
    dsimp [d, p, R, n]
    convert hsquare using 1 <;> push_cast <;> ring
  have hlinear : d ≤ 2 * Real.sqrt R * p := by
    apply (sq_le_sq₀ hd (by positivity)).1
    calc
      d ^ 2 ≤ 4 * R * p ^ 2 := hsquare'
      _ = (2 * Real.sqrt R * p) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hR]
        ring
  have hbad := verticallyUnbalancedAxisPath_density_le n hsr
  rw [← hBcard] at hbad
  have hXreal : (X.card : ℝ) ≤ (G.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hXcard
  rw [← hXcardEq]
  change (X.card : ℝ) / Fintype.card (AxisGoodPath n) ≤ _
  calc
    (X.card : ℝ) / Fintype.card (AxisGoodPath n) ≤
        (G.card : ℝ) / Fintype.card (AxisGoodPath n) +
          (B.card : ℝ) / Fintype.card (AxisGoodPath n) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hXreal hgoodPos.le
    _ ≤ 64 * d + 16 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
      exact add_le_add hcore hbad
    _ ≤ 128 * Real.sqrt R * p +
        16 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
      apply add_le_add_left
      calc
        64 * d ≤ 64 * (2 * Real.sqrt R * p) :=
          mul_le_mul_of_nonneg_left hlinear (by norm_num)
        _ = 128 * Real.sqrt R * p := by ring
    _ = _ := by
      dsimp [R, p, n]
      push_cast
      ring

/-- Instance-independent `Nat.card` form of the terminal coordinate transfer. -/
theorem axisGood_horizontal_terminal_event_natCard_density_le
    (s r : ℕ) (hsr : 1 ≤ s + r)
    (E : Finset (AxisWord r))
    (Q : HorizontalCore (s + r) → Prop)
    (EA : AxisGoodPath (s + r) → Prop)
    (haxis : ∀ p : AxisGoodPath (s + r), EA p ↔ Q (axisHorizontalCore p))
    (hhorizontal : ∀ p : HorizontalGoodPath (s + r),
      horizontalAxisSuffix p ∈ E ↔ Q (oneCoordinateHorizontalCore p)) :
    (Nat.card {p : AxisGoodPath (s + r) // EA p} : ℝ) /
        Nat.card (AxisGoodPath (s + r)) ≤
      128 * Real.sqrt (((s : ℝ) + r + 1) / (s + 1)) *
          ((E.card : ℝ) / (4 : ℝ) ^ r) +
        16 * ((s : ℝ) + r + 1) * Real.exp (-((s : ℝ) + r) / 8) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact axisGood_horizontal_terminal_event_density_le s r hsr E Q EA haxis hhorizontal

end

end

/-! ### Upstream module `Research/CentralZeroFree.lean` -/

lemma littlewoodPolynomial_eval (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    (littlewoodPolynomial ω n).eval x =
      ∑ k ∈ Finset.range (n + 1), sign (ω k) * x ^ k := by
  rw [littlewoodPolynomial, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.eval_monomial]

lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

lemma abs_sum_tail_lt_one {ω : ℕ → Bool} {n : ℕ} {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |∑ k ∈ Finset.Icc 1 n, sign (ω k) * x ^ k| < 1 := by
  calc
    |∑ k ∈ Finset.Icc 1 n, sign (ω k) * x ^ k| ≤
        ∑ k ∈ Finset.Icc 1 n, |sign (ω k) * x ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Icc 1 n, |x| ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul, abs_sign, one_mul, abs_pow]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (abs_nonneg x) hx k
    _ < 1 := by
      have hs : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext k
        simp
      rw [hs, Finset.sum_Ico_eq_sum_range]
      rw [show (∑ k ∈ Finset.range (n + 1 - 1), (1 / 2 : ℝ) ^ (1 + k)) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k by
        rw [show n + 1 - 1 = n by omega, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_add]
        norm_num]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
      have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / ((1 / 2 : ℝ) - 1)) =
          1 - (1 / 2 : ℝ) ^ n := by
        field_simp
        ring
      rw [heq]
      exact sub_lt_self 1 hp

/-- A Littlewood polynomial cannot vanish in the closed central interval `[-1/2,1/2]`, because
its constant coefficient has modulus one while the geometric tail has modulus strictly below
one. -/
lemma littlewoodPolynomial_ne_zero_of_abs_le_half (ω : ℕ → Bool) (n : ℕ) (x : ℝ)
    (hx : |x| ≤ 1 / 2) :
    (littlewoodPolynomial ω n).eval x ≠ 0 := by
  rw [littlewoodPolynomial_eval]
  have hsplit : (∑ k ∈ Finset.range (n + 1), sign (ω k) * x ^ k) =
      sign (ω 0) + ∑ k ∈ Finset.Icc 1 n, sign (ω k) * x ^ k := by
    let f := fun k : ℕ ↦ sign (ω k) * x ^ k
    have ht := Finset.sum_Ico_eq_add_neg f (by omega : 1 ≤ n + 1)
    have hs : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k
      simp
    rw [hs] at ht
    have hzero : ∑ k ∈ Finset.range 1, f k = sign (ω 0) := by simp [f]
    rw [hzero] at ht
    dsimp only [f] at ht
    linarith
  rw [hsplit]
  intro hzero
  have heq : |sign (ω 0)| =
      |∑ k ∈ Finset.Icc 1 n, sign (ω k) * x ^ k| := by
    rw [← neg_eq_iff_add_eq_zero.mpr hzero, abs_neg]
  rw [abs_sign] at heq
  have hlt := abs_sum_tail_lt_one (ω := ω) (n := n) hx
  linarith

lemma central_not_mem_littlewood_rootSet (ω : ℕ → Bool) (n : ℕ) (x : ℝ)
    (hx : |x| ≤ 1 / 2) :
    x ∉ (littlewoodPolynomial ω n).rootSet ℝ := by
  intro hroot
  rw [Polynomial.mem_rootSet] at hroot
  have heval : (littlewoodPolynomial ω n).eval x = 0 := by
    simpa [Polynomial.aeval_def] using hroot.2
  exact littlewoodPolynomial_ne_zero_of_abs_le_half ω n x hx heval

/-! ### Upstream module `Research/UpperReduction.lean` -/

/-! ### Upstream module `Research/OneSidedReduction.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

local instance fairCoin_isProbabilityMeasure_oneSided : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

/-- Distinct roots on the positive endpoint-side half of `[-1,1]`. -/
noncomputable def rightRootCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioc (1 / 2 : ℝ) 1)

/-- Distinct roots on the negative endpoint-side half of `[-1,1]`. -/
noncomputable def leftRootCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ico (-1 : ℝ) (-1 / 2))

lemma innerRootSet_eq_left_union_right (ω : ℕ → Bool) (n : ℕ) :
    (littlewoodPolynomial ω n).rootSet ℝ ∩ {x : ℝ | |x| ≤ 1} =
      ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ico (-1 : ℝ) (-1 / 2)) ∪
      ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨hroot, hx⟩
    have hxunit : -1 ≤ x ∧ x ≤ 1 := by simpa [abs_le] using hx
    have hncentral : ¬ |x| ≤ 1 / 2 :=
      fun h ↦ central_not_mem_littlewood_rootSet ω n x h hroot
    rcases lt_or_ge x (-1 / 2) with hleft | hnleft
    · exact Or.inl ⟨hroot, ⟨hxunit.1, hleft⟩⟩
    · have hright : 1 / 2 < x := by
        by_contra hnot
        have hxhalf : x ≤ 1 / 2 := le_of_not_gt hnot
        apply hncentral
        rw [abs_le]
        constructor
        · linarith
        · exact hxhalf
      exact Or.inr ⟨hroot, ⟨hright, hxunit.2⟩⟩
  · rintro (⟨hroot, hx⟩ | ⟨hroot, hx⟩)
    · change -1 ≤ x ∧ x < -1 / 2 at hx
      refine ⟨hroot, ?_⟩
      change |x| ≤ 1
      rw [abs_le]
      exact ⟨hx.1, by linarith⟩
    · change 1 / 2 < x ∧ x ≤ 1 at hx
      refine ⟨hroot, ?_⟩
      change |x| ≤ 1
      rw [abs_le]
      exact ⟨by linarith, hx.2⟩

lemma disjoint_left_right_rootSets (ω : ℕ → Bool) (n : ℕ) :
    Disjoint
      ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ico (-1 : ℝ) (-1 / 2))
      ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxroot, hxleft⟩ ⟨_, hxright⟩
  change -1 ≤ x ∧ x < -1 / 2 at hxleft
  change 1 / 2 < x ∧ x ≤ 1 at hxright
  linarith

lemma innerRootCount_eq_left_add_right (ω : ℕ → Bool) (n : ℕ) :
    innerRootCount ω n = leftRootCount ω n + rightRootCount ω n := by
  rw [innerRootCount, leftRootCount, rightRootCount,
    innerRootSet_eq_left_union_right,
    Set.ncard_union_eq (disjoint_left_right_rootSets ω n)]

/-- Flip exactly the odd coefficient bits. -/
def oddTwist (ω : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if Even k then ω k else !(ω k)

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

lemma sign_oddTwist (ω : ℕ → Bool) (k : ℕ) :
    sign (oddTwist ω k) = (-1 : ℝ) ^ k * sign (ω k) := by
  by_cases hk : Even k
  · obtain ⟨j, rfl⟩ := hk
    simp [oddTwist, pow_mul]
  · have hkodd : Odd k := Nat.not_even_iff_odd.mp hk
    obtain ⟨j, rfl⟩ := hkodd
    simp [oddTwist, sign_not, pow_succ, pow_mul]

lemma littlewoodPolynomial_oddTwist_eval (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    (littlewoodPolynomial (oddTwist ω) n).eval x =
      (littlewoodPolynomial ω n).eval (-x) := by
  rw [littlewoodPolynomial_eval, littlewoodPolynomial_eval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sign_oddTwist, neg_pow]
  ring

lemma mem_littlewood_rootSet_iff_eval_eq_zero (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    x ∈ (littlewoodPolynomial ω n).rootSet ℝ ↔
      (littlewoodPolynomial ω n).eval x = 0 := by
  rw [Polynomial.mem_rootSet]
  have hp : littlewoodPolynomial ω n ≠ 0 := by
    intro hzero
    have h := littlewoodPolynomial_ne_zero_of_abs_le_half ω n 0 (by norm_num)
    rw [hzero, Polynomial.eval_zero] at h
    exact h rfl
  constructor
  · rintro ⟨_, h⟩
    simpa [Polynomial.aeval_def] using h
  · intro h
    refine ⟨hp, ?_⟩
    simpa [Polynomial.aeval_def] using h

lemma mem_rootSet_oddTwist_iff (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    x ∈ (littlewoodPolynomial (oddTwist ω) n).rootSet ℝ ↔
      -x ∈ (littlewoodPolynomial ω n).rootSet ℝ := by
  rw [mem_littlewood_rootSet_iff_eval_eq_zero,
    mem_littlewood_rootSet_iff_eval_eq_zero,
    littlewoodPolynomial_oddTwist_eval]

lemma rightRootCount_oddTwist (ω : ℕ → Bool) (n : ℕ) :
    rightRootCount (oddTwist ω) n = leftRootCount ω n := by
  rw [rightRootCount, leftRootCount]
  apply Set.ncard_congr (fun x _ ↦ -x)
  · intro x hx
    exact ⟨(mem_rootSet_oddTwist_iff ω n x).mp hx.1, by
      constructor <;> linarith [hx.2.1, hx.2.2]⟩
  · intro a b ha hb hab
    linarith
  · intro y hy
    refine ⟨-y, ?_, by ring⟩
    exact ⟨(mem_rootSet_oddTwist_iff ω n (-y)).mpr (by simpa using hy.1), by
      constructor <;> linarith [hy.2.1, hy.2.2]⟩

lemma fairCoin_map_not : Measure.map (fun b : Bool ↦ !b) fairCoin = fairCoin := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.singleton b)]
  have hpre : (fun c : Bool ↦ !c) ⁻¹' ({b} : Set Bool) = {!b} := by
    ext c
    cases b <;> cases c <;> simp
  rw [hpre, fairCoin_singleton, fairCoin_singleton]

lemma measurePreserving_oddTwist :
    MeasurePreserving oddTwist rademacherMeasure rademacherMeasure := by
  refine ⟨by unfold oddTwist; fun_prop, ?_⟩
  let f := fun i : ℕ ↦ fun b : Bool ↦ if Even i then b else !b
  change Measure.map (fun ω i ↦ f i (ω i))
      (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)) =
    Measure.infinitePi (fun _ : ℕ ↦ fairCoin)
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ fairCoin) (by intro i; dsimp [f]; fun_prop)]
  congr 1
  funext i
  by_cases hi : Even i
  · simp [f, hi]
  · simp [f, hi, fairCoin_map_not]

end

end

/-! ### Upstream module `Research/RootCountMeasurable.lean` -/

section
open _root_.MeasureTheory _root_.Set

/-- Restrict an infinite coefficient sequence to the coefficients through degree `n`. -/
def degreePrefix (n : ℕ) (ω : ℕ → Bool) : Fin (n + 1) → Bool :=
  fun i ↦ ω i.val

/-- Extend a finite degree prefix by `false`; values beyond degree `n` never affect `f_n`. -/
def extendDegreePrefix (n : ℕ) (x : Fin (n + 1) → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n + 1 then x ⟨k, h⟩ else false

lemma extendDegreePrefix_degreePrefix {n k : ℕ} (ω : ℕ → Bool) (hk : k ≤ n) :
    extendDegreePrefix n (degreePrefix n ω) k = ω k := by
  simp [extendDegreePrefix, degreePrefix, show k < n + 1 by omega]

lemma littlewoodPolynomial_eq_of_degree_prefix {ω η : ℕ → Bool} {n : ℕ}
    (h : ∀ k ≤ n, ω k = η k) :
    littlewoodPolynomial ω n = littlewoodPolynomial η n := by
  unfold littlewoodPolynomial
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  rw [h k hkn]

lemma rightRootCount_eq_of_degree_prefix {ω η : ℕ → Bool} {n : ℕ}
    (h : ∀ k ≤ n, ω k = η k) :
    rightRootCount ω n = rightRootCount η n := by
  unfold rightRootCount
  rw [littlewoodPolynomial_eq_of_degree_prefix h]

/-- The one-sided root count computed from a finite coefficient assignment. -/
noncomputable def finiteRightRootCount (n : ℕ) (x : Fin (n + 1) → Bool) : ℕ :=
  rightRootCount (extendDegreePrefix n x) n

lemma finiteRightRootCount_degreePrefix (n : ℕ) (ω : ℕ → Bool) :
    finiteRightRootCount n (degreePrefix n ω) = rightRootCount ω n := by
  apply rightRootCount_eq_of_degree_prefix
  intro k hk
  exact extendDegreePrefix_degreePrefix ω hk

lemma measurable_degreePrefix (n : ℕ) : Measurable (degreePrefix n) := by
  unfold degreePrefix
  fun_prop

lemma measurable_finiteRightRootCount (n : ℕ) : Measurable (finiteRightRootCount n) := by
  exact measurable_of_finite _

/-- For each degree, the positive-side distinct-root count is a measurable finite-cylinder random
variable. -/
lemma measurable_rightRootCount (n : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ rightRootCount ω n) := by
  have hcomp := (measurable_finiteRightRootCount n).comp (measurable_degreePrefix n)
  rw [show (fun ω : ℕ → Bool ↦ rightRootCount ω n) =
      finiteRightRootCount n ∘ degreePrefix n by
    funext ω
    exact (finiteRightRootCount_degreePrefix n ω).symm]
  exact hcomp

lemma measurable_leftRootCount (n : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ leftRootCount ω n) := by
  rw [show (fun ω : ℕ → Bool ↦ leftRootCount ω n) =
      (fun η : ℕ → Bool ↦ rightRootCount η n) ∘ oddTwist by
    funext ω
    exact (rightRootCount_oddTwist ω n).symm]
  exact (measurable_rightRootCount n).comp measurePreserving_oddTwist.measurable

end

/-! ### Upstream module `Research/IntegratedDescartes.lean` -/

section
open _root_.Set
/-- Polynomial obtained from `f_n` by the positive-axis Möbius substitution `x=t/(1+t)`. -/
noncomputable def mobiusPolynomial (ω : ℕ → Bool) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (sign (ω i)) * Polynomial.X ^ i *
      (1 + Polynomial.X) ^ (n - i)

lemma pow_mul_div_pow {t : ℝ} {i n : ℕ} (hi : i ≤ n) (h : 1 + t ≠ 0) :
    (1 + t) ^ n * (t / (1 + t)) ^ i = t ^ i * (1 + t) ^ (n - i) := by
  rw [div_pow]
  field_simp
  rw [show (1 + t) ^ n = (1 + t) ^ (n - i) * (1 + t) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

lemma mobiusPolynomial_eval (ω : ℕ → Bool) (n : ℕ) (t : ℝ) :
    (mobiusPolynomial ω n).eval t =
      ∑ i ∈ Finset.range (n + 1),
        sign (ω i) * t ^ i * (1 + t) ^ (n - i) := by
  rw [mobiusPolynomial, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

lemma mobiusPolynomial_eval_eq (ω : ℕ → Bool) (n : ℕ) {t : ℝ} (h : 1 + t ≠ 0) :
    (mobiusPolynomial ω n).eval t =
      (1 + t) ^ n * (littlewoodPolynomial ω n).eval (t / (1 + t)) := by
  rw [mobiusPolynomial_eval, littlewoodPolynomial_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  calc
    sign (ω i) * t ^ i * (1 + t) ^ (n - i) =
        sign (ω i) * (t ^ i * (1 + t) ^ (n - i)) := by ring
    _ = sign (ω i) * ((1 + t) ^ n * (t / (1 + t)) ^ i) := by
      rw [pow_mul_div_pow hin h]
    _ = (1 + t) ^ n * (sign (ω i) * (t / (1 + t)) ^ i) := by ring

lemma mobiusPolynomial_ne_zero (ω : ℕ → Bool) (n : ℕ) : mobiusPolynomial ω n ≠ 0 := by
  intro hzero
  have heval := mobiusPolynomial_eval_eq ω n (t := 0) (by norm_num)
  rw [hzero, Polynomial.eval_zero] at heval
  have hp := littlewoodPolynomial_ne_zero_of_abs_le_half ω n 0 (by norm_num)
  norm_num at heval
  exact hp heval.symm

/-- Möbius coordinate carrying `(0,1)` bijectively to the positive half-line. -/
noncomputable def positiveMobius (x : ℝ) : ℝ := x / (1 - x)

lemma positiveMobius_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < positiveMobius x := div_pos hx0 (sub_pos.mpr hx1)

lemma positiveMobius_back {x : ℝ} (hx1 : x < 1) :
    positiveMobius x / (1 + positiveMobius x) = x := by
  unfold positiveMobius
  field_simp [ne_of_gt (sub_pos.mpr hx1)]
  ring

lemma one_add_positiveMobius_ne_zero {x : ℝ} (hx1 : x < 1) :
    1 + positiveMobius x ≠ 0 := by
  have : 0 < 1 + positiveMobius x := by
    unfold positiveMobius
    rw [show 1 + x / (1 - x) = 1 / (1 - x) by
      field_simp [ne_of_gt (sub_pos.mpr hx1)] <;> ring]
    positivity
  exact ne_of_gt this

lemma positiveMobius_injective_on_Iio_one :
    Set.InjOn positiveMobius (Set.Iio (1 : ℝ)) := by
  intro x hx y hy heq
  unfold positiveMobius at heq
  have hxne : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  have hyne : 1 - y ≠ 0 := ne_of_gt (sub_pos.mpr hy)
  field_simp [hxne, hyne] at heq
  linarith

lemma positiveMobius_maps_root {ω : ℕ → Bool} {n : ℕ} {x : ℝ}
    (hroot : x ∈ (littlewoodPolynomial ω n).rootSet ℝ) (hx1 : x < 1) :
    positiveMobius x ∈ (mobiusPolynomial ω n).rootSet ℝ := by
  rw [mem_littlewood_rootSet_iff_eval_eq_zero] at hroot
  rw [Polynomial.mem_rootSet]
  constructor
  · exact mobiusPolynomial_ne_zero ω n
  · have heval : (mobiusPolynomial ω n).eval (positiveMobius x) = 0 := by
      rw [mobiusPolynomial_eval_eq ω n (one_add_positiveMobius_ne_zero hx1),
        positiveMobius_back hx1, hroot]
      simp
    simpa [Polynomial.aeval_def] using heval

/-- The number of distinct positive roots is bounded by the multiplicity-counted positive roots. -/
lemma ncard_positive_rootSet_le_countP (P : Polynomial ℝ) :
    Set.ncard (P.rootSet ℝ ∩ Set.Ioi 0) ≤ P.roots.countP (0 < ·) := by
  by_cases hP : P = 0
  · simp [hP]
  · let M := P.roots.filter (0 < ·)
    have hset : P.rootSet ℝ ∩ Set.Ioi 0 = (M.toFinset : Set ℝ) := by
      ext x
      simp [M, Polynomial.mem_rootSet, Polynomial.mem_roots hP, hP,
        Polynomial.IsRoot, Polynomial.aeval_def]
    rw [hset, Set.ncard_coe_finset, Multiset.countP_eq_card_filter]
    exact Multiset.toFinset_card_le M

/-- Distinct roots of `f_n` in `(1/2,1)` inject under the Möbius map into positive roots of the
transformed polynomial, hence are bounded by its coefficient sign variations. -/
lemma ncard_roots_Ioo_half_one_le_signVariations (ω : ℕ → Bool) (n : ℕ) :
    Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioo (1 / 2 : ℝ) 1) ≤
      (mobiusPolynomial ω n).signVariations := by
  let A := (littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioo (1 / 2 : ℝ) 1
  let B := (mobiusPolynomial ω n).rootSet ℝ ∩ Set.Ioi 0
  have hmap : positiveMobius '' A ⊆ B := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨positiveMobius_maps_root hx.1 hx.2.2,
      positiveMobius_pos (by linarith [hx.2.1]) hx.2.2⟩
  have hinj : Set.InjOn positiveMobius A :=
    positiveMobius_injective_on_Iio_one.mono (by
      intro x hx
      exact hx.2.2)
  calc
    A.ncard = (positiveMobius '' A).ncard := hinj.ncard_image.symm
    _ ≤ B.ncard := Set.ncard_le_ncard hmap (Set.toFinite B)
    _ ≤ (mobiusPolynomial ω n).roots.countP (0 < ·) :=
      ncard_positive_rootSet_le_countP _
    _ ≤ (mobiusPolynomial ω n).signVariations :=
      Polynomial.roots_countP_pos_le_signVariations _

end

/-! ### Upstream module `Research/TriangleSums.lean` -/

lemma sum_range_triangle_swap {M : Type*} [AddCommMonoid M]
    (j : ℕ) (f : ℕ → ℕ → M) :
    (∑ r ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (r + 1), f i r) =
      ∑ i ∈ Finset.range (j + 1), ∑ r ∈ Finset.Icc i j, f i r := by
  have hrow (r : ℕ) (hr : r ∈ Finset.range (j + 1)) :
      (∑ i ∈ Finset.range (r + 1), f i r) =
        ∑ i ∈ Finset.range (j + 1), if i ≤ r then f i r else 0 := by
    have hset : Finset.range (r + 1) =
        (Finset.range (j + 1)).filter (fun i ↦ i ≤ r) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      have hrj : r ≤ j := by
        have := Finset.mem_range.mp hr
        omega
      omega
    rw [hset, Finset.sum_filter]
  have hcol (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      (∑ r ∈ Finset.Icc i j, f i r) =
        ∑ r ∈ Finset.range (j + 1), if i ≤ r then f i r else 0 := by
    have hset : Finset.Icc i j =
        (Finset.range (j + 1)).filter (fun r ↦ i ≤ r) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.sum_filter]
  calc
    _ = ∑ r ∈ Finset.range (j + 1),
          ∑ i ∈ Finset.range (j + 1), if i ≤ r then f i r else 0 := by
      apply Finset.sum_congr rfl
      exact hrow
    _ = ∑ i ∈ Finset.range (j + 1),
          ∑ r ∈ Finset.range (j + 1), if i ≤ r then f i r else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hcol i hi).symm

/-! ### Upstream module `Research/WeightedHockey.lean` -/

lemma weighted_hockey_stick (q d : ℕ) :
    (∑ r ∈ Finset.range (d + 1), (d - r + 1) * Nat.choose (q + r) q) =
      Nat.choose (q + d + 2) d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hsplit :
          (∑ r ∈ Finset.range (d + 1 + 1), (d + 1 - r + 1) * Nat.choose (q + r) q) =
            (∑ r ∈ Finset.range (d + 1), (d - r + 1) * Nat.choose (q + r) q) +
              ∑ r ∈ Finset.range (d + 1 + 1), Nat.choose (q + r) q := by
        have hmain :
            (∑ r ∈ Finset.range (d + 1), (d + 1 - r + 1) * Nat.choose (q + r) q) =
              (∑ r ∈ Finset.range (d + 1), (d - r + 1) * Nat.choose (q + r) q) +
                ∑ r ∈ Finset.range (d + 1), Nat.choose (q + r) q := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r hr
          have hrd : r ≤ d := by
            have := Finset.mem_range.mp hr
            omega
          rw [show d + 1 - r + 1 = (d - r + 1) + 1 by omega,
            Nat.add_mul, one_mul]
        rw [Finset.sum_range_succ, hmain]
        have hchoose :
            (∑ r ∈ Finset.range (d + 1 + 1), Nat.choose (q + r) q) =
              (∑ r ∈ Finset.range (d + 1), Nat.choose (q + r) q) +
                Nat.choose (q + (d + 1)) q := by
          simpa using Finset.sum_range_succ (f := fun r ↦ Nat.choose (q + r) q) (d + 1)
        rw [hchoose]
        simp only [Nat.sub_self, zero_add, one_mul]
        ac_rfl
      rw [hsplit, ih]
      have hsum := Nat.sum_range_add_choose (d + 1) q
      have hsum' :
          (∑ r ∈ Finset.range (d + 1 + 1), Nat.choose (q + r) q) =
            Nat.choose (q + d + 2) (q + 1) := by
        calc
          _ = ∑ r ∈ Finset.range (d + 1 + 1), Nat.choose (r + q) q := by
            apply Finset.sum_congr rfl
            intro r _
            rw [add_comm]
          _ = Nat.choose (d + 1 + q + 1) (q + 1) := hsum
          _ = Nat.choose (q + d + 2) (q + 1) := by
            rw [show d + 1 + q + 1 = q + d + 2 by omega]
      rw [hsum']
      have hsym : Nat.choose (q + d + 2) (q + 1) =
          Nat.choose (q + d + 2) (d + 1) :=
        Nat.choose_symm_of_eq_add (show q + d + 2 = (q + 1) + (d + 1) by omega)
      rw [hsym]
      rw [show q + (d + 1) + 2 = (q + d + 2).succ by omega]
      simpa only [Nat.succ_eq_add_one] using
        (Nat.choose_succ_succ (q + d + 2) d).symm

lemma weighted_choose_convolution (n i j : ℕ) (hij : i ≤ j) (hjn : j + 2 ≤ n) :
    (∑ r ∈ Finset.Icc i j,
        (r - i + 1) * Nat.choose (n - 2 - r) (j - r)) =
      Nat.choose (n - i) (j - i) := by
  let q := n - j - 2
  let d := j - i
  have hqi : q + d = n - 2 - i := by
    dsimp [q, d]
    omega
  have hni : n - i = q + d + 2 := by omega
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  rw [show j + 1 - i = d + 1 by dsimp [d]; omega]
  calc
    (∑ s ∈ Finset.range (d + 1),
        (i + s - i + 1) * Nat.choose (n - 2 - (i + s)) (j - (i + s))) =
        ∑ s ∈ Finset.range (d + 1),
          (s + 1) * Nat.choose (q + (d - s)) q := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsd : s ≤ d := by
        have := Finset.mem_range.mp hs
        omega
      have hisj : i + s ≤ j := by
        dsimp [d] at hsd
        omega
      have htop : n - 2 - (i + s) = q + (d - s) := by omega
      have hbot : j - (i + s) = d - s := by
        dsimp [d]
        omega
      rw [Nat.add_sub_cancel_left, htop, hbot]
      have hsym : Nat.choose (q + (d - s)) (d - s) =
          Nat.choose (q + (d - s)) q := by
        rw [← Nat.choose_symm (by omega : q ≤ q + (d - s))]
        congr 1
        omega
      rw [hsym]
    _ = ∑ u ∈ Finset.range (d + 1),
          (d - u + 1) * Nat.choose (q + u) q := by
      rw [← Finset.sum_range_reflect
        (fun u ↦ (d - u + 1) * Nat.choose (q + u) q) (d + 1)]
      apply Finset.sum_congr rfl
      intro s hs
      have hsd : s ≤ d := by
        have := Finset.mem_range.mp hs
        omega
      rw [show d + 1 - 1 - s = d - s by omega,
        show d - (d - s) = s by omega]
    _ = Nat.choose (q + d + 2) d := weighted_hockey_stick q d
    _ = Nat.choose (n - i) (j - i) := by rw [hni]

/-! ### Upstream module `Research/IntegratedWalkCoefficients.lean` -/

/-- Ordinary and integrated Rademacher partial sums. -/
def rademacherPartialSum (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), sign (ω i)

def integratedRademacherSum (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), rademacherPartialSum ω r

lemma integratedRademacherSum_eq_weighted (ω : ℕ → Bool) (k : ℕ) :
    integratedRademacherSum ω k =
      ∑ i ∈ Finset.range (k + 1), (k - i + 1 : ℕ) * sign (ω i) := by
  simp only [integratedRademacherSum, rademacherPartialSum]
  rw [sum_range_triangle_swap]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul]
  rw [Nat.card_Icc]
  have hik : i ≤ k := by
    have := Finset.mem_range.mp hi
    omega
  rw [show k + 1 - i = k - i + 1 by omega]

/-- Explicit coefficient formula for the Möbius transform. -/
lemma mobiusPolynomial_coeff (ω : ℕ → Bool) (n j : ℕ) :
    (mobiusPolynomial ω n).coeff j =
      ∑ i ∈ Finset.range (min j n + 1),
        sign (ω i) * (Nat.choose (n - i) (j - i) : ℝ) := by
  rw [mobiusPolynomial]
  simp
  have hsub : Finset.range (min j n + 1) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  calc
    (∑ i ∈ Finset.range (n + 1),
        (Polynomial.C (sign (ω i)) * Polynomial.X ^ i *
          (1 + Polynomial.X) ^ (n - i)).coeff j) =
      ∑ i ∈ Finset.range (min j n + 1),
        (Polynomial.C (sign (ω i)) * Polynomial.X ^ i *
          (1 + Polynomial.X) ^ (n - i)).coeff j := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hi'
      have hin : i ≤ n := by
        have := Finset.mem_range.mp hi
        omega
      have hmin : min j n < i := by
        simp only [Finset.mem_range, not_lt] at hi'
        omega
      have hji : j < i := by
        by_cases hjn : j ≤ n
        · rw [min_eq_left hjn] at hmin
          exact hmin
        · rw [min_eq_right (le_of_not_ge hjn)] at hmin
          omega
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        if_neg (not_le.mpr hji), mul_zero]
    _ = ∑ i ∈ Finset.range (min j n + 1),
        sign (ω i) * (Nat.choose (n - i) (j - i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := by
        have := Finset.mem_range.mp hi
        omega
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        if_pos hij, Polynomial.coeff_one_add_X_pow]

lemma mobiusPolynomial_coeff_eq_integrated (ω : ℕ → Bool) (n j : ℕ)
    (hjn : j + 2 ≤ n) :
    (mobiusPolynomial ω n).coeff j =
      ∑ r ∈ Finset.range (j + 1), integratedRademacherSum ω r *
        (Nat.choose (n - 2 - r) (j - r) : ℝ) := by
  rw [mobiusPolynomial_coeff]
  rw [show min j n = j by omega]
  calc
    (∑ i ∈ Finset.range (j + 1),
        sign (ω i) * (Nat.choose (n - i) (j - i) : ℝ)) =
        ∑ i ∈ Finset.range (j + 1),
          ∑ r ∈ Finset.Icc i j,
            (((r - i + 1 : ℕ) : ℝ) * sign (ω i)) *
              (Nat.choose (n - 2 - r) (j - r) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := by
        have := Finset.mem_range.mp hi
        omega
      rw [← weighted_choose_convolution n i j hij hjn]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ r ∈ Finset.range (j + 1),
          ∑ i ∈ Finset.range (r + 1),
            (((r - i + 1 : ℕ) : ℝ) * sign (ω i)) *
              (Nat.choose (n - 2 - r) (j - r) : ℝ) := by
      rw [sum_range_triangle_swap]
    _ = ∑ r ∈ Finset.range (j + 1), integratedRademacherSum ω r *
        (Nat.choose (n - 2 - r) (j - r) : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [integratedRademacherSum_eq_weighted]
      rw [Finset.sum_mul]

/-! ### Upstream module `Research/ThirdIntegratedCoefficients.lean` -/

/-- The third iterated partial sum of the Rademacher coefficients. -/
def thirdIntegratedRademacherSum (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), integratedRademacherSum ω r

lemma choose_low_difference (n j i : ℕ) (hij : i < j) (hjn : j + 3 ≤ n) :
    (Nat.choose (n - 2 - i) (j - i) : ℝ) -
        Nat.choose (n - 2 - (i + 1)) (j - (i + 1)) =
      Nat.choose (n - 3 - i) (j - i) := by
  have htop : n - 2 - i = (n - 3 - i) + 1 := by omega
  have hbot : j - i = (j - (i + 1)) + 1 := by omega
  have htop' : n - 2 - (i + 1) = n - 3 - i := by omega
  rw [htop, hbot, htop']
  rw [Nat.choose_succ_succ']
  push_cast
  ring

/-- One more summation-by-parts step changes the low Möbius coefficients into positive Pascal
convolutions of the third integrated walk. -/
lemma mobiusPolynomial_coeff_eq_thirdIntegrated (ω : ℕ → Bool) (n j : ℕ)
    (hjn : j + 3 ≤ n) :
    (mobiusPolynomial ω n).coeff j =
      ∑ r ∈ Finset.range (j + 1), thirdIntegratedRademacherSum ω r *
        (Nat.choose (n - 3 - r) (j - r) : ℝ) := by
  rw [mobiusPolynomial_coeff_eq_integrated]
  · let A : ℕ → ℝ := fun r ↦ Nat.choose (n - 2 - r) (j - r)
    let T : ℕ → ℝ := integratedRademacherSum ω
    let U : ℕ → ℝ := thirdIntegratedRademacherSum ω
    have hparts := Finset.sum_range_by_parts A T (j + 1)
    have hpartial (i : ℕ) : (∑ r ∈ Finset.range (i + 1), T r) = U i := by
      rfl
    have hAj : A j = 1 := by simp [A]
    have hdiff (i : ℕ) (hi : i ∈ Finset.range j) : A (i + 1) - A i =
        -(Nat.choose (n - 3 - i) (j - i) : ℝ) := by
      have hij : i < j := Finset.mem_range.mp hi
      have h := choose_low_difference n j i hij hjn
      dsimp [A]
      linarith
    rw [show j + 1 - 1 = j by omega] at hparts
    simp only [hpartial] at hparts
    calc
      (∑ r ∈ Finset.range (j + 1), T r * A r) =
          ∑ r ∈ Finset.range (j + 1), A r • T r := by
        apply Finset.sum_congr rfl
        intro r _
        simp [mul_comm]
      _ = A j • U j - ∑ i ∈ Finset.range j, (A (i + 1) - A i) • U i := hparts
      _ = U j + ∑ i ∈ Finset.range j,
          U i * (Nat.choose (n - 3 - i) (j - i) : ℝ) := by
        rw [hAj]
        simp only [one_smul]
        have hs : (∑ i ∈ Finset.range j, (A (i + 1) - A i) • U i) =
            -(∑ i ∈ Finset.range j,
              U i * (Nat.choose (n - 3 - i) (j - i) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hdiff i hi]
          simp [mul_comm]
        rw [hs]
        ring
      _ = ∑ r ∈ Finset.range (j + 1), U r *
          (Nat.choose (n - 3 - r) (j - r) : ℝ) := by
        rw [Finset.sum_range_succ]
        simp
        ring
  · omega

/-! ### Upstream module `Research/FourthIntegratedCoefficients.lean` -/

/-- The fourth iterated partial sum of the Rademacher coefficients. -/
def fourthIntegratedRademacherSum (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), thirdIntegratedRademacherSum ω r

lemma choose_fourth_difference (n j i : ℕ) (hij : i < j) (hjn : j + 4 ≤ n) :
    (Nat.choose (n - 3 - i) (j - i) : ℝ) -
        Nat.choose (n - 3 - (i + 1)) (j - (i + 1)) =
      Nat.choose (n - 4 - i) (j - i) := by
  have htop : n - 3 - i = (n - 4 - i) + 1 := by omega
  have hbot : j - i = (j - (i + 1)) + 1 := by omega
  have htop' : n - 3 - (i + 1) = n - 4 - i := by omega
  rw [htop, hbot, htop']
  rw [Nat.choose_succ_succ']
  push_cast
  ring

/-- A fourth summation-by-parts step gives another positive Pascal convolution. -/
lemma mobiusPolynomial_coeff_eq_fourthIntegrated (ω : ℕ → Bool) (n j : ℕ)
    (hjn : j + 4 ≤ n) :
    (mobiusPolynomial ω n).coeff j =
      ∑ r ∈ Finset.range (j + 1), fourthIntegratedRademacherSum ω r *
        (Nat.choose (n - 4 - r) (j - r) : ℝ) := by
  rw [mobiusPolynomial_coeff_eq_thirdIntegrated]
  · let A : ℕ → ℝ := fun r ↦ Nat.choose (n - 3 - r) (j - r)
    let T : ℕ → ℝ := thirdIntegratedRademacherSum ω
    let U : ℕ → ℝ := fourthIntegratedRademacherSum ω
    have hparts := Finset.sum_range_by_parts A T (j + 1)
    have hpartial (i : ℕ) : (∑ r ∈ Finset.range (i + 1), T r) = U i := by rfl
    have hAj : A j = 1 := by simp [A]
    have hdiff (i : ℕ) (hi : i ∈ Finset.range j) : A (i + 1) - A i =
        -(Nat.choose (n - 4 - i) (j - i) : ℝ) := by
      have hij : i < j := Finset.mem_range.mp hi
      have h := choose_fourth_difference n j i hij hjn
      dsimp [A]
      linarith
    rw [show j + 1 - 1 = j by omega] at hparts
    simp only [hpartial] at hparts
    calc
      (∑ r ∈ Finset.range (j + 1), T r * A r) =
          ∑ r ∈ Finset.range (j + 1), A r • T r := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [mul_comm]
      _ = A j • U j - ∑ i ∈ Finset.range j, (A (i + 1) - A i) • U i := hparts
      _ = U j + ∑ i ∈ Finset.range j,
          U i * (Nat.choose (n - 4 - i) (j - i) : ℝ) := by
        rw [hAj]
        simp only [one_smul]
        have hs : (∑ i ∈ Finset.range j, (A (i + 1) - A i) • U i) =
            -(∑ i ∈ Finset.range j,
              U i * (Nat.choose (n - 4 - i) (j - i) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hdiff i hi]
          simp [mul_comm]
        rw [hs]
        ring
      _ = ∑ r ∈ Finset.range (j + 1), U r *
          (Nat.choose (n - 4 - r) (j - r) : ℝ) := by
        rw [Finset.sum_range_succ]
        simp
        ring
  · omega

/-! ### Upstream module `Research/SignVariationList.lean` -/

/-- Number of nonzero sign transitions in `l`, given the preceding nonzero sign `previous`.
The value `0` for `previous` means that no nonzero entry has yet occurred. -/
def signTransitions : SignType → List SignType → ℕ
  | _, [] => 0
  | previous, s :: l =>
      if s = 0 then signTransitions previous l
      else (if previous = 0 ∨ previous = s then 0 else 1) + signTransitions s l

lemma signTransitions_le_succ (p q : SignType) (l : List SignType) :
    signTransitions p l ≤ signTransitions q l + 1 := by
  induction l generalizing p q with
  | nil => simp [signTransitions]
  | cons s l ih =>
      by_cases hs : s = 0
      · simp only [signTransitions, if_pos hs]
        exact ih p q
      · simp only [signTransitions, if_neg hs]
        split_ifs <;> omega

/-- Replacing an entry `b` immediately following `a` by the positive adjacent addition `a+b`
cannot create a new sign transition in the remaining list. -/
lemma signTransitions_sign_add_le (a b : ℝ) (l : List SignType) :
    signTransitions (SignType.sign a) (SignType.sign (a + b) :: l) ≤
      signTransitions (SignType.sign a) (SignType.sign b :: l) := by
  have hpn := signTransitions_le_succ (1 : SignType) (-1 : SignType) l
  have hnp := signTransitions_le_succ (-1 : SignType) (1 : SignType) l
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have hab : a + b < 0 := by linarith
      simp [signTransitions, sign_neg ha, sign_neg hb, sign_neg hab]
    · subst b
      simp [signTransitions, sign_neg ha]
    · rcases lt_trichotomy (a + b) 0 with hab | hab | hab
      · simp [signTransitions, sign_neg ha, sign_pos hb, sign_neg hab]
        omega
      · rw [hab]
        simp [signTransitions, sign_neg ha, sign_pos hb]
        omega
      · simp [signTransitions, sign_neg ha, sign_pos hb, sign_pos hab]
  · subst a
    simp [signTransitions]
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · rcases lt_trichotomy (a + b) 0 with hab | hab | hab
      · simp [signTransitions, sign_pos ha, sign_neg hb, sign_neg hab]
      · rw [hab]
        simp [signTransitions, sign_pos ha, sign_neg hb]
        omega
      · simp [signTransitions, sign_pos ha, sign_neg hb, sign_pos hab]
        omega
    · subst b
      simp [signTransitions, sign_pos ha]
    · have hab : 0 < a + b := by linarith
      simp [signTransitions, sign_pos ha, sign_pos hb, sign_pos hab]

lemma signTransitions_cons_le_of_le (p s : SignType) (hs : s ≠ 0)
    {l₁ l₂ : List SignType} (h : signTransitions s l₁ ≤ signTransitions s l₂) :
    signTransitions p (s :: l₁) ≤ signTransitions p (s :: l₂) := by
  rw [signTransitions, signTransitions, if_neg hs, if_neg hs]
  omega

lemma signTransitions_adjacent_add_pair_le (p : SignType) (a b : ℝ)
    (l : List SignType) :
    signTransitions p (SignType.sign a :: SignType.sign (a + b) :: l) ≤
      signTransitions p (SignType.sign a :: SignType.sign b :: l) := by
  by_cases ha : SignType.sign a = 0
  · have haz : a = 0 := sign_eq_zero_iff.mp ha
    subst a
    simp [signTransitions]
  · apply signTransitions_cons_le_of_le p (SignType.sign a) ha
    exact signTransitions_sign_add_le a b l

/-- Add the entry at `j-1` to the entry at `j`, leaving every other list entry fixed. -/
def adjacentAddAt : ℕ → List ℝ → List ℝ
  | _, [] => []
  | _, [a] => [a]
  | 0, a :: b :: l => a :: b :: l
  | 1, a :: b :: l => a :: (a + b) :: l
  | j + 2, a :: b :: l => a :: adjacentAddAt (j + 1) (b :: l)

lemma signTransitions_adjacentAddAt_le (p : SignType) (j : ℕ) (l : List ℝ) :
    signTransitions p ((adjacentAddAt j l).map SignType.sign) ≤
      signTransitions p (l.map SignType.sign) := by
  induction j generalizing p l with
  | zero =>
      cases l with
      | nil => simp [adjacentAddAt, signTransitions]
      | cons a l =>
          cases l with
          | nil => simp [adjacentAddAt, signTransitions]
          | cons b l => simp [adjacentAddAt]
  | succ j ih =>
      cases l with
      | nil => simp [adjacentAddAt, signTransitions]
      | cons a l =>
          cases l with
          | nil => simp [adjacentAddAt, signTransitions]
          | cons b l =>
              cases j with
              | zero =>
                  simpa [adjacentAddAt] using
                    signTransitions_adjacent_add_pair_le p a b (l.map SignType.sign)
              | succ j =>
                  simp only [adjacentAddAt, List.map_cons]
                  by_cases ha : SignType.sign a = 0
                  · rw [signTransitions, signTransitions, if_pos ha, if_pos ha]
                    exact ih p (b :: l)
                  · apply signTransitions_cons_le_of_le p (SignType.sign a) ha
                    exact ih (SignType.sign a) (b :: l)

/-- Sign variations of a finite real coefficient list, read in its given order. -/
noncomputable def listSignVariations (l : List ℝ) : ℕ :=
  signTransitions 0 (l.map SignType.sign)

lemma listSignVariations_adjacentAddAt_le (j : ℕ) (l : List ℝ) :
    listSignVariations (adjacentAddAt j l) ≤ listSignVariations l :=
  signTransitions_adjacentAddAt_le 0 j l

lemma signTransitions_eq_destutter'_length_sub_one (p : SignType) (hp : p ≠ 0)
    (l : List SignType) :
    signTransitions p l =
      ((l.filter (· ≠ 0)).destutter' (· ≠ ·) p).length - 1 := by
  induction l generalizing p with
  | nil => simp [signTransitions]
  | cons s l ih =>
      by_cases hs : s = 0
      · subst s
        simp [signTransitions, ih p hp]
      · rw [signTransitions, if_neg hs]
        simp only [List.filter_cons, decide_eq_true_eq]
        conv_rhs => rw [if_pos hs]
        rw [List.destutter'_cons]
        by_cases hps : p = s
        · subst p
          simp [ih s hs]
        · rw [if_pos hps]
          simp only [hp, hps, or_self, if_false]
          rw [ih s hs]
          have hn : 0 < ((l.filter (· ≠ 0)).destutter' (· ≠ ·) s).length :=
            List.length_pos_of_ne_nil (List.destutter'_ne_nil (l.filter (· ≠ 0)) (· ≠ ·))
          simp only [List.length_cons]
          omega

lemma signTransitions_filter_nonzero (p : SignType) (l : List SignType) :
    signTransitions p l = signTransitions p (l.filter (· ≠ 0)) := by
  induction l generalizing p with
  | nil => simp [signTransitions]
  | cons s l ih =>
      by_cases hs : s = 0
      · subst s
        simp [signTransitions, ih]
      · rw [signTransitions, if_neg hs]
        simp only [List.filter_cons, decide_eq_true_eq]
        conv_rhs => rw [if_pos hs]
        conv_rhs => rw [signTransitions, if_neg hs]
        rw [ih s]

lemma signTransitions_zero_eq_destutter_length_sub_one (l : List SignType) :
    signTransitions 0 l =
      ((l.filter (· ≠ 0)).destutter (· ≠ ·)).length - 1 := by
  rw [signTransitions_filter_nonzero]
  generalize hfilter : l.filter (· ≠ 0) = nz
  cases nz with
  | nil => simp [signTransitions]
  | cons s t =>
      have hs : s ≠ 0 := by
        have hm : s ∈ l.filter (· ≠ 0) := by rw [hfilter]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have ht : t.filter (· ≠ 0) = t := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hm : x ∈ l.filter (· ≠ 0) := by rw [hfilter]; simp [hx]
        exact (List.mem_filter.mp hm).2
      rw [signTransitions, if_neg hs]
      simp only [true_or, if_true, zero_add]
      rw [signTransitions_eq_destutter'_length_sub_one s hs t, ht]
      rw [List.destutter_cons']

lemma listSignVariations_eq_destutter (l : List ℝ) :
    listSignVariations l =
      ((((l.map SignType.sign).filter (· ≠ 0)).destutter (· ≠ ·)).length - 1) := by
  exact signTransitions_zero_eq_destutter_length_sub_one (l.map SignType.sign)

lemma destutter_ne_length_reverse (l : List SignType) :
    (l.reverse.destutter (· ≠ ·)).length = (l.destutter (· ≠ ·)).length := by
  apply le_antisymm
  · let d := l.reverse.destutter (· ≠ ·)
    have hdsub : d.reverse.Sublist l := by
      have h := (List.destutter_sublist (· ≠ ·) l.reverse).reverse
      simpa [d] using h
    have hdchain : d.reverse.IsChain (· ≠ ·) := by
      rw [List.isChain_reverse]
      simpa [ne_comm, d] using List.isChain_destutter (· ≠ ·) l.reverse
    have hle := hdchain.length_le_length_destutter_ne hdsub
    simpa [d] using hle
  · let d := l.destutter (· ≠ ·)
    have hdsub : d.reverse.Sublist l.reverse := (List.destutter_sublist (· ≠ ·) l).reverse
    have hdchain : d.reverse.IsChain (· ≠ ·) := by
      rw [List.isChain_reverse]
      simpa [ne_comm, d] using List.isChain_destutter (· ≠ ·) l
    have hle := hdchain.length_le_length_destutter_ne hdsub
    simpa [d] using hle

lemma listSignVariations_reverse (l : List ℝ) :
    listSignVariations l.reverse = listSignVariations l := by
  rw [listSignVariations_eq_destutter, listSignVariations_eq_destutter]
  rw [List.map_reverse, List.filter_reverse, destutter_ne_length_reverse]

lemma polynomial_signVariations_eq_list (P : Polynomial ℝ) :
    P.signVariations = listSignVariations P.coeffList := by
  rw [listSignVariations_eq_destutter]
  rfl

/-! ### Upstream module `Research/PascalVariation.lean` -/

@[simp] lemma adjacentAddAt_length (j : ℕ) (l : List ℝ) :
    (adjacentAddAt j l).length = l.length := by
  induction j generalizing l with
  | zero =>
      cases l with
      | nil => simp [adjacentAddAt]
      | cons a l =>
          cases l with
          | nil => simp [adjacentAddAt]
          | cons b l => simp [adjacentAddAt]
  | succ j ih =>
      cases l with
      | nil => simp [adjacentAddAt]
      | cons a l =>
          cases l with
          | nil => simp [adjacentAddAt]
          | cons b l =>
              cases j with
              | zero => simp [adjacentAddAt]
              | succ j => simp [adjacentAddAt, ih]

lemma adjacentAddAt_getD (j i : ℕ) (l : List ℝ) :
    (adjacentAddAt j l).getD i 0 =
      if i = j ∧ 0 < j ∧ j < l.length then
        l.getD (j - 1) 0 + l.getD j 0 else l.getD i 0 := by
  induction j generalizing i l with
  | zero =>
      cases l with
      | nil => simp [adjacentAddAt]
      | cons a l =>
          cases l with
          | nil => simp [adjacentAddAt]
          | cons b l => simp [adjacentAddAt]
  | succ j ih =>
      cases l with
      | nil => simp [adjacentAddAt]
      | cons a l =>
          cases l with
          | nil =>
              cases i <;> simp [adjacentAddAt]
          | cons b l =>
              cases j with
              | zero =>
                  rcases i with _ | _ | i <;> simp [adjacentAddAt]
              | succ j =>
                  cases i with
                  | zero => simp [adjacentAddAt]
                  | succ i =>
                      simp only [adjacentAddAt, List.getD_cons_succ, List.length_cons]
                      rw [ih]
                      split_ifs with h₁ h₂
                      · rcases h₁ with ⟨rfl, -, -⟩
                        simp [List.getD_cons_succ]
                      · simp only [List.length_cons] at *
                        exfalso; omega
                      · simp only [List.length_cons] at *
                        exfalso; omega
                      · rfl

/-- Apply the adjacent additions at indices `start+count-1, …, start`, in descending order. -/
def descendingSweep (start : ℕ) : ℕ → List ℝ → List ℝ
  | 0, l => l
  | count + 1, l => descendingSweep start count (adjacentAddAt (start + count) l)

@[simp] lemma descendingSweep_length (start count : ℕ) (l : List ℝ) :
    (descendingSweep start count l).length = l.length := by
  induction count generalizing l with
  | zero => rfl
  | succ count ih => simp [descendingSweep, ih]

lemma listSignVariations_descendingSweep_le (start count : ℕ) (l : List ℝ) :
    listSignVariations (descendingSweep start count l) ≤ listSignVariations l := by
  induction count generalizing l with
  | zero => simp [descendingSweep]
  | succ count ih =>
      exact (ih (adjacentAddAt (start + count) l)).trans
        (listSignVariations_adjacentAddAt_le (start + count) l)

lemma descendingSweep_getD (start count i : ℕ) (l : List ℝ)
    (hstart : 0 < start) (hbound : start + count ≤ l.length) :
    (descendingSweep start count l).getD i 0 =
      if start ≤ i ∧ i < start + count then
        l.getD (i - 1) 0 + l.getD i 0 else l.getD i 0 := by
  induction count generalizing l i with
  | zero => simp [descendingSweep]
  | succ count ih =>
      rw [descendingSweep]
      rw [ih i (adjacentAddAt (start + count) l) (by
        rw [adjacentAddAt_length]
        omega)]
      rw [adjacentAddAt_getD]
      split_ifs <;> simp_all <;> try omega
      all_goals
        change (adjacentAddAt (start + count) l).getD i 0 = _
        rw [adjacentAddAt_getD]
        split_ifs <;> simp_all <;> omega

/-- The order-`k` adjacent-binomial convolution, evaluated at index `j`. -/
noncomputable def pascalConvolution (a : ℕ → ℝ) (k j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * a (j - r)

lemma pascalConvolution_succ (a : ℕ → ℝ) (k j : ℕ) (hkj : k < j) :
    pascalConvolution a (k + 1) j =
      pascalConvolution a k (j - 1) + pascalConvolution a k j := by
  rw [pascalConvolution, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsub (r : ℕ) (hr : r ∈ Finset.range (k + 1)) :
      j - (r + 1) = j - 1 - r := by
    have := Finset.mem_range.mp hr
    omega
  calc
    (∑ r ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (r + 1) : ℝ) * a (j - (r + 1))) + a j =
        (∑ r ∈ Finset.range (k + 1),
          ((Nat.choose k r : ℝ) * a (j - 1 - r) +
            (Nat.choose k (r + 1) : ℝ) * a (j - (r + 1)))) + a j := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, hsub r hr]
    _ = (∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * a (j - 1 - r)) +
        ((∑ r ∈ Finset.range (k + 1),
          (Nat.choose k (r + 1) : ℝ) * a (j - (r + 1))) + a j) := by
      rw [Finset.sum_add_distrib]
      ring
    _ = pascalConvolution a k (j - 1) + pascalConvolution a k j := by
      rw [pascalConvolution, pascalConvolution]
      congr 1
      have htrim :
          (∑ r ∈ Finset.range (k + 1),
            (Nat.choose k (r + 1) : ℝ) * a (j - (r + 1))) =
            ∑ r ∈ Finset.range k,
              (Nat.choose k (r + 1) : ℝ) * a (j - (r + 1)) := by
        rw [Finset.sum_range_succ]
        simp [Nat.choose_succ_self]
      rw [htrim]
      conv_rhs => rw [Finset.sum_range_succ']
      simp

@[simp] lemma pascalConvolution_zero (a : ℕ → ℝ) (j : ℕ) :
    pascalConvolution a 0 j = a j := by
  simp [pascalConvolution]

/-- Apply the first `stages` descending sweeps of the Pascal factorization in a list of
nominal top index `N`. -/
def pascalStages (N : ℕ) : ℕ → List ℝ → List ℝ
  | 0, l => l
  | k + 1, l => descendingSweep (k + 1) (N - k) (pascalStages N k l)

@[simp] lemma pascalStages_length (N stages : ℕ) (l : List ℝ) :
    (pascalStages N stages l).length = l.length := by
  induction stages with
  | zero => rfl
  | succ stages ih => simp [pascalStages, ih]

lemma listSignVariations_pascalStages_le (N stages : ℕ) (l : List ℝ) :
    listSignVariations (pascalStages N stages l) ≤ listSignVariations l := by
  induction stages with
  | zero => simp [pascalStages]
  | succ stages ih =>
      exact (listSignVariations_descendingSweep_le (stages + 1) (N - stages)
        (pascalStages N stages l)).trans ih

lemma pascalStages_getD (N k j : ℕ) (l : List ℝ)
    (hlen : l.length = N + 1) (hk : k ≤ N) (hj : j ≤ N) :
    (pascalStages N k l).getD j 0 =
      pascalConvolution (fun r ↦ l.getD r 0) (min k j) j := by
  induction k generalizing j with
  | zero => simp [pascalStages]
  | succ k ih =>
      have hkN : k ≤ N := by omega
      rw [pascalStages]
      rw [descendingSweep_getD (k + 1) (N - k) j (pascalStages N k l)
        (by omega) (by rw [pascalStages_length, hlen]; omega)]
      by_cases hjk : j < k + 1
      · rw [if_neg (by omega)]
        rw [ih j hkN hj]
        rw [show min (k + 1) j = j by omega, show min k j = j by omega]
      · rw [if_pos (by constructor <;> omega)]
        rw [ih (j - 1) hkN (by omega : j - 1 ≤ N), ih j hkN hj]
        rw [show min k (j - 1) = k by omega, show min k j = k by omega,
          show min (k + 1) j = k + 1 by omega]
        rw [pascalConvolution_succ (fun r ↦ l.getD r 0) k j (by omega)]

/-- Full lower-Pascal transform of a list of length `N+1`, implemented as adjacent positive
additions. -/
def pascalAlgorithm (N : ℕ) (l : List ℝ) : List ℝ := pascalStages N N l

lemma listSignVariations_pascalAlgorithm_le (N : ℕ) (l : List ℝ) :
    listSignVariations (pascalAlgorithm N l) ≤ listSignVariations l :=
  listSignVariations_pascalStages_le N N l

lemma pascalAlgorithm_getD (N j : ℕ) (l : List ℝ)
    (hlen : l.length = N + 1) (hj : j ≤ N) :
    (pascalAlgorithm N l).getD j 0 =
      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * l.getD (j - r) 0 := by
  rw [pascalAlgorithm, pascalStages_getD N N j l hlen le_rfl hj,
    min_eq_right hj, pascalConvolution]

lemma pascalConvolution_diagonal (a : ℕ → ℝ) (j : ℕ) :
    pascalConvolution a j j =
      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * a r := by
  rw [pascalConvolution]
  calc
    (∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * a (j - r)) =
        ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j (j - (j + 1 - 1 - r)) : ℝ) * a (j + 1 - 1 - r) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrj : r ≤ j := by
        have := Finset.mem_range.mp hr
        omega
      rw [show j + 1 - 1 - r = j - r by omega,
        show j - (j - r) = r by omega]
    _ = ∑ r ∈ Finset.range (j + 1), (Nat.choose j (j - r) : ℝ) * a r :=
      Finset.sum_range_reflect (fun r ↦ (Nat.choose j (j - r) : ℝ) * a r) (j + 1)
    _ = ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * a r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrj : r ≤ j := by
        have := Finset.mem_range.mp hr
        omega
      rw [Nat.choose_symm hrj]

/-- Entries `a 0,…,a N` in increasing-index order. -/
noncomputable def initialCoefficientList (N : ℕ) (a : ℕ → ℝ) : List ℝ :=
  List.ofFn (fun i : Fin (N + 1) ↦ a i)

/-- The ordinary lower-Pascal transform, in increasing-index order. -/
noncomputable def ordinaryPascalTransform (N : ℕ) (a : ℕ → ℝ) : List ℝ :=
  List.ofFn (fun j : Fin (N + 1) ↦
    ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * a r)

@[simp] lemma initialCoefficientList_length (N : ℕ) (a : ℕ → ℝ) :
    (initialCoefficientList N a).length = N + 1 := by
  simp [initialCoefficientList]

@[simp] lemma ordinaryPascalTransform_length (N : ℕ) (a : ℕ → ℝ) :
    (ordinaryPascalTransform N a).length = N + 1 := by
  simp [ordinaryPascalTransform]

lemma initialCoefficientList_getD (N j : ℕ) (a : ℕ → ℝ) (hj : j ≤ N) :
    (initialCoefficientList N a).getD j 0 = a j := by
  rw [List.getD_eq_getElem?_getD, initialCoefficientList, List.getElem?_ofFn,
    dif_pos (by omega)]
  rfl

lemma ordinaryPascalTransform_getD (N j : ℕ) (a : ℕ → ℝ) (hj : j ≤ N) :
    (ordinaryPascalTransform N a).getD j 0 =
      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * a r := by
  rw [List.getD_eq_getElem?_getD, ordinaryPascalTransform, List.getElem?_ofFn,
    dif_pos (by omega)]
  rfl

lemma pascalAlgorithm_initial_eq_transform (N : ℕ) (a : ℕ → ℝ) :
    pascalAlgorithm N (initialCoefficientList N a) = ordinaryPascalTransform N a := by
  apply List.ext_getElem
  · simp [pascalAlgorithm]
  · intro j hj₁ hj₂
    have hj : j ≤ N := by
      have : j < N + 1 := by simpa using hj₂
      omega
    have hd :
        (pascalAlgorithm N (initialCoefficientList N a)).getD j 0 =
          (ordinaryPascalTransform N a).getD j 0 := by
      rw [pascalAlgorithm_getD N j (initialCoefficientList N a) (by simp) hj]
      rw [ordinaryPascalTransform_getD N j a hj]
      calc
        (∑ r ∈ Finset.range (j + 1),
            (Nat.choose j r : ℝ) * (initialCoefficientList N a).getD (j - r) 0) =
            pascalConvolution a j j := by
          rw [pascalConvolution]
          apply Finset.sum_congr rfl
          intro r hr
          rw [initialCoefficientList_getD N (j - r) a (by omega)]
        _ = _ := pascalConvolution_diagonal a j
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂] using hd

lemma listSignVariations_ordinaryPascalTransform_le (N : ℕ) (a : ℕ → ℝ) :
    listSignVariations (ordinaryPascalTransform N a) ≤
      listSignVariations (initialCoefficientList N a) := by
  rw [← pascalAlgorithm_initial_eq_transform]
  exact listSignVariations_pascalAlgorithm_le N _

/-! ### Upstream module `Research/IntegratedVariationBound.lean` -/

lemma listSignVariations_initial_eq_of_sign_eq (N : ℕ) (a b : ℕ → ℝ)
    (h : ∀ i ≤ N, SignType.sign (a i) = SignType.sign (b i)) :
    listSignVariations (initialCoefficientList N a) =
      listSignVariations (initialCoefficientList N b) := by
  unfold listSignVariations
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_map, initialCoefficientList_length] at hi₁
    simp only [initialCoefficientList, List.map_ofFn, List.getElem_ofFn]
    exact h i (by omega)

lemma listSignVariations_sublist {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂) :
    listSignVariations l₁ ≤ listSignVariations l₂ := by
  rw [listSignVariations_eq_destutter, listSignVariations_eq_destutter]
  let s₁ := (l₁.map SignType.sign).filter (· ≠ 0)
  let s₂ := (l₂.map SignType.sign).filter (· ≠ 0)
  have hs : s₁.Sublist s₂ := (h.map SignType.sign).filter (· ≠ 0)
  let d := s₁.destutter (· ≠ ·)
  have hdsub : d.Sublist s₂ := (List.destutter_sublist (· ≠ ·) s₁).trans hs
  have hdchain : d.IsChain (· ≠ ·) := List.isChain_destutter (· ≠ ·) s₁
  have hlen := hdchain.length_le_length_destutter_ne hdsub
  exact Nat.sub_le_sub_right hlen 1

lemma listSignVariations_cons_le (x : ℝ) (l : List ℝ) :
    listSignVariations (x :: l) ≤ listSignVariations l + 1 := by
  unfold listSignVariations
  simp only [List.map_cons]
  by_cases hx : SignType.sign x = 0
  · simp [signTransitions, hx]
  · rw [signTransitions, if_neg hx]
    simp only [true_or, if_true, zero_add]
    exact signTransitions_le_succ (SignType.sign x) 0 (l.map SignType.sign)

lemma initialCoefficientList_eq_range_map (N : ℕ) (a : ℕ → ℝ) :
    initialCoefficientList N a = (List.range (N + 1)).map a := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [initialCoefficientList, List.getElem_ofFn]
    simp only [List.getElem_map, List.getElem_range]

lemma polynomial_coeffList_sublist_padded (P : Polynomial ℝ) (n : ℕ)
    (hdeg : P.natDegree ≤ n) :
    P.coeffList.Sublist (initialCoefficientList n P.coeff).reverse := by
  by_cases hP : P = 0
  · subst P
    simp
  · have hr : (List.range (P.natDegree + 1)).Sublist (List.range (n + 1)) :=
      List.range_sublist.mpr (by omega)
    have hm := hr.reverse.map P.coeff
    simpa [Polynomial.coeffList, Polynomial.withBotSucc_degree_eq_natDegree_add_one hP,
      initialCoefficientList_eq_range_map, List.map_reverse] using hm

lemma choose_ratio_identity (N j r : ℕ) (hrj : r ≤ j) (hjN : j ≤ N) :
    (Nat.choose (N - r) (j - r) : ℝ) =
      (Nat.choose N j : ℝ) * (Nat.choose j r : ℝ) / (Nat.choose N r : ℝ) := by
  have hrN : r ≤ N := hrj.trans hjN
  have hne : (Nat.choose N r : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hrN
  apply (eq_div_iff hne).2
  have hnat := Nat.choose_mul (n := N) (k := j) (s := r) hrj
  have hreal : (Nat.choose N r : ℝ) * (Nat.choose (N - r) (j - r) : ℝ) =
      (Nat.choose N j : ℝ) * (Nat.choose j r : ℝ) := by
    exact_mod_cast hnat.symm
  simpa [mul_comm] using hreal

lemma mobiusPolynomial_natDegree_le (ω : ℕ → Bool) (n : ℕ) :
    (mobiusPolynomial ω n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_degree_le]
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hnm : n < m := by exact_mod_cast hm
  rw [mobiusPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hin : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  have him : i ≤ m := hin.trans (Nat.le_of_lt hnm)
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

lemma rightRootCount_le_open_count_add_one (ω : ℕ → Bool) (n : ℕ) :
    rightRootCount ω n ≤
      Set.ncard ((littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioo (1 / 2 : ℝ) 1) + 1 := by
  rw [rightRootCount]
  let B := (littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioo (1 / 2 : ℝ) 1
  have hsub :
      (littlewoodPolynomial ω n).rootSet ℝ ∩ Set.Ioc (1 / 2 : ℝ) 1 ⊆ insert 1 B := by
    rintro x ⟨hxroot, hxhalf, hxone⟩
    rcases lt_or_eq_of_le hxone with hxlt | rfl
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨hxroot, hxhalf, hxlt⟩)
    · exact Set.mem_insert 1 B
  have hfinite : (insert 1 B).Finite :=
    (Polynomial.rootSet_finite (littlewoodPolynomial ω n) ℝ).inter_of_left _ |>.insert 1
  exact (Set.ncard_le_ncard hsub hfinite).trans (Set.ncard_insert_le 1 B)

/-! ### Upstream module `Research/ThirdIntegratedVariationBound.lean` -/

/-! ### Upstream module `Research/FourthIntegratedVariationBound.lean` -/

noncomputable def scaledFourthIntegratedSum (ω : ℕ → Bool) (N r : ℕ) : ℝ :=
  fourthIntegratedRademacherSum ω r / (Nat.choose N r : ℝ)

noncomputable def ordinaryFourthIntegratedPascal (ω : ℕ → Bool) (N j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1),
    (Nat.choose j r : ℝ) * scaledFourthIntegratedSum ω N r

lemma ordinaryPascalTransform_scaledFourthIntegrated (ω : ℕ → Bool) (N : ℕ) :
    ordinaryPascalTransform N (scaledFourthIntegratedSum ω N) =
      initialCoefficientList N (ordinaryFourthIntegratedPascal ω N) := by
  rfl

lemma mobius_coeff_eq_choose_mul_ordinaryFourthIntegratedPascal
    (ω : ℕ → Bool) (N j : ℕ) (hjN : j ≤ N) :
    (mobiusPolynomial ω (N + 4)).coeff j =
      (Nat.choose N j : ℝ) * ordinaryFourthIntegratedPascal ω N j := by
  rw [mobiusPolynomial_coeff_eq_fourthIntegrated]
  · simp only [ordinaryFourthIntegratedPascal, scaledFourthIntegratedSum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrj : r ≤ j := by have := Finset.mem_range.mp hr; omega
    rw [show N + 4 - 4 - r = N - r by omega]
    rw [choose_ratio_identity N j r hrj hjN]
    have hne : (Nat.choose N r : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (hrj.trans hjN)
    field_simp
  · omega

lemma lowMobius_signVariations_le_fourthIntegrated (ω : ℕ → Bool) (N : ℕ) :
    listSignVariations
        (initialCoefficientList N (fun j ↦ (mobiusPolynomial ω (N + 4)).coeff j)) ≤
      listSignVariations (initialCoefficientList N (fourthIntegratedRademacherSum ω)) := by
  calc
    listSignVariations
        (initialCoefficientList N (fun j ↦ (mobiusPolynomial ω (N + 4)).coeff j)) =
        listSignVariations (initialCoefficientList N (ordinaryFourthIntegratedPascal ω N)) := by
      apply listSignVariations_initial_eq_of_sign_eq
      intro j hj
      rw [mobius_coeff_eq_choose_mul_ordinaryFourthIntegratedPascal ω N j hj]
      rw [sign_mul, sign_pos (by exact_mod_cast Nat.choose_pos hj)]
      simp
    _ = listSignVariations (ordinaryPascalTransform N (scaledFourthIntegratedSum ω N)) := by
      rw [ordinaryPascalTransform_scaledFourthIntegrated]
    _ ≤ listSignVariations (initialCoefficientList N (scaledFourthIntegratedSum ω N)) :=
      listSignVariations_ordinaryPascalTransform_le N _
    _ = listSignVariations
        (initialCoefficientList N (fourthIntegratedRademacherSum ω)) := by
      apply listSignVariations_initial_eq_of_sign_eq
      intro r hr
      have hc : 0 < (Nat.choose N r : ℝ) := by exact_mod_cast Nat.choose_pos hr
      rw [scaledFourthIntegratedSum, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hc)]
      simp

lemma initialCoefficientList_add_four (N : ℕ) (a : ℕ → ℝ) :
    initialCoefficientList (N + 4) a =
      initialCoefficientList N a ++ [a (N + 1), a (N + 2), a (N + 3), a (N + 4)] := by
  rw [initialCoefficientList_eq_range_map, initialCoefficientList_eq_range_map]
  rw [show N + 4 + 1 = (N + 1).succ.succ.succ.succ by omega,
    List.range_succ, List.range_succ, List.range_succ, List.range_succ,
    List.map_append, List.map_append, List.map_append, List.map_append]
  simp

lemma mobius_signVariations_le_fourthIntegrated_add_four (ω : ℕ → Bool) (N : ℕ) :
    (mobiusPolynomial ω (N + 4)).signVariations ≤
      listSignVariations (initialCoefficientList N (fourthIntegratedRademacherSum ω)) + 4 := by
  let P := mobiusPolynomial ω (N + 4)
  let low := initialCoefficientList N (fun j ↦ P.coeff j)
  have hsub : P.coeffList.Sublist (initialCoefficientList (N + 4) P.coeff).reverse :=
    polynomial_coeffList_sublist_padded P (N + 4) (mobiusPolynomial_natDegree_le ω (N + 4))
  have hpad : (initialCoefficientList (N + 4) P.coeff).reverse =
      P.coeff (N + 4) :: P.coeff (N + 3) :: P.coeff (N + 2) ::
        P.coeff (N + 1) :: low.reverse := by
    rw [initialCoefficientList_add_four, List.reverse_append]
    rfl
  rw [polynomial_signVariations_eq_list]
  calc
    listSignVariations P.coeffList ≤
        listSignVariations (initialCoefficientList (N + 4) P.coeff).reverse :=
      listSignVariations_sublist hsub
    _ = listSignVariations (P.coeff (N + 4) :: P.coeff (N + 3) ::
        P.coeff (N + 2) :: P.coeff (N + 1) :: low.reverse) := by rw [hpad]
    _ ≤ listSignVariations (P.coeff (N + 3) :: P.coeff (N + 2) ::
        P.coeff (N + 1) :: low.reverse) + 1 := listSignVariations_cons_le _ _
    _ ≤ listSignVariations (P.coeff (N + 2) :: P.coeff (N + 1) :: low.reverse) + 2 := by
      have h := listSignVariations_cons_le (P.coeff (N + 3))
        (P.coeff (N + 2) :: P.coeff (N + 1) :: low.reverse)
      omega
    _ ≤ listSignVariations (P.coeff (N + 1) :: low.reverse) + 3 := by
      have h := listSignVariations_cons_le (P.coeff (N + 2))
        (P.coeff (N + 1) :: low.reverse)
      omega
    _ ≤ listSignVariations low.reverse + 4 := by
      have h := listSignVariations_cons_le (P.coeff (N + 1)) low.reverse
      omega
    _ = listSignVariations low + 4 := by rw [listSignVariations_reverse]
    _ ≤ listSignVariations
        (initialCoefficientList N (fourthIntegratedRademacherSum ω)) + 4 := by
      have h := lowMobius_signVariations_le_fourthIntegrated ω N
      simpa [P, low] using Nat.add_le_add_right h 4

lemma rightRootCount_le_fourthIntegrated_variations_add_five (ω : ℕ → Bool) (N : ℕ) :
    rightRootCount ω (N + 4) ≤
      listSignVariations (initialCoefficientList N (fourthIntegratedRademacherSum ω)) + 5 := by
  calc
    rightRootCount ω (N + 4) ≤
        Set.ncard ((littlewoodPolynomial ω (N + 4)).rootSet ℝ ∩
          Set.Ioo (1 / 2 : ℝ) 1) + 1 := rightRootCount_le_open_count_add_one ω (N + 4)
    _ ≤ (mobiusPolynomial ω (N + 4)).signVariations + 1 := by
      exact Nat.add_le_add_right (ncard_roots_Ioo_half_one_le_signVariations ω (N + 4)) 1
    _ ≤ listSignVariations
        (initialCoefficientList N (fourthIntegratedRademacherSum ω)) + 5 := by
      have h := mobius_signVariations_le_fourthIntegrated_add_four ω N
      omega

/-! ### Upstream module `Research/IntegratedCrossings.lean` -/

/-- Count adjacent weak sign crossings, beginning with a preceding value `p`. -/
noncomputable def weakCrossingsFrom : ℝ → List ℝ → ℕ
  | _, [] => 0
  | p, x :: xs => (if p * x ≤ 0 then 1 else 0) + weakCrossingsFrom x xs

/-- Adjacent weak sign crossings of a list; a zero product is deliberately counted. -/
noncomputable def weakCrossingCount : List ℝ → ℕ
  | [] => 0
  | x :: xs => weakCrossingsFrom x xs

lemma signTransitions_le_weakCrossingsFrom (p : ℝ) (l : List ℝ) :
    signTransitions (SignType.sign p) (l.map SignType.sign) ≤ weakCrossingsFrom p l := by
  induction l generalizing p with
  | nil => simp [signTransitions, weakCrossingsFrom]
  | cons x xs ih =>
      have hix := ih x
      have hlip := signTransitions_le_succ (SignType.sign p) 0 (xs.map SignType.sign)
      rcases lt_trichotomy p 0 with hp | hp | hp
      · rcases lt_trichotomy x 0 with hx | hx | hx
        · have hpx : 0 < p * x := mul_pos_of_neg_of_neg hp hx
          simp [signTransitions, weakCrossingsFrom, sign_neg hp, sign_neg hx,
            not_le.mpr hpx] at hix ⊢
          exact hix
        · subst x
          simp [signTransitions, weakCrossingsFrom, sign_neg hp, sign_zero] at hix hlip ⊢
          omega
        · have hpx : p * x < 0 := mul_neg_of_neg_of_pos hp hx
          simp [signTransitions, weakCrossingsFrom, sign_neg hp, sign_pos hx,
            le_of_lt hpx] at hix ⊢
          omega
      · subst p
        by_cases hx0 : x = 0
        · subst x
          simp [signTransitions, weakCrossingsFrom, sign_zero] at hix ⊢
          omega
        · have hsx : SignType.sign x ≠ 0 := sign_eq_zero_iff.not.mpr hx0
          simp [signTransitions, weakCrossingsFrom, sign_zero, hsx] at hix ⊢
          omega
      · rcases lt_trichotomy x 0 with hx | hx | hx
        · have hpx : p * x < 0 := mul_neg_of_pos_of_neg hp hx
          simp [signTransitions, weakCrossingsFrom, sign_pos hp, sign_neg hx,
            le_of_lt hpx] at hix ⊢
          omega
        · subst x
          simp [signTransitions, weakCrossingsFrom, sign_pos hp, sign_zero] at hix hlip ⊢
          omega
        · have hpx : 0 < p * x := mul_pos hp hx
          simp [signTransitions, weakCrossingsFrom, sign_pos hp, sign_pos hx,
            not_le.mpr hpx] at hix ⊢
          exact hix

lemma listSignVariations_le_weakCrossingCount (l : List ℝ) :
    listSignVariations l ≤ weakCrossingCount l := by
  cases l with
  | nil => simp [listSignVariations, weakCrossingCount, signTransitions]
  | cons x xs =>
      unfold listSignVariations weakCrossingCount
      simp only [List.map_cons, signTransitions]
      by_cases hx : SignType.sign x = 0
      · simp only [if_pos hx]
        simpa [sign_eq_zero_iff.mp hx] using signTransitions_le_weakCrossingsFrom x xs
      · simp only [if_neg hx, true_or, if_true, zero_add]
        exact signTransitions_le_weakCrossingsFrom x xs

lemma integratedRademacherSum_eq_of_prefix {ω η : ℕ → Bool} {N k : ℕ}
    (h : ∀ i ≤ N, ω i = η i) (hk : k ≤ N) :
    integratedRademacherSum ω k = integratedRademacherSum η k := by
  rw [integratedRademacherSum_eq_weighted, integratedRademacherSum_eq_weighted]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (by have := Finset.mem_range.mp hi; omega)]

/-! ### Upstream module `Research/FlexibleUpperReduction.lean` -/

/-! ### Upstream module `Research/CrossingFinalGate.lean` -/

/-! ### Upstream module `Research/CrossingSparseBC.lean` -/

lemma weakCrossingCount_append_le (l r : List ℝ) :
    weakCrossingCount l ≤ weakCrossingCount (l ++ r) := by
  induction l using List.twoStepInduction with
  | nil => simp [weakCrossingCount]
  | singleton x =>
      cases r with
      | nil => simp
      | cons y ys => simp [weakCrossingCount, weakCrossingsFrom]
  | cons_cons x y xs ih₀ ih₁ =>
      simpa [weakCrossingCount, weakCrossingsFrom] using ih₁ y

lemma initialCoefficientList_prefix {N M : ℕ} (hNM : N ≤ M) (a : ℕ → ℝ) :
    ∃ r, initialCoefficientList M a = initialCoefficientList N a ++ r := by
  let d := M - N
  have hM : M + 1 = (N + 1) + d := by dsimp [d]; omega
  rw [initialCoefficientList_eq_range_map, initialCoefficientList_eq_range_map, hM,
    List.range_add, List.map_append]
  exact ⟨(List.map (fun x ↦ N + 1 + x) (List.range d)).map a, by simp⟩

/-! ### Upstream module `Research/CrossingSum.lean` -/

lemma initialCoefficientList_succ (N : ℕ) (a : ℕ → ℝ) :
    initialCoefficientList (N + 1) a = initialCoefficientList N a ++ [a (N + 1)] := by
  rw [initialCoefficientList_eq_range_map, initialCoefficientList_eq_range_map]
  rw [show N + 1 + 1 = (N + 1).succ by omega, List.range_succ, List.map_append]
  simp

lemma weakCrossingsFrom_append_singleton (p : ℝ) (l : List ℝ) (x : ℝ) :
    weakCrossingsFrom p (l ++ [x]) = weakCrossingsFrom p l +
      if l.getLastD p * x ≤ 0 then 1 else 0 := by
  induction l generalizing p with
  | nil => simp [weakCrossingsFrom]
  | cons y ys ih =>
      rw [List.cons_append]
      simp only [weakCrossingsFrom, List.getLastD_cons]
      rw [ih y]
      omega

lemma weakCrossingCount_append_singleton (l : List ℝ) (x : ℝ) (hl : l ≠ []) :
    weakCrossingCount (l ++ [x]) = weakCrossingCount l +
      if l.getLastD 0 * x ≤ 0 then 1 else 0 := by
  cases l with
  | nil => contradiction
  | cons a l =>
      simp only [List.cons_append, weakCrossingCount, List.getLastD_cons]
      exact weakCrossingsFrom_append_singleton a l x

/-! ### Upstream module `Research/FourthIntegratedCrossings.lean` -/

/-- Weak adjacent crossings of the fourth integrated Rademacher walk through time `N`. -/
noncomputable def fourthIntegratedCrossingCount (ω : ℕ → Bool) (N : ℕ) : ℕ :=
  weakCrossingCount (initialCoefficientList N (fourthIntegratedRademacherSum ω))

lemma rightRootCount_le_fourthIntegratedCrossingCount_add_five
    (ω : ℕ → Bool) (N : ℕ) :
    rightRootCount ω (N + 4) ≤ fourthIntegratedCrossingCount ω N + 5 := by
  exact (rightRootCount_le_fourthIntegrated_variations_add_five ω N).trans
    (Nat.add_le_add_right (listSignVariations_le_weakCrossingCount _) 5)

lemma fourthIntegratedRademacherSum_eq_of_prefix {ω η : ℕ → Bool} {N k : ℕ}
    (h : ∀ i ≤ N, ω i = η i) (hk : k ≤ N) :
    fourthIntegratedRademacherSum ω k = fourthIntegratedRademacherSum η k := by
  unfold fourthIntegratedRademacherSum
  apply Finset.sum_congr rfl
  intro r hr
  unfold thirdIntegratedRademacherSum
  apply Finset.sum_congr rfl
  intro q hq
  apply integratedRademacherSum_eq_of_prefix h
  have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
  have := Finset.mem_range.mp hq
  omega

lemma fourthIntegratedCrossingCount_eq_of_prefix {ω η : ℕ → Bool} {N : ℕ}
    (h : ∀ i ≤ N, ω i = η i) :
    fourthIntegratedCrossingCount ω N = fourthIntegratedCrossingCount η N := by
  unfold fourthIntegratedCrossingCount
  apply congrArg weakCrossingCount
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hiN : i ≤ N := by
      simp only [initialCoefficientList_length] at hi₁
      omega
    simp only [initialCoefficientList, List.getElem_ofFn]
    exact fourthIntegratedRademacherSum_eq_of_prefix h hiN

lemma fourthIntegratedCrossingCount_mono (ω : ℕ → Bool) :
    Monotone (fourthIntegratedCrossingCount ω) := by
  intro N M hNM
  unfold fourthIntegratedCrossingCount
  obtain ⟨r, hr⟩ := initialCoefficientList_prefix hNM (fourthIntegratedRademacherSum ω)
  rw [hr]
  exact weakCrossingCount_append_le _ _

lemma fourthIntegratedCrossingCount_succ (ω : ℕ → Bool) (N : ℕ) :
    fourthIntegratedCrossingCount ω (N + 1) = fourthIntegratedCrossingCount ω N +
      if fourthIntegratedRademacherSum ω N * fourthIntegratedRademacherSum ω (N + 1) ≤ 0
      then 1 else 0 := by
  unfold fourthIntegratedCrossingCount
  rw [initialCoefficientList_succ]
  have hne : initialCoefficientList N (fourthIntegratedRademacherSum ω) ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp
  rw [weakCrossingCount_append_singleton _ _ hne]
  congr 2
  rw [show (initialCoefficientList N (fourthIntegratedRademacherSum ω)).getLastD 0 =
      fourthIntegratedRademacherSum ω N by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    simp only [Option.getD_some]
    unfold initialCoefficientList
    exact (List.getLast_ofFn _).trans (by simp)]

noncomputable def fourthIntegratedCrossingIndicator (ω : ℕ → Bool) (k : ℕ) : ℕ :=
  if fourthIntegratedRademacherSum ω k * fourthIntegratedRademacherSum ω (k + 1) ≤ 0
  then 1 else 0

lemma fourthIntegratedCrossingCount_eq_sum (ω : ℕ → Bool) (N : ℕ) :
    fourthIntegratedCrossingCount ω N =
      ∑ k ∈ Finset.range N, fourthIntegratedCrossingIndicator ω k := by
  induction N with
  | zero => simp [fourthIntegratedCrossingCount, initialCoefficientList, weakCrossingCount,
      weakCrossingsFrom]
  | succ N ih =>
      rw [show N + 1 = N + 1 by rfl, fourthIntegratedCrossingCount_succ, ih,
        Finset.sum_range_succ]
      rfl

lemma fourthIntegratedCrossingCount_sub (ω : ℕ → Bool) {N M : ℕ} (hNM : N ≤ M) :
    fourthIntegratedCrossingCount ω M - fourthIntegratedCrossingCount ω N =
      ∑ k ∈ Finset.Ico N M, fourthIntegratedCrossingIndicator ω k := by
  rw [fourthIntegratedCrossingCount_eq_sum, fourthIntegratedCrossingCount_eq_sum]
  have hs := Finset.sum_range_add_sum_Ico (fourthIntegratedCrossingIndicator ω) hNM
  have hle : (∑ k ∈ Finset.range N, fourthIntegratedCrossingIndicator ω k) ≤
      ∑ k ∈ Finset.range M, fourthIntegratedCrossingIndicator ω k := by omega
  apply (Nat.sub_eq_iff_eq_add' hle).2
  exact hs.symm

/-! ### Upstream module `Research/FourthPairDecomposition.lean` -/

lemma sum_Icc_sub_eq_sum_range (f : ℕ → ℕ) (i k : ℕ) (hik : i ≤ k) :
    (∑ x ∈ Finset.Icc i k, f (x - i)) =
      ∑ j ∈ Finset.range (k - i + 1), f j := by
  symm
  apply Finset.sum_bij (fun j hj ↦ i + j)
  · intro j hj
    simp only [Finset.mem_Icc]
    have hj' := Finset.mem_range.mp hj
    omega
  · intro a ha b hb hab
    omega
  · intro x hx
    have hx' := Finset.mem_Icc.mp hx
    refine ⟨x - i, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro j hj
    rw [Nat.add_sub_cancel_left]

lemma thirdIntegratedRademacherSum_eq_weighted_choose (ω : ℕ → Bool) (k : ℕ) :
    thirdIntegratedRademacherSum ω k =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 2) 2 : ℝ) * sign (ω i) := by
  unfold thirdIntegratedRademacherSum
  simp_rw [integratedRademacherSum_eq_weighted]
  rw [sum_range_triangle_swap]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  congr 1
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have hnat : (∑ x ∈ Finset.Icc i k, (x - i + 1 : ℕ)) =
      Nat.choose (k - i + 2) 2 := by
    rw [sum_Icc_sub_eq_sum_range (fun d ↦ d + 1) i k hik]
    induction k - i with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show Nat.choose (d + 1 + 2) 2 =
          Nat.choose (d + 2) 2 + (d + 2) by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, Nat.choose_succ_succ']
        simp
        omega]
  exact_mod_cast hnat

lemma fourthIntegratedRademacherSum_eq_weighted_choose (ω : ℕ → Bool) (k : ℕ) :
    fourthIntegratedRademacherSum ω k =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 3 : ℝ) * sign (ω i) := by
  unfold fourthIntegratedRademacherSum
  simp_rw [thirdIntegratedRademacherSum_eq_weighted_choose]
  rw [sum_range_triangle_swap]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  congr 1
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have hnat : (∑ x ∈ Finset.Icc i k, Nat.choose (x - i + 2) 2) =
      Nat.choose (k - i + 3) 3 := by
    rw [sum_Icc_sub_eq_sum_range (fun d ↦ Nat.choose (d + 2) 2) i k hik]
    simpa [add_comm, add_left_comm, add_assoc] using
      Nat.sum_range_add_choose (k - i) 2
  exact_mod_cast hnat

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), f i) =
      ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      abel

lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), f i) =
      (∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1))) + f (2 * m) := by
  rw [Finset.sum_range_succ, sum_range_two_mul]

/-- Pair coordinates: exactly one of these two values is nonzero for Boolean signs. -/
noncomputable def pairHorizontal (ω : ℕ → Bool) (j : ℕ) : ℝ :=
  (sign (ω (2 * j)) + sign (ω (2 * j + 1))) / 2

noncomputable def pairVertical (ω : ℕ → Bool) (j : ℕ) : ℝ :=
  (sign (ω (2 * j + 1)) - sign (ω (2 * j))) / 2

lemma sign_even_eq_pair (ω : ℕ → Bool) (j : ℕ) :
    sign (ω (2 * j)) = pairHorizontal ω j - pairVertical ω j := by
  simp [pairHorizontal, pairVertical]
  ring

lemma sign_odd_eq_pair (ω : ℕ → Bool) (j : ℕ) :
    sign (ω (2 * j + 1)) = pairHorizontal ω j + pairVertical ω j := by
  simp [pairHorizontal, pairVertical]
  ring

lemma choose_three_succ_difference (q : ℕ) :
    (Nat.choose (q + 1) 3 : ℝ) = Nat.choose q 3 + Nat.choose q 2 := by
  rw [show 3 = 2 + 1 by omega, Nat.choose_succ_succ']
  push_cast
  ring

/-- At odd coefficient times the fourth sum is a cubic horizontal form plus a quadratic vertical
perturbation. -/
lemma fourthIntegratedRademacherSum_odd_pair (ω : ℕ → Bool) (m : ℕ) :
    fourthIntegratedRademacherSum ω (2 * m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        (((Nat.choose (2 * (m - j) + 4) 3 +
            Nat.choose (2 * (m - j) + 3) 3 : ℕ) : ℝ) * pairHorizontal ω j -
          (Nat.choose (2 * (m - j) + 3) 2 : ℝ) * pairVertical ω j) := by
  rw [fourthIntegratedRademacherSum_eq_weighted_choose]
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    sum_range_two_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
  rw [show 2 * m + 1 - 2 * j + 3 = 2 * (m - j) + 4 by omega,
    show 2 * m + 1 - (2 * j + 1) + 3 = 2 * (m - j) + 3 by omega,
    sign_even_eq_pair, sign_odd_eq_pair]
  have hd : (Nat.choose (2 * (m - j) + 4) 3 : ℝ) =
      Nat.choose (2 * (m - j) + 3) 3 + Nat.choose (2 * (m - j) + 3) 2 := by
    simpa only [show 2 * (m - j) + 3 + 1 = 2 * (m - j) + 4 by omega] using
      choose_three_succ_difference (2 * (m - j) + 3)
  push_cast
  rw [hd]
  ring

/-- At even coefficient times the same decomposition holds, with the adjacent Pascal weights. -/
lemma fourthIntegratedRademacherSum_even_pair (ω : ℕ → Bool) (m : ℕ) :
    fourthIntegratedRademacherSum ω (2 * m) =
      ∑ j ∈ Finset.range (m + 1),
        (((Nat.choose (2 * (m - j) + 3) 3 +
            Nat.choose (2 * (m - j) + 2) 3 : ℕ) : ℝ) * pairHorizontal ω j -
          (Nat.choose (2 * (m - j) + 2) 2 : ℝ) * pairVertical ω j) := by
  rw [fourthIntegratedRademacherSum_eq_weighted_choose]
  rw [sum_range_two_mul_add_one]
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show 2 * m - 2 * j + 3 = 2 * (m - j) + 3 by omega,
      show 2 * m - (2 * j + 1) + 3 = 2 * (m - j) + 2 by omega,
      sign_even_eq_pair, sign_odd_eq_pair]
    have hd : (Nat.choose (2 * (m - j) + 3) 3 : ℝ) =
        Nat.choose (2 * (m - j) + 2) 3 + Nat.choose (2 * (m - j) + 2) 2 := by
      simpa only [show 2 * (m - j) + 2 + 1 = 2 * (m - j) + 3 by omega] using
        choose_three_succ_difference (2 * (m - j) + 2)
    push_cast
    rw [hd]
    ring
  · norm_num
    exact sign_even_eq_pair ω m

/-! ### Upstream module `Research/FourthCovarianceExact.lean` -/

lemma choose_add_two_two_real (n : ℕ) :
    (Nat.choose (n + 2) 2 : ℝ) = (n + 1 : ℝ) * (n + 2 : ℝ) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ']
      rw [show Nat.choose (n + 2) 1 = n + 2 by simp]
      push_cast at ih ⊢
      rw [ih]
      ring

lemma choose_add_three_three_real (n : ℕ) :
    (Nat.choose (n + 3) 3 : ℝ) =
      (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ']
      push_cast at ih ⊢
      rw [ih, choose_add_two_two_real]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-- Exact variance polynomial for the fourth-integrated Rademacher sum at time `k`. -/
lemma sum_choose_add_three_sq (k : ℕ) :
    (∑ l ∈ Finset.range (k + 1), (Nat.choose (l + 3) 3 : ℝ) ^ 2) =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * (k + 4 : ℝ) *
        (2 * k + 5 : ℝ) * (5 * (k : ℝ) ^ 2 + 25 * k + 21) / 2520 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, choose_add_three_three_real]
      push_cast at ih ⊢
      ring

/-- Exact variance polynomial for the one-step increment (apart from its new coefficient). -/
lemma sum_choose_add_three_two_sq (k : ℕ) :
    (∑ l ∈ Finset.range (k + 1), (Nat.choose (l + 3) 2 : ℝ) ^ 2) =
      (k + 1 : ℝ) *
        (3 * (k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 3 + 223 * (k : ℝ) ^ 2 +
          542 * k + 540) / 60 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show k + 1 + 3 = (k + 2) + 2 by omega, choose_add_two_two_real]
      push_cast at ih ⊢
      ring

/-- Exact covariance polynomial between the fourth sum and its one-step increment. -/
lemma sum_choose_add_three_mul (k : ℕ) :
    (∑ l ∈ Finset.range (k + 1),
      (Nat.choose (l + 3) 3 : ℝ) * Nat.choose (l + 3) 2) =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * (k + 4 : ℝ) *
        (5 * (k : ℝ) ^ 2 + 31 * k + 45) / 360 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, choose_add_three_three_real]
      rw [show k + 1 + 3 = (k + 2) + 2 by omega, choose_add_two_two_real]
      push_cast at ih ⊢
      ring

/-! ### Upstream module `Research/FourthCovarianceAngle.lean` -/

noncomputable def fourthVarianceA (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), (Nat.choose (l + 3) 3 : ℝ) ^ 2

noncomputable def fourthIncrementVarianceB (k : ℕ) : ℝ :=
  1 + ∑ l ∈ Finset.range (k + 1), (Nat.choose (l + 3) 2 : ℝ) ^ 2

noncomputable def fourthIncrementCovarianceC (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1),
    (Nat.choose (l + 3) 3 : ℝ) * Nat.choose (l + 3) 2

lemma fourthVarianceA_formula (k : ℕ) :
    fourthVarianceA k =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * (k + 4 : ℝ) *
        (2 * k + 5 : ℝ) * (5 * (k : ℝ) ^ 2 + 25 * k + 21) / 2520 :=
  sum_choose_add_three_sq k

lemma fourthIncrementVarianceB_formula (k : ℕ) :
    fourthIncrementVarianceB k = 1 +
      (k + 1 : ℝ) *
        (3 * (k : ℝ) ^ 4 + 42 * (k : ℝ) ^ 3 + 223 * (k : ℝ) ^ 2 +
          542 * k + 540) / 60 := by
  rw [fourthIncrementVarianceB, sum_choose_add_three_two_sq]

lemma fourthIncrementCovarianceC_formula (k : ℕ) :
    fourthIncrementCovarianceC k =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) * (k + 4 : ℝ) *
        (5 * (k : ℝ) ^ 2 + 31 * k + 45) / 360 :=
  sum_choose_add_three_mul k

/-- Exact Gram determinant of the fourth-sum coefficient vector and its one-step increment. -/
lemma fourth_covariance_determinant_formula (k : ℕ) :
    fourthVarianceA k * fourthIncrementVarianceB k -
        fourthIncrementCovarianceC k ^ 2 =
      (k + 1 : ℝ) * (k + 2 : ℝ) ^ 2 * (k + 3 : ℝ) ^ 2 *
        (k + 4 : ℝ) ^ 2 * (k + 5 : ℝ) *
        (5 * (k : ℝ) ^ 4 + 60 * (k : ℝ) ^ 3 + 259 * (k : ℝ) ^ 2 +
          474 * k + 315) / 907200 := by
  rw [fourthVarianceA_formula, fourthIncrementVarianceB_formula,
    fourthIncrementCovarianceC_formula]
  ring

lemma fourth_covariance_determinant_pos (k : ℕ) :
    0 < fourthVarianceA k * fourthIncrementVarianceB k -
      fourthIncrementCovarianceC k ^ 2 := by
  rw [fourth_covariance_determinant_formula]
  positivity

/-! ### Upstream module `Research/FourthCoefficientGeometry.lean` -/

noncomputable def fourthCoefficientA (q : ℕ) : ℝ := Nat.choose (q + 3) 3
noncomputable def fourthCoefficientB (q : ℕ) : ℝ := Nat.choose (q + 3) 2

lemma fourthCoefficientA_formula (q : ℕ) :
    fourthCoefficientA q = (q + 1 : ℝ) * (q + 2 : ℝ) * (q + 3 : ℝ) / 6 :=
  choose_add_three_three_real q

lemma fourthCoefficientB_formula (q : ℕ) :
    fourthCoefficientB q = (q + 2 : ℝ) * (q + 3 : ℝ) / 2 := by
  unfold fourthCoefficientB
  rw [show q + 3 = (q + 1) + 2 by omega, choose_add_two_two_real]
  push_cast
  ring

/-! ### Upstream module `Research/FourthLeverage.lean` -/

noncomputable def fourthOldLeverageNumerator (k q : ℕ) : ℝ :=
  fourthIncrementVarianceB k * fourthCoefficientA q ^ 2 -
    2 * fourthIncrementCovarianceC k * fourthCoefficientA q * fourthCoefficientB q +
    fourthVarianceA k * fourthCoefficientB q ^ 2

noncomputable def fourthOldLeverage (k q : ℕ) : ℝ :=
  fourthOldLeverageNumerator k q /
    (fourthVarianceA k * fourthIncrementVarianceB k -
      fourthIncrementCovarianceC k ^ 2)

/-- Every old standardized coefficient vector has squared norm (statistical leverage) at most
`12/(k+1)`.  This is the exact regularity estimate needed by a bivariate triangular-array CLT. -/
lemma fourthOldLeverage_mul_bound {k q : ℕ} (hq : q ≤ k) :
    (k + 1 : ℝ) * fourthOldLeverageNumerator k q ≤
      12 * (fourthVarianceA k * fourthIncrementVarianceB k -
        fourthIncrementCovarianceC k ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [← sub_nonneg]
  unfold fourthOldLeverageNumerator
  rw [fourth_covariance_determinant_formula,
    fourthVarianceA_formula, fourthIncrementVarianceB_formula,
    fourthIncrementCovarianceC_formula,
    fourthCoefficientA_formula, fourthCoefficientB_formula]
  push_cast
  ring_nf
  positivity

lemma fourthOldLeverage_le {k q : ℕ} (hq : q ≤ k) :
    fourthOldLeverage k q ≤ 12 / (k + 1 : ℝ) := by
  have hD := fourth_covariance_determinant_pos k
  have hk : (0 : ℝ) < k + 1 := by positivity
  unfold fourthOldLeverage
  apply (div_le_div_iff₀ hD hk).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using fourthOldLeverage_mul_bound hq

/-- The new `(0,1)` coefficient vector obeys the same leverage bound. -/
lemma fourthNewLeverage_le (k : ℕ) :
    fourthVarianceA k /
      (fourthVarianceA k * fourthIncrementVarianceB k -
        fourthIncrementCovarianceC k ^ 2) ≤ 12 / (k + 1 : ℝ) := by
  have hD := fourth_covariance_determinant_pos k
  have hk : (0 : ℝ) < k + 1 := by positivity
  apply (div_le_div_iff₀ hD hk).2
  rw [← sub_nonneg]
  rw [fourth_covariance_determinant_formula, fourthVarianceA_formula]
  push_cast
  ring_nf
  positivity

/-! ### Upstream module `Research/FourthLeverageSum.lean` -/

/-! ### Upstream module `Research/FourthWhitening.lean` -/

noncomputable def fourthDet (k : ℕ) : ℝ :=
  fourthVarianceA k * fourthIncrementVarianceB k -
    fourthIncrementCovarianceC k ^ 2

noncomputable def fourthWhitenedX (k q : ℕ) : ℝ :=
  fourthCoefficientA q / Real.sqrt (fourthVarianceA k)

noncomputable def fourthWhitenedY (k q : ℕ) : ℝ :=
  (fourthVarianceA k * fourthCoefficientB q -
    fourthIncrementCovarianceC k * fourthCoefficientA q) /
      Real.sqrt (fourthVarianceA k * fourthDet k)

noncomputable def fourthWhitenedNewY (k : ℕ) : ℝ :=
  fourthVarianceA k / Real.sqrt (fourthVarianceA k * fourthDet k)

lemma fourthDet_pos (k : ℕ) : 0 < fourthDet k :=
  fourth_covariance_determinant_pos k

lemma fourthVarianceA_pos' (k : ℕ) : 0 < fourthVarianceA k := by
  rw [fourthVarianceA_formula]
  positivity

lemma fourthWhitenedX_sq (k q : ℕ) :
    fourthWhitenedX k q ^ 2 = fourthCoefficientA q ^ 2 / fourthVarianceA k := by
  unfold fourthWhitenedX
  have hA := fourthVarianceA_pos' k
  rw [div_pow, Real.sq_sqrt hA.le]

lemma fourthWhitenedY_sq (k q : ℕ) :
    fourthWhitenedY k q ^ 2 =
      (fourthVarianceA k * fourthCoefficientB q -
        fourthIncrementCovarianceC k * fourthCoefficientA q) ^ 2 /
      (fourthVarianceA k * fourthDet k) := by
  unfold fourthWhitenedY
  have hAD : 0 ≤ fourthVarianceA k * fourthDet k :=
    mul_nonneg (fourthVarianceA_pos' k).le (fourthDet_pos k).le
  rw [div_pow, Real.sq_sqrt hAD]

lemma fourthWhitenedNewY_sq (k : ℕ) :
    fourthWhitenedNewY k ^ 2 =
      fourthVarianceA k / fourthDet k := by
  unfold fourthWhitenedNewY
  have hA := fourthVarianceA_pos' k
  have hD := fourthDet_pos k
  rw [div_pow, Real.sq_sqrt (mul_nonneg hA.le hD.le)]
  field_simp

lemma fourthWhitened_norm_sq_eq_leverage (k q : ℕ) :
    fourthWhitenedX k q ^ 2 + fourthWhitenedY k q ^ 2 =
      fourthOldLeverage k q := by
  rw [fourthWhitenedX_sq, fourthWhitenedY_sq]
  unfold fourthOldLeverage fourthDet
  have hA := fourthVarianceA_pos' k
  have hD := fourth_covariance_determinant_pos k
  field_simp
  unfold fourthOldLeverageNumerator
  ring

/-- The covariance-normalized old vectors plus the new vector have unit first-coordinate variance. -/
lemma fourthWhitened_cov_xx (k : ℕ) :
    (∑ q ∈ Finset.range (k + 1), fourthWhitenedX k q ^ 2) = 1 := by
  simp_rw [fourthWhitenedX_sq]
  rw [← Finset.sum_div]
  change fourthVarianceA k / fourthVarianceA k = 1
  exact div_self (fourthVarianceA_pos' k).ne'

/-- Their cross covariance vanishes. -/
lemma fourthWhitened_cov_xy (k : ℕ) :
    (∑ q ∈ Finset.range (k + 1),
      fourthWhitenedX k q * fourthWhitenedY k q) = 0 := by
  unfold fourthWhitenedX fourthWhitenedY
  have hA := fourthVarianceA_pos' k
  have hD := fourthDet_pos k
  have hsA : Real.sqrt (fourthVarianceA k) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hsAD : Real.sqrt (fourthVarianceA k * fourthDet k) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hA hD)).ne'
  have hnum : (∑ q ∈ Finset.range (k + 1),
      fourthCoefficientA q *
        (fourthVarianceA k * fourthCoefficientB q -
          fourthIncrementCovarianceC k * fourthCoefficientA q)) = 0 := by
    calc
      _ = ∑ q ∈ Finset.range (k + 1),
          (fourthVarianceA k *
              (fourthCoefficientA q * fourthCoefficientB q) -
            fourthIncrementCovarianceC k * fourthCoefficientA q ^ 2) := by
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = fourthVarianceA k *
          (∑ q ∈ Finset.range (k + 1),
            fourthCoefficientA q * fourthCoefficientB q) -
        fourthIncrementCovarianceC k *
          (∑ q ∈ Finset.range (k + 1), fourthCoefficientA q ^ 2) := by
        rw [Finset.sum_sub_distrib]
        simp_rw [← Finset.mul_sum]
      _ = fourthVarianceA k * fourthIncrementCovarianceC k -
          fourthIncrementCovarianceC k * fourthVarianceA k := by rfl
      _ = 0 := by ring
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  change (∑ q ∈ Finset.range (k + 1),
      fourthCoefficientA q *
        (fourthVarianceA k * fourthCoefficientB q -
          fourthIncrementCovarianceC k * fourthCoefficientA q)) /
      (Real.sqrt (fourthVarianceA k) *
        Real.sqrt (fourthVarianceA k * fourthDet k)) = 0
  rw [hnum, zero_div]

/-- Their second-coordinate variance, including the new vector, is one. -/
lemma fourthWhitened_cov_yy (k : ℕ) :
    (∑ q ∈ Finset.range (k + 1), fourthWhitenedY k q ^ 2) +
      fourthWhitenedNewY k ^ 2 = 1 := by
  simp_rw [fourthWhitenedY_sq]
  rw [fourthWhitenedNewY_sq, ← Finset.sum_div]
  have hA := fourthVarianceA_pos' k
  have hD := fourthDet_pos k
  rw [show fourthVarianceA k / fourthDet k =
      fourthVarianceA k ^ 2 / (fourthVarianceA k * fourthDet k) by field_simp]
  rw [← add_div]
  apply (div_eq_one_iff_eq (mul_ne_zero hA.ne' hD.ne')).2
  unfold fourthDet
  unfold fourthVarianceA fourthIncrementVarianceB fourthIncrementCovarianceC
    fourthCoefficientA fourthCoefficientB
  let s := Finset.range (k + 1)
  let a : ℕ → ℝ := fun q ↦ Nat.choose (q + 3) 3
  let b : ℕ → ℝ := fun q ↦ Nat.choose (q + 3) 2
  let A : ℝ := ∑ q ∈ s, (a q) ^ 2
  let B : ℝ := ∑ q ∈ s, (b q) ^ 2
  let C : ℝ := ∑ q ∈ s, a q * b q
  change (∑ q ∈ s, (A * b q - C * a q) ^ 2) + A ^ 2 =
    A * (A * (1 + B) - C ^ 2)
  calc
    _ = (∑ q ∈ s,
        (A ^ 2 * b q ^ 2 - 2 * A * C * (a q * b q) + C ^ 2 * a q ^ 2)) +
        A ^ 2 := by
      apply congrArg (fun z : ℝ ↦ z + A ^ 2)
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = A ^ 2 * B - 2 * A * C * C + C ^ 2 * A + A ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      rfl
    _ = A * (A * (1 + B) - C ^ 2) := by ring

/-! ### Upstream module `Research/FourthCharacteristicDecay.lean` -/

lemma abs_cos_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x| ≤ Real.exp (-(2 / Real.pi ^ 2) * x ^ 2) := by
  have hpi := Real.pi_gt_three
  have hxpi : |x| ≤ Real.pi := hx.trans (by linarith)
  have hxhalf : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    constructor <;> linarith [le_abs_self x, neg_le_of_abs_le hx]
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hxhalf)]
  calc
    Real.cos x ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq hxpi
    _ ≤ Real.exp (-(2 / Real.pi ^ 2) * x ^ 2) := by
      have h := Real.add_one_le_exp (-(2 / Real.pi ^ 2) * x ^ 2)
      linarith

lemma linear_phase_sq_le (s t x y : ℝ) :
    (s * x + t * y) ^ 2 ≤ (s ^ 2 + t ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (s * y - t * x)]

lemma fourthOldPhase_abs_le_one {k q : ℕ} (hq : q ≤ k) {s t : ℝ}
    (hst : (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) ≤ 1) :
    |s * fourthWhitenedX k q + t * fourthWhitenedY k q| ≤ 1 := by
  have hnorm := fourthOldLeverage_le hq
  rw [← fourthWhitened_norm_sq_eq_leverage] at hnorm
  have hphase := linear_phase_sq_le s t (fourthWhitenedX k q) (fourthWhitenedY k q)
  have hst0 : 0 ≤ s ^ 2 + t ^ 2 := by positivity
  have hnorm0 : 0 ≤ fourthWhitenedX k q ^ 2 + fourthWhitenedY k q ^ 2 := by positivity
  have hsquare : (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2 ≤ 1 ^ 2 := by
    calc
      _ ≤ (s ^ 2 + t ^ 2) *
          (fourthWhitenedX k q ^ 2 + fourthWhitenedY k q ^ 2) := hphase
      _ ≤ (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) := by gcongr
      _ ≤ 1 := hst
      _ = 1 ^ 2 := by norm_num
  exact abs_le_of_sq_le_sq hsquare (by norm_num)

lemma fourthNewPhase_abs_le_one (k : ℕ) {s t : ℝ}
    (hst : (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) ≤ 1) :
    |t * fourthWhitenedNewY k| ≤ 1 := by
  have hnew := fourthNewLeverage_le k
  change fourthVarianceA k / fourthDet k ≤ 12 / (k + 1 : ℝ) at hnew
  rw [← fourthWhitenedNewY_sq] at hnew
  have ht : t ^ 2 ≤ s ^ 2 + t ^ 2 := by nlinarith [sq_nonneg s]
  have hnew0 : 0 ≤ fourthWhitenedNewY k ^ 2 := sq_nonneg _
  have hsquare : (t * fourthWhitenedNewY k) ^ 2 ≤ 1 ^ 2 := by
    calc
      _ = t ^ 2 * fourthWhitenedNewY k ^ 2 := by ring
      _ ≤ (s ^ 2 + t ^ 2) * fourthWhitenedNewY k ^ 2 := by gcongr
      _ ≤ (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) := by gcongr
      _ ≤ 1 := hst
      _ = 1 ^ 2 := by norm_num
  exact abs_le_of_sq_le_sq hsquare (by norm_num)

lemma fourthPhase_sq_sum (k : ℕ) (s t : ℝ) :
    (∑ q ∈ Finset.range (k + 1),
      (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2) +
      (t * fourthWhitenedNewY k) ^ 2 = s ^ 2 + t ^ 2 := by
  calc
    _ = (∑ q ∈ Finset.range (k + 1),
          (s ^ 2 * fourthWhitenedX k q ^ 2 +
            2 * s * t * (fourthWhitenedX k q * fourthWhitenedY k q) +
            t ^ 2 * fourthWhitenedY k q ^ 2)) +
        t ^ 2 * fourthWhitenedNewY k ^ 2 := by
      rw [show (t * fourthWhitenedNewY k) ^ 2 =
        t ^ 2 * fourthWhitenedNewY k ^ 2 by ring]
      apply congrArg (fun z : ℝ ↦ z + t ^ 2 * fourthWhitenedNewY k ^ 2)
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = s ^ 2 * (∑ q ∈ Finset.range (k + 1), fourthWhitenedX k q ^ 2) +
        2 * s * t * (∑ q ∈ Finset.range (k + 1),
          fourthWhitenedX k q * fourthWhitenedY k q) +
        t ^ 2 * ((∑ q ∈ Finset.range (k + 1), fourthWhitenedY k q ^ 2) +
          fourthWhitenedNewY k ^ 2) := by
      simp only [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      ring
    _ = s ^ 2 + t ^ 2 := by
      rw [fourthWhitened_cov_xx, fourthWhitened_cov_xy, fourthWhitened_cov_yy]
      ring

/-! ### Upstream module `Research/CharacteristicTaylor.lean` -/

lemma abs_cos_sub_gaussian_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - Real.exp (-(x ^ 2) / 2)| ≤ x ^ 4 / 4 := by
  let y : ℝ := -(x ^ 2) / 2
  have hx2abs : |x| ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    norm_num at this ⊢
    exact this
  rw [sq_abs] at hx2abs
  have hy : |y| ≤ 1 := by
    dsimp [y]
    rw [abs_div, abs_neg, abs_pow]
    norm_num
    nlinarith
  have hc := Real.cos_bound hx
  have he := Real.exp_bound (n := 2) hy (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, y ^ m / m.factorial) = 1 + y := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at he
  norm_num at he
  have htri : |Real.cos x - Real.exp y| ≤
      |Real.cos x - (1 - x ^ 2 / 2)| + |Real.exp y - (1 + y)| := by
    calc
      |Real.cos x - Real.exp y| =
          |(Real.cos x - (1 - x ^ 2 / 2)) + ((1 + y) - Real.exp y)| := by
        dsimp [y]
        congr 1
        ring
      _ ≤ |Real.cos x - (1 - x ^ 2 / 2)| + |(1 + y) - Real.exp y| := abs_add_le _ _
      _ = _ := by
        congr 1
        exact abs_sub_comm _ _
  dsimp [y] at htri ⊢
  calc
    |Real.cos x - Real.exp (-(x ^ 2) / 2)| ≤
        |Real.cos x - (1 - x ^ 2 / 2)| +
          |Real.exp (-(x ^ 2) / 2) - (1 + -(x ^ 2) / 2)| := htri
    _ ≤ |x| ^ 4 * (5 / 96) + |-(x ^ 2) / 2| ^ 2 * (3 / 4) := by
      apply add_le_add hc
      simpa [y] using he
    _ = x ^ 4 * (23 / 96) := by
      have habs4 : |x| ^ 4 = x ^ 4 := by
        rw [← abs_pow]
        exact abs_of_nonneg (by positivity)
      rw [habs4, abs_div, abs_neg, abs_pow]
      norm_num
      ring
    _ ≤ x ^ 4 / 4 := by
      have hx4 : 0 ≤ x ^ 4 := by positivity
      nlinarith

/-! ### Upstream module `Research/FourthCharacteristicTaylor.lean` -/

noncomputable def fourthPhase (k : ℕ) (s t : ℝ) : Option (Fin (k + 1)) → ℝ
  | none => t * fourthWhitenedNewY k
  | some q => s * fourthWhitenedX k q + t * fourthWhitenedY k q

lemma fourthPhase_abs_le_one (k : ℕ) (s t : ℝ)
    (hst : (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) ≤ 1)
    (i : Option (Fin (k + 1))) : |fourthPhase k s t i| ≤ 1 := by
  cases i with
  | none => exact fourthNewPhase_abs_le_one k hst
  | some q => exact fourthOldPhase_abs_le_one (Fin.le_last q) hst

lemma fourthPhase_fintype_sq_sum (k : ℕ) (s t : ℝ) :
    (∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 2) = s ^ 2 + t ^ 2 := by
  rw [Fintype.sum_option]
  change (t * fourthWhitenedNewY k) ^ 2 +
      (∑ q : Fin (k + 1),
        (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2) = s ^ 2 + t ^ 2
  have hsumEq :
      (∑ q : Fin (k + 1),
        (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2) =
      ∑ q ∈ Finset.range (k + 1),
        (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun q : ℕ ↦ (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2) (k + 1)
  rw [hsumEq]
  nlinarith [fourthPhase_sq_sum k s t]

lemma fourthPhase_sq_le (k : ℕ) (s t : ℝ) (i : Option (Fin (k + 1))) :
    fourthPhase k s t i ^ 2 ≤
      (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) := by
  cases i with
  | none =>
      change (t * fourthWhitenedNewY k) ^ 2 ≤ _
      have hnew := fourthNewLeverage_le k
      change fourthVarianceA k / fourthDet k ≤ 12 / (k + 1 : ℝ) at hnew
      rw [← fourthWhitenedNewY_sq] at hnew
      have ht : t ^ 2 ≤ s ^ 2 + t ^ 2 := by nlinarith [sq_nonneg s]
      calc
        _ = t ^ 2 * fourthWhitenedNewY k ^ 2 := by ring
        _ ≤ (s ^ 2 + t ^ 2) * fourthWhitenedNewY k ^ 2 := by
          exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left hnew (by positivity)
  | some q =>
      change (s * fourthWhitenedX k q + t * fourthWhitenedY k q) ^ 2 ≤ _
      have hphase := linear_phase_sq_le s t (fourthWhitenedX k q) (fourthWhitenedY k q)
      have hlev := fourthOldLeverage_le (Fin.le_last q)
      rw [← fourthWhitened_norm_sq_eq_leverage] at hlev
      exact hphase.trans (mul_le_mul_of_nonneg_left hlev (by positivity))

lemma fourthPhase_fourth_sum_le (k : ℕ) (s t : ℝ) :
    (∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 4) ≤
      (12 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2 := by
  let M : ℝ := (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    (∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 4) =
        ∑ i : Option (Fin (k + 1)),
          fourthPhase k s t i ^ 2 * fourthPhase k s t i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i : Option (Fin (k + 1)), M * fourthPhase k s t i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (fourthPhase_sq_le k s t i) (sq_nonneg _)
    _ = M * ∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 2 := by
      rw [Finset.mul_sum]
    _ = M * (s ^ 2 + t ^ 2) := by rw [fourthPhase_fintype_sq_sum]
    _ = (12 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2 := by
      dsimp [M]
      ring

/-! ### Upstream module `Research/FourthCharacteristicDampedTaylor.lean` -/

/-- A weighted telescoping inequality for finite products.  Each single-factor error is
multiplied by the majorants for all of the other factors. -/
lemma abs_prod_sub_prod_le_weighted {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, |a i| ≤ w i)
    (hb : ∀ i ∈ s, |b i| ≤ w i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤
      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, w j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hwi := hw i (Finset.mem_insert_self i s)
      have hai := ha i (Finset.mem_insert_self i s)
      have hbi := hb i (Finset.mem_insert_self i s)
      have hwS : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
      have haS : ∀ j ∈ s, |a j| ≤ w j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have hbS : ∀ j ∈ s, |b j| ≤ w j := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
      have hprodW : 0 ≤ ∏ j ∈ s, w j := Finset.prod_nonneg hwS
      have hprodB : |∏ j ∈ s, b j| ≤ ∏ j ∈ s, w j := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) hbS
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        |a i * (∏ j ∈ s, a j) - b i * ∏ j ∈ s, b j| =
            |a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
              (a i - b i) * ∏ j ∈ s, b j| := by congr 1 <;> ring
        _ ≤ |a i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| +
            |a i - b i| * |∏ j ∈ s, b j| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
        _ ≤ w i * (∑ j ∈ s, |a j - b j| * ∏ l ∈ s.erase j, w l) +
            |a i - b i| * ∏ j ∈ s, w j := by
          apply add_le_add
          · exact mul_le_mul hai (ih hwS haS hbS) (abs_nonneg _) hwi
          · exact mul_le_mul_of_nonneg_left hprodB (abs_nonneg _)
        _ = |a i - b i| * ∏ j ∈ s, w j +
            ∑ j ∈ s, |a j - b j| *
              ∏ l ∈ (insert i s).erase j, w l := by
          rw [Finset.mul_sum]
          conv_lhs => rw [add_comm]
          apply congrArg (fun z : ℝ ↦ |a i - b i| * ∏ j ∈ s, w j + z)
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := by
            intro h
            subst h
            exact hi hj
          rw [Finset.erase_insert_of_ne (Ne.symm hji), Finset.prod_insert]
          · ring
          · simp [hi]
        _ = |a i - b i| * ∏ j ∈ (insert i s).erase i, w j +
            ∑ j ∈ s, |a j - b j| *
              ∏ l ∈ (insert i s).erase j, w l := by simp [hi]

/-- When no phase carries more than half of the total square mass, the fourth-order
cosine/Gaussian product error retains a Gaussian factor from all the other phases. -/
lemma abs_cos_prod_sub_gaussian_prod_damped {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hhalf : ∀ i, x i ^ 2 ≤ (1 / 2 : ℝ) * ∑ j, x j ^ 2) :
    |(∏ i, Real.cos (x i)) - ∏ i, Real.exp (-(x i ^ 2) / 2)| ≤
      ((1 / 4 : ℝ) * ∑ i, x i ^ 4) *
        Real.exp (-(1 / Real.pi ^ 2) * ∑ i, x i ^ 2) := by
  classical
  let c : ℝ := 2 / Real.pi ^ 2
  let w : ι → ℝ := fun i ↦ Real.exp (-c * x i ^ 2)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hcHalf : c ≤ 1 / 2 := by
    dsimp [c]
    have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    apply (div_le_iff₀ hp).2
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 2)]
  have hw (i : ι) : 0 ≤ w i := (Real.exp_pos _).le
  have hcos (i : ι) : |Real.cos (x i)| ≤ w i := by
    dsimp [w, c]
    exact abs_cos_le_exp_neg_sq (hx i)
  have hgauss (i : ι) : |Real.exp (-(x i ^ 2) / 2)| ≤ w i := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ x i ^ 2 := sq_nonneg _
    nlinarith
  have htel := abs_prod_sub_prod_le_weighted Finset.univ
    (fun i ↦ Real.cos (x i)) (fun i ↦ Real.exp (-(x i ^ 2) / 2)) w
    (fun i _ ↦ hw i) (fun i _ ↦ hcos i) (fun i _ ↦ hgauss i)
  calc
    |(∏ i, Real.cos (x i)) - ∏ i, Real.exp (-(x i ^ 2) / 2)| ≤
        ∑ i, |Real.cos (x i) - Real.exp (-(x i ^ 2) / 2)| *
          ∏ j ∈ Finset.univ.erase i, w j := htel
    _ ≤ ∑ i, (x i ^ 4 / 4) *
        Real.exp (-(1 / Real.pi ^ 2) * ∑ j, x j ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have herr := abs_cos_sub_gaussian_le (hx i)
      have hsumErase : (∑ j ∈ Finset.univ.erase i, x j ^ 2) =
          (∑ j, x j ^ 2) - x i ^ 2 := by
        have h := Finset.sum_erase_add (s := Finset.univ)
          (f := fun j ↦ x j ^ 2) (Finset.mem_univ i)
        linarith
      have hremain : (1 / 2 : ℝ) * (∑ j, x j ^ 2) ≤
          ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
        rw [hsumErase]
        linarith [hhalf i]
      have hprodEq : (∏ j ∈ Finset.univ.erase i, w j) =
          Real.exp (-c * ∑ j ∈ Finset.univ.erase i, x j ^ 2) := by
        dsimp [w]
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
      have hprod : (∏ j ∈ Finset.univ.erase i, w j) ≤
          Real.exp (-(1 / Real.pi ^ 2) * ∑ j, x j ^ 2) := by
        rw [hprodEq]
        apply Real.exp_le_exp.mpr
        dsimp [c]
        calc
          -(2 / Real.pi ^ 2) * (∑ j ∈ Finset.univ.erase i, x j ^ 2) ≤
              -(2 / Real.pi ^ 2) * ((1 / 2 : ℝ) * ∑ j, x j ^ 2) :=
            mul_le_mul_of_nonpos_left hremain (neg_nonpos.mpr (by positivity))
          _ = -(1 / Real.pi ^ 2) * ∑ j, x j ^ 2 := by ring
      exact mul_le_mul herr hprod (Finset.prod_nonneg fun j hj ↦ hw j)
        (by positivity)
    _ = ((1 / 4 : ℝ) * ∑ i, x i ^ 4) *
        Real.exp (-(1 / Real.pi ^ 2) * ∑ i, x i ^ 2) := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The full whitened fourth-array characteristic product has an integrable `O(1/k)`
Taylor remainder throughout the expanding central Fourier ball. -/
lemma fourthCharacteristicProduct_damped_taylor (k : ℕ) (hk : 23 ≤ k) (s t : ℝ)
    (hst : (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) ≤ 1) :
    |Real.cos (t * fourthWhitenedNewY k) *
        (∏ q : Fin (k + 1),
          Real.cos (s * fourthWhitenedX k q + t * fourthWhitenedY k q)) -
      Real.exp (-(s ^ 2 + t ^ 2) / 2)| ≤
        ((3 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2) *
          Real.exp (-(1 / Real.pi ^ 2) * (s ^ 2 + t ^ 2)) := by
  have hkR : (24 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (show 24 ≤ k + 1 by omega)
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hcoef : 12 / (k + 1 : ℝ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hkpos).2
    nlinarith
  have hhalf (i : Option (Fin (k + 1))) :
      fourthPhase k s t i ^ 2 ≤
        (1 / 2 : ℝ) * ∑ j : Option (Fin (k + 1)), fourthPhase k s t j ^ 2 := by
    rw [fourthPhase_fintype_sq_sum]
    calc
      fourthPhase k s t i ^ 2 ≤
          (s ^ 2 + t ^ 2) * (12 / (k + 1 : ℝ)) :=
        fourthPhase_sq_le k s t i
      _ ≤ (s ^ 2 + t ^ 2) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = (1 / 2 : ℝ) * (s ^ 2 + t ^ 2) := by ring
  have hgeneric := abs_cos_prod_sub_gaussian_prod_damped
    (fourthPhase k s t) (fourthPhase_abs_le_one k s t hst) hhalf
  have hcos : (∏ i : Option (Fin (k + 1)), Real.cos (fourthPhase k s t i)) =
      Real.cos (t * fourthWhitenedNewY k) *
        ∏ q : Fin (k + 1),
          Real.cos (s * fourthWhitenedX k q + t * fourthWhitenedY k q) := by
    rw [Fintype.prod_option]
    rfl
  have hgauss : (∏ i : Option (Fin (k + 1)),
      Real.exp (-(fourthPhase k s t i ^ 2) / 2)) =
      Real.exp (-(s ^ 2 + t ^ 2) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    calc
      (∑ i : Option (Fin (k + 1)), -(fourthPhase k s t i ^ 2) / 2) =
          (-1 / 2 : ℝ) *
            ∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -(s ^ 2 + t ^ 2) / 2 := by
        rw [fourthPhase_fintype_sq_sum]
        ring
  rw [hcos, hgauss, fourthPhase_fintype_sq_sum] at hgeneric
  calc
    _ ≤ ((1 / 4 : ℝ) *
        ∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 4) *
          Real.exp (-(1 / Real.pi ^ 2) * (s ^ 2 + t ^ 2)) := hgeneric
    _ ≤ ((3 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2) *
          Real.exp (-(1 / Real.pi ^ 2) * (s ^ 2 + t ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        (1 / 4 : ℝ) *
            ∑ i : Option (Fin (k + 1)), fourthPhase k s t i ^ 4 ≤
          (1 / 4 : ℝ) *
            ((12 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2) := by
              gcongr
              exact fourthPhase_fourth_sum_le k s t
        _ = (3 / (k + 1 : ℝ)) * (s ^ 2 + t ^ 2) ^ 2 := by ring

/-! ### Upstream module `Research/FourthSupportLattice.lean` -/

/-- Integer old coefficient vectors for the pair `(fourth sum, one-step increment)`. -/
def fourthIntegerA (q : ℕ) : ℤ := Nat.choose (q + 3) 3

def fourthIntegerB (q : ℕ) : ℤ := Nat.choose (q + 3) 2

/-- The phases in the original integer dual coordinates, including the new vector. -/
noncomputable def fourthOriginalPhase (k : ℕ) (s t : ℝ) :
    Option (Fin (k + 1)) → ℝ
  | none => t
  | some q => s * fourthCoefficientA q + t * fourthCoefficientB q

/-- The original-coordinate characteristic cosine product. -/
noncomputable def fourthOriginalCharacteristicProduct (k : ℕ) (s t : ℝ) : ℝ :=
  ∏ i : Option (Fin (k + 1)), Real.cos (fourthOriginalPhase k s t i)

/-! ### Upstream module `Research/FourthModularDecay.lean` -/

/-- The global cosine Gaussian bound on a centered half-period. -/
lemma abs_cos_le_exp_neg_sq_pi_half {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |Real.cos x| ≤ Real.exp (-(2 / Real.pi ^ 2) * x ^ 2) := by
  have hxpi : |x| ≤ Real.pi := hx.trans (by linarith [Real.pi_pos])
  have hxmem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    exact ⟨neg_le_of_abs_le hx, le_of_abs_le hx⟩
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hxmem)]
  calc
    Real.cos x ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq hxpi
    _ ≤ Real.exp (-(2 / Real.pi ^ 2) * x ^ 2) := by
      have h := Real.add_one_le_exp (-(2 / Real.pi ^ 2) * x ^ 2)
      linarith

lemma abs_cos_sub_int_mul_pi (x : ℝ) (m : ℤ) :
    |Real.cos (x - (m : ℝ) * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_sub_int_mul_pi, abs_mul]
  simp

/-- A cosine factor is controlled by the square of any representative in its centered
`πℤ` residue class. -/
lemma abs_cos_le_exp_residue_sq (x : ℝ) (m : ℤ)
    (hres : |x - (m : ℝ) * Real.pi| ≤ Real.pi / 2) :
    |Real.cos x| ≤
      Real.exp (-(2 / Real.pi ^ 2) * (x - (m : ℝ) * Real.pi) ^ 2) := by
  rw [← abs_cos_sub_int_mul_pi x m]
  exact abs_cos_le_exp_neg_sq_pi_half hres

/-- Global modular-energy bound for the original-coordinate fourth characteristic product. -/
lemma fourthOriginalCharacteristicProduct_modular_decay (k : ℕ) (s t : ℝ)
    (m : Option (Fin (k + 1)) → ℤ)
    (hres : ∀ i, |fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi| ≤
      Real.pi / 2) :
    |fourthOriginalCharacteristicProduct k s t| ≤
      Real.exp (-(2 / Real.pi ^ 2) *
        ∑ i : Option (Fin (k + 1)),
          (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2) := by
  classical
  unfold fourthOriginalCharacteristicProduct
  rw [Finset.abs_prod]
  calc
    (∏ i : Option (Fin (k + 1)), |Real.cos (fourthOriginalPhase k s t i)|) ≤
        ∏ i : Option (Fin (k + 1)),
          Real.exp (-(2 / Real.pi ^ 2) *
            (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2) := by
      exact Finset.prod_le_prod (fun i hi ↦ abs_nonneg _) fun i hi ↦
        abs_cos_le_exp_residue_sq _ _ (hres i)
    _ = Real.exp (∑ i : Option (Fin (k + 1)),
        (-(2 / Real.pi ^ 2) *
          (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2)) := by
      rw [Real.exp_sum]
    _ = Real.exp (-(2 / Real.pi ^ 2) *
        ∑ i : Option (Fin (k + 1)),
          (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2) := by
      congr 1
      rw [Finset.mul_sum]

/-- Any lower bound for the centered modular phase energy immediately gives an exponential
high-frequency bound. -/
lemma fourthOriginalCharacteristicProduct_decay_of_modular_energy
    (k : ℕ) (s t η : ℝ) (m : Option (Fin (k + 1)) → ℤ)
    (hres : ∀ i, |fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi| ≤
      Real.pi / 2)
    (henergy : η ≤ ∑ i : Option (Fin (k + 1)),
      (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2) :
    |fourthOriginalCharacteristicProduct k s t| ≤
      Real.exp (-(2 / Real.pi ^ 2) * η) := by
  calc
    _ ≤ Real.exp (-(2 / Real.pi ^ 2) *
        ∑ i : Option (Fin (k + 1)),
          (fourthOriginalPhase k s t i - (m i : ℝ) * Real.pi) ^ 2) :=
      fourthOriginalCharacteristicProduct_modular_decay k s t m hres
    _ ≤ Real.exp (-(2 / Real.pi ^ 2) * η) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left henergy (neg_nonpos.mpr (by positivity))

/-! ### Upstream module `Research/FourthPhaseFiniteDifferences.lean` -/

/-- The old original-coordinate phase as a polynomial sequence in the coefficient lag. -/
noncomputable def fourthOldPolynomialPhase (q : ℕ) (s t : ℝ) : ℝ :=
  s * fourthCoefficientA q + t * fourthCoefficientB q

lemma fourthOldPolynomialPhase_second_difference (q : ℕ) (s t : ℝ) :
    fourthOldPolynomialPhase (q + 2) s t -
        2 * fourthOldPolynomialPhase (q + 1) s t +
      fourthOldPolynomialPhase q s t = s * (q + 3 : ℝ) + t := by
  unfold fourthOldPolynomialPhase
  simp_rw [fourthCoefficientA_formula, fourthCoefficientB_formula]
  push_cast
  ring

lemma fourthOldPolynomialPhase_third_difference (q : ℕ) (s t : ℝ) :
    fourthOldPolynomialPhase (q + 3) s t -
        3 * fourthOldPolynomialPhase (q + 2) s t +
      3 * fourthOldPolynomialPhase (q + 1) s t -
        fourthOldPolynomialPhase q s t = s := by
  unfold fourthOldPolynomialPhase
  simp_rw [fourthCoefficientA_formula, fourthCoefficientB_formula]
  push_cast
  ring

/-- Sharp three-variable Cauchy--Schwarz inequality for second finite differences. -/
lemma second_difference_sq_le (x0 x1 x2 : ℝ) :
    (x2 - 2 * x1 + x0) ^ 2 ≤ 6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  nlinarith [sq_nonneg (x1 + 2 * x0), sq_nonneg (x2 - x0),
    sq_nonneg (-2 * x2 - x1)]

/-- Sharp four-variable Cauchy--Schwarz inequality for third finite differences. -/
lemma third_difference_sq_le (x0 x1 x2 x3 : ℝ) :
    (x3 - 3 * x2 + 3 * x1 - x0) ^ 2 ≤
      20 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  nlinarith [sq_nonneg (-x1 - 3 * x0), sq_nonneg (-x2 + 3 * x0),
    sq_nonneg (-x3 + x0), sq_nonneg (3 * x2 + 3 * x1),
    sq_nonneg (3 * x3 - x1), sq_nonneg (-3 * x3 - x2)]

/-- Three consecutive modular residuals control the centered residue of the linear second
finite-difference phase `s(q+3)+t`. -/
lemma fourthPhase_second_difference_residue_sq_le (q : ℕ) (s t : ℝ)
    (m0 m1 m2 : ℤ) :
    (s * (q + 3 : ℝ) + t -
      ((m2 : ℝ) - 2 * (m1 : ℝ) + (m0 : ℝ)) * Real.pi) ^ 2 ≤
      6 * ((fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 2) s t - (m2 : ℝ) * Real.pi) ^ 2) := by
  let r0 := fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi
  let r1 := fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi
  let r2 := fourthOldPolynomialPhase (q + 2) s t - (m2 : ℝ) * Real.pi
  have h := second_difference_sq_le r0 r1 r2
  have hphase := fourthOldPolynomialPhase_second_difference q s t
  have hlin : r2 - 2 * r1 + r0 = s * (q + 3 : ℝ) + t -
      ((m2 : ℝ) - 2 * (m1 : ℝ) + (m0 : ℝ)) * Real.pi := by
    dsimp [r0, r1, r2]
    rw [← hphase]
    ring
  rw [← hlin]
  exact h

/-- Four consecutive modular residuals control the centered residue of the constant third
finite-difference phase `s`. -/
lemma fourthPhase_third_difference_residue_sq_le (q : ℕ) (s t : ℝ)
    (m0 m1 m2 m3 : ℤ) :
    (s - ((m3 : ℝ) - 3 * (m2 : ℝ) + 3 * (m1 : ℝ) - (m0 : ℝ)) *
      Real.pi) ^ 2 ≤
      20 * ((fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 2) s t - (m2 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 3) s t - (m3 : ℝ) * Real.pi) ^ 2) := by
  let r0 := fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi
  let r1 := fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi
  let r2 := fourthOldPolynomialPhase (q + 2) s t - (m2 : ℝ) * Real.pi
  let r3 := fourthOldPolynomialPhase (q + 3) s t - (m3 : ℝ) * Real.pi
  have h := third_difference_sq_le r0 r1 r2 r3
  have hphase := fourthOldPolynomialPhase_third_difference q s t
  have hlin : r3 - 3 * r2 + 3 * r1 - r0 =
      s - ((m3 : ℝ) - 3 * (m2 : ℝ) + 3 * (m1 : ℝ) - (m0 : ℝ)) *
        Real.pi := by
    dsimp [r0, r1, r2, r3]
    linear_combination hphase
  rw [← hlin]
  exact h

/-! ### Upstream module `Research/FourthPhaseDifferenceHierarchy.lean` -/

lemma fourthOldPolynomialPhase_first_difference (q : ℕ) (s t : ℝ) :
    fourthOldPolynomialPhase (q + 1) s t - fourthOldPolynomialPhase q s t =
      s * fourthCoefficientB q + t * (q + 3 : ℝ) := by
  unfold fourthOldPolynomialPhase
  rw [fourthCoefficientA_formula, fourthCoefficientA_formula,
    fourthCoefficientB_formula, fourthCoefficientB_formula]
  push_cast
  ring

lemma first_difference_sq_le (x0 x1 : ℝ) :
    (x1 - x0) ^ 2 ≤ 2 * (x0 ^ 2 + x1 ^ 2) := by
  nlinarith [sq_nonneg (x0 + x1)]

/-- Two consecutive modular phase residuals control the residue of the quadratic first
finite-difference phase. -/
lemma fourthPhase_first_difference_residue_sq_le (q : ℕ) (s t : ℝ)
    (m0 m1 : ℤ) :
    (s * fourthCoefficientB q + t * (q + 3 : ℝ) -
      ((m1 : ℝ) - (m0 : ℝ)) * Real.pi) ^ 2 ≤
      2 * ((fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi) ^ 2 +
        (fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi) ^ 2) := by
  let r0 := fourthOldPolynomialPhase q s t - (m0 : ℝ) * Real.pi
  let r1 := fourthOldPolynomialPhase (q + 1) s t - (m1 : ℝ) * Real.pi
  have h := first_difference_sq_le r0 r1
  have hphase := fourthOldPolynomialPhase_first_difference q s t
  have hlin : r1 - r0 = s * fourthCoefficientB q + t * (q + 3 : ℝ) -
      ((m1 : ℝ) - (m0 : ℝ)) * Real.pi := by
    dsimp [r0, r1]
    rw [← hphase]
    ring
  rw [← hlin]
  exact h

/-! ### Upstream module `Research/FourthOriginalNoWrapDecay.lean` -/

/-- Exact original-coordinate phase-square identity. -/
lemma fourthOriginalPhase_sq_sum (k : ℕ) (s t : ℝ) :
    (∑ i : Option (Fin (k + 1)), fourthOriginalPhase k s t i ^ 2) =
      fourthVarianceA k * s ^ 2 +
        2 * fourthIncrementCovarianceC k * s * t +
        fourthIncrementVarianceB k * t ^ 2 := by
  rw [Fintype.sum_option]
  change t ^ 2 + (∑ q : Fin (k + 1),
      (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2) = _
  have hsumEq : (∑ q : Fin (k + 1),
      (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2) =
      ∑ q ∈ Finset.range (k + 1),
        (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun q : ℕ ↦ (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2) (k + 1)
  rw [hsumEq]
  unfold fourthVarianceA fourthIncrementCovarianceC fourthIncrementVarianceB
  simp_rw [show ∀ q : ℕ,
      (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2 =
        s ^ 2 * fourthCoefficientA q ^ 2 +
          2 * s * t * (fourthCoefficientA q * fourthCoefficientB q) +
          t ^ 2 * fourthCoefficientB q ^ 2 by intro q; ring]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  unfold fourthCoefficientA fourthCoefficientB
  ring

lemma fourthCoefficientA_mono {q k : ℕ} (hq : q ≤ k) :
    fourthCoefficientA q ≤ fourthCoefficientA k := by
  unfold fourthCoefficientA
  exact_mod_cast Nat.choose_le_choose 3 (by omega : q + 3 ≤ k + 3)

lemma fourthCoefficientB_mono {q k : ℕ} (hq : q ≤ k) :
    fourthCoefficientB q ≤ fourthCoefficientB k := by
  unfold fourthCoefficientB
  exact_mod_cast Nat.choose_le_choose 2 (by omega : q + 3 ≤ k + 3)

/-! ### Upstream module `Research/FourthPhaseEnergyHierarchy.lean` -/

/-- Zero is a nearest `πℤ` representative throughout the centered half-period. -/
lemma abs_le_abs_sub_int_mul_pi {x : ℝ} (hx : |x| ≤ Real.pi / 2) (m : ℤ) :
    |x| ≤ |x - (m : ℝ) * Real.pi| := by
  by_cases hm : m = 0
  · subst m
    simp
  have hmabsZ : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have hmabsR : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hmabsZ
  have hmpi : Real.pi ≤ |(m : ℝ) * Real.pi| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have htri : |(m : ℝ) * Real.pi| ≤
      |x - (m : ℝ) * Real.pi| + |x| := by
    calc
      |(m : ℝ) * Real.pi| = |((m : ℝ) * Real.pi - x) + x| := by ring_nf
      _ ≤ |(m : ℝ) * Real.pi - x| + |x| := abs_add_le _ _
      _ = |x - (m : ℝ) * Real.pi| + |x| := by rw [abs_sub_comm]
  nlinarith

lemma sq_le_sq_sub_int_mul_pi {x : ℝ} (hx : |x| ≤ Real.pi / 2) (m : ℤ) :
    x ^ 2 ≤ (x - (m : ℝ) * Real.pi) ^ 2 := by
  exact sq_le_sq.mpr (abs_le_abs_sub_int_mul_pi hx m)

/-- A shifted nonnegative finite sum is bounded by a slightly longer initial sum. -/
lemma sum_range_shift_le_sum_range_add (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (N d D : ℕ) (hd : d ≤ D) :
    (∑ q ∈ Finset.range N, f (d + q)) ≤
      ∑ q ∈ Finset.range (N + D), f q := by
  have hfirst : (∑ q ∈ Finset.range N, f (d + q)) ≤
      ∑ q ∈ Finset.range (d + N), f q := by
    rw [Finset.sum_range_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun q hq ↦ hf q)
  have hsub : Finset.range (d + N) ⊆ Finset.range (N + D) := by
    apply Finset.range_mono
    omega
  exact hfirst.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q hq hnot ↦ hf q))

/-- Summed first-difference modular energy. -/
lemma fourthPhase_first_difference_energy_sum (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    (∑ q ∈ Finset.range N,
      (s * fourthCoefficientB q + t * (q + 3 : ℝ) -
        (((m (q + 1) : ℤ) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2) ≤
      4 * ∑ q ∈ Finset.range (N + 1),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  have hpoint (q : ℕ) :
      (s * fourthCoefficientB q + t * (q + 3 : ℝ) -
        ((m (q + 1) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2 ≤
        2 * (r q + r (q + 1)) := by
    exact fourthPhase_first_difference_residue_sq_le q s t (m q) (m (q + 1))
  calc
    _ ≤ ∑ q ∈ Finset.range N, 2 * (r q + r (q + 1)) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    _ = 2 * ((∑ q ∈ Finset.range N, r q) +
        ∑ q ∈ Finset.range N, r (q + 1)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((∑ q ∈ Finset.range (N + 1), r q) +
        ∑ q ∈ Finset.range (N + 1), r q) := by
      have h0 : (∑ q ∈ Finset.range N, r q) ≤
          ∑ q ∈ Finset.range (N + 1), r q :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N ≤ N + 1))
          (fun q hq hnot ↦ sq_nonneg _)
      have h1 : (∑ q ∈ Finset.range N, r (q + 1)) ≤
          ∑ q ∈ Finset.range (N + 1), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 1 1 le_rfl
      nlinarith
    _ = 4 * ∑ q ∈ Finset.range (N + 1),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-- Summed second-difference modular energy. -/
lemma fourthPhase_second_difference_energy_sum (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    (∑ q ∈ Finset.range N,
      (s * (q + 3 : ℝ) + t -
        ((m (q + 2) : ℝ) - 2 * (m (q + 1) : ℝ) + (m q : ℝ)) * Real.pi) ^ 2) ≤
      18 * ∑ q ∈ Finset.range (N + 2),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  have hpoint (q : ℕ) :
      (s * (q + 3 : ℝ) + t -
        ((m (q + 2) : ℝ) - 2 * (m (q + 1) : ℝ) + (m q : ℝ)) * Real.pi) ^ 2 ≤
        6 * (r q + r (q + 1) + r (q + 2)) := by
    exact fourthPhase_second_difference_residue_sq_le q s t
      (m q) (m (q + 1)) (m (q + 2))
  calc
    _ ≤ ∑ q ∈ Finset.range N, 6 * (r q + r (q + 1) + r (q + 2)) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    _ = 6 * ((∑ q ∈ Finset.range N, r q) +
        (∑ q ∈ Finset.range N, r (q + 1)) +
        ∑ q ∈ Finset.range N, r (q + 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 6 * ((∑ q ∈ Finset.range (N + 2), r q) +
        (∑ q ∈ Finset.range (N + 2), r q) +
        ∑ q ∈ Finset.range (N + 2), r q) := by
      have h0 : (∑ q ∈ Finset.range N, r q) ≤
          ∑ q ∈ Finset.range (N + 2), r q :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N ≤ N + 2))
          (fun q hq hnot ↦ sq_nonneg _)
      have h1 : (∑ q ∈ Finset.range N, r (q + 1)) ≤
          ∑ q ∈ Finset.range (N + 2), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 1 2 (by omega)
      have h2 : (∑ q ∈ Finset.range N, r (q + 2)) ≤
          ∑ q ∈ Finset.range (N + 2), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 2 2 le_rfl
      nlinarith
    _ = 18 * ∑ q ∈ Finset.range (N + 2),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-- Summed third-difference modular energy. -/
lemma fourthPhase_third_difference_energy_sum (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    (∑ q ∈ Finset.range N,
      (s - ((m (q + 3) : ℝ) - 3 * (m (q + 2) : ℝ) +
        3 * (m (q + 1) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2) ≤
      80 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  have hpoint (q : ℕ) :
      (s - ((m (q + 3) : ℝ) - 3 * (m (q + 2) : ℝ) +
        3 * (m (q + 1) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2 ≤
        20 * (r q + r (q + 1) + r (q + 2) + r (q + 3)) := by
    exact fourthPhase_third_difference_residue_sq_le q s t
      (m q) (m (q + 1)) (m (q + 2)) (m (q + 3))
  calc
    _ ≤ ∑ q ∈ Finset.range N,
        20 * (r q + r (q + 1) + r (q + 2) + r (q + 3)) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    _ = 20 * ((∑ q ∈ Finset.range N, r q) +
        (∑ q ∈ Finset.range N, r (q + 1)) +
        (∑ q ∈ Finset.range N, r (q + 2)) +
        ∑ q ∈ Finset.range N, r (q + 3)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 20 * ((∑ q ∈ Finset.range (N + 3), r q) +
        (∑ q ∈ Finset.range (N + 3), r q) +
        (∑ q ∈ Finset.range (N + 3), r q) +
        ∑ q ∈ Finset.range (N + 3), r q) := by
      have h0 : (∑ q ∈ Finset.range N, r q) ≤
          ∑ q ∈ Finset.range (N + 3), r q :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N ≤ N + 3))
          (fun q hq hnot ↦ sq_nonneg _)
      have h1 : (∑ q ∈ Finset.range N, r (q + 1)) ≤
          ∑ q ∈ Finset.range (N + 3), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 1 3 (by omega)
      have h2 : (∑ q ∈ Finset.range N, r (q + 2)) ≤
          ∑ q ∈ Finset.range (N + 3), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 2 3 (by omega)
      have h3 : (∑ q ∈ Finset.range N, r (q + 3)) ≤
          ∑ q ∈ Finset.range (N + 3), r q := by
        simpa [add_comm] using sum_range_shift_le_sum_range_add r
          (fun q ↦ sq_nonneg _) N 3 3 le_rfl
      nlinarith
    _ = 80 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-- On the fundamental half-cell, total phase energy controls the cubic dual coordinate. -/
lemma fourthPhase_energy_controls_cubic_coordinate (N : ℕ) (s t : ℝ) (m : ℕ → ℤ)
    (hs : |s| ≤ Real.pi / 2) :
    (N : ℝ) * s ^ 2 ≤
      80 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  calc
    (N : ℝ) * s ^ 2 = ∑ q ∈ Finset.range N, s ^ 2 := by simp
    _ ≤ ∑ q ∈ Finset.range N,
        (s - ((m (q + 3) : ℝ) - 3 * (m (q + 2) : ℝ) +
          3 * (m (q + 1) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      let z : ℤ := m (q + 3) - 3 * m (q + 2) + 3 * m (q + 1) - m q
      have hz := sq_le_sq_sub_int_mul_pi hs z
      have hzcast : (z : ℝ) = (m (q + 3) : ℝ) - 3 * (m (q + 2) : ℝ) +
          3 * (m (q + 1) : ℝ) - (m q : ℝ) := by
        dsimp [z]
        push_cast
        ring
      rw [hzcast] at hz
      exact hz
    _ ≤ _ := fourthPhase_third_difference_energy_sum N s t m

/-! ### Upstream module `Research/LinearModularEnergy.lean` -/

/-- Pairing a linear phase sequence at lag `L` converts modular residual energy into a coercive
bound for the unwrapped increment `aL`. -/
lemma linearPhase_pair_lag_energy (N L : ℕ) (a b : ℝ) (m : ℕ → ℤ)
    (hL : L ≤ N) (hcenter : |a| * (L : ℝ) ≤ Real.pi / 2) :
    ((N - L : ℕ) : ℝ) * (a * (L : ℝ)) ^ 2 ≤
      4 * ∑ q ∈ Finset.range N,
        (b + a * (q : ℝ) - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦ b + a * (q : ℝ) - (m q : ℝ) * Real.pi
  have hpoint (q : ℕ) :
      (a * (L : ℝ)) ^ 2 ≤ 2 * (r q ^ 2 + r (q + L) ^ 2) := by
    let z : ℤ := m (q + L) - m q
    have hcenter' : |a * (L : ℝ)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ))]
      exact hcenter
    have hnear := sq_le_sq_sub_int_mul_pi hcenter' z
    have hdiff : r (q + L) - r q =
        a * (L : ℝ) - (z : ℝ) * Real.pi := by
      dsimp [r, z]
      push_cast
      ring
    rw [← hdiff] at hnear
    exact hnear.trans (first_difference_sq_le (r q) (r (q + L)))
  calc
    ((N - L : ℕ) : ℝ) * (a * (L : ℝ)) ^ 2 =
        ∑ q ∈ Finset.range (N - L), (a * (L : ℝ)) ^ 2 := by simp
    _ ≤ ∑ q ∈ Finset.range (N - L), 2 * (r q ^ 2 + r (q + L) ^ 2) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    _ = 2 * ((∑ q ∈ Finset.range (N - L), r q ^ 2) +
        ∑ q ∈ Finset.range (N - L), r (q + L) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((∑ q ∈ Finset.range N, r q ^ 2) +
        ∑ q ∈ Finset.range N, r q ^ 2) := by
      have h0 : (∑ q ∈ Finset.range (N - L), r q ^ 2) ≤
          ∑ q ∈ Finset.range N, r q ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N - L ≤ N))
          (fun q hq hnot ↦ sq_nonneg _)
      have hshift : (∑ q ∈ Finset.range (N - L), r (q + L) ^ 2) ≤
          ∑ q ∈ Finset.range N, r q ^ 2 := by
        have h := sum_range_shift_le_sum_range_add (fun q ↦ r q ^ 2)
          (fun q ↦ sq_nonneg _) (N - L) L L le_rfl
        have hLN : L + (N - L) = N := by omega
        simpa [add_comm, hLN] using h
      nlinarith
    _ = 4 * ∑ q ∈ Finset.range N,
        (b + a * (q : ℝ) - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-! ### Upstream module `Research/LinearModularCoercivity.lean` -/

/-- If a centered linear modular phase has energy below a fixed fraction of its length, then its
step is in the genuinely local regime `N|a|<1`. -/
lemma linearPhase_small_energy_forces_local (N : ℕ) (a b : ℝ) (m : ℕ → ℤ)
    (hN : 1 ≤ N) (ha0 : 0 < |a|) (ha : |a| ≤ 1 / 4)
    (henergy : 128 * (∑ q ∈ Finset.range N,
      (b + a * (q : ℝ) - (m q : ℝ) * Real.pi) ^ 2) < N) :
    (N : ℝ) * |a| < 1 := by
  by_contra hnot
  have hNa : 1 ≤ (N : ℝ) * |a| := le_of_not_gt hnot
  let L : ℕ := ⌊(1 / (2 * |a|) : ℝ)⌋₊
  have hden : 0 < 2 * |a| := by positivity
  have hfloor : (L : ℝ) ≤ 1 / (2 * |a|) := by
    dsimp [L]
    exact Nat.floor_le (by positivity)
  have hfloorNext : 1 / (2 * |a|) < (L : ℝ) + 1 := by
    dsimp [L]
    exact Nat.lt_floor_add_one _
  have hLagUpper : |a| * (L : ℝ) ≤ 1 / 2 := by
    calc
      |a| * (L : ℝ) ≤ |a| * (1 / (2 * |a|)) :=
        mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
      _ = 1 / 2 := by field_simp
  have hLagLower : 1 / 4 ≤ |a| * (L : ℝ) := by
    have ha_nonneg := abs_nonneg a
    have hm := (div_lt_iff₀ hden).mp hfloorNext
    nlinarith
  have hinvLe : 1 / (2 * |a|) ≤ (N : ℝ) / 2 := by
    apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  have hLhalf : (L : ℝ) ≤ (N : ℝ) / 2 := hfloor.trans hinvLe
  have hLN : L ≤ N := by
    exact_mod_cast (hLhalf.trans (by nlinarith : (N : ℝ) / 2 ≤ N))
  have hNsub : (N : ℝ) / 2 ≤ ((N - L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLN]
    linarith
  have hcenter : |a| * (L : ℝ) ≤ Real.pi / 2 :=
    hLagUpper.trans (by nlinarith [Real.pi_gt_three])
  have hpair := linearPhase_pair_lag_energy N L a b m hLN hcenter
  have haLagSq : (1 / 4 : ℝ) ^ 2 ≤ (a * (L : ℝ)) ^ 2 := by
    have habs : |a * (L : ℝ)| = |a| * (L : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ))]
    have h := hLagLower
    rw [← habs] at h
    exact sq_le_sq.mpr (by simpa using h)
  have hsum_nonneg : 0 ≤ ∑ q ∈ Finset.range N,
      (b + a * (q : ℝ) - (m q : ℝ) * Real.pi) ^ 2 :=
    Finset.sum_nonneg fun q hq ↦ sq_nonneg _
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlower : (N : ℝ) / 32 ≤
      ((N - L : ℕ) : ℝ) * (a * (L : ℝ)) ^ 2 := by
    nlinarith
  nlinarith

/-- Once in the local regime, the half-length lag gives cubic-in-length control of the slope. -/
lemma linearPhase_local_slope_energy (N : ℕ) (a b : ℝ) (m : ℕ → ℤ)
    (hN : 2 ≤ N) (hlocal : (N : ℝ) * |a| < 1) :
    (N : ℝ) ^ 3 * a ^ 2 ≤
      288 * ∑ q ∈ Finset.range N,
        (b + a * (q : ℝ) - (m q : ℝ) * Real.pi) ^ 2 := by
  let L := N / 2
  have hLN : L ≤ N := by dsimp [L]; omega
  have hLlower : (N : ℝ) / 3 ≤ (L : ℝ) := by
    have hc : (N : ℝ) ≤ 3 * (L : ℝ) := by
      exact_mod_cast (show N ≤ 3 * (N / 2) by omega)
    linarith
  have hNsub : (N : ℝ) / 2 ≤ ((N - L : ℕ) : ℝ) := by
    have hc : (N : ℝ) ≤ 2 * ((N - L : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2 * (N - N / 2) by omega)
    linarith
  have hcenter : |a| * (L : ℝ) ≤ Real.pi / 2 := by
    have hLcast : (L : ℝ) ≤ N := by exact_mod_cast hLN
    have : |a| * (L : ℝ) < 1 := by
      calc
        _ ≤ |a| * (N : ℝ) := mul_le_mul_of_nonneg_left hLcast (abs_nonneg _)
        _ = (N : ℝ) * |a| := by ring
        _ < 1 := hlocal
    nlinarith [Real.pi_gt_three]
  have hpair := linearPhase_pair_lag_energy N L a b m hLN hcenter
  have hsquares : (a * (L : ℝ)) ^ 2 = a ^ 2 * (L : ℝ) ^ 2 := by ring
  rw [hsquares] at hpair
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg _
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hL0 : 0 ≤ (L : ℝ) := by positivity
  have hLsq : ((N : ℝ) / 3) ^ 2 ≤ (L : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hLlower 2
  have hbase : ((N : ℝ) / 2) * ((N : ℝ) / 3) ^ 2 ≤
      ((N - L : ℕ) : ℝ) * (L : ℝ) ^ 2 := by
    calc
      _ ≤ ((N - L : ℕ) : ℝ) * ((N : ℝ) / 3) ^ 2 :=
        mul_le_mul_of_nonneg_right hNsub (sq_nonneg _)
      _ ≤ ((N - L : ℕ) : ℝ) * (L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hLsq (by positivity)
  have hprodLower : (N : ℝ) ^ 3 * a ^ 2 / 18 ≤
      ((N - L : ℕ) : ℝ) * (a ^ 2 * (L : ℝ) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right hbase ha2
    nlinarith
  nlinarith

/-! ### Upstream module `Research/FourthModularLinearStage.lean` -/

/-- Integer representatives induced on the second finite differences. -/
def fourthSecondDifferenceIndex (m : ℕ → ℤ) (q : ℕ) : ℤ :=
  m (q + 2) - 2 * m (q + 1) + m q

/-- The second-difference residual energy, written as a linear modular phase. -/
noncomputable def fourthSecondDifferenceEnergy (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) : ℝ :=
  ∑ q ∈ Finset.range N,
    ((3 * s + t) + s * (q : ℝ) -
      (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) ^ 2

lemma fourthSecondDifferenceEnergy_eq (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    fourthSecondDifferenceEnergy N s t m =
      ∑ q ∈ Finset.range N,
        (s * (q + 3 : ℝ) + t -
          ((m (q + 2) : ℝ) - 2 * (m (q + 1) : ℝ) + (m q : ℝ)) * Real.pi) ^ 2 := by
  unfold fourthSecondDifferenceEnergy fourthSecondDifferenceIndex
  apply Finset.sum_congr rfl
  intro q hq
  push_cast
  congr 1
  ring

lemma fourthSecondDifferenceEnergy_le (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    fourthSecondDifferenceEnergy N s t m ≤
      18 * ∑ q ∈ Finset.range (N + 2),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  rw [fourthSecondDifferenceEnergy_eq]
  exact fourthPhase_second_difference_energy_sum N s t m

/-- A sufficiently small normalized old-phase energy de-aliases the linear second-difference
sequence and controls both naturally rescaled original dual coordinates. -/
lemma fourth_modular_linear_stage (N : ℕ) (s t : ℝ) (m : ℕ → ℤ)
    (hN : 2 ≤ N) (hs : |s| ≤ Real.pi / 2) (ht : |t| ≤ Real.pi / 2)
    (hsmall : 100000 * (∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N) :
    (N : ℝ) * |s| < 1 ∧
    (N : ℝ) ^ 3 * s ^ 2 ≤
      5184 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 ∧
    (N : ℝ) * t ^ 2 ≤
      50000 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let E : ℝ := ∑ q ∈ Finset.range (N + 3),
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  let E2 : ℝ := fourthSecondDifferenceEnergy N s t m
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q hq ↦ sq_nonneg _
  have hE2 : E2 ≤ 18 * E := by
    dsimp [E, E2]
    have h := fourthSecondDifferenceEnergy_le N s t m
    exact h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : N + 2 ≤ N + 3))
        (fun q hq hnot ↦ sq_nonneg _)) (by norm_num))
  have hthird : (N : ℝ) * s ^ 2 ≤ 80 * E := by
    dsimp [E]
    exact fourthPhase_energy_controls_cubic_coordinate N s t m hs
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsquarter : |s| ≤ 1 / 4 := by
    have hs2 : s ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      nlinarith
    have habs2 : |s| ^ 2 < (1 / 4 : ℝ) ^ 2 := by simpa [sq_abs] using hs2
    exact (sq_lt_sq₀ (abs_nonneg s) (by norm_num)).mp habs2 |>.le
  have hE2small : 128 * E2 < N := by nlinarith
  have hsLocal : (N : ℝ) * |s| < 1 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · apply linearPhase_small_energy_forces_local N s (3 * s + t)
        (fourthSecondDifferenceIndex m) (by omega) (abs_pos.mpr hs0) hsquarter
      simpa [E2, fourthSecondDifferenceEnergy] using hE2small
  have hsScaled : (N : ℝ) ^ 3 * s ^ 2 ≤ 5184 * E := by
    have hlin := linearPhase_local_slope_energy N s (3 * s + t)
      (fourthSecondDifferenceIndex m) hN hsLocal
    have hlin' : (N : ℝ) ^ 3 * s ^ 2 ≤ 288 * E2 := by
      simpa [E2, fourthSecondDifferenceEnergy] using hlin
    nlinarith
  have htpoint (q : ℕ) (hq : q ∈ Finset.range N) :
      t ^ 2 ≤ 2 * (((3 * s + t) + s * (q : ℝ) -
        (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) ^ 2 +
        (s * (q + 3 : ℝ)) ^ 2) := by
    have hnear := sq_le_sq_sub_int_mul_pi ht (fourthSecondDifferenceIndex m q)
    have hid : t - (fourthSecondDifferenceIndex m q : ℝ) * Real.pi =
        ((3 * s + t) + s * (q : ℝ) -
          (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) -
        s * (q + 3 : ℝ) := by ring
    rw [hid] at hnear
    have hc := first_difference_sq_le
      (s * (q + 3 : ℝ))
      ((3 * s + t) + s * (q : ℝ) -
        (fourthSecondDifferenceIndex m q : ℝ) * Real.pi)
    have hc' : (((3 * s + t) + s * (q : ℝ) -
        (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) -
        s * (q + 3 : ℝ)) ^ 2 ≤
        2 * (((3 * s + t) + s * (q : ℝ) -
          (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) ^ 2 +
          (s * (q + 3 : ℝ)) ^ 2) := by
      nlinarith
    exact hnear.trans hc'
  have hqsum : (∑ q ∈ Finset.range N, (s * (q + 3 : ℝ)) ^ 2) ≤
      4 * (N : ℝ) ^ 3 * s ^ 2 := by
    calc
      _ ≤ ∑ _q ∈ Finset.range N, (s * (N + 2 : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        have hqN : (q + 3 : ℝ) ≤ N + 2 := by
          have := Finset.mem_range.mp hq
          exact_mod_cast (by omega : q + 3 ≤ N + 2)
        have hq0 : (0 : ℝ) ≤ q + 3 := by positivity
        have hN0 : (0 : ℝ) ≤ N + 2 := by positivity
        nlinarith [sq_nonneg s, (sq_le_sq₀ hq0 hN0).2 hqN]
      _ = (N : ℝ) * (s * (N + 2 : ℝ)) ^ 2 := by simp
      _ ≤ 4 * (N : ℝ) ^ 3 * s ^ 2 := by
        have hNp : (N + 2 : ℝ) ≤ 2 * N := by nlinarith
        have hNp0 : (0 : ℝ) ≤ N + 2 := by positivity
        have h2N0 : (0 : ℝ) ≤ 2 * N := by positivity
        have hsq := (sq_le_sq₀ hNp0 h2N0).2 hNp
        calc
          (N : ℝ) * (s * (N + 2 : ℝ)) ^ 2 =
              ((N : ℝ) * s ^ 2) * (N + 2 : ℝ) ^ 2 := by ring
          _ ≤ ((N : ℝ) * s ^ 2) * (2 * N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * (N : ℝ) ^ 3 * s ^ 2 := by ring
  have htScaled : (N : ℝ) * t ^ 2 ≤ 50000 * E := by
    have hsumPoint : (∑ _q ∈ Finset.range N, t ^ 2) ≤
        ∑ q ∈ Finset.range N, 2 *
          (((3 * s + t) + s * (q : ℝ) -
            (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) ^ 2 +
            (s * (q + 3 : ℝ)) ^ 2) :=
      Finset.sum_le_sum fun q hq ↦ htpoint q hq
    have hsumEq : (∑ _q ∈ Finset.range N, t ^ 2) = (N : ℝ) * t ^ 2 := by simp
    have hright : (∑ q ∈ Finset.range N, 2 *
          (((3 * s + t) + s * (q : ℝ) -
            (fourthSecondDifferenceIndex m q : ℝ) * Real.pi) ^ 2 +
            (s * (q + 3 : ℝ)) ^ 2)) =
        2 * (E2 + ∑ q ∈ Finset.range N, (s * (q + 3 : ℝ)) ^ 2) := by
      dsimp [E2, fourthSecondDifferenceEnergy]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsumEq, hright] at hsumPoint
    nlinarith
  exact ⟨hsLocal, hsScaled, htScaled⟩

/-! ### Upstream module `Research/ModularDifferenceTransforms.lean` -/

/-- Taking a fixed lag difference costs at most a factor four in modular residual energy. -/
lemma modular_lag_difference_energy (y : ℕ → ℝ) (m : ℕ → ℤ) (N L : ℕ)
    (hL : L ≤ N) :
    (∑ q ∈ Finset.range (N - L),
      ((y (q + L) - y q) - ((m (q + L) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2) ≤
      4 * ∑ q ∈ Finset.range N, (y q - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦ y q - (m q : ℝ) * Real.pi
  have hpoint (q : ℕ) :
      ((y (q + L) - y q) - ((m (q + L) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2 ≤
        2 * (r q ^ 2 + r (q + L) ^ 2) := by
    have hid : (y (q + L) - y q) -
        ((m (q + L) : ℝ) - (m q : ℝ)) * Real.pi = r (q + L) - r q := by
      dsimp [r]
      ring
    rw [hid]
    exact first_difference_sq_le _ _
  calc
    _ ≤ ∑ q ∈ Finset.range (N - L), 2 * (r q ^ 2 + r (q + L) ^ 2) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    _ = 2 * ((∑ q ∈ Finset.range (N - L), r q ^ 2) +
        ∑ q ∈ Finset.range (N - L), r (q + L) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((∑ q ∈ Finset.range N, r q ^ 2) +
        ∑ q ∈ Finset.range N, r q ^ 2) := by
      have h0 : (∑ q ∈ Finset.range (N - L), r q ^ 2) ≤
          ∑ q ∈ Finset.range N, r q ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : N - L ≤ N))
          (fun q hq hnot ↦ sq_nonneg _)
      have hshift : (∑ q ∈ Finset.range (N - L), r (q + L) ^ 2) ≤
          ∑ q ∈ Finset.range N, r q ^ 2 := by
        have h := sum_range_shift_le_sum_range_add (fun q ↦ r q ^ 2)
          (fun q ↦ sq_nonneg _) (N - L) L L le_rfl
        have hLN : L + (N - L) = N := by omega
        simpa [add_comm, hLN] using h
      nlinarith
    _ = 4 * ∑ q ∈ Finset.range N, (y q - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-- Reflecting a prefix about an endpoint also costs at most a factor four in modular energy. -/
lemma modular_reflection_difference_energy (y : ℕ → ℝ) (m : ℕ → ℤ) (K M : ℕ)
    (hM : M ≤ K + 1) :
    (∑ q ∈ Finset.range M,
      ((y (K - q) - y q) - ((m (K - q) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2) ≤
      4 * ∑ q ∈ Finset.range (K + 1), (y q - (m q : ℝ) * Real.pi) ^ 2 := by
  let r : ℕ → ℝ := fun q ↦ y q - (m q : ℝ) * Real.pi
  have hqK {q : ℕ} (hq : q ∈ Finset.range M) : q ≤ K := by
    have := Finset.mem_range.mp hq
    omega
  have hpoint (q : ℕ) (hq : q ∈ Finset.range M) :
      ((y (K - q) - y q) - ((m (K - q) : ℝ) - (m q : ℝ)) * Real.pi) ^ 2 ≤
        2 * (r q ^ 2 + r (K - q) ^ 2) := by
    have hid : (y (K - q) - y q) -
        ((m (K - q) : ℝ) - (m q : ℝ)) * Real.pi = r (K - q) - r q := by
      dsimp [r]
      ring
    rw [hid]
    exact first_difference_sq_le _ _
  have hreflect : (∑ q ∈ Finset.range M, r (K - q) ^ 2) ≤
      ∑ q ∈ Finset.range (K + 1), r q ^ 2 := by
    let g : ℕ → ℕ := fun q ↦ K - q
    have hginj : Set.InjOn g (Finset.range M : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      have h1 : q1 ≤ K := hqK hq1
      have h2 : q2 ≤ K := hqK hq2
      dsimp [g] at heq
      omega
    have himage : Finset.image g (Finset.range M) ⊆ Finset.range (K + 1) := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpK : p ≤ K := hqK hp
      apply Finset.mem_range.mpr
      dsimp [g]
      omega
    calc
      (∑ q ∈ Finset.range M, r (K - q) ^ 2) =
          ∑ q ∈ Finset.image g (Finset.range M), r q ^ 2 := by
        rw [Finset.sum_image hginj]
      _ ≤ ∑ q ∈ Finset.range (K + 1), r q ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himage
          (fun q hq hnot ↦ sq_nonneg _)
  calc
    _ ≤ ∑ q ∈ Finset.range M, 2 * (r q ^ 2 + r (K - q) ^ 2) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q hq
    _ = 2 * ((∑ q ∈ Finset.range M, r q ^ 2) +
        ∑ q ∈ Finset.range M, r (K - q) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((∑ q ∈ Finset.range (K + 1), r q ^ 2) +
        ∑ q ∈ Finset.range (K + 1), r q ^ 2) := by
      have h0 : (∑ q ∈ Finset.range M, r q ^ 2) ≤
          ∑ q ∈ Finset.range (K + 1), r q ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hM) (fun q hq hnot ↦ sq_nonneg _)
      nlinarith
    _ = 4 * ∑ q ∈ Finset.range (K + 1),
        (y q - (m q : ℝ) * Real.pi) ^ 2 := by
      dsimp [r]
      ring

/-! ### Upstream module `Research/FourthModularQuadraticStage.lean` -/

noncomputable def fourthFirstDifferencePhase (s t : ℝ) (q : ℕ) : ℝ :=
  s * fourthCoefficientB q + t * (q + 3 : ℝ)

def fourthFirstDifferenceIndex (m : ℕ → ℤ) (q : ℕ) : ℤ := m (q + 1) - m q

noncomputable def fourthFirstDifferenceEnergy (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) : ℝ :=
  ∑ q ∈ Finset.range N,
    (fourthFirstDifferencePhase s t q -
      (fourthFirstDifferenceIndex m q : ℝ) * Real.pi) ^ 2

lemma fourthFirstDifferenceEnergy_le (N : ℕ) (s t : ℝ) (m : ℕ → ℤ) :
    fourthFirstDifferenceEnergy N s t m ≤
      4 * ∑ q ∈ Finset.range (N + 1),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  unfold fourthFirstDifferenceEnergy fourthFirstDifferencePhase fourthFirstDifferenceIndex
  convert fourthPhase_first_difference_energy_sum N s t m using 1 <;> push_cast <;> ring

lemma fourthFirstDifferencePhase_lag (s t : ℝ) (q L : ℕ) :
    fourthFirstDifferencePhase s t (q + L) - fourthFirstDifferencePhase s t q =
      (s * (L : ℝ)) * (q : ℝ) +
        (s * (L : ℝ) * (L + 5 : ℝ) / 2 + t * (L : ℝ)) := by
  unfold fourthFirstDifferencePhase
  rw [fourthCoefficientB_formula, fourthCoefficientB_formula]
  push_cast
  ring

lemma fourthFirstDifferencePhase_reflect (s t : ℝ) {q K : ℕ} (hq : q ≤ K) :
    fourthFirstDifferencePhase s t (K - q) - fourthFirstDifferencePhase s t q =
      (-(s * (K + 5 : ℝ) + 2 * t)) * (q : ℝ) +
        (s * (K : ℝ) * (K + 5 : ℝ) / 2 + t * (K : ℝ)) := by
  unfold fourthFirstDifferencePhase
  rw [fourthCoefficientB_formula, fourthCoefficientB_formula]
  push_cast
  rw [Nat.cast_sub hq]
  ring

set_option maxHeartbeats 5000000 in
/-- The quadratic first-difference phase de-aliases at a half-length lag and under reflection. -/
lemma fourth_modular_quadratic_stage (N : ℕ) (s t : ℝ) (m : ℕ → ℤ)
    (hN : 12 ≤ N) (hs : |s| ≤ Real.pi / 2) (ht : |t| ≤ Real.pi / 2)
    (hsmall : 1000000000000 * (∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N) :
    (N : ℝ) ^ 5 * s ^ 2 ≤
      400000 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 ∧
    (N : ℝ) ^ 3 * t ^ 2 ≤
      1000000 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let E : ℝ := ∑ q ∈ Finset.range (N + 3),
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  let E1 : ℝ := fourthFirstDifferenceEnergy (N + 1) s t m
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q hq ↦ sq_nonneg _
  have hE1 : E1 ≤ 4 * E := by
    dsimp [E1]
    have h := fourthFirstDifferenceEnergy_le (N + 1) s t m
    have hsub : (∑ q ∈ Finset.range (N + 1 + 1),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) ≤ E := by
      dsimp [E]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : N + 1 + 1 ≤ N + 3))
        (fun q hq hnot ↦ sq_nonneg _)
    nlinarith
  have hlinearSmall : 100000 * (∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N := by
    nlinarith
  have hlinear := fourth_modular_linear_stage N s t m (by omega) hs ht hlinearSmall
  have hs3 : (N : ℝ) ^ 3 * s ^ 2 ≤ 5184 * E := hlinear.2.1
  have ht1 : (N : ℝ) * t ^ 2 ≤ 50000 * E := hlinear.2.2
  let L : ℕ := N / 2
  let R : ℕ := N + 1 - L
  let mLag : ℕ → ℤ := fun q ↦
    fourthFirstDifferenceIndex m (q + L) - fourthFirstDifferenceIndex m q
  let bLag : ℝ := s * (L : ℝ) * (L + 5 : ℝ) / 2 + t * (L : ℝ)
  have hL : L ≤ N + 1 := by dsimp [L]; omega
  have hR : R = N + 1 - L := rfl
  have hLagEnergy : (∑ q ∈ Finset.range R,
      (bLag + (s * (L : ℝ)) * (q : ℝ) - (mLag q : ℝ) * Real.pi) ^ 2) ≤
      4 * E1 := by
    have h := modular_lag_difference_energy
      (fourthFirstDifferencePhase s t) (fourthFirstDifferenceIndex m) (N + 1) L hL
    dsimp [R, bLag, mLag]
    rw [show N + 1 - L = N + 1 - L by rfl]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro q hq
      rw [fourthFirstDifferencePhase_lag]
      push_cast
      congr 1
      ring
    · rfl
  have hRlower : (N : ℝ) / 2 ≤ (R : ℝ) := by
    have hc : N ≤ 2 * R := by dsimp [R, L]; omega
    have hcR : (N : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hc
    linarith
  have hLlower : (N : ℝ) / 3 ≤ (L : ℝ) := by
    have hc : N ≤ 3 * L := by dsimp [L]; omega
    have hcR : (N : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hc
    linarith
  have hLagSlopeQuarter : |s * (L : ℝ)| ≤ 1 / 4 := by
    have hLcast : (L : ℝ) ≤ N := by exact_mod_cast (show L ≤ N by dsimp [L]; omega)
    have hsq : (s * (L : ℝ)) ^ 2 ≤ 5184 * E / N := by
      have hmul : (s * (L : ℝ)) ^ 2 * (N : ℝ) ≤ (N : ℝ) ^ 3 * s ^ 2 := by
        have hLsq : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).2 hLcast
        calc
          (s * (L : ℝ)) ^ 2 * (N : ℝ) = ((N : ℝ) * s ^ 2) * (L : ℝ) ^ 2 := by ring
          _ ≤ ((N : ℝ) * s ^ 2) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
          _ = (N : ℝ) ^ 3 * s ^ 2 := by ring
      have hNR : (0 : ℝ) < N := by positivity
      apply (le_div_iff₀ hNR).2
      nlinarith
    have hsmallR : E / (N : ℝ) < 1 / 1000000000000 := by
      have hNR : (0 : ℝ) < N := by positivity
      apply (div_lt_iff₀ hNR).2
      nlinarith
    have hsquareSmall : (s * (L : ℝ)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      calc
        _ ≤ 5184 * E / N := hsq
        _ < 5184 * (1 / 1000000000000 : ℝ) := by
          have hm := mul_lt_mul_of_pos_left hsmallR (by norm_num : (0 : ℝ) < 5184)
          simpa [div_eq_mul_inv, mul_assoc] using hm
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    have habs2 : |s * (L : ℝ)| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      exact hsquareSmall
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp habs2 |>.le
  have hLagSmall : 128 * (4 * E1) < R := by
    nlinarith
  have hLagLocal : (R : ℝ) * |s * (L : ℝ)| < 1 := by
    by_cases hz : s * (L : ℝ) = 0
    · simp [hz]
    · apply linearPhase_small_energy_forces_local R (s * (L : ℝ)) bLag mLag
        (by dsimp [R, L]; omega) (abs_pos.mpr hz) hLagSlopeQuarter
      calc
        128 * (∑ q ∈ Finset.range R,
          (bLag + (s * (L : ℝ)) * (q : ℝ) - (mLag q : ℝ) * Real.pi) ^ 2) ≤
            128 * (4 * E1) := by gcongr
        _ < R := hLagSmall
  have hLagScaled : (R : ℝ) ^ 3 * (s * (L : ℝ)) ^ 2 ≤ 4608 * E := by
    have h := linearPhase_local_slope_energy R (s * (L : ℝ)) bLag mLag
      (by dsimp [R, L]; omega) hLagLocal
    calc
      _ ≤ 288 * (4 * E1) := by
        exact h.trans (mul_le_mul_of_nonneg_left hLagEnergy (by norm_num))
      _ ≤ 4608 * E := by nlinarith
  have hs5 : (N : ℝ) ^ 5 * s ^ 2 ≤ 400000 * E := by
    have hR3 : ((N : ℝ) / 2) ^ 3 ≤ (R : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hRlower 3
    have hL2 : ((N : ℝ) / 3) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLlower 2
    have hbase : ((N : ℝ) / 2) ^ 3 * ((N : ℝ) / 3) ^ 2 * s ^ 2 ≤
        (R : ℝ) ^ 3 * (s * (L : ℝ)) ^ 2 := by
      have hs0 : 0 ≤ s ^ 2 := sq_nonneg _
      calc
        _ ≤ (R : ℝ) ^ 3 * ((N : ℝ) / 3) ^ 2 * s ^ 2 := by gcongr
        _ ≤ (R : ℝ) ^ 3 * (L : ℝ) ^ 2 * s ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith
  let aRef : ℝ := -(s * (N + 5 : ℝ) + 2 * t)
  let bRef : ℝ := s * (N : ℝ) * (N + 5 : ℝ) / 2 + t * (N : ℝ)
  let mRef : ℕ → ℤ := fun q ↦
    fourthFirstDifferenceIndex m (N - q) - fourthFirstDifferenceIndex m q
  have hRefEnergy : (∑ q ∈ Finset.range (N + 1),
      (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) ≤ 4 * E1 := by
    have h := modular_reflection_difference_energy
      (fourthFirstDifferencePhase s t) (fourthFirstDifferenceIndex m)
      N (N + 1) le_rfl
    dsimp [aRef, bRef, mRef]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro q hq
      have hqN : q ≤ N := by have := Finset.mem_range.mp hq; omega
      rw [fourthFirstDifferencePhase_reflect s t hqN]
      push_cast
      congr 1
      ring
    · rfl
  have hRefQuarter : |aRef| ≤ 1 / 4 := by
    have hNR12 : (12 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (N + 5 : ℝ) ≤ 2 * N := by nlinarith
    have hsTerm : (s * (N + 5 : ℝ)) ^ 2 ≤ 20736 * E / N := by
      have hcoefSq : (N + 5 : ℝ) ^ 2 ≤ (2 * N : ℝ) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).2 hNp
      have hNR : (0 : ℝ) < N := by positivity
      apply (le_div_iff₀ hNR).2
      have hm := mul_le_mul_of_nonneg_left hcoefSq (sq_nonneg s)
      nlinarith
    have htSq : (2 * t) ^ 2 ≤ 200000 * E / N := by
      have hNR : (0 : ℝ) < N := by positivity
      apply (le_div_iff₀ hNR).2
      nlinarith
    have haSq : aRef ^ 2 ≤ 441472 * E / N := by
      have hc := first_difference_sq_le (s * (N + 5 : ℝ)) (-2 * t)
      have hc' : aRef ^ 2 ≤
          2 * ((s * (N + 5 : ℝ)) ^ 2 + (2 * t) ^ 2) := by
        dsimp [aRef]
        nlinarith
      calc
        _ ≤ 2 * ((s * (N + 5 : ℝ)) ^ 2 + (2 * t) ^ 2) := hc'
        _ ≤ 2 * (20736 * E / N + 200000 * E / N) := by gcongr
        _ = 441472 * E / N := by ring
    have hsmallR : E / (N : ℝ) < 1 / 1000000000000 := by
      have hNR : (0 : ℝ) < N := by positivity
      apply (div_lt_iff₀ hNR).2
      nlinarith
    have haSmall : aRef ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      calc
        _ ≤ 441472 * E / N := haSq
        _ < 441472 * (1 / 1000000000000 : ℝ) := by
          have hm := mul_lt_mul_of_pos_left hsmallR (by norm_num : (0 : ℝ) < 441472)
          simpa [div_eq_mul_inv, mul_assoc] using hm
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    have habs2 : |aRef| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      exact haSmall
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp habs2 |>.le
  have hRefSmall : 128 * (4 * E1) < (N + 1 : ℕ) := by
    push_cast
    nlinarith
  have hRefLocal : ((N + 1 : ℕ) : ℝ) * |aRef| < 1 := by
    by_cases hz : aRef = 0
    · simp [hz]
    · apply linearPhase_small_energy_forces_local (N + 1) aRef bRef mRef
        (by omega) (abs_pos.mpr hz) hRefQuarter
      calc
        128 * (∑ q ∈ Finset.range (N + 1),
          (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) ≤
            128 * (4 * E1) := by gcongr
        _ < (N + 1 : ℕ) := hRefSmall
  have hRefScaled : (N : ℝ) ^ 3 * aRef ^ 2 ≤ 4608 * E := by
    have h := linearPhase_local_slope_energy (N + 1) aRef bRef mRef
      (by omega) hRefLocal
    have hNpow : (N : ℝ) ^ 3 ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
      gcongr
      push_cast
      omega
    calc
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 3 * aRef ^ 2 :=
        mul_le_mul_of_nonneg_right hNpow (sq_nonneg _)
      _ ≤ 288 * (∑ q ∈ Finset.range (N + 1),
          (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) := h
      _ ≤ 288 * (4 * E1) := by gcongr
      _ ≤ 4608 * E := by nlinarith
  have ht3 : (N : ℝ) ^ 3 * t ^ 2 ≤ 1000000 * E := by
    have hid : 2 * t = -aRef - s * (N + 5 : ℝ) := by dsimp [aRef]; ring
    have hNR12 : (12 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (N + 5 : ℝ) ≤ 2 * N := by nlinarith
    have hcoefSq : (N + 5 : ℝ) ^ 2 ≤ (2 * N : ℝ) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 hNp
    have hsterm : (N : ℝ) ^ 3 * (s * (N + 5 : ℝ)) ^ 2 ≤
        4 * ((N : ℝ) ^ 5 * s ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hcoefSq
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3) (sq_nonneg s))
      nlinarith
    have htwo : (2 * t) ^ 2 ≤
        2 * ((-aRef) ^ 2 + (s * (N + 5 : ℝ)) ^ 2) := by
      rw [hid]
      convert first_difference_sq_le (s * (N + 5 : ℝ)) (-aRef) using 1 <;> ring
    have hscaledTwo : (N : ℝ) ^ 3 * (2 * t) ^ 2 ≤
        2 * ((N : ℝ) ^ 3 * aRef ^ 2 +
          (N : ℝ) ^ 3 * (s * (N + 5 : ℝ)) ^ 2) := by
      calc
        _ ≤ (N : ℝ) ^ 3 *
            (2 * ((-aRef) ^ 2 + (s * (N + 5 : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
        _ = _ := by ring
    nlinarith [hscaledTwo, hs5]
  exact ⟨hs5, ht3⟩

/-! ### Upstream module `Research/FourthModularCubicStage.lean` -/

/-- A fixed lag of the old cubic fourth phase. -/
noncomputable def fourthOldLagPhase (s t : ℝ) (L q : ℕ) : ℝ :=
  fourthOldPolynomialPhase (q + L) s t - fourthOldPolynomialPhase q s t

/-- Integer representatives induced by a fixed lag. -/
def fourthOldLagIndex (m : ℕ → ℤ) (L q : ℕ) : ℤ := m (q + L) - m q

/-- Two fixed lags turn the old cubic phase into an explicit linear phase. -/
lemma fourthOldLagPhase_nested_lag (s t : ℝ) (q L M : ℕ) :
    fourthOldLagPhase s t L (q + M) - fourthOldLagPhase s t L q =
      (s * (L : ℝ) * (M : ℝ)) * (q : ℝ) +
        (s * (L : ℝ) * (M : ℝ) * (L + M + 4 : ℝ) / 2 +
          t * (L : ℝ) * (M : ℝ)) := by
  unfold fourthOldLagPhase fourthOldPolynomialPhase
  simp_rw [fourthCoefficientA_formula, fourthCoefficientB_formula]
  push_cast
  ring

/-- Reflecting a lagged cubic phase gives a line whose slope detects
`L * (s(K+L+4)+2t)`. -/
lemma fourthOldLagPhase_reflect (s t : ℝ) (L : ℕ) {q K : ℕ} (hq : q ≤ K) :
    fourthOldLagPhase s t L (K - q) - fourthOldLagPhase s t L q =
      (-(L : ℝ) * (s * (K + L + 4 : ℝ) + 2 * t)) * (q : ℝ) +
        ((L : ℝ) * (K : ℝ) * (s * (K + L + 4 : ℝ) + 2 * t) / 2) := by
  unfold fourthOldLagPhase fourthOldPolynomialPhase
  simp_rw [fourthCoefficientA_formula, fourthCoefficientB_formula]
  push_cast
  rw [Nat.cast_sub hq]
  ring

set_option maxHeartbeats 8000000 in
/-- Tiny old-phase modular energy forces both cubic coefficients to their natural covariance
scales. This is the final de-aliasing stage. -/
lemma fourth_modular_cubic_stage (N : ℕ) (s t : ℝ) (m : ℕ → ℤ)
    (hN : 20 ≤ N) (hs : |s| ≤ Real.pi / 2) (ht : |t| ≤ Real.pi / 2)
    (hsmall : 100000000000000000000 * (∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N) :
    (N : ℝ) ^ 7 * s ^ 2 ≤
      30000000 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 ∧
    (N : ℝ) ^ 5 * t ^ 2 ≤
      100000000 * ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
  let E : ℝ := ∑ q ∈ Finset.range (N + 3),
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q hq ↦ sq_nonneg _
  have hsmallR : E / (N : ℝ) < 1 / 100000000000000000000 := by
    have hNR : (0 : ℝ) < N := by positivity
    apply (div_lt_iff₀ hNR).2
    nlinarith
  have hquadSmall : 1000000000000 * (∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N := by
    nlinarith
  have hquad := fourth_modular_quadratic_stage N s t m (by omega) hs ht hquadSmall
  have hs5 : (N : ℝ) ^ 5 * s ^ 2 ≤ 400000 * E := hquad.1
  have ht3 : (N : ℝ) ^ 3 * t ^ 2 ≤ 1000000 * E := hquad.2

  let L : ℕ := N / 4
  let D : ℕ := N + 3 - L
  let R : ℕ := D - L
  let K : ℕ := N + 2 - L
  let mLag : ℕ → ℤ := fun q ↦ fourthOldLagIndex m L q
  let mNested : ℕ → ℤ := fun q ↦ mLag (q + L) - mLag q
  have hLN : L ≤ N := by dsimp [L]; omega
  have hLT : L ≤ N + 3 := by omega
  have hLD : L ≤ D := by dsimp [D, L]; omega
  have hKD : K + 1 = D := by dsimp [K, D, L]; omega
  have hLlower : (N : ℝ) / 5 ≤ (L : ℝ) := by
    have hc : N ≤ 5 * L := by dsimp [L]; omega
    have hcR : (N : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hc
    linarith
  have hLupper : (L : ℝ) ≤ N := by exact_mod_cast hLN
  have hDlower : (N : ℝ) / 2 ≤ (D : ℝ) := by
    have hc : N ≤ 2 * D := by dsimp [D, L]; omega
    have hcR : (N : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hc
    linarith
  have hRlower : (N : ℝ) / 2 ≤ (R : ℝ) := by
    have hc : N ≤ 2 * R := by dsimp [R, D, L]; omega
    have hcR : (N : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hc
    linarith
  have hDtwo : 2 ≤ D := by dsimp [D, L]; omega
  have hRtwo : 2 ≤ R := by dsimp [R, D, L]; omega

  have hLagEnergy : (∑ q ∈ Finset.range D,
      (fourthOldLagPhase s t L q - (mLag q : ℝ) * Real.pi) ^ 2) ≤ 4 * E := by
    have h := modular_lag_difference_energy
      (fun q ↦ fourthOldPolynomialPhase q s t) m (N + 3) L hLT
    dsimp [D, mLag, fourthOldLagIndex, fourthOldLagPhase]
    convert h using 1
    apply Finset.sum_congr rfl
    intro q hq
    push_cast
    rfl

  let aNested : ℝ := s * (L : ℝ) * (L : ℝ)
  let bNested : ℝ :=
    s * (L : ℝ) * (L : ℝ) * (L + L + 4 : ℝ) / 2 +
      t * (L : ℝ) * (L : ℝ)
  have hNestedEnergy : (∑ q ∈ Finset.range R,
      (bNested + aNested * (q : ℝ) - (mNested q : ℝ) * Real.pi) ^ 2) ≤
      16 * E := by
    have h := modular_lag_difference_energy
      (fourthOldLagPhase s t L) mLag D L hLD
    have hform : (∑ q ∈ Finset.range R,
        (bNested + aNested * (q : ℝ) - (mNested q : ℝ) * Real.pi) ^ 2) ≤
        4 * ∑ q ∈ Finset.range D,
          (fourthOldLagPhase s t L q - (mLag q : ℝ) * Real.pi) ^ 2 := by
      dsimp [R, aNested, bNested, mNested]
      convert h using 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [fourthOldLagPhase_nested_lag]
      push_cast
      congr 1
      ring
    exact hform.trans (by nlinarith)

  have hNestedQuarter : |aNested| ≤ 1 / 4 := by
    have hL4 : (L : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hLupper 4
    have haMul : aNested ^ 2 * (N : ℝ) ≤ (N : ℝ) ^ 5 * s ^ 2 := by
      calc
        aNested ^ 2 * (N : ℝ) = ((N : ℝ) * s ^ 2) * (L : ℝ) ^ 4 := by
          dsimp [aNested]
          ring
        _ ≤ ((N : ℝ) * s ^ 2) * (N : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hL4 (by positivity)
        _ = (N : ℝ) ^ 5 * s ^ 2 := by ring
    have hNR : (0 : ℝ) < N := by positivity
    have haSq : aNested ^ 2 ≤ 400000 * E / N := by
      apply (le_div_iff₀ hNR).2
      nlinarith
    have haSmall : aNested ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      calc
        _ ≤ 400000 * E / N := haSq
        _ < 400000 * (1 / 100000000000000000000 : ℝ) := by
          have hm := mul_lt_mul_of_pos_left hsmallR
            (by norm_num : (0 : ℝ) < 400000)
          simpa [div_eq_mul_inv, mul_assoc] using hm
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    have habs : |aNested| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      exact haSmall
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp habs |>.le
  have hNestedSmall : 128 * (∑ q ∈ Finset.range R,
      (bNested + aNested * (q : ℝ) - (mNested q : ℝ) * Real.pi) ^ 2) < R := by
    have hNR : (0 : ℝ) < N := by positivity
    have hC : (2048 : ℝ) < 100000000000000000000 := by norm_num
    have hEN : 2048 * E < (N : ℝ) := by nlinarith
    nlinarith
  have hNestedLocal : (R : ℝ) * |aNested| < 1 := by
    by_cases hz : aNested = 0
    · simp [hz]
    · apply linearPhase_small_energy_forces_local R aNested bNested mNested
        (by omega) (abs_pos.mpr hz) hNestedQuarter hNestedSmall
  have hNestedScaled : (R : ℝ) ^ 3 * aNested ^ 2 ≤ 4608 * E := by
    have h := linearPhase_local_slope_energy R aNested bNested mNested hRtwo hNestedLocal
    exact h.trans (by nlinarith [hNestedEnergy])
  have hs7 : (N : ℝ) ^ 7 * s ^ 2 ≤ 30000000 * E := by
    have hR3 : ((N : ℝ) / 2) ^ 3 ≤ (R : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hRlower 3
    have hL4 : ((N : ℝ) / 5) ^ 4 ≤ (L : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hLlower 4
    have hbase : ((N : ℝ) / 2) ^ 3 * ((N : ℝ) / 5) ^ 4 * s ^ 2 ≤
        (R : ℝ) ^ 3 * aNested ^ 2 := by
      calc
        _ ≤ (R : ℝ) ^ 3 * ((N : ℝ) / 5) ^ 4 * s ^ 2 := by gcongr
        _ ≤ (R : ℝ) ^ 3 * (L : ℝ) ^ 4 * s ^ 2 := by gcongr
        _ = _ := by dsimp [aNested]; ring
    have hbase' : (N : ℝ) ^ 7 * s ^ 2 / 5000 ≤
        (R : ℝ) ^ 3 * aNested ^ 2 := by
      convert hbase using 1 <;> ring
    nlinarith

  let combo : ℝ := s * (N + 6 : ℝ) + 2 * t
  let aRef : ℝ := -(L : ℝ) * combo
  let bRef : ℝ := (L : ℝ) * (K : ℝ) * combo / 2
  let mRef : ℕ → ℤ := fun q ↦ mLag (K - q) - mLag q
  have hRefEnergy : (∑ q ∈ Finset.range D,
      (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) ≤ 16 * E := by
    have h := modular_reflection_difference_energy
      (fourthOldLagPhase s t L) mLag K D (by omega)
    have hform : (∑ q ∈ Finset.range D,
        (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) ≤
        4 * ∑ q ∈ Finset.range (K + 1),
          (fourthOldLagPhase s t L q - (mLag q : ℝ) * Real.pi) ^ 2 := by
      dsimp [aRef, bRef, combo, mRef]
      convert h using 1
      · apply Finset.sum_congr rfl
        intro q hq
        have hqK : q ≤ K := by
          have hqD := Finset.mem_range.mp hq
          omega
        rw [fourthOldLagPhase_reflect s t L hqK]
        push_cast
        congr 1
        have hsum : K + L + 4 = N + 6 := by dsimp [K, L]; omega
        have hsumR : (K : ℝ) + (L : ℝ) + 4 = (N : ℝ) + 6 := by
          exact_mod_cast hsum
        rw [hsumR]
        ring
    exact hform.trans (by rw [hKD]; nlinarith [hLagEnergy])

  have hNp : (N + 6 : ℝ) ≤ 2 * N := by
    have hNR20 : (20 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hRefQuarter : |aRef| ≤ 1 / 4 := by
    have hNpSq : (N + 6 : ℝ) ^ 2 ≤ (2 * N : ℝ) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 hNp
    have hsTermMul : ((L : ℝ) * s * (N + 6 : ℝ)) ^ 2 * (N : ℝ) ≤
        4 * ((N : ℝ) ^ 5 * s ^ 2) := by
      have hL2 : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLupper 2
      calc
        _ = ((N : ℝ) * s ^ 2) * (L : ℝ) ^ 2 * (N + 6 : ℝ) ^ 2 := by ring
        _ ≤ ((N : ℝ) * s ^ 2) * (N : ℝ) ^ 2 * (N + 6 : ℝ) ^ 2 := by
          gcongr
        _ ≤ ((N : ℝ) * s ^ 2) * (N : ℝ) ^ 2 * (2 * N : ℝ) ^ 2 := by
          gcongr
        _ = 4 * ((N : ℝ) ^ 5 * s ^ 2) := by ring
    have htTermMul : ((L : ℝ) * (2 * t)) ^ 2 * (N : ℝ) ≤
        4 * ((N : ℝ) ^ 3 * t ^ 2) := by
      have hL2 : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hLupper 2
      calc
        _ = 4 * ((N : ℝ) * t ^ 2) * (L : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((N : ℝ) * t ^ 2) * (N : ℝ) ^ 2 := by gcongr
        _ = 4 * ((N : ℝ) ^ 3 * t ^ 2) := by ring
    have hNR : (0 : ℝ) < N := by positivity
    have hsTermSq : ((L : ℝ) * s * (N + 6 : ℝ)) ^ 2 ≤ 1600000 * E / N := by
      apply (le_div_iff₀ hNR).2
      nlinarith
    have htTermSq : ((L : ℝ) * (2 * t)) ^ 2 ≤ 4000000 * E / N := by
      apply (le_div_iff₀ hNR).2
      nlinarith
    have haSq : aRef ^ 2 ≤ 11200000 * E / N := by
      have hc := first_difference_sq_le
        ((L : ℝ) * s * (N + 6 : ℝ)) (-((L : ℝ) * (2 * t)))
      have hc' : aRef ^ 2 ≤ 2 *
          (((L : ℝ) * s * (N + 6 : ℝ)) ^ 2 +
            ((L : ℝ) * (2 * t)) ^ 2) := by
        dsimp [aRef, combo]
        nlinarith
      calc
        _ ≤ 2 * (((L : ℝ) * s * (N + 6 : ℝ)) ^ 2 +
            ((L : ℝ) * (2 * t)) ^ 2) := hc'
        _ ≤ 2 * (1600000 * E / N + 4000000 * E / N) := by gcongr
        _ = 11200000 * E / N := by ring
    have haSmall : aRef ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      calc
        _ ≤ 11200000 * E / N := haSq
        _ < 11200000 * (1 / 100000000000000000000 : ℝ) := by
          have hm := mul_lt_mul_of_pos_left hsmallR
            (by norm_num : (0 : ℝ) < 11200000)
          simpa [div_eq_mul_inv, mul_assoc] using hm
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    have habs : |aRef| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      exact haSmall
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp habs |>.le
  have hRefSmall : 128 * (∑ q ∈ Finset.range D,
      (bRef + aRef * (q : ℝ) - (mRef q : ℝ) * Real.pi) ^ 2) < D := by
    have hEN : 2048 * E < (N : ℝ) := by nlinarith
    nlinarith
  have hRefLocal : (D : ℝ) * |aRef| < 1 := by
    by_cases hz : aRef = 0
    · simp [hz]
    · apply linearPhase_small_energy_forces_local D aRef bRef mRef
        (by omega) (abs_pos.mpr hz) hRefQuarter hRefSmall
  have hRefScaled : (D : ℝ) ^ 3 * aRef ^ 2 ≤ 4608 * E := by
    have h := linearPhase_local_slope_energy D aRef bRef mRef hDtwo hRefLocal
    exact h.trans (by nlinarith [hRefEnergy])
  have hcombo5 : (N : ℝ) ^ 5 * combo ^ 2 ≤ 1000000 * E := by
    have hD3 : ((N : ℝ) / 2) ^ 3 ≤ (D : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hDlower 3
    have hL2 : ((N : ℝ) / 5) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLlower 2
    have hbase : ((N : ℝ) / 2) ^ 3 * ((N : ℝ) / 5) ^ 2 * combo ^ 2 ≤
        (D : ℝ) ^ 3 * aRef ^ 2 := by
      calc
        _ ≤ (D : ℝ) ^ 3 * ((N : ℝ) / 5) ^ 2 * combo ^ 2 := by gcongr
        _ ≤ (D : ℝ) ^ 3 * (L : ℝ) ^ 2 * combo ^ 2 := by gcongr
        _ = _ := by dsimp [aRef]; ring
    have hbase' : (N : ℝ) ^ 5 * combo ^ 2 / 200 ≤
        (D : ℝ) ^ 3 * aRef ^ 2 := by
      convert hbase using 1 <;> ring
    nlinarith
  have ht5 : (N : ℝ) ^ 5 * t ^ 2 ≤ 100000000 * E := by
    have hNpSq : (N + 6 : ℝ) ^ 2 ≤ (2 * N : ℝ) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 hNp
    have hsTerm : (N : ℝ) ^ 5 * (s * (N + 6 : ℝ)) ^ 2 ≤
        4 * ((N : ℝ) ^ 7 * s ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hNpSq
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 5) (sq_nonneg s))
      nlinarith
    have htwo : (2 * t) ^ 2 ≤ 2 * (combo ^ 2 + (s * (N + 6 : ℝ)) ^ 2) := by
      have hc := first_difference_sq_le (s * (N + 6 : ℝ)) combo
      have hid : 2 * t = combo - s * (N + 6 : ℝ) := by dsimp [combo]; ring
      rw [hid]
      simpa [add_comm] using hc
    have hscaledTwo : (N : ℝ) ^ 5 * (2 * t) ^ 2 ≤
        2 * ((N : ℝ) ^ 5 * combo ^ 2 +
          (N : ℝ) ^ 5 * (s * (N + 6 : ℝ)) ^ 2) := by
      calc
        _ ≤ (N : ℝ) ^ 5 *
            (2 * (combo ^ 2 + (s * (N + 6 : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
        _ = _ := by ring
    nlinarith
  exact ⟨hs7, ht5⟩

/-! ### Upstream module `Research/FourthGlobalModularCoercivity.lean` -/

/-- At index `N+2`, the largest cubic Pascal coefficient is at most `2N³`. -/
lemma fourthCoefficientA_terminal_le (N : ℕ) (hN : 20 ≤ N) :
    fourthCoefficientA (N + 2) ≤ 2 * (N : ℝ) ^ 3 := by
  rw [fourthCoefficientA_formula]
  push_cast
  have h3 : (N + 3 : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 3 ≤ 2 * N by omega)
  have h4 : (N + 4 : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 4 ≤ 2 * N by omega)
  have h5 : (N + 5 : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 5 ≤ 2 * N by omega)
  calc
    _ = (N + 3 : ℝ) * (N + 4 : ℝ) * (N + 5 : ℝ) / 6 := by ring
    _ ≤
        (2 * N : ℝ) * (2 * N : ℝ) * (2 * N : ℝ) / 6 := by gcongr
    _ ≤ 2 * (N : ℝ) ^ 3 := by
      have hN3 : 0 ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith

/-- At index `N+2`, the largest quadratic Pascal coefficient is at most `2N²`. -/
lemma fourthCoefficientB_terminal_le (N : ℕ) (hN : 20 ≤ N) :
    fourthCoefficientB (N + 2) ≤ 2 * (N : ℝ) ^ 2 := by
  rw [fourthCoefficientB_formula]
  push_cast
  have h4 : (N + 4 : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 4 ≤ 2 * N by omega)
  have h5 : (N + 5 : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 5 ≤ 2 * N by omega)
  calc
    _ = (N + 4 : ℝ) * (N + 5 : ℝ) / 2 := by ring
    _ ≤
        (2 * N : ℝ) * (2 * N : ℝ) / 2 := by gcongr
    _ = 2 * (N : ℝ) ^ 2 := by ring

lemma fourthVarianceA_scaled_upper (N : ℕ) (hN : 20 ≤ N) :
    fourthVarianceA (N + 2) ≤ 8 * (N : ℝ) ^ 7 := by
  have hterm := fourthCoefficientA_terminal_le N hN
  have hcount : (N + 3 : ℝ) ≤ 2 * N := by
    exact_mod_cast (show N + 3 ≤ 2 * N by omega)
  have hterm0 : 0 ≤ fourthCoefficientA (N + 2) := by
    unfold fourthCoefficientA
    positivity
  have htermSq : fourthCoefficientA (N + 2) ^ 2 ≤
      (2 * (N : ℝ) ^ 3) ^ 2 := (sq_le_sq₀ hterm0 (by positivity)).2 hterm
  unfold fourthVarianceA
  calc
    (∑ l ∈ Finset.range (N + 2 + 1), (Nat.choose (l + 3) 3 : ℝ) ^ 2) ≤
        ∑ _l ∈ Finset.range (N + 2 + 1),
          (fourthCoefficientA (N + 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro l hl
      have hlN : l ≤ N + 2 := by have := Finset.mem_range.mp hl; omega
      have hm := fourthCoefficientA_mono hlN
      have hl0 : 0 ≤ fourthCoefficientA l := by unfold fourthCoefficientA; positivity
      have ht0 : 0 ≤ fourthCoefficientA (N + 2) := by
        unfold fourthCoefficientA
        positivity
      exact (sq_le_sq₀ hl0 ht0).2 hm
    _ = (N + 3 : ℝ) * (fourthCoefficientA (N + 2)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 * N : ℝ) * (fourthCoefficientA (N + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ ≤ (2 * N : ℝ) * (2 * (N : ℝ) ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left htermSq (by positivity)
    _ = 8 * (N : ℝ) ^ 7 := by ring

lemma fourthIncrementVarianceB_scaled_upper (N : ℕ) (hN : 20 ≤ N) :
    fourthIncrementVarianceB (N + 2) ≤ 9 * (N : ℝ) ^ 5 := by
  have hterm := fourthCoefficientB_terminal_le N hN
  have hcount : (N + 3 : ℝ) ≤ 2 * N := by
    exact_mod_cast (show N + 3 ≤ 2 * N by omega)
  have hterm0 : 0 ≤ fourthCoefficientB (N + 2) := by
    unfold fourthCoefficientB
    positivity
  have htermSq : fourthCoefficientB (N + 2) ^ 2 ≤
      (2 * (N : ℝ) ^ 2) ^ 2 := (sq_le_sq₀ hterm0 (by positivity)).2 hterm
  have hsum : (∑ l ∈ Finset.range (N + 2 + 1),
      (Nat.choose (l + 3) 2 : ℝ) ^ 2) ≤ 8 * (N : ℝ) ^ 5 := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (N + 2 + 1),
          (fourthCoefficientB (N + 2)) ^ 2 := by
        apply Finset.sum_le_sum
        intro l hl
        have hlN : l ≤ N + 2 := by have := Finset.mem_range.mp hl; omega
        have hm := fourthCoefficientB_mono hlN
        have hl0 : 0 ≤ fourthCoefficientB l := by unfold fourthCoefficientB; positivity
        have ht0 : 0 ≤ fourthCoefficientB (N + 2) := by
          unfold fourthCoefficientB
          positivity
        exact (sq_le_sq₀ hl0 ht0).2 hm
      _ = (N + 3 : ℝ) * (fourthCoefficientB (N + 2)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ (2 * N : ℝ) * (fourthCoefficientB (N + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ ≤ (2 * N : ℝ) * (2 * (N : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left htermSq (by positivity)
      _ = 8 * (N : ℝ) ^ 5 := by ring
  unfold fourthIncrementVarianceB
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ 5 := by
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hNR 5]
  nlinarith

/-- The full phase covariance quadratic form is bounded above by the natural anisotropic scales. -/
lemma fourthOriginalPhase_sq_sum_scaled_upper (N : ℕ) (hN : 20 ≤ N) (s t : ℝ) :
    (∑ i : Option (Fin (N + 2 + 1)), fourthOriginalPhase (N + 2) s t i ^ 2) ≤
      16 * (N : ℝ) ^ 7 * s ^ 2 + 18 * (N : ℝ) ^ 5 * t ^ 2 := by
  have hA := fourthVarianceA_scaled_upper N hN
  have hB := fourthIncrementVarianceB_scaled_upper N hN
  rw [fourthOriginalPhase_sq_sum]
  have hquad : fourthVarianceA (N + 2) * s ^ 2 +
      2 * fourthIncrementCovarianceC (N + 2) * s * t +
      fourthIncrementVarianceB (N + 2) * t ^ 2 ≤
      2 * fourthVarianceA (N + 2) * s ^ 2 +
        2 * fourthIncrementVarianceB (N + 2) * t ^ 2 := by
    unfold fourthVarianceA fourthIncrementVarianceB fourthIncrementCovarianceC
    have hpoint (q : ℕ) :
        (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2 ≤
          2 * ((s * fourthCoefficientA q) ^ 2 +
            (t * fourthCoefficientB q) ^ 2) := by
      nlinarith [first_difference_sq_le (-s * fourthCoefficientA q)
        (t * fourthCoefficientB q)]
    have hsum : (∑ q ∈ Finset.range (N + 2 + 1),
        (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2) ≤
        ∑ q ∈ Finset.range (N + 2 + 1),
          2 * ((s * fourthCoefficientA q) ^ 2 +
            (t * fourthCoefficientB q) ^ 2) :=
      Finset.sum_le_sum fun q hq ↦ hpoint q
    have hleft : (∑ q ∈ Finset.range (N + 2 + 1),
        (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2) =
        s ^ 2 * (∑ q ∈ Finset.range (N + 2 + 1), fourthCoefficientA q ^ 2) +
          2 * s * t * (∑ q ∈ Finset.range (N + 2 + 1),
            fourthCoefficientA q * fourthCoefficientB q) +
          t ^ 2 * (∑ q ∈ Finset.range (N + 2 + 1), fourthCoefficientB q ^ 2) := by
      simp_rw [show ∀ q : ℕ,
        (s * fourthCoefficientA q + t * fourthCoefficientB q) ^ 2 =
          s ^ 2 * fourthCoefficientA q ^ 2 +
            2 * s * t * (fourthCoefficientA q * fourthCoefficientB q) +
            t ^ 2 * fourthCoefficientB q ^ 2 by intro q; ring]
      simp only [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
    have hright : (∑ q ∈ Finset.range (N + 2 + 1),
        2 * ((s * fourthCoefficientA q) ^ 2 +
          (t * fourthCoefficientB q) ^ 2)) =
        2 * s ^ 2 * (∑ q ∈ Finset.range (N + 2 + 1), fourthCoefficientA q ^ 2) +
          2 * t ^ 2 * (∑ q ∈ Finset.range (N + 2 + 1),
            fourthCoefficientB q ^ 2) := by
      simp_rw [show ∀ q : ℕ,
        2 * ((s * fourthCoefficientA q) ^ 2 +
          (t * fourthCoefficientB q) ^ 2) =
          2 * s ^ 2 * fourthCoefficientA q ^ 2 +
            2 * t ^ 2 * fourthCoefficientB q ^ 2 by intro q; ring]
      rw [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
    rw [hleft, hright] at hsum
    simp only [fourthCoefficientA, fourthCoefficientB] at hsum
    nlinarith [sq_nonneg t]
  calc
    _ ≤ 2 * fourthVarianceA (N + 2) * s ^ 2 +
        2 * fourthIncrementVarianceB (N + 2) * t ^ 2 := hquad
    _ ≤ 2 * (8 * (N : ℝ) ^ 7) * s ^ 2 +
        2 * (9 * (N : ℝ) ^ 5) * t ^ 2 := by gcongr
    _ = _ := by ring

/-- Either the modular energy is a fixed linear fraction of the length, or it controls the full
covariance quadratic form. -/
lemma fourth_old_modular_energy_dichotomy (N : ℕ) (s t : ℝ) (m : ℕ → ℤ)
    (hN : 20 ≤ N) (hs : |s| ≤ Real.pi / 2) (ht : |t| ≤ Real.pi / 2) :
    let E := ∑ q ∈ Finset.range (N + 3),
      (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
    (N : ℝ) / 100000000000000000000 ≤ E ∨
      (∑ i : Option (Fin (N + 2 + 1)),
        fourthOriginalPhase (N + 2) s t i ^ 2) ≤ 3000000000 * E := by
  dsimp only
  let E : ℝ := ∑ q ∈ Finset.range (N + 3),
    (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2
  by_cases hlarge : (N : ℝ) ≤ 100000000000000000000 * E
  · left
    nlinarith
  · right
    have hsmall : 100000000000000000000 *
        (∑ q ∈ Finset.range (N + 3),
          (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) < N := by
      dsimp [E] at hlarge
      exact lt_of_not_ge hlarge
    have hcubic := fourth_modular_cubic_stage N s t m hN hs ht hsmall
    have hscale := fourthOriginalPhase_sq_sum_scaled_upper N hN s t
    have hE0 : 0 ≤ ∑ q ∈ Finset.range (N + 3),
        (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 :=
      Finset.sum_nonneg fun q hq ↦ sq_nonneg _
    calc
      _ ≤ 16 * (N : ℝ) ^ 7 * s ^ 2 + 18 * (N : ℝ) ^ 5 * t ^ 2 := hscale
      _ ≤ 16 * (30000000 * ∑ q ∈ Finset.range (N + 3),
            (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) +
          18 * (100000000 * ∑ q ∈ Finset.range (N + 3),
            (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2) := by
        have hx := mul_le_mul_of_nonneg_left hcubic.1 (by norm_num : (0 : ℝ) ≤ 16)
        have hy := mul_le_mul_of_nonneg_left hcubic.2 (by norm_num : (0 : ℝ) ≤ 18)
        nlinarith
      _ ≤ 3000000000 * ∑ q ∈ Finset.range (N + 3),
          (fourthOldPolynomialPhase q s t - (m q : ℝ) * Real.pi) ^ 2 := by
        nlinarith

/-! ### Upstream module `Research/FourthGlobalCharacteristicDecay.lean` -/

/-- Every real phase has an integer multiple of `π` within the centered half-period. -/
lemma exists_centered_pi_representative (x : ℝ) :
    ∃ m : ℤ, |x - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
  let y : ℝ := x / Real.pi + 1 / 2
  let m : ℤ := ⌊y⌋
  refine ⟨m, ?_⟩
  have hlo : (m : ℝ) ≤ y := by
    dsimp [m]
    exact Int.floor_le y
  have hhi : y < (m : ℝ) + 1 := by
    dsimp [m]
    exact Int.lt_floor_add_one y
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hloMul := mul_le_mul_of_nonneg_right hlo hpi0
  have hhiMul := mul_le_mul_of_nonneg_right hhi.le hpi0
  have hcancel : x / Real.pi * Real.pi = x := div_mul_cancel₀ x Real.pi_ne_zero
  rw [abs_le]
  constructor <;> dsimp [y] at hloMul hhiMul <;> nlinarith

noncomputable def centeredPiRepresentative (x : ℝ) : ℤ :=
  Classical.choose (exists_centered_pi_representative x)

lemma centeredPiRepresentative_spec (x : ℝ) :
    |x - (centeredPiRepresentative x : ℝ) * Real.pi| ≤ Real.pi / 2 :=
  Classical.choose_spec (exists_centered_pi_representative x)

/-- On the entire fundamental dual cell, the characteristic product has a uniform two-branch
majorant: either macroscopic exponential decay in `N`, or Gaussian decay in the exact covariance
quadratic form. -/
lemma fourthOriginalCharacteristicProduct_global_decay
    (N : ℕ) (hN : 20 ≤ N) (s t : ℝ)
    (hs : |s| ≤ Real.pi / 2) (ht : |t| ≤ Real.pi / 2) :
    |fourthOriginalCharacteristicProduct (N + 2) s t| ≤
      Real.exp (-(2 / Real.pi ^ 2) *
        min ((N : ℝ) / 100000000000000000000)
          ((∑ i : Option (Fin (N + 2 + 1)),
            fourthOriginalPhase (N + 2) s t i ^ 2) / 3000000000)) := by
  let mOld : ℕ → ℤ := fun q ↦ centeredPiRepresentative (fourthOldPolynomialPhase q s t)
  let mAll : Option (Fin (N + 2 + 1)) → ℤ
    | none => 0
    | some q => mOld q
  let E : ℝ := ∑ q ∈ Finset.range (N + 3),
    (fourthOldPolynomialPhase q s t - (mOld q : ℝ) * Real.pi) ^ 2
  let Q : ℝ := ∑ i : Option (Fin (N + 2 + 1)),
    fourthOriginalPhase (N + 2) s t i ^ 2
  have hres : ∀ i, |fourthOriginalPhase (N + 2) s t i -
      (mAll i : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    intro i
    cases i with
    | none => simpa [mAll, fourthOriginalPhase] using ht
    | some q =>
        change |fourthOldPolynomialPhase q s t -
          (centeredPiRepresentative (fourthOldPolynomialPhase q s t) : ℝ) * Real.pi| ≤
            Real.pi / 2
        exact centeredPiRepresentative_spec _
  have hdich := fourth_old_modular_energy_dichotomy N s t mOld hN hs ht
  have hfull : (∑ i : Option (Fin (N + 2 + 1)),
      (fourthOriginalPhase (N + 2) s t i - (mAll i : ℝ) * Real.pi) ^ 2) =
      t ^ 2 + E := by
    rw [Fintype.sum_option]
    simp only [mAll, fourthOriginalPhase, Int.cast_zero, zero_mul, sub_zero]
    change t ^ 2 +
        (∑ q : Fin (N + 2 + 1),
          (fourthOldPolynomialPhase q s t - (mOld q : ℝ) * Real.pi) ^ 2) = _
    have hsumEq : (∑ q : Fin (N + 2 + 1),
        (fourthOldPolynomialPhase q s t - (mOld q : ℝ) * Real.pi) ^ 2) =
        ∑ q ∈ Finset.range (N + 2 + 1),
          (fourthOldPolynomialPhase q s t - (mOld q : ℝ) * Real.pi) ^ 2 :=
      Fin.sum_univ_eq_sum_range
        (fun q : ℕ ↦ (fourthOldPolynomialPhase q s t -
          (mOld q : ℝ) * Real.pi) ^ 2) (N + 2 + 1)
    rw [hsumEq]
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q hq ↦ sq_nonneg _
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg _
  have henergy : min ((N : ℝ) / 100000000000000000000) (Q / 3000000000) ≤
      ∑ i : Option (Fin (N + 2 + 1)),
        (fourthOriginalPhase (N + 2) s t i - (mAll i : ℝ) * Real.pi) ^ 2 := by
    rw [hfull]
    rcases hdich with hlarge | hlocal
    · exact (min_le_left _ _).trans (hlarge.trans (by linarith))
    · have hQ : Q / 3000000000 ≤ E := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3000000000)).2
        dsimp [Q, E] at hlocal ⊢
        nlinarith
      exact (min_le_right _ _).trans (hQ.trans (by linarith))
  exact fourthOriginalCharacteristicProduct_decay_of_modular_energy
    (N + 2) s t
    (min ((N : ℝ) / 100000000000000000000) (Q / 3000000000))
    mAll hres (by simpa [Q] using henergy)

/-! ### Upstream module `Research/FourthWhitenedGlobalDecay.lean` -/

noncomputable def fourthWhitenedToOriginalS (k : ℕ) (u v : ℝ) : ℝ :=
  u / Real.sqrt (fourthVarianceA k) -
    v * fourthIncrementCovarianceC k /
      Real.sqrt (fourthVarianceA k * fourthDet k)

noncomputable def fourthWhitenedToOriginalT (k : ℕ) (_u v : ℝ) : ℝ :=
  v * fourthVarianceA k / Real.sqrt (fourthVarianceA k * fourthDet k)

noncomputable def fourthWhitenedCharacteristicProduct (k : ℕ) (u v : ℝ) : ℝ :=
  Real.cos (v * fourthWhitenedNewY k) *
    ∏ q : Fin (k + 1),
      Real.cos (u * fourthWhitenedX k q + v * fourthWhitenedY k q)

lemma fourthPhase_eq_original_transformed (k : ℕ) (u v : ℝ)
    (i : Option (Fin (k + 1))) :
    fourthPhase k u v i = fourthOriginalPhase k
      (fourthWhitenedToOriginalS k u v) (fourthWhitenedToOriginalT k u v) i := by
  cases i with
  | none =>
      unfold fourthPhase fourthOriginalPhase fourthWhitenedToOriginalT
        fourthWhitenedNewY
      ring
  | some q =>
      unfold fourthPhase fourthOriginalPhase fourthWhitenedToOriginalS
        fourthWhitenedToOriginalT fourthWhitenedX fourthWhitenedY
      ring

lemma fourthWhitenedCharacteristicProduct_eq_original (k : ℕ) (u v : ℝ) :
    fourthWhitenedCharacteristicProduct k u v =
      fourthOriginalCharacteristicProduct k
        (fourthWhitenedToOriginalS k u v) (fourthWhitenedToOriginalT k u v) := by
  unfold fourthWhitenedCharacteristicProduct fourthOriginalCharacteristicProduct
  rw [Fintype.prod_option]
  apply congrArg₂ (· * ·)
  · rw [← fourthPhase_eq_original_transformed k u v none]
    rfl
  · apply Finset.prod_congr rfl
    intro q hq
    rw [← fourthPhase_eq_original_transformed k u v (some q)]
    rfl

lemma fourthOriginalPhase_transformed_sq_sum (k : ℕ) (u v : ℝ) :
    (∑ i : Option (Fin (k + 1)),
      fourthOriginalPhase k (fourthWhitenedToOriginalS k u v)
        (fourthWhitenedToOriginalT k u v) i ^ 2) = u ^ 2 + v ^ 2 := by
  have h := fourthPhase_fintype_sq_sum k u v
  simpa only [fourthPhase_eq_original_transformed] using h

/-! ### Upstream module `Research/FourthWhiteningJacobian.lean` -/

section
open _root_.MeasureTheory

noncomputable def fourthWhiteningMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (fourthVarianceA k),
      fourthIncrementCovarianceC k / Real.sqrt (fourthVarianceA k);
    0, Real.sqrt (fourthDet k) / Real.sqrt (fourthVarianceA k)]

lemma fourthWhiteningMatrix_mulVec_zero (k : ℕ) (x : Fin 2 → ℝ) :
    (fourthWhiteningMatrix k).mulVec x 0 =
      Real.sqrt (fourthVarianceA k) * x 0 +
        fourthIncrementCovarianceC k / Real.sqrt (fourthVarianceA k) * x 1 := by
  simp [fourthWhiteningMatrix, Matrix.mulVec, Fin.sum_univ_two]
  rfl

lemma fourthWhiteningMatrix_mulVec_one (k : ℕ) (x : Fin 2 → ℝ) :
    (fourthWhiteningMatrix k).mulVec x 1 =
      Real.sqrt (fourthDet k) / Real.sqrt (fourthVarianceA k) * x 1 := by
  simp [fourthWhiteningMatrix, Matrix.mulVec, Fin.sum_univ_two]
  exact Or.inl rfl

lemma fourthWhiteningMatrix_det (k : ℕ) :
    (fourthWhiteningMatrix k).det = Real.sqrt (fourthDet k) := by
  rw [fourthWhiteningMatrix, Matrix.det_fin_two_of]
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hsA : Real.sqrt (fourthVarianceA k) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  field_simp
  ring

lemma fourthWhiteningMatrix_det_pos (k : ℕ) :
    0 < (fourthWhiteningMatrix k).det := by
  rw [fourthWhiteningMatrix_det]
  exact Real.sqrt_pos.2 (fourthDet_pos k)

lemma fourthWhiteningMatrix_det_ne_zero (k : ℕ) :
    (fourthWhiteningMatrix k).det ≠ 0 := (fourthWhiteningMatrix_det_pos k).ne'

/-- The product Gaussian integral on two real coordinates. -/
lemma integral_fin_two_gaussian (b : ℝ) (hb : 0 < b) :
    (∫ x : Fin 2 → ℝ, Real.exp (-b * (x 0 ^ 2 + x 1 ^ 2))) = Real.pi / b := by
  have hpoint (x : Fin 2 → ℝ) :
      Real.exp (-b * (x 0 ^ 2 + x 1 ^ 2)) =
        ∏ i : Fin 2, Real.exp (-b * (x i) ^ 2) := by
    rw [Fin.prod_univ_two, ← Real.exp_add]
    congr 1
    ring
  calc
    (∫ x : Fin 2 → ℝ, Real.exp (-b * (x 0 ^ 2 + x 1 ^ 2))) =
        ∫ x : Fin 2 → ℝ, ∏ i : Fin 2, Real.exp (-b * (x i) ^ 2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∏ i : Fin 2, ∫ x : ℝ, Real.exp (-b * x ^ 2) :=
      integral_fintype_prod_volume_eq_prod
        (fun _i : Fin 2 ↦ fun x : ℝ ↦ Real.exp (-b * x ^ 2))
    _ = Real.pi / b := by
      simp only [Fin.prod_univ_two]
      have hpib : 0 ≤ Real.pi / b := (div_pos Real.pi_pos hb).le
      rw [← sq, integral_gaussian, Real.sq_sqrt hpib]

/-- Exact full-plane Gaussian change of variables under the fourth covariance-whitening matrix. -/
lemma integral_fourthWhiteningMatrix_gaussian (k : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫ x : Fin 2 → ℝ,
      Real.exp (-b * (((fourthWhiteningMatrix k).mulVec x 0) ^ 2 +
        ((fourthWhiteningMatrix k).mulVec x 1) ^ 2))) =
      (Real.sqrt (fourthDet k))⁻¹ * (Real.pi / b) := by
  let M := fourthWhiteningMatrix k
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (-b * (y 0 ^ 2 + y 1 ^ 2))
  have hM := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (fourthWhiteningMatrix_det_ne_zero k)
  have hmeas : AEMeasurable (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable.aemeasurable
  have hf : AEStronglyMeasurable f
      (Measure.map (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume) := by
    fun_prop
  have hmap := integral_map hmeas hf
  rw [hM, integral_smul_measure] at hmap
  have hdet : (M.det) = Real.sqrt (fourthDet k) := fourthWhiteningMatrix_det k
  have hsD : 0 < Real.sqrt (fourthDet k) := Real.sqrt_pos.2 (fourthDet_pos k)
  have hfactor : (ENNReal.ofReal |M.det⁻¹|).toReal =
      (Real.sqrt (fourthDet k))⁻¹ := by
    rw [hdet, abs_of_pos (inv_pos.mpr hsD), ENNReal.toReal_ofReal]
    exact (inv_pos.mpr hsD).le
  rw [hfactor, integral_fin_two_gaussian b hb] at hmap
  simpa [M, f, Matrix.toLin'_apply] using hmap.symm

end

/-! ### Upstream module `Research/FourthFourierIntegralBounds.lean` -/

section
open _root_.MeasureTheory

noncomputable def fourthWhiteningRadiusSq (k : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  ((fourthWhiteningMatrix k).mulVec x 0) ^ 2 +
    ((fourthWhiteningMatrix k).mulVec x 1) ^ 2

lemma fourthWhiteningMatrix_inverseT (k : ℕ) (x : Fin 2 → ℝ) :
    fourthWhitenedToOriginalT k ((fourthWhiteningMatrix k).mulVec x 0)
      ((fourthWhiteningMatrix k).mulVec x 1) = x 1 := by
  rw [fourthWhiteningMatrix_mulVec_one]
  unfold fourthWhitenedToOriginalT
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hsA : Real.sqrt (fourthVarianceA k) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hsD : Real.sqrt (fourthDet k) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  rw [Real.sqrt_mul hA.le (fourthDet k)]
  field_simp
  rw [Real.sq_sqrt hA.le]
  ring

lemma fourthWhiteningMatrix_inverseS (k : ℕ) (x : Fin 2 → ℝ) :
    fourthWhitenedToOriginalS k ((fourthWhiteningMatrix k).mulVec x 0)
      ((fourthWhiteningMatrix k).mulVec x 1) = x 0 := by
  rw [fourthWhiteningMatrix_mulVec_zero, fourthWhiteningMatrix_mulVec_one]
  unfold fourthWhitenedToOriginalS
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hsA : Real.sqrt (fourthVarianceA k) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hsD : Real.sqrt (fourthDet k) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  rw [Real.sqrt_mul hA.le (fourthDet k)]
  field_simp
  rw [Real.sq_sqrt hA.le]
  ring

lemma fourthWhitenedProduct_matrix_eq_original (k : ℕ) (x : Fin 2 → ℝ) :
    fourthWhitenedCharacteristicProduct k ((fourthWhiteningMatrix k).mulVec x 0)
      ((fourthWhiteningMatrix k).mulVec x 1) =
        fourthOriginalCharacteristicProduct k (x 0) (x 1) := by
  rw [fourthWhitenedCharacteristicProduct_eq_original,
    fourthWhiteningMatrix_inverseS, fourthWhiteningMatrix_inverseT]

lemma fourthWhiteningRadiusSq_eq_original_sq_sum (k : ℕ) (x : Fin 2 → ℝ) :
    fourthWhiteningRadiusSq k x =
      ∑ i : Option (Fin (k + 1)), fourthOriginalPhase k (x 0) (x 1) i ^ 2 := by
  have h := fourthOriginalPhase_transformed_sq_sum k
    ((fourthWhiteningMatrix k).mulVec x 0) ((fourthWhiteningMatrix k).mulVec x 1)
  rw [fourthWhiteningMatrix_inverseS, fourthWhiteningMatrix_inverseT] at h
  exact h.symm

noncomputable def fourthDualCell : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-Real.pi / 2) (Real.pi / 2)

lemma mem_fourthDualCell_iff (x : Fin 2 → ℝ) :
    x ∈ fourthDualCell ↔ |x 0| ≤ Real.pi / 2 ∧ |x 1| ≤ Real.pi / 2 := by
  simp only [fourthDualCell, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro h
    constructor
    · rw [abs_le]
      simpa [neg_div] using h (0 : Fin 2)
    · rw [abs_le]
      simpa [neg_div] using h (1 : Fin 2)
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [neg_div] using (abs_le.1 h0)
    · simpa [neg_div] using (abs_le.1 h1)

lemma measurableSet_fourthDualCell : MeasurableSet fourthDualCell := by
  exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

lemma volume_fourthDualCell : volume fourthDualCell = ENNReal.ofReal (Real.pi ^ 2) := by
  rw [fourthDualCell, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Real.volume_Icc, ENNReal.ofReal_sub]
  have hp : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring]
  rw [← pow_two, ← ENNReal.ofReal_pow hp]

/-- The polynomial factor in F-069 can be absorbed by weakening its Gaussian exponent. -/
lemma radial_fourth_power_mul_exp_bound (r2 : ℝ) (hr2 : 0 ≤ r2) :
    r2 ^ 2 * Real.exp (-(1 / Real.pi ^ 2) * r2) ≤
      2048 * Real.exp (-(1 / (2 * Real.pi ^ 2)) * r2) := by
  let y : ℝ := r2 / (2 * Real.pi ^ 2)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hseries := Real.pow_div_factorial_le_exp y hy 2
  norm_num at hseries
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi4 : Real.pi ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ hpi0 hpi 4
  have hpoly : r2 ^ 2 ≤ 2048 * Real.exp y := by
    have hyid : r2 = 2 * Real.pi ^ 2 * y := by
      dsimp [y]
      field_simp [Real.pi_ne_zero]
    have hc : 8 * Real.pi ^ 4 ≤ 2048 := by nlinarith
    calc
      r2 ^ 2 = (8 * Real.pi ^ 4) * (y ^ 2 / 2) := by rw [hyid]; ring
      _ ≤ (8 * Real.pi ^ 4) * Real.exp y :=
        mul_le_mul_of_nonneg_left hseries (by positivity)
      _ ≤ 2048 * Real.exp y :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos y).le
  have hm := mul_le_mul_of_nonneg_right hpoly
    (Real.exp_pos (-(1 / Real.pi ^ 2) * r2)).le
  calc
    r2 ^ 2 * Real.exp (-(1 / Real.pi ^ 2) * r2) ≤
        (2048 * Real.exp y) * Real.exp (-(1 / Real.pi ^ 2) * r2) := hm
    _ = 2048 * Real.exp (-(1 / (2 * Real.pi ^ 2)) * r2) := by
      rw [show 2048 * Real.exp y * Real.exp (-(1 / Real.pi ^ 2) * r2) =
        2048 * (Real.exp y * Real.exp (-(1 / Real.pi ^ 2) * r2)) by ring,
        ← Real.exp_add]
      congr 1
      dsimp [y]
      field_simp [Real.pi_ne_zero]
      ring

/-- F-069 in the original dual coordinates, with the quartic factor absorbed into a
slightly wider Gaussian. -/
lemma fourthOriginalCharacteristicProduct_central_error
    (k : ℕ) (hk : 23 ≤ k) (x : Fin 2 → ℝ)
    (hcentral : fourthWhiteningRadiusSq k x * (12 / (k + 1 : ℝ)) ≤ 1) :
    |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)| ≤
      (6144 / (k + 1 : ℝ)) *
        Real.exp (-(1 / (2 * Real.pi ^ 2)) * fourthWhiteningRadiusSq k x) := by
  let u := (fourthWhiteningMatrix k).mulVec x 0
  let v := (fourthWhiteningMatrix k).mulVec x 1
  have ht := fourthCharacteristicProduct_damped_taylor k hk u v (by
    simpa [u, v, fourthWhiteningRadiusSq] using hcentral)
  change |fourthWhitenedCharacteristicProduct k u v -
      Real.exp (-(u ^ 2 + v ^ 2) / 2)| ≤ _ at ht
  have hr : 0 ≤ fourthWhiteningRadiusSq k x := by
    dsimp [fourthWhiteningRadiusSq]
    positivity
  have hp := radial_fourth_power_mul_exp_bound (fourthWhiteningRadiusSq k x) hr
  have hkpos : 0 < (k + 1 : ℝ) := by positivity
  rw [show fourthOriginalCharacteristicProduct k (x 0) (x 1) =
      fourthWhitenedCharacteristicProduct k u v by
        symm
        simpa [u, v] using fourthWhitenedProduct_matrix_eq_original k x]
  change |fourthWhitenedCharacteristicProduct k u v -
      Real.exp (-(fourthWhiteningRadiusSq k x) / 2)| ≤ _
  calc
    _ ≤ ((3 / (k + 1 : ℝ)) * (fourthWhiteningRadiusSq k x) ^ 2) *
        Real.exp (-(1 / Real.pi ^ 2) * fourthWhiteningRadiusSq k x) := by
      simpa [u, v, fourthWhiteningRadiusSq] using ht
    _ = (3 / (k + 1 : ℝ)) *
        ((fourthWhiteningRadiusSq k x) ^ 2 *
          Real.exp (-(1 / Real.pi ^ 2) * fourthWhiteningRadiusSq k x)) := by ring
    _ ≤ (3 / (k + 1 : ℝ)) *
        (2048 * Real.exp (-(1 / (2 * Real.pi ^ 2)) *
          fourthWhiteningRadiusSq k x)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (6144 / (k + 1 : ℝ)) *
        Real.exp (-(1 / (2 * Real.pi ^ 2)) * fourthWhiteningRadiusSq k x) := by ring

lemma integrable_fin_two_gaussian' (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Fin 2 → ℝ ↦ Real.exp (-b * (x 0 ^ 2 + x 1 ^ 2))) := by
  have hprod : Integrable (fun x : Fin 2 → ℝ ↦
      ∏ i : Fin 2, Real.exp (-b * (x i) ^ 2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq hb)
  apply hprod.congr
  filter_upwards [] with x
  rw [Fin.prod_univ_two, ← Real.exp_add]
  congr 1
  ring

lemma integrable_fourthWhiteningMatrix_gaussian (k : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Fin 2 → ℝ ↦
      Real.exp (-b * fourthWhiteningRadiusSq k x)) := by
  let M := fourthWhiteningMatrix k
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (-b * (y 0 ^ 2 + y 1 ^ 2))
  have hf : Integrable f := integrable_fin_two_gaussian' b hb
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (fourthWhiteningMatrix_det_ne_zero k)
  have hfmap : Integrable f
      (Measure.map (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable.aemeasurable
  have hc := hfmap.comp_aemeasurable hmeas
  simpa [M, f, Matrix.toLin'_apply, fourthWhiteningRadiusSq, Function.comp_def] using hc

noncomputable def fourthCentralRegion (k : ℕ) : Set (Fin 2 → ℝ) :=
  {x | fourthWhiteningRadiusSq k x * (12 / (k + 1 : ℝ)) ≤ 1}

lemma continuous_fourthWhiteningRadiusSq (k : ℕ) :
    Continuous (fourthWhiteningRadiusSq k) := by
  unfold fourthWhiteningRadiusSq
  fun_prop

lemma continuous_fourthOriginalCharacteristicProduct_pi (k : ℕ) :
    Continuous (fun x : Fin 2 → ℝ ↦
      fourthOriginalCharacteristicProduct k (x 0) (x 1)) := by
  unfold fourthOriginalCharacteristicProduct
  apply continuous_finset_prod
  intro i hi
  cases i with
  | none => simp [fourthOriginalPhase]; fun_prop
  | some q => simp [fourthOriginalPhase]; fun_prop

lemma fourthOriginalCharacteristicProduct_abs_le_one (k : ℕ) (s t : ℝ) :
    |fourthOriginalCharacteristicProduct k s t| ≤ 1 := by
  unfold fourthOriginalCharacteristicProduct
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ Real.abs_cos_le_one _)

lemma measurableSet_fourthCentralRegion (k : ℕ) : MeasurableSet (fourthCentralRegion k) := by
  unfold fourthCentralRegion
  apply measurableSet_le
  · exact ((continuous_fourthWhiteningRadiusSq k).mul continuous_const).measurable
  · fun_prop

/-- The central part of the Fourier `L¹` error is explicitly `O(1/k)` after whitening. -/
lemma integral_fourthOriginalCharacteristicProduct_central_error
    (k : ℕ) (hk : 23 ≤ k) :
    (∫ x in fourthDualCell ∩ fourthCentralRegion k,
      |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|) ≤
      (6144 / (k + 1 : ℝ)) * (Real.sqrt (fourthDet k))⁻¹ *
        (Real.pi / (1 / (2 * Real.pi ^ 2))) := by
  let s : Set (Fin 2 → ℝ) := fourthDualCell ∩ fourthCentralRegion k
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦
    |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
      Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|
  let b : ℝ := 1 / (2 * Real.pi ^ 2)
  let C : ℝ := 6144 / (k + 1 : ℝ)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ C * Real.exp (-b * fourthWhiteningRadiusSq k x)
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : MeasurableSet s :=
    measurableSet_fourthDualCell.inter (measurableSet_fourthCentralRegion k)
  have hgfull : Integrable g :=
    (integrable_fourthWhiteningMatrix_gaussian k b hb).const_mul C
  have hfg : ∀ x ∈ s, f x ≤ g x := by
    intro x hx
    exact fourthOriginalCharacteristicProduct_central_error k hk x hx.2
  have hfmeas : AEStronglyMeasurable f (volume.restrict s) := by
    apply Continuous.aestronglyMeasurable
    dsimp [f]
    apply Continuous.abs
    apply (continuous_fourthOriginalCharacteristicProduct_pi k).sub
    exact Real.continuous_exp.comp
      ((continuous_fourthWhiteningRadiusSq k).neg.div_const 2)
  have hf : IntegrableOn f s volume := by
    apply hgfull.integrableOn.mono' hfmeas
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hfg x hx
  calc
    (∫ x in fourthDualCell ∩ fourthCentralRegion k,
      |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|) = ∫ x in s, f x := rfl
    _ ≤ ∫ x in s, g x := setIntegral_mono_on hf hgfull.integrableOn hs hfg
    _ ≤ ∫ x, g x := setIntegral_le_integral hgfull
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hC (Real.exp_pos _).le)
    _ = C * ((Real.sqrt (fourthDet k))⁻¹ * (Real.pi / b)) := by
      rw [show (∫ x, g x) = C * ∫ x : Fin 2 → ℝ,
          Real.exp (-b * fourthWhiteningRadiusSq k x) by
            exact integral_const_mul C _]
      rw [show (∫ x : Fin 2 → ℝ, Real.exp (-b * fourthWhiteningRadiusSq k x)) =
          (Real.sqrt (fourthDet k))⁻¹ * (Real.pi / b) by
        simpa [fourthWhiteningRadiusSq] using
          integral_fourthWhiteningMatrix_gaussian k b hb]
    _ = (6144 / (k + 1 : ℝ)) * (Real.sqrt (fourthDet k))⁻¹ *
        (Real.pi / (1 / (2 * Real.pi ^ 2))) := by
      dsimp [C, b]
      ring

/-- Outside a radial threshold, one half of a Gaussian exponent can be extracted uniformly. -/
lemma exp_neg_mul_radius_tail {b R r2 : ℝ} (hb : 0 ≤ b) (hR : R ≤ r2) :
    Real.exp (-b * r2) ≤ Real.exp (-(b / 2) * R) * Real.exp (-(b / 2) * r2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma exp_neg_mul_min_le_add (c a b : ℝ) :
    Real.exp (-c * min a b) ≤ Real.exp (-c * a) + Real.exp (-c * b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [min_eq_right hba]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

noncomputable def fourthMacroscopicDecay (N : ℕ) : ℝ :=
  Real.exp (-(2 / Real.pi ^ 2) * ((N : ℝ) / 100000000000000000000))

noncomputable def fourthGlobalRadialRate : ℝ :=
  2 / (3000000000 * Real.pi ^ 2)

noncomputable def fourthTaylorRadius (N : ℕ) : ℝ :=
  (N + 3 : ℝ) / 12

lemma fourthGlobalRadialRate_pos : 0 < fourthGlobalRadialRate := by
  unfold fourthGlobalRadialRate
  positivity

/-- On the noncentral part of the fundamental dual cell, the characteristic/Gaussian
error is bounded by one macroscopic exponential and two integrable radial tails. -/
lemma fourthOriginalCharacteristicProduct_noncentral_error
    (N : ℕ) (hN : 20 ≤ N) (x : Fin 2 → ℝ)
    (hx : x ∈ fourthDualCell \ fourthCentralRegion (N + 2)) :
    |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)| ≤
      fourthMacroscopicDecay N +
        Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          Real.exp (-(fourthGlobalRadialRate / 2) *
            fourthWhiteningRadiusSq (N + 2) x) +
        Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          Real.exp (-(1 / 4 : ℝ) * fourthWhiteningRadiusSq (N + 2) x) := by
  have hcell := (mem_fourthDualCell_iff x).1 hx.1
  have hglobal := fourthOriginalCharacteristicProduct_global_decay N hN
    (x 0) (x 1) hcell.1 hcell.2
  rw [← fourthWhiteningRadiusSq_eq_original_sq_sum] at hglobal
  have hsplit := exp_neg_mul_min_le_add (2 / Real.pi ^ 2)
    ((N : ℝ) / 100000000000000000000)
    (fourthWhiteningRadiusSq (N + 2) x / 3000000000)
  have hprod : |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1)| ≤
      fourthMacroscopicDecay N +
        Real.exp (-fourthGlobalRadialRate * fourthWhiteningRadiusSq (N + 2) x) := by
    apply hglobal.trans
    rw [fourthMacroscopicDecay]
    have hrate : -(2 / Real.pi ^ 2) *
        (fourthWhiteningRadiusSq (N + 2) x / 3000000000) =
        -fourthGlobalRadialRate * fourthWhiteningRadiusSq (N + 2) x := by
      unfold fourthGlobalRadialRate
      field_simp [Real.pi_ne_zero]
    rw [← hrate]
    exact hsplit
  have hden : 0 < (N + 3 : ℝ) := by positivity
  have hnot : ¬ fourthWhiteningRadiusSq (N + 2) x *
      (12 / (N + 2 + 1 : ℝ)) ≤ 1 := by
    simpa [fourthCentralRegion] using hx.2
  have hgt : 1 < fourthWhiteningRadiusSq (N + 2) x *
      (12 / (N + 2 + 1 : ℝ)) := lt_of_not_ge hnot
  have hgt' : (N + 3 : ℝ) < fourthWhiteningRadiusSq (N + 2) x * 12 := by
    have hrewrite : (N + 2 + 1 : ℝ) = (N + 3 : ℝ) := by push_cast; ring
    rw [hrewrite] at hgt
    have : 1 < (fourthWhiteningRadiusSq (N + 2) x * 12) / (N + 3 : ℝ) := by
      convert hgt using 1 <;> ring
    simpa using (lt_div_iff₀ hden).1 this
  have hR : fourthTaylorRadius N ≤ fourthWhiteningRadiusSq (N + 2) x := by
    unfold fourthTaylorRadius
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 12)).2
    exact hgt'.le
  have htail1 := exp_neg_mul_radius_tail fourthGlobalRadialRate_pos.le hR
  have htail2 := exp_neg_mul_radius_tail (b := (1 / 2 : ℝ)) (by norm_num) hR
  calc
    |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)| ≤
      |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1)| +
        |Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)| := abs_sub _ _
    _ = |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1)| +
        Real.exp (-(1 / 2 : ℝ) * fourthWhiteningRadiusSq (N + 2) x) := by
      rw [abs_of_pos (Real.exp_pos _)]
      congr 2
      ring
    _ ≤ fourthMacroscopicDecay N +
        Real.exp (-fourthGlobalRadialRate * fourthWhiteningRadiusSq (N + 2) x) +
        Real.exp (-(1 / 2 : ℝ) * fourthWhiteningRadiusSq (N + 2) x) :=
      add_le_add hprod le_rfl
    _ ≤ fourthMacroscopicDecay N +
        (Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          Real.exp (-(fourthGlobalRadialRate / 2) *
            fourthWhiteningRadiusSq (N + 2) x)) +
        (Real.exp (-((1 / 2 : ℝ) / 2) * fourthTaylorRadius N) *
          Real.exp (-((1 / 2 : ℝ) / 2) *
            fourthWhiteningRadiusSq (N + 2) x)) :=
      add_le_add (add_le_add le_rfl htail1) htail2
    _ = _ := by ring_nf

/-- The full noncentral Fourier `L¹` error has an explicit exponentially small bound. -/
lemma integral_fourthOriginalCharacteristicProduct_noncentral_error
    (N : ℕ) (hN : 20 ≤ N) :
    (∫ x in fourthDualCell \ fourthCentralRegion (N + 2),
      |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|) ≤
      Real.pi ^ 2 * fourthMacroscopicDecay N +
        Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (fourthGlobalRadialRate / 2))) +
        Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (1 / 4 : ℝ))) := by
  let s : Set (Fin 2 → ℝ) := fourthDualCell \ fourthCentralRegion (N + 2)
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦
    |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
      Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|
  let E₀ : ℝ := fourthMacroscopicDecay N
  let E₁ : ℝ := Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N)
  let E₂ : ℝ := Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N)
  let b₁ : ℝ := fourthGlobalRadialRate / 2
  let b₂ : ℝ := 1 / 4
  let g₀ : (Fin 2 → ℝ) → ℝ := fun _ ↦ E₀
  let g₁ : (Fin 2 → ℝ) → ℝ := fun x ↦
    E₁ * Real.exp (-b₁ * fourthWhiteningRadiusSq (N + 2) x)
  let g₂ : (Fin 2 → ℝ) → ℝ := fun x ↦
    E₂ * Real.exp (-b₂ * fourthWhiteningRadiusSq (N + 2) x)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ g₀ x + g₁ x + g₂ x
  have hs : MeasurableSet s :=
    measurableSet_fourthDualCell.diff (measurableSet_fourthCentralRegion (N + 2))
  have hsubset : s ⊆ fourthDualCell := Set.diff_subset
  have hvolcell : volume fourthDualCell ≠ ⊤ := by
    rw [volume_fourthDualCell]
    exact ENNReal.ofReal_ne_top
  have hvols : volume s ≠ ⊤ := by
    exact ne_of_lt ((measure_mono hsubset).trans_lt (lt_top_iff_ne_top.2 hvolcell))
  have hb₁ : 0 < b₁ := by dsimp [b₁]; exact half_pos fourthGlobalRadialRate_pos
  have hb₂ : 0 < b₂ := by norm_num [b₂]
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; exact (Real.exp_pos _).le
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; exact (Real.exp_pos _).le
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; exact (Real.exp_pos _).le
  have hg₀ : IntegrableOn g₀ s volume := integrableOn_const hvols
  have hg₀cell : IntegrableOn g₀ fourthDualCell volume := integrableOn_const hvolcell
  have hg₁full : Integrable g₁ :=
    (integrable_fourthWhiteningMatrix_gaussian (N + 2) b₁ hb₁).const_mul E₁
  have hg₂full : Integrable g₂ :=
    (integrable_fourthWhiteningMatrix_gaussian (N + 2) b₂ hb₂).const_mul E₂
  have hg₁ : IntegrableOn g₁ s volume := hg₁full.integrableOn
  have hg₂ : IntegrableOn g₂ s volume := hg₂full.integrableOn
  have hg : IntegrableOn g s volume := (hg₀.add hg₁).add hg₂
  have hfg : ∀ x ∈ s, f x ≤ g x := by
    intro x hx
    simpa [f, g, g₀, g₁, g₂, E₀, E₁, E₂, b₁, b₂] using
      fourthOriginalCharacteristicProduct_noncentral_error N hN x hx
  have hfmeas : AEStronglyMeasurable f (volume.restrict s) := by
    apply Continuous.aestronglyMeasurable
    dsimp [f]
    apply Continuous.abs
    apply (continuous_fourthOriginalCharacteristicProduct_pi (N + 2)).sub
    exact Real.continuous_exp.comp
      ((continuous_fourthWhiteningRadiusSq (N + 2)).neg.div_const 2)
  have hf : IntegrableOn f s volume := by
    apply hg.mono' hfmeas
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hfg x hx
  have hmain : (∫ x in s, f x) ≤ ∫ x in s, g x :=
    setIntegral_mono_on hf hg hs hfg
  have hsplit : (∫ x in s, g x) =
      (∫ x in s, g₀ x) + (∫ x in s, g₁ x) + (∫ x in s, g₂ x) := by
    dsimp only [g]
    calc
      (∫ x in s, g₀ x + g₁ x + g₂ x) =
          (∫ x in s, g₀ x + g₁ x) + ∫ x in s, g₂ x :=
        integral_add (hg₀.add hg₁) hg₂
      _ = (∫ x in s, g₀ x) + (∫ x in s, g₁ x) + (∫ x in s, g₂ x) := by
        rw [integral_add hg₀ hg₁]
  have hg₀bound : (∫ x in s, g₀ x) ≤ Real.pi ^ 2 * E₀ := by
    calc
      (∫ x in s, g₀ x) ≤ ∫ x in fourthDualCell, g₀ x :=
        setIntegral_mono_set hg₀cell
          (Filter.Eventually.of_forall fun x ↦ hE₀)
          (Filter.Eventually.of_forall fun x hx ↦ hsubset hx)
      _ = Real.pi ^ 2 * E₀ := by
        rw [show (∫ x in fourthDualCell, g₀ x) =
            ∫ _x : Fin 2 → ℝ in fourthDualCell, E₀ by rfl,
          setIntegral_const]
        change (volume fourthDualCell).toReal * E₀ = Real.pi ^ 2 * E₀
        rw [volume_fourthDualCell, ENNReal.toReal_ofReal (sq_nonneg Real.pi)]
  have hg₁bound : (∫ x in s, g₁ x) ≤
      E₁ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₁)) := by
    calc
      (∫ x in s, g₁ x) ≤ ∫ x, g₁ x := setIntegral_le_integral hg₁full
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg hE₁ (Real.exp_pos _).le)
      _ = E₁ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₁)) := by
        rw [show (∫ x, g₁ x) = E₁ * ∫ x : Fin 2 → ℝ,
            Real.exp (-b₁ * fourthWhiteningRadiusSq (N + 2) x) by
              exact integral_const_mul E₁ _]
        rw [show (∫ x : Fin 2 → ℝ,
            Real.exp (-b₁ * fourthWhiteningRadiusSq (N + 2) x)) =
            (Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₁) by
          simpa [fourthWhiteningRadiusSq] using
            integral_fourthWhiteningMatrix_gaussian (N + 2) b₁ hb₁]
  have hg₂bound : (∫ x in s, g₂ x) ≤
      E₂ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₂)) := by
    calc
      (∫ x in s, g₂ x) ≤ ∫ x, g₂ x := setIntegral_le_integral hg₂full
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg hE₂ (Real.exp_pos _).le)
      _ = E₂ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₂)) := by
        rw [show (∫ x, g₂ x) = E₂ * ∫ x : Fin 2 → ℝ,
            Real.exp (-b₂ * fourthWhiteningRadiusSq (N + 2) x) by
              exact integral_const_mul E₂ _]
        rw [show (∫ x : Fin 2 → ℝ,
            Real.exp (-b₂ * fourthWhiteningRadiusSq (N + 2) x)) =
            (Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₂) by
          simpa [fourthWhiteningRadiusSq] using
            integral_fourthWhiteningMatrix_gaussian (N + 2) b₂ hb₂]
  rw [hsplit] at hmain
  calc
    (∫ x in fourthDualCell \ fourthCentralRegion (N + 2),
      |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|) =
        ∫ x in s, f x := rfl
    _ ≤ (∫ x in s, g₀ x) + (∫ x in s, g₁ x) + (∫ x in s, g₂ x) := hmain
    _ ≤ Real.pi ^ 2 * E₀ +
        E₁ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₁)) +
        E₂ * ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / b₂)) :=
      add_le_add (add_le_add hg₀bound hg₁bound) hg₂bound
    _ = _ := by rfl

lemma integrableOn_fourthOriginalCharacteristicProduct_error_cell (k : ℕ) :
    IntegrableOn (fun x : Fin 2 → ℝ ↦
      |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|) fourthDualCell volume := by
  have hvolcell : volume fourthDualCell ≠ ⊤ := by
    rw [volume_fourthDualCell]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _x : Fin 2 → ℝ ↦ (2 : ℝ)) fourthDualCell volume :=
    integrableOn_const hvolcell
  have hmeas : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦
      |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|)
      (volume.restrict fourthDualCell) := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.abs
    apply (continuous_fourthOriginalCharacteristicProduct_pi k).sub
    exact Real.continuous_exp.comp ((continuous_fourthWhiteningRadiusSq k).neg.div_const 2)
  apply hconst.mono' hmeas
  filter_upwards [] with x
  have hp := fourthOriginalCharacteristicProduct_abs_le_one k (x 0) (x 1)
  have hr : 0 ≤ fourthWhiteningRadiusSq k x := by
    unfold fourthWhiteningRadiusSq
    positivity
  have he : Real.exp (-(fourthWhiteningRadiusSq k x) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    ‖|fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)|‖ =
      |fourthOriginalCharacteristicProduct k (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2)| :=
      Real.norm_of_nonneg (abs_nonneg _)
    _ ≤
      |fourthOriginalCharacteristicProduct k (x 0) (x 1)| +
        |Real.exp (-(fourthWhiteningRadiusSq k x) / 2)| := abs_sub _ _
    _ = |fourthOriginalCharacteristicProduct k (x 0) (x 1)| +
        Real.exp (-(fourthWhiteningRadiusSq k x) / 2) := by
      rw [abs_of_pos (Real.exp_pos _)]
    _ ≤ 2 := by linarith

/-- Quantitative `L¹` local-CLT control on the full fundamental dual cell. -/
lemma integral_fourthOriginalCharacteristicProduct_full_error
    (N : ℕ) (hN : 21 ≤ N) :
    (∫ x in fourthDualCell,
      |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|) ≤
      (6144 / (N + 2 + 1 : ℝ)) * (Real.sqrt (fourthDet (N + 2)))⁻¹ *
        (Real.pi / (1 / (2 * Real.pi ^ 2))) +
      (Real.pi ^ 2 * fourthMacroscopicDecay N +
        Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (fourthGlobalRadialRate / 2))) +
        Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (1 / 4 : ℝ)))) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦
    |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
      Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|
  let c := fourthDualCell ∩ fourthCentralRegion (N + 2)
  let r := fourthDualCell \ fourthCentralRegion (N + 2)
  have hfcell : IntegrableOn f fourthDualCell volume :=
    integrableOn_fourthOriginalCharacteristicProduct_error_cell (N + 2)
  have hfc : IntegrableOn f c volume := hfcell.mono_set Set.inter_subset_left
  have hfr : IntegrableOn f r volume := hfcell.mono_set Set.diff_subset
  have hrmeas : MeasurableSet r :=
    measurableSet_fourthDualCell.diff (measurableSet_fourthCentralRegion (N + 2))
  have hdisj : Disjoint c r := by
    rw [Set.disjoint_left]
    rintro x ⟨hxcell, hxcentral⟩ ⟨_hxcell, hxnotcentral⟩
    exact hxnotcentral hxcentral
  have hsplit := setIntegral_union hdisj hrmeas hfc hfr
  have hunion : c ∪ r = fourthDualCell := Set.inter_union_diff _ _
  rw [hunion] at hsplit
  have hcentral := integral_fourthOriginalCharacteristicProduct_central_error
    (N + 2) (by omega : 23 ≤ N + 2)
  have hnoncentral := integral_fourthOriginalCharacteristicProduct_noncentral_error N
    (by omega : 20 ≤ N)
  have hcentral' : (∫ x in c, f x) ≤
      (6144 / (N + 2 + 1 : ℝ)) * (Real.sqrt (fourthDet (N + 2)))⁻¹ *
        (Real.pi / (1 / (2 * Real.pi ^ 2))) := by
    simpa [c, f, Nat.cast_add, Nat.cast_ofNat] using hcentral
  have hnoncentral' : (∫ x in r, f x) ≤
      Real.pi ^ 2 * fourthMacroscopicDecay N +
        Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (fourthGlobalRadialRate / 2))) +
        Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
            (Real.pi / (1 / 4 : ℝ))) := by
    simpa [r, f] using hnoncentral
  change (∫ x in fourthDualCell, f x) ≤ _
  rw [hsplit]
  exact add_le_add hcentral' hnoncentral'

end

/-! ### Upstream module `Research/FourthLatticeFourierInversion.lean` -/

section
open _root_.MeasureTheory

noncomputable def boolSignInt (b : Bool) : ℤ := if b then 1 else -1

lemma intCast_boolSignInt (b : Bool) : (boolSignInt b : ℝ) = sign b := by
  cases b <;> simp [boolSignInt, sign]

lemma integral_Icc_cexp_even_character (m : ℤ) :
    (∫ t : ℝ in Set.Icc (-Real.pi / 2) (Real.pi / 2),
      Complex.exp (Complex.I * (((2 * m : ℤ) : ℝ) * t))) =
        if m = 0 then Real.pi else 0 := by
  by_cases hm : m = 0
  · subst m
    norm_num
    rw [max_eq_left]
    · ring
    · linarith [Real.pi_pos]
  · have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [if_neg hm, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    let c : ℂ := Complex.I * ((2 * m : ℤ) : ℝ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hm))
    have hfun (t : ℝ) :
        Complex.exp (Complex.I * (((2 * m : ℤ) : ℝ) * t)) = Complex.exp (c * t) := by
      dsimp [c]
      push_cast
      congr 1
      ring
    simp_rw [hfun]
    rw [integral_exp_mul_complex hc]
    have hplus : c * (Real.pi / 2 : ℝ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      dsimp [c]
      push_cast
      ring
    have hminus : c * (-Real.pi / 2 : ℝ) = ((-(m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      dsimp [c]
      push_cast
      ring
    have hexpeq : Complex.exp (c * (Real.pi / 2 : ℝ)) =
        Complex.exp (c * (-Real.pi / 2 : ℝ)) := by
      rw [hplus, hminus]
      have hp : (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
          (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
      have hn : ((-(m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
          (-m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [hp, hn]
      rw [show (m : ℂ) = (m : ℤ) by rfl,
        show (-m : ℂ) = (-m : ℤ) by norm_cast,
        Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [zpow_neg, ← inv_zpow]
      simp
    rw [hexpeq, sub_self, zero_div]
    norm_num

noncomputable def boolNegativeIndicator (b : Bool) : ℤ := if b then 0 else 1

lemma boolSignInt_eq_one_sub_two_indicator (b : Bool) :
    boolSignInt b = 1 - 2 * boolNegativeIndicator b := by
  cases b <;> simp [boolSignInt, boolNegativeIndicator]

noncomputable def signedIntVectorSum {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (e : ι → Bool) : Fin 2 → ℤ :=
  fun j ↦ ∑ i, boolSignInt (e i) * v i j

noncomputable def signedIntVectorBase {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun j ↦ ∑ i, v i j

noncomputable def signedIntVectorNegativeSum {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (e : ι → Bool) : Fin 2 → ℤ :=
  fun j ↦ ∑ i, boolNegativeIndicator (e i) * v i j

noncomputable def signedIntLatticeTarget {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun j ↦ signedIntVectorBase v j + 2 * d j

lemma signedIntVectorSum_eq_base_sub_two_negative {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (e : ι → Bool) (j : Fin 2) :
    signedIntVectorSum v e j =
      signedIntVectorBase v j - 2 * signedIntVectorNegativeSum v e j := by
  classical
  unfold signedIntVectorSum signedIntVectorBase signedIntVectorNegativeSum
  simp_rw [boolSignInt_eq_one_sub_two_indicator, sub_mul, one_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

lemma signedIntVectorSum_sub_target {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (e : ι → Bool) (d : Fin 2 → ℤ) (j : Fin 2) :
    signedIntVectorSum v e j - signedIntLatticeTarget v d j =
      2 * (-(signedIntVectorNegativeSum v e j + d j)) := by
  rw [signedIntVectorSum_eq_base_sub_two_negative]
  unfold signedIntLatticeTarget
  ring

noncomputable def signedIntCharacteristic {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) (x : Fin 2 → ℝ) : ℂ :=
  ∏ i, (Real.cos (∑ j : Fin 2, x j * (v i j : ℝ)) : ℂ)

lemma signedIntCharacteristic_eq_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    signedIntCharacteristic v x =
      (∑ e : ι → Bool, Complex.exp (Complex.I *
        (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ)))) /
          (2 : ℂ) ^ Fintype.card ι := by
  classical
  have hphase (e : ι → Bool) :
      (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ)) =
        ∑ i : ι, sign (e i) * (∑ j : Fin 2, x j * (v i j : ℝ)) := by
    unfold signedIntVectorSum
    push_cast
    calc
      (∑ j : Fin 2, x j * ∑ i : ι,
          (boolSignInt (e i) : ℝ) * (v i j : ℝ)) =
        ∑ j : Fin 2, ∑ i : ι,
          x j * ((boolSignInt (e i) : ℝ) * (v i j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
      _ = ∑ i : ι, ∑ j : Fin 2,
          x j * ((boolSignInt (e i) : ℝ) * (v i j : ℝ)) := Finset.sum_comm
      _ = ∑ i : ι, sign (e i) * (∑ j : Fin 2, x j * (v i j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [intCast_boolSignInt, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hpoint (e : ι → Bool) :
      Complex.exp (Complex.I *
        (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ))) =
      ∏ i : ι, Complex.exp (Complex.I *
        ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign (e i))) := by
    rw [hphase]
    rw [show Complex.I * (↑(∑ i : ι,
        sign (e i) * (∑ j : Fin 2, x j * (v i j : ℝ))) : ℂ) =
      ∑ i : ι, Complex.I *
        ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign (e i)) by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring]
    exact Complex.exp_sum Finset.univ _
  have hsum :
      (∑ e : ι → Bool, Complex.exp (Complex.I *
        (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ)))) =
      (2 : ℂ) ^ Fintype.card ι * signedIntCharacteristic v x := by
    rw [show (∑ e : ι → Bool, Complex.exp (Complex.I *
          (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ)))) =
        ∑ e : ι → Bool, ∏ i : ι, Complex.exp (Complex.I *
          ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign (e i))) by
      apply Finset.sum_congr rfl
      intro e he
      exact hpoint e]
    calc
      (∑ e : ι → Bool, ∏ i : ι, Complex.exp (Complex.I *
          ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign (e i)))) =
        ∏ i : ι, ∑ b : Bool, Complex.exp (Complex.I *
          ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign b)) := by
            exact (Fintype.prod_sum
              (fun i : ι ↦ fun b : Bool ↦ Complex.exp (Complex.I *
                ((∑ j : Fin 2, x j * (v i j : ℝ)) * sign b)))).symm
      _ = ∏ i : ι, (2 *
          (Real.cos (∑ j : Fin 2, x j * (v i j : ℝ)) : ℂ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact sum_bool_cexp_sign _
      _ = (2 : ℂ) ^ Fintype.card ι * signedIntCharacteristic v x := by
        rw [signedIntCharacteristic, Finset.prod_mul_distrib]
        simp
  rw [hsum]
  field_simp

lemma integral_fourthDualCell_even_character (m : Fin 2 → ℤ) :
    (∫ x : Fin 2 → ℝ in fourthDualCell,
      Complex.exp (Complex.I *
        ((((2 * m 0 : ℤ) : ℝ) * x 0) + (((2 * m 1 : ℤ) : ℝ) * x 1)))) =
      (if m 0 = 0 then Real.pi else 0) * (if m 1 = 0 then Real.pi else 0) := by
  have hpoint (x : Fin 2 → ℝ) :
      Complex.exp (Complex.I *
        ((((2 * m 0 : ℤ) : ℝ) * x 0) + (((2 * m 1 : ℤ) : ℝ) * x 1))) =
      ∏ i : Fin 2, Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * x i)) := by
    rw [Fin.prod_univ_two, ← Complex.exp_add]
    congr 1
    ring
  rw [show (∫ x : Fin 2 → ℝ in fourthDualCell,
      Complex.exp (Complex.I *
        ((((2 * m 0 : ℤ) : ℝ) * x 0) + (((2 * m 1 : ℤ) : ℝ) * x 1)))) =
      ∫ x : Fin 2 → ℝ in fourthDualCell,
        ∏ i : Fin 2, Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * x i)) by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint]
  change (∫ x : Fin 2 → ℝ,
      ∏ i : Fin 2, Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * x i))
        ∂volume.restrict fourthDualCell) = _
  rw [fourthDualCell, volume_pi, Measure.restrict_pi_pi]
  rw [show (∫ x : Fin 2 → ℝ,
      ∏ i : Fin 2, Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * x i))
        ∂Measure.pi fun _i : Fin 2 ↦ volume.restrict
          (Set.Icc (-Real.pi / 2) (Real.pi / 2))) =
      ∏ i : Fin 2, ∫ t : ℝ in Set.Icc (-Real.pi / 2) (Real.pi / 2),
        Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * t)) by
      exact integral_fintype_prod_eq_prod
        (fun i : Fin 2 ↦ fun t : ℝ ↦
          Complex.exp (Complex.I * (((2 * m i : ℤ) : ℝ) * t)))]
  rw [Fin.prod_univ_two,
    integral_Icc_cexp_even_character, integral_Icc_cexp_even_character]

lemma isCompact_fourthDualCell : IsCompact fourthDualCell := by
  unfold fourthDualCell
  exact isCompact_univ_pi (fun _ ↦ isCompact_Icc)

lemma integrableOn_cexp_fin_two_linear (a : Fin 2 → ℝ) :
    IntegrableOn (fun x : Fin 2 → ℝ ↦
      Complex.exp (Complex.I * ∑ j : Fin 2, x j * a j)) fourthDualCell volume := by
  apply ContinuousOn.integrableOn_compact isCompact_fourthDualCell
  fun_prop

lemma integral_signedIntVector_character_orthogonality
    {ι : Type*} [Fintype ι] (v : ι → Fin 2 → ℤ)
    (e : ι → Bool) (d : Fin 2 → ℤ) :
    (∫ x : Fin 2 → ℝ in fourthDualCell,
      Complex.exp (Complex.I *
        (∑ j : Fin 2, x j *
          ((signedIntVectorSum v e j - signedIntLatticeTarget v d j : ℤ) : ℝ)))) =
      if signedIntVectorSum v e = signedIntLatticeTarget v d then Real.pi ^ 2 else 0 := by
  let m : Fin 2 → ℤ := fun j ↦ -(signedIntVectorNegativeSum v e j + d j)
  have hdiff (j : Fin 2) :
      signedIntVectorSum v e j - signedIntLatticeTarget v d j = 2 * m j := by
    exact signedIntVectorSum_sub_target v e d j
  have hpoint (x : Fin 2 → ℝ) :
      Complex.exp (Complex.I *
        (∑ j : Fin 2, x j *
          ((signedIntVectorSum v e j - signedIntLatticeTarget v d j : ℤ) : ℝ))) =
      Complex.exp (Complex.I *
        ((((2 * m 0 : ℤ) : ℝ) * x 0) + (((2 * m 1 : ℤ) : ℝ) * x 1))) := by
    rw [Fin.sum_univ_two]
    rw [hdiff, hdiff]
    push_cast
    congr 1
    ring
  rw [show (∫ x : Fin 2 → ℝ in fourthDualCell,
      Complex.exp (Complex.I *
        (∑ j : Fin 2, x j *
          ((signedIntVectorSum v e j - signedIntLatticeTarget v d j : ℤ) : ℝ)))) =
      ∫ x : Fin 2 → ℝ in fourthDualCell,
        Complex.exp (Complex.I *
          ((((2 * m 0 : ℤ) : ℝ) * x 0) + (((2 * m 1 : ℤ) : ℝ) * x 1))) by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint]
  rw [integral_fourthDualCell_even_character]
  have hm : (m 0 = 0 ∧ m 1 = 0) ↔
      signedIntVectorSum v e = signedIntLatticeTarget v d := by
    constructor
    · rintro ⟨hm0, hm1⟩
      funext j
      have hd := hdiff j
      have hmj : m j = 0 := by
        fin_cases j
        · simpa using hm0
        · simpa using hm1
      rw [hmj] at hd
      omega
    · intro h
      constructor
      · have hd := hdiff 0
        rw [congrFun h 0] at hd
        omega
      · have hd := hdiff 1
        rw [congrFun h 1] at hd
        omega
  by_cases heq : signedIntVectorSum v e = signedIntLatticeTarget v d
  · have hm01 := hm.2 heq
    simp [heq, hm01.1, hm01.2]
    push_cast
    ring
  · have hmnot : ¬(m 0 = 0 ∧ m 1 = 0) := fun h ↦ heq (hm.1 h)
    rcases not_and_or.mp hmnot with hm0 | hm1
    · simp [heq, hm0]
    · simp [heq, hm1]

noncomputable def signedIntAtomProbability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) : ℝ :=
  (∑ e : ι → Bool,
    if signedIntVectorSum v e = signedIntLatticeTarget v d then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card ι

noncomputable def signedIntAtomProbabilityC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) : ℂ :=
  (∑ e : ι → Bool,
    if signedIntVectorSum v e = signedIntLatticeTarget v d then (1 : ℂ) else 0) /
      (2 : ℂ) ^ Fintype.card ι

lemma signedIntAtomProbabilityC_eq_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) :
    signedIntAtomProbabilityC v d = (signedIntAtomProbability v d : ℂ) := by
  unfold signedIntAtomProbabilityC signedIntAtomProbability
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> simp

lemma integral_signedIntCharacteristic_target
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) :
    (∫ x : Fin 2 → ℝ in fourthDualCell,
      signedIntCharacteristic v x *
        Complex.exp (-Complex.I *
          (∑ j : Fin 2, x j * (signedIntLatticeTarget v d j : ℝ)))) =
      (Real.pi ^ 2 : ℂ) * signedIntAtomProbabilityC v d := by
  classical
  let D : ℂ := (2 : ℂ) ^ Fintype.card ι
  let F : (ι → Bool) → (Fin 2 → ℝ) → ℂ := fun e x ↦
    Complex.exp (Complex.I *
      (∑ j : Fin 2, x j *
        ((signedIntVectorSum v e j - signedIntLatticeTarget v d j : ℤ) : ℝ)))
  have hphase (e : ι → Bool) (x : Fin 2 → ℝ) :
      Complex.exp (Complex.I *
          (∑ j : Fin 2, x j * (signedIntVectorSum v e j : ℝ))) *
        Complex.exp (-Complex.I *
          (∑ j : Fin 2, x j * (signedIntLatticeTarget v d j : ℝ))) = F e x := by
    dsimp [F]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    simp only [Fin.sum_univ_two]
    ring
  have hi (e : ι → Bool) : IntegrableOn (F e) fourthDualCell volume := by
    apply integrableOn_cexp_fin_two_linear
  have hpoint (x : Fin 2 → ℝ) :
      signedIntCharacteristic v x *
          Complex.exp (-Complex.I *
            (∑ j : Fin 2, x j * (signedIntLatticeTarget v d j : ℝ))) =
        (∑ e : ι → Bool, F e x) / D := by
    rw [signedIntCharacteristic_eq_average]
    dsimp [D]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply congrArg (fun z : ℂ ↦ z / (2 : ℂ) ^ Fintype.card ι)
    apply Finset.sum_congr rfl
    intro e he
    exact hphase e x
  have hsum :
      (∫ x : Fin 2 → ℝ in fourthDualCell, ∑ e : ι → Bool, F e x) =
        ∑ e : ι → Bool, ∫ x : Fin 2 → ℝ in fourthDualCell, F e x := by
    exact integral_finset_sum Finset.univ (fun e he ↦ hi e)
  calc
    (∫ x : Fin 2 → ℝ in fourthDualCell,
      signedIntCharacteristic v x *
        Complex.exp (-Complex.I *
          (∑ j : Fin 2, x j * (signedIntLatticeTarget v d j : ℝ)))) =
      ∫ x : Fin 2 → ℝ in fourthDualCell, (∑ e : ι → Bool, F e x) / D := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
    _ = (∑ e : ι → Bool, ∫ x : Fin 2 → ℝ in fourthDualCell, F e x) / D := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, hsum]
    _ = (∑ e : ι → Bool,
        if signedIntVectorSum v e = signedIntLatticeTarget v d
          then (Real.pi ^ 2 : ℂ) else 0) / D := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      dsimp [F]
      rw [integral_signedIntVector_character_orthogonality]
      split_ifs <;> norm_num
    _ = (Real.pi ^ 2 : ℂ) * signedIntAtomProbabilityC v d := by
      unfold signedIntAtomProbabilityC
      dsimp [D]
      have hsumif :
          (∑ e : ι → Bool,
            if signedIntVectorSum v e = signedIntLatticeTarget v d
              then (Real.pi ^ 2 : ℂ) else 0) =
          (Real.pi ^ 2 : ℂ) * ∑ e : ι → Bool,
            (if signedIntVectorSum v e = signedIntLatticeTarget v d
              then (1 : ℂ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        split_ifs <;> ring
      rw [hsumif]
      ring

lemma signedIntAtomProbability_fourier_inversion
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin 2 → ℤ) (d : Fin 2 → ℤ) :
    (signedIntAtomProbability v d : ℂ) =
      (1 / Real.pi ^ 2 : ℂ) *
        ∫ x : Fin 2 → ℝ in fourthDualCell,
          signedIntCharacteristic v x *
            Complex.exp (-Complex.I *
              (∑ j : Fin 2, x j * (signedIntLatticeTarget v d j : ℝ))) := by
  rw [integral_signedIntCharacteristic_target]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  exact (signedIntAtomProbabilityC_eq_real v d).symm

end

/-! ### Upstream module `Research/FourthLatticeLocalLimit.lean` -/

section
open _root_.MeasureTheory

/-- Integer coefficient vectors for the old fourth-integrated sum and its one-step increment. -/
def fourthSignedIntegerVector (k : ℕ) : Option (Fin (k + 1)) → Fin 2 → ℤ
  | none, j => if j = 0 then 0 else 1
  | some q, j => if j = 0 then fourthIntegerA q else fourthIntegerB q

lemma fourthSignedIntegerVector_phase (k : ℕ) (x : Fin 2 → ℝ)
    (i : Option (Fin (k + 1))) :
    (∑ j : Fin 2, x j * (fourthSignedIntegerVector k i j : ℝ)) =
      fourthOriginalPhase k (x 0) (x 1) i := by
  cases i with
  | none =>
      simp [fourthSignedIntegerVector, fourthOriginalPhase, Fin.sum_univ_two]
  | some q =>
      simp [fourthSignedIntegerVector, fourthOriginalPhase, Fin.sum_univ_two,
        fourthIntegerA, fourthIntegerB, fourthCoefficientA, fourthCoefficientB]

lemma signedIntCharacteristic_fourthSignedIntegerVector (k : ℕ) (x : Fin 2 → ℝ) :
    signedIntCharacteristic (fourthSignedIntegerVector k) x =
      (fourthOriginalCharacteristicProduct k (x 0) (x 1) : ℂ) := by
  unfold signedIntCharacteristic fourthOriginalCharacteristicProduct
  push_cast
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  exact_mod_cast fourthSignedIntegerVector_phase k x i

noncomputable def fourthLatticeAtomProbability (k : ℕ) (d : Fin 2 → ℤ) : ℝ :=
  signedIntAtomProbability (fourthSignedIntegerVector k) d

noncomputable def fourthGaussianCellAtom (k : ℕ) (d : Fin 2 → ℤ) : ℂ :=
  (1 / Real.pi ^ 2 : ℂ) *
    ∫ x : Fin 2 → ℝ in fourthDualCell,
      (Real.exp (-(fourthWhiteningRadiusSq k x) / 2) : ℂ) *
        Complex.exp (-Complex.I *
          (∑ j : Fin 2, x j *
            (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ)))

lemma fourthLatticeAtomProbability_fourier_inversion (k : ℕ) (d : Fin 2 → ℤ) :
    (fourthLatticeAtomProbability k d : ℂ) =
      (1 / Real.pi ^ 2 : ℂ) *
        ∫ x : Fin 2 → ℝ in fourthDualCell,
          (fourthOriginalCharacteristicProduct k (x 0) (x 1) : ℂ) *
            Complex.exp (-Complex.I *
              (∑ j : Fin 2, x j *
                (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ))) := by
  unfold fourthLatticeAtomProbability
  rw [signedIntAtomProbability_fourier_inversion]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [signedIntCharacteristic_fourthSignedIntegerVector]

/-- The explicit right side of F-086. -/
noncomputable def fourthFourierL1ErrorBound (N : ℕ) : ℝ :=
  (6144 / (N + 2 + 1 : ℝ)) * (Real.sqrt (fourthDet (N + 2)))⁻¹ *
      (Real.pi / (1 / (2 * Real.pi ^ 2))) +
    (Real.pi ^ 2 * fourthMacroscopicDecay N +
      Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
        ((Real.sqrt (fourthDet (N + 2)))⁻¹ *
          (Real.pi / (fourthGlobalRadialRate / 2))) +
      Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
        ((Real.sqrt (fourthDet (N + 2)))⁻¹ * (Real.pi / (1 / 4 : ℝ))))

lemma integral_fourthOriginalCharacteristicProduct_full_error_le_bound
    (N : ℕ) (hN : 21 ≤ N) :
    (∫ x in fourthDualCell,
      |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
        Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)|) ≤
      fourthFourierL1ErrorBound N := by
  exact integral_fourthOriginalCharacteristicProduct_full_error N hN

/-- F-086 and exact lattice inversion give a uniform atomwise comparison with the covariance
Gaussian Fourier integral over the fundamental cell. -/
lemma fourthLatticeAtomProbability_sub_gaussianCellAtom
    (N : ℕ) (hN : 21 ≤ N) (d : Fin 2 → ℤ) :
    ‖(fourthLatticeAtomProbability (N + 2) d : ℂ) -
        fourthGaussianCellAtom (N + 2) d‖ ≤
      (1 / Real.pi ^ 2 : ℝ) * fourthFourierL1ErrorBound N := by
  let phase : (Fin 2 → ℝ) → ℂ := fun x ↦
    Complex.exp (-Complex.I *
      (∑ j : Fin 2, x j *
        (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ)))
  let f : (Fin 2 → ℝ) → ℂ := fun x ↦
    (fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) : ℂ) * phase x
  let g : (Fin 2 → ℝ) → ℂ := fun x ↦
    (Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2) : ℂ) * phase x
  have hphaseCont : Continuous phase := by
    dsimp [phase]
    fun_prop
  have hfCont : Continuous f := by
    dsimp [f]
    exact (Complex.continuous_ofReal.comp
      (continuous_fourthOriginalCharacteristicProduct_pi (N + 2))).mul hphaseCont
  have hgCont : Continuous g := by
    dsimp [g]
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_fourthWhiteningRadiusSq (N + 2)).neg.div_const 2))).mul hphaseCont
  have hf : IntegrableOn f fourthDualCell volume :=
    hfCont.continuousOn.integrableOn_compact isCompact_fourthDualCell
  have hg : IntegrableOn g fourthDualCell volume :=
    hgCont.continuousOn.integrableOn_compact isCompact_fourthDualCell
  have hphase (x : Fin 2 → ℝ) : ‖phase x‖ = 1 := by
    dsimp [phase]
    rw [Complex.norm_exp]
    simp
  rw [fourthLatticeAtomProbability_fourier_inversion]
  unfold fourthGaussianCellAtom
  change ‖(1 / Real.pi ^ 2 : ℂ) * (∫ x in fourthDualCell, f x) -
      (1 / Real.pi ^ 2 : ℂ) * (∫ x in fourthDualCell, g x)‖ ≤ _
  rw [← mul_sub, ← integral_sub hf hg, norm_mul]
  calc
    ‖(1 / Real.pi ^ 2 : ℂ)‖ *
        ‖∫ x in fourthDualCell, f x - g x‖ ≤
      ‖(1 / Real.pi ^ 2 : ℂ)‖ *
        ∫ x in fourthDualCell, ‖f x - g x‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
    _ = (1 / Real.pi ^ 2 : ℝ) *
        ∫ x in fourthDualCell,
          |fourthOriginalCharacteristicProduct (N + 2) (x 0) (x 1) -
            Real.exp (-(fourthWhiteningRadiusSq (N + 2) x) / 2)| := by
      congr 1
      · rw [Complex.norm_div, norm_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      · apply integral_congr_ae
        filter_upwards [] with x
        dsimp [f, g]
        rw [← sub_mul, norm_mul, hphase, mul_one]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 / Real.pi ^ 2 : ℝ) * fourthFourierL1ErrorBound N := by
      exact mul_le_mul_of_nonneg_left
        (integral_fourthOriginalCharacteristicProduct_full_error_le_bound N hN)
        (by positivity)

end

/-! ### Upstream module `Research/FourthGaussianFourier.lean` -/

section
open _root_.MeasureTheory

/-- Primal coordinates dual to the covariance whitening map. -/
noncomputable def fourthPrimalWhitening (k : ℕ) (y : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => y 0 / Real.sqrt (fourthVarianceA k)
  | 1 => (fourthVarianceA k * y 1 - fourthIncrementCovarianceC k * y 0) /
      Real.sqrt (fourthVarianceA k * fourthDet k)

lemma fourthPrimalWhitening_dot_whiteningMatrix (k : ℕ)
    (y x : Fin 2 → ℝ) :
    (∑ j : Fin 2, fourthPrimalWhitening k y j *
      ((fourthWhiteningMatrix k).mulVec x j)) =
      ∑ j : Fin 2, y j * x j := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    fourthWhiteningMatrix_mulVec_zero, fourthWhiteningMatrix_mulVec_one]
  simp only [fourthPrimalWhitening]
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hsA : Real.sqrt (fourthVarianceA k) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hsD : Real.sqrt (fourthDet k) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  rw [Real.sqrt_mul hA.le (fourthDet k)]
  field_simp
  rw [Real.sq_sqrt hA.le]
  ring

lemma integral_standardGaussian_fourier_fin_two (w : Fin 2 → ℝ) :
    (∫ u : Fin 2 → ℝ,
      (Real.exp (-(u 0 ^ 2 + u 1 ^ 2) / 2) : ℂ) *
        Complex.exp (-Complex.I * (∑ j : Fin 2, w j * u j))) =
      (2 * Real.pi : ℂ) *
        Complex.exp (-(∑ j : Fin 2, w j ^ 2) / 2) := by
  let b : ℂ := 1 / 2
  let c : Fin 2 → ℂ := fun j ↦ -Complex.I * (w j : ℂ)
  have hb : 0 < b.re := by norm_num [b]
  have hformula := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin 2) hb c
  have hpoint (u : Fin 2 → ℝ) :
      (Real.exp (-(u 0 ^ 2 + u 1 ^ 2) / 2) : ℂ) *
          Complex.exp (-Complex.I * (∑ j : Fin 2, w j * u j)) =
        Complex.exp (-b * ∑ j : Fin 2, (u j : ℂ) ^ 2 +
          ∑ j : Fin 2, c j * u j) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Fin.sum_univ_two]
    dsimp [b, c]
    push_cast
    ring
  rw [show (∫ u : Fin 2 → ℝ,
      (Real.exp (-(u 0 ^ 2 + u 1 ^ 2) / 2) : ℂ) *
        Complex.exp (-Complex.I * (∑ j : Fin 2, w j * u j))) =
      ∫ u : Fin 2 → ℝ, Complex.exp (-b * ∑ j : Fin 2, (u j : ℂ) ^ 2 +
        ∑ j : Fin 2, c j * u j) by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint]
  rw [hformula]
  simp only [Fintype.card_fin]
  have hp : (Real.pi : ℂ) / b = 2 * Real.pi := by
    dsimp [b]
    push_cast
    ring
  rw [hp]
  norm_num
  congr 1
  dsimp [b, c]
  push_cast
  simp [mul_pow, Complex.I_sq]
  ring

/-- The full-plane Gaussian Fourier coefficient associated with a primal lattice point. -/
noncomputable def fourthGaussianFullAtom (k : ℕ) (y : Fin 2 → ℝ) : ℝ :=
  (2 / (Real.pi * Real.sqrt (fourthDet k))) *
    Real.exp (-(∑ j : Fin 2, fourthPrimalWhitening k y j ^ 2) / 2)

lemma fourthGaussianFullAtom_fourier (k : ℕ) (y : Fin 2 → ℝ) :
    (fourthGaussianFullAtom k y : ℂ) =
      (1 / Real.pi ^ 2 : ℂ) *
        ∫ x : Fin 2 → ℝ,
          (Real.exp (-(fourthWhiteningRadiusSq k x) / 2) : ℂ) *
            Complex.exp (-Complex.I * (∑ j : Fin 2, x j * y j)) := by
  let M := fourthWhiteningMatrix k
  let w := fourthPrimalWhitening k y
  let f : (Fin 2 → ℝ) → ℂ := fun u ↦
    (Real.exp (-(u 0 ^ 2 + u 1 ^ 2) / 2) : ℂ) *
      Complex.exp (-Complex.I * (∑ j : Fin 2, w j * u j))
  have hM := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (fourthWhiteningMatrix_det_ne_zero k)
  have hmeas : AEMeasurable (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable.aemeasurable
  have hf : AEStronglyMeasurable f
      (Measure.map (Matrix.toLin' M : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume) := by
    dsimp [f, w]
    fun_prop
  have hmap := integral_map hmeas hf
  rw [hM, integral_smul_measure] at hmap
  have hdet : M.det = Real.sqrt (fourthDet k) := fourthWhiteningMatrix_det k
  have hsD : 0 < Real.sqrt (fourthDet k) := Real.sqrt_pos.2 (fourthDet_pos k)
  have hfactor : (ENNReal.ofReal |M.det⁻¹|).toReal =
      (Real.sqrt (fourthDet k))⁻¹ := by
    rw [hdet, abs_of_pos (inv_pos.mpr hsD), ENNReal.toReal_ofReal]
    exact (inv_pos.mpr hsD).le
  rw [hfactor, integral_standardGaussian_fourier_fin_two w] at hmap
  have hcomp (x : Fin 2 → ℝ) :
      f ((Matrix.toLin' M) x) =
        (Real.exp (-(fourthWhiteningRadiusSq k x) / 2) : ℂ) *
          Complex.exp (-Complex.I * (∑ j : Fin 2, x j * y j)) := by
    dsimp [f, w, M, Matrix.toLin'_apply, fourthWhiteningRadiusSq]
    rw [fourthPrimalWhitening_dot_whiteningMatrix]
    have hdot : (∑ j : Fin 2, y j * x j) = ∑ j : Fin 2, x j * y j := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hdot]
  rw [show (∫ x : Fin 2 → ℝ,
      (Real.exp (-(fourthWhiteningRadiusSq k x) / 2) : ℂ) *
        Complex.exp (-Complex.I * (∑ j : Fin 2, x j * y j))) =
      ∫ x : Fin 2 → ℝ, f ((Matrix.toLin' M) x) by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (hcomp x).symm]
  rw [← hmap]
  unfold fourthGaussianFullAtom
  dsimp [w]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsDC : (Real.sqrt (fourthDet k) : ℂ) ≠ 0 := by exact_mod_cast hsD.ne'
  field_simp

/-- Completing the square in the first coordinate gives a lower bound by the residual variance
in the increment direction. -/
lemma fourthWhiteningRadiusSq_ge_det_div_A_mul_sq_one (k : ℕ) (x : Fin 2 → ℝ) :
    fourthDet k / fourthVarianceA k * x 1 ^ 2 ≤ fourthWhiteningRadiusSq k x := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hsq : 0 ≤ fourthVarianceA k *
      (x 0 + fourthIncrementCovarianceC k / fourthVarianceA k * x 1) ^ 2 := by
    positivity
  calc
    fourthDet k / fourthVarianceA k * x 1 ^ 2 ≤
        fourthDet k / fourthVarianceA k * x 1 ^ 2 +
          fourthVarianceA k *
            (x 0 + fourthIncrementCovarianceC k / fourthVarianceA k * x 1) ^ 2 :=
      le_add_of_nonneg_right hsq
    _ = fourthWhiteningRadiusSq k x := by
      rw [fourthWhiteningRadiusSq_eq_original_sq_sum,
        fourthOriginalPhase_sq_sum]
      unfold fourthDet
      field_simp
      ring

/-- Completing the square in the second coordinate gives the symmetric residual lower bound. -/
lemma fourthWhiteningRadiusSq_ge_det_div_B_mul_sq_zero (k : ℕ) (x : Fin 2 → ℝ) :
    fourthDet k / fourthIncrementVarianceB k * x 0 ^ 2 ≤
      fourthWhiteningRadiusSq k x := by
  have hB : 0 < fourthIncrementVarianceB k := by
    unfold fourthIncrementVarianceB
    positivity
  have hsq : 0 ≤ fourthIncrementVarianceB k *
      (x 1 + fourthIncrementCovarianceC k / fourthIncrementVarianceB k * x 0) ^ 2 := by
    positivity
  calc
    fourthDet k / fourthIncrementVarianceB k * x 0 ^ 2 ≤
        fourthDet k / fourthIncrementVarianceB k * x 0 ^ 2 +
          fourthIncrementVarianceB k *
            (x 1 + fourthIncrementCovarianceC k / fourthIncrementVarianceB k * x 0) ^ 2 :=
      le_add_of_nonneg_right hsq
    _ = fourthWhiteningRadiusSq k x := by
      rw [fourthWhiteningRadiusSq_eq_original_sq_sum,
        fourthOriginalPhase_sq_sum]
      unfold fourthDet
      field_simp
      ring

noncomputable def fourthDualGaussianEscapeRadius (k : ℕ) : ℝ :=
  (fourthDet k / (fourthVarianceA k + fourthIncrementVarianceB k)) *
    (Real.pi ^ 2 / 4)

lemma fourthDualGaussianEscapeRadius_le_of_not_mem (k : ℕ) (x : Fin 2 → ℝ)
    (hx : x ∉ fourthDualCell) :
    fourthDualGaussianEscapeRadius k ≤ fourthWhiteningRadiusSq k x := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hB : 0 < fourthIncrementVarianceB k := by
    unfold fourthIncrementVarianceB
    positivity
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hden : 0 < fourthVarianceA k + fourthIncrementVarianceB k := by positivity
  rw [mem_fourthDualCell_iff, not_and_or] at hx
  rcases hx with hx | hx
  · have habs : Real.pi / 2 < |x 0| := lt_of_not_ge hx
    have hsq0 : (Real.pi / 2) ^ 2 ≤ |x 0| ^ 2 :=
      (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 habs.le
    have hsq : (Real.pi / 2) ^ 2 ≤ x 0 ^ 2 := by
      simpa only [sq_abs] using hsq0
    have hfrac : fourthDet k /
        (fourthVarianceA k + fourthIncrementVarianceB k) ≤
        fourthDet k / fourthIncrementVarianceB k := by
      apply (div_le_div_iff₀ hden hB).2
      nlinarith
    calc
      fourthDualGaussianEscapeRadius k =
          (fourthDet k / (fourthVarianceA k + fourthIncrementVarianceB k)) *
            (Real.pi / 2) ^ 2 := by
        unfold fourthDualGaussianEscapeRadius
        ring
      _ ≤ (fourthDet k / fourthIncrementVarianceB k) * x 0 ^ 2 := by
        exact mul_le_mul hfrac hsq (by positivity) (by positivity)
      _ ≤ fourthWhiteningRadiusSq k x :=
        fourthWhiteningRadiusSq_ge_det_div_B_mul_sq_zero k x
  · have habs : Real.pi / 2 < |x 1| := lt_of_not_ge hx
    have hsq0 : (Real.pi / 2) ^ 2 ≤ |x 1| ^ 2 :=
      (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 habs.le
    have hsq : (Real.pi / 2) ^ 2 ≤ x 1 ^ 2 := by
      simpa only [sq_abs] using hsq0
    have hfrac : fourthDet k /
        (fourthVarianceA k + fourthIncrementVarianceB k) ≤
        fourthDet k / fourthVarianceA k := by
      apply (div_le_div_iff₀ hden hA).2
      nlinarith
    calc
      fourthDualGaussianEscapeRadius k =
          (fourthDet k / (fourthVarianceA k + fourthIncrementVarianceB k)) *
            (Real.pi / 2) ^ 2 := by
        unfold fourthDualGaussianEscapeRadius
        ring
      _ ≤ (fourthDet k / fourthVarianceA k) * x 1 ^ 2 := by
        exact mul_le_mul hfrac hsq (by positivity) (by positivity)
      _ ≤ fourthWhiteningRadiusSq k x :=
        fourthWhiteningRadiusSq_ge_det_div_A_mul_sq_one k x

/-- The covariance Gaussian has an exponentially small Fourier tail outside the fundamental
lattice cell. -/
lemma integral_fourthGaussian_compl_dualCell (k : ℕ) :
    (∫ x in fourthDualCellᶜ,
      Real.exp (-(fourthWhiteningRadiusSq k x) / 2)) ≤
      Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius k) *
        ((Real.sqrt (fourthDet k))⁻¹ * (Real.pi / (1 / 4 : ℝ))) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦
    Real.exp (-(fourthWhiteningRadiusSq k x) / 2)
  let C : ℝ := Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius k)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦
    C * Real.exp (-(1 / 4 : ℝ) * fourthWhiteningRadiusSq k x)
  have hs : MeasurableSet fourthDualCellᶜ := measurableSet_fourthDualCell.compl
  have hgfull : Integrable g :=
    (integrable_fourthWhiteningMatrix_gaussian k (1 / 4) (by norm_num)).const_mul C
  have hfg : ∀ x ∈ fourthDualCellᶜ, f x ≤ g x := by
    intro x hx
    dsimp [f, g, C]
    have ht := exp_neg_mul_radius_tail (b := (1 / 2 : ℝ))
      (R := fourthDualGaussianEscapeRadius k) (by norm_num)
      (fourthDualGaussianEscapeRadius_le_of_not_mem k x hx)
    convert ht using 1 <;> ring
  have hfmeas : AEStronglyMeasurable f (volume.restrict fourthDualCellᶜ) := by
    apply Continuous.aestronglyMeasurable
    dsimp [f]
    exact Real.continuous_exp.comp
      ((continuous_fourthWhiteningRadiusSq k).neg.div_const 2)
  have hf : IntegrableOn f fourthDualCellᶜ volume := by
    apply hgfull.integrableOn.mono' hfmeas
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hfg x hx
  calc
    (∫ x in fourthDualCellᶜ,
      Real.exp (-(fourthWhiteningRadiusSq k x) / 2)) = ∫ x in fourthDualCellᶜ, f x := rfl
    _ ≤ ∫ x in fourthDualCellᶜ, g x := setIntegral_mono_on hf hgfull.integrableOn hs hfg
    _ ≤ ∫ x, g x := setIntegral_le_integral hgfull
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = C * ((Real.sqrt (fourthDet k))⁻¹ * (Real.pi / (1 / 4 : ℝ))) := by
      rw [show (∫ x, g x) = C * ∫ x : Fin 2 → ℝ,
          Real.exp (-(1 / 4 : ℝ) * fourthWhiteningRadiusSq k x) by
        exact integral_const_mul C _]
      rw [show (∫ x : Fin 2 → ℝ,
          Real.exp (-(1 / 4 : ℝ) * fourthWhiteningRadiusSq k x)) =
          (Real.sqrt (fourthDet k))⁻¹ * (Real.pi / (1 / 4 : ℝ)) by
        simpa [fourthWhiteningRadiusSq] using
          integral_fourthWhiteningMatrix_gaussian k (1 / 4) (by norm_num)]
    _ = _ := rfl

noncomputable def fourthGaussianFourierTailBound (k : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) *
    (Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius k) *
      ((Real.sqrt (fourthDet k))⁻¹ * (Real.pi / (1 / 4 : ℝ))))

lemma fourthGaussianCellAtom_sub_fullAtom (k : ℕ) (d : Fin 2 → ℤ) :
    ‖fourthGaussianCellAtom k d -
        (fourthGaussianFullAtom k
          (fun j ↦ (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ)) : ℂ)‖ ≤
      fourthGaussianFourierTailBound k := by
  let y : Fin 2 → ℝ := fun j ↦
    (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ)
  let h : (Fin 2 → ℝ) → ℂ := fun x ↦
    (Real.exp (-(fourthWhiteningRadiusSq k x) / 2) : ℂ) *
      Complex.exp (-Complex.I * (∑ j : Fin 2, x j * y j))
  have hhCont : Continuous h := by
    dsimp [h, y]
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_fourthWhiteningRadiusSq k).neg.div_const 2))).mul (by fun_prop)
  have hnorm (x : Fin 2 → ℝ) :
      ‖h x‖ = Real.exp (-(fourthWhiteningRadiusSq k x) / 2) := by
    dsimp [h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp]
    simp
  have hnormInt : Integrable (fun x ↦ ‖h x‖) := by
    apply (integrable_fourthWhiteningMatrix_gaussian k (1 / 2) (by norm_num)).congr
    filter_upwards [] with x
    rw [hnorm]
    congr 1
    ring
  have hh : Integrable h :=
    (integrable_norm_iff hhCont.aestronglyMeasurable).mp hnormInt
  have hsplit := integral_add_compl measurableSet_fourthDualCell hh
  rw [fourthGaussianFullAtom_fourier]
  unfold fourthGaussianCellAtom
  change ‖(1 / Real.pi ^ 2 : ℂ) * (∫ x in fourthDualCell, h x) -
      (1 / Real.pi ^ 2 : ℂ) * (∫ x, h x)‖ ≤ _
  have heq :
      (1 / Real.pi ^ 2 : ℂ) * (∫ x in fourthDualCell, h x) -
        (1 / Real.pi ^ 2 : ℂ) * (∫ x, h x) =
      -((1 / Real.pi ^ 2 : ℂ) * (∫ x in fourthDualCellᶜ, h x)) := by
    rw [← hsplit]
    ring
  rw [heq, norm_neg, norm_mul]
  calc
    ‖(1 / Real.pi ^ 2 : ℂ)‖ * ‖∫ x in fourthDualCellᶜ, h x‖ ≤
        (1 / Real.pi ^ 2 : ℝ) *
          ∫ x in fourthDualCellᶜ,
            Real.exp (-(fourthWhiteningRadiusSq k x) / 2) := by
      have hc : ‖(1 / Real.pi ^ 2 : ℂ)‖ = (1 / Real.pi ^ 2 : ℝ) := by
        rw [Complex.norm_div, norm_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        ‖∫ x in fourthDualCellᶜ, h x‖ ≤ ∫ x in fourthDualCellᶜ, ‖h x‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ x in fourthDualCellᶜ,
            Real.exp (-(fourthWhiteningRadiusSq k x) / 2) := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hnorm x
    _ ≤ (1 / Real.pi ^ 2 : ℝ) *
        (Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius k) *
          ((Real.sqrt (fourthDet k))⁻¹ * (Real.pi / (1 / 4 : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (integral_fourthGaussian_compl_dualCell k)
        (by positivity)
    _ = fourthGaussianFourierTailBound k := rfl

/-- Uniform full-plane Gaussian local limit at every point of the affine support lattice. -/
lemma fourthLatticeAtomProbability_sub_gaussianFullAtom
    (N : ℕ) (hN : 21 ≤ N) (d : Fin 2 → ℤ) :
    ‖(fourthLatticeAtomProbability (N + 2) d : ℂ) -
        (fourthGaussianFullAtom (N + 2)
          (fun j ↦ (signedIntLatticeTarget
            (fourthSignedIntegerVector (N + 2)) d j : ℝ)) : ℂ)‖ ≤
      (1 / Real.pi ^ 2 : ℝ) * fourthFourierL1ErrorBound N +
        fourthGaussianFourierTailBound (N + 2) := by
  calc
    ‖(fourthLatticeAtomProbability (N + 2) d : ℂ) -
        (fourthGaussianFullAtom (N + 2)
          (fun j ↦ (signedIntLatticeTarget
            (fourthSignedIntegerVector (N + 2)) d j : ℝ)) : ℂ)‖ ≤
      ‖(fourthLatticeAtomProbability (N + 2) d : ℂ) -
          fourthGaussianCellAtom (N + 2) d‖ +
        ‖fourthGaussianCellAtom (N + 2) d -
          (fourthGaussianFullAtom (N + 2)
            (fun j ↦ (signedIntLatticeTarget
              (fourthSignedIntegerVector (N + 2)) d j : ℝ)) : ℂ)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle
          (fourthLatticeAtomProbability (N + 2) d : ℂ)
          (fourthGaussianCellAtom (N + 2) d)
          (fourthGaussianFullAtom (N + 2)
            (fun j ↦ (signedIntLatticeTarget
              (fourthSignedIntegerVector (N + 2)) d j : ℝ)) : ℂ)
    _ ≤ (1 / Real.pi ^ 2 : ℝ) * fourthFourierL1ErrorBound N +
        fourthGaussianFourierTailBound (N + 2) :=
      add_le_add (fourthLatticeAtomProbability_sub_gaussianCellAtom N hN d)
        (fourthGaussianCellAtom_sub_fullAtom (N + 2) d)

end

/-! ### Upstream module `Research/FourthCrossingLattice.lean` -/

section

noncomputable local instance fourthCrossingLatticeDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def fourthSignedPair (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) : Fin 2 → ℤ :=
  signedIntVectorSum (fourthSignedIntegerVector k) e

noncomputable def fourthSignedLatticeParameter (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) : Fin 2 → ℤ :=
  fun j ↦ -signedIntVectorNegativeSum (fourthSignedIntegerVector k) e j

lemma fourthSignedPair_eq_latticeTarget (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    fourthSignedPair k e =
      signedIntLatticeTarget (fourthSignedIntegerVector k)
        (fourthSignedLatticeParameter k e) := by
  funext j
  unfold fourthSignedPair fourthSignedLatticeParameter signedIntLatticeTarget
  rw [signedIntVectorSum_eq_base_sub_two_negative]
  ring

lemma signedIntLatticeTarget_injective {ι : Type*} [Fintype ι]
    (v : ι → Fin 2 → ℤ) :
    Function.Injective (signedIntLatticeTarget v) := by
  intro d₁ d₂ h
  funext j
  have hj := congrFun h j
  unfold signedIntLatticeTarget at hj
  omega

lemma fourthSignedPair_eq_target_iff (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) (d : Fin 2 → ℤ) :
    fourthSignedPair k e = signedIntLatticeTarget (fourthSignedIntegerVector k) d ↔
      fourthSignedLatticeParameter k e = d := by
  rw [fourthSignedPair_eq_latticeTarget]
  exact (signedIntLatticeTarget_injective (fourthSignedIntegerVector k)).eq_iff

noncomputable def fourthAttainableLatticeParameters (k : ℕ) : Finset (Fin 2 → ℤ) :=
  Finset.univ.image (fourthSignedLatticeParameter k)

lemma fourthSignedLatticeParameter_mem (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    fourthSignedLatticeParameter k e ∈ fourthAttainableLatticeParameters k := by
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩

lemma fourthLatticeAtomProbability_eq_fiber (k : ℕ) (d : Fin 2 → ℤ) :
    fourthLatticeAtomProbability k d =
      (∑ e : Option (Fin (k + 1)) → Bool,
        if fourthSignedLatticeParameter k e = d then (1 : ℝ) else 0) /
        (2 : ℝ) ^ Fintype.card (Option (Fin (k + 1))) := by
  unfold fourthLatticeAtomProbability signedIntAtomProbability
  apply congrArg (fun z : ℝ ↦ z / (2 : ℝ) ^ Fintype.card (Option (Fin (k + 1))))
  apply Finset.sum_congr rfl
  intro e he
  change (if fourthSignedPair k e =
      signedIntLatticeTarget (fourthSignedIntegerVector k) d then (1 : ℝ) else 0) = _
  have hiff := fourthSignedPair_eq_target_iff k e d
  by_cases h : fourthSignedLatticeParameter k e = d
  · simp [h, hiff.mpr h]
  · have hn : ¬ fourthSignedPair k e =
        signedIntLatticeTarget (fourthSignedIntegerVector k) d := fun hs ↦ h (hiff.mp hs)
    simp [h, hn]

/-- Crossing predicate in old-sum/increment coordinates. -/
def fourthPairCrossing (y : Fin 2 → ℤ) : Prop :=
  y 0 * (y 0 + y 1) ≤ 0

noncomputable def fourthSignedCrossingProbability (k : ℕ) : ℝ :=
  (∑ e : Option (Fin (k + 1)) → Bool,
    if fourthPairCrossing (fourthSignedPair k e) then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card (Option (Fin (k + 1)))

end

/-! ### Upstream module `Research/GaussianParitySum.lean` -/

lemma gaussian_weight_telescoping_pointwise {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x * Real.exp (-a * x ^ 2) ≤
      Real.exp a / (4 * a) *
        (Real.exp (-a * (x - 1) ^ 2) - Real.exp (-a * (x + 1) ^ 2)) := by
  have hz : 0 ≤ 2 * a * x := by positivity
  have hsinh : 2 * a * x ≤ Real.sinh (2 * a * x) :=
    Real.self_le_sinh_iff.mpr hz
  have hdiff :
      2 * Real.exp (-a * (x ^ 2 + 1)) * Real.sinh (2 * a * x) =
        Real.exp (-a * (x - 1) ^ 2) - Real.exp (-a * (x + 1) ^ 2) := by
    rw [Real.sinh_eq]
    field_simp
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  have hfactor : 0 ≤ Real.exp a / (4 * a) := by positivity
  calc
    x * Real.exp (-a * x ^ 2) =
        Real.exp a / (4 * a) *
          (2 * Real.exp (-a * (x ^ 2 + 1)) * (2 * a * x)) := by
      have hexp : Real.exp a * Real.exp (-a * (x ^ 2 + 1)) =
          Real.exp (-a * x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp' : Real.exp (-(x ^ 2 * a)) =
          Real.exp a * Real.exp (-(a * (x ^ 2 + 1))) := by
        rw [show -(x ^ 2 * a) = -a * x ^ 2 by ring, ← hexp]
        congr 2
        ring
      field_simp
      rw [hexp']
      ring
    _ ≤ Real.exp a / (4 * a) *
        (2 * Real.exp (-a * (x ^ 2 + 1)) * Real.sinh (2 * a * x)) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      exact mul_le_mul_of_nonneg_left hsinh (by positivity)
    _ = _ := by rw [hdiff]

/-- Positive even points on a mesh of width two have the sharp telescoping Gaussian first-moment
bound. -/
lemma sum_even_pos_mul_gaussian_le (a : ℝ) (ha : 0 < a) (M : ℕ) :
    (∑ n ∈ Finset.range M,
      (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2)) ≤
      1 / (4 * a) := by
  let G : ℕ → ℝ := fun n ↦ Real.exp (-a * (2 * n + 1 : ℝ) ^ 2)
  have hpoint (n : ℕ) :
      (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2) ≤
        Real.exp a / (4 * a) * (G n - G (n + 1)) := by
    have h := gaussian_weight_telescoping_pointwise ha
      (show 0 ≤ (2 * (n + 1) : ℝ) by positivity)
    calc
      (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2) ≤
          Real.exp a / (4 * a) *
            (Real.exp (-a * ((2 * (n + 1) : ℝ) - 1) ^ 2) -
              Real.exp (-a * ((2 * (n + 1) : ℝ) + 1) ^ 2)) := h
      _ = Real.exp a / (4 * a) * (G n - G (n + 1)) := by
        congr 2 <;> dsimp [G] <;> congr 1 <;> push_cast <;> ring
  calc
    (∑ n ∈ Finset.range M,
      (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2)) ≤
        ∑ n ∈ Finset.range M,
          Real.exp a / (4 * a) * (G n - G (n + 1)) :=
      Finset.sum_le_sum fun n hn ↦ hpoint n
    _ = Real.exp a / (4 * a) * (G 0 - G M) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ Real.exp a / (4 * a) * G 0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.exp_pos (-a * (2 * M + 1 : ℝ) ^ 2)]
    _ = 1 / (4 * a) := by
      dsimp [G]
      norm_num
      rw [show Real.exp a / (4 * a) * Real.exp (-a) =
          (Real.exp a * Real.exp (-a)) / (4 * a) by ring,
        ← Real.exp_add]
      norm_num

/-- Positive odd points on a mesh of width two have the corresponding bound, differing only by the
harmless factor `exp a`. -/
lemma sum_odd_pos_mul_gaussian_le (a : ℝ) (ha : 0 < a) (M : ℕ) :
    (∑ n ∈ Finset.range M,
      (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2)) ≤
      Real.exp a / (4 * a) := by
  let G : ℕ → ℝ := fun n ↦ Real.exp (-a * (2 * n : ℝ) ^ 2)
  have hpoint (n : ℕ) :
      (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2) ≤
        Real.exp a / (4 * a) * (G n - G (n + 1)) := by
    have h := gaussian_weight_telescoping_pointwise ha
      (show 0 ≤ (2 * n + 1 : ℝ) by positivity)
    calc
      (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2) ≤
          Real.exp a / (4 * a) *
            (Real.exp (-a * ((2 * n + 1 : ℝ) - 1) ^ 2) -
              Real.exp (-a * ((2 * n + 1 : ℝ) + 1) ^ 2)) := h
      _ = Real.exp a / (4 * a) * (G n - G (n + 1)) := by
        congr 2 <;> dsimp [G] <;> congr 1 <;> push_cast <;> ring
  calc
    (∑ n ∈ Finset.range M,
      (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2)) ≤
        ∑ n ∈ Finset.range M,
          Real.exp a / (4 * a) * (G n - G (n + 1)) :=
      Finset.sum_le_sum fun n hn ↦ hpoint n
    _ = Real.exp a / (4 * a) * (G 0 - G M) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ Real.exp a / (4 * a) * G 0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.exp_pos (-a * (2 * M : ℝ) ^ 2)]
    _ = Real.exp a / (4 * a) := by simp [G]

noncomputable def gaussianParityMeshTerm (a : ℝ) (L n : ℕ) : ℝ :=
  |-(L : ℝ) + 2 * n| * Real.exp (-a * (-(L : ℝ) + 2 * n) ^ 2)

noncomputable def gaussianParityMeshFirstMoment (a : ℝ) (L : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (L + 1), gaussianParityMeshTerm a L n

lemma gaussianParityMeshTerm_shift (a : ℝ) (L n : ℕ) :
    gaussianParityMeshTerm a (L + 2) (n + 1) = gaussianParityMeshTerm a L n := by
  unfold gaussianParityMeshTerm
  have hv : -((L + 2 : ℕ) : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) =
      -(L : ℝ) + 2 * n := by push_cast; ring
  rw [hv]

lemma gaussianParityMeshTerm_left (a : ℝ) (L : ℕ) :
    gaussianParityMeshTerm a (L + 2) 0 =
      (L + 2 : ℝ) * Real.exp (-a * (L + 2 : ℝ) ^ 2) := by
  unfold gaussianParityMeshTerm
  have hv : -((L + 2 : ℕ) : ℝ) + 2 * (0 : ℕ) = -(L + 2 : ℝ) := by
    push_cast
    ring
  rw [hv, abs_neg, abs_of_nonneg (by positivity)]
  congr 1
  ring

lemma gaussianParityMeshTerm_right (a : ℝ) (L : ℕ) :
    gaussianParityMeshTerm a (L + 2) (L + 2) =
      (L + 2 : ℝ) * Real.exp (-a * (L + 2 : ℝ) ^ 2) := by
  unfold gaussianParityMeshTerm
  have hv : -((L + 2 : ℕ) : ℝ) + 2 * ((L + 2 : ℕ) : ℝ) = (L + 2 : ℝ) := by
    push_cast
    ring
  rw [hv, abs_of_nonneg (by positivity)]

lemma gaussianParityMeshFirstMoment_add_two (a : ℝ) (L : ℕ) :
    gaussianParityMeshFirstMoment a (L + 2) =
      gaussianParityMeshFirstMoment a L +
        2 * (L + 2 : ℝ) * Real.exp (-a * (L + 2 : ℝ) ^ 2) := by
  unfold gaussianParityMeshFirstMoment
  rw [show L + 2 + 1 = (L + 2) + 1 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ]
  rw [show (∑ n ∈ Finset.range (L + 1),
      gaussianParityMeshTerm a (L + 2) (n + 1)) =
      ∑ n ∈ Finset.range (L + 1), gaussianParityMeshTerm a L n by
    apply Finset.sum_congr rfl
    intro n hn
    exact gaussianParityMeshTerm_shift a L n]
  rw [gaussianParityMeshTerm_left, gaussianParityMeshTerm_right]
  ring

lemma gaussianParityMeshFirstMoment_even (a : ℝ) (M : ℕ) :
    gaussianParityMeshFirstMoment a (2 * M) =
      2 * ∑ n ∈ Finset.range M,
        (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2) := by
  induction M with
  | zero => simp [gaussianParityMeshFirstMoment, gaussianParityMeshTerm]
  | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 2 by omega,
        gaussianParityMeshFirstMoment_add_two, ih]
      have heq : ((2 * M : ℕ) : ℝ) + 2 = 2 * (M + 1 : ℝ) := by
        push_cast
        ring
      have hsum := Finset.sum_range_succ
        (fun n : ℕ ↦ (2 * (n + 1) : ℝ) *
          Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2)) M
      rw [hsum, heq]
      ring

lemma gaussianParityMeshFirstMoment_odd (a : ℝ) (M : ℕ) :
    gaussianParityMeshFirstMoment a (2 * M + 1) =
      2 * ∑ n ∈ Finset.range (M + 1),
        (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2) := by
  induction M with
  | zero =>
      norm_num [gaussianParityMeshFirstMoment, gaussianParityMeshTerm,
        Finset.sum_range_succ]
      ring
  | succ M ih =>
      rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega,
        gaussianParityMeshFirstMoment_add_two, ih]
      have heq : ((2 * M + 1 : ℕ) : ℝ) + 2 =
          2 * ((M + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      have hend : 2 * ((((2 * M + 1 : ℕ) : ℝ) + 2) *
          Real.exp (-a * (((2 * M + 1 : ℕ) : ℝ) + 2) ^ 2)) =
          2 * ((2 * ((M + 1 : ℕ) : ℝ) + 1) *
            Real.exp (-a * (2 * ((M + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [heq]
      have hsum := Finset.sum_range_succ
        (fun n : ℕ ↦ (2 * n + 1 : ℝ) *
          Real.exp (-a * (2 * n + 1 : ℝ) ^ 2)) (M + 1)
      rw [hsum]
      linear_combination hend

/-- A complete finite affine parity mesh has Gaussian first moment at most
`exp(a)/(2a)`. -/
lemma gaussianParityMeshFirstMoment_le (a : ℝ) (ha : 0 < a) (L : ℕ) :
    gaussianParityMeshFirstMoment a L ≤ Real.exp a / (2 * a) := by
  rcases Nat.even_or_odd L with ⟨M, hM⟩ | ⟨M, hM⟩
  · rw [show L = 2 * M by omega, gaussianParityMeshFirstMoment_even]
    calc
      2 * (∑ n ∈ Finset.range M,
        (2 * (n + 1) : ℝ) * Real.exp (-a * (2 * (n + 1) : ℝ) ^ 2)) ≤
          2 * (1 / (4 * a)) :=
        mul_le_mul_of_nonneg_left (sum_even_pos_mul_gaussian_le a ha M) (by norm_num)
      _ ≤ Real.exp a / (2 * a) := by
        have he : 1 ≤ Real.exp a := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ha.le
        rw [show 2 * (1 / (4 * a)) = 1 / (2 * a) by field_simp; ring]
        exact div_le_div_of_nonneg_right he (by positivity)
  · rw [show L = 2 * M + 1 by omega, gaussianParityMeshFirstMoment_odd]
    calc
      2 * (∑ n ∈ Finset.range (M + 1),
        (2 * n + 1 : ℝ) * Real.exp (-a * (2 * n + 1 : ℝ) ^ 2)) ≤
          2 * (Real.exp a / (4 * a)) :=
        mul_le_mul_of_nonneg_left (sum_odd_pos_mul_gaussian_le a ha (M + 1)) (by norm_num)
      _ = Real.exp a / (2 * a) := by ring

/-! ### Upstream module `Research/FourthGaussianCrossingSum.lean` -/

lemma fourthPrimalWhitening_sq_sum (k : ℕ) (y : Fin 2 → ℝ) :
    (∑ j : Fin 2, fourthPrimalWhitening k y j ^ 2) =
      (fourthIncrementVarianceB k * y 0 ^ 2 -
          2 * fourthIncrementCovarianceC k * y 0 * y 1 +
          fourthVarianceA k * y 1 ^ 2) / fourthDet k := by
  rw [Fin.sum_univ_two]
  simp only [fourthPrimalWhitening]
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  rw [div_pow, div_pow, Real.sq_sqrt hA.le,
    Real.sq_sqrt (mul_nonneg hA.le hD.le)]
  have hAD : fourthVarianceA k * fourthDet k ≠ 0 :=
    mul_ne_zero hA.ne' hD.ne'
  field_simp [fourthDet, hA.ne', hD.ne', hAD]
  unfold fourthDet
  ring

lemma abs_le_abs_of_crossing {x i : ℝ} (h : x * (x + i) ≤ 0) : |x| ≤ |i| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases hx0 : x = 0
    · subst x
      simp
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hsum : x + i ≤ 0 := by nlinarith
      have hi : i < 0 := by nlinarith
      rw [abs_of_neg hi]
      linarith
  · have hxn : x < 0 := lt_of_not_ge hx
    rw [abs_of_neg hxn]
    have hsum : 0 ≤ x + i := by nlinarith
    have hi : 0 < i := by nlinarith
    rw [abs_of_pos hi]
    linarith

lemma fourthPrimalWhitening_sq_sum_ge_increment (k : ℕ) (y : Fin 2 → ℝ)
    (hcross : y 0 * (y 0 + y 1) ≤ 0) :
    fourthVarianceA k / fourthDet k * y 1 ^ 2 ≤
      ∑ j : Fin 2, fourthPrimalWhitening k y j ^ 2 := by
  have hC : 0 ≤ fourthIncrementCovarianceC k := by
    unfold fourthIncrementCovarianceC
    positivity
  have hB : 0 ≤ fourthIncrementVarianceB k := by
    unfold fourthIncrementVarianceB
    positivity
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hxi : y 0 * y 1 ≤ 0 := by nlinarith [sq_nonneg (y 0)]
  rw [fourthPrimalWhitening_sq_sum]
  apply (le_div_iff₀ hD).2
  field_simp
  nlinarith [sq_nonneg (y 0)]

noncomputable def fourthIncrementGaussianRate (k : ℕ) : ℝ :=
  fourthVarianceA k / (2 * fourthDet k)

lemma fourthIncrementGaussianRate_pos (k : ℕ) :
    0 < fourthIncrementGaussianRate k := by
  unfold fourthIncrementGaussianRate
  exact div_pos (fourthVarianceA_pos' k) (mul_pos (by norm_num) (fourthDet_pos k))

/-- On the crossing wedge, the full Gaussian atom is controlled by the increment coordinate
alone. -/
lemma fourthGaussianFullAtom_crossing_le (k : ℕ) (y : Fin 2 → ℤ)
    (hcross : fourthPairCrossing y) :
    fourthGaussianFullAtom k (fun j ↦ (y j : ℝ)) ≤
      (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        Real.exp (-fourthIncrementGaussianRate k * (y 1 : ℝ) ^ 2) := by
  have hcrossR : (y 0 : ℝ) * ((y 0 : ℝ) + (y 1 : ℝ)) ≤ 0 := by
    exact_mod_cast hcross
  have hq := fourthPrimalWhitening_sq_sum_ge_increment k
    (fun j ↦ (y j : ℝ)) hcrossR
  have hcoef : 0 ≤ 2 / (Real.pi * Real.sqrt (fourthDet k)) := by positivity
  unfold fourthGaussianFullAtom
  apply mul_le_mul_of_nonneg_left _ hcoef
  apply Real.exp_le_exp.mpr
  calc
    -(∑ j : Fin 2, fourthPrimalWhitening k (fun j ↦ (y j : ℝ)) j ^ 2) / 2 ≤
        -(fourthVarianceA k / fourthDet k * (y 1 : ℝ) ^ 2) / 2 := by
      linarith
    _ = -fourthIncrementGaussianRate k * (y 1 : ℝ) ^ 2 := by
      unfold fourthIncrementGaussianRate
      ring

/-- Eventually the determinant-to-variance ratio has the sharp simple upper bound needed for the
Gaussian crossing constant. -/
lemma fourth_sqrtDet_div_varianceA_le (k : ℕ) (hk : 104 ≤ k) :
    Real.sqrt (fourthDet k) / fourthVarianceA k ≤
      (3 : ℝ) / (5 * (k + 1 : ℝ)) := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have hpoly :
      25 * (k + 1 : ℝ) ^ 2 * fourthDet k ≤ 9 * fourthVarianceA k ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hid :
        9 * fourthVarianceA (104 + m) ^ 2 -
          25 * (104 + m + 1 : ℝ) ^ 2 * fourthDet (104 + m) =
        ((m + 105 : ℝ) ^ 2 * (m + 106 : ℝ) ^ 2 *
          (m + 107 : ℝ) ^ 2 * (m + 108 : ℝ) ^ 2 *
          (25 * (m : ℝ) ^ 6 + 13350 * (m : ℝ) ^ 5 +
            2853985 * (m : ℝ) ^ 4 + 305590710 * (m : ℝ) ^ 3 +
            16431352261 * (m : ℝ) ^ 2 + 359466880098 * m +
            325346484096)) / 6350400 := by
      rw [fourthDet, fourth_covariance_determinant_formula,
        fourthVarianceA_formula]
      push_cast
      ring
    have hnonneg : 0 ≤
        ((m + 105 : ℝ) ^ 2 * (m + 106 : ℝ) ^ 2 *
          (m + 107 : ℝ) ^ 2 * (m + 108 : ℝ) ^ 2 *
          (25 * (m : ℝ) ^ 6 + 13350 * (m : ℝ) ^ 5 +
            2853985 * (m : ℝ) ^ 4 + 305590710 * (m : ℝ) ^ 3 +
            16431352261 * (m : ℝ) ^ 2 + 359466880098 * m +
            325346484096)) / 6350400 := by positivity
    push_cast
    linarith
  have hsquare :
      (Real.sqrt (fourthDet k) / fourthVarianceA k) ^ 2 ≤
        ((3 : ℝ) / (5 * (k + 1 : ℝ))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hD.le]
    have hkpos : (0 : ℝ) < k + 1 := by positivity
    field_simp
    nlinarith
  exact (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) hA.le)
    (by positivity)).mp hsquare

/-! ### Upstream module `Research/FourthCrossingTruncation.lean` -/

section

noncomputable local instance fourthCrossingTruncationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def fourthIncrementWeight (k : ℕ) : Option (Fin (k + 1)) → ℝ :=
  fun i ↦ (fourthSignedIntegerVector k i 1 : ℝ)

lemma finiteRademacherRealSum_fourthIncrementWeight (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    finiteRademacherRealSum (fourthIncrementWeight k) e =
      (fourthSignedPair k e 1 : ℝ) := by
  unfold finiteRademacherRealSum fourthIncrementWeight fourthSignedPair signedIntVectorSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [intCast_boolSignInt]

lemma finiteRademacherVariance_fourthIncrementWeight (k : ℕ) :
    finiteRademacherVariance (fourthIncrementWeight k) =
      fourthIncrementVarianceB k := by
  unfold finiteRademacherVariance fourthIncrementWeight fourthIncrementVarianceB
  rw [Fintype.sum_option]
  simp only [fourthSignedIntegerVector]
  norm_num
  calc
    (∑ q : Fin (k + 1), ((fourthIntegerB q : ℤ) : ℝ) ^ 2) =
        ∑ q ∈ Finset.range (k + 1), ((fourthIntegerB q : ℤ) : ℝ) ^ 2 :=
      Fin.sum_univ_eq_sum_range
        (fun q : ℕ ↦ ((fourthIntegerB q : ℤ) : ℝ) ^ 2) (k + 1)
    _ = ∑ q ∈ Finset.range (k + 1),
        (Nat.choose (q + 3) 2 : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [fourthIntegerB]

lemma fourthSignedIncrement_abs_tail (k L : ℕ) :
    finiteRademacherAbsTailProbability (fourthIncrementWeight k) (L : ℝ) ≤
      2 * Real.exp (-((L : ℝ) ^ 2) / (2 * fourthIncrementVarianceB k)) := by
  have hV : 0 < finiteRademacherVariance (fourthIncrementWeight k) := by
    rw [finiteRademacherVariance_fourthIncrementWeight]
    unfold fourthIncrementVarianceB
    positivity
  have h := finiteRademacherAbsTailProbability_le
    (fourthIncrementWeight k) (T := (L : ℝ)) (by positivity) hV
  rw [finiteRademacherVariance_fourthIncrementWeight] at h
  exact h

noncomputable def fourthIncrementL1 (k : ℕ) : ℕ :=
  1 + ∑ q ∈ Finset.range (k + 1), Nat.choose (q + 3) 2

noncomputable def boolNegativeNat (b : Bool) : ℕ := if b then 0 else 1

noncomputable def fourthIncrementNegativeNat (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) : ℕ :=
  boolNegativeNat (e none) +
    ∑ q : Fin (k + 1), Nat.choose (q + 3) 2 * boolNegativeNat (e (some q))

lemma boolNegativeNat_le_one (b : Bool) : boolNegativeNat b ≤ 1 := by
  cases b <;> simp [boolNegativeNat]

lemma fourthIncrementNegativeNat_le (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    fourthIncrementNegativeNat k e ≤ fourthIncrementL1 k := by
  unfold fourthIncrementNegativeNat fourthIncrementL1
  have hconst :
      (∑ q : Fin (k + 1), Nat.choose (q + 3) 2) =
        ∑ q ∈ Finset.range (k + 1), Nat.choose (q + 3) 2 :=
    Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ Nat.choose (q + 3) 2) (k + 1)
  rw [← hconst]
  apply Nat.add_le_add (boolNegativeNat_le_one _)
  apply Finset.sum_le_sum
  intro q hq
  simpa only [Nat.mul_one] using
    Nat.mul_le_mul_left (Nat.choose (q + 3) 2) (boolNegativeNat_le_one (e (some q)))

lemma fourthSignedVectorBase_one (k : ℕ) :
    signedIntVectorBase (fourthSignedIntegerVector k) 1 = (fourthIncrementL1 k : ℤ) := by
  unfold signedIntVectorBase fourthIncrementL1
  rw [Fintype.sum_option]
  simp only [fourthSignedIntegerVector]
  norm_num
  rw [Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

lemma boolNegativeIndicator_eq_nat (b : Bool) :
    boolNegativeIndicator b = (boolNegativeNat b : ℤ) := by
  cases b <;> simp [boolNegativeIndicator, boolNegativeNat]

lemma fourthSignedVectorNegativeSum_one (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    signedIntVectorNegativeSum (fourthSignedIntegerVector k) e 1 =
      (fourthIncrementNegativeNat k e : ℤ) := by
  unfold signedIntVectorNegativeSum fourthIncrementNegativeNat
  rw [Fintype.sum_option]
  simp only [fourthSignedIntegerVector]
  norm_num
  push_cast
  rw [boolNegativeIndicator_eq_nat]
  apply congrArg (fun z : ℤ ↦ (boolNegativeNat (e none) : ℤ) + z)
  apply Finset.sum_congr rfl
  intro q hq
  rw [boolNegativeIndicator_eq_nat]
  push_cast
  simp only [fourthIntegerB]
  ring

lemma fourthSignedPair_one_eq_mesh (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    fourthSignedPair k e 1 =
      (fourthIncrementL1 k : ℤ) - 2 * (fourthIncrementNegativeNat k e : ℤ) := by
  unfold fourthSignedPair
  rw [signedIntVectorSum_eq_base_sub_two_negative,
    fourthSignedVectorBase_one, fourthSignedVectorNegativeSum_one]

noncomputable def fourthIncrementMeshIndex (k : ℕ) (d : Fin 2 → ℤ) : ℕ :=
  ((fourthIncrementL1 k : ℤ) + d 1).toNat

lemma fourthIncrementMeshIndex_parameter (k : ℕ)
    (e : Option (Fin (k + 1)) → Bool) :
    fourthIncrementMeshIndex k (fourthSignedLatticeParameter k e) =
      fourthIncrementL1 k - fourthIncrementNegativeNat k e := by
  unfold fourthIncrementMeshIndex fourthSignedLatticeParameter
  rw [fourthSignedVectorNegativeSum_one]
  have hle := fourthIncrementNegativeNat_le k e
  have hnonneg : 0 ≤ (fourthIncrementL1 k : ℤ) -
      (fourthIncrementNegativeNat k e : ℤ) := by
    apply sub_nonneg.mpr
    exact_mod_cast hle
  rw [show (fourthIncrementL1 k : ℤ) +
      -(fourthIncrementNegativeNat k e : ℤ) =
      (fourthIncrementL1 k : ℤ) - (fourthIncrementNegativeNat k e : ℤ) by ring]
  apply Int.ofNat_injective
  change Int.ofNat ((fourthIncrementL1 k : ℤ) -
      (fourthIncrementNegativeNat k e : ℤ)).toNat =
    Int.ofNat (fourthIncrementL1 k - fourthIncrementNegativeNat k e)
  calc
    Int.ofNat ((fourthIncrementL1 k : ℤ) -
        (fourthIncrementNegativeNat k e : ℤ)).toNat =
      (fourthIncrementL1 k : ℤ) -
        (fourthIncrementNegativeNat k e : ℤ) := Int.toNat_of_nonneg hnonneg
    _ = Int.ofNat (fourthIncrementL1 k - fourthIncrementNegativeNat k e) := by
      exact (Nat.cast_sub hle :
        ((fourthIncrementL1 k - fourthIncrementNegativeNat k e : ℕ) : ℤ) =
          (fourthIncrementL1 k : ℤ) -
            (fourthIncrementNegativeNat k e : ℤ)).symm

lemma fourthIncrementMeshIndex_lt (k : ℕ) (d : Fin 2 → ℤ)
    (hd : d ∈ fourthAttainableLatticeParameters k) :
    fourthIncrementMeshIndex k d < fourthIncrementL1 k + 1 := by
  rw [fourthAttainableLatticeParameters, Finset.mem_image] at hd
  obtain ⟨e, he, rfl⟩ := hd
  rw [fourthIncrementMeshIndex_parameter]
  omega

noncomputable def fourthIncrementMeshValue (k n : ℕ) : ℤ :=
  -(fourthIncrementL1 k : ℤ) + 2 * (n : ℤ)

lemma fourthLatticeTarget_one_eq_mesh_int (k : ℕ) (d : Fin 2 → ℤ)
    (hd : d ∈ fourthAttainableLatticeParameters k) :
    signedIntLatticeTarget (fourthSignedIntegerVector k) d 1 =
      fourthIncrementMeshValue k (fourthIncrementMeshIndex k d) := by
  rw [fourthAttainableLatticeParameters, Finset.mem_image] at hd
  obtain ⟨e, he, rfl⟩ := hd
  rw [← congrFun (fourthSignedPair_eq_latticeTarget k e) 1,
    fourthSignedPair_one_eq_mesh, fourthIncrementMeshIndex_parameter]
  unfold fourthIncrementMeshValue
  have hle := fourthIncrementNegativeNat_le k e
  push_cast
  rw [Nat.cast_sub hle]
  ring

noncomputable def fourthCrossingLatticeParameters (k : ℕ) : Finset (Fin 2 → ℤ) :=
  (fourthAttainableLatticeParameters k).filter fun d ↦
    fourthPairCrossing (signedIntLatticeTarget (fourthSignedIntegerVector k) d)

noncomputable def fourthCrossingLatticeFiber (k n : ℕ) : Finset (Fin 2 → ℤ) :=
  (fourthCrossingLatticeParameters k).filter fun d ↦ fourthIncrementMeshIndex k d = n

noncomputable def crossingFirstCoordinateBox (b i : ℤ) : Finset ℤ :=
  if 0 ≤ i then Finset.Icc ((-i - b) / 2 - 1) ((-b) / 2 + 1)
  else Finset.Icc ((-b) / 2 - 1) ((-i - b) / 2 + 1)

lemma crossing_first_coordinate_linear_bounds {x i : ℤ}
    (hcross : x * (x + i) ≤ 0) :
    (0 ≤ i → -i ≤ x ∧ x ≤ 0) ∧
      (i < 0 → 0 ≤ x ∧ x ≤ -i) := by
  constructor
  · intro hi
    constructor <;> by_contra h <;> push_neg at h <;> nlinarith
  · intro hi
    constructor <;> by_contra h <;> push_neg at h <;> nlinarith

lemma mem_crossingFirstCoordinateBox {b i d x : ℤ}
    (hx : x = b + 2 * d) (hcross : x * (x + i) ≤ 0) :
    d ∈ crossingFirstCoordinateBox b i := by
  have hbounds := crossing_first_coordinate_linear_bounds hcross
  unfold crossingFirstCoordinateBox
  by_cases hi : 0 ≤ i
  · rw [if_pos hi]
    have hxi := hbounds.1 hi
    simp only [Finset.mem_Icc]
    constructor <;> omega
  · rw [if_neg hi]
    have hin : i < 0 := lt_of_not_ge hi
    have hxi := hbounds.2 hin
    simp only [Finset.mem_Icc]
    constructor <;> omega

lemma card_crossingFirstCoordinateBox (b i : ℤ) :
    ((crossingFirstCoordinateBox b i).card : ℝ) ≤ |(i : ℝ)| / 2 + 4 := by
  unfold crossingFirstCoordinateBox
  by_cases hi : 0 ≤ i
  · rw [if_pos hi]
    have hcard :
        (Finset.Icc ((-i - b) / 2 - 1) ((-b) / 2 + 1)).card ≤
          (i / 2 + 4).toNat := by
      rw [Int.card_Icc]
      omega
    have hn : 0 ≤ i / 2 + 4 := by omega
    have hto : (((i / 2 + 4).toNat : ℕ) : ℤ) = i / 2 + 4 :=
      Int.toNat_of_nonneg hn
    have htoR : (((i / 2 + 4).toNat : ℕ) : ℝ) = ((i / 2 + 4 : ℤ) : ℝ) := by
      exact_mod_cast hto
    have hfloorZ : 2 * (i / 2) ≤ i := by omega
    have hfloorCast : ((2 * (i / 2) : ℤ) : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast hfloorZ
    have hfloor : ((i / 2 : ℤ) : ℝ) ≤ (i : ℝ) / 2 := by
      push_cast at hfloorCast
      linarith
    have hiR : 0 ≤ (i : ℝ) := by exact_mod_cast hi
    rw [abs_of_nonneg hiR]
    calc
      (((Finset.Icc ((-i - b) / 2 - 1) ((-b) / 2 + 1)).card : ℕ) : ℝ) ≤
          (((i / 2 + 4).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((i / 2 + 4 : ℤ) : ℝ) := htoR
      _ ≤ (i : ℝ) / 2 + 4 := by push_cast; linarith
  · rw [if_neg hi]
    have hin : i < 0 := lt_of_not_ge hi
    have hcard :
        (Finset.Icc ((-b) / 2 - 1) ((-i - b) / 2 + 1)).card ≤
          ((-i) / 2 + 4).toNat := by
      rw [Int.card_Icc]
      omega
    have hn : 0 ≤ (-i) / 2 + 4 := by omega
    have hto : ((((-i) / 2 + 4).toNat : ℕ) : ℤ) = (-i) / 2 + 4 :=
      Int.toNat_of_nonneg hn
    have htoR : ((((-i) / 2 + 4).toNat : ℕ) : ℝ) = (((-i) / 2 + 4 : ℤ) : ℝ) := by
      exact_mod_cast hto
    have hfloorZ : 2 * ((-i) / 2) ≤ -i := by omega
    have hfloorCast : ((2 * ((-i) / 2) : ℤ) : ℝ) ≤ (-i : ℝ) := by
      exact_mod_cast hfloorZ
    have hfloor : (((-i) / 2 : ℤ) : ℝ) ≤ (-i : ℝ) / 2 := by
      push_cast at hfloorCast
      linarith
    have hiR : (i : ℝ) < 0 := by exact_mod_cast hin
    rw [abs_of_neg hiR]
    calc
      (((Finset.Icc ((-b) / 2 - 1) ((-i - b) / 2 + 1)).card : ℕ) : ℝ) ≤
          ((((-i) / 2 + 4).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((-i) / 2 + 4 : ℤ) : ℝ) := htoR
      _ ≤ -(i : ℝ) / 2 + 4 := by push_cast; linarith

lemma fourthCrossingLatticeFiber_card_le_box (k n : ℕ)
    (hn : n < fourthIncrementL1 k + 1) :
    (fourthCrossingLatticeFiber k n).card ≤
      (crossingFirstCoordinateBox
        (signedIntVectorBase (fourthSignedIntegerVector k) 0)
        (fourthIncrementMeshValue k n)).card := by
  let b := signedIntVectorBase (fourthSignedIntegerVector k) 0
  let i := fourthIncrementMeshValue k n
  let target := signedIntLatticeTarget (fourthSignedIntegerVector k)
  apply Finset.card_le_card_of_injOn (fun d : Fin 2 → ℤ ↦ d 0)
  · intro d hd
    have hdFin : d ∈ fourthCrossingLatticeFiber k n := hd
    rw [fourthCrossingLatticeFiber, Finset.mem_filter] at hdFin
    have hdouter := hdFin.1
    rw [fourthCrossingLatticeParameters, Finset.mem_filter] at hdouter
    have hdatt : d ∈ fourthAttainableLatticeParameters k := hdouter.1
    have hcross : fourthPairCrossing (target d) := hdouter.2
    have hidx : fourthIncrementMeshIndex k d = n := hdFin.2
    have hx : target d 0 = b + 2 * d 0 := by
      dsimp [target, b]
      unfold signedIntLatticeTarget
      ring
    have hi : target d 1 = i := by
      dsimp [i]
      rw [← hidx]
      exact fourthLatticeTarget_one_eq_mesh_int k d hdatt
    dsimp only
    apply mem_crossingFirstCoordinateBox hx
    have hi' : target d 1 = fourthIncrementMeshValue k n := by
      simpa [i] using hi
    rw [← hi']
    exact hcross
  · intro d₁ hd₁ d₂ hd₂ heq
    have hdFin₁ : d₁ ∈ fourthCrossingLatticeFiber k n := hd₁
    have hdFin₂ : d₂ ∈ fourthCrossingLatticeFiber k n := hd₂
    rw [fourthCrossingLatticeFiber, Finset.mem_filter] at hdFin₁ hdFin₂
    have hdouter₁ := hdFin₁.1
    have hdouter₂ := hdFin₂.1
    rw [fourthCrossingLatticeParameters, Finset.mem_filter] at hdouter₁ hdouter₂
    have hdatt₁ : d₁ ∈ fourthAttainableLatticeParameters k := hdouter₁.1
    have hdatt₂ : d₂ ∈ fourthAttainableLatticeParameters k := hdouter₂.1
    have hidx : fourthIncrementMeshIndex k d₁ = fourthIncrementMeshIndex k d₂ := by
      rw [hdFin₁.2, hdFin₂.2]
    apply signedIntLatticeTarget_injective (fourthSignedIntegerVector k)
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · unfold signedIntLatticeTarget
      rw [show d₁ 0 = d₂ 0 by exact heq]
    · rw [fourthLatticeTarget_one_eq_mesh_int k d₁ hdatt₁,
        fourthLatticeTarget_one_eq_mesh_int k d₂ hdatt₂, hidx]

lemma fourthCrossingLatticeFiber_card_real (k n : ℕ)
    (hn : n < fourthIncrementL1 k + 1) :
    ((fourthCrossingLatticeFiber k n).card : ℝ) ≤
      |(fourthIncrementMeshValue k n : ℝ)| / 2 + 4 := by
  calc
    ((fourthCrossingLatticeFiber k n).card : ℝ) ≤
        ((crossingFirstCoordinateBox
          (signedIntVectorBase (fourthSignedIntegerVector k) 0)
          (fourthIncrementMeshValue k n)).card : ℝ) := by
      exact_mod_cast fourthCrossingLatticeFiber_card_le_box k n hn
    _ ≤ |(fourthIncrementMeshValue k n : ℝ)| / 2 + 4 :=
      card_crossingFirstCoordinateBox _ _

end

/-! ### Upstream module `Research/FourthGaussianCrossingMass.lean` -/

section

noncomputable local instance fourthGaussianCrossingMassDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def fourthGaussianCrossingMass (k : ℕ) : ℝ :=
  ∑ d ∈ fourthCrossingLatticeParameters k,
    fourthGaussianFullAtom k (fun j ↦
      (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ))

lemma fourthGaussianFullAtom_nonneg (k : ℕ) (y : Fin 2 → ℝ) :
    0 ≤ fourthGaussianFullAtom k y := by
  unfold fourthGaussianFullAtom
  positivity

lemma fourthGaussianCrossingFiber_sum_le (k n : ℕ)
    (hn : n < fourthIncrementL1 k + 1) :
    (∑ d ∈ fourthCrossingLatticeFiber k n,
      fourthGaussianFullAtom k (fun j ↦
        (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ))) ≤
      (|(fourthIncrementMeshValue k n : ℝ)| / 2 + 4) *
        ((2 / (Real.pi * Real.sqrt (fourthDet k))) *
          Real.exp (-fourthIncrementGaussianRate k *
            (fourthIncrementMeshValue k n : ℝ) ^ 2)) := by
  let target := signedIntLatticeTarget (fourthSignedIntegerVector k)
  let C := (2 / (Real.pi * Real.sqrt (fourthDet k))) *
    Real.exp (-fourthIncrementGaussianRate k *
      (fourthIncrementMeshValue k n : ℝ) ^ 2)
  have hpoint (d : Fin 2 → ℤ) (hd : d ∈ fourthCrossingLatticeFiber k n) :
      fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ)) ≤ C := by
    have hdFin := hd
    rw [fourthCrossingLatticeFiber, Finset.mem_filter] at hdFin
    have hdouter := hdFin.1
    rw [fourthCrossingLatticeParameters, Finset.mem_filter] at hdouter
    have hdatt := hdouter.1
    have hcross := hdouter.2
    have hgauss := fourthGaussianFullAtom_crossing_le k (target d) hcross
    have hi := fourthLatticeTarget_one_eq_mesh_int k d hdatt
    have hi' : target d 1 = fourthIncrementMeshValue k n := by
      change signedIntLatticeTarget (fourthSignedIntegerVector k) d 1 = _
      rw [hi, hdFin.2]
    dsimp [C]
    rw [hi'] at hgauss
    exact hgauss
  calc
    (∑ d ∈ fourthCrossingLatticeFiber k n,
      fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ))) ≤
        ∑ _d ∈ fourthCrossingLatticeFiber k n, C := by
      exact Finset.sum_le_sum fun d hd ↦ hpoint d hd
    _ = ((fourthCrossingLatticeFiber k n).card : ℝ) * C := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (|(fourthIncrementMeshValue k n : ℝ)| / 2 + 4) * C := by
      exact mul_le_mul_of_nonneg_right (fourthCrossingLatticeFiber_card_real k n hn)
        (by dsimp [C]; positivity)
    _ = _ := rfl

/-- The complete lattice Gaussian mass of the crossing wedge is the sharp leading
`sqrt(D)/(πA)` term, up to `exp(A/(2D))`, plus a negligible endpoint-count term. -/
lemma fourthGaussianCrossingMass_le (k : ℕ) :
    fourthGaussianCrossingMass k ≤
      Real.exp (fourthIncrementGaussianRate k) *
          (Real.sqrt (fourthDet k) / (Real.pi * fourthVarianceA k)) +
        8 * (fourthIncrementL1 k + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet k)) := by
  let S := fourthCrossingLatticeParameters k
  let L := fourthIncrementL1 k
  let g : (Fin 2 → ℤ) → ℕ := fourthIncrementMeshIndex k
  let G : (Fin 2 → ℤ) → ℝ := fun d ↦
    fourthGaussianFullAtom k (fun j ↦
      (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ))
  have hmap (d : Fin 2 → ℤ) (hd : d ∈ S) : g d ∈ Finset.range (L + 1) := by
    apply Finset.mem_range.mpr
    dsimp [g, L]
    have hdFin : d ∈ fourthCrossingLatticeParameters k := by
      simpa [S] using hd
    rw [fourthCrossingLatticeParameters, Finset.mem_filter] at hdFin
    exact fourthIncrementMeshIndex_lt k d hdFin.1
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.range (L + 1)) (g := g) hmap G
  have hfiber (n : ℕ) :
      (S.filter fun d ↦ g d = n) = fourthCrossingLatticeFiber k n := by
    ext d
    simp [S, g, fourthCrossingLatticeFiber]
  have hfiberbound (n : ℕ) (hn : n ∈ Finset.range (L + 1)) :
      (∑ d ∈ S with g d = n, G d) ≤
        (|(fourthIncrementMeshValue k n : ℝ)| / 2 + 4) *
          ((2 / (Real.pi * Real.sqrt (fourthDet k))) *
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2)) := by
    rw [hfiber]
    exact fourthGaussianCrossingFiber_sum_le k n (by simpa [L] using Finset.mem_range.mp hn)
  have hsumexp :
      (∑ _n ∈ Finset.range (L + 1),
        Real.exp (-fourthIncrementGaussianRate k *
          (fourthIncrementMeshValue k _n : ℝ) ^ 2)) ≤ (L + 1 : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range (L + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have ha := fourthIncrementGaussianRate_pos k
        nlinarith [sq_nonneg (fourthIncrementMeshValue k n : ℝ)]
      _ = (L + 1 : ℝ) := by simp
  have hmesh :
      (∑ n ∈ Finset.range (L + 1),
        |(fourthIncrementMeshValue k n : ℝ)| *
          Real.exp (-fourthIncrementGaussianRate k *
            (fourthIncrementMeshValue k n : ℝ) ^ 2)) ≤
        Real.exp (fourthIncrementGaussianRate k) /
          (2 * fourthIncrementGaussianRate k) := by
    have heq : (∑ n ∈ Finset.range (L + 1),
        |(fourthIncrementMeshValue k n : ℝ)| *
          Real.exp (-fourthIncrementGaussianRate k *
            (fourthIncrementMeshValue k n : ℝ) ^ 2)) =
        gaussianParityMeshFirstMoment (fourthIncrementGaussianRate k) L := by
      unfold gaussianParityMeshFirstMoment gaussianParityMeshTerm
      apply Finset.sum_congr rfl
      intro n hn
      unfold fourthIncrementMeshValue
      push_cast
      rfl
    rw [heq]
    exact gaussianParityMeshFirstMoment_le _ (fourthIncrementGaussianRate_pos k) L
  unfold fourthGaussianCrossingMass
  change (∑ d ∈ S, G d) ≤ _
  rw [← hpart]
  calc
    (∑ n ∈ Finset.range (L + 1), ∑ d ∈ S with g d = n, G d) ≤
        ∑ n ∈ Finset.range (L + 1),
          (|(fourthIncrementMeshValue k n : ℝ)| / 2 + 4) *
            ((2 / (Real.pi * Real.sqrt (fourthDet k))) *
              Real.exp (-fourthIncrementGaussianRate k *
                (fourthIncrementMeshValue k n : ℝ) ^ 2)) :=
      Finset.sum_le_sum fun n hn ↦ hfiberbound n hn
    _ = (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        ((1 / 2) * (∑ n ∈ Finset.range (L + 1),
          |(fourthIncrementMeshValue k n : ℝ)| *
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2)) +
          4 * (∑ n ∈ Finset.range (L + 1),
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2))) := by
      let C : ℝ := 2 / (Real.pi * Real.sqrt (fourthDet k))
      change (∑ n ∈ Finset.range (L + 1),
        (|(fourthIncrementMeshValue k n : ℝ)| / 2 + 4) *
          (C * Real.exp (-fourthIncrementGaussianRate k *
            (fourthIncrementMeshValue k n : ℝ) ^ 2))) =
        C * ((1 / 2) * (∑ n ∈ Finset.range (L + 1),
          |(fourthIncrementMeshValue k n : ℝ)| *
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2)) +
          4 * (∑ n ∈ Finset.range (L + 1),
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2)))
      rw [mul_add]
      rw [show C * ((1 / 2) * (∑ n ∈ Finset.range (L + 1),
          |(fourthIncrementMeshValue k n : ℝ)| *
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2))) =
          (C / 2) * (∑ n ∈ Finset.range (L + 1),
            |(fourthIncrementMeshValue k n : ℝ)| *
              Real.exp (-fourthIncrementGaussianRate k *
                (fourthIncrementMeshValue k n : ℝ) ^ 2)) by ring,
        Finset.mul_sum]
      rw [show C * (4 * (∑ n ∈ Finset.range (L + 1),
          Real.exp (-fourthIncrementGaussianRate k *
            (fourthIncrementMeshValue k n : ℝ) ^ 2))) =
          (4 * C) * (∑ n ∈ Finset.range (L + 1),
            Real.exp (-fourthIncrementGaussianRate k *
              (fourthIncrementMeshValue k n : ℝ) ^ 2)) by ring,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ ≤ (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        ((1 / 2) * (Real.exp (fourthIncrementGaussianRate k) /
            (2 * fourthIncrementGaussianRate k)) + 4 * (L + 1 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
    _ = Real.exp (fourthIncrementGaussianRate k) *
          (Real.sqrt (fourthDet k) / (Real.pi * fourthVarianceA k)) +
        8 * (L + 1 : ℝ) / (Real.pi * Real.sqrt (fourthDet k)) := by
      unfold fourthIncrementGaussianRate
      have hA : fourthVarianceA k ≠ 0 := (fourthVarianceA_pos' k).ne'
      have hD : fourthDet k ≠ 0 := (fourthDet_pos k).ne'
      have hsD : Real.sqrt (fourthDet k) ≠ 0 :=
        (Real.sqrt_pos.2 (fourthDet_pos k)).ne'
      field_simp
      rw [Real.sq_sqrt (fourthDet_pos k).le]
      ring
    _ = _ := by rfl

end

/-! ### Upstream module `Research/FourthCrossingLocalLimitBound.lean` -/

section

noncomputable local instance fourthCrossingLocalLimitDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def fourthSignedEventProbability (k : ℕ)
    (P : (Fin 2 → ℤ) → Prop) : ℝ :=
  (∑ e : Option (Fin (k + 1)) → Bool,
    if P (fourthSignedPair k e) then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card (Option (Fin (k + 1)))

lemma fourthSignedEventProbability_eq_atom_sum (k : ℕ)
    (P : (Fin 2 → ℤ) → Prop) :
    fourthSignedEventProbability k P =
      ∑ d ∈ fourthAttainableLatticeParameters k,
        if P (signedIntLatticeTarget (fourthSignedIntegerVector k) d)
          then fourthLatticeAtomProbability k d else 0 := by
  let E := Option (Fin (k + 1)) → Bool
  let p : E → (Fin 2 → ℤ) := fourthSignedLatticeParameter k
  let I : E → ℝ := fun e ↦ if P (fourthSignedPair k e) then 1 else 0
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset E))
    (t := fourthAttainableLatticeParameters k)
    (g := p) (fun e he ↦ fourthSignedLatticeParameter_mem k e) I
  have hinner (d : Fin 2 → ℤ) :
      (∑ e ∈ (Finset.univ : Finset E) with p e = d, I e) =
        if P (signedIntLatticeTarget (fourthSignedIntegerVector k) d)
          then (∑ e : E, if p e = d then (1 : ℝ) else 0) else 0 := by
    by_cases hd : P (signedIntLatticeTarget (fourthSignedIntegerVector k) d)
    · rw [if_pos hd]
      calc
        (∑ e ∈ (Finset.univ : Finset E) with p e = d, I e) =
            ∑ e ∈ (Finset.univ : Finset E) with p e = d, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hpair : fourthSignedPair k e =
              signedIntLatticeTarget (fourthSignedIntegerVector k) d := by
            rw [fourthSignedPair_eq_latticeTarget]
            exact congrArg (signedIntLatticeTarget (fourthSignedIntegerVector k)) he
          simp [I, hpair, hd]
        _ = ∑ e : E, if p e = d then (1 : ℝ) else 0 :=
          Finset.sum_filter (fun e : E ↦ p e = d) (fun _e ↦ (1 : ℝ))
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hpair : fourthSignedPair k e =
          signedIntLatticeTarget (fourthSignedIntegerVector k) d := by
        rw [fourthSignedPair_eq_latticeTarget]
        exact congrArg (signedIntLatticeTarget (fourthSignedIntegerVector k)) he
      simp [I, hpair, hd]
  unfold fourthSignedEventProbability
  rw [show (∑ e : Option (Fin (k + 1)) → Bool,
      if P (fourthSignedPair k e) then (1 : ℝ) else 0) = ∑ e : E, I e by rfl]
  rw [← hfiber, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hinner]
  by_cases hP : P (signedIntLatticeTarget (fourthSignedIntegerVector k) d)
  · rw [if_pos hP, if_pos hP, fourthLatticeAtomProbability_eq_fiber]
  · rw [if_neg hP, if_neg hP, zero_div]

noncomputable def fourthCentralCrossingLatticeParameters (k L : ℕ) :
    Finset (Fin 2 → ℤ) :=
  (fourthCrossingLatticeParameters k).filter fun d ↦
    |(signedIntLatticeTarget (fourthSignedIntegerVector k) d 1 : ℝ)| < (L : ℝ)

lemma fourthCentralCrossingLatticeParameters_card (k L : ℕ) :
    (fourthCentralCrossingLatticeParameters k L).card ≤ (2 * L + 1) ^ 2 := by
  let target := signedIntLatticeTarget (fourthSignedIntegerVector k)
  let box := (Finset.Icc (-(L : ℤ)) (L : ℤ)).product
    (Finset.Icc (-(L : ℤ)) (L : ℤ))
  let f : (Fin 2 → ℤ) → ℤ × ℤ := fun d ↦ (target d 0, target d 1)
  have hmap : Set.MapsTo f (fourthCentralCrossingLatticeParameters k L) box := by
    intro d hd
    have hdFin : d ∈ fourthCentralCrossingLatticeParameters k L := hd
    rw [fourthCentralCrossingLatticeParameters, Finset.mem_filter] at hdFin
    have hdCross := hdFin.1
    rw [fourthCrossingLatticeParameters, Finset.mem_filter] at hdCross
    have hcross : fourthPairCrossing (target d) := hdCross.2
    have hcrossR : (target d 0 : ℝ) * ((target d 0 : ℝ) + (target d 1 : ℝ)) ≤ 0 := by
      exact_mod_cast hcross
    have hdom := abs_le_abs_of_crossing hcrossR
    have h1 : |(target d 1 : ℝ)| < (L : ℝ) := by
      simpa [target] using hdFin.2
    have h0 : |(target d 0 : ℝ)| < (L : ℝ) := lt_of_le_of_lt hdom h1
    have bounds (z : ℤ) (hz : |(z : ℝ)| < (L : ℝ)) :
        -(L : ℤ) ≤ z ∧ z ≤ (L : ℤ) := by
      have hb := abs_lt.mp hz
      constructor
      · exact_mod_cast hb.1.le
      · exact_mod_cast hb.2.le
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (bounds _ h0),
      Finset.mem_Icc.mpr (bounds _ h1)⟩
  have hinj : Set.InjOn f (fourthCentralCrossingLatticeParameters k L) := by
    intro d₁ hd₁ d₂ hd₂ heq
    apply signedIntLatticeTarget_injective (fourthSignedIntegerVector k)
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  calc
    (fourthCentralCrossingLatticeParameters k L).card ≤ box.card :=
      Finset.card_le_card_of_injOn f hmap hinj
    _ = (2 * L + 1) ^ 2 := by
      dsimp [box]
      rw [Finset.card_product, Int.card_Icc]
      have hcard : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
      rw [hcard]
      simp [pow_two]

noncomputable def fourthCentralSignedCrossingProbability (k L : ℕ) : ℝ :=
  fourthSignedEventProbability k (fun y ↦
    fourthPairCrossing y ∧ |(y 1 : ℝ)| < (L : ℝ))

lemma fourthCentralSignedCrossingProbability_eq_atom_sum (k L : ℕ) :
    fourthCentralSignedCrossingProbability k L =
      ∑ d ∈ fourthCentralCrossingLatticeParameters k L,
        fourthLatticeAtomProbability k d := by
  unfold fourthCentralSignedCrossingProbability
  rw [fourthSignedEventProbability_eq_atom_sum]
  calc
    _ = ∑ d ∈ fourthAttainableLatticeParameters k,
        if d ∈ fourthCentralCrossingLatticeParameters k L
          then fourthLatticeAtomProbability k d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [fourthCentralCrossingLatticeParameters,
        fourthCrossingLatticeParameters, hd]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [fourthCentralCrossingLatticeParameters,
        fourthCrossingLatticeParameters, Finset.mem_filter]
      tauto

lemma fourthSignedTailEvent_eq (k L : ℕ) :
    fourthSignedEventProbability k (fun y ↦ (L : ℝ) ≤ |(y 1 : ℝ)|) =
      finiteRademacherAbsTailProbability (fourthIncrementWeight k) (L : ℝ) := by
  classical
  unfold fourthSignedEventProbability finiteRademacherAbsTailProbability
  simp_rw [finiteRademacherRealSum_fourthIncrementWeight]
  simp only [Finset.sum_boole]
  congr 2
  congr 1
  ext e
  simp

lemma fourthSignedCrossingProbability_split (k L : ℕ) :
    fourthSignedCrossingProbability k ≤
      fourthCentralSignedCrossingProbability k L +
        finiteRademacherAbsTailProbability (fourthIncrementWeight k) (L : ℝ) := by
  calc
    fourthSignedCrossingProbability k ≤
        fourthCentralSignedCrossingProbability k L +
          fourthSignedEventProbability k (fun y ↦
            (L : ℝ) ≤ |(y 1 : ℝ)|) := by
      unfold fourthSignedCrossingProbability fourthCentralSignedCrossingProbability
      unfold fourthSignedEventProbability
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e he
      by_cases hc : fourthPairCrossing (fourthSignedPair k e)
      · by_cases hl : |(fourthSignedPair k e 1 : ℝ)| < (L : ℝ)
        · have hntail : ¬(L : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)| := not_le_of_gt hl
          simp [hc, hl, hntail]
        · have htail : (L : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)| := le_of_not_gt hl
          simp [hc, hl, htail]
      · by_cases htail : (L : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)|
        · simp [hc, htail]
        · simp [hc, htail]
    _ = _ := by rw [fourthSignedTailEvent_eq]

noncomputable def fourthFullAtomError (N : ℕ) : ℝ :=
  (1 / Real.pi ^ 2 : ℝ) * fourthFourierL1ErrorBound N +
    fourthGaussianFourierTailBound (N + 2)

lemma fourthFullAtomError_nonneg (N : ℕ) (hN : 21 ≤ N) :
    0 ≤ fourthFullAtomError N := by
  have h := fourthLatticeAtomProbability_sub_gaussianFullAtom N hN
    (fun _j ↦ (0 : ℤ))
  exact le_trans (norm_nonneg _) (by simpa [fourthFullAtomError] using h)

lemma fourthLatticeAtomProbability_le_fullAtom_add (N : ℕ) (hN : 21 ≤ N)
    (d : Fin 2 → ℤ) :
    fourthLatticeAtomProbability (N + 2) d ≤
      fourthGaussianFullAtom (N + 2) (fun j ↦
        (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ)) +
        fourthFullAtomError N := by
  have h := fourthLatticeAtomProbability_sub_gaussianFullAtom N hN d
  have habs :
      |fourthLatticeAtomProbability (N + 2) d -
        fourthGaussianFullAtom (N + 2) (fun j ↦
          (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ))| ≤
        fourthFullAtomError N := by
    simpa [fourthFullAtomError, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using h
  linarith [le_abs_self (fourthLatticeAtomProbability (N + 2) d -
    fourthGaussianFullAtom (N + 2) (fun j ↦
      (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ)))]

lemma fourthCentralSignedCrossingProbability_le (N L : ℕ) (hN : 21 ≤ N) :
    fourthCentralSignedCrossingProbability (N + 2) L ≤
      fourthGaussianCrossingMass (N + 2) +
        ((2 * L + 1 : ℕ) : ℝ) ^ 2 * fourthFullAtomError N := by
  let G : (Fin 2 → ℤ) → ℝ := fun d ↦
    fourthGaussianFullAtom (N + 2) (fun j ↦
      (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ))
  have hsubset : fourthCentralCrossingLatticeParameters (N + 2) L ⊆
      fourthCrossingLatticeParameters (N + 2) := by
    intro d hd
    have h := hd
    rw [fourthCentralCrossingLatticeParameters, Finset.mem_filter] at h
    exact h.1
  have hG :
      (∑ d ∈ fourthCentralCrossingLatticeParameters (N + 2) L, G d) ≤
        fourthGaussianCrossingMass (N + 2) := by
    unfold fourthGaussianCrossingMass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun d hd hnot ↦ fourthGaussianFullAtom_nonneg _ _)
  have hcardR :
      ((fourthCentralCrossingLatticeParameters (N + 2) L).card : ℝ) ≤
        ((2 * L + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast fourthCentralCrossingLatticeParameters_card (N + 2) L
  rw [fourthCentralSignedCrossingProbability_eq_atom_sum]
  calc
    (∑ d ∈ fourthCentralCrossingLatticeParameters (N + 2) L,
      fourthLatticeAtomProbability (N + 2) d) ≤
        ∑ d ∈ fourthCentralCrossingLatticeParameters (N + 2) L,
          (G d + fourthFullAtomError N) := by
      exact Finset.sum_le_sum fun d hd ↦
        fourthLatticeAtomProbability_le_fullAtom_add N hN d
    _ = (∑ d ∈ fourthCentralCrossingLatticeParameters (N + 2) L, G d) +
        ((fourthCentralCrossingLatticeParameters (N + 2) L).card : ℝ) *
          fourthFullAtomError N := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ fourthGaussianCrossingMass (N + 2) +
        ((2 * L + 1 : ℕ) : ℝ) ^ 2 * fourthFullAtomError N := by
      exact add_le_add hG (mul_le_mul_of_nonneg_right hcardR
        (fourthFullAtomError_nonneg N hN))

lemma fourthSignedCrossingProbability_le_explicit (N L : ℕ) (hN : 21 ≤ N) :
    fourthSignedCrossingProbability (N + 2) ≤
      Real.exp (fourthIncrementGaussianRate (N + 2)) *
          (Real.sqrt (fourthDet (N + 2)) /
            (Real.pi * fourthVarianceA (N + 2))) +
        8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2))) +
        ((2 * L + 1 : ℕ) : ℝ) ^ 2 * fourthFullAtomError N +
        2 * Real.exp (-((L : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))) := by
  calc
    fourthSignedCrossingProbability (N + 2) ≤
        fourthCentralSignedCrossingProbability (N + 2) L +
          finiteRademacherAbsTailProbability
            (fourthIncrementWeight (N + 2)) (L : ℝ) :=
      fourthSignedCrossingProbability_split _ _
    _ ≤ (fourthGaussianCrossingMass (N + 2) +
          ((2 * L + 1 : ℕ) : ℝ) ^ 2 * fourthFullAtomError N) +
        2 * Real.exp (-((L : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))) := by
      exact add_le_add (fourthCentralSignedCrossingProbability_le N L hN)
        (fourthSignedIncrement_abs_tail (N + 2) L)
    _ ≤ (Real.exp (fourthIncrementGaussianRate (N + 2)) *
          (Real.sqrt (fourthDet (N + 2)) /
            (Real.pi * fourthVarianceA (N + 2))) +
        8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2))) +
          ((2 * L + 1 : ℕ) : ℝ) ^ 2 * fourthFullAtomError N) +
        2 * Real.exp (-((L : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))) := by
      gcongr
      exact fourthGaussianCrossingMass_le (N + 2)
    _ = _ := by ring

end

/-! ### Upstream module `Research/ShiftedGaussianLatticeSum.lean` -/

lemma exp_neg_pos_lt_one {b : ℝ} (hb : 0 < b) :
    0 < Real.exp (-b) ∧ Real.exp (-b) < 1 := by
  constructor
  · positivity
  · rw [Real.exp_lt_one_iff]
    linarith

lemma geometric_exp_neg_inv_le {b : ℝ} (hb : 0 < b) :
    (1 - Real.exp (-b))⁻¹ ≤ 1 + 1 / b := by
  have he : 1 + b ≤ Real.exp b := by
    simpa [add_comm] using Real.add_one_le_exp b
  have heb : 0 < Real.exp b := Real.exp_pos b
  have hmul : Real.exp (-b) * Real.exp b = 1 := by
    rw [← Real.exp_add]
    simp
  have hden : 0 < 1 - Real.exp (-b) := sub_pos.mpr (exp_neg_pos_lt_one hb).2
  rw [← one_div]
  rw [one_div_le hden (by positivity : 0 < 1 + 1 / b)]
  field_simp
  nlinarith

private lemma shifted_exp_left_pointwise {b c : ℝ} (hb : 0 < b) (z : ℤ)
    (hz : z ≤ ⌊c⌋) :
    Real.exp (-b * |(z : ℝ) - c|) ≤
      Real.exp (-b) ^ (⌊c⌋ - z).toNat := by
  have hzcast : (z : ℝ) ≤ (⌊c⌋ : ℝ) := by exact_mod_cast hz
  have hzc : (z : ℝ) ≤ c := hzcast.trans (Int.floor_le c)
  have habs : |(z : ℝ) - c| = c - z := by
    rw [abs_of_nonpos (sub_nonpos.mpr hzc)]
    ring
  have hd0 : 0 ≤ ⌊c⌋ - z := sub_nonneg.mpr hz
  have hnatInt : (((⌊c⌋ - z).toNat : ℕ) : ℤ) = ⌊c⌋ - z :=
    Int.toNat_of_nonneg hd0
  have hnat : (((⌊c⌋ - z).toNat : ℕ) : ℝ) = (⌊c⌋ : ℝ) - z := by
    exact_mod_cast hnatInt
  have hdist : (((⌊c⌋ - z).toNat : ℕ) : ℝ) ≤ |(z : ℝ) - c| := by
    rw [hnat, habs]
    exact sub_le_sub_right (Int.floor_le c) _
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

private lemma shifted_exp_right_pointwise {b c : ℝ} (hb : 0 < b) (z : ℤ)
    (hz : ¬z ≤ ⌊c⌋) :
    Real.exp (-b * |(z : ℝ) - c|) ≤
      Real.exp (-b) ^ (z - ⌊c⌋ - 1).toNat := by
  have hqz : ⌊c⌋ < z := lt_of_not_ge hz
  have hcz : c < (z : ℝ) := by
    rw [← Int.floor_lt]
    exact hqz
  have habs : |(z : ℝ) - c| = z - c := abs_of_pos (sub_pos.mpr hcz)
  have hd0 : 0 ≤ z - ⌊c⌋ - 1 := by omega
  have hnat : (((z - ⌊c⌋ - 1).toNat : ℕ) : ℝ) =
      (z : ℝ) - (⌊c⌋ : ℝ) - 1 := by
    rw [show (((z - ⌊c⌋ - 1).toNat : ℕ) : ℝ) =
      ((z - ⌊c⌋ - 1).toNat : ℤ) by norm_num,
      Int.toNat_of_nonneg hd0]
    norm_num
  have hdist : (((z - ⌊c⌋ - 1).toNat : ℕ) : ℝ) ≤ |(z : ℝ) - c| := by
    rw [hnat, habs]
    have hc := Int.lt_floor_add_one c
    linarith
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- A uniform finite shifted-lattice Gaussian bound, proved by comparing each side of the center to
a geometric series. -/
lemma finset_sum_shifted_exp_neg_abs_le (S : Finset ℤ) {b c : ℝ} (hb : 0 < b) :
    (∑ z ∈ S, Real.exp (-b * |(z : ℝ) - c|)) ≤ 2 * (1 + 1 / b) := by
  let q : ℤ := ⌊c⌋
  let L := S.filter fun z ↦ z ≤ q
  let R := S.filter fun z ↦ ¬z ≤ q
  let r := Real.exp (-b)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := (exp_neg_pos_lt_one hb).2
  have hsumm : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_norm_lt_one (by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1)
  have hleft : (∑ z ∈ L, Real.exp (-b * |(z : ℝ) - c|)) ≤ (1 - r)⁻¹ := by
    calc
      _ ≤ ∑ z ∈ L, r ^ (q - z).toNat := by
        apply Finset.sum_le_sum
        intro z hz
        have hzq : z ≤ q := (Finset.mem_filter.mp hz).2
        exact shifted_exp_left_pointwise hb z hzq
      _ = ∑ n ∈ L.image (fun z ↦ (q - z).toNat), r ^ n := by
        rw [Finset.sum_image]
        intro z hz z' hz' heq
        have hzq : z ≤ q := (Finset.mem_filter.mp hz).2
        have hzq' : z' ≤ q := (Finset.mem_filter.mp hz').2
        have h0 : 0 ≤ q - z := sub_nonneg.mpr hzq
        have h0' : 0 ≤ q - z' := sub_nonneg.mpr hzq'
        have hsub : q - z = q - z' := by
          calc
            q - z = (((q - z).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h0).symm
            _ = (((q - z').toNat : ℕ) : ℤ) := by exact_mod_cast heq
            _ = q - z' := Int.toNat_of_nonneg h0'
        omega
      _ ≤ ∑' n : ℕ, r ^ n := hsumm.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hr0 _)
      _ = (1 - r)⁻¹ := tsum_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr1)
  have hright : (∑ z ∈ R, Real.exp (-b * |(z : ℝ) - c|)) ≤ (1 - r)⁻¹ := by
    calc
      _ ≤ ∑ z ∈ R, r ^ (z - q - 1).toNat := by
        apply Finset.sum_le_sum
        intro z hz
        have hzq : ¬z ≤ q := (Finset.mem_filter.mp hz).2
        exact shifted_exp_right_pointwise hb z hzq
      _ = ∑ n ∈ R.image (fun z ↦ (z - q - 1).toNat), r ^ n := by
        rw [Finset.sum_image]
        intro z hz z' hz' heq
        have hzq : ¬z ≤ q := (Finset.mem_filter.mp hz).2
        have hzq' : ¬z' ≤ q := (Finset.mem_filter.mp hz').2
        have h0 : 0 ≤ z - q - 1 := by omega
        have h0' : 0 ≤ z' - q - 1 := by omega
        have hsub : z - q - 1 = z' - q - 1 := by
          calc
            z - q - 1 = (((z - q - 1).toNat : ℕ) : ℤ) :=
              (Int.toNat_of_nonneg h0).symm
            _ = (((z' - q - 1).toNat : ℕ) : ℤ) := by exact_mod_cast heq
            _ = z' - q - 1 := Int.toNat_of_nonneg h0'
        omega
      _ ≤ ∑' n : ℕ, r ^ n := hsumm.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hr0 _)
      _ = (1 - r)⁻¹ := tsum_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr1)
  have hsplit : (∑ z ∈ S, Real.exp (-b * |(z : ℝ) - c|)) =
      (∑ z ∈ L, Real.exp (-b * |(z : ℝ) - c|)) +
      (∑ z ∈ R, Real.exp (-b * |(z : ℝ) - c|)) := by
    calc
      _ = ∑ z ∈ L ∪ R, Real.exp (-b * |(z : ℝ) - c|) := by
        rw [show L ∪ R = S from
          Finset.filter_union_filter_not_eq (fun z : ℤ ↦ z ≤ q) S]
      _ = _ := Finset.sum_union (Finset.disjoint_filter_filter_not S S
        (fun z : ℤ ↦ z ≤ q))
  rw [hsplit]
  calc
    _ ≤ 2 * (1 - r)⁻¹ := by linarith
    _ ≤ 2 * (1 + 1 / b) := by
      gcongr
      exact geometric_exp_neg_inv_le hb

/-- Quadratic Gaussian lattice sum: completing the square and linearizing the square gives a
uniform `O(1/sqrt a)` bound, here in a form avoiding square-root side conditions. -/
lemma finset_sum_shifted_gaussian_le (S : Finset ℤ) {a c L : ℝ}
    (ha : 0 < a) (hL : 0 < L) :
    (∑ z ∈ S, Real.exp (-a * ((z : ℝ) - c) ^ 2)) ≤
      Real.exp (a * L ^ 2) * 2 * (1 + 1 / (2 * a * L)) := by
  have hb : 0 < 2 * a * L := by positivity
  calc
    _ ≤ ∑ z ∈ S, Real.exp (a * L ^ 2) *
        Real.exp (-(2 * a * L) * |(z : ℝ) - c|) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs : 0 ≤ (|(z : ℝ) - c| - L) ^ 2 := sq_nonneg _
      nlinarith [sq_abs ((z : ℝ) - c)]
    _ = Real.exp (a * L ^ 2) *
        (∑ z ∈ S, Real.exp (-(2 * a * L) * |(z : ℝ) - c|)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (a * L ^ 2) * (2 * (1 + 1 / (2 * a * L))) := by
      gcongr
      exact finset_sum_shifted_exp_neg_abs_le S hb
    _ = _ := by ring

/-! ### Upstream module `Research/FourthGaussianStrip.lean` -/

lemma fourthGaussianFullAtom_complete_square (k : ℕ) (y : Fin 2 → ℝ) :
    fourthGaussianFullAtom k y =
      (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        Real.exp (-(y 0) ^ 2 / (2 * fourthVarianceA k)) *
        Real.exp (-(fourthVarianceA k / (2 * fourthDet k)) *
          (y 1 - fourthIncrementCovarianceC k * y 0 / fourthVarianceA k) ^ 2) := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  unfold fourthGaussianFullAtom
  rw [Fin.sum_univ_two]
  simp only [fourthPrimalWhitening]
  rw [div_pow (y 0) (Real.sqrt (fourthVarianceA k)) 2,
    div_pow (fourthVarianceA k * y 1 - fourthIncrementCovarianceC k * y 0)
      (Real.sqrt (fourthVarianceA k * fourthDet k)) 2,
    show Real.sqrt (fourthVarianceA k) ^ 2 = fourthVarianceA k from
      Real.sq_sqrt hA.le,
    show Real.sqrt (fourthVarianceA k * fourthDet k) ^ 2 =
      fourthVarianceA k * fourthDet k from Real.sq_sqrt (mul_nonneg hA.le hD.le)]
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  field_simp
  ring

noncomputable def fourthGaussianStripParameters (k T : ℕ) : Finset (Fin 2 → ℤ) :=
  (fourthAttainableLatticeParameters k).filter fun d ↦
    |signedIntLatticeTarget (fourthSignedIntegerVector k) d 0| ≤ (T : ℤ)

noncomputable def fourthGaussianStripMass (k T : ℕ) : ℝ :=
  ∑ d ∈ fourthGaussianStripParameters k T,
    fourthGaussianFullAtom k (fun j ↦
      (signedIntLatticeTarget (fourthSignedIntegerVector k) d j : ℝ))

lemma fourthGaussianStrip_firstCoordinates_card (k T : ℕ) :
    ((fourthGaussianStripParameters k T).image fun d ↦
      signedIntLatticeTarget (fourthSignedIntegerVector k) d 0).card ≤ 2 * T + 1 := by
  let X := (fourthGaussianStripParameters k T).image fun d ↦
    signedIntLatticeTarget (fourthSignedIntegerVector k) d 0
  have hsub : X ⊆ Finset.Icc (-(T : ℤ)) (T : ℤ) := by
    intro x hx
    simp only [X, Finset.mem_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [fourthGaussianStripParameters, Finset.mem_filter] at hd
    exact Finset.mem_Icc.mpr (abs_le.mp hd.2)
  calc
    X.card ≤ (Finset.Icc (-(T : ℤ)) (T : ℤ)).card := Finset.card_le_card hsub
    _ = 2 * T + 1 := by
      rw [Int.card_Icc]
      congr 1
      omega

/-- Summing the full bivariate Gaussian over any attainable strip uses a one-dimensional shifted
Gaussian bound in the transverse coordinate. -/
lemma fourthGaussianStripMass_le (k T : ℕ) :
    fourthGaussianStripMass k T ≤
      ((2 * T + 1 : ℕ) : ℝ) *
        (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        (Real.exp 1 * 2 *
          (1 + 1 / (2 * (fourthVarianceA k / (2 * fourthDet k)) *
            Real.sqrt (2 * fourthDet k / fourthVarianceA k)))) := by
  let target := signedIntLatticeTarget (fourthSignedIntegerVector k)
  let S := fourthGaussianStripParameters k T
  let X := S.image fun d ↦ target d 0
  let pref : ℝ := 2 / (Real.pi * Real.sqrt (fourthDet k))
  let a : ℝ := fourthVarianceA k / (2 * fourthDet k)
  let L : ℝ := Real.sqrt (2 * fourthDet k / fourthVarianceA k)
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have ha : 0 < a := by dsimp [a]; positivity
  have hLarg : 0 < 2 * fourthDet k / fourthVarianceA k := by positivity
  have hL : 0 < L := by exact Real.sqrt_pos.2 hLarg
  have haL : a * L ^ 2 = 1 := by
    dsimp [a, L]
    rw [Real.sq_sqrt hLarg.le]
    field_simp
  have hpref : 0 ≤ pref := by dsimp [pref]; positivity
  have hfiber (x : ℤ) (hx : x ∈ X) :
      (∑ d ∈ S with target d 0 = x,
        fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ))) ≤
        pref * (Real.exp 1 * 2 * (1 + 1 / (2 * a * L))) := by
    let F := S.filter fun d ↦ target d 0 = x
    let Y := F.image fun d ↦ target d 1
    have hinj : Set.InjOn (fun d ↦ target d 1) F := by
      intro d hd e he h1
      apply signedIntLatticeTarget_injective (fourthSignedIntegerVector k)
      apply funext
      rw [Fin.forall_fin_two]
      have hd0 : target d 0 = x := (Finset.mem_filter.mp hd).2
      have he0 : target e 0 = x := (Finset.mem_filter.mp he).2
      exact ⟨hd0.trans he0.symm, h1⟩
    have hrewrite :
        (∑ d ∈ S with target d 0 = x,
          fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ))) =
          ∑ y ∈ Y, fourthGaussianFullAtom k (fun j ↦
            if j = 0 then (x : ℝ) else (y : ℝ)) := by
      rw [show (∑ d ∈ S with target d 0 = x,
          fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ))) =
          ∑ d ∈ F, fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ)) by
        rfl]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro d hd
        have hd0 : target d 0 = x := (Finset.mem_filter.mp hd).2
        congr 2
        funext j
        fin_cases j
        · simp [hd0]
        · simp
      · exact hinj
    rw [hrewrite]
    calc
      _ = ∑ y ∈ Y, pref * Real.exp (-(x : ℝ) ^ 2 /
            (2 * fourthVarianceA k)) *
          Real.exp (-a * ((y : ℝ) -
            fourthIncrementCovarianceC k * x / fourthVarianceA k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [fourthGaussianFullAtom_complete_square]
        simp only [Fin.isValue, ↓reduceIte]
        rfl
      _ ≤ ∑ y ∈ Y, pref *
          Real.exp (-a * ((y : ℝ) -
            fourthIncrementCovarianceC k * x / fourthVarianceA k) ^ 2) := by
        apply Finset.sum_le_sum
        intro y hy
        have hexp : Real.exp (-(x : ℝ) ^ 2 / (2 * fourthVarianceA k)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        calc
          pref * Real.exp (-(x : ℝ) ^ 2 / (2 * fourthVarianceA k)) *
              Real.exp (-a * ((y : ℝ) -
                fourthIncrementCovarianceC k * x / fourthVarianceA k) ^ 2) ≤
            pref * 1 * Real.exp (-a * ((y : ℝ) -
                fourthIncrementCovarianceC k * x / fourthVarianceA k) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hpref)
                (Real.exp_nonneg _)
          _ = _ := by ring
      _ = pref * (∑ y ∈ Y, Real.exp (-a * ((y : ℝ) -
            fourthIncrementCovarianceC k * x / fourthVarianceA k) ^ 2)) := by
        rw [Finset.mul_sum]
      _ ≤ pref * (Real.exp (a * L ^ 2) * 2 * (1 + 1 / (2 * a * L))) := by
        gcongr
        exact finset_sum_shifted_gaussian_le Y ha hL
      _ = pref * (Real.exp 1 * 2 * (1 + 1 / (2 * a * L))) := by rw [haL]
  unfold fourthGaussianStripMass
  change (∑ d ∈ S, fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ))) ≤ _
  have hmaps : Set.MapsTo (fun d ↦ target d 0) S X := by
    intro d hd
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := X)
    (g := fun d ↦ target d 0) hmaps
    (fun d ↦ fourthGaussianFullAtom k (fun j ↦ (target d j : ℝ)))]
  calc
    _ ≤ ∑ x ∈ X, pref * (Real.exp 1 * 2 * (1 + 1 / (2 * a * L))) := by
      exact Finset.sum_le_sum fun x hx ↦ hfiber x hx
    _ = (X.card : ℝ) * pref * (Real.exp 1 * 2 * (1 + 1 / (2 * a * L))) := by
      simp
      ring
    _ ≤ ((2 * T + 1 : ℕ) : ℝ) * pref *
        (Real.exp 1 * 2 * (1 + 1 / (2 * a * L))) := by
      have hcard : (X.card : ℝ) ≤ ((2 * T + 1 : ℕ) : ℝ) := by
        exact_mod_cast fourthGaussianStrip_firstCoordinates_card k T
      gcongr
    _ = _ := by rfl

/-! ### Upstream module `Research/FourthStripLocalLimit.lean` -/

noncomputable def fourthSignedStripProbability (k T : ℕ) : ℝ :=
  fourthSignedEventProbability k (fun y ↦ |y 0| ≤ (T : ℝ))

/-! ### Upstream module `Research/FourthCentralStrip.lean` -/

section
set_option maxHeartbeats 800000

noncomputable def fourthCentralStripParameters (k T U : ℕ) : Finset (Fin 2 → ℤ) :=
  (fourthGaussianStripParameters k T).filter fun d ↦
    |signedIntLatticeTarget (fourthSignedIntegerVector k) d 1| ≤ (U : ℤ)

noncomputable def fourthCentralStripProbability (k T U : ℕ) : ℝ :=
  fourthSignedEventProbability k (fun y ↦ |y 0| ≤ (T : ℝ) ∧ |y 1| ≤ (U : ℝ))

lemma fourthCentralStripParameters_card (k T U : ℕ) :
    (fourthCentralStripParameters k T U).card ≤ (2 * T + 1) * (2 * U + 1) := by
  let target := signedIntLatticeTarget (fourthSignedIntegerVector k)
  let box := (Finset.Icc (-(T : ℤ)) (T : ℤ)).product
    (Finset.Icc (-(U : ℤ)) (U : ℤ))
  let f : (Fin 2 → ℤ) → ℤ × ℤ := fun d ↦ (target d 0, target d 1)
  have hmap : Set.MapsTo f (fourthCentralStripParameters k T U) box := by
    intro d hd
    change d ∈ fourthCentralStripParameters k T U at hd
    rw [fourthCentralStripParameters, Finset.mem_filter,
      fourthGaussianStripParameters, Finset.mem_filter] at hd
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hd.1.2),
      Finset.mem_Icc.mpr (abs_le.mp hd.2)⟩
  have hinj : Set.InjOn f (fourthCentralStripParameters k T U) := by
    intro d hd e he h
    apply signedIntLatticeTarget_injective (fourthSignedIntegerVector k)
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  calc
    _ ≤ box.card := Finset.card_le_card_of_injOn f hmap hinj
    _ = (2 * T + 1) * (2 * U + 1) := by
      dsimp [box]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega

lemma fourthCentralStripProbability_eq_atom_sum (k T U : ℕ) :
    fourthCentralStripProbability k T U =
      ∑ d ∈ fourthCentralStripParameters k T U,
        fourthLatticeAtomProbability k d := by
  unfold fourthCentralStripProbability
  rw [fourthSignedEventProbability_eq_atom_sum]
  calc
    _ = ∑ d ∈ fourthAttainableLatticeParameters k,
        if d ∈ fourthCentralStripParameters k T U
          then fourthLatticeAtomProbability k d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have h0 : (|(signedIntLatticeTarget (fourthSignedIntegerVector k) d 0 : ℝ)| ≤ T) ↔
          |signedIntLatticeTarget (fourthSignedIntegerVector k) d 0| ≤ (T : ℤ) := by
        rw [← Int.cast_abs]
        constructor <;> intro h <;> exact_mod_cast h
      have h1 : (|(signedIntLatticeTarget (fourthSignedIntegerVector k) d 1 : ℝ)| ≤ U) ↔
          |signedIntLatticeTarget (fourthSignedIntegerVector k) d 1| ≤ (U : ℤ) := by
        rw [← Int.cast_abs]
        constructor <;> intro h <;> exact_mod_cast h
      by_cases hz0 : |signedIntLatticeTarget (fourthSignedIntegerVector k) d 0| ≤ (T : ℤ)
      · by_cases hz1 : |signedIntLatticeTarget (fourthSignedIntegerVector k) d 1| ≤ (U : ℤ)
        · have hmem : d ∈ fourthCentralStripParameters k T U := by
            simp [fourthCentralStripParameters, fourthGaussianStripParameters, hd, hz0, hz1]
          simp [hmem, h0.mpr hz0, h1.mpr hz1]
        · have hmem : d ∉ fourthCentralStripParameters k T U := by
            simp [fourthCentralStripParameters, hz1]
          have hr1 : ¬|(signedIntLatticeTarget (fourthSignedIntegerVector k) d 1 : ℝ)| ≤ U :=
            fun h ↦ hz1 (h1.mp h)
          simp [hmem, hr1]
      · have hmem : d ∉ fourthCentralStripParameters k T U := by
          simp [fourthCentralStripParameters, fourthGaussianStripParameters, hz0]
        have hr0 : ¬|(signedIntLatticeTarget (fourthSignedIntegerVector k) d 0 : ℝ)| ≤ T :=
          fun h ↦ hz0 (h0.mp h)
        simp [hmem, hr0]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hsub : fourthCentralStripParameters k T U ⊆
          fourthAttainableLatticeParameters k := by
        intro d hd
        rw [fourthCentralStripParameters, Finset.mem_filter,
          fourthGaussianStripParameters, Finset.mem_filter] at hd
        exact hd.1.1
      have heq : (fourthAttainableLatticeParameters k).filter
          (fun d ↦ d ∈ fourthCentralStripParameters k T U) =
          fourthCentralStripParameters k T U := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · exact fun h ↦ h.2
        · exact fun h ↦ ⟨hsub h, h⟩
      rw [heq]

lemma fourthCentralStripProbability_le (N T U : ℕ) (hN : 21 ≤ N) :
    fourthCentralStripProbability (N + 2) T U ≤
      fourthGaussianStripMass (N + 2) T +
        (((2 * T + 1) * (2 * U + 1) : ℕ) : ℝ) * fourthFullAtomError N := by
  rw [fourthCentralStripProbability_eq_atom_sum]
  calc
    _ ≤ ∑ d ∈ fourthCentralStripParameters (N + 2) T U,
        (fourthGaussianFullAtom (N + 2) (fun j ↦
          (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ)) +
          fourthFullAtomError N) :=
      Finset.sum_le_sum fun d hd ↦ fourthLatticeAtomProbability_le_fullAtom_add N hN d
    _ = (∑ d ∈ fourthCentralStripParameters (N + 2) T U,
        fourthGaussianFullAtom (N + 2) (fun j ↦
          (signedIntLatticeTarget (fourthSignedIntegerVector (N + 2)) d j : ℝ))) +
        ((fourthCentralStripParameters (N + 2) T U).card : ℝ) *
          fourthFullAtomError N := by rw [Finset.sum_add_distrib]; simp
    _ ≤ fourthGaussianStripMass (N + 2) T +
        ((fourthCentralStripParameters (N + 2) T U).card : ℝ) *
          fourthFullAtomError N := by
      apply add_le_add
      · unfold fourthGaussianStripMass
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [fourthCentralStripParameters, Finset.mem_filter] at hd
          exact hd.1
        · intro d hd hnot
          exact fourthGaussianFullAtom_nonneg _ _
      · exact le_rfl
    _ ≤ fourthGaussianStripMass (N + 2) T +
        (((2 * T + 1) * (2 * U + 1) : ℕ) : ℝ) * fourthFullAtomError N := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast fourthCentralStripParameters_card (N + 2) T U
      · exact fourthFullAtomError_nonneg N hN

lemma fourthSignedStripProbability_split (k T U : ℕ) :
    fourthSignedStripProbability k T ≤
      fourthCentralStripProbability k T U +
        finiteRademacherAbsTailProbability (fourthIncrementWeight k) (U : ℝ) := by
  calc
    fourthSignedStripProbability k T ≤
        fourthCentralStripProbability k T U +
          fourthSignedEventProbability k (fun y ↦ (U : ℝ) ≤ |(y 1 : ℝ)|) := by
      unfold fourthSignedStripProbability fourthCentralStripProbability
      unfold fourthSignedEventProbability
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e he
      by_cases h0 : |(fourthSignedPair k e 0 : ℝ)| ≤ T
      · by_cases h1 : |(fourthSignedPair k e 1 : ℝ)| ≤ U
        · by_cases ht : (U : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)| <;>
            simp [h0, h1, ht]
        · have ht : (U : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)| := le_of_not_ge h1
          simp [h0, h1, ht]
      · by_cases ht : (U : ℝ) ≤ |(fourthSignedPair k e 1 : ℝ)| <;>
          simp [h0, ht]
    _ = _ := by rw [fourthSignedTailEvent_eq]

lemma fourthSignedStripProbability_le_truncated (N T U : ℕ) (hN : 21 ≤ N) :
    fourthSignedStripProbability (N + 2) T ≤
      fourthGaussianStripMass (N + 2) T +
        (((2 * T + 1) * (2 * U + 1) : ℕ) : ℝ) * fourthFullAtomError N +
      2 * Real.exp (-((U : ℝ) ^ 2) /
        (2 * fourthIncrementVarianceB (N + 2))) := by
  calc
    _ ≤ fourthCentralStripProbability (N + 2) T U +
        finiteRademacherAbsTailProbability (fourthIncrementWeight (N + 2)) (U : ℝ) :=
      fourthSignedStripProbability_split _ _ _
    _ ≤ (fourthGaussianStripMass (N + 2) T +
          (((2 * T + 1) * (2 * U + 1) : ℕ) : ℝ) * fourthFullAtomError N) +
        2 * Real.exp (-((U : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))) :=
      add_le_add (fourthCentralStripProbability_le N T U hN)
        (fourthSignedIncrement_abs_tail (N + 2) U)
    _ = _ := by ring

end

/-! ### Upstream module `Research/FourthCrossingAsymptotics.lean` -/

section
open _root_.Filter _root_.Topology
lemma fourthDet_lower_power (k : ℕ) :
    (k + 1 : ℝ) ^ 12 / 4000000 ≤ fourthDet k := by
  rw [fourthDet, fourth_covariance_determinant_formula, ← sub_nonneg]
  ring_nf
  positivity

lemma fourthSqrtDet_lower_power (k : ℕ) :
    (k + 1 : ℝ) ^ 6 / 2000 ≤ Real.sqrt (fourthDet k) := by
  have hD := fourthDet_lower_power k
  rw [Real.le_sqrt (by positivity) (fourthDet_pos k).le]
  convert hD using 1 <;> ring

lemma fourthVarianceA_upper_power (k : ℕ) :
    fourthVarianceA k ≤ 100 * (k + 1 : ℝ) ^ 7 := by
  rw [fourthVarianceA_formula, ← sub_nonneg]
  ring_nf
  positivity

lemma fourthIncrementVarianceB_upper_power (k : ℕ) :
    fourthIncrementVarianceB k ≤ 24 * (k + 1 : ℝ) ^ 5 := by
  rw [fourthIncrementVarianceB_formula, ← sub_nonneg]
  ring_nf
  positivity

lemma fourthVariance_sum_upper_power (k : ℕ) :
    fourthVarianceA k + fourthIncrementVarianceB k ≤
      124 * (k + 1 : ℝ) ^ 7 := by
  have hA := fourthVarianceA_upper_power k
  have hB := fourthIncrementVarianceB_upper_power k
  have hp : (k + 1 : ℝ) ^ 5 ≤ (k + 1 : ℝ) ^ 7 := by
    apply pow_le_pow_right₀
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · omega
  nlinarith

lemma fourthIncrementL1_eq_choose (k : ℕ) :
    fourthIncrementL1 k = Nat.choose (k + 4) 3 := by
  induction k with
  | zero => norm_num [fourthIncrementL1]
  | succ k ih =>
      unfold fourthIncrementL1 at ih ⊢
      rw [Finset.sum_range_succ]
      have hp : Nat.choose (k + 1 + 4) 3 =
          Nat.choose (k + 4) 2 + Nat.choose (k + 4) 3 := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.choose_succ_succ']
      rw [show k + 1 + 3 = k + 4 by omega, hp]
      omega

lemma fourthIncrementL1_upper_power (k : ℕ) :
    (fourthIncrementL1 k : ℝ) ≤ (k + 4 : ℝ) ^ 3 := by
  rw [fourthIncrementL1_eq_choose]
  exact_mod_cast Nat.choose_le_pow (k + 4) 3

noncomputable def fourthCrossingCutoff (N : ℕ) : ℕ :=
  Nat.ceil ((N + 3 : ℝ) ^ ((8 : ℝ) / 3))

lemma fourthCrossingCutoff_lower (N : ℕ) :
    (N + 3 : ℝ) ^ ((8 : ℝ) / 3) ≤ (fourthCrossingCutoff N : ℝ) := by
  exact Nat.le_ceil _

lemma fourthCrossingCutoff_upper (N : ℕ) :
    (fourthCrossingCutoff N : ℝ) ≤
      2 * (N + 3 : ℝ) ^ ((8 : ℝ) / 3) := by
  have hx0 : 0 ≤ (N + 3 : ℝ) ^ ((8 : ℝ) / 3) :=
    Real.rpow_nonneg (by positivity) _
  have hc := Nat.ceil_lt_add_one hx0
  have hx1 : (1 : ℝ) ≤ N + 3 := by
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hone : 1 ≤ (N + 3 : ℝ) ^ ((8 : ℝ) / 3) :=
    Real.one_le_rpow hx1 (by norm_num)
  exact le_trans hc.le (by linarith)

lemma fourthCrossingCutoff_sq_lower (N : ℕ) :
    (N + 3 : ℝ) ^ ((16 : ℝ) / 3) ≤ (fourthCrossingCutoff N : ℝ) ^ 2 := by
  have h := fourthCrossingCutoff_lower N
  calc
    _ = ((N + 3 : ℝ) ^ ((8 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h 2

lemma fourthCrossingCutoff_sq_upper (N : ℕ) :
    (fourthCrossingCutoff N : ℝ) ^ 2 ≤
      4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3) := by
  have h := fourthCrossingCutoff_upper N
  calc
    _ ≤ (2 * (N + 3 : ℝ) ^ ((8 : ℝ) / 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by
      rw [mul_pow]
      norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

lemma tendsto_fourthScale_atTop :
    Tendsto (fun N : ℕ ↦ (N + 3 : ℝ)) atTop atTop := by
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

lemma tendsto_fourthScale_rpow_exp (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) ^ s * Real.exp (-c * (N + 3 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp
    tendsto_fourthScale_atTop

lemma fourthInvSqrtDet_upper (N : ℕ) :
    (Real.sqrt (fourthDet (N + 2)))⁻¹ ≤
      2000 * ((N + 3 : ℝ) ^ 6)⁻¹ := by
  have hs0 := fourthSqrtDet_lower_power (N + 2)
  have hs : (N + 3 : ℝ) ^ 6 / 2000 ≤ Real.sqrt (fourthDet (N + 2)) := by
    convert hs0 using 1 <;> push_cast <;> ring
  have hlo : 0 < (N + 3 : ℝ) ^ 6 / 2000 := by positivity
  have hhi : 0 < Real.sqrt (fourthDet (N + 2)) :=
    Real.sqrt_pos.2 (fourthDet_pos _)
  calc
    (Real.sqrt (fourthDet (N + 2)))⁻¹ ≤
        ((N + 3 : ℝ) ^ 6 / 2000)⁻¹ := (inv_le_inv₀ hhi hlo).2 hs
    _ = 2000 * ((N + 3 : ℝ) ^ 6)⁻¹ := by
      field_simp

lemma tendsto_fourthInvSqrtDet_zero :
    Tendsto (fun N : ℕ ↦ (Real.sqrt (fourthDet (N + 2)))⁻¹)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    exact fourthInvSqrtDet_upper N
  · have hp : Tendsto (fun N : ℕ ↦ (N + 3 : ℝ) ^ 6) atTop atTop := by
      have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 6 by norm_num)).comp
        tendsto_fourthScale_atTop
      apply hr.congr
      intro N
      simp [Function.comp_apply, Real.rpow_natCast]
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hp)

lemma fourthCutoffSq_div_sqrtDet_upper (N : ℕ) :
    (fourthCrossingCutoff N : ℝ) ^ 2 /
        Real.sqrt (fourthDet (N + 2)) ≤
      8000 * (N + 3 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  have hs := fourthCrossingCutoff_sq_upper N
  have hi := fourthInvSqrtDet_upper N
  have hsqrt : 0 < Real.sqrt (fourthDet (N + 2)) :=
    Real.sqrt_pos.2 (fourthDet_pos _)
  calc
    (fourthCrossingCutoff N : ℝ) ^ 2 /
        Real.sqrt (fourthDet (N + 2)) ≤
      (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) /
        Real.sqrt (fourthDet (N + 2)) :=
      div_le_div_of_nonneg_right hs hsqrt.le
    _ ≤ (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) *
        (2000 * ((N + 3 : ℝ) ^ 6)⁻¹) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 8000 * (N + 3 : ℝ) ^ (-((2 : ℝ) / 3)) := by
      have hx : 0 < (N + 3 : ℝ) := by positivity
      rw [← Real.rpow_natCast]
      calc
        4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3) *
            (2000 * ((N + 3 : ℝ) ^ (6 : ℝ))⁻¹) =
            8000 * ((N + 3 : ℝ) ^ ((16 : ℝ) / 3) /
              (N + 3 : ℝ) ^ (6 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_sub hx]
          norm_num

lemma tendsto_fourthCutoffSq_div_sqrtDet_zero :
    Tendsto (fun N : ℕ ↦
      (fourthCrossingCutoff N : ℝ) ^ 2 /
        Real.sqrt (fourthDet (N + 2))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    exact fourthCutoffSq_div_sqrtDet_upper N
  · have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
      tendsto_fourthScale_atTop
    simpa using tendsto_const_nhds.mul h

lemma tendsto_fourthPolyCutoff_exp (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
        Real.exp (-c * (N + 3 : ℝ))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    have hs := fourthCrossingCutoff_sq_upper N
    calc
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          Real.exp (-c * (N + 3 : ℝ)) ≤
        (N + 3 : ℝ) * (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) *
          Real.exp (-c * (N + 3 : ℝ)) := by gcongr
      _ = 4 * ((N + 3 : ℝ) ^ ((19 : ℝ) / 3) *
          Real.exp (-c * (N + 3 : ℝ))) := by
        rw [show (19 : ℝ) / 3 = 1 + 16 / 3 by ring,
          Real.rpow_add (by positivity), Real.rpow_one]
        ring
  · simpa using tendsto_const_nhds.mul
      (tendsto_fourthScale_rpow_exp ((19 : ℝ) / 3) c hc)

lemma fourthTailExponent_lower (N : ℕ) :
    (N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48 ≤
      (fourthCrossingCutoff N : ℝ) ^ 2 /
        (2 * fourthIncrementVarianceB (N + 2)) := by
  have hL := fourthCrossingCutoff_sq_lower N
  have hB0 := fourthIncrementVarianceB_upper_power (N + 2)
  have hB : fourthIncrementVarianceB (N + 2) ≤
      24 * (N + 3 : ℝ) ^ 5 := by
    convert hB0 using 1 <;> push_cast <;> ring
  have hBp : 0 < fourthIncrementVarianceB (N + 2) := by
    unfold fourthIncrementVarianceB
    positivity
  apply (le_div_iff₀ (mul_pos (by norm_num) hBp)).2
  calc
    ((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48) *
        (2 * fourthIncrementVarianceB (N + 2)) ≤
      ((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48) *
        (2 * (24 * (N + 3 : ℝ) ^ 5)) := by gcongr
    _ = (N + 3 : ℝ) ^ ((16 : ℝ) / 3) := by
      have hx : 0 < (N + 3 : ℝ) := by positivity
      calc
        ((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48) *
            (2 * (24 * (N + 3 : ℝ) ^ (5 : ℕ))) =
            (N + 3 : ℝ) ^ ((1 : ℝ) / 3) *
              (N + 3 : ℝ) ^ (5 : ℕ) := by ring
        _ = (N + 3 : ℝ) ^ ((1 : ℝ) / 3) *
            (N + 3 : ℝ) ^ (5 : ℝ) := by
          exact congrArg (fun z : ℝ ↦ (N + 3 : ℝ) ^ ((1 : ℝ) / 3) * z)
            (Real.rpow_natCast (N + 3 : ℝ) 5).symm
        _ = (N + 3 : ℝ) ^ ((1 : ℝ) / 3 + 5) :=
          (Real.rpow_add hx _ _).symm
        _ = _ := by norm_num
    _ ≤ _ := hL

lemma fourthTailNormalized_upper (N : ℕ) :
    (N + 3 : ℝ) *
        (2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2)))) ≤
      2 * (N + 3 : ℝ) *
        Real.exp (-((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48)) := by
  have h := fourthTailExponent_lower N
  have he : Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
      (2 * fourthIncrementVarianceB (N + 2))) ≤
      Real.exp (-((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48)) := by
    apply Real.exp_le_exp.mpr
    calc
      -((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2)) =
          -((fourthCrossingCutoff N : ℝ) ^ 2 /
            (2 * fourthIncrementVarianceB (N + 2))) := by ring
      _ ≤ -((N + 3 : ℝ) ^ ((1 : ℝ) / 3) / 48) := neg_le_neg h
  calc
    (N + 3 : ℝ) *
        (2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2)))) =
      2 * (N + 3 : ℝ) *
        Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma tendsto_fourthTailNormalized_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) *
        (2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    exact fourthTailNormalized_upper N
  · have hy : Tendsto (fun N : ℕ ↦
        (N + 3 : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        tendsto_fourthScale_atTop
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (3 : ℝ) (1 / 48 : ℝ) (by norm_num)).comp hy
    have ht2 :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2)).mul ht
    have ht20 : Tendsto (fun N : ℕ ↦ 2 *
        ((fun x : ℝ ↦ x ^ (3 : ℝ) * Real.exp (-(1 / 48 : ℝ) * x))
          ((N + 3 : ℝ) ^ ((1 : ℝ) / 3)))) atTop (𝓝 0) := by
      simpa [Function.comp_apply] using ht2
    apply ht20.congr'
    filter_upwards with N
    have hx : 0 ≤ (N + 3 : ℝ) := by positivity
    rw [← Real.rpow_mul hx]
    norm_num
    ring

lemma fourthDualGaussianEscapeRadius_lower_power (N : ℕ) :
    (N + 3 : ℝ) ^ 5 / 500000000 ≤
      fourthDualGaussianEscapeRadius (N + 2) := by
  have hD0 := fourthDet_lower_power (N + 2)
  have hD : (N + 3 : ℝ) ^ 12 / 4000000 ≤ fourthDet (N + 2) := by
    convert hD0 using 1 <;> push_cast <;> ring
  have hAB0 := fourthVariance_sum_upper_power (N + 2)
  have hAB : fourthVarianceA (N + 2) + fourthIncrementVarianceB (N + 2) ≤
      124 * (N + 3 : ℝ) ^ 7 := by
    convert hAB0 using 1 <;> push_cast <;> ring
  have hABp : 0 < fourthVarianceA (N + 2) +
      fourthIncrementVarianceB (N + 2) := by
    have hA := fourthVarianceA_pos' (N + 2)
    have hB : 0 < fourthIncrementVarianceB (N + 2) := by
      unfold fourthIncrementVarianceB
      positivity
    positivity
  have hratio : (N + 3 : ℝ) ^ 5 / 500000000 ≤
      fourthDet (N + 2) /
        (fourthVarianceA (N + 2) + fourthIncrementVarianceB (N + 2)) := by
    apply (le_div_iff₀ hABp).2
    calc
      ((N + 3 : ℝ) ^ 5 / 500000000) *
          (fourthVarianceA (N + 2) + fourthIncrementVarianceB (N + 2)) ≤
        ((N + 3 : ℝ) ^ 5 / 500000000) *
          (124 * (N + 3 : ℝ) ^ 7) := by gcongr
      _ ≤ (N + 3 : ℝ) ^ 12 / 4000000 := by
        have hp : 0 ≤ (N + 3 : ℝ) ^ 12 := by positivity
        nlinarith
      _ ≤ _ := hD
  unfold fourthDualGaussianEscapeRadius
  have hpi : 1 ≤ Real.pi ^ 2 / 4 := by nlinarith [Real.pi_gt_three]
  calc
    _ ≤ fourthDet (N + 2) /
        (fourthVarianceA (N + 2) + fourthIncrementVarianceB (N + 2)) := hratio
    _ ≤ _ := le_mul_of_one_le_right
      (div_nonneg (fourthDet_pos _).le hABp.le) hpi

lemma tendsto_fourthPolyCutoff_gaussianEscape_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
        Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius (N + 2)))
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    have hs := fourthCrossingCutoff_sq_upper N
    have hesc := fourthDualGaussianEscapeRadius_lower_power N
    have hx1 : (N + 3 : ℝ) ≤ (N + 3 : ℝ) ^ 5 := by
      calc
        (N + 3 : ℝ) = (N + 3 : ℝ) ^ (1 : ℕ) := by ring
        _ ≤ _ := pow_le_pow_right₀ (by
          have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          linarith) (by omega)
    have hexp : Real.exp (-(1 / 4 : ℝ) *
        fourthDualGaussianEscapeRadius (N + 2)) ≤
        Real.exp (-(1 / 2000000000 : ℝ) * (N + 3 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius (N + 2)) ≤
        (N + 3 : ℝ) * (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) *
          Real.exp (-(1 / 2000000000 : ℝ) * (N + 3 : ℝ)) := by gcongr
      _ = 4 * ((N + 3 : ℝ) ^ ((19 : ℝ) / 3) *
          Real.exp (-(1 / 2000000000 : ℝ) * (N + 3 : ℝ))) := by
        rw [show (19 : ℝ) / 3 = 1 + 16 / 3 by ring,
          Real.rpow_add (by positivity), Real.rpow_one]
        ring
  · simpa using tendsto_const_nhds.mul
      (tendsto_fourthScale_rpow_exp ((19 : ℝ) / 3)
        (1 / 2000000000 : ℝ) (by norm_num))

lemma tendsto_fourthPolyCutoff_macroscopic_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
        fourthMacroscopicDecay N) atTop (𝓝 0) := by
  let c : ℝ := (2 / Real.pi ^ 2) / 200000000000000000000
  have hc : 0 < c := by dsimp [c]; positivity
  apply squeeze_zero'
  · filter_upwards with N
    unfold fourthMacroscopicDecay
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
    have hs := fourthCrossingCutoff_sq_upper N
    have hNx : (N + 3 : ℝ) / 2 ≤ (N : ℝ) := by
      have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hexp : fourthMacroscopicDecay N ≤
        Real.exp (-(c / 2) * (N + 3 : ℝ)) := by
      unfold fourthMacroscopicDecay
      apply Real.exp_le_exp.mpr
      dsimp [c]
      have hp : 0 < 2 / Real.pi ^ 2 := by positivity
      nlinarith
    have hmac : 0 ≤ fourthMacroscopicDecay N := by
      unfold fourthMacroscopicDecay
      positivity
    calc
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          fourthMacroscopicDecay N ≤
        (N + 3 : ℝ) * (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) *
          fourthMacroscopicDecay N := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (by positivity)) hmac
      _ ≤ (N + 3 : ℝ) * (4 * (N + 3 : ℝ) ^ ((16 : ℝ) / 3)) *
          Real.exp (-(c / 2) * (N + 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 * ((N + 3 : ℝ) ^ ((19 : ℝ) / 3) *
          Real.exp (-(c / 2) * (N + 3 : ℝ))) := by
        rw [show (19 : ℝ) / 3 = 1 + 16 / 3 by ring,
          Real.rpow_add (by positivity), Real.rpow_one]
        ring
  · simpa using tendsto_const_nhds.mul
      (tendsto_fourthScale_rpow_exp ((19 : ℝ) / 3) (c / 2)
        (div_pos hc (by norm_num)))

lemma tendsto_fourthNormalizedFullAtomError_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
        fourthFullAtomError N) atTop (𝓝 0) := by
  let poly : ℕ → ℝ := fun N ↦
    (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2
  let invD : ℕ → ℝ := fun N ↦ (Real.sqrt (fourthDet (N + 2)))⁻¹
  have hinv : Tendsto invD atTop (𝓝 0) := tendsto_fourthInvSqrtDet_zero
  have h0core := tendsto_fourthCutoffSq_div_sqrtDet_zero
  have h0 : Tendsto (fun N : ℕ ↦ poly N *
      ((1 / Real.pi ^ 2 : ℝ) *
        ((6144 / (N + 3 : ℝ)) * invD N *
          (Real.pi / (1 / (2 * Real.pi ^ 2)))))) atTop (𝓝 0) := by
    let C : ℝ := (1 / Real.pi ^ 2) * 6144 *
      (Real.pi / (1 / (2 * Real.pi ^ 2)))
    have hC : Tendsto (fun N : ℕ ↦ C *
        ((fourthCrossingCutoff N : ℝ) ^ 2 /
          Real.sqrt (fourthDet (N + 2)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C)).mul h0core
    apply hC.congr'
    filter_upwards with N
    dsimp [poly, invD, C]
    have hx : (N + 3 : ℝ) ≠ 0 := by positivity
    have hs : Real.sqrt (fourthDet (N + 2)) ≠ 0 :=
      (Real.sqrt_pos.2 (fourthDet_pos _)).ne'
    field_simp
  have hmacro : Tendsto (fun N : ℕ ↦ poly N *
      ((1 / Real.pi ^ 2 : ℝ) * (Real.pi ^ 2 * fourthMacroscopicDecay N)))
      atTop (𝓝 0) := by
    have h := tendsto_fourthPolyCutoff_macroscopic_zero
    have hC := (tendsto_const_nhds : Tendsto
      (fun _ : ℕ ↦ (1 / Real.pi ^ 2 : ℝ) * Real.pi ^ 2) atTop
      (𝓝 ((1 / Real.pi ^ 2 : ℝ) * Real.pi ^ 2))).mul h
    have hC0 : Tendsto (fun N : ℕ ↦
        ((1 / Real.pi ^ 2 : ℝ) * Real.pi ^ 2) *
          ((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
            fourthMacroscopicDecay N)) atTop (𝓝 0) := by simpa using hC
    apply hC0.congr'
    filter_upwards with N
    dsimp [poly]
    ring
  let c₁ : ℝ := fourthGlobalRadialRate / 24
  have hc₁ : 0 < c₁ := div_pos fourthGlobalRadialRate_pos (by norm_num)
  have hp₁ := tendsto_fourthPolyCutoff_exp c₁ hc₁
  have hp₁i := hp₁.mul hinv
  have hrad₁ : Tendsto (fun N : ℕ ↦ poly N *
      ((1 / Real.pi ^ 2 : ℝ) *
        (Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          (invD N * (Real.pi / (fourthGlobalRadialRate / 2))))))
      atTop (𝓝 0) := by
    let C : ℝ := (1 / Real.pi ^ 2) *
      (Real.pi / (fourthGlobalRadialRate / 2))
    have hC := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C)).mul hp₁i
    have hC0 : Tendsto (fun N : ℕ ↦ C *
        (((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          Real.exp (-c₁ * (N + 3 : ℝ))) * invD N)) atTop (𝓝 0) := by
      simpa using hC
    apply hC0.congr'
    filter_upwards with N
    dsimp [poly, invD, C, c₁, fourthTaylorRadius]
    ring
  let c₂ : ℝ := 1 / 48
  have hc₂ : 0 < c₂ := by dsimp [c₂]; norm_num
  have hp₂ := tendsto_fourthPolyCutoff_exp c₂ hc₂
  have hp₂i := hp₂.mul hinv
  have hrad₂ : Tendsto (fun N : ℕ ↦ poly N *
      ((1 / Real.pi ^ 2 : ℝ) *
        (Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          (invD N * (Real.pi / (1 / 4 : ℝ)))))) atTop (𝓝 0) := by
    let C : ℝ := (1 / Real.pi ^ 2) * (Real.pi / (1 / 4 : ℝ))
    have hC := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C)).mul hp₂i
    have hC0 : Tendsto (fun N : ℕ ↦ C *
        (((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          Real.exp (-c₂ * (N + 3 : ℝ))) * invD N)) atTop (𝓝 0) := by
      simpa using hC
    apply hC0.congr'
    filter_upwards with N
    dsimp [poly, invD, C, c₂, fourthTaylorRadius]
    ring
  have hge := tendsto_fourthPolyCutoff_gaussianEscape_zero
  have hgei := hge.mul hinv
  have hgauss : Tendsto (fun N : ℕ ↦
      poly N * fourthGaussianFourierTailBound (N + 2)) atTop (𝓝 0) := by
    let C : ℝ := (1 / Real.pi ^ 2) * (Real.pi / (1 / 4 : ℝ))
    have hC := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C)).mul hgei
    have hC0 : Tendsto (fun N : ℕ ↦ C *
        (((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          Real.exp (-(1 / 4 : ℝ) * fourthDualGaussianEscapeRadius (N + 2))) *
            invD N)) atTop (𝓝 0) := by simpa using hC
    apply hC0.congr'
    filter_upwards with N
    dsimp [poly, invD, C, fourthGaussianFourierTailBound]
    ring
  have hall := (((h0.add hmacro).add hrad₁).add hrad₂).add hgauss
  have hall0 : Tendsto (fun N : ℕ ↦
      poly N * ((1 / Real.pi ^ 2 : ℝ) *
        ((6144 / (N + 3 : ℝ)) * invD N *
          (Real.pi / (1 / (2 * Real.pi ^ 2))))) +
      poly N * ((1 / Real.pi ^ 2 : ℝ) *
        (Real.pi ^ 2 * fourthMacroscopicDecay N)) +
      poly N * ((1 / Real.pi ^ 2 : ℝ) *
        (Real.exp (-(fourthGlobalRadialRate / 2) * fourthTaylorRadius N) *
          (invD N * (Real.pi / (fourthGlobalRadialRate / 2))))) +
      poly N * ((1 / Real.pi ^ 2 : ℝ) *
        (Real.exp (-(1 / 4 : ℝ) * fourthTaylorRadius N) *
          (invD N * (Real.pi / (1 / 4 : ℝ))))) +
      poly N * fourthGaussianFourierTailBound (N + 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hall
  apply hall0.congr'
  filter_upwards with N
  dsimp [poly]
  unfold fourthFullAtomError fourthFourierL1ErrorBound
  ring

lemma fourthEndpointNormalized_upper (N : ℕ) :
    (N + 3 : ℝ) *
        (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2)))) ≤
      48000 / (N + 3 : ℝ) ^ 2 := by
  push_cast
  let x : ℝ := N + 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hL0 := fourthIncrementL1_upper_power (N + 2)
  have hL : (fourthIncrementL1 (N + 2) : ℝ) + 1 ≤ 9 * x ^ 3 := by
    have hshift : (N + 2 + 4 : ℝ) ≤ 2 * x := by
      dsimp [x]
      push_cast
      linarith
    have hp : (N + 2 + 4 : ℝ) ^ 3 ≤ (2 * x) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hshift 3
    rw [show (2 * x) ^ 3 = 8 * x ^ 3 by ring] at hp
    have hx3 : 1 ≤ x ^ 3 := by
      have hx1 : 1 ≤ x := by
        dsimp [x]
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      exact one_le_pow₀ hx1
    dsimp [x] at hL0 hp hx3 ⊢
    push_cast at hL0
    linarith
  have hs0 := fourthSqrtDet_lower_power (N + 2)
  have hs : x ^ 6 / 2000 ≤ Real.sqrt (fourthDet (N + 2)) := by
    convert hs0 using 1 <;> dsimp [x] <;> push_cast <;> ring
  have hden : 3 * (x ^ 6 / 2000) ≤
      Real.pi * Real.sqrt (fourthDet (N + 2)) := by
    nlinarith [Real.pi_gt_three, Real.sqrt_pos.2 (fourthDet_pos (N + 2))]
  calc
    x * (8 * ((fourthIncrementL1 (N + 2) : ℝ) + 1) /
        (Real.pi * Real.sqrt (fourthDet (N + 2)))) =
      (x * 8 * ((fourthIncrementL1 (N + 2) : ℝ) + 1)) /
        (Real.pi * Real.sqrt (fourthDet (N + 2))) := by ring
    _ ≤ (x * 8 * (9 * x ^ 3)) / (3 * (x ^ 6 / 2000)) :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
    _ = 48000 / x ^ 2 := by field_simp; ring

lemma tendsto_fourthEndpointNormalized_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) *
        (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2))))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    positivity
  · filter_upwards with N
    exact fourthEndpointNormalized_upper N
  · have hp : Tendsto (fun N : ℕ ↦ (N + 3 : ℝ) ^ 2) atTop atTop := by
      have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).comp
        tendsto_fourthScale_atTop
      apply hr.congr
      intro N
      simp [Function.comp_apply]
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (48000 : ℝ)) atTop (𝓝 48000)).mul
        (tendsto_inv_atTop_zero.comp hp)

lemma fourthIncrementGaussianRate_upper_power (N : ℕ) :
    fourthIncrementGaussianRate (N + 2) ≤
      200000000 / (N + 3 : ℝ) ^ 5 := by
  have hA0 := fourthVarianceA_upper_power (N + 2)
  have hA : fourthVarianceA (N + 2) ≤ 100 * (N + 3 : ℝ) ^ 7 := by
    convert hA0 using 1 <;> push_cast <;> ring
  have hD0 := fourthDet_lower_power (N + 2)
  have hD : (N + 3 : ℝ) ^ 12 / 4000000 ≤ fourthDet (N + 2) := by
    convert hD0 using 1 <;> push_cast <;> ring
  have hx : 0 < (N + 3 : ℝ) := by positivity
  have hDp := fourthDet_pos (N + 2)
  unfold fourthIncrementGaussianRate
  apply (div_le_iff₀ (mul_pos (by norm_num) hDp)).2
  calc
    fourthVarianceA (N + 2) ≤ 100 * (N + 3 : ℝ) ^ 7 := hA
    _ ≤ (200000000 / (N + 3 : ℝ) ^ 5) *
        (2 * fourthDet (N + 2)) := by
      rw [show (200000000 / (N + 3 : ℝ) ^ 5) *
          (2 * fourthDet (N + 2)) =
          (200000000 * (2 * fourthDet (N + 2))) /
            (N + 3 : ℝ) ^ 5 by field_simp]
      apply (le_div_iff₀ (pow_pos hx 5)).2
      calc
        100 * (N + 3 : ℝ) ^ 7 * (N + 3 : ℝ) ^ 5 =
            100 * (N + 3 : ℝ) ^ 12 := by ring
        _ ≤ 200000000 * (2 * fourthDet (N + 2)) := by nlinarith

lemma tendsto_fourthIncrementGaussianRate_zero :
    Tendsto (fun N : ℕ ↦ fourthIncrementGaussianRate (N + 2))
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards with N
    exact (fourthIncrementGaussianRate_pos _).le
  · filter_upwards with N
    exact fourthIncrementGaussianRate_upper_power N
  · have hp : Tendsto (fun N : ℕ ↦ (N + 3 : ℝ) ^ 5) atTop atTop := by
      have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 5 by norm_num)).comp
        tendsto_fourthScale_atTop
      apply hr.congr
      intro N
      simp [Function.comp_apply]
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (200000000 : ℝ)) atTop
        (𝓝 200000000)).mul (tendsto_inv_atTop_zero.comp hp)

lemma tendsto_fourthNormalizedCardAtomError_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) * (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
        fourthFullAtomError N)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (21 : ℕ)] with N hN
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
      (fourthFullAtomError_nonneg N hN))
  · filter_upwards [eventually_ge_atTop (21 : ℕ)] with N hN
    have hcut : 1 ≤ fourthCrossingCutoff N := by
      have hp : 0 < (N + 3 : ℝ) ^ ((8 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by positivity) _
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hp))
    have hcardNat : (2 * fourthCrossingCutoff N + 1) ^ 2 ≤
        9 * fourthCrossingCutoff N ^ 2 := by nlinarith
    have hcard : (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2) ≤
        9 * (fourthCrossingCutoff N : ℝ) ^ 2 := by exact_mod_cast hcardNat
    have herr := fourthFullAtomError_nonneg N hN
    calc
      (N + 3 : ℝ) * (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
          fourthFullAtomError N) =
        ((N + 3 : ℝ) * fourthFullAtomError N) *
          (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((N + 3 : ℝ) * fourthFullAtomError N) *
          (9 * (fourthCrossingCutoff N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcard (mul_nonneg (by positivity) herr)
      _ = 9 * ((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          fourthFullAtomError N) := by ring
  · have h9raw :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (9 : ℝ)) atTop (𝓝 9)).mul
        tendsto_fourthNormalizedFullAtomError_zero
    simpa using h9raw

lemma tendsto_fourthNormalizedRemainder_zero :
    Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) *
        (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2))) +
        (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
          fourthFullAtomError N) +
        2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2))))) atTop (𝓝 0) := by
  have h := (tendsto_fourthEndpointNormalized_zero.add
    tendsto_fourthNormalizedCardAtomError_zero).add
      tendsto_fourthTailNormalized_zero
  have h0 : Tendsto (fun N : ℕ ↦
      (N + 3 : ℝ) *
          (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
            (Real.pi * Real.sqrt (fourthDet (N + 2)))) +
        (N + 3 : ℝ) * ((((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
          fourthFullAtomError N)) +
        (N + 3 : ℝ) *
          (2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
            (2 * fourthIncrementVarianceB (N + 2)))) ) atTop (𝓝 0) := by
    simpa only [add_zero] using h
  apply h0.congr'
  filter_upwards with N
  ring

end

/-! ### Upstream module `Research/FourthLateScale.lean` -/

lemma fourthDet_div_varianceA_le_increment (k : ℕ) :
    fourthDet k / fourthVarianceA k ≤ fourthIncrementVarianceB k := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  apply (div_le_iff₀ hA).2
  rw [fourthDet]
  nlinarith [sq_nonneg (fourthIncrementCovarianceC k)]

lemma fourthTransverseScale_le (k : ℕ) :
    Real.sqrt (2 * fourthDet k / fourthVarianceA k) ≤
      7 * (k + 1 : ℝ) ^ 2 * Real.sqrt (k + 1 : ℝ) := by
  let x : ℝ := k + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hratio : 2 * fourthDet k / fourthVarianceA k ≤ 48 * x ^ 5 := by
    have h := fourthDet_div_varianceA_le_increment k
    have hB := fourthIncrementVarianceB_upper_power k
    calc
      2 * fourthDet k / fourthVarianceA k =
          2 * (fourthDet k / fourthVarianceA k) := by ring
      _ ≤ 2 * fourthIncrementVarianceB k := by gcongr
      _ ≤ 48 * x ^ 5 := by dsimp [x]; linarith
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · rw [mul_pow, mul_pow, Real.sq_sqrt hx]
    dsimp [x] at hratio ⊢
    nlinarith [sq_nonneg ((k + 1 : ℝ) ^ 2)]

lemma fourthTransverseInverse_eq_halfScale (k : ℕ) :
    1 / (2 * (fourthVarianceA k / (2 * fourthDet k)) *
      Real.sqrt (2 * fourthDet k / fourthVarianceA k)) =
      Real.sqrt (2 * fourthDet k / fourthVarianceA k) / 2 := by
  have hA : 0 < fourthVarianceA k := fourthVarianceA_pos' k
  have hD : 0 < fourthDet k := fourthDet_pos k
  have harg : 0 < 2 * fourthDet k / fourthVarianceA k := by positivity
  have hs : Real.sqrt (2 * fourthDet k / fourthVarianceA k) ≠ 0 :=
    (Real.sqrt_pos.2 harg).ne'
  have hs2 := Real.sq_sqrt harg.le
  field_simp at hs2 ⊢
  nlinarith

/-- A coarse but scale-sharp Gaussian strip bound. -/
lemma fourthGaussianStripMass_le_coarse (k T : ℕ) :
    fourthGaussianStripMass k T ≤
      1000000 * ((2 * T + 1 : ℕ) : ℝ) /
        ((k + 1 : ℝ) ^ 3 * Real.sqrt (k + 1 : ℝ)) := by
  have hmain := fourthGaussianStripMass_le k T
  have hD := fourthSqrtDet_lower_power k
  have hL := fourthTransverseScale_le k
  have hinv := fourthTransverseInverse_eq_halfScale k
  have hx : 1 ≤ (k + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hsx : 1 ≤ Real.sqrt (k + 1 : ℝ) := Real.one_le_sqrt.mpr hx
  have hx3 : 1 ≤ (k + 1 : ℝ) ^ 3 := one_le_pow₀ hx
  have hden : 0 < (k + 1 : ℝ) ^ 3 * Real.sqrt (k + 1 : ℝ) := by positivity
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hsD : 0 < Real.sqrt (fourthDet k) := Real.sqrt_pos.2 (fourthDet_pos k)
  have hx6 : 0 < (k + 1 : ℝ) ^ 6 := by positivity
  have hpref : 2 / (Real.pi * Real.sqrt (fourthDet k)) ≤
      2000 / ((k + 1 : ℝ) ^ 6) := by
    have hfirst : 2 / (Real.pi * Real.sqrt (fourthDet k)) ≤
        1 / Real.sqrt (fourthDet k) := by
      rw [show 2 / (Real.pi * Real.sqrt (fourthDet k)) =
        (2 / Real.pi) / Real.sqrt (fourthDet k) by ring]
      apply (div_le_div_iff_of_pos_right hsD).2
      apply (div_le_iff₀ Real.pi_pos).2
      nlinarith
    have hsecond : 1 / Real.sqrt (fourthDet k) ≤
        2000 / ((k + 1 : ℝ) ^ 6) := by
      rw [div_le_div_iff₀ hsD hx6]
      nlinarith
    exact hfirst.trans hsecond
  rw [hinv] at hmain
  calc
    fourthGaussianStripMass k T ≤
      ((2 * T + 1 : ℕ) : ℝ) *
        (2 / (Real.pi * Real.sqrt (fourthDet k))) *
        (Real.exp 1 * 2 *
          (1 + Real.sqrt (2 * fourthDet k / fourthVarianceA k) / 2)) := hmain
    _ ≤ ((2 * T + 1 : ℕ) : ℝ) *
        (2000 / ((k + 1 : ℝ) ^ 6)) *
        (3 * 2 * (1 + (7 * (k + 1 : ℝ) ^ 2 * Real.sqrt (k + 1 : ℝ)) / 2)) := by
      have hinner : Real.exp 1 * 2 *
          (1 + Real.sqrt (2 * fourthDet k / fourthVarianceA k) / 2) ≤
          3 * 2 * (1 + 7 * (k + 1 : ℝ) ^ 2 * Real.sqrt (k + 1 : ℝ) / 2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right he.le (by norm_num))
          (by linarith [hL]) (by positivity) (by positivity)
      calc
        ((2 * T + 1 : ℕ) : ℝ) *
            (2 / (Real.pi * Real.sqrt (fourthDet k))) *
            (Real.exp 1 * 2 *
              (1 + Real.sqrt (2 * fourthDet k / fourthVarianceA k) / 2)) =
          ((2 * T + 1 : ℕ) : ℝ) *
            ((2 / (Real.pi * Real.sqrt (fourthDet k))) *
              (Real.exp 1 * 2 *
                (1 + Real.sqrt (2 * fourthDet k / fourthVarianceA k) / 2))) := by ring
        _ ≤ ((2 * T + 1 : ℕ) : ℝ) *
            ((2000 / ((k + 1 : ℝ) ^ 6)) *
              (3 * 2 * (1 + 7 * (k + 1 : ℝ) ^ 2 *
                Real.sqrt (k + 1 : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hpref hinner (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ 1000000 * ((2 * T + 1 : ℕ) : ℝ) /
        ((k + 1 : ℝ) ^ 3 * Real.sqrt (k + 1 : ℝ)) := by
      have hs_le : Real.sqrt (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · nlinarith [show 1 ≤ (k + 1 : ℝ) ^ 5 from one_le_pow₀ hx]
      have hroot : (k + 1 : ℝ) ^ 3 * Real.sqrt (k + 1 : ℝ) ≤
          (k + 1 : ℝ) ^ 6 := by
        nlinarith [mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ (k + 1 : ℝ) ^ 3)]
      apply (le_div_iff₀ hden).2
      field_simp
      ring_nf
      rw [show (1 + (k : ℝ)) = (k + 1 : ℝ) by ring,
        Real.sq_sqrt (by positivity : 0 ≤ (k + 1 : ℝ))]
      nlinarith

/-! ### Upstream module `Research/FourthLateCutoff.lean` -/

noncomputable def fourthLateBase (N : ℕ) : ℝ :=
  (N + 3 : ℝ) ^ 2 * Real.sqrt ((N + 3 : ℝ) * Real.log (N + 3 : ℝ))

noncomputable def fourthLateCutoff (N : ℕ) : ℕ :=
  Nat.ceil (100 * fourthLateBase N)

lemma fourthLate_log_one_le (N : ℕ) : 1 ≤ Real.log (N + 3 : ℝ) := by
  apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < N + 3)).2
  exact Real.exp_one_lt_three.le.trans (by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    norm_num)

lemma fourthLateBase_one_le (N : ℕ) : 1 ≤ fourthLateBase N := by
  have hx : 1 ≤ (N + 3 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 2))
  have hl := fourthLate_log_one_le N
  have hprod : 1 ≤ (N + 3 : ℝ) * Real.log (N + 3 : ℝ) := by
    simpa only [one_mul] using mul_le_mul hx hl (by norm_num) (by linarith)
  have hs : 1 ≤ Real.sqrt ((N + 3 : ℝ) * Real.log (N + 3 : ℝ)) :=
    Real.one_le_sqrt.mpr hprod
  unfold fourthLateBase
  nlinarith [show 1 ≤ (N + 3 : ℝ) ^ 2 from one_le_pow₀ hx]

lemma fourthLateCutoff_lower (N : ℕ) :
    100 * fourthLateBase N ≤ (fourthLateCutoff N : ℝ) := by
  exact Nat.le_ceil _

lemma fourthLateCutoff_upper (N : ℕ) :
    (fourthLateCutoff N : ℝ) ≤ 101 * fourthLateBase N := by
  have hb := fourthLateBase_one_le N
  have hnonneg : 0 ≤ 100 * fourthLateBase N := by nlinarith
  have hc := Nat.ceil_lt_add_one hnonneg
  unfold fourthLateCutoff
  linarith

lemma fourthLateCutoff_triple_count (N : ℕ) :
    ((2 * (3 * fourthLateCutoff N) + 1 : ℕ) : ℝ) ≤
      607 * fourthLateBase N := by
  push_cast
  have hc := fourthLateCutoff_upper N
  have hb := fourthLateBase_one_le N
  linarith

/-- At the late cutoff, the Gaussian strip has the critical `sqrt(log k)/k` order. -/
lemma fourthGaussianLateStrip_le (N : ℕ) :
    fourthGaussianStripMass (N + 2) (3 * fourthLateCutoff N) ≤
      607000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
  have h := fourthGaussianStripMass_le_coarse (N + 2) (3 * fourthLateCutoff N)
  have hcount := fourthLateCutoff_triple_count N
  have hx : 0 < (N + 3 : ℝ) := by positivity
  have hsx : 0 < Real.sqrt (N + 3 : ℝ) := Real.sqrt_pos.2 hx
  have hlog : 0 ≤ Real.log (N + 3 : ℝ) := (fourthLate_log_one_le N).trans' (by norm_num)
  calc
    fourthGaussianStripMass (N + 2) (3 * fourthLateCutoff N) ≤
        1000000 * ((2 * (3 * fourthLateCutoff N) + 1 : ℕ) : ℝ) /
          ((N + 3 : ℝ) ^ 3 * Real.sqrt (N + 3 : ℝ)) := by
      convert h using 1 <;> push_cast <;> ring
    _ ≤ 1000000 * (607 * fourthLateBase N) /
          ((N + 3 : ℝ) ^ 3 * Real.sqrt (N + 3 : ℝ)) := by
      gcongr
    _ = 607000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
      unfold fourthLateBase
      rw [Real.sqrt_mul hx.le]
      field_simp
      ring

/-- The iid fourth increment has a polynomially tiny tail at the late cutoff. -/
lemma fourthLate_increment_tail_le (N : ℕ) :
    2 * Real.exp (-((fourthLateCutoff N : ℝ) ^ 2) /
      (2 * fourthIncrementVarianceB (N + 2))) ≤
      2 / (N + 3 : ℝ) ^ 4 := by
  let x : ℝ := N + 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : 0 ≤ Real.log x := by
    dsimp [x]
    linarith [fourthLate_log_one_le N]
  have hBpos : 0 < fourthIncrementVarianceB (N + 2) := by
    unfold fourthIncrementVarianceB
    positivity
  have hB := fourthIncrementVarianceB_upper_power (N + 2)
  have hU := fourthLateCutoff_lower N
  have hbaseSq :
      (100 * fourthLateBase N) ^ 2 = 10000 * x ^ 5 * Real.log x := by
    unfold fourthLateBase
    dsimp [x]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hx.le hlog)]
    ring
  have hU2 : 10000 * x ^ 5 * Real.log x ≤ (fourthLateCutoff N : ℝ) ^ 2 := by
    rw [← hbaseSq]
    exact (sq_le_sq₀ (by nlinarith [fourthLateBase_one_le N])
      (by positivity)).2 hU
  have hB' : fourthIncrementVarianceB (N + 2) ≤ 24 * x ^ 5 := by
    convert hB using 1 <;> push_cast <;> dsimp [x] <;> ring
  have hmul := mul_le_mul_of_nonneg_right hB' hlog
  have hratio : 4 * Real.log x ≤
      (fourthLateCutoff N : ℝ) ^ 2 /
        (2 * fourthIncrementVarianceB (N + 2)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hBpos)).2
    calc
      4 * Real.log x * (2 * fourthIncrementVarianceB (N + 2)) ≤
          4 * Real.log x * (2 * (24 * x ^ 5)) := by gcongr
      _ ≤ 10000 * x ^ 5 * Real.log x := by
        have hp : 0 ≤ x ^ 5 * Real.log x := mul_nonneg (by positivity) hlog
        ring_nf
        nlinarith
      _ ≤ _ := hU2
  have hexp : Real.exp (-(fourthLateCutoff N : ℝ) ^ 2 /
      (2 * fourthIncrementVarianceB (N + 2))) ≤ Real.exp (-4 * Real.log x) := by
    apply Real.exp_le_exp.mpr
    calc
      -(fourthLateCutoff N : ℝ) ^ 2 /
          (2 * fourthIncrementVarianceB (N + 2)) =
        -((fourthLateCutoff N : ℝ) ^ 2 /
          (2 * fourthIncrementVarianceB (N + 2))) := by ring
      _ ≤ -4 * Real.log x := by
        simpa only [neg_mul] using neg_le_neg hratio
  have heq : Real.exp (-4 * Real.log x) = 1 / x ^ 4 := by
    rw [show -4 * Real.log x =
      -(Real.log x + Real.log x + Real.log x + Real.log x) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hx]
    ring
  rw [heq] at hexp
  calc
    2 * Real.exp (-((fourthLateCutoff N : ℝ) ^ 2) /
        (2 * fourthIncrementVarianceB (N + 2))) ≤ 2 * (1 / x ^ 4) := by gcongr
    _ = 2 / (N + 3 : ℝ) ^ 4 := by dsimp [x]; ring

/-! ### Upstream module `Research/FourthLateStripRate.lean` -/

section
open _root_.Filter _root_.Topology

lemma sqrt_log_le_two_rpow_third {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (Real.log x) ≤ 2 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := hx.trans' (by norm_num)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hbase := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 2 / 3)
  have hr : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
    calc
      (x ^ ((1 : ℝ) / 3)) ^ 2 =
          (x ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) :=
            (Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 2).symm
      _ = x ^ (((1 : ℝ) / 3) * 2) := (Real.rpow_mul hx0 _ _).symm
      _ = x ^ ((2 : ℝ) / 3) := by ring_nf
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · rw [mul_pow, hr]
    have hrnonneg : 0 ≤ x ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hx0 _
    calc
      Real.log x ≤ x ^ ((2 : ℝ) / 3) / ((2 : ℝ) / 3) := hbase
      _ ≤ 2 ^ 2 * x ^ ((2 : ℝ) / 3) := by nlinarith

lemma fourthLateCutoff_single_count (N : ℕ) :
    ((2 * fourthLateCutoff N + 1 : ℕ) : ℝ) ≤ 203 * fourthLateBase N := by
  push_cast
  have hc := fourthLateCutoff_upper N
  have hb := fourthLateBase_one_le N
  linarith

lemma fourthLateBase_sq (N : ℕ) :
    fourthLateBase N ^ 2 =
      (N + 3 : ℝ) ^ 5 * Real.log (N + 3 : ℝ) := by
  have hx : 0 ≤ (N + 3 : ℝ) := by positivity
  have hl : 0 ≤ Real.log (N + 3 : ℝ) := Real.log_nonneg (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 2)))
  unfold fourthLateBase
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hl)]
  ring

/-- The number of central-strip atoms at the late cutoff is small relative to the older
`N^(8/3)` local-limit cutoff, with exactly the spare cube-root needed for the logarithm. -/
lemma fourthLate_central_count_le (N : ℕ) :
    (((2 * (3 * fourthLateCutoff N) + 1) *
      (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) ≤
      250000 * Real.sqrt (Real.log (N + 3 : ℝ)) *
        (fourthCrossingCutoff N : ℝ) ^ 2 := by
  let x : ℝ := N + 3
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 2))
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hslog : Real.sqrt (Real.log x) ≤ 2 * x ^ ((1 : ℝ) / 3) :=
    sqrt_log_le_two_rpow_third hx
  have htriple := fourthLateCutoff_triple_count N
  have hsingle := fourthLateCutoff_single_count N
  have hcounts :
      (((2 * (3 * fourthLateCutoff N) + 1) *
        (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) ≤
        (607 * fourthLateBase N) * (203 * fourthLateBase N) := by
    push_cast at htriple hsingle ⊢
    exact mul_le_mul htriple hsingle (by nlinarith [fourthLateBase_one_le N])
      (by nlinarith [fourthLateBase_one_le N])
  have hbase := fourthLateBase_sq N
  have hsqrt_sq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hlog
  have hradd : x ^ 5 * x ^ ((1 : ℝ) / 3) = x ^ ((16 : ℝ) / 3) := by
    rw [← Real.rpow_natCast x 5, ← Real.rpow_add (by positivity)]
    congr 2
    ring
  have hcut := fourthCrossingCutoff_sq_lower N
  calc
    (((2 * (3 * fourthLateCutoff N) + 1) *
      (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) ≤
        (607 * fourthLateBase N) * (203 * fourthLateBase N) := hcounts
    _ = (607 * 203 : ℝ) * (x ^ 5 * Real.log x) := by
      rw [← hbase]
      ring
    _ = (607 * 203 : ℝ) *
        (x ^ 5 * (Real.sqrt (Real.log x) ^ 2)) := by rw [hsqrt_sq]
    _ ≤ (607 * 203 : ℝ) *
        (x ^ 5 * (Real.sqrt (Real.log x) * (2 * x ^ ((1 : ℝ) / 3)))) := by
      gcongr
      simpa [pow_two] using
        mul_le_mul_of_nonneg_left hslog (Real.sqrt_nonneg (Real.log x))
    _ = (2 * 607 * 203 : ℝ) * Real.sqrt (Real.log x) *
        x ^ ((16 : ℝ) / 3) := by
      rw [show x ^ 5 * (Real.sqrt (Real.log x) * (2 * x ^ ((1 : ℝ) / 3))) =
        2 * Real.sqrt (Real.log x) * (x ^ 5 * x ^ ((1 : ℝ) / 3)) by ring,
        hradd]
      ring
    _ ≤ 250000 * Real.sqrt (Real.log x) *
        (fourthCrossingCutoff N : ℝ) ^ 2 := by
      have hsnonneg : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hcut hsnonneg]

lemma eventually_fourthLate_atom_error_le :
    ∀ᶠ N : ℕ in atTop,
      (((2 * (3 * fourthLateCutoff N) + 1) *
        (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) * fourthFullAtomError N ≤
        250000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
  have hnorm : ∀ᶠ N : ℕ in atTop,
      (N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
        fourthFullAtomError N ≤ 1 :=
    tendsto_fourthNormalizedFullAtomError_zero.eventually_le_const (by norm_num)
  filter_upwards [hnorm, eventually_ge_atTop (21 : ℕ)] with N hnormN hN
  have hcount := fourthLate_central_count_le N
  have herr : 0 ≤ fourthFullAtomError N := fourthFullAtomError_nonneg N hN
  have hx : 0 < (N + 3 : ℝ) := by positivity
  calc
    (((2 * (3 * fourthLateCutoff N) + 1) *
      (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) * fourthFullAtomError N ≤
        (250000 * Real.sqrt (Real.log (N + 3 : ℝ)) *
          (fourthCrossingCutoff N : ℝ) ^ 2) * fourthFullAtomError N :=
      mul_le_mul_of_nonneg_right hcount herr
    _ = (250000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) *
        ((N + 3 : ℝ) * (fourthCrossingCutoff N : ℝ) ^ 2 *
          fourthFullAtomError N) := by field_simp
    _ ≤ 250000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
      have hfactor : 0 ≤ 250000 * Real.sqrt (Real.log (N + 3 : ℝ)) /
          (N + 3 : ℝ) := by
        exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hx.le
      nlinarith

/-- Full iid small-ball rate at the late cutoff, including atom error and increment truncation. -/
lemma eventually_fourthSignedLateStrip_rate :
    ∀ᶠ N : ℕ in atTop,
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
  filter_upwards [eventually_fourthLate_atom_error_le,
    eventually_ge_atTop (21 : ℕ)] with N herr hN
  have hmaster := fourthSignedStripProbability_le_truncated N
    (3 * fourthLateCutoff N) (fourthLateCutoff N) hN
  have hgauss := fourthGaussianLateStrip_le N
  have htail := fourthLate_increment_tail_le N
  have hx : 1 ≤ (N + 3 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (N + 2))
  have hslog : 1 ≤ Real.sqrt (Real.log (N + 3 : ℝ)) :=
    Real.one_le_sqrt.mpr (fourthLate_log_one_le N)
  have hsmall : 2 / (N + 3 : ℝ) ^ 4 ≤
      2 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hx4 : (N + 3 : ℝ) ≤ (N + 3 : ℝ) ^ 4 := by
      calc
        (N + 3 : ℝ) = (N + 3 : ℝ) * 1 := by ring
        _ ≤ (N + 3 : ℝ) * (N + 3 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hx) (by positivity)
        _ = _ := by ring
    have hs4 := mul_le_mul_of_nonneg_right hslog
      (show 0 ≤ (N + 3 : ℝ) ^ 4 by positivity)
    nlinarith
  calc
    fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        fourthGaussianStripMass (N + 2) (3 * fourthLateCutoff N) +
          (((2 * (3 * fourthLateCutoff N) + 1) *
            (2 * fourthLateCutoff N + 1) : ℕ) : ℝ) * fourthFullAtomError N +
          2 * Real.exp (-((fourthLateCutoff N : ℝ) ^ 2) /
            (2 * fourthIncrementVarianceB (N + 2))) := hmaster
    _ ≤ 607000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) +
        250000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) +
        2 / (N + 3 : ℝ) ^ 4 := by linarith
    _ ≤ 608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := by
      let f := Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)
      have hfac : 0 ≤ f := by dsimp [f]; positivity
      have hs : 2 / (N + 3 : ℝ) ^ 4 ≤ 2 * f := by
        calc
          _ ≤ 2 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ) := hsmall
          _ = 2 * f := by dsimp [f]; ring
      have h607 : 607000000 * Real.sqrt (Real.log (N + 3 : ℝ)) /
          (N + 3 : ℝ) = 607000000 * f := by dsimp [f]; ring
      have h250 : 250000 * Real.sqrt (Real.log (N + 3 : ℝ)) /
          (N + 3 : ℝ) = 250000 * f := by dsimp [f]; ring
      have h608 : 608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) /
          (N + 3 : ℝ) = 608000000 * f := by dsimp [f]; ring
      rw [h607, h250, h608]
      nlinarith

end

/-! ### Upstream module `Research/RecordSubeventRecurrence.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

local instance recordSubeventFairProbability : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

local instance recordSubeventRademacherProbability :
    IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

/-- Any measurable subevents carrying at least one percent of every cone-record mass recur on a
set of positive measure.  No correlation estimate for the subevents themselves is needed. -/
lemma positive_eventLimsup_record_subevents
    {G : ℕ → Set (ℕ → Bool)}
    (hG : ∀ n, MeasurableSet (G n))
    (hsub : ∀ n, G n ⊆ coneRecordEvent n)
    (hmass : ∀ n, coneRecordProbability n ≤
      100 * rademacherMeasure.real (G n))
    (hdiv : Tendsto
      (fun N ↦ ∑ i ∈ Finset.range (N + 1), coneRecordProbability i) atTop atTop) :
    0 < rademacherMeasure (eventLimsup G) := by
  apply kochenStone_of_finite_blocks rademacherMeasure hG (C := 50000) (by norm_num)
  intro K
  obtain ⟨N, hKN, hSq, hT⟩ :=
    tailLarge_of_partialSums_tendsto_atTop coneRecordProbability
      coneRecordProbability_nonneg hdiv K
  refine ⟨N, hKN, ?_⟩
  let s := Finset.Icc K N
  let Sg := ∑ i ∈ s, rademacherMeasure.real (G i)
  let Dg := ∑ i ∈ s, ∑ j ∈ s, rademacherMeasure.real (G i ∩ G j)
  let Sq := ∑ i ∈ s, coneRecordProbability i
  let Tq := ∑ i ∈ Finset.range (N + 1), coneRecordProbability i
  change 1 ≤ Sq at hSq
  change Tq ≤ 2 * Sq at hT
  have hSqSg : Sq ≤ 100 * Sg := by
    dsimp [Sq, Sg]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hmass i
  have hDmono : Dg ≤
      ∑ i ∈ s, ∑ j ∈ s,
        rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent j) := by
    dsimp [Dg]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact MeasureTheory.measureReal_mono (by
      intro ω hω
      exact ⟨hsub i hω.1, hsub j hω.2⟩) (by finiteness)
  have hrecord :
      (∑ i ∈ s, ∑ j ∈ s,
        rademacherMeasure.real (coneRecordEvent i ∩ coneRecordEvent j)) ≤
        Sq + 2 * Sq * Tq := by
    exact coneRecord_correlation_bound K N hKN
  have hSg0 : 0 ≤ Sg := by
    dsimp [Sg]
    exact Finset.sum_nonneg fun i hi ↦ measureReal_nonneg
  change 0 < Sg ∧ Dg ≤ 50000 * Sg ^ 2
  constructor
  · nlinarith
  · nlinarith

end

end

/-! ### Upstream module `Research/GoodRecordReduction.lean` -/

/-- The odd polynomial degree associated to paired-walk record time `n` (with harmless
natural-number totalization at `n=0`). -/
def recordDegree (n : ℕ) : ℕ := 2 * n - 1

lemma measurable_innerRootRatio (n : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦
      (innerRootCount ω n : ℝ) / Real.log (n : ℝ)) := by
  rw [show (fun ω : ℕ → Bool ↦
      (innerRootCount ω n : ℝ) / Real.log (n : ℝ)) =
      fun ω ↦ ((leftRootCount ω n + rightRootCount ω n : ℕ) : ℝ) /
        Real.log (n : ℝ) by
    funext ω
    rw [innerRootCount_eq_left_add_right]]
  exact ((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp
    ((measurable_leftRootCount n).add (measurable_rightRootCount n))).div_const _

/-! ### Upstream module `Research/FourthCrossingMassGate.lean` -/

/-- The number of fourth-integrated weak crossings on the two coefficient twists relevant to
both halves of `[-1,1]`, at the degree attached to cone-record time `n`. -/
noncomputable def twoSidedFourthCrossingCount (ω : ℕ → Bool) (n : ℕ) : ℕ :=
  fourthIntegratedCrossingCount ω (2 * n - 5) +
    fourthIntegratedCrossingCount (oddTwist ω) (2 * n - 5)

/-! ### Upstream module `Research/ConeCrossingTransfer.lean` -/

/-- Turn the Boolean schedule coordinate of an axis word into its set of `true` locations. -/
def axisWordDataEquiv (r : ℕ) :
    AxisWord r ≃ (Finset (Fin r) × (Fin r → Bool)) where
  toFun w := (Finset.univ.filter (fun i ↦ w.1 i = true), w.2)
  invFun d := (fun i ↦ decide (i ∈ d.1), d.2)
  left_inv w := by
    apply Prod.ext
    · funext i
      cases h : w.1 i <;> simp [h]
    · rfl
  right_inv d := by
    apply Prod.ext
    · ext i
      simp
    · rfl

/-- Exact equivalence reconstructing the low-to-high coefficient bits encoded by an
unconstrained axis word. -/
@[simp] lemma mem_axisWordDataEquiv_fst {r : ℕ} (w : AxisWord r) (i : Fin r) :
    i ∈ (axisWordDataEquiv r w).1 ↔ w.1 i = true := by
  simp [axisWordDataEquiv]

@[simp] lemma axisWordDataEquiv_snd {r : ℕ} (w : AxisWord r) :
    (axisWordDataEquiv r w).2 = w.2 := rfl

def axisWordBitsEquiv (r : ℕ) : AxisWord r ≃ (Fin (2 * r) → Bool) :=
  (axisWordDataEquiv r).trans (bitsAxisEquiv r).symm

def axisWordBits {r : ℕ} (w : AxisWord r) : Fin (2 * r) → Bool :=
  axisWordBitsEquiv r w

/-- Extend an axis word to an infinite coefficient sequence, padding by `false`. -/
def axisWordCoefficients {r : ℕ} (w : AxisWord r) : ℕ → Bool :=
  extendBits r (axisWordBits w)

/-- Restrict a longer finite coefficient word to its lowest `2r` coefficients. -/
def lowCoefficientBits {s r : ℕ} (x : Fin (2 * (s + r)) → Bool) : Fin (2 * r) → Bool :=
  fun i ↦ x ⟨i.val, by omega⟩

/-- The terminal axis word is exactly the axis encoding of the low coefficient block. -/
lemma axisWordBits_axisSuffix_bitsAxis {s r : ℕ} (x : Fin (2 * (s + r)) → Bool)
    (hgood : AxisGood (bitsAxisEquiv (s + r) x).1 (bitsAxisEquiv (s + r) x).2) :
    axisWordBits (axisSuffix
      (⟨bitsAxisEquiv (s + r) x, hgood⟩ : AxisGoodPath (s + r))) =
      lowCoefficientBits x := by
  apply (bitsAxisEquiv r).injective
  simp only [axisWordBits, axisWordBitsEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    rw [mem_axisWordDataEquiv_fst, bitsAxisEquiv_schedule]
    simp only [axisSuffix, decide_eq_true_eq]
    rw [bitsAxisEquiv_schedule]
    simp only [lowCoefficientBits]
    have hrev : (Fin.natAdd s i).rev.val = i.rev.val := by
      simp [Fin.rev]
      omega
    simpa only [hrev]
  · funext i
    rw [axisWordDataEquiv_snd, bitsAxisEquiv_sign]
    simp only [axisSuffix]
    rw [bitsAxisEquiv_sign]
    simp only [lowCoefficientBits]
    apply congrArg x
    apply Fin.ext
    simp [Fin.rev]
    omega

/-! ### Upstream module `Research/FourthCrossingFirstMomentGate.lean` -/

/-- Regard a good schedule/sign path as the corresponding unconstrained Boolean axis word. -/
def axisPathWord {n : ℕ} (p : AxisGoodPath n) : AxisWord n :=
  (axisWordDataEquiv n).symm p.1

lemma axisWordBits_axisPathWord {n : ℕ} (p : AxisGoodPath n) :
    axisWordBits (axisPathWord p) = (bitsAxisEquiv n).symm p.1 := by
  simp [axisWordBits, axisWordBitsEquiv, axisPathWord]

/-- Infinite low-to-high coefficient sequence reconstructed from a good axis path. -/
def axisPathCoefficients {n : ℕ} (p : AxisGoodPath n) : ℕ → Bool :=
  axisWordCoefficients (axisPathWord p)

lemma axisPathCoefficients_eq {n : ℕ} (p : AxisGoodPath n) :
    axisPathCoefficients p = extendBits n ((bitsAxisEquiv n).symm p.1) := by
  unfold axisPathCoefficients axisWordCoefficients
  rw [axisWordBits_axisPathWord]

/-- The finite crossing statistic whose first moment remains to be estimated analytically. -/
noncomputable def axisFourthCrossingCount {n : ℕ} (p : AxisGoodPath n) : ℕ :=
  twoSidedFourthCrossingCount (axisPathCoefficients p) n

lemma twoSidedFourthCrossingCount_eq_of_prefix {ω η : ℕ → Bool} {n : ℕ}
    (hn : 3 ≤ n) (h : ∀ i < 2 * n, ω i = η i) :
    twoSidedFourthCrossingCount ω n = twoSidedFourthCrossingCount η n := by
  unfold twoSidedFourthCrossingCount
  congr 1
  · apply fourthIntegratedCrossingCount_eq_of_prefix
    intro i hi
    exact h i (by omega)
  · apply fourthIntegratedCrossingCount_eq_of_prefix
    intro i hi
    unfold oddTwist
    rw [h i (by omega)]

/-! ### Upstream module `Research/ConeFourthCrossingTransfer.lean` -/

lemma axisPath_eq_bitsAxis {n : ℕ} (p : AxisGoodPath n) :
    (⟨bitsAxisEquiv n ((bitsAxisEquiv n).symm p.1), by
      simpa using p.property⟩ : AxisGoodPath n) = p := by
  apply Subtype.ext
  exact (bitsAxisEquiv n).apply_symm_apply p.1

lemma axisSuffix_coefficients_eq_of_lt {s r : ℕ} (p : AxisGoodPath (s + r))
    {i : ℕ} (hi : i < 2 * r) :
    axisWordCoefficients (axisSuffix p) i = axisPathCoefficients p i := by
  let x := (bitsAxisEquiv (s + r)).symm p.1
  have hxgood : AxisGood (bitsAxisEquiv (s + r) x).1
      (bitsAxisEquiv (s + r) x).2 := by simpa [x] using p.property
  have hsuffix := axisWordBits_axisSuffix_bitsAxis x hxgood
  have hp : (⟨bitsAxisEquiv (s + r) x, hxgood⟩ : AxisGoodPath (s + r)) = p := by
    exact axisPath_eq_bitsAxis p
  rw [hp] at hsuffix
  unfold axisWordCoefficients
  rw [extendBits_of_lt _ hi, hsuffix]
  rw [axisPathCoefficients_eq]
  rw [extendBits_of_lt]
  rfl

/-! ### Upstream module `Research/ConeSuffixMoment.lean` -/

section

noncomputable local instance coneSuffixMomentDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Weighted version of the prefix/suffix injection: every terminal word has at most as many good
extensions as there are good prefixes. -/
theorem sum_goodPaths_suffix_le (s r : ℕ) (C : AxisWord r → ℕ) :
    (∑ p : AxisGoodPath (s + r), C (axisSuffix p)) ≤
      Fintype.card (AxisGoodPath s) * ∑ w : AxisWord r, C w := by
  let A := Σ p : AxisGoodPath (s + r), Fin (C (axisSuffix p))
  let B := AxisGoodPath s × Σ w : AxisWord r, Fin (C w)
  let f : A → B := fun z ↦
    (axisGoodPrefix z.1, ⟨axisSuffix z.1, z.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨p₁, j₁⟩ ⟨p₂, j₂⟩ hz
    have hpref : axisGoodPrefix p₁ = axisGoodPrefix p₂ := congrArg Prod.fst hz
    have hsuf : axisSuffix p₁ = axisSuffix p₂ :=
      congrArg (fun z ↦ z.2.1) hz
    have hp : p₁ = p₂ := axisGoodPrefix_suffix_injective s r (Prod.ext hpref hsuf)
    subst p₂
    have hj : j₁ = j₂ := Fin.ext (congrArg (fun z ↦ z.2.2.val) hz)
    rw [hj]
  have hcard := Fintype.card_le_of_injective f hf
  change Fintype.card A ≤ Fintype.card B at hcard
  simp only [A, B, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod] at hcard
  exact hcard

/-- Terminal conditioning inflates the expectation of every nonnegative integer-valued statistic
by at most `(s+r+1)/(s+1)`. -/
theorem goodPaths_suffix_mean_le (s r : ℕ) (C : AxisWord r → ℕ) :
    (∑ p : AxisGoodPath (s + r), (C (axisSuffix p) : ℝ)) /
        Fintype.card (AxisGoodPath (s + r)) ≤
      ((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
        (∑ w : AxisWord r, (C w : ℝ)) / (4 : ℝ) ^ r := by
  have hsumNat := sum_goodPaths_suffix_le s r C
  have hsum : (∑ p : AxisGoodPath (s + r), (C (axisSuffix p) : ℝ)) ≤
      Fintype.card (AxisGoodPath s) * ∑ w : AxisWord r, (C w : ℝ) := by
    exact_mod_cast hsumNat
  have hden : (0 : ℝ) < Fintype.card (AxisGoodPath (s + r)) := by
    exact_mod_cast card_axisGoodPath_pos (s + r)
  apply (div_le_iff₀ hden).2
  have hscale := card_axisGoodPath_scaled_le s r
  have hspos : (0 : ℝ) < s + 1 := by positivity
  have hpow : (0 : ℝ) < 4 ^ r := by positivity
  have hmean_nonneg : 0 ≤ ∑ w : AxisWord r, (C w : ℝ) := by positivity
  calc
    (∑ p : AxisGoodPath (s + r), (C (axisSuffix p) : ℝ)) ≤
        Fintype.card (AxisGoodPath s) * ∑ w : AxisWord r, (C w : ℝ) := hsum
    _ ≤ (((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
        (∑ w : AxisWord r, (C w : ℝ)) / (4 : ℝ) ^ r) *
          Fintype.card (AxisGoodPath (s + r)) := by
      have hm := mul_le_mul_of_nonneg_right hscale hmean_nonneg
      field_simp at hm ⊢
      nlinarith

end

/-! ### Upstream module `Research/FourthCrossingAnalyticSplit.lean` -/

section

noncomputable local instance fourthAnalyticSplitDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A small terminal block which still tends to infinity and captures the logarithmic early-scale
crossings. -/
def earlyPairBlock (n : ℕ) : ℕ := n / 100 + 1

/-- Last crossing-count index visible from `earlyPairBlock n` pairs. -/
def earlyFourthCutoff (n : ℕ) : ℕ := 2 * earlyPairBlock n - 1

/-- The iid two-sided fourth-crossing statistic on a terminal axis word. -/
noncomputable def terminalTwoSidedFourthCount {r : ℕ} (K : ℕ) (w : AxisWord r) : ℕ :=
  fourthIntegratedCrossingCount (axisWordCoefficients w) K +
    fourthIntegratedCrossingCount (oddTwist (axisWordCoefficients w)) K

/-- Crossings after the early cutoff and before the root-bound cutoff. -/
noncomputable def lateAxisFourthCount {n : ℕ} (K : ℕ) (p : AxisGoodPath n) : ℕ :=
  (fourthIntegratedCrossingCount (axisPathCoefficients p) (2 * n - 5) -
      fourthIntegratedCrossingCount (axisPathCoefficients p) K) +
    (fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) (2 * n - 5) -
      fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K)

lemma earlyPairBlock_pos (n : ℕ) : 0 < earlyPairBlock n := by
  unfold earlyPairBlock
  omega

lemma earlyFourthCutoff_lt_bits (n : ℕ) :
    earlyFourthCutoff n < 2 * earlyPairBlock n := by
  unfold earlyFourthCutoff
  have := earlyPairBlock_pos n
  omega

lemma earlyPairBlock_le (n : ℕ) (hn : 2 ≤ n) : earlyPairBlock n ≤ n := by
  unfold earlyPairBlock
  omega

lemma earlyFourthCutoff_le_full (n : ℕ) (hn : 3 ≤ n) :
    earlyFourthCutoff n ≤ 2 * n - 5 := by
  unfold earlyFourthCutoff earlyPairBlock
  omega

lemma terminalTwoSidedFourthCount_axisSuffix {s r : ℕ} (p : AxisGoodPath (s + r))
    (K : ℕ) (hK : K < 2 * r) :
    terminalTwoSidedFourthCount K (axisSuffix p) =
      fourthIntegratedCrossingCount (axisPathCoefficients p) K +
        fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K := by
  unfold terminalTwoSidedFourthCount
  congr 1
  · apply fourthIntegratedCrossingCount_eq_of_prefix
    intro i hi
    exact axisSuffix_coefficients_eq_of_lt p (by omega)
  · apply fourthIntegratedCrossingCount_eq_of_prefix
    intro i hi
    unfold oddTwist
    rw [axisSuffix_coefficients_eq_of_lt p (by omega)]

lemma axisFourthCrossingCount_eq_early_add_late {n K : ℕ} (p : AxisGoodPath n)
    (hK : K ≤ 2 * n - 5) :
    axisFourthCrossingCount p =
      (fourthIntegratedCrossingCount (axisPathCoefficients p) K +
        fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K) +
      lateAxisFourthCount K p := by
  unfold axisFourthCrossingCount twoSidedFourthCrossingCount lateAxisFourthCount
  have hmono₁ := fourthIntegratedCrossingCount_mono (axisPathCoefficients p) hK
  have hmono₂ := fourthIntegratedCrossingCount_mono
    (oddTwist (axisPathCoefficients p)) hK
  omega

lemma early_conditioning_factor_le (n : ℕ) (hn : 100 ≤ n) :
    ((n + 1 : ℝ) / (n - earlyPairBlock n + 1 : ℕ)) ≤ (50 : ℝ) / 49 := by
  have hr : earlyPairBlock n ≤ n := earlyPairBlock_le n (by omega)
  have hdenNat : n - earlyPairBlock n + 1 = n - n / 100 := by
    unfold earlyPairBlock
    omega
  rw [hdenNat]
  have hfloor : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
  have hq : 1 ≤ n / 100 := Nat.le_div_iff_mul_le (by norm_num) |>.2 hn
  have hden : (0 : ℝ) < (n - n / 100 : ℕ) := by
    exact_mod_cast (by omega : 0 < n - n / 100)
  apply (div_le_iff₀ hden).2
  rw [Nat.cast_sub (Nat.div_le_self n 100)]
  push_cast
  have hcast : (100 : ℝ) * (n / 100 : ℕ) ≤ n := by exact_mod_cast hfloor
  have hqcast : (1 : ℝ) ≤ (n / 100 : ℕ) := by exact_mod_cast hq
  nlinarith

/-- Cast the full path along a decomposition `s+r=n` and take its terminal `r` pairs. -/
noncomputable def axisSuffixAlong {n : ℕ} (s r : ℕ) (h : s + r = n)
    (p : AxisGoodPath n) : AxisWord r :=
  axisSuffix (h.symm ▸ p)

lemma terminalTwoSidedFourthCount_axisSuffixAlong {n s r K : ℕ}
    (h : s + r = n) (p : AxisGoodPath n) (hK : K < 2 * r) :
    terminalTwoSidedFourthCount K (axisSuffixAlong s r h p) =
      fourthIntegratedCrossingCount (axisPathCoefficients p) K +
        fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K := by
  subst n
  simpa [axisSuffixAlong] using terminalTwoSidedFourthCount_axisSuffix p K hK

lemma goodPaths_suffix_mean_le_along {n : ℕ} (s r : ℕ) (h : s + r = n)
    (C : AxisWord r → ℕ) :
    (∑ p : AxisGoodPath n, (C (axisSuffixAlong s r h p) : ℝ)) /
        Fintype.card (AxisGoodPath n) ≤
      ((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
        (∑ w : AxisWord r, (C w : ℝ)) / (4 : ℝ) ^ r := by
  subst n
  simpa [axisSuffixAlong] using goodPaths_suffix_mean_le s r C

end

/-! ### Upstream module `Research/FourthCrossingFirstMomentRelaxed.lean` -/

/-! ### Upstream module `Research/FourthCrossingAnalyticSplitRelaxed.lean` -/

/-! ### Upstream module `Research/FourthIidPointwiseDefinitions.lean` -/

noncomputable def terminalTwoSidedFourthIndicator {r : ℕ} (w : AxisWord r) (k : ℕ) : ℕ :=
  fourthIntegratedCrossingIndicator (axisWordCoefficients w) k +
    fourthIntegratedCrossingIndicator (oddTwist (axisWordCoefficients w)) k

lemma terminalTwoSidedFourthCount_eq_sum {r : ℕ} (K : ℕ) (w : AxisWord r) :
    terminalTwoSidedFourthCount K w =
      ∑ k ∈ Finset.range K, terminalTwoSidedFourthIndicator w k := by
  unfold terminalTwoSidedFourthCount terminalTwoSidedFourthIndicator
  rw [fourthIntegratedCrossingCount_eq_sum, fourthIntegratedCrossingCount_eq_sum,
    ← Finset.sum_add_distrib]

lemma terminalTwoSidedFourthIndicator_le_two {r : ℕ} (w : AxisWord r) (k : ℕ) :
    terminalTwoSidedFourthIndicator w k ≤ 2 := by
  unfold terminalTwoSidedFourthIndicator fourthIntegratedCrossingIndicator
  split_ifs <;> omega

lemma sum_terminalIndicator_early_le (r K : ℕ) :
    (∑ k ∈ Finset.range K,
      ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) ≤
      2 * K * (4 : ℝ) ^ r := by
  calc
    (∑ k ∈ Finset.range K,
      ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) ≤
        ∑ _k ∈ Finset.range K, ∑ _w : AxisWord r, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro w hw
      exact_mod_cast terminalTwoSidedFourthIndicator_le_two w k
    _ = 2 * K * (4 : ℝ) ^ r := by
      have hc : Fintype.card (AxisWord r) = 4 ^ r := card_axisWord r
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.card_univ, hc]
      push_cast
      ring

lemma sum_recip_eq_harmonic (M : ℕ) :
    (∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1 : ℝ)) = (harmonic M : ℝ) := by
  induction M with
  | zero => simp [harmonic_zero]
  | succ M ih =>
      rw [Finset.sum_range_succ, harmonic_succ]
      push_cast
      rw [ih]
      simp [div_eq_mul_inv]

/-! ### Upstream module `Research/FiniteWordPrefix.lean` -/

def splitBoolWordEquiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) :=
  (Equiv.piCongrLeft (fun _ : Fin (a + b) ↦ Bool) finSumFinEquiv).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ ↦ Bool))

/-! ### Upstream module `Research/FourthIidLengthIndependence.lean` -/

noncomputable def bitsTwoSidedFourthIndicator {r : ℕ}
    (x : Fin (2 * r) → Bool) (k : ℕ) : ℕ :=
  fourthIntegratedCrossingIndicator (extendBits r x) k +
    fourthIntegratedCrossingIndicator (oddTwist (extendBits r x)) k

lemma sum_axisWord_indicator_eq_bits (r k : ℕ) :
    (∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) =
      ∑ x : Fin (2 * r) → Bool, (bitsTwoSidedFourthIndicator x k : ℝ) := by
  change (∑ w : AxisWord r,
      (bitsTwoSidedFourthIndicator (axisWordBitsEquiv r w) k : ℝ)) = _
  exact Equiv.sum_comp (axisWordBitsEquiv r) (fun x ↦ (bitsTwoSidedFourthIndicator x k : ℝ))

lemma fourthSum_congr_prefix {ω τ : ℕ → Bool} {k : ℕ}
    (h : ∀ i ≤ k, ω i = τ i) :
    fourthIntegratedRademacherSum ω k = fourthIntegratedRademacherSum τ k := by
  rw [fourthIntegratedRademacherSum_eq_weighted_choose,
    fourthIntegratedRademacherSum_eq_weighted_choose]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by
    have := Finset.mem_range.mp hi
    omega
  rw [h i hik]

lemma fourthIndicator_congr_prefix {ω τ : ℕ → Bool} {k : ℕ}
    (h : ∀ i ≤ k + 1, ω i = τ i) :
    fourthIntegratedCrossingIndicator ω k = fourthIntegratedCrossingIndicator τ k := by
  unfold fourthIntegratedCrossingIndicator
  rw [fourthSum_congr_prefix (fun i hi ↦ h i (by omega)),
    fourthSum_congr_prefix h]

/-- Split a word of `2(r+s)` coefficient bits into its first `2r` bits and remaining `2s` bits. -/
def splitPairBitsEquiv (r s : ℕ) :
    (Fin (2 * (r + s)) → Bool) ≃
      ((Fin (2 * r) → Bool) × (Fin (2 * s) → Bool)) :=
  (Equiv.piCongrLeft (fun _ : Fin (2 * (r + s)) ↦ Bool)
    (Fin.castOrderIso (by omega : 2 * r + 2 * s = 2 * (r + s)))).symm.trans
      (splitBoolWordEquiv (2 * r) (2 * s))

lemma extendBits_split_fst {r s : ℕ} (x : Fin (2 * (r + s)) → Bool)
    (i : ℕ) (hi : i < 2 * r) :
    extendBits (r + s) x i =
      extendBits r (splitPairBitsEquiv r s x).1 i := by
  rw [extendBits_of_lt _ (by omega), extendBits_of_lt _ hi]
  rfl

lemma bitsIndicator_split_fst {r s k : ℕ} (x : Fin (2 * (r + s)) → Bool)
    (hk : k + 2 ≤ 2 * r) :
    bitsTwoSidedFourthIndicator x k =
      bitsTwoSidedFourthIndicator (splitPairBitsEquiv r s x).1 k := by
  unfold bitsTwoSidedFourthIndicator
  congr 1
  · apply fourthIndicator_congr_prefix
    intro i hi
    exact extendBits_split_fst x i (by omega)
  · apply fourthIndicator_congr_prefix
    intro i hi
    unfold oddTwist
    rw [extendBits_split_fst x i (by omega)]

/-- Once an edge is contained in a finite iid word, appending independent bits does not change its
crossing probability. -/
lemma iidFourthIndicator_probability_length_independent (r s k : ℕ)
    (hk : k + 2 ≤ 2 * r) :
    (∑ w : AxisWord (r + s), (terminalTwoSidedFourthIndicator w k : ℝ)) /
        (4 : ℝ) ^ (r + s) =
      (∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) /
        (4 : ℝ) ^ r := by
  rw [sum_axisWord_indicator_eq_bits, sum_axisWord_indicator_eq_bits]
  have hsum :
      (∑ x : Fin (2 * (r + s)) → Bool, (bitsTwoSidedFourthIndicator x k : ℝ)) =
        (4 : ℝ) ^ s *
          ∑ y : Fin (2 * r) → Bool, (bitsTwoSidedFourthIndicator y k : ℝ) := by
    calc
      _ = ∑ z : (Fin (2 * r) → Bool) × (Fin (2 * s) → Bool),
          (bitsTwoSidedFourthIndicator z.1 k : ℝ) := by
        rw [← Equiv.sum_comp (splitPairBitsEquiv r s)
          (fun z ↦ (bitsTwoSidedFourthIndicator z.1 k : ℝ))]
        apply Finset.sum_congr rfl
        intro x hx
        rw [bitsIndicator_split_fst x hk]
      _ = (4 : ℝ) ^ s *
          ∑ y : Fin (2 * r) → Bool, (bitsTwoSidedFourthIndicator y k : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, nsmul_eq_mul]
        simp
        rw [← Finset.mul_sum]
        congr 1
        rw [pow_mul]
        norm_num
  rw [hsum, pow_add]
  have hr : (0 : ℝ) < 4 ^ r := by positivity
  have hs : (0 : ℝ) < 4 ^ s := by positivity
  field_simp

/-- Smallest paired-word length containing coefficient edge `k`. -/
def fourthEdgePairLength (k : ℕ) : ℕ := (k + 3) / 2

lemma fourthEdgePairLength_contains (k : ℕ) :
    k + 2 ≤ 2 * fourthEdgePairLength k := by
  unfold fourthEdgePairLength
  omega

lemma fourthEdgePairLength_minimal {r k : ℕ} (hk : k + 2 ≤ 2 * r) :
    fourthEdgePairLength k ≤ r := by
  unfold fourthEdgePairLength
  omega

/-! ### Upstream module `Research/FourthIidTwistSymmetry.lean` -/

def finiteOddTwist {m : ℕ} (x : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ if Even i.val then x i else !(x i)

lemma finiteOddTwist_involution {m : ℕ} (x : Fin m → Bool) :
    finiteOddTwist (finiteOddTwist x) = x := by
  funext i
  by_cases hi : Even i.val <;> simp [finiteOddTwist, hi]

noncomputable def finiteOddTwistEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := finiteOddTwist
  invFun := finiteOddTwist
  left_inv := finiteOddTwist_involution
  right_inv := finiteOddTwist_involution

lemma extendBits_finiteOddTwist {r : ℕ} (x : Fin (2 * r) → Bool) (i : ℕ)
    (hi : i < 2 * r) :
    extendBits r (finiteOddTwist x) i = oddTwist (extendBits r x) i := by
  rw [extendBits_of_lt _ hi]
  unfold finiteOddTwist oddTwist
  rw [extendBits_of_lt _ hi]

lemma fourthIndicator_twist_finite {r k : ℕ} (x : Fin (2 * r) → Bool)
    (hk : k + 2 ≤ 2 * r) :
    fourthIntegratedCrossingIndicator
        (oddTwist (extendBits r (finiteOddTwist x))) k =
      fourthIntegratedCrossingIndicator (extendBits r x) k := by
  apply fourthIndicator_congr_prefix
  intro i hi
  rw [← extendBits_finiteOddTwist (finiteOddTwist x) i (by omega),
    finiteOddTwist_involution]

lemma sum_fourthIndicator_oddTwist_eq (r k : ℕ) (hk : k + 2 ≤ 2 * r) :
    (∑ x : Fin (2 * r) → Bool,
        (fourthIntegratedCrossingIndicator (oddTwist (extendBits r x)) k : ℝ)) =
      ∑ x : Fin (2 * r) → Bool,
        (fourthIntegratedCrossingIndicator (extendBits r x) k : ℝ) := by
  calc
    _ = ∑ x : Fin (2 * r) → Bool,
        (fourthIntegratedCrossingIndicator
          (oddTwist (extendBits r (finiteOddTwistEquiv (2 * r) x))) k : ℝ) := by
      symm
      exact Equiv.sum_comp (finiteOddTwistEquiv (2 * r))
        (fun x ↦ (fourthIntegratedCrossingIndicator (oddTwist (extendBits r x)) k : ℝ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      change (fourthIntegratedCrossingIndicator
        (oddTwist (extendBits r (finiteOddTwist x))) k : ℝ) = _
      rw [fourthIndicator_twist_finite x hk]

/-- Under iid signs the original and odd-twisted edge indicators have exactly equal finite sums. -/
lemma sum_twoSidedFourthIndicator_eq_two_mul (r k : ℕ) (hk : k + 2 ≤ 2 * r) :
    (∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) =
      2 * ∑ x : Fin (2 * r) → Bool,
        (fourthIntegratedCrossingIndicator (extendBits r x) k : ℝ) := by
  rw [sum_axisWord_indicator_eq_bits]
  simp_rw [bitsTwoSidedFourthIndicator]
  push_cast
  rw [Finset.sum_add_distrib, sum_fourthIndicator_oddTwist_eq r k hk]
  ring

/-! ### Upstream module `Research/AxisPathCylinder.lean` -/

section
open _root_.MeasureTheory _root_.Set
def coefficientPrefixMap (n : ℕ) :
    (ℕ → Bool) → ((Finset.range (2 * n) : Finset ℕ) → Bool) :=
  fun ω i ↦ ω i

/-- Cylinder generated by an arbitrary finite collection of good axis paths. -/
def axisPathCylinder (n : ℕ) (A : Finset (AxisGoodPath n)) : Set (ℕ → Bool) :=
  coefficientPrefixMap n ⁻¹'
    (axisGoodPrefixMap n '' (A : Set (AxisGoodPath n)))

lemma axisGoodPrefixMap_apply_eq_coefficients {n : ℕ} (p : AxisGoodPath n)
    (i : (Finset.range (2 * n) : Finset ℕ)) :
    axisGoodPrefixMap n p i = axisPathCoefficients p i.val := by
  unfold axisGoodPrefixMap bitsToRangePrefix
  rw [axisPathCoefficients_eq, extendBits_of_lt]

lemma mem_axisPathCylinder_iff (n : ℕ) (A : Finset (AxisGoodPath n)) (ω : ℕ → Bool) :
    ω ∈ axisPathCylinder n A ↔
      ∃ p ∈ A, ∀ i < 2 * n, axisPathCoefficients p i = ω i := by
  simp only [axisPathCylinder, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨p, hp, heq⟩
    refine ⟨p, hp, fun i hi ↦ ?_⟩
    have h := congrFun heq ⟨i, Finset.mem_range.mpr hi⟩
    rw [axisGoodPrefixMap_apply_eq_coefficients] at h
    exact h
  · rintro ⟨p, hp, heq⟩
    refine ⟨p, hp, ?_⟩
    funext i
    rw [axisGoodPrefixMap_apply_eq_coefficients]
    exact heq i (Finset.mem_range.mp i.property)

lemma axisPathCylinder_subset_coneRecord (n : ℕ) (A : Finset (AxisGoodPath n)) :
    axisPathCylinder n A ⊆ coneRecordEvent n := by
  intro ω hω
  obtain ⟨p, hp, heq⟩ := (mem_axisPathCylinder_iff n A ω).mp hω
  have hpcone : axisPathCoefficients p ∈ coneRecordEvent n := by
    rw [axisPathCoefficients_eq]
    exact (coneRecord_extend_iff_axisGood _).mpr (by simpa using p.property)
  apply (isConeRecord_iff_of_prefix (ω := axisPathCoefficients p) (η := ω) heq).mp
  exact hpcone

/-- Every finite set of good paths has exactly its cardinality divided by `4^n` as cylinder mass. -/
lemma axisPathCylinder_measure_eq (n : ℕ) (A : Finset (AxisGoodPath n)) :
    rademacherMeasure.real (axisPathCylinder n A) =
      (A.card : ℝ) / (4 : ℝ) ^ n := by
  let S := Finset.range (2 * n)
  let E : Set (S → Bool) := axisGoodPrefixMap n '' (A : Set (AxisGoodPath n))
  have hm := rademacherMeasure_prefix_preimage S E
  have hc : E.ncard = A.card := by
    dsimp [E]
    rw [Set.ncard_image_of_injective _ (axisGoodPrefixMap_injective n),
      Set.ncard_coe_finset]
  change rademacherMeasure.real (coefficientPrefixMap n ⁻¹' E) = _
  unfold coefficientPrefixMap
  rw [Measure.real, hm, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hc]
  change (A.card : ℝ) / ((2 ^ S.card : ℕ) : ℝ) = (A.card : ℝ) / (4 : ℝ) ^ n
  rw [show S.card = 2 * n by simp [S]]
  congr 1
  push_cast
  rw [pow_mul]
  norm_num

end

/-! ### Upstream module `Research/HighThresholdRootGate.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
/-- Cone records with root ratio at most `0.63`, much closer to the conjectured `2/pi`. -/
def highThresholdLowRootConeRecordEvent (n : ℕ) : Set (ℕ → Bool) :=
  coneRecordEvent n ∩
    {ω | (innerRootCount ω (recordDegree n) : ℝ) /
      Real.log (recordDegree n : ℝ) ≤ (63 : ℝ) / 100}

lemma measurableSet_highThresholdLowRootConeRecordEvent (n : ℕ) :
    MeasurableSet (highThresholdLowRootConeRecordEvent n) := by
  exact (measurableSet_coneRecordEvent n).inter
    (measurableSet_le (measurable_innerRootRatio (recordDegree n)) measurable_const)

lemma highThresholdLowRootConeRecordEvent_subset (n : ℕ) :
    highThresholdLowRootConeRecordEvent n ⊆ coneRecordEvent n := inter_subset_left

lemma sixty_three_hundredths_lt_two_div_pi :
    (63 : ℝ) / 100 < 2 / Real.pi := by
  have hp := Real.pi_pos
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hp).2
  nlinarith [Real.pi_lt_d20]

def paddedHighThresholdLowRootConeRecordEvent (K n : ℕ) : Set (ℕ → Bool) :=
  if n < K then coneRecordEvent n else highThresholdLowRootConeRecordEvent n

lemma measurableSet_paddedHighThresholdLowRootConeRecordEvent (K n : ℕ) :
    MeasurableSet (paddedHighThresholdLowRootConeRecordEvent K n) := by
  unfold paddedHighThresholdLowRootConeRecordEvent
  split_ifs
  · exact measurableSet_coneRecordEvent n
  · exact measurableSet_highThresholdLowRootConeRecordEvent n

lemma paddedHighThresholdLowRootConeRecordEvent_subset (K n : ℕ) :
    paddedHighThresholdLowRootConeRecordEvent K n ⊆ coneRecordEvent n := by
  unfold paddedHighThresholdLowRootConeRecordEvent
  split_ifs
  · exact Subset.rfl
  · exact highThresholdLowRootConeRecordEvent_subset n

/-- One percent eventual relative mass at root ratio `0.63` disproves the claimed `2/pi` limit. -/
theorem erdos_521_negative_of_highThresholdLowRootRecord_mass
    (hmass : ∀ᶠ n : ℕ in atTop,
      coneRecordProbability n ≤
        100 * rademacherMeasure.real (highThresholdLowRootConeRecordEvent n)) :
    ¬ Claim := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hmass
  let G := paddedHighThresholdLowRootConeRecordEvent K
  have hGall : ∀ n, coneRecordProbability n ≤
      100 * rademacherMeasure.real (G n) := by
    intro n
    by_cases hn : n < K
    · change coneRecordProbability n ≤
        100 * rademacherMeasure.real (paddedHighThresholdLowRootConeRecordEvent K n)
      rw [paddedHighThresholdLowRootConeRecordEvent, if_pos hn]
      change coneRecordProbability n ≤ 100 * coneRecordProbability n
      nlinarith [coneRecordProbability_nonneg n]
    · change coneRecordProbability n ≤
        100 * rademacherMeasure.real (paddedHighThresholdLowRootConeRecordEvent K n)
      rw [paddedHighThresholdLowRootConeRecordEvent, if_neg hn]
      exact hK n (Nat.le_of_not_gt hn)
  have hpositive : 0 < rademacherMeasure (eventLimsup G) :=
    positive_eventLimsup_record_subevents
      (fun n ↦ measurableSet_paddedHighThresholdLowRootConeRecordEvent K n)
      (fun n ↦ paddedHighThresholdLowRootConeRecordEvent_subset K n)
      hGall coneRecordPartialSums_tendsto_atTop
  intro hclaim
  obtain ⟨ω, hωG, hωlim⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpositive.ne'
      (ae_restrict_of_ae hclaim)
  have hlarge : ∀ᶠ d : ℕ in atTop,
      (63 : ℝ) / 100 < (realRootCount ω d : ℝ) / Real.log (d : ℝ) :=
    hωlim.eventually (Ioi_mem_nhds sixty_three_hundredths_lt_two_div_pi)
  obtain ⟨L, hL⟩ := eventually_atTop.1 hlarge
  have htail := Set.mem_iInter.mp hωG (max K (L + 1))
  simp only [eventTail, Set.mem_iUnion] at htail
  obtain ⟨n, hn, hnG⟩ := htail
  have hnK : K ≤ n := (le_max_left K (L + 1)).trans hn
  have hnL : L + 1 ≤ n := (le_max_right K (L + 1)).trans hn
  have hnpos : 0 < n := by omega
  have hnlow : ω ∈ highThresholdLowRootConeRecordEvent n := by
    change ω ∈ paddedHighThresholdLowRootConeRecordEvent K n at hnG
    rw [paddedHighThresholdLowRootConeRecordEvent,
      if_neg (Nat.not_lt.mpr hnK)] at hnG
    exact hnG
  let m := n - 1
  have hmn : m + 1 = n := by dsimp [m]; omega
  have hdeg : 2 * m + 1 = recordDegree n := by dsimp [m, recordDegree]; omega
  have hrec : IsConeRecord (rademacherIncrement ω) (m + 1) := by
    rw [hmn]
    exact hnlow.1
  have heq : innerRootCount ω (recordDegree n) = realRootCount ω (recordDegree n) := by
    rw [← hdeg]
    exact coneRecord_innerRootCount_eq hrec
  have hdegreeL : L ≤ recordDegree n := by dsimp [recordDegree]; omega
  have hhigh := hL (recordDegree n) hdegreeL
  have hlow := hnlow.2
  change (innerRootCount ω (recordDegree n) : ℝ) /
      Real.log (recordDegree n : ℝ) ≤ (63 : ℝ) / 100 at hlow
  rw [heq] at hlow
  linarith

end

/-! ### Upstream module `Research/HighThresholdFourthCrossingGate.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

noncomputable local instance highFourthGateDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance highFourthGateFairProbability : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

local instance highFourthGateRademacherProbability : IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

noncomputable def highThresholdFourthAxisPaths (n : ℕ) : Finset (AxisGoodPath n) :=
  Finset.univ.filter fun p ↦
    (axisFourthCrossingCount p : ℝ) + 10 ≤
      (63 : ℝ) / 100 * Real.log (recordDegree n : ℝ)

/-- The finite-prefix cylinder of cone paths passing the `0.63 log` fourth-crossing budget. -/
def highThresholdFourthCrossingConeRecordEvent (n : ℕ) : Set (ℕ → Bool) :=
  axisPathCylinder n (highThresholdFourthAxisPaths n)

lemma highThresholdFourthCrossingConeRecordEvent_subset_cone (n : ℕ) :
    highThresholdFourthCrossingConeRecordEvent n ⊆ coneRecordEvent n :=
  axisPathCylinder_subset_coneRecord n _

lemma highThresholdFourthCrossingRecord_measure_eq (n : ℕ) :
    rademacherMeasure.real (highThresholdFourthCrossingConeRecordEvent n) =
      ((highThresholdFourthAxisPaths n).card : ℝ) / (4 : ℝ) ^ n :=
  axisPathCylinder_measure_eq n _

lemma highThresholdFourthCrossing_subset_lowRoot {n : ℕ} (hn : 3 ≤ n) :
    highThresholdFourthCrossingConeRecordEvent n ⊆
      highThresholdLowRootConeRecordEvent n := by
  intro ω hω
  obtain ⟨p, hp, heq⟩ :=
    (mem_axisPathCylinder_iff n (highThresholdFourthAxisPaths n) ω).mp hω
  have hcone := highThresholdFourthCrossingConeRecordEvent_subset_cone n hω
  refine ⟨hcone, ?_⟩
  have hcountEq : axisFourthCrossingCount p = twoSidedFourthCrossingCount ω n := by
    unfold axisFourthCrossingCount
    exact twoSidedFourthCrossingCount_eq_of_prefix hn heq
  have hpBudget : (axisFourthCrossingCount p : ℝ) + 10 ≤
      (63 : ℝ) / 100 * Real.log (recordDegree n : ℝ) := by
    simpa [highThresholdFourthAxisPaths] using hp
  have hdeg : recordDegree n = (2 * n - 5) + 4 := by
    unfold recordDegree
    omega
  have hright := rightRootCount_le_fourthIntegratedCrossingCount_add_five ω (2 * n - 5)
  have hleft := rightRootCount_le_fourthIntegratedCrossingCount_add_five
    (oddTwist ω) (2 * n - 5)
  rw [rightRootCount_oddTwist, ← hdeg] at hleft
  rw [← hdeg] at hright
  have hinner : innerRootCount ω (recordDegree n) ≤
      twoSidedFourthCrossingCount ω n + 10 := by
    rw [innerRootCount_eq_left_add_right]
    unfold twoSidedFourthCrossingCount
    omega
  have hlog : 0 < Real.log (recordDegree n : ℝ) := by
    apply Real.log_pos
    have : 1 < recordDegree n := by unfold recordDegree; omega
    exact_mod_cast this
  apply (div_le_iff₀ hlog).2
  have hcast : (innerRootCount ω (recordDegree n) : ℝ) ≤
      (twoSidedFourthCrossingCount ω n : ℝ) + 10 := by exact_mod_cast hinner
  calc
    (innerRootCount ω (recordDegree n) : ℝ) ≤
        (twoSidedFourthCrossingCount ω n : ℝ) + 10 := hcast
    _ = (axisFourthCrossingCount p : ℝ) + 10 := by rw [hcountEq]
    _ ≤ (63 : ℝ) / 100 * Real.log (recordDegree n : ℝ) := hpBudget

/-- One percent relative mass of the high-threshold crossing cylinder proves `not Claim`. -/
theorem erdos_521_negative_of_highThresholdFourthCrossing_mass
    (hmass : ∀ᶠ n : ℕ in atTop,
      coneRecordProbability n ≤
        100 * rademacherMeasure.real (highThresholdFourthCrossingConeRecordEvent n)) :
    ¬ Claim := by
  apply erdos_521_negative_of_highThresholdLowRootRecord_mass
  filter_upwards [hmass, eventually_ge_atTop (3 : ℕ)] with n hn hn3
  calc
    coneRecordProbability n ≤
        100 * rademacherMeasure.real (highThresholdFourthCrossingConeRecordEvent n) := hn
    _ ≤ 100 * rademacherMeasure.real (highThresholdLowRootConeRecordEvent n) := by
      exact mul_le_mul_of_nonneg_left
        (MeasureTheory.measureReal_mono (μ := rademacherMeasure)
          (highThresholdFourthCrossing_subset_lowRoot hn3)) (by norm_num)

end

end

/-! ### Upstream module `Research/HighThresholdFirstMomentGate.lean` -/

section
open _root_.Filter _root_.MeasureTheory _root_.Set
section

noncomputable local instance highFirstMomentDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- At logarithmic scale at least `100000`, mean `0.623 L` leaves more than one percent of a finite
population below the `0.63 L-10` crossing threshold. -/
lemma card_le_hundred_highThreshold_of_sum_le {α : Type*} [Fintype α]
    (C : α → ℕ) (L : ℝ) (hL : 100000 ≤ L)
    (hsum : (∑ x : α, (C x : ℝ)) ≤
      (623 : ℝ) / 1000 * Fintype.card α * L) :
    Fintype.card α ≤ 100 * Fintype.card {x : α //
      (C x : ℝ) + 10 ≤ (63 : ℝ) / 100 * L} := by
  let G : Finset α := Finset.univ.filter fun x ↦
    (C x : ℝ) + 10 ≤ (63 : ℝ) / 100 * L
  let B : Finset α := Finset.univ \ G
  have hlow (x : α) (hx : x ∈ B) :
      (6299 : ℝ) / 10000 * L ≤ (C x : ℝ) := by
    have hxnot : ¬((C x : ℝ) + 10 ≤ (63 : ℝ) / 100 * L) := by
      have hxG : x ∉ G := by simpa [B] using hx
      simpa [G] using hxG
    have hthreshold : (6299 : ℝ) / 10000 * L + 10 ≤
        (63 : ℝ) / 100 * L := by nlinarith
    linarith
  have hBsum : (B.card : ℝ) * ((6299 : ℝ) / 10000 * L) ≤
      ∑ x ∈ B, (C x : ℝ) := by
    calc
      (B.card : ℝ) * ((6299 : ℝ) / 10000 * L) =
          ∑ x ∈ B, (6299 : ℝ) / 10000 * L := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (C x : ℝ) := Finset.sum_le_sum fun x hx ↦ hlow x hx
  have hsubsum : (∑ x ∈ B, (C x : ℝ)) ≤ ∑ x : α, (C x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun _ _ _ ↦ by positivity)
  have hBG : B.card + G.card = Fintype.card α := by
    have h := Finset.card_sdiff_add_card (Finset.univ : Finset α) G
    rw [Finset.union_eq_left.mpr (Finset.subset_univ G)] at h
    simpa [B] using h
  have hcardR : (Fintype.card α : ℝ) ≤ 100 * (G.card : ℝ) := by
    have hLpos : 0 < L := by linarith
    have hBG' : (B.card : ℝ) + (G.card : ℝ) = Fintype.card α := by exact_mod_cast hBG
    nlinarith [hBsum.trans (hsubsum.trans hsum)]
  have hGcard : G.card = Fintype.card {x : α //
      (C x : ℝ) + 10 ≤ (63 : ℝ) / 100 * L} := by
    rw [Fintype.card_subtype]
  rw [← hGcard]
  exact_mod_cast hcardR

/-- Improved conditional first-moment gate: `0.623 log(2n-1)` suffices. -/
theorem erdos_521_negative_of_highThreshold_firstMoment
    (hmean : ∀ᶠ n : ℕ in atTop,
      (∑ p : AxisGoodPath n, (axisFourthCrossingCount p : ℝ)) ≤
        (623 : ℝ) / 1000 * Fintype.card (AxisGoodPath n) *
          Real.log (recordDegree n : ℝ)) :
    ¬ Claim := by
  apply erdos_521_negative_of_highThresholdFourthCrossing_mass
  have hlogNat : ∀ᶠ n : ℕ in atTop, (100000 : ℝ) ≤ Real.log (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop 100000)
  filter_upwards [hmean, hlogNat, eventually_ge_atTop (3 : ℕ)] with n hn hlogn hn3
  have hnrec : n ≤ recordDegree n := by unfold recordDegree; omega
  have hlogmono : Real.log (n : ℝ) ≤ Real.log (recordDegree n : ℝ) := by
    apply Real.strictMonoOn_log.monotoneOn
    · exact Set.mem_Ioi.mpr (by positivity)
    · apply Set.mem_Ioi.mpr
      have : 0 < recordDegree n := by unfold recordDegree; omega
      exact_mod_cast this
    · exact_mod_cast hnrec
  have hlog : (100000 : ℝ) ≤ Real.log (recordDegree n : ℝ) := hlogn.trans hlogmono
  have hcard := card_le_hundred_highThreshold_of_sum_le
    (α := AxisGoodPath n) axisFourthCrossingCount
    (Real.log (recordDegree n : ℝ)) hlog hn
  have hpathsCard : (highThresholdFourthAxisPaths n).card =
      Fintype.card {p : AxisGoodPath n //
        (axisFourthCrossingCount p : ℝ) + 10 ≤
          (63 : ℝ) / 100 * Real.log (recordDegree n : ℝ)} := by
    rw [Fintype.card_subtype]
    rfl
  rw [coneRecordProbability_eq_axisGood_ratio,
    highThresholdFourthCrossingRecord_measure_eq]
  rw [← hpathsCard] at hcard
  have hcardR : (Fintype.card (AxisGoodPath n) : ℝ) ≤
      100 * (highThresholdFourthAxisPaths n).card := by exact_mod_cast hcard
  calc
    (Fintype.card (AxisGoodPath n) : ℝ) / (4 : ℝ) ^ n ≤
        (100 * (highThresholdFourthAxisPaths n).card : ℝ) / (4 : ℝ) ^ n := by
      exact div_le_div_of_nonneg_right hcardR (by positivity)
    _ = 100 * (((highThresholdFourthAxisPaths n).card : ℝ) / (4 : ℝ) ^ n) := by ring

end

end

/-! ### Upstream module `Research/HighThresholdAnalyticSplit.lean` -/

/-! ### Upstream module `Research/WideIidPointwiseGate.lean` -/

/-! ### Upstream module `Research/FourthCrossingBridge.lean` -/

section

noncomputable local instance fourthCrossingBridgeDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def fourthBitsToSigns (k : ℕ) (ω : ℕ → Bool) :
    Option (Fin (k + 1)) → Bool
  | none => ω (k + 1)
  | some q => ω (k - q.val)

lemma fourthIntegratedSum_eq_reversed (ω : ℕ → Bool) (k : ℕ) :
    fourthIntegratedRademacherSum ω k =
      ∑ q : Fin (k + 1),
        (Nat.choose (q.val + 3) 3 : ℝ) * sign (ω (k - q.val)) := by
  rw [fourthIntegratedRademacherSum_eq_weighted_choose]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin (k + 1),
      (Nat.choose (k - i.val + 3) 3 : ℝ) * sign (ω i.val)) =
      ∑ i : Fin (k + 1),
        (Nat.choose (i.rev.val + 3) 3 : ℝ) * sign (ω (k - i.rev.val)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : k - (k - i.val) = i.val := by omega
      simp [Fin.rev, hsub]
    _ = _ := by
      simpa [finRevEquiv] using Equiv.sum_comp (finRevEquiv (k + 1))
        (fun q : Fin (k + 1) ↦
          (Nat.choose (q.val + 3) 3 : ℝ) * sign (ω (k - q.val)))

lemma fourthIntegratedIncrement_eq_reversed (ω : ℕ → Bool) (k : ℕ) :
    fourthIntegratedRademacherSum ω (k + 1) -
        fourthIntegratedRademacherSum ω k =
      sign (ω (k + 1)) +
        ∑ q : Fin (k + 1),
          (Nat.choose (q.val + 3) 2 : ℝ) * sign (ω (k - q.val)) := by
  rw [fourthIntegratedRademacherSum_eq_weighted_choose,
    fourthIntegratedRademacherSum_eq_weighted_choose]
  rw [Finset.sum_range_succ]
  have hnew :
      (Nat.choose (k + 1 - (k + 1) + 3) 3 : ℝ) * sign (ω (k + 1)) =
        sign (ω (k + 1)) := by norm_num
  rw [hnew]
  have hdiff :
      (∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (k + 1 - i + 3) 3 : ℝ) * sign (ω i) -
          (Nat.choose (k - i + 3) 3 : ℝ) * sign (ω i))) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 2 : ℝ) * sign (ω i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    have hidx : k + 1 - i + 3 = (k - i + 3) + 1 := by omega
    rw [hidx, show 3 = 2 + 1 by omega, Nat.choose_succ_succ']
    push_cast
    ring
  have hsumdiff :
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k + 1 - i + 3) 3 : ℝ) * sign (ω i)) -
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 3 : ℝ) * sign (ω i)) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 2 : ℝ) * sign (ω i) := by
    rw [← Finset.sum_sub_distrib]
    exact hdiff
  rw [show
    (∑ i ∈ Finset.range (k + 1),
      (Nat.choose (k + 1 - i + 3) 3 : ℝ) * sign (ω i)) + sign (ω (k + 1)) -
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 3 : ℝ) * sign (ω i)) =
      ((∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k + 1 - i + 3) 3 : ℝ) * sign (ω i)) -
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k - i + 3) 3 : ℝ) * sign (ω i))) +
        sign (ω (k + 1)) by ring,
    hsumdiff, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin (k + 1),
      (Nat.choose (k - i.val + 3) 2 : ℝ) * sign (ω i.val)) =
      ∑ i : Fin (k + 1),
        (Nat.choose (i.rev.val + 3) 2 : ℝ) * sign (ω (k - i.rev.val)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : k - (k - i.val) = i.val := by omega
      simp [Fin.rev, hsub]
    _ = _ := by
      simpa [finRevEquiv] using Equiv.sum_comp (finRevEquiv (k + 1))
        (fun q : Fin (k + 1) ↦
          (Nat.choose (q.val + 3) 2 : ℝ) * sign (ω (k - q.val)))

lemma fourthSignedPair_zero_eq_integrated (ω : ℕ → Bool) (k : ℕ) :
    (fourthSignedPair k (fourthBitsToSigns k ω) 0 : ℝ) =
      fourthIntegratedRademacherSum ω k := by
  rw [fourthIntegratedSum_eq_reversed]
  unfold fourthSignedPair signedIntVectorSum
  rw [Fintype.sum_option]
  simp only [fourthSignedIntegerVector, fourthBitsToSigns]
  push_cast
  simp only [intCast_boolSignInt]
  norm_num [fourthIntegerA]
  apply Finset.sum_congr rfl
  intro q hq
  ring

lemma fourthSignedPair_one_eq_increment (ω : ℕ → Bool) (k : ℕ) :
    (fourthSignedPair k (fourthBitsToSigns k ω) 1 : ℝ) =
      fourthIntegratedRademacherSum ω (k + 1) -
        fourthIntegratedRademacherSum ω k := by
  rw [fourthIntegratedIncrement_eq_reversed]
  unfold fourthSignedPair signedIntVectorSum
  rw [Fintype.sum_option]
  simp only [fourthSignedIntegerVector, fourthBitsToSigns]
  push_cast
  simp only [intCast_boolSignInt]
  norm_num [fourthIntegerB]
  apply Finset.sum_congr rfl
  intro q hq
  ring

lemma fourthPairCrossing_bits_iff (ω : ℕ → Bool) (k : ℕ) :
    fourthPairCrossing (fourthSignedPair k (fourthBitsToSigns k ω)) ↔
      fourthIntegratedRademacherSum ω k *
        fourthIntegratedRademacherSum ω (k + 1) ≤ 0 := by
  unfold fourthPairCrossing
  have h0 := fourthSignedPair_zero_eq_integrated ω k
  have h1 := fourthSignedPair_one_eq_increment ω k
  exact_mod_cast (show
    (fourthSignedPair k (fourthBitsToSigns k ω) 0 : ℝ) *
      ((fourthSignedPair k (fourthBitsToSigns k ω) 0 : ℝ) +
        (fourthSignedPair k (fourthBitsToSigns k ω) 1 : ℝ)) ≤ 0 ↔ _ by
    rw [h0, h1]
    ring_nf)

noncomputable def fourthIndexEquiv (k : ℕ) :
    Fin (k + 2) ≃ Option (Fin (k + 1)) :=
  (finRevEquiv (k + 2)).trans (finSuccEquiv (k + 1))

noncomputable def fourthPrefixSignsEquiv (k : ℕ) :
    (Fin (k + 2) → Bool) ≃ (Option (Fin (k + 1)) → Bool) :=
  Equiv.arrowCongr (fourthIndexEquiv k) (Equiv.refl Bool)

lemma fourthPrefixSignsEquiv_none (k : ℕ) (y : Fin (k + 2) → Bool) :
    fourthPrefixSignsEquiv k y none = y ⟨k + 1, by omega⟩ := by
  simp [fourthPrefixSignsEquiv, fourthIndexEquiv, finRevEquiv,
    finSuccEquiv, finSuccEquiv', Fin.rev]

lemma fourthPrefixSignsEquiv_some (k : ℕ) (y : Fin (k + 2) → Bool)
    (q : Fin (k + 1)) :
    fourthPrefixSignsEquiv k y (some q) = y ⟨k - q.val, by omega⟩ := by
  simp [fourthPrefixSignsEquiv, fourthIndexEquiv, finRevEquiv,
    finSuccEquiv, finSuccEquiv', Fin.rev]

noncomputable def splitFiniteBitsEquiv (m n : ℕ) :
    (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool)

noncomputable def fourthFullBitsEquiv (k r : ℕ) (h : k + 2 ≤ 2 * r) :
    (Fin (2 * r) → Bool) ≃
      (Fin (k + 2) → Bool) × (Fin (2 * r - (k + 2)) → Bool) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h).symm) (Equiv.refl Bool)).trans
    (splitFiniteBitsEquiv (k + 2) (2 * r - (k + 2)))

lemma fourthFullBitsEquiv_fst (k r : ℕ) (h : k + 2 ≤ 2 * r)
    (x : Fin (2 * r) → Bool) (i : Fin (k + 2)) :
    (fourthFullBitsEquiv k r h x).1 i = x ⟨i.val, by omega⟩ := rfl

lemma fourthPrefixSigns_fullBits (k r : ℕ) (h : k + 2 ≤ 2 * r)
    (x : Fin (2 * r) → Bool) :
    fourthPrefixSignsEquiv k (fourthFullBitsEquiv k r h x).1 =
      fourthBitsToSigns k (extendBits r x) := by
  funext i
  cases i with
  | none =>
      rw [fourthPrefixSignsEquiv_none]
      unfold fourthBitsToSigns
      rw [fourthFullBitsEquiv_fst, extendBits_of_lt]
  | some q =>
      rw [fourthPrefixSignsEquiv_some, fourthFullBitsEquiv_fst]
      change x ⟨k - q.val, by omega⟩ = extendBits r x (k - q.val)
      rw [extendBits_of_lt]

lemma fourthIntegratedCrossingIndicator_eq_signed (ω : ℕ → Bool) (k : ℕ) :
    (fourthIntegratedCrossingIndicator ω k : ℝ) =
      if fourthPairCrossing (fourthSignedPair k (fourthBitsToSigns k ω))
        then 1 else 0 := by
  unfold fourthIntegratedCrossingIndicator
  rw [if_congr (fourthPairCrossing_bits_iff ω k) rfl rfl]
  norm_num

noncomputable def fourthPrefixCrossingIndicator (k : ℕ)
    (y : Fin (k + 2) → Bool) : ℝ :=
  if fourthPairCrossing
      (fourthSignedPair k (fourthPrefixSignsEquiv k y)) then 1 else 0

lemma fourthIntegratedIndicator_full_eq_prefix (k r : ℕ)
    (h : k + 2 ≤ 2 * r) (x : Fin (2 * r) → Bool) :
    (fourthIntegratedCrossingIndicator (extendBits r x) k : ℝ) =
      fourthPrefixCrossingIndicator k (fourthFullBitsEquiv k r h x).1 := by
  rw [fourthIntegratedCrossingIndicator_eq_signed]
  unfold fourthPrefixCrossingIndicator
  rw [fourthPrefixSigns_fullBits]

lemma sum_prod_prefix_function (m n : ℕ) (J : (Fin m → Bool) → ℝ) :
    (∑ p : (Fin m → Bool) × (Fin n → Bool), J p.1) =
      (2 : ℝ) ^ n * ∑ y : Fin m → Bool, J y := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [Finset.mul_sum]

lemma sum_fourthIntegratedIndicator_eq_prefix (k r : ℕ)
    (h : k + 2 ≤ 2 * r) :
    (∑ x : Fin (2 * r) → Bool,
      (fourthIntegratedCrossingIndicator (extendBits r x) k : ℝ)) =
      (2 : ℝ) ^ (2 * r - (k + 2)) *
        ∑ y : Fin (k + 2) → Bool, fourthPrefixCrossingIndicator k y := by
  calc
    (∑ x : Fin (2 * r) → Bool,
      (fourthIntegratedCrossingIndicator (extendBits r x) k : ℝ)) =
      ∑ p : (Fin (k + 2) → Bool) × (Fin (2 * r - (k + 2)) → Bool),
        fourthPrefixCrossingIndicator k p.1 := by
      apply Fintype.sum_equiv (fourthFullBitsEquiv k r h)
      intro x
      exact fourthIntegratedIndicator_full_eq_prefix k r h x
    _ = _ := sum_prod_prefix_function _ _ _

lemma sum_fourthPrefixCrossingIndicator_eq_signed (k : ℕ) :
    (∑ y : Fin (k + 2) → Bool, fourthPrefixCrossingIndicator k y) =
      ∑ e : Option (Fin (k + 1)) → Bool,
        if fourthPairCrossing (fourthSignedPair k e) then (1 : ℝ) else 0 := by
  apply Fintype.sum_equiv (fourthPrefixSignsEquiv k)
  intro y
  rfl

lemma fourthMinimalProbability_eq_signed (k : ℕ) :
    (∑ x : Fin (2 * fourthEdgePairLength k) → Bool,
        (fourthIntegratedCrossingIndicator
          (extendBits (fourthEdgePairLength k) x) k : ℝ)) /
        (2 : ℝ) ^ (2 * fourthEdgePairLength k) =
      fourthSignedCrossingProbability k := by
  let r := fourthEdgePairLength k
  let d := 2 * r - (k + 2)
  have h : k + 2 ≤ 2 * r := fourthEdgePairLength_contains k
  rw [sum_fourthIntegratedIndicator_eq_prefix k r h,
    sum_fourthPrefixCrossingIndicator_eq_signed]
  unfold fourthSignedCrossingProbability
  have hcard : Fintype.card (Option (Fin (k + 1))) = k + 2 := by simp
  rw [hcard]
  have hsum : k + 2 + d = 2 * r := Nat.add_sub_of_le h
  rw [← hsum, pow_add]
  have hdpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp
  rw [show k + 2 + d - (k + 2) = d by omega]
  ring

end

/-! ### Upstream module `Research/FourthStripAxisBridge.lean` -/

noncomputable def fourthIntegratedStripAxisWords (r k : ℕ) (T : ℝ) :
    Finset (AxisWord r) :=
  Finset.univ.filter fun w ↦
    |fourthIntegratedRademacherSum (axisWordCoefficients w) k| ≤ T

noncomputable def fourthStripPrefixIndicator (k : ℕ) (T : ℝ)
    (y : Fin (k + 2) → Bool) : ℝ :=
  if |(fourthSignedPair k (fourthPrefixSignsEquiv k y) 0 : ℝ)| ≤ T then 1 else 0

lemma fourthStrip_full_eq_prefix (k r : ℕ) (T : ℝ) (h : k + 2 ≤ 2 * r)
    (x : Fin (2 * r) → Bool) :
    (if |fourthIntegratedRademacherSum (extendBits r x) k| ≤ T then (1 : ℝ) else 0) =
      fourthStripPrefixIndicator k T (fourthFullBitsEquiv k r h x).1 := by
  unfold fourthStripPrefixIndicator
  rw [fourthPrefixSigns_fullBits]
  rw [fourthSignedPair_zero_eq_integrated]

lemma sum_fourthStrip_bits_eq_prefix (k r : ℕ) (T : ℝ) (h : k + 2 ≤ 2 * r) :
    (∑ x : Fin (2 * r) → Bool,
      if |fourthIntegratedRademacherSum (extendBits r x) k| ≤ T then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (2 * r - (k + 2)) *
        ∑ y : Fin (k + 2) → Bool, fourthStripPrefixIndicator k T y := by
  calc
    _ = ∑ p : (Fin (k + 2) → Bool) × (Fin (2 * r - (k + 2)) → Bool),
        fourthStripPrefixIndicator k T p.1 := by
      apply Fintype.sum_equiv (fourthFullBitsEquiv k r h)
      intro x
      exact fourthStrip_full_eq_prefix k r T h x
    _ = _ := sum_prod_prefix_function _ _ _

lemma sum_fourthStrip_prefix_eq_signed (k : ℕ) (T : ℝ) :
    (∑ y : Fin (k + 2) → Bool, fourthStripPrefixIndicator k T y) =
      ∑ e : Option (Fin (k + 1)) → Bool,
        if |(fourthSignedPair k e 0 : ℝ)| ≤ T then (1 : ℝ) else 0 := by
  apply Fintype.sum_equiv (fourthPrefixSignsEquiv k)
  intro y
  rfl

/-- Exact axis-word/iid signed-pair equality for a natural small-ball threshold. -/
lemma fourthIntegratedStripAxisWords_density_eq (k r L : ℕ) (h : k + 2 ≤ 2 * r) :
    ((fourthIntegratedStripAxisWords r k (L : ℝ)).card : ℝ) / (4 : ℝ) ^ r =
      fourthSignedStripProbability k L := by
  unfold fourthIntegratedStripAxisWords
  rw [Finset.card_filter]
  push_cast
  have hsum : (∑ w : AxisWord r,
      if |fourthIntegratedRademacherSum (axisWordCoefficients w) k| ≤ (L : ℝ)
        then (1 : ℝ) else 0) =
      ∑ x : Fin (2 * r) → Bool,
        if |fourthIntegratedRademacherSum (extendBits r x) k| ≤ (L : ℝ)
          then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv (axisWordBitsEquiv r)
    intro w
    rfl
  rw [hsum]
  rw [show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
  -- Repeat the prefix factorization without introducing a real-floor issue.
  rw [sum_fourthStrip_bits_eq_prefix k r (L : ℝ) h,
    sum_fourthStrip_prefix_eq_signed]
  unfold fourthSignedStripProbability fourthSignedEventProbability
  have hcard : Fintype.card (Option (Fin (k + 1))) = k + 2 := by simp
  rw [hcard]
  have htotal : k + 2 + (2 * r - (k + 2)) = 2 * r := Nat.add_sub_of_le h
  rw [← htotal, pow_add]
  have hdpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r - (k + 2)) := by positivity
  field_simp
  rw [show k + 2 + (2 * r - (k + 2)) - (k + 2) = 2 * r - (k + 2) by omega]
  simp only [Int.cast_abs]

/-! ### Upstream module `Research/DominantCrossingSplit.lean` -/

/-- A crossing of a dominant value plus lower-order perturbations can occur only when the dominant
value is small or one of the perturbations is large.  This deterministic threshold split is the
basic device for paying only one meander-conditioning factor at a time. -/
lemma dominant_crossing_threshold_split {H J P P' T : ℝ} (hT : 0 ≤ T)
    (hcross : (H - P) * (H + J - P') ≤ 0) :
    |H| ≤ 2 * T ∨ T ≤ |J| ∨ T ≤ |P| ∨ T ≤ |P'| := by
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hH, hJ, hP, hP'⟩
  have ⟨hJlo, hJhi⟩ := (abs_lt.mp hJ)
  have ⟨hPlo, hPhi⟩ := (abs_lt.mp hP)
  have ⟨hP'lo, hP'hi⟩ := (abs_lt.mp hP')
  by_cases hHnonneg : 0 ≤ H
  · rw [abs_of_nonneg hHnonneg] at hH
    have hfirst : 0 < H - P := by linarith
    have hsecond : 0 < H + J - P' := by linarith
    nlinarith [mul_pos hfirst hsecond]
  · have hHneg : H < 0 := lt_of_not_ge hHnonneg
    rw [abs_of_neg hHneg] at hH
    have hfirst : H - P < 0 := by linarith
    have hsecond : H + J - P' < 0 := by linarith
    nlinarith [mul_pos_of_neg_of_neg hfirst hsecond]

/-! ### Upstream module `Research/FourthDominantCrossingSplit.lean` -/

noncomputable def fourthHorizontalOdd (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((Nat.choose (2 * (m - j) + 4) 3 +
      Nat.choose (2 * (m - j) + 3) 3 : ℕ) : ℝ) * pairHorizontal ω j

noncomputable def fourthVerticalOdd (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (Nat.choose (2 * (m - j) + 3) 2 : ℝ) * pairVertical ω j

noncomputable def fourthHorizontalEven (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((Nat.choose (2 * (m - j) + 3) 3 +
      Nat.choose (2 * (m - j) + 2) 3 : ℕ) : ℝ) * pairHorizontal ω j

noncomputable def fourthVerticalEven (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (Nat.choose (2 * (m - j) + 2) 2 : ℝ) * pairVertical ω j

lemma fourthSum_odd_eq_horizontal_sub_vertical (ω : ℕ → Bool) (m : ℕ) :
    fourthIntegratedRademacherSum ω (2 * m + 1) =
      fourthHorizontalOdd ω m - fourthVerticalOdd ω m := by
  rw [fourthIntegratedRademacherSum_odd_pair]
  unfold fourthHorizontalOdd fourthVerticalOdd
  rw [← Finset.sum_sub_distrib]

lemma fourthSum_even_eq_horizontal_sub_vertical (ω : ℕ → Bool) (m : ℕ) :
    fourthIntegratedRademacherSum ω (2 * m) =
      fourthHorizontalEven ω m - fourthVerticalEven ω m := by
  rw [fourthIntegratedRademacherSum_even_pair]
  unfold fourthHorizontalEven fourthVerticalEven
  rw [← Finset.sum_sub_distrib]

/-- At an even edge, a fourth crossing forces a small horizontal cubic form or a large horizontal
quadratic increment / vertical quadratic perturbation. -/
lemma fourth_even_crossing_threshold_split (ω : ℕ → Bool) (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hcross : fourthIntegratedRademacherSum ω (2 * m) *
      fourthIntegratedRademacherSum ω (2 * m + 1) ≤ 0) :
    |fourthHorizontalEven ω m| ≤ 2 * T ∨
      T ≤ |fourthHorizontalOdd ω m - fourthHorizontalEven ω m| ∨
      T ≤ |fourthVerticalEven ω m| ∨
      T ≤ |fourthVerticalOdd ω m| := by
  rw [fourthSum_even_eq_horizontal_sub_vertical,
    fourthSum_odd_eq_horizontal_sub_vertical] at hcross
  have h := dominant_crossing_threshold_split
    (H := fourthHorizontalEven ω m)
    (J := fourthHorizontalOdd ω m - fourthHorizontalEven ω m)
    (P := fourthVerticalEven ω m) (P' := fourthVerticalOdd ω m) hT
  apply h
  convert hcross using 1 <;> ring

/-- The analogous split at an odd edge. -/
lemma fourth_odd_crossing_threshold_split (ω : ℕ → Bool) (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hcross : fourthIntegratedRademacherSum ω (2 * m + 1) *
      fourthIntegratedRademacherSum ω (2 * m + 2) ≤ 0) :
    |fourthHorizontalOdd ω m| ≤ 2 * T ∨
      T ≤ |fourthHorizontalEven ω (m + 1) - fourthHorizontalOdd ω m| ∨
      T ≤ |fourthVerticalOdd ω m| ∨
      T ≤ |fourthVerticalEven ω (m + 1)| := by
  rw [fourthSum_odd_eq_horizontal_sub_vertical,
    show 2 * m + 2 = 2 * (m + 1) by omega,
    fourthSum_even_eq_horizontal_sub_vertical] at hcross
  have h := dominant_crossing_threshold_split
    (H := fourthHorizontalOdd ω m)
    (J := fourthHorizontalEven ω (m + 1) - fourthHorizontalOdd ω m)
    (P := fourthVerticalOdd ω m) (P' := fourthVerticalEven ω (m + 1)) hT
  apply h
  convert hcross using 1 <;> ring

/-! ### Upstream module `Research/FourthCoordinateReduction.lean` -/

lemma fourthHorizontalEven_small_reduce (ω : ℕ → Bool) (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : |fourthHorizontalEven ω m| ≤ 6 * T) :
    |fourthIntegratedRademacherSum ω (2 * m)| ≤ 9 * T ∨
      3 * T ≤ |fourthVerticalEven ω m| := by
  rw [fourthSum_even_eq_horizontal_sub_vertical]
  by_cases hp : 3 * T ≤ |fourthVerticalEven ω m|
  · exact Or.inr hp
  · left
    have hp' : |fourthVerticalEven ω m| < 3 * T := lt_of_not_ge hp
    calc
      |fourthHorizontalEven ω m - fourthVerticalEven ω m| ≤
          |fourthHorizontalEven ω m| + |fourthVerticalEven ω m| := abs_sub _ _
      _ ≤ 9 * T := by linarith

lemma fourthHorizontalOdd_small_reduce (ω : ℕ → Bool) (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : |fourthHorizontalOdd ω m| ≤ 6 * T) :
    |fourthIntegratedRademacherSum ω (2 * m + 1)| ≤ 9 * T ∨
      3 * T ≤ |fourthVerticalOdd ω m| := by
  rw [fourthSum_odd_eq_horizontal_sub_vertical]
  by_cases hp : 3 * T ≤ |fourthVerticalOdd ω m|
  · exact Or.inr hp
  · left
    have hp' : |fourthVerticalOdd ω m| < 3 * T := lt_of_not_ge hp
    calc
      |fourthHorizontalOdd ω m - fourthVerticalOdd ω m| ≤
          |fourthHorizontalOdd ω m| + |fourthVerticalOdd ω m| := abs_sub _ _
      _ ≤ 9 * T := by linarith

lemma fourthHorizontal_even_increment_large_reduce (ω : ℕ → Bool) (m : ℕ) {T : ℝ}
    (hlarge : 3 * T ≤ |fourthHorizontalOdd ω m - fourthHorizontalEven ω m|) :
    T ≤ |fourthIntegratedRademacherSum ω (2 * m + 1) -
      fourthIntegratedRademacherSum ω (2 * m)| ∨
    T ≤ |fourthVerticalOdd ω m| ∨ T ≤ |fourthVerticalEven ω m| := by
  rw [fourthSum_odd_eq_horizontal_sub_vertical,
    fourthSum_even_eq_horizontal_sub_vertical]
  by_cases hd : T ≤ |(fourthHorizontalOdd ω m - fourthVerticalOdd ω m) -
      (fourthHorizontalEven ω m - fourthVerticalEven ω m)|
  · exact Or.inl hd
  · by_cases hp' : T ≤ |fourthVerticalOdd ω m|
    · exact Or.inr (Or.inl hp')
    · right; right
      by_contra hp
      push_neg at hp
      have hd' := lt_of_not_ge hd
      have hp'' := lt_of_not_ge hp'
      have htri := abs_add_three
        ((fourthHorizontalOdd ω m - fourthVerticalOdd ω m) -
          (fourthHorizontalEven ω m - fourthVerticalEven ω m))
        (fourthVerticalOdd ω m) (-fourthVerticalEven ω m)
      have hident :
          ((fourthHorizontalOdd ω m - fourthVerticalOdd ω m) -
            (fourthHorizontalEven ω m - fourthVerticalEven ω m)) +
            fourthVerticalOdd ω m + -fourthVerticalEven ω m =
          fourthHorizontalOdd ω m - fourthHorizontalEven ω m := by ring
      rw [hident, abs_neg] at htri
      linarith

lemma fourthHorizontal_odd_increment_large_reduce (ω : ℕ → Bool) (m : ℕ) {T : ℝ}
    (hlarge : 3 * T ≤ |fourthHorizontalEven ω (m + 1) - fourthHorizontalOdd ω m|) :
    T ≤ |fourthIntegratedRademacherSum ω (2 * m + 2) -
      fourthIntegratedRademacherSum ω (2 * m + 1)| ∨
    T ≤ |fourthVerticalEven ω (m + 1)| ∨ T ≤ |fourthVerticalOdd ω m| := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega,
    fourthSum_even_eq_horizontal_sub_vertical,
    fourthSum_odd_eq_horizontal_sub_vertical]
  by_cases hd : T ≤ |(fourthHorizontalEven ω (m + 1) - fourthVerticalEven ω (m + 1)) -
      (fourthHorizontalOdd ω m - fourthVerticalOdd ω m)|
  · exact Or.inl hd
  · by_cases hp' : T ≤ |fourthVerticalEven ω (m + 1)|
    · exact Or.inr (Or.inl hp')
    · right; right
      by_contra hp
      push_neg at hp
      have hd' := lt_of_not_ge hd
      have hp'' := lt_of_not_ge hp'
      have htri := abs_add_three
        ((fourthHorizontalEven ω (m + 1) - fourthVerticalEven ω (m + 1)) -
          (fourthHorizontalOdd ω m - fourthVerticalOdd ω m))
        (fourthVerticalEven ω (m + 1)) (-fourthVerticalOdd ω m)
      have hident :
          ((fourthHorizontalEven ω (m + 1) - fourthVerticalEven ω (m + 1)) -
            (fourthHorizontalOdd ω m - fourthVerticalOdd ω m)) +
            fourthVerticalEven ω (m + 1) + -fourthVerticalOdd ω m =
          fourthHorizontalEven ω (m + 1) - fourthHorizontalOdd ω m := by ring
      rw [hident, abs_neg] at htri
      linarith

/-! ### Upstream module `Research/AxisPairCoordinates.lean` -/

lemma axisWord_pair_bits_equal_iff {r : ℕ} (w : AxisWord r) (j : Fin r) :
    axisWordBits w ⟨2 * j.val, by omega⟩ =
        axisWordBits w ⟨2 * j.val + 1, by omega⟩ ↔
      w.1 j.rev = true := by
  let x := axisWordBits w
  have hs := bitsAxisEquiv_schedule x j.rev
  have hdata : bitsAxisEquiv r x = axisWordDataEquiv r w := by
    dsimp [x, axisWordBits, axisWordBitsEquiv]
    rw [(bitsAxisEquiv r).apply_symm_apply]
  rw [hdata, mem_axisWordDataEquiv_fst] at hs
  have hrev : j.rev.rev = j := Fin.rev_rev j
  simpa [x, hrev] using hs.symm

lemma axisWord_odd_pair_bit {r : ℕ} (w : AxisWord r) (j : Fin r) :
    axisWordBits w ⟨2 * j.val + 1, by omega⟩ = w.2 j.rev := by
  let x := axisWordBits w
  have hs := bitsAxisEquiv_sign x j.rev
  have hdata : bitsAxisEquiv r x = axisWordDataEquiv r w := by
    dsimp [x, axisWordBits, axisWordBitsEquiv]
    rw [(bitsAxisEquiv r).apply_symm_apply]
  rw [hdata, axisWordDataEquiv_snd] at hs
  have hrev : j.rev.rev = j := Fin.rev_rev j
  simpa [x, hrev] using hs.symm

/-- In path coordinates, the pair-horizontal value is the scheduled sign, or zero on vertical
steps.  Coefficient pair `j` corresponds to reversed path step `j.rev`. -/
lemma pairHorizontal_axisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairHorizontal (axisWordCoefficients w) j.val =
      if w.1 j.rev = true then sign (w.2 j.rev) else 0 := by
  unfold pairHorizontal
  have heven : axisWordCoefficients w (2 * j.val) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := by
    exact extendBits_of_lt _ (by omega)
  have hoddCoeff : axisWordCoefficients w (2 * j.val + 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
    exact extendBits_of_lt _ (by omega)
  rw [heven, hoddCoeff]
  have heq := axisWord_pair_bits_equal_iff w j
  have hodd := axisWord_odd_pair_bit w j
  by_cases hH : w.1 j.rev = true
  · rw [if_pos hH]
    have hb := heq.mpr hH
    rw [hb, hodd]
    ring
  · rw [if_neg hH]
    have hb : axisWordBits w ⟨2 * j.val, by omega⟩ ≠
        axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
      intro h
      exact hH (heq.mp h)
    have hz := sign_add_eq_zero_of_ne
      (axisWordBits w ⟨2 * j.val, by omega⟩)
      (axisWordBits w ⟨2 * j.val + 1, by omega⟩) hb
    rw [add_comm] at hz
    rw [hz]
    norm_num

/-- The pair-vertical value is zero on horizontal steps and the scheduled sign on vertical steps. -/
lemma pairVertical_axisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairVertical (axisWordCoefficients w) j.val =
      if w.1 j.rev = true then 0 else sign (w.2 j.rev) := by
  unfold pairVertical
  have heven : axisWordCoefficients w (2 * j.val) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := by
    exact extendBits_of_lt _ (by omega)
  have hoddCoeff : axisWordCoefficients w (2 * j.val + 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
    exact extendBits_of_lt _ (by omega)
  rw [heven, hoddCoeff]
  have heq := axisWord_pair_bits_equal_iff w j
  have hodd := axisWord_odd_pair_bit w j
  by_cases hH : w.1 j.rev = true
  · rw [if_pos hH]
    have hb := heq.mpr hH
    rw [hb]
    ring
  · rw [if_neg hH]
    have hb : axisWordBits w ⟨2 * j.val, by omega⟩ ≠
        axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
      intro h
      exact hH (heq.mp h)
    have hz := sign_sub_eq_two_mul_of_ne
      (axisWordBits w ⟨2 * j.val, by omega⟩)
      (axisWordBits w ⟨2 * j.val + 1, by omega⟩) hb
    rw [hodd] at hz ⊢
    rw [hz]
    ring

/-! ### Upstream module `Research/FourthPerturbationTail.lean` -/

def axisWordPairBitsEquiv (r : ℕ) :
    AxisWord r ≃ (Fin r × Fin 2 → Bool) :=
  (axisWordBitsEquiv r).trans
    (Equiv.piCongrLeft (fun _ : Fin (2 * r) ↦ Bool) (pairIndexEquiv r)).symm

@[simp] lemma axisWordPairBitsEquiv_apply {r : ℕ} (w : AxisWord r)
    (ij : Fin r × Fin 2) :
    axisWordPairBitsEquiv r w ij = axisWordBits w (pairIndexEquiv r ij) := rfl

noncomputable def fourthEvenPerturbationWeight (m : ℕ) : Fin (m + 1) × Fin 2 → ℝ :=
  fun ij ↦
    let b : ℝ := Nat.choose (2 * (m - ij.1.val) + 2) 2
    if ij.2 = 0 then -b / 2 else b / 2

noncomputable def fourthOddPerturbationWeight (m : ℕ) : Fin (m + 1) × Fin 2 → ℝ :=
  fun ij ↦
    let b : ℝ := Nat.choose (2 * (m - ij.1.val) + 3) 2
    if ij.2 = 0 then -b / 2 else b / 2

lemma finiteRademacherSum_evenPerturbation (m : ℕ) (w : AxisWord (m + 1)) :
    finiteRademacherRealSum (fourthEvenPerturbationWeight m)
      (axisWordPairBitsEquiv (m + 1) w) =
        fourthVerticalEven (axisWordCoefficients w) m := by
  unfold finiteRademacherRealSum fourthEvenPerturbationWeight fourthVerticalEven
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (Nat.choose (2 * (m - j) + 2) 2 : ℝ) *
      pairVertical (axisWordCoefficients w) j) (m + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.sum_univ_two]
  norm_num
  have heven : axisWordPairBitsEquiv (m + 1) w (j, 0) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := by
    simp [pairIndexEquiv, finProdFinEquiv]
  have hodd : axisWordPairBitsEquiv (m + 1) w (j, 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
    simp [pairIndexEquiv, finProdFinEquiv]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
    omega
  have hidx0 : pairIndexEquiv (m + 1) (j, 0) = ⟨2 * j.val, by omega⟩ := by
    apply Fin.ext
    simp [pairIndexEquiv, finProdFinEquiv]
  have hidx1 : pairIndexEquiv (m + 1) (j, 1) = ⟨2 * j.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [pairIndexEquiv, finProdFinEquiv]
    omega
  rw [hidx0, hidx1, pairVertical]
  have hc0 : axisWordCoefficients w (2 * j.val) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := extendBits_of_lt _ (by omega)
  have hc1 : axisWordCoefficients w (2 * j.val + 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := extendBits_of_lt _ (by omega)
  rw [hc0, hc1]
  ring

lemma finiteRademacherSum_oddPerturbation (m : ℕ) (w : AxisWord (m + 1)) :
    finiteRademacherRealSum (fourthOddPerturbationWeight m)
      (axisWordPairBitsEquiv (m + 1) w) =
        fourthVerticalOdd (axisWordCoefficients w) m := by
  unfold finiteRademacherRealSum fourthOddPerturbationWeight fourthVerticalOdd
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (Nat.choose (2 * (m - j) + 3) 2 : ℝ) *
      pairVertical (axisWordCoefficients w) j) (m + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.sum_univ_two]
  norm_num
  have heven : axisWordPairBitsEquiv (m + 1) w (j, 0) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := by
    simp [pairIndexEquiv, finProdFinEquiv]
  have hodd : axisWordPairBitsEquiv (m + 1) w (j, 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := by
    simp [pairIndexEquiv, finProdFinEquiv]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
    omega
  have hidx0 : pairIndexEquiv (m + 1) (j, 0) = ⟨2 * j.val, by omega⟩ := by
    apply Fin.ext
    simp [pairIndexEquiv, finProdFinEquiv]
  have hidx1 : pairIndexEquiv (m + 1) (j, 1) = ⟨2 * j.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [pairIndexEquiv, finProdFinEquiv]
    omega
  rw [hidx0, hidx1, pairVertical]
  have hc0 : axisWordCoefficients w (2 * j.val) =
      axisWordBits w ⟨2 * j.val, by omega⟩ := extendBits_of_lt _ (by omega)
  have hc1 : axisWordCoefficients w (2 * j.val + 1) =
      axisWordBits w ⟨2 * j.val + 1, by omega⟩ := extendBits_of_lt _ (by omega)
  rw [hc0, hc1]
  ring

lemma fourthEvenPerturbationVariance_le (m : ℕ) :
    finiteRademacherVariance (fourthEvenPerturbationWeight m) ≤
      128 * (m + 1 : ℝ) ^ 5 := by
  unfold finiteRademacherVariance fourthEvenPerturbationWeight
  rw [Fintype.sum_prod_type]
  calc
    (∑ j : Fin (m + 1), ∑ q : Fin 2,
      (let b : ℝ := Nat.choose (2 * (m - j.val) + 2) 2
       if q = 0 then -b / 2 else b / 2) ^ 2) =
        ∑ j : Fin (m + 1),
          (Nat.choose (2 * (m - j.val) + 2) 2 : ℝ) ^ 2 / 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fin.sum_univ_two]
      norm_num
      ring
    _ ≤ ∑ _j : Fin (m + 1), 128 * (m + 1 : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hchoose := Nat.choose_le_pow (2 * (m - j.val) + 2) 2
      have harg : 2 * (m - j.val) + 2 ≤ 4 * (m + 1) := by omega
      have hpNat := hchoose.trans (Nat.pow_le_pow_left harg 2)
      have hp : (Nat.choose (2 * (m - j.val) + 2) 2 : ℝ) ≤
          (4 * (m + 1 : ℝ)) ^ 2 := by exact_mod_cast hpNat
      have hsquare := (sq_le_sq₀ (by positivity)
        (by positivity : 0 ≤ (4 * (m + 1 : ℝ)) ^ 2)).2 hp
      nlinarith
    _ = 128 * (m + 1 : ℝ) ^ 5 := by
      simp
      ring

lemma fourthOddPerturbationVariance_le (m : ℕ) :
    finiteRademacherVariance (fourthOddPerturbationWeight m) ≤
      128 * (m + 2 : ℝ) ^ 5 := by
  unfold finiteRademacherVariance fourthOddPerturbationWeight
  rw [Fintype.sum_prod_type]
  calc
    (∑ j : Fin (m + 1), ∑ q : Fin 2,
      (let b : ℝ := Nat.choose (2 * (m - j.val) + 3) 2
       if q = 0 then -b / 2 else b / 2) ^ 2) =
        ∑ j : Fin (m + 1),
          (Nat.choose (2 * (m - j.val) + 3) 2 : ℝ) ^ 2 / 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fin.sum_univ_two]
      norm_num
      ring
    _ ≤ ∑ _j : Fin (m + 1), 128 * (m + 2 : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hchoose := Nat.choose_le_pow (2 * (m - j.val) + 3) 2
      have harg : 2 * (m - j.val) + 3 ≤ 4 * (m + 2) := by omega
      have hpNat := hchoose.trans (Nat.pow_le_pow_left harg 2)
      have hp : (Nat.choose (2 * (m - j.val) + 3) 2 : ℝ) ≤
          (4 * (m + 2 : ℝ)) ^ 2 := by exact_mod_cast hpNat
      have hsquare := (sq_le_sq₀ (by positivity)
        (by positivity : 0 ≤ (4 * (m + 2 : ℝ)) ^ 2)).2 hp
      nlinarith
    _ ≤ 128 * (m + 2 : ℝ) ^ 5 := by
      simp
      have hm : (m + 1 : ℝ) ≤ m + 2 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 128 * (m + 2 : ℝ) ^ 4)]

noncomputable def fourthEvenPerturbationWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 1)) :=
  Finset.univ.filter fun w ↦ T ≤ |fourthVerticalEven (axisWordCoefficients w) m|

noncomputable def fourthOddPerturbationWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 1)) :=
  Finset.univ.filter fun w ↦ T ≤ |fourthVerticalOdd (axisWordCoefficients w) m|

lemma fourthEvenPerturbationWords_density_eq (m : ℕ) (T : ℝ) :
    ((fourthEvenPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) =
      finiteRademacherAbsTailProbability (fourthEvenPerturbationWeight m) T := by
  unfold fourthEvenPerturbationWords finiteRademacherAbsTailProbability
  rw [Finset.card_filter]
  push_cast
  rw [show (∑ w : AxisWord (m + 1),
      if T ≤ |fourthVerticalEven (axisWordCoefficients w) m| then (1 : ℝ) else 0) =
      ∑ e : Fin (m + 1) × Fin 2 → Bool,
        if T ≤ |finiteRademacherRealSum (fourthEvenPerturbationWeight m) e| then 1 else 0 by
    apply Fintype.sum_equiv (axisWordPairBitsEquiv (m + 1))
    intro w
    rw [finiteRademacherSum_evenPerturbation]]
  congr 1
  · apply Finset.sum_congr (by ext e; simp)
    intro e he
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega

lemma fourthOddPerturbationWords_density_eq (m : ℕ) (T : ℝ) :
    ((fourthOddPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) =
      finiteRademacherAbsTailProbability (fourthOddPerturbationWeight m) T := by
  unfold fourthOddPerturbationWords finiteRademacherAbsTailProbability
  rw [Finset.card_filter]
  push_cast
  rw [show (∑ w : AxisWord (m + 1),
      if T ≤ |fourthVerticalOdd (axisWordCoefficients w) m| then (1 : ℝ) else 0) =
      ∑ e : Fin (m + 1) × Fin 2 → Bool,
        if T ≤ |finiteRademacherRealSum (fourthOddPerturbationWeight m) e| then 1 else 0 by
    apply Fintype.sum_equiv (axisWordPairBitsEquiv (m + 1))
    intro w
    rw [finiteRademacherSum_oddPerturbation]]
  congr 1
  · apply Finset.sum_congr (by ext e; simp)
    intro e he
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega

/-! ### Upstream module `Research/FourthPerturbationLateTail.lean` -/

section
set_option maxHeartbeats 600000

lemma fourthEvenPerturbationVariance_pos (m : ℕ) :
    0 < finiteRademacherVariance (fourthEvenPerturbationWeight m) := by
  unfold finiteRademacherVariance
  let i : Fin (m + 1) × Fin 2 := (⟨m, by omega⟩, 0)
  have hi : i ∈ (Finset.univ : Finset (Fin (m + 1) × Fin 2)) := Finset.mem_univ i
  have hterm : 0 < fourthEvenPerturbationWeight m i ^ 2 := by
    dsimp [i, fourthEvenPerturbationWeight]
    norm_num
  exact hterm.trans_le (Finset.single_le_sum (fun j hj ↦ sq_nonneg _) hi)

lemma fourthOddPerturbationVariance_pos (m : ℕ) :
    0 < finiteRademacherVariance (fourthOddPerturbationWeight m) := by
  unfold finiteRademacherVariance
  let i : Fin (m + 1) × Fin 2 := (⟨m, by omega⟩, 0)
  have hi : i ∈ (Finset.univ : Finset (Fin (m + 1) × Fin 2)) := Finset.mem_univ i
  have hterm : 0 < fourthOddPerturbationWeight m i ^ 2 := by
    dsimp [i, fourthOddPerturbationWeight]
    norm_num
  exact hterm.trans_le (Finset.single_le_sum (fun j hj ↦ sq_nonneg _) hi)

lemma finiteRademacher_lateCutoff_tail_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (N : ℕ)
    (hVpos : 0 < finiteRademacherVariance w)
    (hV : finiteRademacherVariance w ≤ 128 * (N + 3 : ℝ) ^ 5) :
    finiteRademacherAbsTailProbability w (fourthLateCutoff N : ℝ) ≤
      2 / (N + 3 : ℝ) ^ 4 := by
  let x : ℝ := N + 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : 0 ≤ Real.log x := by
    dsimp [x]
    linarith [fourthLate_log_one_le N]
  have hT : 0 ≤ (fourthLateCutoff N : ℝ) := by positivity
  have hbase := fourthLateBase_sq N
  have hcut := fourthLateCutoff_lower N
  have hcut2 : 10000 * x ^ 5 * Real.log x ≤ (fourthLateCutoff N : ℝ) ^ 2 := by
    have hsq : (100 * fourthLateBase N) ^ 2 = 10000 * x ^ 5 * Real.log x := by
      rw [mul_pow, hbase]
      dsimp [x]
      ring
    rw [← hsq]
    exact (sq_le_sq₀ (by nlinarith [fourthLateBase_one_le N]) hT).2 hcut
  have hratio : 4 * Real.log x ≤
      (fourthLateCutoff N : ℝ) ^ 2 / (2 * finiteRademacherVariance w) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hVpos)).2
    calc
      4 * Real.log x * (2 * finiteRademacherVariance w) ≤
          4 * Real.log x * (2 * (128 * x ^ 5)) := by gcongr
      _ ≤ 10000 * x ^ 5 * Real.log x := by
        have hp : 0 ≤ x ^ 5 * Real.log x := mul_nonneg (by positivity) hlog
        ring_nf
        nlinarith
      _ ≤ _ := hcut2
  have hHoeffding := finiteRademacherAbsTailProbability_le w hT hVpos
  have hexp : 2 * Real.exp (-((fourthLateCutoff N : ℝ) ^ 2) /
      (2 * finiteRademacherVariance w)) ≤ 2 * Real.exp (-4 * Real.log x) := by
    gcongr
    calc
      -(fourthLateCutoff N : ℝ) ^ 2 / (2 * finiteRademacherVariance w) =
          -((fourthLateCutoff N : ℝ) ^ 2 / (2 * finiteRademacherVariance w)) := by ring
      _ ≤ -4 * Real.log x := by simpa only [neg_mul] using neg_le_neg hratio
  have heq : Real.exp (-4 * Real.log x) = 1 / x ^ 4 := by
    rw [show -4 * Real.log x =
      -(Real.log x + Real.log x + Real.log x + Real.log x) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hx]
    ring
  calc
    finiteRademacherAbsTailProbability w (fourthLateCutoff N : ℝ) ≤
        2 * Real.exp (-((fourthLateCutoff N : ℝ) ^ 2) /
          (2 * finiteRademacherVariance w)) := hHoeffding
    _ ≤ 2 * Real.exp (-4 * Real.log x) := hexp
    _ = 2 / (N + 3 : ℝ) ^ 4 := by rw [heq]; dsimp [x]; ring

lemma fourthEvenPerturbation_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthEvenPerturbationWords m (fourthLateCutoff (2 * m - 2) : ℝ)).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 2 / (2 * m + 1 : ℝ) ^ 4 := by
  rw [fourthEvenPerturbationWords_density_eq]
  have hV0 := fourthEvenPerturbationVariance_le m
  have hn : 2 * m - 2 + 3 = 2 * m + 1 := by omega
  have hnr : (((2 * m - 2 : ℕ) : ℝ) + 3) = (2 * m + 1 : ℕ) := by
    exact_mod_cast hn
  have hV : finiteRademacherVariance (fourthEvenPerturbationWeight m) ≤
      128 * (((2 * m - 2 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by
      gcongr
      push_cast
      linarith)
  have h := finiteRademacher_lateCutoff_tail_le
    (fourthEvenPerturbationWeight m) (2 * m - 2)
    (fourthEvenPerturbationVariance_pos m) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

lemma fourthOddPerturbation_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthOddPerturbationWords m (fourthLateCutoff (2 * m - 1) : ℝ)).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 2 / (2 * m + 2 : ℝ) ^ 4 := by
  rw [fourthOddPerturbationWords_density_eq]
  have hV0 := fourthOddPerturbationVariance_le m
  have hn : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  have hnr : (((2 * m - 1 : ℕ) : ℝ) + 3) = (2 * m + 2 : ℕ) := by
    exact_mod_cast hn
  have hV : finiteRademacherVariance (fourthOddPerturbationWeight m) ≤
      128 * (((2 * m - 1 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by
      gcongr
      push_cast
      linarith)
  have h := finiteRademacher_lateCutoff_tail_le
    (fourthOddPerturbationWeight m) (2 * m - 1)
    (fourthOddPerturbationVariance_pos m) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

end

/-! ### Upstream module `Research/FourthThirdCutoffTail.lean` -/

section

set_option maxHeartbeats 600000

lemma finiteRademacher_lateCutoff_third_tail_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (N : ℕ)
    (hVpos : 0 < finiteRademacherVariance w)
    (hV : finiteRademacherVariance w ≤ 128 * (N + 3 : ℝ) ^ 5) :
    finiteRademacherAbsTailProbability w ((fourthLateCutoff N : ℝ) / 3) ≤
      2 / (N + 3 : ℝ) ^ 4 := by
  let x : ℝ := N + 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : 0 ≤ Real.log x := by
    dsimp [x]
    linarith [fourthLate_log_one_le N]
  have hT : 0 ≤ (fourthLateCutoff N : ℝ) / 3 := by positivity
  have hbase := fourthLateBase_sq N
  have hcut := fourthLateCutoff_lower N
  have hcut2 : (10000 / 9 : ℝ) * x ^ 5 * Real.log x ≤
      ((fourthLateCutoff N : ℝ) / 3) ^ 2 := by
    have hsq : (100 * fourthLateBase N / 3) ^ 2 =
        (10000 / 9 : ℝ) * x ^ 5 * Real.log x := by
      rw [div_pow, mul_pow, hbase]
      dsimp [x]
      ring
    rw [← hsq]
    exact (sq_le_sq₀ (by
      have hb := fourthLateBase_one_le N
      nlinarith) hT).2 (by linarith)
  have hratio : 4 * Real.log x ≤
      ((fourthLateCutoff N : ℝ) / 3) ^ 2 /
        (2 * finiteRademacherVariance w) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hVpos)).2
    calc
      4 * Real.log x * (2 * finiteRademacherVariance w) ≤
          4 * Real.log x * (2 * (128 * x ^ 5)) := by gcongr
      _ ≤ (10000 / 9 : ℝ) * x ^ 5 * Real.log x := by
        have hp : 0 ≤ x ^ 5 * Real.log x := mul_nonneg (by positivity) hlog
        ring_nf
        nlinarith
      _ ≤ _ := hcut2
  have hHoeffding := finiteRademacherAbsTailProbability_le w hT hVpos
  have hexp : 2 * Real.exp (-(((fourthLateCutoff N : ℝ) / 3) ^ 2) /
      (2 * finiteRademacherVariance w)) ≤ 2 * Real.exp (-4 * Real.log x) := by
    gcongr
    calc
      -((fourthLateCutoff N : ℝ) / 3) ^ 2 / (2 * finiteRademacherVariance w) =
          -(((fourthLateCutoff N : ℝ) / 3) ^ 2 /
            (2 * finiteRademacherVariance w)) := by ring
      _ ≤ -4 * Real.log x := by simpa only [neg_mul] using neg_le_neg hratio
  have heq : Real.exp (-4 * Real.log x) = 1 / x ^ 4 := by
    rw [show -4 * Real.log x =
      -(Real.log x + Real.log x + Real.log x + Real.log x) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hx]
    ring
  calc
    finiteRademacherAbsTailProbability w ((fourthLateCutoff N : ℝ) / 3) ≤
        2 * Real.exp (-(((fourthLateCutoff N : ℝ) / 3) ^ 2) /
          (2 * finiteRademacherVariance w)) := hHoeffding
    _ ≤ 2 * Real.exp (-4 * Real.log x) := hexp
    _ = 2 / (N + 3 : ℝ) ^ 4 := by rw [heq]; dsimp [x]; ring

lemma fourthLateIncrement_third_tail_le (N : ℕ) :
    finiteRademacherAbsTailProbability (fourthIncrementWeight (N + 2))
        ((fourthLateCutoff N : ℝ) / 3) ≤ 2 / (N + 3 : ℝ) ^ 4 := by
  have hpos : 0 < finiteRademacherVariance (fourthIncrementWeight (N + 2)) := by
    rw [finiteRademacherVariance_fourthIncrementWeight]
    unfold fourthIncrementVarianceB
    positivity
  have hV0 := fourthIncrementVarianceB_upper_power (N + 2)
  have hV : finiteRademacherVariance (fourthIncrementWeight (N + 2)) ≤
      128 * (N + 3 : ℝ) ^ 5 := by
    rw [finiteRademacherVariance_fourthIncrementWeight]
    have hV0' : fourthIncrementVarianceB (N + 2) ≤
        24 * (N + 3 : ℝ) ^ 5 := by
      convert hV0 using 1 <;> push_cast <;> ring
    nlinarith [show 0 ≤ (N + 3 : ℝ) ^ 5 by positivity]
  exact finiteRademacher_lateCutoff_third_tail_le _ N hpos hV

lemma fourthEvenPerturbation_third_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthEvenPerturbationWords m
      ((fourthLateCutoff (2 * m - 2) : ℝ) / 3)).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 2 / (2 * m + 1 : ℝ) ^ 4 := by
  rw [fourthEvenPerturbationWords_density_eq]
  have hn : 2 * m - 2 + 3 = 2 * m + 1 := by omega
  have hnr : (((2 * m - 2 : ℕ) : ℝ) + 3) = (2 * m + 1 : ℕ) := by
    exact_mod_cast hn
  have hV0 := fourthEvenPerturbationVariance_le m
  have hV : finiteRademacherVariance (fourthEvenPerturbationWeight m) ≤
      128 * (((2 * m - 2 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by gcongr; push_cast; linarith)
  have h := finiteRademacher_lateCutoff_third_tail_le
    (fourthEvenPerturbationWeight m) (2 * m - 2)
    (fourthEvenPerturbationVariance_pos m) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

lemma fourthOddPerturbation_third_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthOddPerturbationWords m
      ((fourthLateCutoff (2 * m - 1) : ℝ) / 3)).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 2 / (2 * m + 2 : ℝ) ^ 4 := by
  rw [fourthOddPerturbationWords_density_eq]
  have hn : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  have hnr : (((2 * m - 1 : ℕ) : ℝ) + 3) = (2 * m + 2 : ℕ) := by
    exact_mod_cast hn
  have hV0 := fourthOddPerturbationVariance_le m
  have hV : finiteRademacherVariance (fourthOddPerturbationWeight m) ≤
      128 * (((2 * m - 1 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by gcongr; push_cast; linarith)
  have h := finiteRademacher_lateCutoff_third_tail_le
    (fourthOddPerturbationWeight m) (2 * m - 1)
    (fourthOddPerturbationVariance_pos m) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

end

/-! ### Upstream module `Research/FourthIncrementAxisBridge.lean` -/

noncomputable def fourthIncrementAxisWords (r k : ℕ) (T : ℝ) :
    Finset (AxisWord r) :=
  Finset.univ.filter fun w ↦ T ≤
    |fourthIntegratedRademacherSum (axisWordCoefficients w) (k + 1) -
      fourthIntegratedRademacherSum (axisWordCoefficients w) k|

noncomputable def fourthIncrementPrefixIndicator (k : ℕ) (T : ℝ)
    (y : Fin (k + 2) → Bool) : ℝ :=
  if T ≤ |(fourthSignedPair k (fourthPrefixSignsEquiv k y) 1 : ℝ)| then 1 else 0

lemma fourthIncrement_full_eq_prefix (k r : ℕ) (T : ℝ) (h : k + 2 ≤ 2 * r)
    (x : Fin (2 * r) → Bool) :
    (if T ≤ |fourthIntegratedRademacherSum (extendBits r x) (k + 1) -
        fourthIntegratedRademacherSum (extendBits r x) k| then (1 : ℝ) else 0) =
      fourthIncrementPrefixIndicator k T (fourthFullBitsEquiv k r h x).1 := by
  unfold fourthIncrementPrefixIndicator
  rw [fourthPrefixSigns_fullBits]
  rw [fourthSignedPair_one_eq_increment]

lemma sum_fourthIncrement_bits_eq_prefix (k r : ℕ) (T : ℝ) (h : k + 2 ≤ 2 * r) :
    (∑ x : Fin (2 * r) → Bool,
      if T ≤ |fourthIntegratedRademacherSum (extendBits r x) (k + 1) -
        fourthIntegratedRademacherSum (extendBits r x) k| then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (2 * r - (k + 2)) *
        ∑ y : Fin (k + 2) → Bool, fourthIncrementPrefixIndicator k T y := by
  calc
    _ = ∑ p : (Fin (k + 2) → Bool) × (Fin (2 * r - (k + 2)) → Bool),
        fourthIncrementPrefixIndicator k T p.1 := by
      apply Fintype.sum_equiv (fourthFullBitsEquiv k r h)
      intro x
      exact fourthIncrement_full_eq_prefix k r T h x
    _ = _ := sum_prod_prefix_function _ _ _

lemma sum_fourthIncrement_prefix_eq_signed (k : ℕ) (T : ℝ) :
    (∑ y : Fin (k + 2) → Bool, fourthIncrementPrefixIndicator k T y) =
      ∑ e : Option (Fin (k + 1)) → Bool,
        if T ≤ |(fourthSignedPair k e 1 : ℝ)| then (1 : ℝ) else 0 := by
  apply Fintype.sum_equiv (fourthPrefixSignsEquiv k)
  intro y
  rfl

lemma fourthIncrementAxisWords_density_eq (k r : ℕ) (T : ℝ) (h : k + 2 ≤ 2 * r) :
    ((fourthIncrementAxisWords r k T).card : ℝ) / (4 : ℝ) ^ r =
      finiteRademacherAbsTailProbability (fourthIncrementWeight k) T := by
  unfold fourthIncrementAxisWords
  rw [Finset.card_filter]
  push_cast
  have hsum : (∑ w : AxisWord r,
      if T ≤ |fourthIntegratedRademacherSum (axisWordCoefficients w) (k + 1) -
        fourthIntegratedRademacherSum (axisWordCoefficients w) k|
        then (1 : ℝ) else 0) =
      ∑ x : Fin (2 * r) → Bool,
        if T ≤ |fourthIntegratedRademacherSum (extendBits r x) (k + 1) -
          fourthIntegratedRademacherSum (extendBits r x) k|
          then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv (axisWordBitsEquiv r)
    intro w
    rfl
  rw [hsum]
  rw [show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
  rw [sum_fourthIncrement_bits_eq_prefix k r T h,
    sum_fourthIncrement_prefix_eq_signed]
  unfold finiteRademacherAbsTailProbability
  have hnum : (∑ e : Option (Fin (k + 1)) → Bool,
      if T ≤ |finiteRademacherRealSum (fourthIncrementWeight k) e| then (1 : ℝ) else 0) =
      ∑ e : Option (Fin (k + 1)) → Bool,
        if T ≤ |(fourthSignedPair k e 1 : ℝ)| then (1 : ℝ) else 0 := by
    apply Fintype.sum_congr
    intro e
    rw [finiteRademacherRealSum_fourthIncrementWeight]
  rw [← hnum]
  have hcard : Fintype.card (Option (Fin (k + 1))) = k + 2 := by simp
  rw [hcard]
  have htotal : k + 2 + (2 * r - (k + 2)) = 2 * r := Nat.add_sub_of_le h
  rw [← htotal, pow_add]
  have hdpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r - (k + 2)) := by positivity
  field_simp
  rw [show k + 2 + (2 * r - (k + 2)) - (k + 2) = 2 * r - (k + 2) by omega]
  congr 1
  apply Finset.sum_congr (by ext e; simp)
  intro e he
  rfl

/-! ### Upstream module `Research/FourthEvenCoordinateEvents.lean` -/

noncomputable def fourthEvenHorizontalSmallWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 1)) :=
  Finset.univ.filter fun w ↦ |fourthHorizontalEven (axisWordCoefficients w) m| ≤ 2 * T

noncomputable def fourthEvenHorizontalJumpWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 1)) :=
  Finset.univ.filter fun w ↦ T ≤
    |fourthHorizontalOdd (axisWordCoefficients w) m -
      fourthHorizontalEven (axisWordCoefficients w) m|

lemma card_le_add_of_subset_union {α : Type*} [DecidableEq α]
    (A B C : Finset α) (h : A ⊆ B ∪ C) : A.card ≤ B.card + C.card := by
  exact (Finset.card_le_card h).trans (Finset.card_union_le B C)

lemma card_le_add_three_of_subset {α : Type*} [DecidableEq α]
    (A B C D : Finset α) (h : A ⊆ B ∪ C ∪ D) :
    A.card ≤ B.card + C.card + D.card := by
  exact (Finset.card_le_card h).trans
    ((Finset.card_union_le (B ∪ C) D).trans (Nat.add_le_add_right (Finset.card_union_le B C) _))

lemma fourthEvenHorizontalSmallWords_density_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ((fourthEvenHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) ≤
      ((fourthIntegratedStripAxisWords (m + 1) (2 * m) (3 * T)).card : ℝ) /
          (4 : ℝ) ^ (m + 1) +
      ((fourthEvenPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) := by
  have hsub : fourthEvenHorizontalSmallWords m T ⊆
      fourthIntegratedStripAxisWords (m + 1) (2 * m) (3 * T) ∪
        fourthEvenPerturbationWords m T := by
    intro w hw
    rw [fourthEvenHorizontalSmallWords, Finset.mem_filter] at hw
    rw [Finset.mem_union]
    have hred := fourthHorizontalEven_small_reduce (axisWordCoefficients w) m
      (T := T / 3) (by positivity) (by nlinarith [hw.2])
    rcases hred with hsmall | hp
    · left
      simp [fourthIntegratedStripAxisWords]
      nlinarith
    · right
      simp [fourthEvenPerturbationWords]
      nlinarith
  have hc := card_le_add_of_subset_union _ _ _ hsub
  have hden : 0 < (4 : ℝ) ^ (m + 1) := by positivity
  calc
    ((fourthEvenHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) ≤
        (((fourthIntegratedStripAxisWords (m + 1) (2 * m) (3 * T)).card +
          (fourthEvenPerturbationWords m T).card : ℕ) : ℝ) /
          (4 : ℝ) ^ (m + 1) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hc
    _ = _ := by push_cast; ring

lemma fourthEvenHorizontalJumpWords_density_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ((fourthEvenHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) ≤
      ((fourthIncrementAxisWords (m + 1) (2 * m) (T / 3)).card : ℝ) /
          (4 : ℝ) ^ (m + 1) +
      ((fourthOddPerturbationWords m (T / 3)).card : ℝ) / (4 : ℝ) ^ (m + 1) +
      ((fourthEvenPerturbationWords m (T / 3)).card : ℝ) / (4 : ℝ) ^ (m + 1) := by
  have hsub : fourthEvenHorizontalJumpWords m T ⊆
      fourthIncrementAxisWords (m + 1) (2 * m) (T / 3) ∪
        fourthOddPerturbationWords m (T / 3) ∪
          fourthEvenPerturbationWords m (T / 3) := by
    intro w hw
    rw [fourthEvenHorizontalJumpWords, Finset.mem_filter] at hw
    rw [Finset.mem_union, Finset.mem_union]
    have hred := fourthHorizontal_even_increment_large_reduce
      (axisWordCoefficients w) m (T := T / 3) (by nlinarith [hw.2])
    rcases hred with hd | hp | hp
    · left; left
      simp [fourthIncrementAxisWords]
      exact hd
    · left; right
      simp [fourthOddPerturbationWords]
      exact hp
    · right
      simp [fourthEvenPerturbationWords]
      exact hp
  have hc := card_le_add_three_of_subset _ _ _ _ hsub
  have hden : 0 < (4 : ℝ) ^ (m + 1) := by positivity
  calc
    ((fourthEvenHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) ≤
        (((fourthIncrementAxisWords (m + 1) (2 * m) (T / 3)).card +
          (fourthOddPerturbationWords m (T / 3)).card +
          (fourthEvenPerturbationWords m (T / 3)).card : ℕ) : ℝ) /
          (4 : ℝ) ^ (m + 1) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hc
    _ = _ := by push_cast; ring

lemma fourthEvenHorizontalSmall_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthEvenHorizontalSmallWords m (fourthLateCutoff (2 * m - 2))).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤
      fourthSignedStripProbability (2 * m) (3 * fourthLateCutoff (2 * m - 2)) +
        2 / (2 * m + 1 : ℝ) ^ 4 := by
  have h := fourthEvenHorizontalSmallWords_density_le m
    (T := (fourthLateCutoff (2 * m - 2) : ℝ)) (by positivity)
  have hcast : 3 * (fourthLateCutoff (2 * m - 2) : ℝ) =
      ((3 * fourthLateCutoff (2 * m - 2) : ℕ) : ℝ) := by norm_num
  rw [hcast, fourthIntegratedStripAxisWords_density_eq (2 * m) (m + 1)
      (3 * fourthLateCutoff (2 * m - 2)) (by omega)] at h
  have hp := fourthEvenPerturbation_late_density_le m hm
  exact h.trans (add_le_add_right hp _)

lemma fourthOddPerturbation_evenCutoff_third_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthOddPerturbationWords m
      ((fourthLateCutoff (2 * m - 2) : ℝ) / 3)).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 2 / (2 * m + 1 : ℝ) ^ 4 := by
  rw [fourthOddPerturbationWords_density_eq]
  have hn : 2 * m - 2 + 3 = 2 * m + 1 := by omega
  have hnr : (((2 * m - 2 : ℕ) : ℝ) + 3) = (2 * m + 1 : ℕ) := by exact_mod_cast hn
  have hV0 := fourthOddPerturbationVariance_le m
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : finiteRademacherVariance (fourthOddPerturbationWeight m) ≤
      128 * (((2 * m - 2 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by gcongr; push_cast; linarith)
  have h := finiteRademacher_lateCutoff_third_tail_le
    (fourthOddPerturbationWeight m) (2 * m - 2)
    (fourthOddPerturbationVariance_pos m) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

lemma fourthEvenHorizontalJump_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthEvenHorizontalJumpWords m (fourthLateCutoff (2 * m - 2))).card : ℝ) /
        (4 : ℝ) ^ (m + 1) ≤ 6 / (2 * m + 1 : ℝ) ^ 4 := by
  have h := fourthEvenHorizontalJumpWords_density_le m
    (T := (fourthLateCutoff (2 * m - 2) : ℝ)) (by positivity)
  have hinc := fourthLateIncrement_third_tail_le (2 * m - 2)
  have hodd := fourthOddPerturbation_evenCutoff_third_density_le m hm
  have heven := fourthEvenPerturbation_third_late_density_le m hm
  rw [fourthIncrementAxisWords_density_eq (2 * m) (m + 1)
      ((fourthLateCutoff (2 * m - 2) : ℝ) / 3) (by omega)] at h
  have hn : 2 * m - 2 + 3 = 2 * m + 1 := by omega
  have hnr : (((2 * m - 2 : ℕ) : ℝ) + 3) = (2 * m + 1 : ℕ) := by exact_mod_cast hn
  rw [hnr] at hinc
  have hk : 2 * m - 2 + 2 = 2 * m := by omega
  rw [hk] at hinc
  have hinc' : finiteRademacherAbsTailProbability (fourthIncrementWeight (2 * m))
      ((fourthLateCutoff (2 * m - 2) : ℝ) / 3) ≤
      2 / (2 * m + 1 : ℝ) ^ 4 := by
    convert hinc using 1 <;> norm_num
  calc
    _ ≤ finiteRademacherAbsTailProbability (fourthIncrementWeight (2 * m))
          ((fourthLateCutoff (2 * m - 2) : ℝ) / 3) +
        ((fourthOddPerturbationWords m
          ((fourthLateCutoff (2 * m - 2) : ℝ) / 3)).card : ℝ) / (4 : ℝ) ^ (m + 1) +
        ((fourthEvenPerturbationWords m
          ((fourthLateCutoff (2 * m - 2) : ℝ) / 3)).card : ℝ) / (4 : ℝ) ^ (m + 1) := h
    _ ≤ 2 / (2 * m + 1 : ℝ) ^ 4 + 2 / (2 * m + 1 : ℝ) ^ 4 +
        2 / (2 * m + 1 : ℝ) ^ 4 := add_le_add (add_le_add hinc' hodd) heven
    _ = 6 / (2 * m + 1 : ℝ) ^ 4 := by ring

/-! ### Upstream module `Research/FourthOddPerturbationExtension.lean` -/

noncomputable def oddAxisPrefixWord (m : ℕ) (w : AxisWord (m + 2)) : AxisWord (m + 1) :=
  (axisWordBitsEquiv (m + 1)).symm
    (fourthFullBitsEquiv (2 * m) (m + 2) (by omega) (axisWordBits w)).1

noncomputable def oddAxisSplitEquiv (m : ℕ) :
    AxisWord (m + 2) ≃
      AxisWord (m + 1) × (Fin (2 * (m + 2) - (2 * m + 2)) → Bool) :=
  (axisWordBitsEquiv (m + 2)).trans <|
    (fourthFullBitsEquiv (2 * m) (m + 2) (by omega)).trans <|
      Equiv.prodCongr (axisWordBitsEquiv (m + 1)).symm (Equiv.refl _)

lemma oddAxisSplitEquiv_fst (m : ℕ) (w : AxisWord (m + 2)) :
    (oddAxisSplitEquiv m w).1 = oddAxisPrefixWord m w := rfl

lemma oddAxisPrefix_coefficients (m : ℕ) (w : AxisWord (m + 2)) (i : ℕ)
    (hi : i < 2 * (m + 1)) :
    axisWordCoefficients (oddAxisPrefixWord m w) i = axisWordCoefficients w i := by
  unfold axisWordCoefficients
  rw [extendBits_of_lt _ hi, extendBits_of_lt _ (by omega)]
  have happly := (axisWordBitsEquiv (m + 1)).apply_symm_apply
    (fourthFullBitsEquiv (2 * m) (m + 2) (by omega) (axisWordBits w)).1
  have hbit := congrFun happly ⟨i, hi⟩
  change (axisWordBitsEquiv (m + 1))
      ((axisWordBitsEquiv (m + 1)).symm
        (fourthFullBitsEquiv (2 * m) (m + 2) (by omega) (axisWordBits w)).1)
      ⟨i, hi⟩ = axisWordBits w ⟨i, by omega⟩
  rw [hbit]
  exact fourthFullBitsEquiv_fst (2 * m) (m + 2) (by omega)
    (axisWordBits w) ⟨i, by omega⟩

lemma fourthVerticalOdd_prefix_eq (m : ℕ) (w : AxisWord (m + 2)) :
    fourthVerticalOdd (axisWordCoefficients (oddAxisPrefixWord m w)) m =
      fourthVerticalOdd (axisWordCoefficients w) m := by
  unfold fourthVerticalOdd pairVertical
  apply Finset.sum_congr rfl
  intro j hj
  rw [oddAxisPrefix_coefficients m w (2 * j) (by
      simp only [Finset.mem_range] at hj
      omega),
    oddAxisPrefix_coefficients m w (2 * j + 1) (by
      simp only [Finset.mem_range] at hj
      omega)]

noncomputable def fourthOddPerturbationExtendedWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 2)) :=
  Finset.univ.filter fun w ↦ T ≤ |fourthVerticalOdd (axisWordCoefficients w) m|

lemma fourthOddPerturbationExtendedWords_density_eq (m : ℕ) (T : ℝ) :
    ((fourthOddPerturbationExtendedWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) =
      ((fourthOddPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) := by
  unfold fourthOddPerturbationExtendedWords fourthOddPerturbationWords
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  have hsum : (∑ w : AxisWord (m + 2),
      if T ≤ |fourthVerticalOdd (axisWordCoefficients w) m| then (1 : ℝ) else 0) =
      ∑ p : AxisWord (m + 1) ×
          (Fin (2 * (m + 2) - (2 * m + 2)) → Bool),
        if T ≤ |fourthVerticalOdd (axisWordCoefficients p.1) m| then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv (oddAxisSplitEquiv m)
    intro w
    rw [oddAxisSplitEquiv_fst, fourthVerticalOdd_prefix_eq]
  rw [hsum, Fintype.sum_prod_type]
  rw [show (∑ a : AxisWord (m + 1),
      ∑ _b : Fin (2 * (m + 2) - (2 * m + 2)) → Bool,
        if T ≤ |fourthVerticalOdd (axisWordCoefficients a) m| then (1 : ℝ) else 0) =
      ∑ a : AxisWord (m + 1),
        (2 : ℝ) ^ (2 * (m + 2) - (2 * m + 2)) *
          (if T ≤ |fourthVerticalOdd (axisWordCoefficients a) m| then 1 else 0) by
    apply Finset.sum_congr rfl
    intro a ha
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]]
  rw [← Finset.mul_sum]
  have hrem : 2 * (m + 2) - (2 * m + 2) = 2 := by omega
  rw [hrem]
  norm_num [pow_succ]
  ring

/-! ### Upstream module `Research/FourthOddCoordinateEvents.lean` -/

noncomputable def fourthOddHorizontalSmallWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 2)) :=
  Finset.univ.filter fun w ↦ |fourthHorizontalOdd (axisWordCoefficients w) m| ≤ 2 * T

noncomputable def fourthOddHorizontalJumpWords (m : ℕ) (T : ℝ) :
    Finset (AxisWord (m + 2)) :=
  Finset.univ.filter fun w ↦ T ≤
    |fourthHorizontalEven (axisWordCoefficients w) (m + 1) -
      fourthHorizontalOdd (axisWordCoefficients w) m|

lemma fourthOddHorizontalSmallWords_density_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ((fourthOddHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
      ((fourthIntegratedStripAxisWords (m + 2) (2 * m + 1) (3 * T)).card : ℝ) /
          (4 : ℝ) ^ (m + 2) +
      ((fourthOddPerturbationExtendedWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) := by
  have hsub : fourthOddHorizontalSmallWords m T ⊆
      fourthIntegratedStripAxisWords (m + 2) (2 * m + 1) (3 * T) ∪
        fourthOddPerturbationExtendedWords m T := by
    intro w hw
    rw [fourthOddHorizontalSmallWords, Finset.mem_filter] at hw
    rw [Finset.mem_union]
    have hred := fourthHorizontalOdd_small_reduce (axisWordCoefficients w) m
      (T := T / 3) (by positivity) (by nlinarith [hw.2])
    rcases hred with hsmall | hp
    · left
      simp [fourthIntegratedStripAxisWords]
      nlinarith
    · right
      simp [fourthOddPerturbationExtendedWords]
      nlinarith
  have hc := card_le_add_of_subset_union _ _ _ hsub
  have hden : 0 < (4 : ℝ) ^ (m + 2) := by positivity
  calc
    ((fourthOddHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
        (((fourthIntegratedStripAxisWords (m + 2) (2 * m + 1) (3 * T)).card +
          (fourthOddPerturbationExtendedWords m T).card : ℕ) : ℝ) /
          (4 : ℝ) ^ (m + 2) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hc
    _ = _ := by push_cast; ring

lemma fourthOddHorizontalJumpWords_density_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ((fourthOddHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
      ((fourthIncrementAxisWords (m + 2) (2 * m + 1) (T / 3)).card : ℝ) /
          (4 : ℝ) ^ (m + 2) +
      ((fourthEvenPerturbationWords (m + 1) (T / 3)).card : ℝ) / (4 : ℝ) ^ (m + 2) +
      ((fourthOddPerturbationExtendedWords m (T / 3)).card : ℝ) /
        (4 : ℝ) ^ (m + 2) := by
  have hsub : fourthOddHorizontalJumpWords m T ⊆
      fourthIncrementAxisWords (m + 2) (2 * m + 1) (T / 3) ∪
        fourthEvenPerturbationWords (m + 1) (T / 3) ∪
          fourthOddPerturbationExtendedWords m (T / 3) := by
    intro w hw
    rw [fourthOddHorizontalJumpWords, Finset.mem_filter] at hw
    rw [Finset.mem_union, Finset.mem_union]
    have hred := fourthHorizontal_odd_increment_large_reduce
      (axisWordCoefficients w) m (T := T / 3) (by nlinarith [hw.2])
    rcases hred with hd | hp | hp
    · left; left
      simp [fourthIncrementAxisWords]
      exact hd
    · left; right
      simp [fourthEvenPerturbationWords]
      exact hp
    · right
      simp [fourthOddPerturbationExtendedWords]
      exact hp
  have hc := card_le_add_three_of_subset _ _ _ _ hsub
  have hden : 0 < (4 : ℝ) ^ (m + 2) := by positivity
  calc
    ((fourthOddHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
        (((fourthIncrementAxisWords (m + 2) (2 * m + 1) (T / 3)).card +
          (fourthEvenPerturbationWords (m + 1) (T / 3)).card +
          (fourthOddPerturbationExtendedWords m (T / 3)).card : ℕ) : ℝ) /
          (4 : ℝ) ^ (m + 2) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hc
    _ = _ := by push_cast; ring

lemma fourthOddHorizontalSmall_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthOddHorizontalSmallWords m (fourthLateCutoff (2 * m - 1))).card : ℝ) /
        (4 : ℝ) ^ (m + 2) ≤
      fourthSignedStripProbability (2 * m + 1) (3 * fourthLateCutoff (2 * m - 1)) +
        2 / (2 * m + 2 : ℝ) ^ 4 := by
  have h := fourthOddHorizontalSmallWords_density_le m
    (T := (fourthLateCutoff (2 * m - 1) : ℝ)) (by positivity)
  have hcast : 3 * (fourthLateCutoff (2 * m - 1) : ℝ) =
      ((3 * fourthLateCutoff (2 * m - 1) : ℕ) : ℝ) := by norm_num
  rw [hcast, fourthIntegratedStripAxisWords_density_eq (2 * m + 1) (m + 2)
      (3 * fourthLateCutoff (2 * m - 1)) (by omega),
    fourthOddPerturbationExtendedWords_density_eq] at h
  have hp := fourthOddPerturbation_late_density_le m hm
  exact h.trans (add_le_add_right hp _)

lemma fourthEvenPerturbation_oddCutoff_third_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthEvenPerturbationWords (m + 1)
      ((fourthLateCutoff (2 * m - 1) : ℝ) / 3)).card : ℝ) /
        (4 : ℝ) ^ (m + 2) ≤ 2 / (2 * m + 2 : ℝ) ^ 4 := by
  rw [fourthEvenPerturbationWords_density_eq]
  have hn : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  have hnr : (((2 * m - 1 : ℕ) : ℝ) + 3) = (2 * m + 2 : ℕ) := by exact_mod_cast hn
  have hV0 := fourthEvenPerturbationVariance_le (m + 1)
  have hV : finiteRademacherVariance (fourthEvenPerturbationWeight (m + 1)) ≤
      128 * (((2 * m - 1 : ℕ) : ℝ) + 3) ^ 5 := by
    rw [hnr]
    exact hV0.trans (by gcongr; push_cast; linarith)
  have h := finiteRademacher_lateCutoff_third_tail_le
    (fourthEvenPerturbationWeight (m + 1)) (2 * m - 1)
    (fourthEvenPerturbationVariance_pos (m + 1)) hV
  rw [hnr] at h
  convert h using 1 <;> norm_num

lemma fourthOddHorizontalJump_late_density_le (m : ℕ) (hm : 1 ≤ m) :
    ((fourthOddHorizontalJumpWords m (fourthLateCutoff (2 * m - 1))).card : ℝ) /
        (4 : ℝ) ^ (m + 2) ≤ 6 / (2 * m + 2 : ℝ) ^ 4 := by
  have h := fourthOddHorizontalJumpWords_density_le m
    (T := (fourthLateCutoff (2 * m - 1) : ℝ)) (by positivity)
  rw [fourthIncrementAxisWords_density_eq (2 * m + 1) (m + 2)
      ((fourthLateCutoff (2 * m - 1) : ℝ) / 3) (by omega),
    fourthOddPerturbationExtendedWords_density_eq] at h
  have hinc := fourthLateIncrement_third_tail_le (2 * m - 1)
  have heven := fourthEvenPerturbation_oddCutoff_third_density_le m hm
  have hodd := fourthOddPerturbation_third_late_density_le m hm
  have hn : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  have hnr : (((2 * m - 1 : ℕ) : ℝ) + 3) = (2 * m + 2 : ℕ) := by exact_mod_cast hn
  rw [hnr] at hinc
  have hk : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  rw [hk] at hinc
  have hinc' : finiteRademacherAbsTailProbability (fourthIncrementWeight (2 * m + 1))
      ((fourthLateCutoff (2 * m - 1) : ℝ) / 3) ≤ 2 / (2 * m + 2 : ℝ) ^ 4 := by
    convert hinc using 1 <;> norm_num
  calc
    _ ≤ finiteRademacherAbsTailProbability (fourthIncrementWeight (2 * m + 1))
          ((fourthLateCutoff (2 * m - 1) : ℝ) / 3) +
        ((fourthEvenPerturbationWords (m + 1)
          ((fourthLateCutoff (2 * m - 1) : ℝ) / 3)).card : ℝ) / (4 : ℝ) ^ (m + 2) +
        ((fourthOddPerturbationWords m
          ((fourthLateCutoff (2 * m - 1) : ℝ) / 3)).card : ℝ) / (4 : ℝ) ^ (m + 1) := h
    _ ≤ 2 / (2 * m + 2 : ℝ) ^ 4 + 2 / (2 * m + 2 : ℝ) ^ 4 +
        2 / (2 * m + 2 : ℝ) ^ 4 := add_le_add (add_le_add hinc' heven) hodd
    _ = 6 / (2 * m + 2 : ℝ) ^ 4 := by ring

/-! ### Upstream module `Research/HorizontalCoreForms.lean` -/

noncomputable def horizontalCoreCanonicalSign {n : ℕ} (c : HorizontalCore n) : Fin n → Bool :=
  (scheduleDownEquiv c.1).symm (c.2.1, ∅)

noncomputable def horizontalCoreCanonicalPath {n : ℕ} (c : HorizontalCore n) :
    Finset (Fin n) × (Fin n → Bool) :=
  (c.1, horizontalCoreCanonicalSign c)

noncomputable def rawAxisSuffix {s r : ℕ}
    (w : Finset (Fin (s + r)) × (Fin (s + r) → Bool)) : AxisWord r :=
  (fun i ↦ decide (Fin.natAdd s i ∈ w.1),
    fun i ↦ w.2 (Fin.natAdd s i))

noncomputable def horizontalCoreCanonicalSuffix {s r : ℕ} (c : HorizontalCore (s + r)) :
    AxisWord r := rawAxisSuffix (horizontalCoreCanonicalPath c)

lemma oneCoordinateHorizontalCore_fst {n : ℕ} (p : HorizontalGoodPath n) :
    (oneCoordinateHorizontalCore p).1 = p.1.1 := rfl

lemma oneCoordinateHorizontalCore_snd_val {n : ℕ} (p : HorizontalGoodPath n) :
    (oneCoordinateHorizontalCore p).2.1 = (scheduleDownEquiv p.1.1 p.1.2).1 := rfl

lemma axisHorizontalCore_fst {n : ℕ} (p : AxisGoodPath n) :
    (axisHorizontalCore p).1 = p.1.1 := rfl

lemma axisHorizontalCore_snd_val {n : ℕ} (p : AxisGoodPath n) :
    (axisHorizontalCore p).2.1 = (scheduleDownEquiv p.1.1 p.1.2).1 := rfl

lemma horizontalCoreCanonical_compressed_fst {n : ℕ} (c : HorizontalCore n) :
    (scheduleDownEquiv c.1 (horizontalCoreCanonicalSign c)).1 = c.2.1 := by
  unfold horizontalCoreCanonicalSign
  exact congrArg Prod.fst ((scheduleDownEquiv c.1).apply_symm_apply (c.2.1, ∅))

lemma sign_eq_of_compressed_fst_eq {n : ℕ} (H : Finset (Fin n))
    (S U : Fin n → Bool)
    (h : (scheduleDownEquiv H S).1 = (scheduleDownEquiv H U).1)
    (i : Fin n) (hi : i ∈ H) : S i = U i := by
  let j : Fin H.card := (H.orderIsoOfFin rfl).symm ⟨i, hi⟩
  have hj := congrArg (fun D : Finset (Fin H.card) ↦ j ∈ D) h
  have happ := (H.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩
  have he : H.orderEmbOfFin rfl j = i := congrArg Subtype.val happ
  simp only [mem_scheduleDownEquiv_fst] at hj
  rw [he] at hj
  cases hS : S i <;> cases hU : U i <;> simp_all

lemma horizontalGood_sign_eq_canonical {n : ℕ} (p : HorizontalGoodPath n)
    (i : Fin n) (hi : i ∈ p.1.1) :
    p.1.2 i = horizontalCoreCanonicalSign (oneCoordinateHorizontalCore p) i := by
  apply sign_eq_of_compressed_fst_eq p.1.1
  · rw [← oneCoordinateHorizontalCore_snd_val p]
    have hc := horizontalCoreCanonical_compressed_fst (oneCoordinateHorizontalCore p)
    convert hc.symm
    all_goals first | exact (oneCoordinateHorizontalCore_fst p).symm | rfl
  · exact hi

lemma axisGood_sign_eq_canonical {n : ℕ} (p : AxisGoodPath n)
    (i : Fin n) (hi : i ∈ p.1.1) :
    p.1.2 i = horizontalCoreCanonicalSign (axisHorizontalCore p) i := by
  apply sign_eq_of_compressed_fst_eq p.1.1
  · rw [← axisHorizontalCore_snd_val p]
    have hc := horizontalCoreCanonical_compressed_fst (axisHorizontalCore p)
    convert hc.symm
    all_goals first | exact (axisHorizontalCore_fst p).symm | rfl
  · exact hi

lemma pairHorizontal_horizontalSuffix_eq_core {s r : ℕ}
    (p : HorizontalGoodPath (s + r)) (j : Fin r) :
    pairHorizontal (axisWordCoefficients (horizontalAxisSuffix p)) j.val =
      pairHorizontal (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p))) j.val := by
  rw [pairHorizontal_axisWord, pairHorizontal_axisWord]
  let i : Fin (s + r) := Fin.natAdd s j.rev
  by_cases hi : i ∈ p.1.1
  · have hs : p.1.2 i =
        horizontalCoreCanonicalSign (oneCoordinateHorizontalCore p) i :=
      horizontalGood_sign_eq_canonical p i hi
    simp only [horizontalAxisSuffix, horizontalCoreCanonicalSuffix, rawAxisSuffix,
      horizontalCoreCanonicalPath]
    have h1 : Fin.natAdd s j.rev ∈ p.1.1 := hi
    have h2 : Fin.natAdd s j.rev ∈ (oneCoordinateHorizontalCore p).1 := by
      simpa [i, oneCoordinateHorizontalCore_fst] using hi
    exact (if_pos (decide_eq_true h1)).trans
      ((congrArg sign hs).trans (if_pos (decide_eq_true h2)).symm)
  · simp only [horizontalAxisSuffix, horizontalCoreCanonicalSuffix, rawAxisSuffix,
      horizontalCoreCanonicalPath]
    have h1 : Fin.natAdd s j.rev ∉ p.1.1 := hi
    have h2 : Fin.natAdd s j.rev ∉ (oneCoordinateHorizontalCore p).1 := by
      simpa [i, oneCoordinateHorizontalCore_fst] using hi
    exact (if_neg (mt of_decide_eq_true h1)).trans (if_neg (mt of_decide_eq_true h2)).symm

lemma pairHorizontal_axisSuffix_eq_core {s r : ℕ}
    (p : AxisGoodPath (s + r)) (j : Fin r) :
    pairHorizontal (axisWordCoefficients (axisSuffix p)) j.val =
      pairHorizontal (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (axisHorizontalCore p))) j.val := by
  rw [pairHorizontal_axisWord, pairHorizontal_axisWord]
  let i : Fin (s + r) := Fin.natAdd s j.rev
  by_cases hi : i ∈ p.1.1
  · have hs : p.1.2 i =
        horizontalCoreCanonicalSign (axisHorizontalCore p) i :=
      axisGood_sign_eq_canonical p i hi
    simp only [axisSuffix, horizontalCoreCanonicalSuffix, rawAxisSuffix,
      horizontalCoreCanonicalPath]
    have h1 : Fin.natAdd s j.rev ∈ p.1.1 := hi
    have h2 : Fin.natAdd s j.rev ∈ (axisHorizontalCore p).1 := by
      simpa [i, axisHorizontalCore_fst] using hi
    exact (if_pos (decide_eq_true h1)).trans
      ((congrArg sign hs).trans (if_pos (decide_eq_true h2)).symm)
  · simp only [axisSuffix, horizontalCoreCanonicalSuffix, rawAxisSuffix,
      horizontalCoreCanonicalPath]
    have h1 : Fin.natAdd s j.rev ∉ p.1.1 := hi
    have h2 : Fin.natAdd s j.rev ∉ (axisHorizontalCore p).1 := by
      simpa [i, axisHorizontalCore_fst] using hi
    exact (if_neg (mt of_decide_eq_true h1)).trans (if_neg (mt of_decide_eq_true h2)).symm

lemma fourthHorizontalEven_horizontalSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : HorizontalGoodPath (s + r)) :
    fourthHorizontalEven (axisWordCoefficients (horizontalAxisSuffix p)) m =
      fourthHorizontalEven (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p))) m := by
  unfold fourthHorizontalEven
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_horizontalSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthHorizontalOdd_horizontalSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : HorizontalGoodPath (s + r)) :
    fourthHorizontalOdd (axisWordCoefficients (horizontalAxisSuffix p)) m =
      fourthHorizontalOdd (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p))) m := by
  unfold fourthHorizontalOdd
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_horizontalSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthHorizontalEven_axisSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : AxisGoodPath (s + r)) :
    fourthHorizontalEven (axisWordCoefficients (axisSuffix p)) m =
      fourthHorizontalEven (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (axisHorizontalCore p))) m := by
  unfold fourthHorizontalEven
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_axisSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthHorizontalOdd_axisSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : AxisGoodPath (s + r)) :
    fourthHorizontalOdd (axisWordCoefficients (axisSuffix p)) m =
      fourthHorizontalOdd (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (axisHorizontalCore p))) m := by
  unfold fourthHorizontalOdd
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_axisSuffix_eq_core p ⟨j, hjr⟩]

/-! ### Upstream module `Research/AxisHorizontalEventTransfer.lean` -/

section
set_option maxHeartbeats 1000000

lemma fourthEvenHorizontalSmall_axisGood_density_le (s m : ℕ) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + (m + 1)) //
        axisSuffix p ∈ fourthEvenHorizontalSmallWords m T} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (((fourthEvenHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
        16 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
  have haxis : ∀ p : AxisGoodPath (s + (m + 1)),
      axisSuffix p ∈ fourthEvenHorizontalSmallWords m T ↔
        horizontalCoreCanonicalSuffix (axisHorizontalCore p) ∈
          fourthEvenHorizontalSmallWords m T := by
    intro p
    simp only [fourthEvenHorizontalSmallWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalEven_axisSuffix_eq_core (by omega) p]
  have hhoriz : ∀ p : HorizontalGoodPath (s + (m + 1)),
      horizontalAxisSuffix p ∈ fourthEvenHorizontalSmallWords m T ↔
        horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p) ∈
          fourthEvenHorizontalSmallWords m T := by
    intro p
    simp only [fourthEvenHorizontalSmallWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalEven_horizontalSuffix_eq_core (by omega) p]
  exact axisGood_horizontal_terminal_event_natCard_density_le s (m + 1) (by omega)
    (fourthEvenHorizontalSmallWords m T)
    (fun c ↦ horizontalCoreCanonicalSuffix c ∈ fourthEvenHorizontalSmallWords m T)
    (fun p ↦ axisSuffix p ∈ fourthEvenHorizontalSmallWords m T) haxis hhoriz

lemma fourthEvenHorizontalJump_axisGood_density_le (s m : ℕ) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + (m + 1)) //
        axisSuffix p ∈ fourthEvenHorizontalJumpWords m T} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (((fourthEvenHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
        16 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
  have haxis : ∀ p : AxisGoodPath (s + (m + 1)),
      axisSuffix p ∈ fourthEvenHorizontalJumpWords m T ↔
        horizontalCoreCanonicalSuffix (axisHorizontalCore p) ∈
          fourthEvenHorizontalJumpWords m T := by
    intro p
    simp only [fourthEvenHorizontalJumpWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalOdd_axisSuffix_eq_core (by omega) p,
      fourthHorizontalEven_axisSuffix_eq_core (by omega) p]
  have hhoriz : ∀ p : HorizontalGoodPath (s + (m + 1)),
      horizontalAxisSuffix p ∈ fourthEvenHorizontalJumpWords m T ↔
        horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p) ∈
          fourthEvenHorizontalJumpWords m T := by
    intro p
    simp only [fourthEvenHorizontalJumpWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalOdd_horizontalSuffix_eq_core (by omega) p,
      fourthHorizontalEven_horizontalSuffix_eq_core (by omega) p]
  exact axisGood_horizontal_terminal_event_natCard_density_le s (m + 1) (by omega)
    (fourthEvenHorizontalJumpWords m T)
    (fun c ↦ horizontalCoreCanonicalSuffix c ∈ fourthEvenHorizontalJumpWords m T)
    (fun p ↦ axisSuffix p ∈ fourthEvenHorizontalJumpWords m T) haxis hhoriz

lemma fourthOddHorizontalSmall_axisGood_density_le (s m : ℕ) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + (m + 2)) //
        axisSuffix p ∈ fourthOddHorizontalSmallWords m T} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (((fourthOddHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
        16 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
  have haxis : ∀ p : AxisGoodPath (s + (m + 2)),
      axisSuffix p ∈ fourthOddHorizontalSmallWords m T ↔
        horizontalCoreCanonicalSuffix (axisHorizontalCore p) ∈
          fourthOddHorizontalSmallWords m T := by
    intro p
    simp only [fourthOddHorizontalSmallWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalOdd_axisSuffix_eq_core (by omega) p]
  have hhoriz : ∀ p : HorizontalGoodPath (s + (m + 2)),
      horizontalAxisSuffix p ∈ fourthOddHorizontalSmallWords m T ↔
        horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p) ∈
          fourthOddHorizontalSmallWords m T := by
    intro p
    simp only [fourthOddHorizontalSmallWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalOdd_horizontalSuffix_eq_core (by omega) p]
  exact axisGood_horizontal_terminal_event_natCard_density_le s (m + 2) (by omega)
    (fourthOddHorizontalSmallWords m T)
    (fun c ↦ horizontalCoreCanonicalSuffix c ∈ fourthOddHorizontalSmallWords m T)
    (fun p ↦ axisSuffix p ∈ fourthOddHorizontalSmallWords m T) haxis hhoriz

lemma fourthOddHorizontalJump_axisGood_density_le (s m : ℕ) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + (m + 2)) //
        axisSuffix p ∈ fourthOddHorizontalJumpWords m T} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (((fourthOddHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
        16 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
  have haxis : ∀ p : AxisGoodPath (s + (m + 2)),
      axisSuffix p ∈ fourthOddHorizontalJumpWords m T ↔
        horizontalCoreCanonicalSuffix (axisHorizontalCore p) ∈
          fourthOddHorizontalJumpWords m T := by
    intro p
    simp only [fourthOddHorizontalJumpWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalEven_axisSuffix_eq_core (by omega) p,
      fourthHorizontalOdd_axisSuffix_eq_core (by omega) p]
  have hhoriz : ∀ p : HorizontalGoodPath (s + (m + 2)),
      horizontalAxisSuffix p ∈ fourthOddHorizontalJumpWords m T ↔
        horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p) ∈
          fourthOddHorizontalJumpWords m T := by
    intro p
    simp only [fourthOddHorizontalJumpWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [fourthHorizontalEven_horizontalSuffix_eq_core (by omega) p,
      fourthHorizontalOdd_horizontalSuffix_eq_core (by omega) p]
  exact axisGood_horizontal_terminal_event_natCard_density_le s (m + 2) (by omega)
    (fourthOddHorizontalJumpWords m T)
    (fun c ↦ horizontalCoreCanonicalSuffix c ∈ fourthOddHorizontalJumpWords m T)
    (fun p ↦ axisSuffix p ∈ fourthOddHorizontalJumpWords m T) haxis hhoriz

end

/-! ### Upstream module `Research/AxisVerticalEventTransfer.lean` -/

lemma scheduleDownEquiv_compl_fst {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) :
    (scheduleDownEquiv Hᶜ S).1 = (scheduleDownEquiv H S).2 := by
  ext i
  simp

lemma scheduleDownEquiv_compl_snd {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) :
    IsMeander (scheduleDownEquiv Hᶜ S).2 ↔ IsMeander (scheduleDownEquiv H S).1 := by
  rw [scheduleDownEquiv_snd_eq, scheduleDownEquiv_fst_eq, compl_compl]

lemma axisGood_compl_iff {n : ℕ} (H : Finset (Fin n)) (S : Fin n → Bool) :
    AxisGood Hᶜ S ↔ AxisGood H S := by
  rw [AxisGood, AxisGood, scheduleDownEquiv_compl_fst,
    scheduleDownEquiv_compl_snd]
  tauto

noncomputable def rotateAxisGoodPath {n : ℕ} (p : AxisGoodPath n) : AxisGoodPath n :=
  ⟨(p.1.1ᶜ, p.1.2), (axisGood_compl_iff p.1.1 p.1.2).mpr p.property⟩

lemma rotateAxisGoodPath_involutive {n : ℕ} : Function.Involutive
    (rotateAxisGoodPath : AxisGoodPath n → AxisGoodPath n) := by
  intro p
  apply Subtype.ext
  apply Prod.ext
  · simp [rotateAxisGoodPath]
  · rfl

noncomputable def rotateAxisGoodEquiv (n : ℕ) : AxisGoodPath n ≃ AxisGoodPath n where
  toFun := rotateAxisGoodPath
  invFun := rotateAxisGoodPath
  left_inv := rotateAxisGoodPath_involutive
  right_inv := rotateAxisGoodPath_involutive

noncomputable def swapAxisWord {r : ℕ} (w : AxisWord r) : AxisWord r :=
  (fun i ↦ !(w.1 i), w.2)

lemma axisSuffix_rotate {s r : ℕ} (p : AxisGoodPath (s + r)) :
    axisSuffix (rotateAxisGoodPath p) = swapAxisWord (axisSuffix p) := by
  apply Prod.ext
  · funext i
    simp [axisSuffix, rotateAxisGoodPath, swapAxisWord]
  · rfl

lemma pairHorizontal_swapAxisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairHorizontal (axisWordCoefficients (swapAxisWord w)) j.val =
      pairVertical (axisWordCoefficients w) j.val := by
  rw [pairHorizontal_axisWord, pairVertical_axisWord]
  cases h : w.1 j.rev <;> simp [swapAxisWord, h]

lemma pairVertical_swapAxisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairVertical (axisWordCoefficients (swapAxisWord w)) j.val =
      pairHorizontal (axisWordCoefficients w) j.val := by
  rw [pairVertical_axisWord, pairHorizontal_axisWord]
  cases h : w.1 j.rev <;> simp [swapAxisWord, h]

lemma swapAxisWord_involutive {r : ℕ} : Function.Involutive (swapAxisWord : AxisWord r → AxisWord r) := by
  intro w
  apply Prod.ext
  · funext i
    simp [swapAxisWord]
  · rfl

noncomputable def swapAxisWordEquiv (r : ℕ) : AxisWord r ≃ AxisWord r where
  toFun := swapAxisWord
  invFun := swapAxisWord
  left_inv := swapAxisWord_involutive
  right_inv := swapAxisWord_involutive

noncomputable def swappedAxisWords {r : ℕ} (E : Finset (AxisWord r)) :
    Finset (AxisWord r) := Finset.univ.filter fun w ↦ swapAxisWord w ∈ E

@[simp] lemma mem_swappedAxisWords {r : ℕ} (E : Finset (AxisWord r)) (w : AxisWord r) :
    w ∈ swappedAxisWords E ↔ swapAxisWord w ∈ E := by
  simp [swappedAxisWords]

lemma swappedAxisWords_card {r : ℕ} (E : Finset (AxisWord r)) :
    (swappedAxisWords E).card = E.card := by
  apply Finset.card_equiv (swapAxisWordEquiv r)
  intro w
  exact mem_swappedAxisWords E w

lemma pairVertical_swap_horizontalSuffix_eq_core {s r : ℕ}
    (p : HorizontalGoodPath (s + r)) (j : Fin r) :
    pairVertical (axisWordCoefficients (swapAxisWord (horizontalAxisSuffix p))) j.val =
      pairVertical (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p)))) j.val := by
  calc
    _ = pairHorizontal (axisWordCoefficients (horizontalAxisSuffix p)) j.val :=
      pairVertical_swapAxisWord _ j
    _ = pairHorizontal (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p))) j.val :=
      pairHorizontal_horizontalSuffix_eq_core p j
    _ = _ := (pairVertical_swapAxisWord _ j).symm

lemma pairVertical_swap_axisSuffix_eq_core {s r : ℕ}
    (p : AxisGoodPath (s + r)) (j : Fin r) :
    pairVertical (axisWordCoefficients (swapAxisWord (axisSuffix p))) j.val =
      pairVertical (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (axisHorizontalCore p)))) j.val := by
  calc
    _ = pairHorizontal (axisWordCoefficients (axisSuffix p)) j.val :=
      pairVertical_swapAxisWord _ j
    _ = pairHorizontal (axisWordCoefficients
        (horizontalCoreCanonicalSuffix (axisHorizontalCore p))) j.val :=
      pairHorizontal_axisSuffix_eq_core p j
    _ = _ := (pairVertical_swapAxisWord _ j).symm

lemma fourthVerticalEven_swap_horizontalSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : HorizontalGoodPath (s + r)) :
    fourthVerticalEven (axisWordCoefficients (swapAxisWord (horizontalAxisSuffix p))) m =
      fourthVerticalEven (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p)))) m := by
  unfold fourthVerticalEven
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_swap_horizontalSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthVerticalOdd_swap_horizontalSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : HorizontalGoodPath (s + r)) :
    fourthVerticalOdd (axisWordCoefficients (swapAxisWord (horizontalAxisSuffix p))) m =
      fourthVerticalOdd (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (oneCoordinateHorizontalCore p)))) m := by
  unfold fourthVerticalOdd
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_swap_horizontalSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthVerticalEven_swap_axisSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : AxisGoodPath (s + r)) :
    fourthVerticalEven (axisWordCoefficients (swapAxisWord (axisSuffix p))) m =
      fourthVerticalEven (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (axisHorizontalCore p)))) m := by
  unfold fourthVerticalEven
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_swap_axisSuffix_eq_core p ⟨j, hjr⟩]

lemma fourthVerticalOdd_swap_axisSuffix_eq_core {s r m : ℕ} (hm : m < r)
    (p : AxisGoodPath (s + r)) :
    fourthVerticalOdd (axisWordCoefficients (swapAxisWord (axisSuffix p))) m =
      fourthVerticalOdd (axisWordCoefficients
        (swapAxisWord (horizontalCoreCanonicalSuffix (axisHorizontalCore p)))) m := by
  unfold fourthVerticalOdd
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_swap_axisSuffix_eq_core p ⟨j, hjr⟩]

noncomputable def rotateAxisGoodSubtypeEquiv {n r : ℕ}
    (EV EH : Finset (AxisWord r))
    (hmem : ∀ w, w ∈ EV ↔ swapAxisWord w ∈ EH)
    (suffix : AxisGoodPath n → AxisWord r)
    (hrotate : ∀ p, suffix (rotateAxisGoodPath p) = swapAxisWord (suffix p)) :
    {p : AxisGoodPath n // suffix p ∈ EV} ≃ {p : AxisGoodPath n // suffix p ∈ EH} where
  toFun p := ⟨rotateAxisGoodPath p.1, by rw [hrotate]; exact (hmem _).mp p.property⟩
  invFun p := ⟨rotateAxisGoodPath p.1, by
    rw [hrotate]
    apply (hmem _).mpr
    rw [swapAxisWord_involutive]
    exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact rotateAxisGoodPath_involutive p.1
  right_inv p := by
    apply Subtype.ext
    exact rotateAxisGoodPath_involutive p.1

/-- Transfer a terminal event which becomes horizontal-core measurable after swapping axes. -/
theorem axisGood_vertical_terminal_event_natCard_density_le
    (s r : ℕ) (hsr : 1 ≤ s + r)
    (E : Finset (AxisWord r))
    (Q : HorizontalCore (s + r) → Prop)
    (haxis : ∀ p : AxisGoodPath (s + r),
      swapAxisWord (axisSuffix p) ∈ E ↔ Q (axisHorizontalCore p))
    (hhorizontal : ∀ p : HorizontalGoodPath (s + r),
      swapAxisWord (horizontalAxisSuffix p) ∈ E ↔ Q (oneCoordinateHorizontalCore p)) :
    (Nat.card {p : AxisGoodPath (s + r) // axisSuffix p ∈ E} : ℝ) /
        Nat.card (AxisGoodPath (s + r)) ≤
      128 * Real.sqrt (((s : ℝ) + r + 1) / (s + 1)) *
          ((E.card : ℝ) / (4 : ℝ) ^ r) +
        16 * ((s : ℝ) + r + 1) * Real.exp (-((s : ℝ) + r) / 8) := by
  let ES := swappedAxisWords E
  have haxis' : ∀ p : AxisGoodPath (s + r),
      axisSuffix p ∈ ES ↔ Q (axisHorizontalCore p) := by
    intro p
    simpa [ES] using haxis p
  have hhorizontal' : ∀ p : HorizontalGoodPath (s + r),
      horizontalAxisSuffix p ∈ ES ↔ Q (oneCoordinateHorizontalCore p) := by
    intro p
    simpa [ES] using hhorizontal p
  have h := axisGood_horizontal_terminal_event_natCard_density_le s r hsr ES Q
    (fun p ↦ axisSuffix p ∈ ES) haxis' hhorizontal'
  rw [show ES.card = E.card from swappedAxisWords_card E] at h
  have hmem : ∀ w, w ∈ E ↔ swapAxisWord w ∈ ES := by
    intro w
    dsimp [ES]
    rw [mem_swappedAxisWords, swapAxisWord_involutive w]
  have he := rotateAxisGoodSubtypeEquiv E ES hmem
    (axisSuffix : AxisGoodPath (s + r) → AxisWord r) axisSuffix_rotate
  rw [Nat.card_congr he]
  exact h

lemma fourthVerticalEven_axisGood_density_le (s r m : ℕ) (hm : m < r) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + r) //
        axisSuffix p ∈ (Finset.univ.filter fun w : AxisWord r ↦
          T ≤ |fourthVerticalEven (axisWordCoefficients w) m|)} : ℝ) /
        Nat.card (AxisGoodPath (s + r)) ≤
      128 * Real.sqrt (((s : ℝ) + r + 1) / (s + 1)) *
          (((Finset.univ.filter fun w : AxisWord r ↦
            T ≤ |fourthVerticalEven (axisWordCoefficients w) m|).card : ℝ) /
              (4 : ℝ) ^ r) +
        16 * ((s : ℝ) + r + 1) * Real.exp (-((s : ℝ) + r) / 8) := by
  let E : Finset (AxisWord r) := Finset.univ.filter fun w ↦
    T ≤ |fourthVerticalEven (axisWordCoefficients w) m|
  let Q : HorizontalCore (s + r) → Prop := fun c ↦
    T ≤ |fourthVerticalEven (axisWordCoefficients
      (swapAxisWord (horizontalCoreCanonicalSuffix c))) m|
  apply axisGood_vertical_terminal_event_natCard_density_le s r (by omega) E Q
  · intro p
    simp only [E, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fourthVerticalEven_swap_axisSuffix_eq_core hm p]
  · intro p
    simp only [E, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fourthVerticalEven_swap_horizontalSuffix_eq_core hm p]

lemma fourthVerticalOdd_axisGood_density_le (s r m : ℕ) (hm : m < r) (T : ℝ) :
    (Nat.card {p : AxisGoodPath (s + r) //
        axisSuffix p ∈ (Finset.univ.filter fun w : AxisWord r ↦
          T ≤ |fourthVerticalOdd (axisWordCoefficients w) m|)} : ℝ) /
        Nat.card (AxisGoodPath (s + r)) ≤
      128 * Real.sqrt (((s : ℝ) + r + 1) / (s + 1)) *
          (((Finset.univ.filter fun w : AxisWord r ↦
            T ≤ |fourthVerticalOdd (axisWordCoefficients w) m|).card : ℝ) /
              (4 : ℝ) ^ r) +
        16 * ((s : ℝ) + r + 1) * Real.exp (-((s : ℝ) + r) / 8) := by
  let E : Finset (AxisWord r) := Finset.univ.filter fun w ↦
    T ≤ |fourthVerticalOdd (axisWordCoefficients w) m|
  let Q : HorizontalCore (s + r) → Prop := fun c ↦
    T ≤ |fourthVerticalOdd (axisWordCoefficients
      (swapAxisWord (horizontalCoreCanonicalSuffix c))) m|
  apply axisGood_vertical_terminal_event_natCard_density_le s r (by omega) E Q
  · intro p
    simp only [E, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fourthVerticalOdd_swap_axisSuffix_eq_core hm p]
  · intro p
    simp only [E, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fourthVerticalOdd_swap_horizontalSuffix_eq_core hm p]

/-! ### Upstream module `Research/LateFourthEdgeBound.lean` -/

section
set_option maxHeartbeats 1000000

section

noncomputable local instance lateFourthEdgeDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma natCard_subtype_eq_filter {α : Type*} [Fintype α] (P : α → Prop) :
    Nat.card {x : α // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, card_subtype_eq_filter]

lemma natCard_subtype_le_add_four {α : Type*} [Fintype α]
    (P A B C D : α → Prop)
    (h : ∀ x, P x → A x ∨ B x ∨ C x ∨ D x) :
    Nat.card {x : α // P x} ≤ Nat.card {x : α // A x} +
      Nat.card {x : α // B x} + Nat.card {x : α // C x} +
        Nat.card {x : α // D x} := by
  simp_rw [natCard_subtype_eq_filter]
  have hsub : Finset.univ.filter P ⊆
      ((Finset.univ.filter A ∪ Finset.univ.filter B) ∪ Finset.univ.filter C) ∪
        Finset.univ.filter D := by
    intro x hx
    have hxP := (Finset.mem_filter.mp hx).2
    rcases h x hxP with hA | hB | hC | hD
    · simp [hA]
    · simp [hB]
    · simp [hC]
    · simp [hD]
  exact (Finset.card_le_card hsub).trans <| by
    calc
      ((((Finset.univ.filter A ∪ Finset.univ.filter B) ∪ Finset.univ.filter C) ∪
          Finset.univ.filter D).card) ≤
          ((Finset.univ.filter A ∪ Finset.univ.filter B) ∪
            Finset.univ.filter C).card + (Finset.univ.filter D).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter A ∪ Finset.univ.filter B).card +
          (Finset.univ.filter C).card + (Finset.univ.filter D).card :=
        Nat.add_le_add_right
          (Finset.card_union_le
            (Finset.univ.filter A ∪ Finset.univ.filter B) (Finset.univ.filter C)) _
      _ ≤ (Finset.univ.filter A).card + (Finset.univ.filter B).card +
          (Finset.univ.filter C).card + (Finset.univ.filter D).card :=
        Nat.add_le_add_right
          (Nat.add_le_add_right
            (Finset.card_union_le (Finset.univ.filter A) (Finset.univ.filter B)) _) _

lemma evenFourthCrossing_axisGood_density_le (s m : ℕ) (hm : 1 ≤ m) :
    (Nat.card {p : AxisGoodPath (s + (m + 1)) //
        fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m) *
          fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) ≤ 0} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (fourthSignedStripProbability (2 * m)
            (3 * fourthLateCutoff (2 * m - 2)) +
          12 / (2 * m + 1 : ℝ) ^ 4) +
      64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
  let T : ℝ := fourthLateCutoff (2 * m - 2)
  let Cross : AxisGoodPath (s + (m + 1)) → Prop := fun p ↦
    fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m) *
      fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) ≤ 0
  let A : AxisGoodPath (s + (m + 1)) → Prop := fun p ↦
    axisSuffix p ∈ fourthEvenHorizontalSmallWords m T
  let B : AxisGoodPath (s + (m + 1)) → Prop := fun p ↦
    axisSuffix p ∈ fourthEvenHorizontalJumpWords m T
  let C : AxisGoodPath (s + (m + 1)) → Prop := fun p ↦
    axisSuffix p ∈ fourthEvenPerturbationWords m T
  let D : AxisGoodPath (s + (m + 1)) → Prop := fun p ↦
    axisSuffix p ∈ fourthOddPerturbationWords m T
  have hsplit : ∀ p, Cross p → A p ∨ B p ∨ C p ∨ D p := by
    intro p hp
    have hs := fourth_even_crossing_threshold_split
      (axisWordCoefficients (axisSuffix p)) m (T := T) (by positivity) hp
    simpa [A, B, C, D, fourthEvenHorizontalSmallWords,
      fourthEvenHorizontalJumpWords, fourthEvenPerturbationWords,
      fourthOddPerturbationWords] using hs
  have hcard := natCard_subtype_le_add_four Cross A B C D hsplit
  have hA := fourthEvenHorizontalSmall_axisGood_density_le s m T
  have hB := fourthEvenHorizontalJump_axisGood_density_le s m T
  have hC0 := fourthVerticalEven_axisGood_density_le s (m + 1) m (by omega) T
  have hD0 := fourthVerticalOdd_axisGood_density_le s (m + 1) m (by omega) T
  have hC : (Nat.card {p : AxisGoodPath (s + (m + 1)) // C p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (((fourthEvenPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
      16 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
    simpa [C, fourthEvenPerturbationWords] using hC0
  have hD : (Nat.card {p : AxisGoodPath (s + (m + 1)) // D p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (((fourthOddPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
      16 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
    simpa [D, fourthOddPerturbationWords] using hD0
  have hAid := fourthEvenHorizontalSmall_late_density_le m hm
  have hBid := fourthEvenHorizontalJump_late_density_le m hm
  have hCid := fourthEvenPerturbation_late_density_le m hm
  have hDid :
      ((fourthOddPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1) ≤
        2 / (2 * m + 1 : ℝ) ^ 4 := by
    have hthird := fourthOddPerturbation_evenCutoff_third_density_le m hm
    have hsub : fourthOddPerturbationWords m T ⊆
        fourthOddPerturbationWords m (T / 3) := by
      intro w hw
      simp only [fourthOddPerturbationWords, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw ⊢
      have hT : 0 ≤ T := by positivity
      linarith
    have hc : ((fourthOddPerturbationWords m T).card : ℝ) ≤
        (fourthOddPerturbationWords m (T / 3)).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans (by
      simpa [T] using hthird)
  have hden : (0 : ℝ) < Nat.card (AxisGoodPath (s + (m + 1))) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_axisGoodPath_pos (s + (m + 1))
  have hcross : (Nat.card {p : AxisGoodPath (s + (m + 1)) // Cross p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 1))) ≤
      (Nat.card {p : AxisGoodPath (s + (m + 1)) // A p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 1))) +
      (Nat.card {p : AxisGoodPath (s + (m + 1)) // B p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 1))) +
      (Nat.card {p : AxisGoodPath (s + (m + 1)) // C p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 1))) +
      (Nat.card {p : AxisGoodPath (s + (m + 1)) // D p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 1))) := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hden.le
  dsimp [T] at hDid
  have hbase :
      (((fourthEvenHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
      (((fourthEvenHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
      (((fourthEvenPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) +
      (((fourthOddPerturbationWords m T).card : ℝ) / (4 : ℝ) ^ (m + 1)) ≤
        fourthSignedStripProbability (2 * m) (3 * fourthLateCutoff (2 * m - 2)) +
          12 / (2 * m + 1 : ℝ) ^ 4 := by
    dsimp [T]
    calc
      _ ≤ (fourthSignedStripProbability (2 * m)
              (3 * fourthLateCutoff (2 * m - 2)) +
            2 / (2 * m + 1 : ℝ) ^ 4) +
          6 / (2 * m + 1 : ℝ) ^ 4 +
          2 / (2 * m + 1 : ℝ) ^ 4 +
          2 / (2 * m + 1 : ℝ) ^ 4 :=
        add_le_add (add_le_add (add_le_add hAid hBid) hCid) hDid
      _ = _ := by ring
  exact hcross.trans (by
    have hsqrt : 0 ≤ 128 * Real.sqrt
        (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left hbase hsqrt
    linarith)

lemma oddFourthCrossing_axisGood_density_le (s m : ℕ) (hm : 1 ≤ m) :
    (Nat.card {p : AxisGoodPath (s + (m + 2)) //
        fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) *
          fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 2) ≤ 0} : ℝ) /
        Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (fourthSignedStripProbability (2 * m + 1)
            (3 * fourthLateCutoff (2 * m - 1)) +
          12 / (2 * m + 2 : ℝ) ^ 4) +
      64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
  let T : ℝ := fourthLateCutoff (2 * m - 1)
  let Cross : AxisGoodPath (s + (m + 2)) → Prop := fun p ↦
    fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) *
      fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 2) ≤ 0
  let A : AxisGoodPath (s + (m + 2)) → Prop := fun p ↦
    axisSuffix p ∈ fourthOddHorizontalSmallWords m T
  let B : AxisGoodPath (s + (m + 2)) → Prop := fun p ↦
    axisSuffix p ∈ fourthOddHorizontalJumpWords m T
  let C : AxisGoodPath (s + (m + 2)) → Prop := fun p ↦
    axisSuffix p ∈ fourthOddPerturbationExtendedWords m T
  let D : AxisGoodPath (s + (m + 2)) → Prop := fun p ↦
    axisSuffix p ∈ fourthEvenPerturbationWords (m + 1) T
  have hsplit : ∀ p, Cross p → A p ∨ B p ∨ C p ∨ D p := by
    intro p hp
    have hs := fourth_odd_crossing_threshold_split
      (axisWordCoefficients (axisSuffix p)) m (T := T) (by positivity) hp
    simpa [A, B, C, D, fourthOddHorizontalSmallWords,
      fourthOddHorizontalJumpWords, fourthOddPerturbationExtendedWords,
      fourthEvenPerturbationWords] using hs
  have hcard := natCard_subtype_le_add_four Cross A B C D hsplit
  have hA := fourthOddHorizontalSmall_axisGood_density_le s m T
  have hB := fourthOddHorizontalJump_axisGood_density_le s m T
  have hC0 := fourthVerticalOdd_axisGood_density_le s (m + 2) m (by omega) T
  have hD0 := fourthVerticalEven_axisGood_density_le s (m + 2) (m + 1) (by omega) T
  have hC : (Nat.card {p : AxisGoodPath (s + (m + 2)) // C p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (((fourthOddPerturbationExtendedWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
      16 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
    simpa [C, fourthOddPerturbationExtendedWords] using hC0
  have hD : (Nat.card {p : AxisGoodPath (s + (m + 2)) // D p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (((fourthEvenPerturbationWords (m + 1) T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
      16 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
    simpa [D, fourthEvenPerturbationWords] using hD0
  have hAid := fourthOddHorizontalSmall_late_density_le m hm
  have hBid := fourthOddHorizontalJump_late_density_le m hm
  have hCid :
      ((fourthOddPerturbationExtendedWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
        2 / (2 * m + 2 : ℝ) ^ 4 := by
    rw [fourthOddPerturbationExtendedWords_density_eq]
    simpa [T] using fourthOddPerturbation_late_density_le m hm
  have hDid :
      ((fourthEvenPerturbationWords (m + 1) T).card : ℝ) / (4 : ℝ) ^ (m + 2) ≤
        2 / (2 * m + 2 : ℝ) ^ 4 := by
    have hthird := fourthEvenPerturbation_oddCutoff_third_density_le m hm
    have hsub : fourthEvenPerturbationWords (m + 1) T ⊆
        fourthEvenPerturbationWords (m + 1) (T / 3) := by
      intro w hw
      simp only [fourthEvenPerturbationWords, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw ⊢
      have hT : 0 ≤ T := by positivity
      linarith
    have hc : ((fourthEvenPerturbationWords (m + 1) T).card : ℝ) ≤
        (fourthEvenPerturbationWords (m + 1) (T / 3)).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans (by
      simpa [T] using hthird)
  have hden : (0 : ℝ) < Nat.card (AxisGoodPath (s + (m + 2))) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_axisGoodPath_pos (s + (m + 2))
  have hcross : (Nat.card {p : AxisGoodPath (s + (m + 2)) // Cross p} : ℝ) /
      Nat.card (AxisGoodPath (s + (m + 2))) ≤
      (Nat.card {p : AxisGoodPath (s + (m + 2)) // A p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 2))) +
      (Nat.card {p : AxisGoodPath (s + (m + 2)) // B p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 2))) +
      (Nat.card {p : AxisGoodPath (s + (m + 2)) // C p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 2))) +
      (Nat.card {p : AxisGoodPath (s + (m + 2)) // D p} : ℝ) /
          Nat.card (AxisGoodPath (s + (m + 2))) := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hden.le
  dsimp [T] at hCid hDid
  have hbase :
      (((fourthOddHorizontalSmallWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
      (((fourthOddHorizontalJumpWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
      (((fourthOddPerturbationExtendedWords m T).card : ℝ) / (4 : ℝ) ^ (m + 2)) +
      (((fourthEvenPerturbationWords (m + 1) T).card : ℝ) / (4 : ℝ) ^ (m + 2)) ≤
        fourthSignedStripProbability (2 * m + 1) (3 * fourthLateCutoff (2 * m - 1)) +
          12 / (2 * m + 2 : ℝ) ^ 4 := by
    dsimp [T]
    calc
      _ ≤ (fourthSignedStripProbability (2 * m + 1)
              (3 * fourthLateCutoff (2 * m - 1)) +
            2 / (2 * m + 2 : ℝ) ^ 4) +
          6 / (2 * m + 2 : ℝ) ^ 4 +
          2 / (2 * m + 2 : ℝ) ^ 4 +
          2 / (2 * m + 2 : ℝ) ^ 4 :=
        add_le_add (add_le_add (add_le_add hAid hBid) hCid) hDid
      _ = _ := by ring
  exact hcross.trans (by
    have hsqrt : 0 ≤ 128 * Real.sqrt
        (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left hbase hsqrt
    linarith)

end

end

/-! ### Upstream module `Research/AxisOddTwistRotation.lean` -/

lemma pairHorizontal_oddTwist (ω : ℕ → Bool) (j : ℕ) :
    pairHorizontal (oddTwist ω) j = -pairVertical ω j := by
  unfold pairHorizontal pairVertical
  rw [sign_oddTwist, sign_oddTwist]
  have he : Even (2 * j) := ⟨j, by omega⟩
  have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
  rw [he.neg_one_pow, ho.neg_one_pow]
  ring

lemma pairVertical_oddTwist (ω : ℕ → Bool) (j : ℕ) :
    pairVertical (oddTwist ω) j = -pairHorizontal ω j := by
  unfold pairHorizontal pairVertical
  rw [sign_oddTwist, sign_oddTwist]
  have he : Even (2 * j) := ⟨j, by omega⟩
  have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
  rw [he.neg_one_pow, ho.neg_one_pow]
  ring

lemma pairHorizontal_oddTwist_axisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairHorizontal (oddTwist (axisWordCoefficients w)) j.val =
      -pairHorizontal (axisWordCoefficients (swapAxisWord w)) j.val := by
  rw [pairHorizontal_oddTwist, pairHorizontal_swapAxisWord]

lemma pairVertical_oddTwist_axisWord {r : ℕ} (w : AxisWord r) (j : Fin r) :
    pairVertical (oddTwist (axisWordCoefficients w)) j.val =
      -pairVertical (axisWordCoefficients (swapAxisWord w)) j.val := by
  rw [pairVertical_oddTwist, pairVertical_swapAxisWord]

lemma fourthHorizontalEven_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthHorizontalEven (oddTwist (axisWordCoefficients w)) m =
      -fourthHorizontalEven (axisWordCoefficients (swapAxisWord w)) m := by
  unfold fourthHorizontalEven
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_oddTwist_axisWord w ⟨j, hjr⟩]
  ring

lemma fourthHorizontalOdd_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthHorizontalOdd (oddTwist (axisWordCoefficients w)) m =
      -fourthHorizontalOdd (axisWordCoefficients (swapAxisWord w)) m := by
  unfold fourthHorizontalOdd
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairHorizontal_oddTwist_axisWord w ⟨j, hjr⟩]
  ring

lemma fourthVerticalEven_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthVerticalEven (oddTwist (axisWordCoefficients w)) m =
      -fourthVerticalEven (axisWordCoefficients (swapAxisWord w)) m := by
  unfold fourthVerticalEven
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_oddTwist_axisWord w ⟨j, hjr⟩]
  ring

lemma fourthVerticalOdd_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthVerticalOdd (oddTwist (axisWordCoefficients w)) m =
      -fourthVerticalOdd (axisWordCoefficients (swapAxisWord w)) m := by
  unfold fourthVerticalOdd
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j < r := (Finset.mem_range.mp hj).trans_le (by omega)
  rw [pairVertical_oddTwist_axisWord w ⟨j, hjr⟩]
  ring

lemma fourthSum_even_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthIntegratedRademacherSum (oddTwist (axisWordCoefficients w)) (2 * m) =
      -fourthIntegratedRademacherSum (axisWordCoefficients (swapAxisWord w)) (2 * m) := by
  rw [fourthSum_even_eq_horizontal_sub_vertical,
    fourthSum_even_eq_horizontal_sub_vertical,
    fourthHorizontalEven_oddTwist_swap hm,
    fourthVerticalEven_oddTwist_swap hm]
  ring

lemma fourthSum_odd_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthIntegratedRademacherSum (oddTwist (axisWordCoefficients w)) (2 * m + 1) =
      -fourthIntegratedRademacherSum (axisWordCoefficients (swapAxisWord w)) (2 * m + 1) := by
  rw [fourthSum_odd_eq_horizontal_sub_vertical,
    fourthSum_odd_eq_horizontal_sub_vertical,
    fourthHorizontalOdd_oddTwist_swap hm,
    fourthVerticalOdd_oddTwist_swap hm]
  ring

lemma fourthIndicator_even_oddTwist_swap {r m : ℕ} (hm : m < r) (w : AxisWord r) :
    fourthIntegratedCrossingIndicator (oddTwist (axisWordCoefficients w)) (2 * m) =
      fourthIntegratedCrossingIndicator (axisWordCoefficients (swapAxisWord w)) (2 * m) := by
  unfold fourthIntegratedCrossingIndicator
  rw [fourthSum_even_oddTwist_swap hm, fourthSum_odd_oddTwist_swap hm]
  ring_nf

lemma fourthIndicator_odd_oddTwist_swap {r m : ℕ} (hm : m + 1 < r) (w : AxisWord r) :
    fourthIntegratedCrossingIndicator (oddTwist (axisWordCoefficients w)) (2 * m + 1) =
      fourthIntegratedCrossingIndicator (axisWordCoefficients (swapAxisWord w)) (2 * m + 1) := by
  unfold fourthIntegratedCrossingIndicator
  rw [fourthSum_odd_oddTwist_swap (by omega),
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    fourthSum_even_oddTwist_swap hm]
  ring_nf

lemma fourthIndicator_axisSuffix_eq {s r k : ℕ} (p : AxisGoodPath (s + r))
    (hk : k + 1 < 2 * r) :
    fourthIntegratedCrossingIndicator (axisWordCoefficients (axisSuffix p)) k =
      fourthIntegratedCrossingIndicator (axisPathCoefficients p) k := by
  have hpref : ∀ i ≤ k + 1,
      axisWordCoefficients (axisSuffix p) i = axisPathCoefficients p i := by
    intro i hi
    exact axisSuffix_coefficients_eq_of_lt p (by omega)
  have h0 := fourthIntegratedRademacherSum_eq_of_prefix (N := k + 1) hpref (by omega : k ≤ k + 1)
  have h1 := fourthIntegratedRademacherSum_eq_of_prefix (N := k + 1) hpref (le_rfl)
  unfold fourthIntegratedCrossingIndicator
  rw [h0, h1]

lemma fourthIndicator_oddTwist_axisSuffix_eq {s r k : ℕ} (p : AxisGoodPath (s + r))
    (hk : k + 1 < 2 * r) :
    fourthIntegratedCrossingIndicator (oddTwist (axisWordCoefficients (axisSuffix p))) k =
      fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) k := by
  have hpref : ∀ i ≤ k + 1,
      oddTwist (axisWordCoefficients (axisSuffix p)) i = oddTwist (axisPathCoefficients p) i := by
    intro i hi
    unfold oddTwist
    rw [axisSuffix_coefficients_eq_of_lt p (by omega)]
  have h0 := fourthIntegratedRademacherSum_eq_of_prefix (N := k + 1) hpref (by omega : k ≤ k + 1)
  have h1 := fourthIntegratedRademacherSum_eq_of_prefix (N := k + 1) hpref (le_rfl)
  unfold fourthIntegratedCrossingIndicator
  rw [h0, h1]

lemma fourthIndicator_even_oddTwist_rotate {s r m : ℕ} (hm : m < r)
    (p : AxisGoodPath (s + r)) :
    fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) (2 * m) =
      fourthIntegratedCrossingIndicator (axisPathCoefficients (rotateAxisGoodPath p)) (2 * m) := by
  rw [← fourthIndicator_oddTwist_axisSuffix_eq p (by omega),
    fourthIndicator_even_oddTwist_swap hm,
    ← axisSuffix_rotate,
    fourthIndicator_axisSuffix_eq (rotateAxisGoodPath p) (by omega)]

lemma fourthIndicator_odd_oddTwist_rotate {s r m : ℕ} (hm : m + 1 < r)
    (p : AxisGoodPath (s + r)) :
    fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) (2 * m + 1) =
      fourthIntegratedCrossingIndicator (axisPathCoefficients (rotateAxisGoodPath p)) (2 * m + 1) := by
  rw [← fourthIndicator_oddTwist_axisSuffix_eq p (by omega),
    fourthIndicator_odd_oddTwist_swap hm,
    ← axisSuffix_rotate,
    fourthIndicator_axisSuffix_eq (rotateAxisGoodPath p) (by omega)]

/-! ### Upstream module `Research/LateFourthSummation.lean` -/

section

noncomputable local instance lateFourthSummationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma sum_fourthCrossingIndicator_eq_natCard {α : Type*} [Fintype α]
    (ω : α → ℕ → Bool) (k : ℕ) :
    (∑ x : α, fourthIntegratedCrossingIndicator (ω x) k) =
      Nat.card {x : α //
        fourthIntegratedRademacherSum (ω x) k *
          fourthIntegratedRademacherSum (ω x) (k + 1) ≤ 0} := by
  rw [Nat.card_eq_fintype_card, card_subtype_eq_filter, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x hx
  unfold fourthIntegratedCrossingIndicator
  split_ifs <;> rfl

lemma evenFourthIndicator_axisGood_mean_le (s m : ℕ) (hm : 1 ≤ m) :
    (∑ p : AxisGoodPath (s + (m + 1)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m) : ℝ)) /
        Nat.card (AxisGoodPath (s + (m + 1))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (fourthSignedStripProbability (2 * m)
            (3 * fourthLateCutoff (2 * m - 2)) +
          12 / (2 * m + 1 : ℝ) ^ 4) +
      64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
  have h := evenFourthCrossing_axisGood_density_le s m hm
  have hsum : (∑ p : AxisGoodPath (s + (m + 1)),
      fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m)) =
      Nat.card {p : AxisGoodPath (s + (m + 1)) //
        fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m) *
          fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) ≤ 0} := by
    calc
      _ = ∑ p : AxisGoodPath (s + (m + 1)),
          fourthIntegratedCrossingIndicator (axisWordCoefficients (axisSuffix p)) (2 * m) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (fourthIndicator_axisSuffix_eq p (by omega)).symm
      _ = _ := sum_fourthCrossingIndicator_eq_natCard
        (fun p : AxisGoodPath (s + (m + 1)) ↦ axisWordCoefficients (axisSuffix p)) (2 * m)
  rw [← hsum] at h
  exact_mod_cast h

lemma oddFourthIndicator_axisGood_mean_le (s m : ℕ) (hm : 1 ≤ m) :
    (∑ p : AxisGoodPath (s + (m + 2)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1) : ℝ)) /
        Nat.card (AxisGoodPath (s + (m + 2))) ≤
      128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
        (fourthSignedStripProbability (2 * m + 1)
            (3 * fourthLateCutoff (2 * m - 1)) +
          12 / (2 * m + 2 : ℝ) ^ 4) +
      64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
  have h := oddFourthCrossing_axisGood_density_le s m hm
  have hsum : (∑ p : AxisGoodPath (s + (m + 2)),
      fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1)) =
      Nat.card {p : AxisGoodPath (s + (m + 2)) //
        fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 1) *
          fourthIntegratedRademacherSum (axisWordCoefficients (axisSuffix p)) (2 * m + 2) ≤ 0} := by
    calc
      _ = ∑ p : AxisGoodPath (s + (m + 2)),
          fourthIntegratedCrossingIndicator (axisWordCoefficients (axisSuffix p)) (2 * m + 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (fourthIndicator_axisSuffix_eq p (by omega)).symm
      _ = _ := sum_fourthCrossingIndicator_eq_natCard
        (fun p : AxisGoodPath (s + (m + 2)) ↦ axisWordCoefficients (axisSuffix p)) (2 * m + 1)
  rw [← hsum] at h
  exact_mod_cast h

lemma one_div_sqrt_succ_le_two_mul_sqrt_sub (j : ℕ) :
    (1 : ℝ) / Real.sqrt (j + 1 : ℝ) ≤
      2 * (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) := by
  let a := Real.sqrt (j + 1 : ℝ)
  let b := Real.sqrt (j : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by exact Real.sqrt_nonneg _
  have hba : b ≤ a := by
    dsimp [a, b]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hab : 0 < a + b := by positivity
  have hsqa : a ^ 2 = (j + 1 : ℝ) := by
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
  have hsqb : b ^ 2 = (j : ℝ) := by
    dsimp [b]
    rw [Real.sq_sqrt (by positivity)]
  have hid : a - b = 1 / (a + b) := by
    apply (eq_div_iff hab.ne').2
    nlinarith
  have hsum : a + b ≤ 2 * a := by linarith
  have hinv : 1 / a ≤ 2 / (a + b) := by
    apply (div_le_div_iff₀ ha hab).2
    linarith
  change 1 / a ≤ 2 * (a - b)
  rw [hid]
  simpa [div_eq_mul_inv] using hinv

lemma sum_range_one_div_sqrt_succ_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 : ℝ) / Real.sqrt (j + 1 : ℝ)) ≤
      2 * Real.sqrt (N : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        2 * (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact one_div_sqrt_succ_le_two_mul_sqrt_sub j
    _ = 2 * Real.sqrt (N : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring

end

/-! ### Upstream module `Research/FourthCrossingSharpRate.lean` -/

section
open _root_.Filter
open scoped _root_.Topology

/-- The normalized Gaussian term in the lattice crossing estimate is eventually below `0.1915`.
This retains the same finite covariance bound as F-089 but uses convergence of the exponential
correction to one and the certified decimal lower bound on `π`. -/
lemma eventually_fourthGaussianLeading_normalized_sharp :
    ∀ᶠ N : ℕ in atTop,
      (N + 3 : ℝ) *
        (Real.exp (fourthIncrementGaussianRate (N + 2)) *
          (Real.sqrt (fourthDet (N + 2)) /
            (Real.pi * fourthVarianceA (N + 2)))) ≤ (383 : ℝ) / 2000 := by
  have hexp_tendsto : Tendsto
      (fun N : ℕ ↦ Real.exp (fourthIncrementGaussianRate (N + 2)))
      atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘
      (fun N : ℕ ↦ fourthIncrementGaussianRate (N + 2))) atTop (𝓝 1)
    exact Real.tendsto_exp_nhds_zero_nhds_one.comp
      tendsto_fourthIncrementGaussianRate_zero
  have hexp : ∀ᶠ N : ℕ in atTop,
      Real.exp (fourthIncrementGaussianRate (N + 2)) < (1001 : ℝ) / 1000 :=
    hexp_tendsto.eventually_lt_const (by norm_num)
  filter_upwards [hexp, eventually_ge_atTop (102 : ℕ)] with N hexpN hN
  have hratio0 := fourth_sqrtDet_div_varianceA_le (N + 2) (by omega)
  have hratio : Real.sqrt (fourthDet (N + 2)) / fourthVarianceA (N + 2) ≤
      (3 : ℝ) / (5 * (N + 3 : ℝ)) := by
    convert hratio0 using 1 <;> push_cast <;> ring
  have hx : 0 < (N + 3 : ℝ) := by positivity
  have hkernel : (N + 3 : ℝ) *
      (Real.sqrt (fourthDet (N + 2)) /
        (Real.pi * fourthVarianceA (N + 2))) ≤
      (3 : ℝ) / (5 * Real.pi) := by
    calc
      (N + 3 : ℝ) * (Real.sqrt (fourthDet (N + 2)) /
          (Real.pi * fourthVarianceA (N + 2))) =
        ((N + 3 : ℝ) / Real.pi) *
          (Real.sqrt (fourthDet (N + 2)) / fourthVarianceA (N + 2)) := by
            field_simp
      _ ≤ ((N + 3 : ℝ) / Real.pi) * (3 / (5 * (N + 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (3 : ℝ) / (5 * Real.pi) := by field_simp
  have hkernel_nonneg : 0 ≤ (N + 3 : ℝ) *
      (Real.sqrt (fourthDet (N + 2)) /
        (Real.pi * fourthVarianceA (N + 2))) := by
    have hA : 0 < fourthVarianceA (N + 2) := fourthVarianceA_pos' _
    positivity
  have hnumeric : (1001 : ℝ) / 1000 * (3 / (5 * Real.pi)) ≤ 383 / 2000 := by
    rw [show (1001 : ℝ) / 1000 * (3 / (5 * Real.pi)) =
        ((3003 : ℝ) / 1000) / (5 * Real.pi) by ring]
    apply (div_le_iff₀ (show (0 : ℝ) < 5 * Real.pi by positivity)).2
    have hpi := Real.pi_gt_d2
    norm_num at hpi ⊢
    nlinarith
  calc
    (N + 3 : ℝ) *
        (Real.exp (fourthIncrementGaussianRate (N + 2)) *
          (Real.sqrt (fourthDet (N + 2)) /
            (Real.pi * fourthVarianceA (N + 2)))) =
      Real.exp (fourthIncrementGaussianRate (N + 2)) *
        ((N + 3 : ℝ) * (Real.sqrt (fourthDet (N + 2)) /
          (Real.pi * fourthVarianceA (N + 2)))) := by ring
    _ ≤ (1001 / 1000 : ℝ) *
        ((N + 3 : ℝ) * (Real.sqrt (fourthDet (N + 2)) /
          (Real.pi * fourthVarianceA (N + 2)))) :=
      mul_le_mul_of_nonneg_right hexpN.le hkernel_nonneg
    _ ≤ (1001 / 1000 : ℝ) * (3 / (5 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hkernel (by norm_num)
    _ ≤ (383 : ℝ) / 2000 := hnumeric

/-- Sharpened iid fourth-crossing estimate: the normalized one-sided crossing probability is
ultimately at most `0.192`, close to its Gaussian limit `≈0.188315`. -/
lemma eventually_fourthSignedCrossing_rate_sharp :
    ∀ᶠ N : ℕ in atTop,
      fourthSignedCrossingProbability (N + 2) ≤
        (24 : ℝ) / (125 * (N + 3 : ℝ)) := by
  have hrem : ∀ᶠ N : ℕ in atTop,
      (N + 3 : ℝ) *
        (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
          (Real.pi * Real.sqrt (fourthDet (N + 2))) +
        (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
          fourthFullAtomError N) +
        2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
          (2 * fourthIncrementVarianceB (N + 2)))) < (1 : ℝ) / 2000 :=
    tendsto_fourthNormalizedRemainder_zero.eventually_lt_const (by norm_num)
  filter_upwards [eventually_fourthGaussianLeading_normalized_sharp, hrem,
    eventually_ge_atTop (21 : ℕ)] with N hlead hremN hN
  have hmaster := fourthSignedCrossingProbability_le_explicit N
    (fourthCrossingCutoff N) hN
  have hx : 0 < (N + 3 : ℝ) := by positivity
  have hnorm : (N + 3 : ℝ) * fourthSignedCrossingProbability (N + 2) ≤
      (24 : ℝ) / 125 := by
    calc
      (N + 3 : ℝ) * fourthSignedCrossingProbability (N + 2) ≤
        (N + 3 : ℝ) *
          (Real.exp (fourthIncrementGaussianRate (N + 2)) *
              (Real.sqrt (fourthDet (N + 2)) /
                (Real.pi * fourthVarianceA (N + 2))) +
            (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
              (Real.pi * Real.sqrt (fourthDet (N + 2))) +
            (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
              fourthFullAtomError N) +
            2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
              (2 * fourthIncrementVarianceB (N + 2))))) := by
        gcongr
        linarith
      _ = (N + 3 : ℝ) *
          (Real.exp (fourthIncrementGaussianRate (N + 2)) *
            (Real.sqrt (fourthDet (N + 2)) /
              (Real.pi * fourthVarianceA (N + 2)))) +
          (N + 3 : ℝ) *
            (8 * (fourthIncrementL1 (N + 2) + 1 : ℝ) /
              (Real.pi * Real.sqrt (fourthDet (N + 2))) +
            (((2 * fourthCrossingCutoff N + 1 : ℕ) : ℝ) ^ 2 *
              fourthFullAtomError N) +
            2 * Real.exp (-((fourthCrossingCutoff N : ℝ) ^ 2) /
              (2 * fourthIncrementVarianceB (N + 2)))) := by ring
      _ ≤ (24 : ℝ) / 125 := by nlinarith
  apply (le_div_iff₀ (mul_pos (by norm_num) hx)).2
  nlinarith

end

/-! ### Upstream module `Research/FourthCrossingSharpIid.lean` -/

section
open _root_.Filter
/-- Sharp shortest-word target supplied by the quantitative local limit theorem. -/
def IidFourthSharpOneSidedRate : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (∑ x : Fin (2 * fourthEdgePairLength k) → Bool,
        (fourthIntegratedCrossingIndicator
          (extendBits (fourthEdgePairLength k) x) k : ℝ)) /
        (2 : ℝ) ^ (2 * fourthEdgePairLength k) ≤
      (24 : ℝ) / (125 * (k + 1 : ℝ))

/-- Uniform two-sided version on every finite word containing the edge. -/
def IidFourthSharpPointwiseRate : Prop :=
  ∃ K : ℕ, ∀ (r k : ℕ), K ≤ k → k < 2 * r - 1 →
    (∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) /
        (4 : ℝ) ^ r ≤ (48 : ℝ) / (125 * (k + 1 : ℝ))

lemma iidFourthSharpOneSidedRate_proved : IidFourthSharpOneSidedRate := by
  rcases (eventually_atTop.1 eventually_fourthSignedCrossing_rate_sharp) with ⟨N₀, hN₀⟩
  refine ⟨N₀ + 2, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hNk : N₀ ≤ k - 2 := by omega
  rw [fourthMinimalProbability_eq_signed]
  have h := hN₀ (k - 2) hNk
  have heq : k - 2 + 2 = k := by omega
  have heq' : (((k - 2 : ℕ) : ℝ) + 3) = ((k : ℝ) + 1) := by
    exact_mod_cast (show k - 2 + 3 = k + 1 by omega)
  rw [heq, heq'] at h
  exact h

lemma iidFourthSharpPointwise_of_oneSided
    (h : IidFourthSharpOneSidedRate) : IidFourthSharpPointwiseRate := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun r k hk hkr ↦ ?_⟩
  have hcontain : k + 2 ≤ 2 * r := by omega
  have hmin := fourthEdgePairLength_minimal hcontain
  obtain ⟨s, hrs⟩ := Nat.exists_eq_add_of_le hmin
  subst r
  rw [iidFourthIndicator_probability_length_independent
    (fourthEdgePairLength k) s k (fourthEdgePairLength_contains k)]
  rw [sum_twoSidedFourthIndicator_eq_two_mul _ _ (fourthEdgePairLength_contains k)]
  rw [show (4 : ℝ) ^ fourthEdgePairLength k =
      (2 : ℝ) ^ (2 * fourthEdgePairLength k) by rw [pow_mul]; norm_num]
  calc
    (2 * ∑ x : Fin (2 * fourthEdgePairLength k) → Bool,
      (fourthIntegratedCrossingIndicator
        (extendBits (fourthEdgePairLength k) x) k : ℝ)) /
        (2 : ℝ) ^ (2 * fourthEdgePairLength k) =
      2 * ((∑ x : Fin (2 * fourthEdgePairLength k) → Bool,
        (fourthIntegratedCrossingIndicator
          (extendBits (fourthEdgePairLength k) x) k : ℝ)) /
        (2 : ℝ) ^ (2 * fourthEdgePairLength k)) := by ring
    _ ≤ 2 * ((24 : ℝ) / (125 * (k + 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hK k hk) (by norm_num)
    _ = (48 : ℝ) / (125 * (k + 1 : ℝ)) := by
      have hkpos : (0 : ℝ) < k + 1 := by positivity
      field_simp
      norm_num

lemma iidFourthSharpPointwiseRate_proved : IidFourthSharpPointwiseRate :=
  iidFourthSharpPointwise_of_oneSided iidFourthSharpOneSidedRate_proved

/-- The sharp pointwise rate gives an eventual iid early mean at most `0.385 log n`.
The gap `0.385-0.384=0.001` absorbs all finitely many initial edges. -/
lemma iidFourthSharpBound_of_pointwise (hpoint : IidFourthSharpPointwiseRate) :
    ∀ᶠ n : ℕ in atTop,
      (∑ w : AxisWord (earlyPairBlock n),
          (terminalTwoSidedFourthCount (earlyFourthCutoff n) w : ℝ)) /
          (4 : ℝ) ^ earlyPairBlock n ≤
        (77 : ℝ) / 200 * Real.log (recordDegree n : ℝ) := by
  obtain ⟨K0, hK0⟩ := hpoint
  have hlog : ∀ᶠ n : ℕ in atTop,
      (2000 * K0 + 384 : ℝ) ≤ Real.log (recordDegree n : ℝ) := by
    have hdeg : Tendsto (fun n : ℕ ↦ (recordDegree n : ℝ)) atTop atTop := by
      apply Filter.tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hndeg : n ≤ recordDegree n := by
        unfold recordDegree
        omega
      exact_mod_cast hndeg
    exact (Real.tendsto_log_atTop.comp hdeg).eventually
      (eventually_ge_atTop (2000 * K0 + 384 : ℝ))
  filter_upwards [hlog, eventually_ge_atTop (100 * (K0 + 2) : ℕ)] with n hlogn hn
  let r := earlyPairBlock n
  let M := earlyFourthCutoff n
  have hK0M : K0 ≤ M := by
    dsimp [M, r, earlyFourthCutoff, earlyPairBlock]
    have hdiv : K0 + 2 ≤ n / 100 :=
      (Nat.le_div_iff_mul_le (by norm_num)).2 (by simpa [Nat.mul_comm] using hn)
    omega
  have hMr : M < 2 * r := earlyFourthCutoff_lt_bits n
  have hMpos : 0 < M := by
    dsimp [M, earlyFourthCutoff, earlyPairBlock]
    have hdiv : K0 + 2 ≤ n / 100 :=
      (Nat.le_div_iff_mul_le (by norm_num)).2 (by simpa [Nat.mul_comm] using hn)
    omega
  have hlate :
      (∑ k ∈ Finset.Ico K0 M,
        ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) /
          (4 : ℝ) ^ r ≤
        (48 : ℝ) / 125 * ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / (k + 1 : ℝ) := by
    rw [Finset.mul_sum]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ r)).2
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : K0 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkM : k < M := (Finset.mem_Ico.mp hk).2
    have hp := hK0 r k hk0 (by omega)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ r)).1 at hp
    calc
      (∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) ≤
          ((48 : ℝ) / (125 * (k + 1 : ℝ))) * (4 : ℝ) ^ r := hp
      _ = ((48 : ℝ) / 125 * ((1 : ℝ) / (k + 1 : ℝ))) * (4 : ℝ) ^ r := by
        have hkpos : (0 : ℝ) < k + 1 := by positivity
        field_simp
  have hIco :
      (∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / (k + 1 : ℝ)) ≤ (harmonic M : ℝ) := by
    rw [← sum_recip_eq_harmonic]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · exact fun _ _ _ ↦ by positivity
  have hharm : (harmonic M : ℝ) ≤ 1 + Real.log M := by
    exact_mod_cast harmonic_le_one_add_log M
  have hMdeg : M ≤ recordDegree n := by
    dsimp [M, earlyFourthCutoff, earlyPairBlock, recordDegree]
    omega
  have hlogmono : Real.log (M : ℝ) ≤ Real.log (recordDegree n : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr (by exact_mod_cast hMpos))
      (Set.mem_Ioi.mpr (by
        have hnpos : 0 < n := by omega
        have hdegpos : 0 < recordDegree n := by
          unfold recordDegree
          omega
        exact_mod_cast hdegpos))
      (by exact_mod_cast hMdeg)
  have hearly := sum_terminalIndicator_early_le r K0
  rw [show (∑ w : AxisWord r, (terminalTwoSidedFourthCount M w : ℝ)) =
      ∑ k ∈ Finset.range M,
        ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ) by
    simp_rw [terminalTwoSidedFourthCount_eq_sum]
    push_cast
    rw [Finset.sum_comm]]
  have hsplit :
      (∑ k ∈ Finset.range M,
        ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) =
      (∑ k ∈ Finset.range K0,
        ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) +
      (∑ k ∈ Finset.Ico K0 M,
        ∑ w : AxisWord r, (terminalTwoSidedFourthIndicator w k : ℝ)) := by
    exact (Finset.sum_range_add_sum_Ico _ hK0M).symm
  rw [hsplit, add_div]
  calc
    _ ≤ (2 * K0 * (4 : ℝ) ^ r) / (4 : ℝ) ^ r +
        (48 / 125 : ℝ) * ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / (k + 1 : ℝ) :=
      add_le_add (div_le_div_of_nonneg_right hearly (by positivity)) hlate
    _ = 2 * K0 + (48 / 125 : ℝ) *
        ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / (k + 1 : ℝ) := by
      field_simp
    _ ≤ 2 * K0 + (48 / 125 : ℝ) * (harmonic M : ℝ) := by gcongr
    _ ≤ 2 * K0 + (48 / 125 : ℝ) * (1 + Real.log M) := by gcongr
    _ ≤ 2 * K0 + (48 / 125 : ℝ) *
        (1 + Real.log (recordDegree n : ℝ)) := by gcongr
    _ ≤ (77 : ℝ) / 200 * Real.log (recordDegree n : ℝ) := by
      push_cast at hlogn
      linarith

lemma iidFourthSharpEarlyMean :
    ∀ᶠ n : ℕ in atTop,
      (∑ w : AxisWord (earlyPairBlock n),
          (terminalTwoSidedFourthCount (earlyFourthCutoff n) w : ℝ)) /
          (4 : ℝ) ^ earlyPairBlock n ≤
        (77 : ℝ) / 200 * Real.log (recordDegree n : ℝ) :=
  iidFourthSharpBound_of_pointwise iidFourthSharpPointwiseRate_proved

end

/-! ### Upstream module `Research/SharpIidAnalyticGate.lean` -/

section
open _root_.Filter
section

noncomputable local instance sharpIidSplitDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 5000000 in
/-- F-092 reduces the remaining cone-conditioned analytic budget to a late mean of `0.23 log n`.
Indeed, the early iid mean costs at most `(50/49)·0.385`, and their sum is below `0.623`. -/
theorem erdos_521_negative_of_sharpIid_and_late
    (hlate : ∀ᶠ n : ℕ in atTop,
      (∑ p : AxisGoodPath n,
          (lateAxisFourthCount (earlyFourthCutoff n) p : ℝ)) ≤
        (23 : ℝ) / 100 * Fintype.card (AxisGoodPath n) *
          Real.log (recordDegree n : ℝ)) :
    ¬ Claim := by
  apply erdos_521_negative_of_highThreshold_firstMoment
  filter_upwards [iidFourthSharpEarlyMean, hlate,
    eventually_ge_atTop (100 : ℕ)] with n hiidn hlaten hn
  let r := earlyPairBlock n
  let s := n - r
  let K := earlyFourthCutoff n
  have hrn : r ≤ n := earlyPairBlock_le n (by omega)
  have hsr : s + r = n := by dsimp [s]; omega
  have hKbits : K < 2 * r := earlyFourthCutoff_lt_bits n
  have hKfull : K ≤ 2 * n - 5 := earlyFourthCutoff_le_full n (by omega)
  have hfactor : ((s + r + 1 : ℝ) / (s + 1 : ℝ)) ≤ (50 : ℝ) / 49 := by
    have hf := early_conditioning_factor_le n hn
    have hnum : (s + r + 1 : ℝ) = n + 1 := by exact_mod_cast congrArg (· + 1) hsr
    have hdeneq : (s + 1 : ℝ) = (n - earlyPairBlock n + 1 : ℕ) := by
      dsimp [s, r]
      push_cast
      rfl
    rw [hnum, hdeneq]
    exact hf
  have hiid_nonneg : 0 ≤
      (∑ w : AxisWord r, (terminalTwoSidedFourthCount K w : ℝ)) / (4 : ℝ) ^ r := by
    positivity
  have hterminal := goodPaths_suffix_mean_le_along s r hsr
    (terminalTwoSidedFourthCount K)
  have hterminal' :
      (∑ p : AxisGoodPath n,
        (terminalTwoSidedFourthCount K (axisSuffixAlong s r hsr p) : ℝ)) /
          Fintype.card (AxisGoodPath n) ≤
        ((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
          ((∑ w : AxisWord r, (terminalTwoSidedFourthCount K w : ℝ)) /
            (4 : ℝ) ^ r) := by
    convert hterminal using 1 <;> ring
  have hearly :
      (∑ p : AxisGoodPath n,
        ((fourthIntegratedCrossingCount (axisPathCoefficients p) K +
          fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) ≤
        (50 : ℝ) / 49 * ((77 : ℝ) / 200 * Real.log (recordDegree n : ℝ)) *
          Fintype.card (AxisGoodPath n) := by
    have hden : (0 : ℝ) < Fintype.card (AxisGoodPath n) := by
      exact_mod_cast card_axisGoodPath_pos n
    have hpoint (p : AxisGoodPath n) :
        ((fourthIntegratedCrossingCount (axisPathCoefficients p) K +
          fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ) =
          terminalTwoSidedFourthCount K (axisSuffixAlong s r hsr p) := by
      exact_mod_cast (terminalTwoSidedFourthCount_axisSuffixAlong hsr p hKbits).symm
    have hnorm :
        (∑ p : AxisGoodPath n,
          ((fourthIntegratedCrossingCount (axisPathCoefficients p) K +
            fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) /
            Fintype.card (AxisGoodPath n) ≤
          (50 : ℝ) / 49 * ((77 : ℝ) / 200 * Real.log (recordDegree n : ℝ)) := by
      calc
        _ = (∑ p : AxisGoodPath n,
            (terminalTwoSidedFourthCount K (axisSuffixAlong s r hsr p) : ℝ)) /
              Fintype.card (AxisGoodPath n) := by
            congr 1
            exact Finset.sum_congr rfl fun p hp ↦ hpoint p
        _ ≤ ((s + r + 1 : ℝ) / (s + 1 : ℝ)) *
            ((∑ w : AxisWord r, (terminalTwoSidedFourthCount K w : ℝ)) /
              (4 : ℝ) ^ r) := hterminal'
        _ ≤ (50 : ℝ) / 49 *
            ((∑ w : AxisWord r, (terminalTwoSidedFourthCount K w : ℝ)) /
              (4 : ℝ) ^ r) := mul_le_mul_of_nonneg_right hfactor hiid_nonneg
        _ ≤ (50 : ℝ) / 49 * ((77 : ℝ) / 200 *
            Real.log (recordDegree n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (by simpa [r, K] using hiidn) (by positivity)
    exact (div_le_iff₀ hden).mp hnorm
  calc
    (∑ p : AxisGoodPath n, (axisFourthCrossingCount p : ℝ)) =
        (∑ p : AxisGoodPath n,
          ((fourthIntegratedCrossingCount (axisPathCoefficients p) K +
            fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) +
        ∑ p : AxisGoodPath n, (lateAxisFourthCount K p : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [axisFourthCrossingCount_eq_early_add_late p hKfull]
      push_cast
      ring
    _ ≤ (50 : ℝ) / 49 * ((77 : ℝ) / 200 * Real.log (recordDegree n : ℝ)) *
          Fintype.card (AxisGoodPath n) +
        (23 : ℝ) / 100 * Fintype.card (AxisGoodPath n) *
          Real.log (recordDegree n : ℝ) := add_le_add hearly (by simpa [K] using hlaten)
    _ ≤ (623 : ℝ) / 1000 * Fintype.card (AxisGoodPath n) *
          Real.log (recordDegree n : ℝ) := by
      have hcard : 0 ≤ (Fintype.card (AxisGoodPath n) : ℝ) := by positivity
      have hrec : 1 < (recordDegree n : ℝ) := by
        exact_mod_cast (by unfold recordDegree; omega : 1 < recordDegree n)
      have hlog : 0 < Real.log (recordDegree n : ℝ) := Real.log_pos hrec
      nlinarith

end

end

/-! ### Upstream module `Research/LateFourthFinal.lean` -/

section
open _root_.Filter
open scoped BigOperators _root_.Topology

set_option maxHeartbeats 2000000

section

noncomputable local instance lateFourthFinalDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

lemma lateSqrtLog_one_le (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (Real.log (2 * n + 1 : ℝ)) := by
  have h := fourthLate_log_one_le (2 * n - 2)
  have heq : 2 * n - 2 + 3 = 2 * n + 1 := by omega
  have heqR : (((2 * n - 2 : ℕ) : ℝ) + 3) = 2 * (n : ℝ) + 1 := by
    exact_mod_cast heq
  apply Real.one_le_sqrt.mpr
  rw [← heqR]
  exact h

lemma lateSqrtLog_mono {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 * n + 1) :
    Real.sqrt (Real.log (d : ℝ)) ≤ Real.sqrt (Real.log (2 * n + 1 : ℝ)) := by
  apply Real.sqrt_le_sqrt
  exact Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (by exact_mod_cast hd))
    (Set.mem_Ioi.mpr (by positivity))
    (by exact_mod_cast hdn)

lemma twelve_div_fourth_le_sqrtLog_div (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    12 / (d : ℝ) ^ 4 ≤ 12 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc
      (d : ℝ) = d * 1 := by ring
      _ ≤ d * d ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hdR) (by positivity)
      _ = d ^ 4 := by ring
  have hfirst : (12 : ℝ) / (d : ℝ) ^ 4 ≤ (12 : ℝ) / (d : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 4)
      (by positivity : (0 : ℝ) < (d : ℝ))).2
    nlinarith
  have hL := lateSqrtLog_one_le n hn
  have hdpos : (0 : ℝ) < d := by positivity
  calc
    _ ≤ (12 : ℝ) / (d : ℝ) := hfirst
    _ ≤ (12 : ℝ) * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ hdpos.le
      nlinarith

lemma evenFourthIndicator_axisGood_simple_le (s m N0 : ℕ) (hm : 1 ≤ m)
    (hN0 : N0 ≤ 2 * m - 2)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ p : AxisGoodPath (s + (m + 1)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m) : ℝ)) /
        Nat.card (AxisGoodPath (s + (m + 1))) ≤
      80000000000 * Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) *
        Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
          (2 * m + 1 : ℝ) +
      64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
  have hedge := evenFourthIndicator_axisGood_mean_le s m hm
  have hs := hstrip (2 * m - 2) hN0
  have hN2 : 2 * m - 2 + 2 = 2 * m := by omega
  have hN3 : 2 * m - 2 + 3 = 2 * m + 1 := by omega
  have hN3R : (((2 * m - 2 : ℕ) : ℝ) + 3) = (2 * m + 1 : ℕ) := by
    exact_mod_cast hN3
  rw [hN2, hN3R] at hs
  let n := s + (m + 1)
  let d := 2 * m + 1
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hdn : d ≤ 2 * n + 1 := by dsimp [d, n]; omega
  have hlog := lateSqrtLog_mono hd hdn
  have hpoly := twelve_div_fourth_le_sqrtLog_div d n hd hn
  have hbase :
      fourthSignedStripProbability (2 * m) (3 * fourthLateCutoff (2 * m - 2)) +
          12 / (2 * m + 1 : ℝ) ^ 4 ≤
        608000012 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
    have hbase' :
        fourthSignedStripProbability (2 * m) (3 * fourthLateCutoff (2 * m - 2)) +
            12 / (d : ℝ) ^ 4 ≤
          608000012 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
      have hdpos : (0 : ℝ) < d := by positivity
      have hlogdiv : 608000000 * Real.sqrt (Real.log (d : ℝ)) / d ≤
        608000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
        apply div_le_div_of_nonneg_right _ hdpos.le
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      calc
        _ ≤ 608000000 * Real.sqrt (Real.log (d : ℝ)) / d +
            12 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := add_le_add hs hpoly
        _ ≤ 608000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d +
            12 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := add_le_add_left hlogdiv _
        _ = _ := by ring
    simpa [d] using hbase'
  have hfac : 0 ≤ Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) /
      (s + 1 : ℝ)) := Real.sqrt_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hbase
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hfac)
  dsimp [n, d] at hscaled ⊢
  have hterm : 0 ≤ Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) *
      Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
        (2 * m + 1 : ℝ) := by positivity
  exact hedge.trans (by
    calc
      _ ≤ 128 * Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (608000012 * Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) /
            (2 * m + 1 : ℝ)) +
        64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by
        convert add_le_add_left hscaled
          (64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
            Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8)) using 1 <;>
          push_cast <;> rfl
      _ = 77824001536 * Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) *
          Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
            (2 * m + 1 : ℝ) +
        64 * ((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / 8) := by ring
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right
          (show (77824001536 : ℝ) ≤ 80000000000 by norm_num) hterm
        have hc' :
            77824001536 * Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) *
                Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
                  (2 * m + 1 : ℝ) ≤
              80000000000 * Real.sqrt (Real.log (2 * (s + (m + 1)) + 1 : ℝ)) *
                Real.sqrt (((s : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
                  (2 * m + 1 : ℝ) := by
          simpa only [div_eq_mul_inv, mul_assoc] using hc
        exact add_le_add_left hc' _)

lemma oddFourthIndicator_axisGood_simple_le (s m N0 : ℕ) (hm : 1 ≤ m)
    (hN0 : N0 ≤ 2 * m - 1)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ p : AxisGoodPath (s + (m + 2)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1) : ℝ)) /
        Nat.card (AxisGoodPath (s + (m + 2))) ≤
      80000000000 * Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) *
        Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
          (2 * m + 2 : ℝ) +
      64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
  have hedge := oddFourthIndicator_axisGood_mean_le s m hm
  have hs := hstrip (2 * m - 1) hN0
  have hN2 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  have hN3 : 2 * m - 1 + 3 = 2 * m + 2 := by omega
  have hN3R : (((2 * m - 1 : ℕ) : ℝ) + 3) = (2 * m + 2 : ℕ) := by
    exact_mod_cast hN3
  rw [hN2, hN3R] at hs
  let n := s + (m + 2)
  let d := 2 * m + 2
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hdn : d ≤ 2 * n + 1 := by dsimp [d, n]; omega
  have hlog := lateSqrtLog_mono hd hdn
  have hpoly := twelve_div_fourth_le_sqrtLog_div d n hd hn
  have hbase :
      fourthSignedStripProbability (2 * m + 1) (3 * fourthLateCutoff (2 * m - 1)) +
          12 / (2 * m + 2 : ℝ) ^ 4 ≤
        608000012 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
    have hbase' :
        fourthSignedStripProbability (2 * m + 1) (3 * fourthLateCutoff (2 * m - 1)) +
            12 / (d : ℝ) ^ 4 ≤
          608000012 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
      have hdpos : (0 : ℝ) < d := by positivity
      have hlogdiv : 608000000 * Real.sqrt (Real.log (d : ℝ)) / d ≤
        608000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := by
        apply div_le_div_of_nonneg_right _ hdpos.le
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      calc
        _ ≤ 608000000 * Real.sqrt (Real.log (d : ℝ)) / d +
            12 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := add_le_add hs hpoly
        _ ≤ 608000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d +
            12 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) / d := add_le_add_left hlogdiv _
        _ = _ := by ring
    simpa [d] using hbase'
  have hfac : 0 ≤ Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) /
      (s + 1 : ℝ)) := Real.sqrt_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hbase
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hfac)
  dsimp [n, d] at hscaled ⊢
  have hterm : 0 ≤ Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) *
      Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
        (2 * m + 2 : ℝ) := by positivity
  exact hedge.trans (by
    calc
      _ ≤ 128 * Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) *
          (608000012 * Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) /
            (2 * m + 2 : ℝ)) +
        64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by
        convert add_le_add_left hscaled
          (64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
            Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8)) using 1 <;>
          push_cast <;> rfl
      _ = 77824001536 * Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) *
          Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
            (2 * m + 2 : ℝ) +
        64 * ((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) *
          Real.exp (-((s : ℝ) + ((m + 2 : ℕ) : ℝ)) / 8) := by ring
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right
          (show (77824001536 : ℝ) ≤ 80000000000 by norm_num) hterm
        have hc' :
            77824001536 * Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) *
                Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
                  (2 * m + 2 : ℝ) ≤
              80000000000 * Real.sqrt (Real.log (2 * (s + (m + 2)) + 1 : ℝ)) *
                Real.sqrt (((s : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) / (s + 1 : ℝ)) /
                  (2 * m + 2 : ℝ) := by
          simpa only [div_eq_mul_inv, mul_assoc] using hc
        exact add_le_add_left hc' _)

noncomputable def evenLateConditioningWeight (n m : ℕ) : ℝ :=
  Real.sqrt ((n + 1 : ℝ) / ((n - m : ℕ) : ℝ)) / (2 * m + 1 : ℝ)

noncomputable def oddLateConditioningWeight (n m : ℕ) : ℝ :=
  Real.sqrt ((n + 1 : ℝ) / ((n - m - 1 : ℕ) : ℝ)) / (2 * m + 2 : ℝ)

lemma earlyPairBlock_fifty_denominator_le (n m : ℕ) (hn : 1 ≤ n)
    (hm : earlyPairBlock n ≤ m) :
    (n : ℝ) / (2 * m + 1 : ℝ) ≤ 50 := by
  have hfloor : n < 100 * earlyPairBlock n := by
    unfold earlyPairBlock
    omega
  have hnat : n ≤ 50 * (2 * m + 1) := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
  exact_mod_cast hnat

lemma evenLateConditioningWeight_le {n m : ℕ} (hn : 1 ≤ n)
    (hm0 : earlyPairBlock n ≤ m) (hmn : m < n) :
    evenLateConditioningWeight n m ≤
      (50 / (n : ℝ)) * Real.sqrt (n + 1 : ℝ) *
        (1 / Real.sqrt ((n - m : ℕ) : ℝ)) := by
  have hratio := earlyPairBlock_fifty_denominator_le n m hn hm0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hinv : (1 : ℝ) / (2 * m + 1 : ℝ) ≤ 50 / n := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1) hnR]
    have hnat : n ≤ 50 * (2 * m + 1) := by
      have hfloor : n < 100 * earlyPairBlock n := by unfold earlyPairBlock; omega
      omega
    norm_num
    exact_mod_cast hnat
  have hnm : 0 ≤ (((n - m : ℕ) : ℝ)) := by positivity
  rw [evenLateConditioningWeight, Real.sqrt_div (by positivity)]
  calc
    _ = ((1 : ℝ) / (2 * m + 1 : ℝ)) *
        (Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n - m : ℕ) : ℝ)) := by ring
    _ ≤ (50 / (n : ℝ)) *
        (Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n - m : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_right hinv
      positivity
    _ = _ := by ring

lemma oddLateConditioningWeight_le {n m : ℕ} (hn : 1 ≤ n)
    (hm0 : earlyPairBlock n - 1 ≤ m) (hmn : m + 1 < n) :
    oddLateConditioningWeight n m ≤
      (50 / (n : ℝ)) * Real.sqrt (n + 1 : ℝ) *
        (1 / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by
  have hm0' : earlyPairBlock n ≤ m + 1 := by omega
  have hratio := earlyPairBlock_fifty_denominator_le n (m + 1) hn hm0'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (2 * m + 2 : ℕ) := by positivity
  have hnat : n ≤ 50 * (2 * m + 2) := by
    have hfloor : n < 100 * earlyPairBlock n := by unfold earlyPairBlock; omega
    omega
  have hinv : (1 : ℝ) / (2 * m + 2 : ℝ) ≤ 50 / n := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 2) hnR]
    norm_num
    exact_mod_cast hnat
  rw [oddLateConditioningWeight, Real.sqrt_div (by positivity)]
  calc
    _ = ((1 : ℝ) / (2 * m + 2 : ℝ)) *
        (Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by ring
    _ ≤ (50 / (n : ℝ)) *
        (Real.sqrt (n + 1 : ℝ) / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_right hinv
      positivity
    _ = _ := by ring

lemma sum_even_inverse_sqrt_reflect (n : ℕ) :
    (∑ m ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((n - m : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range n, (1 : ℝ) / Real.sqrt (j + 1 : ℝ) := by
  have h := Finset.sum_range_reflect
    (fun j ↦ (1 : ℝ) / Real.sqrt (j + 1 : ℝ)) n
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  congr 3
  exact_mod_cast (by omega : n - j = (n - 1 - j) + 1)

lemma sum_odd_inverse_sqrt_reflect (n : ℕ) :
    (∑ m ∈ Finset.range (n - 1),
      (1 : ℝ) / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / Real.sqrt (j + 1 : ℝ) := by
  have h := Finset.sum_range_reflect
    (fun j ↦ (1 : ℝ) / Real.sqrt (j + 1 : ℝ)) (n - 1)
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  congr 3
  exact_mod_cast (by omega : n - j - 1 = (n - 1 - 1 - j) + 1)

lemma evenFourthIndicator_fixedLength_simple_le (n m N0 : ℕ)
    (hm : 1 ≤ m) (hr : m + 1 ≤ n) (hN0 : N0 ≤ 2 * m - 2)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ p : AxisGoodPath n,
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m) : ℝ)) /
        Nat.card (AxisGoodPath n) ≤
      80000000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) *
        evenLateConditioningWeight n m +
      64 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  let s := n - (m + 1)
  have hsr : s + (m + 1) = n := by dsimp [s]; omega
  have hsden : s + 1 = n - m := by dsimp [s]; omega
  have h := evenFourthIndicator_axisGood_simple_le s m N0 hm hN0 hstrip
  rw [hsr] at h
  have hsrR : (s : ℝ) + ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsr
  have hsdenR : (s : ℝ) + 1 = ((n - m : ℕ) : ℝ) := by exact_mod_cast hsden
  push_cast at hsrR
  rw [hsrR, hsdenR] at h
  simpa [evenLateConditioningWeight, hsrR, hsdenR, div_eq_mul_inv, mul_assoc] using h

lemma oddFourthIndicator_fixedLength_simple_le (n m N0 : ℕ)
    (hm : 1 ≤ m) (hr : m + 2 ≤ n) (hN0 : N0 ≤ 2 * m - 1)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ p : AxisGoodPath n,
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1) : ℝ)) /
        Nat.card (AxisGoodPath n) ≤
      80000000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) *
        oddLateConditioningWeight n m +
      64 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  let s := n - (m + 2)
  have hsr : s + (m + 2) = n := by dsimp [s]; omega
  have hsden : s + 1 = n - m - 1 := by dsimp [s]; omega
  have h := oddFourthIndicator_axisGood_simple_le s m N0 hm hN0 hstrip
  rw [hsr] at h
  have hsrR : (s : ℝ) + ((m + 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsr
  have hsdenR : (s : ℝ) + 1 = ((n - m - 1 : ℕ) : ℝ) := by exact_mod_cast hsden
  push_cast at hsrR
  rw [hsrR, hsdenR] at h
  simpa [oddLateConditioningWeight, hsrR, hsdenR, div_eq_mul_inv, mul_assoc] using h

lemma sum_Ico_odd_bounds_split {R S : ℕ} (hRS : R ≤ S) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico (2 * R + 1) (2 * S + 1), f k) =
      (∑ m ∈ Finset.Ico (R + 1) (S + 1), f (2 * m)) +
        ∑ m ∈ Finset.Ico R S, f (2 * m + 1) := by
  rw [Finset.sum_Ico_eq_sub f (by omega),
    sum_range_two_mul_add_one f S, sum_range_two_mul_add_one f R]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_Ico_eq_sub (fun m ↦ f (2 * m)) (by omega : R + 1 ≤ S + 1),
    Finset.sum_Ico_eq_sub (fun m ↦ f (2 * m + 1)) hRS]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  ring

lemma lateConditioningWeight_sum_le (n : ℕ) (hn : 100 ≤ n) :
    (∑ m ∈ Finset.Ico (earlyPairBlock n) (n - 2),
        evenLateConditioningWeight n m) +
      (∑ m ∈ Finset.Ico (earlyPairBlock n - 1) (n - 3),
        oddLateConditioningWeight n m) ≤ 400 := by
  let C : ℝ := (50 / (n : ℝ)) * Real.sqrt (n + 1 : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heven : (∑ m ∈ Finset.Ico (earlyPairBlock n) (n - 2),
      evenLateConditioningWeight n m) ≤
      C * ∑ m ∈ Finset.range n,
        (1 / Real.sqrt ((n - m : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ m ∈ Finset.Ico (earlyPairBlock n) (n - 2),
          C * (1 / Real.sqrt ((n - m : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Finset.mem_Ico.mp hm
        exact evenLateConditioningWeight_le hn1 hm'.1 (by omega)
      _ ≤ ∑ m ∈ Finset.range n,
          C * (1 / Real.sqrt ((n - m : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
          omega
        · intro i hi hnot
          positivity
      _ = _ := by rw [Finset.mul_sum]
  have hodd : (∑ m ∈ Finset.Ico (earlyPairBlock n - 1) (n - 3),
      oddLateConditioningWeight n m) ≤
      C * ∑ m ∈ Finset.range (n - 1),
        (1 / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ m ∈ Finset.Ico (earlyPairBlock n - 1) (n - 3),
          C * (1 / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Finset.mem_Ico.mp hm
        exact oddLateConditioningWeight_le hn1 hm'.1 (by omega)
      _ ≤ ∑ m ∈ Finset.range (n - 1),
          C * (1 / Real.sqrt ((n - m - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
          omega
        · intro i hi hnot
          positivity
      _ = _ := by rw [Finset.mul_sum]
  rw [sum_even_inverse_sqrt_reflect] at heven
  rw [sum_odd_inverse_sqrt_reflect] at hodd
  have hsumN := sum_range_one_div_sqrt_succ_le n
  have hsumN1 := sum_range_one_div_sqrt_succ_le (n - 1)
  have hsqrtRatio : Real.sqrt (n + 1 : ℝ) * Real.sqrt (n : ℝ) ≤
      2 * (n : ℝ) := by
    have hs1 : Real.sqrt (n + 1 : ℝ) ≤ Real.sqrt (2 * n : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    have hs2 : Real.sqrt (2 * n : ℝ) * Real.sqrt (n : ℝ) =
        Real.sqrt 2 * (n : ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
      calc
        Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) =
            Real.sqrt 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ Real.sqrt (2 * n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * n := hs2
      _ ≤ 2 * n := mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hCN : C * (2 * Real.sqrt (n : ℝ)) ≤ 200 := by
    dsimp [C]
    calc
      (50 / (n : ℝ)) * Real.sqrt (n + 1 : ℝ) * (2 * Real.sqrt (n : ℝ)) =
          (100 * (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n : ℝ))) / n := by ring
      _ ≤ 200 := (div_le_iff₀ hnR).2 (by nlinarith [hsqrtRatio])
  have hcastsub : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcastsub] at hsumN1
  have hCN1 : C * (2 * Real.sqrt (n - 1 : ℝ)) ≤ 200 := by
    have hs : Real.sqrt (n - 1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply Real.sqrt_le_sqrt
      linarith
    calc
      _ ≤ C * (2 * Real.sqrt (n : ℝ)) := by gcongr
      _ ≤ 200 := hCN
  calc
    _ ≤ C * (∑ j ∈ Finset.range n, (1 : ℝ) / Real.sqrt (j + 1 : ℝ)) +
        C * (∑ j ∈ Finset.range (n - 1), (1 : ℝ) / Real.sqrt (j + 1 : ℝ)) :=
      add_le_add heven hodd
    _ ≤ C * (2 * Real.sqrt (n : ℝ)) + C * (2 * Real.sqrt (n - 1 : ℝ)) := by
      gcongr
    _ ≤ 400 := by linarith

noncomputable def axisFourthEdgeMean (n k : ℕ) : ℝ :=
  (∑ p : AxisGoodPath n,
    (fourthIntegratedCrossingIndicator (axisPathCoefficients p) k : ℝ)) /
      Nat.card (AxisGoodPath n)

lemma normalized_fourthCrossingCount_sub_eq_edgeSum (n K M : ℕ) (hKM : K ≤ M) :
    (∑ p : AxisGoodPath n,
      ((fourthIntegratedCrossingCount (axisPathCoefficients p) M -
        fourthIntegratedCrossingCount (axisPathCoefficients p) K : ℕ) : ℝ)) /
        Nat.card (AxisGoodPath n) =
      ∑ k ∈ Finset.Ico K M, axisFourthEdgeMean n k := by
  calc
    _ = (∑ p : AxisGoodPath n, ∑ k ∈ Finset.Ico K M,
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) k : ℝ)) /
          Nat.card (AxisGoodPath n) := by
      apply congrArg (fun z : ℝ ↦ z / Nat.card (AxisGoodPath n))
      apply Finset.sum_congr rfl
      intro p hp
      rw [fourthIntegratedCrossingCount_sub _ hKM]
      push_cast
      rfl
    _ = (∑ k ∈ Finset.Ico K M, ∑ p : AxisGoodPath n,
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) k : ℝ)) /
          Nat.card (AxisGoodPath n) := by rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_div]
      rfl

lemma normalized_oddTwist_fourthCrossingCount_sub_eq_edgeSum (n K M : ℕ) (hKM : K ≤ M) :
    (∑ p : AxisGoodPath n,
      ((fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) M -
        fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) /
        Nat.card (AxisGoodPath n) =
      ∑ k ∈ Finset.Ico K M,
        ((∑ p : AxisGoodPath n,
          (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) k : ℝ)) /
            Nat.card (AxisGoodPath n)) := by
  calc
    _ = (∑ p : AxisGoodPath n, ∑ k ∈ Finset.Ico K M,
        (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) k : ℝ)) /
          Nat.card (AxisGoodPath n) := by
      apply congrArg (fun z : ℝ ↦ z / Nat.card (AxisGoodPath n))
      apply Finset.sum_congr rfl
      intro p hp
      rw [fourthIntegratedCrossingCount_sub _ hKM]
      push_cast
      rfl
    _ = (∑ k ∈ Finset.Ico K M, ∑ p : AxisGoodPath n,
        (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) k : ℝ)) /
          Nat.card (AxisGoodPath n) := by rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_div]

noncomputable def oddTwistAxisFourthEdgeMean (n k : ℕ) : ℝ :=
  (∑ p : AxisGoodPath n,
    (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) k : ℝ)) /
      Nat.card (AxisGoodPath n)

lemma even_oddTwistAxisFourthEdgeMean_eq (n m : ℕ) (hr : m + 1 ≤ n) :
    oddTwistAxisFourthEdgeMean n (2 * m) = axisFourthEdgeMean n (2 * m) := by
  let s := n - (m + 1)
  have hsr : s + (m + 1) = n := by dsimp [s]; omega
  have hsum :
      (∑ p : AxisGoodPath (s + (m + 1)),
        (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) (2 * m) : ℝ)) =
      ∑ p : AxisGoodPath (s + (m + 1)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m) : ℝ) := by
    calc
      _ = ∑ p : AxisGoodPath (s + (m + 1)),
          (fourthIntegratedCrossingIndicator
            (axisPathCoefficients (rotateAxisGoodPath p)) (2 * m) : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact_mod_cast fourthIndicator_even_oddTwist_rotate (s := s) (r := m + 1)
          (by omega) p
      _ = _ := (rotateAxisGoodEquiv (s + (m + 1))).sum_comp
        (fun p ↦ (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m) : ℝ))
  rw [hsr] at hsum
  exact congrArg (fun z : ℝ ↦ z / Nat.card (AxisGoodPath n)) hsum

lemma odd_oddTwistAxisFourthEdgeMean_eq (n m : ℕ) (hr : m + 2 ≤ n) :
    oddTwistAxisFourthEdgeMean n (2 * m + 1) = axisFourthEdgeMean n (2 * m + 1) := by
  let s := n - (m + 2)
  have hsr : s + (m + 2) = n := by dsimp [s]; omega
  have hsum :
      (∑ p : AxisGoodPath (s + (m + 2)),
        (fourthIntegratedCrossingIndicator (oddTwist (axisPathCoefficients p)) (2 * m + 1) : ℝ)) =
      ∑ p : AxisGoodPath (s + (m + 2)),
        (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1) : ℝ) := by
    calc
      _ = ∑ p : AxisGoodPath (s + (m + 2)),
          (fourthIntegratedCrossingIndicator
            (axisPathCoefficients (rotateAxisGoodPath p)) (2 * m + 1) : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact_mod_cast fourthIndicator_odd_oddTwist_rotate (s := s) (r := m + 2)
          (by omega) p
      _ = _ := (rotateAxisGoodEquiv (s + (m + 2))).sum_comp
        (fun p ↦ (fourthIntegratedCrossingIndicator (axisPathCoefficients p) (2 * m + 1) : ℝ))
  rw [hsr] at hsum
  exact congrArg (fun z : ℝ ↦ z / Nat.card (AxisGoodPath n)) hsum

lemma untwistedLateEdgeMean_le (N0 n : ℕ) (hn : 100 ≤ n)
    (hlarge : 100 * (N0 + 2) ≤ n)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ k ∈ Finset.Ico (earlyFourthCutoff n) (2 * n - 5), axisFourthEdgeMean n k) ≤
      32000000000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) +
        128 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  let r0 := earlyPairBlock n
  let L := Real.sqrt (Real.log (2 * n + 1 : ℝ))
  let err := 64 * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8)
  have hr0 : 1 ≤ r0 := by dsimp [r0]; exact earlyPairBlock_pos n
  have hrn : r0 ≤ n - 2 := by dsimp [r0, earlyPairBlock]; omega
  have hRS : r0 - 1 ≤ n - 3 := by omega
  have hsplit := sum_Ico_odd_bounds_split (R := r0 - 1) (S := n - 3) hRS
    (axisFourthEdgeMean n)
  have hK : 2 * (r0 - 1) + 1 = earlyFourthCutoff n := by
    dsimp [r0, earlyFourthCutoff]
    omega
  have hM : 2 * (n - 3) + 1 = 2 * n - 5 := by omega
  have hevenEach : ∀ m ∈ Finset.Ico r0 (n - 2),
      axisFourthEdgeMean n (2 * m) ≤
        80000000000 * L * evenLateConditioningWeight n m + err := by
    intro m hmemb
    have hmI := Finset.mem_Ico.mp hmemb
    have hm1 : 1 ≤ m := hr0.trans hmI.1
    have hr : m + 1 ≤ n := by omega
    have hN0 : N0 ≤ 2 * m - 2 := by
      dsimp [r0, earlyPairBlock] at hmI
      have hq : N0 + 2 ≤ n / 100 := by omega
      omega
    simpa [axisFourthEdgeMean, L, err] using
      evenFourthIndicator_fixedLength_simple_le n m N0 hm1 hr hN0 hstrip
  have hoddEach : ∀ m ∈ Finset.Ico (r0 - 1) (n - 3),
      axisFourthEdgeMean n (2 * m + 1) ≤
        80000000000 * L * oddLateConditioningWeight n m + err := by
    intro m hmemb
    have hmI := Finset.mem_Ico.mp hmemb
    have hm1 : 1 ≤ m := by
      dsimp [r0, earlyPairBlock] at hmI
      have hq : N0 + 2 ≤ n / 100 := by omega
      omega
    have hr : m + 2 ≤ n := by omega
    have hN0 : N0 ≤ 2 * m - 1 := by
      dsimp [r0, earlyPairBlock] at hmI
      have hq : N0 + 2 ≤ n / 100 := by omega
      omega
    simpa [axisFourthEdgeMean, L, err] using
      oddFourthIndicator_fixedLength_simple_le n m N0 hm1 hr hN0 hstrip
  have heven : (∑ m ∈ Finset.Ico r0 (n - 2), axisFourthEdgeMean n (2 * m)) ≤
      80000000000 * L *
          (∑ m ∈ Finset.Ico r0 (n - 2), evenLateConditioningWeight n m) +
        (Finset.Ico r0 (n - 2)).card * err := by
    calc
      _ ≤ ∑ m ∈ Finset.Ico r0 (n - 2),
          (80000000000 * L * evenLateConditioningWeight n m + err) := by
        apply Finset.sum_le_sum
        intro m hm
        exact hevenEach m hm
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  have hodd : (∑ m ∈ Finset.Ico (r0 - 1) (n - 3), axisFourthEdgeMean n (2 * m + 1)) ≤
      80000000000 * L *
          (∑ m ∈ Finset.Ico (r0 - 1) (n - 3), oddLateConditioningWeight n m) +
        (Finset.Ico (r0 - 1) (n - 3)).card * err := by
    calc
      _ ≤ ∑ m ∈ Finset.Ico (r0 - 1) (n - 3),
          (80000000000 * L * oddLateConditioningWeight n m + err) := by
        apply Finset.sum_le_sum
        intro m hm
        exact hoddEach m hm
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  have hw := lateConditioningWeight_sum_le n hn
  have hcards : (Finset.Ico r0 (n - 2)).card +
      (Finset.Ico (r0 - 1) (n - 3)).card ≤ 2 * n := by
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  have hrid : r0 - 1 + 1 = r0 := by omega
  have hnid : n - 3 + 1 = n - 2 := by omega
  rw [hrid, hnid] at hsplit
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have herr : 0 ≤ err := by dsimp [err]; positivity
  rw [← hK, ← hM, hsplit]
  calc
    _ ≤ (80000000000 * L *
          (∑ m ∈ Finset.Ico r0 (n - 2), evenLateConditioningWeight n m) +
        (Finset.Ico r0 (n - 2)).card * err) +
      (80000000000 * L *
          (∑ m ∈ Finset.Ico (r0 - 1) (n - 3), oddLateConditioningWeight n m) +
        (Finset.Ico (r0 - 1) (n - 3)).card * err) := add_le_add heven hodd
    _ = 80000000000 * L *
          ((∑ m ∈ Finset.Ico r0 (n - 2), evenLateConditioningWeight n m) +
            ∑ m ∈ Finset.Ico (r0 - 1) (n - 3), oddLateConditioningWeight n m) +
        ((Finset.Ico r0 (n - 2)).card +
          (Finset.Ico (r0 - 1) (n - 3)).card) * err := by push_cast; ring
    _ ≤ 80000000000 * L * 400 + (2 * n : ℕ) * err := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hL)
      · apply mul_le_mul_of_nonneg_right _ herr
        exact_mod_cast hcards
    _ = 32000000000000 * L + 128 * (n : ℝ) * (n + 1 : ℝ) *
        Real.exp (-(n : ℝ) / 8) := by
      dsimp [err]
      push_cast
      ring

lemma normalized_oddTwist_fourthCrossingCount_sub_eq_twistEdgeSum
    (n K M : ℕ) (hKM : K ≤ M) :
    (∑ p : AxisGoodPath n,
      ((fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) M -
        fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) /
        Nat.card (AxisGoodPath n) =
      ∑ k ∈ Finset.Ico K M, oddTwistAxisFourthEdgeMean n k := by
  simpa [oddTwistAxisFourthEdgeMean] using
    normalized_oddTwist_fourthCrossingCount_sub_eq_edgeSum n K M hKM

lemma oddTwistLateEdgeSum_eq (n : ℕ) (hn : 100 ≤ n) :
    (∑ k ∈ Finset.Ico (earlyFourthCutoff n) (2 * n - 5),
      oddTwistAxisFourthEdgeMean n k) =
      ∑ k ∈ Finset.Ico (earlyFourthCutoff n) (2 * n - 5), axisFourthEdgeMean n k := by
  let r0 := earlyPairBlock n
  have hRS : r0 - 1 ≤ n - 3 := by dsimp [r0, earlyPairBlock]; omega
  have hU := sum_Ico_odd_bounds_split (R := r0 - 1) (S := n - 3) hRS
    (axisFourthEdgeMean n)
  have hT := sum_Ico_odd_bounds_split (R := r0 - 1) (S := n - 3) hRS
    (oddTwistAxisFourthEdgeMean n)
  have hrpos : 0 < r0 := by dsimp [r0]; exact earlyPairBlock_pos n
  have hK : 2 * (r0 - 1) + 1 = earlyFourthCutoff n := by
    dsimp [earlyFourthCutoff]
    omega
  have hM : 2 * (n - 3) + 1 = 2 * n - 5 := by omega
  have hrid : r0 - 1 + 1 = r0 := by omega
  have hnid : n - 3 + 1 = n - 2 := by omega
  rw [hrid, hnid, hK, hM] at hU hT
  rw [hT, hU]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    rw [even_oddTwistAxisFourthEdgeMean_eq n m (by omega)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    rw [odd_oddTwistAxisFourthEdgeMean_eq n m (by omega)]

lemma lateAxisFourthMean_normalized_le (N0 n : ℕ) (hn : 100 ≤ n)
    (hlarge : 100 * (N0 + 2) ≤ n)
    (hstrip : ∀ N, N0 ≤ N →
      fourthSignedStripProbability (N + 2) (3 * fourthLateCutoff N) ≤
        608000000 * Real.sqrt (Real.log (N + 3 : ℝ)) / (N + 3 : ℝ)) :
    (∑ p : AxisGoodPath n,
      (lateAxisFourthCount (earlyFourthCutoff n) p : ℝ)) /
        Nat.card (AxisGoodPath n) ≤
      64000000000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) +
        256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) := by
  let K := earlyFourthCutoff n
  let M := 2 * n - 5
  have hKM : K ≤ M := earlyFourthCutoff_le_full n (by omega)
  have hU := normalized_fourthCrossingCount_sub_eq_edgeSum n K M hKM
  have hT := normalized_oddTwist_fourthCrossingCount_sub_eq_twistEdgeSum n K M hKM
  have htwist := oddTwistLateEdgeSum_eq n hn
  have hbound := untwistedLateEdgeMean_le N0 n hn hlarge hstrip
  have hdecomp :
      (∑ p : AxisGoodPath n, (lateAxisFourthCount K p : ℝ)) /
          Nat.card (AxisGoodPath n) =
        (∑ p : AxisGoodPath n,
          ((fourthIntegratedCrossingCount (axisPathCoefficients p) M -
            fourthIntegratedCrossingCount (axisPathCoefficients p) K : ℕ) : ℝ)) /
            Nat.card (AxisGoodPath n) +
        (∑ p : AxisGoodPath n,
          ((fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) M -
            fourthIntegratedCrossingCount (oddTwist (axisPathCoefficients p)) K : ℕ) : ℝ)) /
            Nat.card (AxisGoodPath n) := by
    unfold lateAxisFourthCount
    dsimp [M]
    push_cast
    rw [Finset.sum_add_distrib]
    ring
  rw [hdecomp, hU, hT, show K = earlyFourthCutoff n from rfl,
    show M = 2 * n - 5 from rfl, htwist]
  nlinarith

lemma recordDegree_tendsto_atTop : Tendsto recordDegree atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b + 1)] with n hn
  unfold recordDegree
  omega

lemma log_recordDegree_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (recordDegree n : ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  exact tendsto_natCast_atTop_iff.mpr recordDegree_tendsto_atTop

lemma latePolynomialExp_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h2r := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (1 / 8 : ℝ)
    (by norm_num)).comp hn
  have h1r := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 8 : ℝ)
    (by norm_num)).comp hn
  have h2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8)) atTop (𝓝 0) := by
    convert h2r using 1
    funext n
    dsimp only [Function.comp_apply]
    rw [Real.rpow_two]
    congr 1
    apply congrArg Real.exp
    ring
  have h1 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(n : ℝ) / 8)) atTop (𝓝 0) := by
    convert h1r using 1
    funext n
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one]
    apply congrArg (fun z ↦ (n : ℝ) * Real.exp z)
    ring
  have hsum := h2.add h1
  have hmul := hsum.const_mul (256 : ℝ)
  norm_num at hmul
  convert hmul using 1
  funext n
  ring

lemma lateAnalyticBound_le_log (n : ℕ) (hn : 100 ≤ n)
    (hloglarge : (1280000000000000 : ℝ) ^ 2 ≤
      Real.log (recordDegree n : ℝ))
    (hexp : 256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) ≤ 1) :
    64000000000000 * Real.sqrt (Real.log (2 * n + 1 : ℝ)) +
        256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) ≤
      (23 : ℝ) / 100 * Real.log (recordDegree n : ℝ) := by
  let x := Real.log (recordDegree n : ℝ)
  let y := Real.sqrt x
  let z := Real.sqrt (Real.log (2 * n + 1 : ℝ))
  have hrec : 1 < (recordDegree n : ℝ) := by
    exact_mod_cast (by unfold recordDegree; omega : 1 < recordDegree n)
  have hx : 0 < x := by dsimp [x]; exact Real.log_pos hrec
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx.le
  have harg : (2 * n + 1 : ℝ) ≤ (recordDegree n : ℝ) ^ 2 := by
    unfold recordDegree
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hlog : Real.log (2 * n + 1 : ℝ) ≤ 2 * x := by
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have hle := Real.log_le_log hpos harg
    rw [Real.log_pow] at hle
    dsimp [x]
    norm_num at hle ⊢
    exact hle
  have hz2 : z ^ 2 = Real.log (2 * n + 1 : ℝ) := by
    apply Real.sq_sqrt
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
  have hzy : z ≤ 2 * y := by nlinarith
  have hBy : (1280000000000000 : ℝ) ≤ y := by
    dsimp [x] at hy2
    nlinarith
  have hmain : 64000000000000 * z ≤ x / 10 := by
    nlinarith
  have hexp' :
      256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) ≤ x / 100 := by
    have hx100 : (100 : ℝ) ≤ x := by
      dsimp [x] at hloglarge ⊢
      nlinarith
    nlinarith
  dsimp [x, z] at hmain hexp' ⊢
  nlinarith

lemma eventually_lateAxisFourthMean_normalized :
    ∀ᶠ n : ℕ in atTop,
      (∑ p : AxisGoodPath n,
        (lateAxisFourthCount (earlyFourthCutoff n) p : ℝ)) /
          Nat.card (AxisGoodPath n) ≤
        (23 : ℝ) / 100 * Real.log (recordDegree n : ℝ) := by
  obtain ⟨N0, hstrip⟩ := (eventually_atTop.1 eventually_fourthSignedLateStrip_rate)
  have hloglarge := (Filter.tendsto_atTop.1 log_recordDegree_tendsto_atTop)
    ((1280000000000000 : ℝ) ^ 2)
  have hexp : ∀ᶠ n : ℕ in atTop,
      256 * (n : ℝ) * (n + 1 : ℝ) * Real.exp (-(n : ℝ) / 8) ≤ 1 := by
    have ht := (tendsto_order.1 latePolynomialExp_tendsto_zero).2 (1 : ℝ) (by norm_num)
    exact ht.mono (fun n hn ↦ hn.le)
  filter_upwards [hloglarge, hexp, eventually_ge_atTop (100 * (N0 + 2))]
    with n hlogn hexpn hn
  have hn100 : 100 ≤ n := by omega
  exact (lateAxisFourthMean_normalized_le N0 n hn100 hn
    (fun N hN ↦ hstrip N hN)).trans (lateAnalyticBound_le_log n hn100 hlogn hexpn)

lemma eventual_lateAxisFourthMean_gate :
    ∀ᶠ n : ℕ in atTop,
      (∑ p : AxisGoodPath n,
          (lateAxisFourthCount (earlyFourthCutoff n) p : ℝ)) ≤
        (23 : ℝ) / 100 * Fintype.card (AxisGoodPath n) *
          Real.log (recordDegree n : ℝ) := by
  filter_upwards [eventually_lateAxisFourthMean_normalized] with n hn
  have hcard : (0 : ℝ) < Nat.card (AxisGoodPath n) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_axisGoodPath_pos n
  have h := (div_le_iff₀ hcard).mp hn
  rw [Nat.card_eq_fintype_card] at h
  nlinarith

/-- Negative answer to Erdős Problem 521. -/
theorem erdos_521_negative : ¬ Claim :=
  erdos_521_negative_of_sharpIid_and_late eventual_lateAxisFourthMean_gate

end

end


open MeasureTheory Filter in
/-- Erdős Problem 521: for independent fair signs `ω`, it is not true that almost surely the number
`realRootCount ω n` of distinct real roots of `∑_{k ≤ n} ± z^k` divided by `log n` tends to `2 / π`. -/
theorem erdos_521 :
    ¬ ∀ᵐ ω ∂rademacherMeasure,
      Tendsto (fun n : ℕ ↦ (realRootCount ω n : ℝ) / Real.log (n : ℝ))
        atTop (nhds ((2 : ℝ) / Real.pi)) :=
  erdos_521_negative

#print axioms erdos_521
-- 'Erdos521.erdos_521' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos521
