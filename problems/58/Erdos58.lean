import Mathlib

namespace Erdos58

/-
# Erdős Problem 58

If $G$ is a graph which contains odd cycles of $\leq k$ different lengths then $\chi(G)\leq 2k+2$,
with equality if and only if $G$ contains $K_{2k+2}$.

This is **true**, as Gyárfás proved. `erdos_58` proves it for graphs on any vertex set, finite or
infinite.

Formalised by Linmiao Xu in `linrock/math-proofs` (`erdos-58/Proofs/Layer1358.lean`); the 14 modules
forming its import closure are flattened here in dependency order, with the `module` and `public`
keywords removed. No mathematical content is changed.

Declarations that `erdos_58` does not depend on have been removed.
-/
universe u u_1 v

/-! ### Upstream module `Layer158.lean` -/

section

variable {V : Type*} {G : SimpleGraph V} {x : V}

/-! ## Common-contact arithmetic

Numeric form of the common-contact odd-cycle argument (Gyárfás Lemma 7).
The memberships below are supplied by actual cycle constructions elsewhere.
No longest-cycle bound or graph-theoretic assumption is hidden in this module.
-/

private theorem commonContacts_card_insert (P O : Finset ℕ) (x : ℕ)
    (hsub : P ⊆ O) (hx : x ∈ O) (hnot : x ∉ P) :
    P.card + 1 ≤ O.card := by
  have h := Finset.card_le_card (show insert x P ⊆ O by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact hx
    · exact hsub hn)
  simpa only [Finset.card_insert_of_notMem hnot] using h

private theorem commonContacts_card_shift (P O : Finset ℕ) {s k : ℕ}
    (hs : 0 < s) (hk : 0 < k) (hcard : k ≤ P.card)
    (hsub : P ⊆ O) (hshift : ∀ n ∈ P, n + s ∈ O) :
    k + 1 ≤ O.card := by
  have hp : P.Nonempty := Finset.card_pos.mp (by omega)
  let m := P.max' hp
  have hm : m ∈ P := P.max'_mem hp
  have hnot : m + s ∉ P := by
    intro hn
    have hle := P.le_max' (m + s) hn
    omega
  have h := commonContacts_card_insert P O (m + s) hsub (hshift m hm) hnot
  omega

private theorem commonContacts_reflect_image_card (A : Finset ℕ) {L c : ℕ}
    (hA : ∀ d ∈ A, d < L) :
    (A.image (fun d => L - d + c)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro d hd e he h
  have hdL := hA d hd
  have heL := hA e he
  change L - d + c = L - e + c at h
  omega

/-- Contact positions relative to one common cycle contact. Every other
contact is positive and strictly below the odd cycle length. The short and
exterior cycle memberships imply at least k+1 distinct odd cycle lengths. -/
theorem common_contacts_lengths_card {L s k : ℕ} (D O : Finset ℕ)
    (_hL : Odd L) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hD : ∀ d ∈ D, 0 < d ∧ d < L) (hsize : 2 * k ≤ D.card + 1)
    (hshort : ∀ d ∈ D, Odd d → d + 2 ∈ O)
    (hshort_rev : ∀ d ∈ D, Even d → L - d + 2 ∈ O)
    (hlong : ∀ d ∈ D, Odd (d + s) → d + s + 2 ∈ O)
    (hlong_rev : ∀ d ∈ D, Even (d + s) → L - d + s + 2 ∈ O)
    (hshared : Odd s → s + 2 ∈ O) :
    k + 1 ≤ O.card := by
  classical
  let A := D.filter Odd
  let B := D.filter (fun d => ¬ Odd d)
  have hpart : A.card + B.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) Odd
  have hmajority : k ≤ A.card ∨ k ≤ B.card := by omega
  have hA : ∀ d ∈ A, d ∈ D ∧ Odd d := by
    intro d hd
    exact Finset.mem_filter.mp hd
  have hB : ∀ d ∈ B, d ∈ D ∧ Even d := by
    intro d hd
    obtain ⟨hdD, hd⟩ := Finset.mem_filter.mp hd
    exact ⟨hdD, Nat.not_odd_iff_even.mp hd⟩
  rcases Nat.even_or_odd s with hse | hso
  · rcases hmajority with hmajor | hmajor
    · let P := A.image (fun d => d + 2)
      have hPc : P.card = A.card := Finset.card_image_of_injective _ (by
        intro d e h
        change d + 2 = e + 2 at h
        omega)
      apply commonContacts_card_shift P O (s := s) (k := k) (by omega) (by omega) (by omega)
      · intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        exact hshort d (hA d hd).1 (hA d hd).2
      · intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        have hm := hlong d (hA d hd).1 ((hA d hd).2.add_even hse)
        simpa only [Nat.add_assoc, Nat.add_comm 2 s] using hm
    · let P := B.image (fun d => L - d + 2)
      have hPc : P.card = B.card := commonContacts_reflect_image_card B
        (fun d hd => (hD d (hB d hd).1).2)
      apply commonContacts_card_shift P O (s := s) (k := k) (by omega) (by omega) (by omega)
      · intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        exact hshort_rev d (hB d hd).1 (hB d hd).2
      · intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        have hm := hlong_rev d (hB d hd).1 ((hB d hd).2.add hse)
        simpa only [Nat.add_assoc, Nat.add_comm 2 s] using hm
  · rcases hmajority with hmajor | hmajor
    · let P := A.image (fun d => L - d + (s + 2))
      have hPc : P.card = A.card := commonContacts_reflect_image_card A
        (fun d hd => (hD d (hA d hd).1).2)
      have hsub : P ⊆ O := by
        intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        exact (Nat.add_assoc _ _ _).symm ▸
          hlong_rev d (hA d hd).1 ((hA d hd).2.add_odd hso)
      have hnot : s + 2 ∉ P := by
        intro hn
        obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hn
        have hdL := (hD d (hA d hd).1).2
        omega
      have hc := commonContacts_card_insert P O (s + 2) hsub (hshared hso) hnot
      omega
    · let P := B.image (fun d => d + s + 2)
      have hPc : P.card = B.card := Finset.card_image_of_injective _ (by
        intro d e h
        change d + s + 2 = e + s + 2 at h
        omega)
      have hsub : P ⊆ O := by
        intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        exact hlong d (hB d hd).1 ((hB d hd).2.add_odd hso)
      have hnot : s + 2 ∉ P := by
        intro hn
        obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hn
        have hdpos := (hD d (hB d hd).1).1
        omega
      have hc := commonContacts_card_insert P O (s + 2) hsub (hshared hso) hnot
      omega

/-! ## Contact offset contradiction

Finite arithmetic for the contact-offset step in Gyárfás Lemma 6. Every
membership in the length set is an explicit input; no graph or simple-cycle
construction is encoded as an unproved implication.
-/

def contactOffsetSums (P Q : Finset ℕ) : Finset ℕ :=
  P.biUnion (fun p => Q.image (fun q => p + q))

theorem contact_offset_sums_subset (P Q O : Finset ℕ)
    (hcycles : ∀ p ∈ P, ∀ q ∈ Q, p + q ∈ O) :
    contactOffsetSums P Q ⊆ O := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact hcycles p hp q hq

/-- The elementary ordered-integer sumset bound, with both nonempty
assumptions explicit. -/
theorem contact_offset_sums_card (P Q : Finset ℕ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    P.card + Q.card ≤ (contactOffsetSums P Q).card + 1 := by
  classical
  let p₀ := P.max' hP
  let q₀ := Q.min' hQ
  have hp₀ : p₀ ∈ P := P.max'_mem hP
  have hq₀ : q₀ ∈ Q := Q.min'_mem hQ
  let X := P.image (fun p => p + q₀)
  let Y := (Q.erase q₀).image (fun q => p₀ + q)
  have hXcard : X.card = P.card := Finset.card_image_of_injective P (by
    intro p r h
    change p + q₀ = r + q₀ at h
    omega)
  have hYcard : Y.card = Q.card - 1 := by
    rw [Finset.card_image_of_injective (Q.erase q₀) (by
      intro q r h
      change p₀ + q = p₀ + r at h
      omega), Finset.card_erase_of_mem hq₀]
  have hdisjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hy
    have hple : p ≤ p₀ := P.le_max' p hp
    have hqle : q₀ ≤ q := Q.min'_le q (Finset.mem_erase.mp hq).2
    have hqne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
    change p + q₀ = x at hpx
    change p₀ + q = x at hqx
    omega
  have hsubset : X ∪ Y ⊆ contactOffsetSums P Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr
        ⟨p₀, hp₀, Finset.mem_image.mpr ⟨q, (Finset.mem_erase.mp hq).2, rfl⟩⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, hXcard, hYcard] at hcard
  have hQpos : 0 < Q.card := Finset.card_pos.mpr hQ
  omega

theorem contact_offset_sums_with_two_small {r s : ℕ} (P Q O : Finset ℕ)
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hcycles : ∀ p ∈ P, ∀ q ∈ Q, p + q ∈ O)
    (hr : r ∈ O) (hs : s ∈ O) (hrs : r < s)
    (hbelow : ∀ p ∈ P, ∀ q ∈ Q, s < p + q) :
    P.card + Q.card + 1 ≤ O.card := by
  classical
  have hsnot : s ∉ contactOffsetSums P Q := by
    intro hsmem
    obtain ⟨p, hp, hsmem⟩ := Finset.mem_biUnion.mp hsmem
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hsmem
    have hlt := hbelow p hp q hq
    omega
  have hrnot : r ∉ insert s (contactOffsetSums P Q) := by
    intro hrmem
    rcases Finset.mem_insert.mp hrmem with heq | hrmem
    · omega
    · obtain ⟨p, hp, hrmem⟩ := Finset.mem_biUnion.mp hrmem
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hrmem
      have hlt := hbelow p hp q hq
      omega
  have hsub : insert r (insert s (contactOffsetSums P Q)) ⊆ O :=
    Finset.insert_subset hr (Finset.insert_subset hs
      (contact_offset_sums_subset P Q O hcycles))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hrnot, Finset.card_insert_of_notMem hsnot] at hcard
  have hsum := contact_offset_sums_card P Q hP hQ
  omega

theorem contact_three_even_offsets {k : ℕ} (D T O : Finset ℕ)
    (hk : 2 ≤ k) (hoddcard : (D.filter Odd).card = k - 1)
    (hTcard : 3 ≤ T.card) (hTeven : ∀ t ∈ T, Even t)
    (hcycles : ∀ e ∈ D, ∀ t ∈ T, Odd (e + t) → e + t ∈ O) :
    k + 1 ≤ O.card := by
  classical
  have hP : (D.filter Odd).Nonempty := Finset.card_pos.mp (by omega)
  have hQ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := contact_offset_sums_card (D.filter Odd) T hP hQ
  have hsub := contact_offset_sums_subset (D.filter Odd) T O (by
    intro e he t ht
    exact hcycles e (Finset.mem_filter.mp he).1 t ht
      ((Finset.mem_filter.mp he).2.add_even (hTeven t ht)))
  have hcard := Finset.card_le_card hsub
  omega

/-! ## Contact and offset arithmetic

One arithmetic contract for the repaired common-AB case of Gyárfás Lemma 6.

If k≥2, |S|=s is even and s≥4, odd contact gaps provide k−1 distinct
odd proper arc lengths. Each such arc must be closed geometrically by three
paths of lengths 2, 4, and s+2. The length-4 path uses a third common contact
outside the arc; it is not inferred from any numerical A–B path-length set.

This module assumes those three memberships explicitly and proves their
counting consequence. It does not construct contact positions, infer gap
parity, or prove the required simple cycles.
-/

/-! ## Distinct-contact arithmetic

Numeric form of the different-contact argument, with an explicit second
contact at the other endpoint. Membership hypotheses represent actual simple
cycles; no degenerate pair is admitted. The longest odd-cycle cap is explicit.
-/

private theorem differentContacts_same_even {s d e : ℕ}
    (hd : Odd (s + d)) (he : Odd (s + e)) : Even (Nat.dist d e) := by
  rw [Nat.odd_iff] at hd he
  rw [Nat.even_iff]
  simp only [Nat.dist]
  omega

private theorem differentContacts_cross_odd {L s d e : ℕ}
    (hL : Odd L) (heL : e < L)
    (hd : Odd (s + d)) (he : Odd (s + e)) : Odd (Nat.dist d (L - e)) := by
  rw [Nat.odd_iff] at hL hd he ⊢
  simp only [Nat.dist]
  omega

private theorem differentContacts_cross_gap {L b t r : ℕ}
    (hbt : b + t = L) (hrL : r < L) :
    Nat.dist b (L - r) = Nat.dist r t := by
  simp only [Nat.dist]
  omega

/-- Two B-contacts suffice for the repaired numeric Lemma 8. Position zero is
a B-contact outside all 2k selected A-contacts. All cycle memberships include
the two attachment edges, and only distinct contact pairs are used. -/
theorem different_contacts_lengths_card {L s k : ℕ} (D Z O : Finset ℕ)
    (_hL₃ : 3 ≤ L) (hL : Odd L) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hD : ∀ d ∈ D, 0 < d ∧ d < L) (hDcard : D.card = 2 * k)
    (hZ : ∀ z ∈ Z, z < L) (hzero : 0 ∈ Z) (hZcard : 2 ≤ Z.card)
    (hcycle : L ∈ O) (hcap : ∀ n ∈ O, n ≤ L)
    (hfan : ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
      Odd (Nat.dist d e) → Nat.dist d e + 2 ∈ O)
    (hfan_rev : ∀ d ∈ D, ∀ e ∈ D, d ≠ e →
      Even (Nat.dist d e) → L - Nat.dist d e + 2 ∈ O)
    (hexterior : ∀ d ∈ D, ∀ z ∈ Z, d ≠ z →
      Odd (s + Nat.dist d z) → s + Nat.dist d z + 2 ∈ O)
    (hexterior_rev : ∀ d ∈ D, ∀ z ∈ Z, d ≠ z →
      Even (s + Nat.dist d z) → s + (L - Nat.dist d z) + 2 ∈ O) :
    k + 1 ≤ O.card := by
  classical
  by_contra hn
  have hOcard : O.card ≤ k := by omega
  let t := s + 2
  have ht : 3 ≤ t := by dsimp [t]; omega
  let R := D.filter (fun d => Odd (s + d))
  let Q := D.filter (fun d => ¬ Odd (s + d))
  let F := R.image (fun d => d + t)
  let B := Q.image (fun d => L - d + t)
  have hR : ∀ r ∈ R, r ∈ D ∧ Odd (s + r) := by
    intro r hr
    exact Finset.mem_filter.mp hr
  have hQ : ∀ q ∈ Q, q ∈ D ∧ Even (s + q) := by
    intro q hq
    obtain ⟨hqD, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨hqD, Nat.not_odd_iff_even.mp hq⟩
  have hpart : R.card + Q.card = 2 * k := by
    rw [← hDcard]
    exact Finset.card_filter_add_card_filter_not (s := D) (fun d => Odd (s + d))
  have hFc : F.card = R.card := Finset.card_image_of_injective _ (by
    intro d e h
    change d + t = e + t at h
    omega)
  have hBc : B.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro d hd e he h
    have hdL := (hD d (hQ d hd).1).2
    have heL := (hD e (hQ e he).1).2
    change L - d + t = L - e + t at h
    omega
  have hFsub : F ⊆ O := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    have hdpos := (hD d (hR d hd).1).1
    have hm := hexterior d (hR d hd).1 0 hzero (by omega)
      (by simpa [Nat.dist] using (hR d hd).2)
    simpa [Nat.dist, t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
  have hBsub : B ⊆ O := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    have hdpos := (hD d (hQ d hd).1).1
    have hm := hexterior_rev d (hQ d hd).1 0 hzero (by omega)
      (by simpa [Nat.dist] using (hQ d hd).2)
    simpa [Nat.dist, t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
  have hFle := Finset.card_le_card hFsub
  have hBle := Finset.card_le_card hBsub
  have hRc : R.card = k := by omega
  have hQc : Q.card = k := by omega
  have hFeq : F = O := Finset.eq_of_subset_of_card_le hFsub (by omega)
  have hBeq : B = O := Finset.eq_of_subset_of_card_le hBsub (by omega)
  have hpoint : ∀ r ∈ R, r + t ∈ O := by
    intro r hr
    exact hFsub (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  have hreflect : ∀ r ∈ R, L - r ∈ D := by
    intro r hr
    have hm : r + t ∈ B := hBeq.symm ▸ hpoint r hr
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hm
    have hrL := (hD r (hR r hr).1).2
    have hqL := (hD q (hQ q hq).1).2
    change L - q + t = r + t at heq
    have hqr : q = L - r := by omega
    exact hqr ▸ (hQ q hq).1
  have hRn : R.Nonempty := Finset.card_pos.mp (by omega)
  let a := R.min' hRn
  let b := R.max' hRn
  have ha : a ∈ R := R.min'_mem hRn
  have hb : b ∈ R := R.max'_mem hRn
  have hapos := (hD a (hR a ha).1).1
  have hbpos := (hD b (hR b hb).1).1
  have hbt : b + t = L := by
    have hle := hcap _ (hpoint b hb)
    have hLF : L ∈ F := hFeq.symm ▸ hcycle
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hLF
    change r + t = L at heq
    have hrb := R.le_max' r hr
    omega
  have hmin : ∀ n ∈ O, a + t ≤ n := by
    intro n hn
    have hnF : n ∈ F := hFeq.symm ▸ hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hnF
    have har := R.min'_le r hr
    omega
  have hcross : ∀ r ∈ R, Nat.dist r t + 2 ∈ O := by
    intro r hr
    have hrL := (hD r (hR r hr).1).2
    have hodd := differentContacts_cross_odd hL hrL (hR b hb).2 (hR r hr).2
    have hne : b ≠ L - r := by
      intro heq
      simp [heq] at hodd
    have hm := hfan b (hR b hb).1 (L - r) (hreflect r hr) hne hodd
    rw [differentContacts_cross_gap hbt hrL] at hm
    exact hm
  have haone : a = 1 := by
    have hbound := hmin _ (hcross a ha)
    simp only [Nat.dist] at hbound
    omega
  have honeR : 1 ∈ R := haone ▸ ha
  have hseven : Even s := by
    have ho := (hR 1 honeR).2
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  have hbone : b = 1 := by
    by_contra hne
    have hgt : 1 < b := by omega
    have heven := differentContacts_same_even (hR 1 honeR).2 (hR b hb).2
    have hm := hfan_rev 1 (hR 1 honeR).1 b (hR b hb).1 (by omega) heven
    have heq : L - Nat.dist 1 b + 2 = t + 3 := by
      simp only [Nat.dist]
      omega
    rw [heq] at hm
    have hmF : t + 3 ∈ F := hFeq.symm ▸ hm
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hmF
    change r + t = t + 3 at heq
    have hrthree : r = 3 := by omega
    have hthreeR : 3 ∈ R := hrthree ▸ hr
    have hbound := hmin _ (hcross 3 hthreeR)
    simp only [Nat.dist] at hbound
    omega
  have hLs : L = s + 3 := by dsimp [t] at hbt; omega
  have hsmod : s % 2 = 0 := Nat.even_iff.mp hseven
  have hLfive : 5 ≤ L := by omega
  have honeD : 1 ∈ D := (hR 1 honeR).1
  have hlastD : L - 1 ∈ D := hreflect 1 honeR
  obtain ⟨z, hz, hzne⟩ := Z.exists_mem_ne (by omega) 0
  have hzL := hZ z hz
  have hnear : ∀ d ∈ D, d ≠ z →
      Nat.dist d z = 1 ∨ Nat.dist d z = L - 1 := by
    intro d hd hne
    have hdL := (hD d hd).2
    have hgapL : Nat.dist d z < L := by simp only [Nat.dist]; omega
    have hgappos : 0 < Nat.dist d z := by simp only [Nat.dist]; omega
    rcases Nat.even_or_odd (Nat.dist d z) with he | ho
    · have hm := hexterior_rev d hd z hz hne (hseven.add he)
      have hbound := hcap _ hm
      right
      omega
    · have hm := hexterior d hd z hz hne (hseven.add_odd ho)
      have hbound := hcap _ hm
      left
      omega
  have hnearone : z = 1 ∨ Nat.dist 1 z = 1 ∨ Nat.dist 1 z = L - 1 := by
    by_cases heq : 1 = z
    · exact Or.inl heq.symm
    · exact Or.inr (hnear 1 honeD heq)
  have hnearlast : z = L - 1 ∨ Nat.dist (L - 1) z = 1 ∨
      Nat.dist (L - 1) z = L - 1 := by
    by_cases heq : L - 1 = z
    · exact Or.inl heq.symm
    · exact Or.inr (hnear (L - 1) hlastD heq)
  simp only [Nat.dist] at hnearone hnearlast
  omega

/-! ## Endpoint degree arithmetic -/

/-! Exact natural-number arithmetic for the degree/contact split in
Gyárfás's endpoint argument. No graph or structural assumptions occur. -/

/-- The degree lower bound and the local fan inequality leave exactly
zero or one exterior continuation. In the one-continuation case, the
stronger inequality from an absent opposing contact is impossible. -/
theorem endpoint_degree_contact_cases {k p q : ℕ} (hk : 1 ≤ k)
    (hdegree : 2 * k ≤ p + q) (hfan : q + p / 2 ≤ k) :
    (q = 0 ∧ 2 * k ≤ p) ∨
      (q = 1 ∧ p = 2 * k - 1 ∧ ¬ (q + (p + 1) / 2 ≤ k)) := by
  omega

/-! ## Contact two-path contradiction -/

/-! A short numeric saturated-contact contradiction. Two distinct positive
exterior path lengths suffice after contact-distance invariance and the
actual four-contact cycle have been established. -/

theorem contact_two_paths_lengths_card {n k e : ℕ} (D R O : Finset ℕ)
    (hn₃ : 3 ≤ n) (hn : Odd n) (hk : 2 ≤ k)
    (he : e ∈ D) (hepos : 0 < e) (heodd : Odd e)
    (hoddcard : (D.filter Odd).card = k - 1)
    (hevencard : (D.filter Even).card = k - 1)
    (hevenlower : ∀ d ∈ D, Even d → 2 * e ≤ d)
    (hreflect : ∀ d ∈ D, n - d ∈ D)
    (hdiff : ∀ d ∈ D, ∀ d' ∈ D, d < d' → d' - d ∈ D)
    (hRpos : ∀ h ∈ R, 1 ≤ h) (hRcard : 2 ≤ R.card)
    (hfour : e + 4 ∈ O) (hcap : ∀ l ∈ O, l ≤ n)
    (hcycles : ∀ d ∈ D, ∀ t ∈ insert 2 (R.image (fun h => h + 2)),
      Odd (d + t) → d + t ∈ O) :
    k + 1 ≤ O.card := by
  classical
  have hshift : ∀ h ∈ R, h + 2 ∈ insert 2 (R.image (fun h => h + 2)) := by
    intro h hh
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, hh, rfl⟩)
  by_cases heone : e = 1
  · subst e
    have hnear : n - 1 ∈ D := hreflect 1 he
    have hfar : n - 2 ∈ D := by
      have h := hdiff 1 he (n - 1) hnear (by omega)
      simpa only [Nat.sub_sub, Nat.reduceAdd] using h
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨h, hh⟩ := hRne
    have hpos := hRpos h hh
    have hnmod := Nat.odd_iff.mp hn
    rcases Nat.even_or_odd h with heven | hodd
    · have hm := hcycles (n - 2) hfar (h + 2) (hshift h hh) (by
        rw [Nat.odd_iff]
        have hmod := Nat.even_iff.mp heven
        omega)
      have hbound := hcap _ hm
      omega
    · have hm := hcycles (n - 1) hnear (h + 2) (hshift h hh) (by
        rw [Nat.odd_iff]
        have hmod := Nat.odd_iff.mp hodd
        omega)
      have hbound := hcap _ hm
      omega
  · have he₃ : 3 ≤ e := by have := Nat.odd_iff.mp heodd; omega
    by_cases hRodd : ∃ h ∈ R, Odd h
    · obtain ⟨h, hh, hodd⟩ := hRodd
      have hpos := hRpos h hh
      have hEne : (D.filter Even).Nonempty := Finset.card_pos.mp (by omega)
      have hbase : e + 2 ∈ O := hcycles e he 2 (by simp) (heodd.add_even (by decide))
      have hsum := contact_offset_sums_with_two_small (D.filter Even) {h + 2} O
        hEne (Finset.singleton_nonempty _) (by
          intro d hd t ht
          have htval : t = h + 2 := Finset.mem_singleton.mp ht
          subst t
          exact hcycles d (Finset.mem_filter.mp hd).1 (h + 2) (hshift h hh)
            ((Finset.mem_filter.mp hd).2.add_odd (hodd.add_even (by decide))))
        hbase hfour (by omega) (by
          intro d hd t ht
          have hdlower := hevenlower d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
          have htval : t = h + 2 := Finset.mem_singleton.mp ht
          omega)
      simp only [Finset.card_singleton, hevencard] at hsum
      omega
    · let T := insert 2 (R.image (fun h => h + 2))
      have hnot : 2 ∉ R.image (fun h => h + 2) := by
        intro hm
        obtain ⟨h, hh, heq⟩ := Finset.mem_image.mp hm
        have hpos := hRpos h hh
        omega
      have hTcard : 3 ≤ T.card := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective R (by
          intro h h' heq
          change h + 2 = h' + 2 at heq
          omega)]
        omega
      have hTeven : ∀ t ∈ T, Even t := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
          have heven : Even h := Nat.not_odd_iff_even.mp (fun hodd => hRodd ⟨h, hh, hodd⟩)
          exact heven.add (by decide)
      exact contact_three_even_offsets D T O hk hoddcard hTcard hTeven hcycles

/-! ## Exact contact gaps

Exact contact-distance invariance for the first counting step in Gyárfás
Lemma 6. Contacts are positions in `ZMod n`; a proper directed arc from a to
b has numerical length `(b-a).val`. The two arc-plus-offset cycle-length
memberships are explicit hypotheses. No graph paths or cycles are inferred.

This module stops at invariance and the exact parity-class cardinalities;
it does not classify the contact subgroup or construct equal cyclic gaps.
-/

/-- All nonzero directed contact distances from one anchor. -/
def contactAnchorDistances {n : ℕ} (S : Finset (ZMod n)) (a : ZMod n) : Finset ℕ :=
  (S.erase a).image (fun b => (b - a).val)

/-- The union of the proper directed distance sets of all contacts. -/
def contactAllDistances {n : ℕ} (S : Finset (ZMod n)) : Finset ℕ :=
  S.biUnion (contactAnchorDistances S)

private theorem contactDistances_bounds {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) {d : ℕ} (hd : d ∈ contactAllDistances S) :
    0 < d ∧ d < n := by
  obtain ⟨a, ha, hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1
  exact ⟨ZMod.val_pos.mpr hba, ZMod.val_lt _⟩

private theorem contactDistances_reflect {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) {d : ℕ} (hd : d ∈ contactAllDistances S) :
    n - d ∈ contactAllDistances S := by
  obtain ⟨a, ha, hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1
  let : NeZero (b - a) := ⟨hba⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨b, (Finset.mem_erase.mp hb).2, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩, ?_⟩
  rw [show a - b = -(b - a) by abel, ZMod.val_neg_of_ne_zero]

private theorem contactDistances_anchor_card {n k : ℕ} [NeZero n]
    (S : Finset (ZMod n)) (a : ZMod n) (ha : a ∈ S)
    (hsize : S.card = 2 * k - 1) (hk : 2 ≤ k) :
    (contactAnchorDistances S a).card = 2 * k - 2 := by
  have hcard : (contactAnchorDistances S a).card = (S.erase a).card := by
    apply Finset.card_image_of_injective
    intro b c h
    have hsub : b - a = c - a := ZMod.val_injective n h
    have hadd := congrArg (fun z : ZMod n => z + a) hsub
    simpa only [sub_add_cancel] using hadd
  have herase := Finset.card_erase_add_one ha
  omega

private theorem contactOffsets_card_plus_one (P O : Finset ℕ) {t u : ℕ}
    (hP : P.Nonempty) (htu : t < u)
    (ht : ∀ d ∈ P, d + t ∈ O) (hu : ∀ d ∈ P, d + u ∈ O) :
    P.card + 1 ≤ O.card := by
  let m := P.max' hP
  have hm : m ∈ P := P.max'_mem hP
  let X := P.image (fun d => d + t)
  have hXcard : X.card = P.card := Finset.card_image_of_injective P (by
    intro d e heq
    change d + t = e + t at heq
    omega)
  have hnot : m + u ∉ X := by
    intro hn
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hn
    have hle : d ≤ m := P.le_max' d hd
    change d + t = m + u at heq
    omega
  have hsub : insert (m + u) X ⊆ O := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hu m hm
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      exact ht e he
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, hXcard] at hcard
  exact hcard

/-- If an odd n-cycle has 2k−1 contacts and two distinct offsets of the same
parity, at most k supplied odd cycle lengths force every anchor to see the
entire proper distance set. Each parity class has exactly k−1 values.

`hcycles` is the sole numerical cycle-length contract: every proper directed
contact arc plus either offset belongs to O whenever the resulting sum is odd.
Actual simple-cycle constructions must establish this input separately. -/
theorem contact_distance_invariance {n k t u : ℕ}
    (S : Finset (ZMod n)) (O : Finset ℕ)
    (hn : Odd n) (hk : 2 ≤ k) (hsize : S.card = 2 * k - 1)
    (htune : t ≠ u) (htuparity : t % 2 = u % 2) (hO : O.card ≤ k)
    (hcycles : ∀ d ∈ contactAllDistances S, ∀ q ∈ ({t, u} : Finset ℕ),
      Odd (d + q) → d + q ∈ O) :
    (∀ a ∈ S, contactAnchorDistances S a = contactAllDistances S) ∧
      ((contactAllDistances S).filter Odd).card = k - 1 ∧
      ((contactAllDistances S).filter Even).card = k - 1 := by
  classical
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hnne : n ≠ 0 := by omega
  let : NeZero n := ⟨hnne⟩
  let A := contactAllDistances S
  let E := A.filter (fun d => d % 2 = 0)
  let U := A.filter (fun d => d % 2 = 1)
  let P := A.filter (fun d => d % 2 ≠ t % 2)
  have hbounds : ∀ d ∈ A, 0 < d ∧ d < n := fun d hd => contactDistances_bounds S hd
  have hreflect : ∀ d ∈ A, n - d ∈ A := fun d hd => contactDistances_reflect S hd
  have hreflect_card (p : ℕ) (hp : p ≤ 1) :
      (A.filter (fun d => d % 2 = p)).card ≤
        (A.filter (fun d => d % 2 = 1 - p)).card := by
    apply Finset.card_le_card_of_injOn (fun d => n - d)
    · intro d hd
      obtain ⟨hdA, hdp⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨hreflect d hdA, ?_⟩
      have hdlt := (hbounds d hdA).2
      change (n - d) % 2 = 1 - p
      omega
    · intro d hd e he heq
      have hdlt := (hbounds d (Finset.mem_filter.mp hd).1).2
      have helt := (hbounds e (Finset.mem_filter.mp he).1).2
      change n - d = n - e at heq
      omega
  have hE_U : E.card = U.card := by
    apply Nat.le_antisymm
    · exact hreflect_card 0 (by omega)
    · exact hreflect_card 1 (by omega)
  have hshift_t : ∀ d ∈ P, d + t ∈ O := by
    intro d hd
    obtain ⟨hdA, hdp⟩ := Finset.mem_filter.mp hd
    apply hcycles d hdA t (by simp)
    apply Nat.odd_iff.mpr
    omega
  have hshift_u : ∀ d ∈ P, d + u ∈ O := by
    intro d hd
    obtain ⟨hdA, hdp⟩ := Finset.mem_filter.mp hd
    apply hcycles d hdA u (by simp)
    apply Nat.odd_iff.mpr
    omega
  have hPbound : P.card ≤ k - 1 := by
    by_contra hfail
    have hP : P.Nonempty := Finset.card_pos.mp (by omega)
    have hcount : P.card + 1 ≤ O.card := by
      by_cases htu : t < u
      · exact contactOffsets_card_plus_one P O hP htu hshift_t hshift_u
      · exact contactOffsets_card_plus_one P O hP (by omega) hshift_u hshift_t
    omega
  have hEbound : E.card ≤ k - 1 := by
    by_cases htzero : t % 2 = 0
    · have hPU : P = U := by
        ext d
        simp only [P, U, Finset.mem_filter]
        constructor <;> rintro ⟨hA, hm⟩ <;> exact ⟨hA, by omega⟩
      rw [hPU] at hPbound
      omega
    · have hPE : P = E := by
        ext d
        simp only [P, E, Finset.mem_filter]
        constructor <;> rintro ⟨hA, hm⟩ <;> exact ⟨hA, by omega⟩
      simpa only [hPE] using hPbound
  have hUbound : U.card ≤ k - 1 := by omega
  have hnot : A.filter (fun d => ¬ d % 2 = 0) = U := by
    ext d
    simp only [U, Finset.mem_filter]
    constructor <;> rintro ⟨hA, hm⟩ <;> exact ⟨hA, by omega⟩
  have hpart : E.card + U.card = A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (fun d => d % 2 = 0)
    simpa only [hnot, E] using h
  have hAupper : A.card ≤ 2 * k - 2 := by omega
  have hanchor : ∀ a ∈ S, contactAnchorDistances S a = A := by
    intro a ha
    have hsub : contactAnchorDistances S a ⊆ A := by
      intro d hd
      exact Finset.mem_biUnion.mpr ⟨a, ha, hd⟩
    have hcard := contactDistances_anchor_card S a ha hsize hk
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hSnonempty
  have hAcard : A.card = 2 * k - 2 := by
    rw [← hanchor a ha]
    exact contactDistances_anchor_card S a ha hsize hk
  have hEexact : E.card = k - 1 := by omega
  have hUexact : U.card = k - 1 := by omega
  refine ⟨hanchor, ?_, ?_⟩
  · simpa only [A, U, Nat.odd_iff] using hUexact
  · simpa only [A, E, Nat.even_iff] using hEexact

/-! ## Divisibility of contact gaps

Minimum-distance divisibility for a finite numerical contact-distance set.
The positive-difference and complement closures are explicit assumptions.
Their derivation from contact-distance invariance in an actual cycle is a
separate bridge; this module does not infer graph paths or cycle memberships.
-/

/-- A positive finite distance set closed under positive differences and
complements has a minimum dividing every distance and the ambient length.
For an odd ambient length, this minimum is odd; every even member is at least
twice the minimum. -/
theorem contact_gap_divisibility {n : ℕ} (D : Finset ℕ) (hD : D.Nonempty)
    (hpos : ∀ e ∈ D, 0 < e) (hbound : ∀ e ∈ D, e < n)
    (hdiff : ∀ d ∈ D, ∀ e ∈ D, d < e → e - d ∈ D)
    (hreflect : ∀ e ∈ D, n - e ∈ D) (hn : Odd n) :
    let d := D.min' hD
    0 < d ∧ d ∣ n ∧ Odd d ∧ (∀ e ∈ D, d ∣ e) ∧
      (∀ e ∈ D, Even e → 2 * d ≤ e) := by
  let d := D.min' hD
  have hdmem : d ∈ D := D.min'_mem hD
  have hdpos : 0 < d := hpos d hdmem
  have hall : ∀ e ∈ D, d ∣ e := by
    intro e
    induction e using Nat.strong_induction_on with
    | h e ih =>
      intro he
      have hdle : d ≤ e := D.min'_le e he
      by_cases hde : d = e
      · rw [← hde]
      · have hlt : d < e := by omega
        have hsub : e - d ∈ D := hdiff d hdmem e he hlt
        have hsmall : e - d < e := Nat.sub_lt (hpos e he) hdpos
        have hdiv : d ∣ e - d := ih (e - d) hsmall hsub
        rw [show e = (e - d) + d by omega]
        exact dvd_add hdiv (dvd_refl d)
  have hddivn : d ∣ n := by
    have hnsub : n - d ∈ D := hreflect d hdmem
    have hdlt : d < n := hbound d hdmem
    rw [show n = (n - d) + d by omega]
    exact dvd_add (hall (n - d) hnsub) (dvd_refl d)
  have hdodd : Odd d := by
    apply Nat.odd_iff.mpr
    by_contra hnot
    have hdmod : d % 2 = 0 := by omega
    obtain ⟨q, hq⟩ := hddivn
    have hnzero : n % 2 = 0 := by
      rw [hq, Nat.mul_mod, hdmod]
      simp
    have hnone : n % 2 = 1 := Nat.odd_iff.mp hn
    omega
  have heven : ∀ e ∈ D, Even e → 2 * d ≤ e := by
    intro e he hep
    obtain ⟨q, hq⟩ := hall e he
    have hqzero : q ≠ 0 := by
      intro hzero
      have hepos := hpos e he
      simp [hq, hzero] at hepos
    have hqone : q ≠ 1 := by
      intro hone
      have hdeven : Even d := by simpa only [hq, hone, Nat.mul_one] using hep
      have hdzero : d % 2 = 0 := Nat.even_iff.mp hdeven
      have hdone : d % 2 = 1 := Nat.odd_iff.mp hdodd
      omega
    have hqge : 2 ≤ q := by omega
    calc
      2 * d = d * 2 := Nat.mul_comm _ _
      _ ≤ d * q := Nat.mul_le_mul_left d hqge
      _ = e := hq.symm
  exact ⟨hdpos, hddivn, hdodd, hall, heven⟩

/-! ## Structure of contact gaps -/

/-! Bridge from proved anchor-distance invariance to minimum-distance
divisibility, with reflection and positive-difference closure for actual
`ZMod` contact distances. -/

theorem contact_structure_bounds {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) {d : ℕ} (hd : d ∈ contactAllDistances S) :
    0 < d ∧ d < n := by
  obtain ⟨a, ha, hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1
  exact ⟨ZMod.val_pos.mpr hba, ZMod.val_lt _⟩

theorem contact_structure_reflect {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) {d : ℕ} (hd : d ∈ contactAllDistances S) :
    n - d ∈ contactAllDistances S := by
  obtain ⟨a, ha, hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1
  let : NeZero (b - a) := ⟨hba⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨b, (Finset.mem_erase.mp hb).2, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩, ?_⟩
  rw [show a - b = -(b - a) by abel, ZMod.val_neg_of_ne_zero]

theorem contact_structure_diff {n : ℕ} [NeZero n]
    (S : Finset (ZMod n))
    (hinvariant : ∀ a ∈ S, contactAnchorDistances S a = contactAllDistances S)
    {d e : ℕ} (hd : d ∈ contactAllDistances S) (he : e ∈ contactAllDistances S)
    (hde : d < e) : e - d ∈ contactAllDistances S := by
  obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.mp hd
  have hea : e ∈ contactAnchorDistances S a := by
    rw [hinvariant a ha]
    exact he
  obtain ⟨bd, hbd, hbdval⟩ := Finset.mem_image.mp hda
  obtain ⟨be, hbe, hbeval⟩ := Finset.mem_image.mp hea
  have hbe_ne_bd : be ≠ bd := by
    intro heq
    subst be
    omega
  have hval : (be - bd).val = e - d := by
    rw [show be - bd = (be - a) - (bd - a) by abel]
    rw [ZMod.val_sub (show (bd - a).val ≤ (be - a).val by omega), hbdval, hbeval]
  apply Finset.mem_biUnion.mpr
  refine ⟨bd, (Finset.mem_erase.mp hbd).2, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨be, Finset.mem_erase.mpr ⟨hbe_ne_bd, (Finset.mem_erase.mp hbe).2⟩, hval⟩

theorem contact_odd_arc_has_outside_contact {n d : ℕ} [NeZero n]
    (S : Finset (ZMod n)) (hn : Odd n) (hd : d ∈ contactAllDistances S)
    (hdodd : Odd d) (hminimum : ∀ e ∈ contactAllDistances S, d ≤ e)
    (hinvariant : ∀ a ∈ S, contactAnchorDistances S a = contactAllDistances S)
    {a : ZMod n} (ha : a ∈ S) {δ : ℕ}
    (hδ : δ ∈ contactAnchorDistances S a) (hδodd : Odd δ) :
    ∃ b, b ∈ S ∧ b ≠ a ∧ δ < (b - a).val := by
  have hδglobal : δ ∈ contactAllDistances S := by
    rw [← hinvariant a ha]
    exact hδ
  have hδlt := (contact_structure_bounds S hδglobal).2
  have hdlt := (contact_structure_bounds S hd).2
  have hcomplement := contact_structure_reflect S hδglobal
  have hmin := hminimum (n - δ) hcomplement
  have hnmod := Nat.odd_iff.mp hn
  have hdmod := Nat.odd_iff.mp hdodd
  have hδmod := Nat.odd_iff.mp hδodd
  have hstrict : δ < n - d := by omega
  have hanchor : n - d ∈ contactAnchorDistances S a := by
    rw [hinvariant a ha]
    exact contact_structure_reflect S hd
  obtain ⟨b, hb, hval⟩ := Finset.mem_image.mp hanchor
  refine ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1, ?_⟩
  omega

theorem contact_gap_structure {n : ℕ} (S : Finset (ZMod n))
    (hn : Odd n) (hD : (contactAllDistances S).Nonempty)
    (hinvariant : ∀ a ∈ S, contactAnchorDistances S a = contactAllDistances S) :
    ∃ d, d ∈ contactAllDistances S ∧
      (∀ e ∈ contactAllDistances S, d ≤ e) ∧
      0 < d ∧ d ∣ n ∧ Odd d ∧
      (∀ e ∈ contactAllDistances S, d ∣ e) ∧
      (∀ e ∈ contactAllDistances S, Even e → 2 * d ≤ e) := by
  have hnne : n ≠ 0 := by
    have hnmod := Nat.odd_iff.mp hn
    omega
  let : NeZero n := ⟨hnne⟩
  let D := contactAllDistances S
  have hpos : ∀ e ∈ D, 0 < e := fun e he => (contact_structure_bounds S he).1
  have hbound : ∀ e ∈ D, e < n := fun e he => (contact_structure_bounds S he).2
  have hdiff : ∀ d ∈ D, ∀ e ∈ D, d < e → e - d ∈ D := by
    intro d hd e he hde
    exact contact_structure_diff S hinvariant hd he hde
  have hreflect : ∀ e ∈ D, n - e ∈ D := fun e he => contact_structure_reflect S he
  have hdiv := contact_gap_divisibility D hD hpos hbound hdiff hreflect hn
  refine ⟨D.min' hD, D.min'_mem hD, ?_, hdiv⟩
  intro e he
  exact D.min'_le e he

/-! ## Fan arithmetic -/

/-- Signed integer differences between two finite sets. -/
def signedDifferences (A B : Finset ℤ) : Finset ℤ :=
  (A.product B).image (fun ij => ij.1 - ij.2)

/-- Membership characterization for cross-module consumers. -/
theorem mem_signedDifferences {A B : Finset ℤ} {z : ℤ} :
    z ∈ signedDifferences A B ↔ ∃ s t, s ∈ A ∧ t ∈ B ∧ z = s - t := by
  simp [signedDifferences, Finset.mem_image, Finset.mem_product]
  tauto

/-- The elementary integer sumset bound, proved by joining two monotone chains
at the difference of the two maxima. -/
theorem card_signedDifferences_ge (A B : Finset ℤ)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card ≤ (signedDifferences A B).card + 1 := by
  classical
  let a := A.max' ha
  let b := B.max' hb
  have ham : a ∈ A := A.max'_mem ha
  have hbm : b ∈ B := B.max'_mem hb
  let U := A.image (fun x => x - b)
  let W := (B.erase b).image (fun y => a - y)
  have hU : U.card = A.card := Finset.card_image_of_injective A (by
    intro x y h
    exact sub_left_injective h)
  have hW : W.card = (B.erase b).card :=
    Finset.card_image_of_injective _ (by
      intro x y h
      exact sub_right_injective h)
  have hd : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro z hzU hzW
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hzU
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hzW
    have hxle : x ≤ a := A.le_max' x hx
    have hyle : y ≤ b := B.le_max' y (Finset.mem_erase.mp hy).2
    have hyne : y ≠ b := (Finset.mem_erase.mp hy).1
    omega
  have hsub : U ∪ W ⊆ signedDifferences A B := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hbm⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr
        ⟨(a, y), Finset.mem_product.mpr ⟨ham, (Finset.mem_erase.mp hy).2⟩, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hU, hW] at hle
  have herase := Finset.card_erase_add_one hbm
  omega

/-- Taking natural absolute values identifies at most two integers. -/
theorem card_le_two_mul_card_natAbs_image (X : Finset ℤ) :
    X.card ≤ 2 * (X.image Int.natAbs).card := by
  classical
  let P := X.filter (fun x => 0 ≤ x)
  let N := X.filter (fun x => x < 0)
  have hP : Set.InjOn Int.natAbs P := by
    intro x hx y hy heq
    have hxpos := (Finset.mem_filter.mp hx).2
    have hypos := (Finset.mem_filter.mp hy).2
    rcases Int.natAbs_eq_natAbs_iff.mp heq with heq | heq
    · exact heq
    · omega
  have hN : Set.InjOn Int.natAbs N := by
    intro x hx y hy heq
    have hxneg := (Finset.mem_filter.mp hx).2
    have hyneg := (Finset.mem_filter.mp hy).2
    rcases Int.natAbs_eq_natAbs_iff.mp heq with heq | heq
    · exact heq
    · omega
  have hPi : P.image Int.natAbs ⊆ X.image Int.natAbs :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hNi : N.image Int.natAbs ⊆ X.image Int.natAbs :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hp := Finset.card_le_card hPi
  have hn := Finset.card_le_card hNi
  rw [Finset.card_image_of_injOn hP] at hp
  rw [Finset.card_image_of_injOn hN] at hn
  have hparts : P.card + N.card = X.card := by
    simpa only [P, N, not_le] using
      (Finset.card_filter_add_card_filter_not (s := X) (fun x => 0 ≤ x))
  omega

/-- An absolute value occurring with only one sign improves the folding bound
by one. -/
theorem card_lt_two_mul_card_natAbs_image_of_unpaired_neg (X : Finset ℤ) (L : ℕ)
    (hneg : -(L : ℤ) ∈ X) (hpos : (L : ℤ) ∉ X) :
    X.card < 2 * (X.image Int.natAbs).card := by
  classical
  have hLmem : L ∈ X.image Int.natAbs := by
    exact Finset.mem_image.mpr ⟨-(L : ℤ), hneg, by simp⟩
  have heq : (X.erase (-(L : ℤ))).image Int.natAbs =
      (X.image Int.natAbs).erase L := by
    ext n
    constructor
    · intro hn
      obtain ⟨x, hx, hxn⟩ := Finset.mem_image.mp hn
      obtain ⟨hxne, hx⟩ := Finset.mem_erase.mp hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_image.mpr ⟨x, hx, hxn⟩⟩
      intro hnL
      have habs : x.natAbs = (L : ℤ).natAbs := by simpa [hnL] using hxn
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact hpos (h ▸ hx)
      · exact hxne h
    · intro hn
      obtain ⟨hnne, hn⟩ := Finset.mem_erase.mp hn
      obtain ⟨x, hx, hxn⟩ := Finset.mem_image.mp hn
      apply Finset.mem_image.mpr
      refine ⟨x, Finset.mem_erase.mpr ⟨?_, hx⟩, hxn⟩
      intro hxneg
      subst x
      have hnL : L = n := by simpa using hxn
      exact hnne hnL.symm
  have hweak := card_le_two_mul_card_natAbs_image (X.erase (-(L : ℤ)))
  rw [heq] at hweak
  have hxcard := Finset.card_erase_add_one hneg
  have habscard := Finset.card_erase_add_one hLmem
  omega

/-- Positive odd differences of elements of a finite natural-number set. -/
def oddPositiveDifferences (S : Finset ℕ) : Finset ℕ :=
  ((S.product S).filter (fun ij => ij.1 < ij.2 ∧ Odd (ij.2 - ij.1))).image
    (fun ij => ij.2 - ij.1)

/-- Membership characterization for cross-module consumers. -/
theorem mem_oddPositiveDifferences {S : Finset ℕ} {d : ℕ} :
    d ∈ oddPositiveDifferences S ↔
      ∃ i j : ℕ, (i ∈ S ∧ j ∈ S ∧ i < j ∧ Odd (j - i)) ∧ d = j - i := by
  rw [oddPositiveDifferences, Finset.mem_image]
  constructor
  · rintro ⟨a, hab, rfl⟩
    have hprod : a ∈ S.product S := (Finset.mem_filter.mp hab).1
    have hfilter : a.1 < a.2 ∧ Odd (a.2 - a.1) := (Finset.mem_filter.mp hab).2
    obtain ⟨hlt, hodd⟩ := hfilter
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    exact ⟨a.1, a.2, ⟨ha, hb, hlt, hodd⟩, rfl⟩
  · rintro ⟨i, j, ha, hb, hlt, hodd, rfl⟩
    refine ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha.1, ha.2.1⟩, ha.2.2.1, ha.2.2.2⟩

/-- Absolute differences between an even and an odd element are positive odd
differences in the order used by `oddPositiveDifferences`. -/
theorem natAbs_image_signedDifferences_subset_oddPositiveDifferences (S : Finset ℕ) :
    (signedDifferences ((S.filter Even).image (fun x : ℕ => (x : ℤ)))
      ((S.filter Odd).image (fun x : ℕ => (x : ℤ)))).image Int.natAbs ⊆
    oddPositiveDifferences S := by
  classical
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨heS, he⟩ := Finset.mem_filter.mp he
  obtain ⟨hoS, ho⟩ := Finset.mem_filter.mp ho
  have hne : e ≠ o := by
    intro h
    subst o
    exact (Nat.not_even_iff_odd.mpr ho) he
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hodd : Odd (o - e) := (Nat.odd_sub hlt.le).mpr (iff_of_true ho he)
    exact Finset.mem_image.mpr ⟨(e, o),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heS, hoS⟩, hlt, hodd⟩,
      (Int.natAbs_natCast_sub_natCast_of_le hlt.le).symm⟩
  · have hodd : Odd (e - o) := (Nat.odd_sub' hlt.le).mpr (iff_of_true ho he)
    exact Finset.mem_image.mpr ⟨(o, e),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hoS, heS⟩, hlt, hodd⟩,
      (Int.natAbs_natCast_sub_natCast_of_ge hlt.le).symm⟩

/-- Every natural-number set of at least `2*k+1` elements containing both
parities has at least `k` distinct positive odd differences. -/
theorem card_oddPositiveDifferences_ge (S : Finset ℕ) (k : ℕ)
    (he : (S.filter Even).Nonempty) (ho : (S.filter Odd).Nonempty)
    (hsize : 2 * k + 1 ≤ S.card) :
    k ≤ (oddPositiveDifferences S).card := by
  classical
  let E := S.filter Even
  let O := S.filter Odd
  let A := E.image (fun x : ℕ => (x : ℤ))
  let B := O.image (fun x : ℕ => (x : ℤ))
  have ha : A.Nonempty := he.image _
  have hb : B.Nonempty := ho.image _
  have hAc : A.card = E.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hBc : B.card = O.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hpart : E.card + O.card = S.card := by
    simpa only [E, O, Nat.not_even_iff_odd] using
      (Finset.card_filter_add_card_filter_not (s := S) Even)
  have hdiff := card_signedDifferences_ge A B ha hb
  rw [hAc, hBc, hpart] at hdiff
  have habs := card_le_two_mul_card_natAbs_image (signedDifferences A B)
  have hcard := Finset.card_le_card
    (natAbs_image_signedDifferences_subset_oddPositiveDifferences S)
  change ((signedDifferences A B).image Int.natAbs).card ≤ _ at hcard
  omega

/-- If a set ranges from zero to an odd maximum, the unmatched extreme signed
difference supplies one more positive odd difference. -/
theorem card_oddPositiveDifferences_ge_of_odd_endpoints (S : Finset ℕ) (k L : ℕ)
    (h0 : 0 ∈ S) (hL : L ∈ S) (hOdd : Odd L)
    (hmax : ∀ x ∈ S, x ≤ L) (hsize : 2 * k + 1 ≤ S.card) :
    k + 1 ≤ (oddPositiveDifferences S).card := by
  classical
  let E := S.filter Even
  let O := S.filter Odd
  let A := E.image (fun x : ℕ => (x : ℤ))
  let B := O.image (fun x : ℕ => (x : ℤ))
  have hAm : (0 : ℤ) ∈ A :=
    Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨h0, by simp⟩, rfl⟩
  have hBm : (L : ℤ) ∈ B :=
    Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hOdd⟩, rfl⟩
  have hAc : A.card = E.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hBc : B.card = O.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hpart : E.card + O.card = S.card := by
    simpa only [E, O, Nat.not_even_iff_odd] using
      (Finset.card_filter_add_card_filter_not (s := S) Even)
  have hdiff := card_signedDifferences_ge A B ⟨0, hAm⟩ ⟨L, hBm⟩
  rw [hAc, hBc, hpart] at hdiff
  have hneg : -(L : ℤ) ∈ signedDifferences A B := by
    apply Finset.mem_image.mpr
    exact ⟨(0, L), Finset.mem_product.mpr ⟨hAm, hBm⟩, by simp⟩
  have hpos : (L : ℤ) ∉ signedDifferences A B := by
    intro h
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨heS, _⟩ := Finset.mem_filter.mp he
    obtain ⟨_, ho⟩ := Finset.mem_filter.mp ho
    have hemax := hmax e heS
    have hopos : 0 < o := ho.pos
    change (e : ℤ) - (o : ℤ) = L at heq
    omega
  have habs := card_lt_two_mul_card_natAbs_image_of_unpaired_neg
    (signedDifferences A B) L hneg hpos
  have hcard := Finset.card_le_card
    (natAbs_image_signedDifferences_subset_oddPositiveDifferences S)
  change ((signedDifferences A B).image Int.natAbs).card ≤ _ at hcard
  omega

/-! ## Fan rigidity arithmetic -/

/-- Two injective odd-length maps force the endpoint gap to occur. The inputs
are natural numbers; no graph-theoretic assertion is assumed implicitly. -/
theorem fan_numeric_gap (n k : ℕ) (D L : Finset ℕ)
    (hrange : ∀ d ∈ D, 0 < d ∧ d < n)
    (hcard : 2 * k ≤ D.card) (hn : n ∈ L) (hL : L.card ≤ k)
    (hodd : ∀ d ∈ D, Odd d → d + 2 ∈ L)
    (heven : ∀ d ∈ D, Even d → n - d + 2 ∈ L) :
    D.card = 2 * k ∧ n - 2 ∈ D := by
  classical
  let E := D.filter Even
  let O := D.filter Odd
  have hpart : E.card + O.card = D.card := by
    simpa only [E, O, Nat.not_even_iff_odd] using
      (Finset.card_filter_add_card_filter_not (s := D) Even)
  have hEs : E.image (fun d => n - d + 2) ⊆ L := by
    intro l hl
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
    exact heven d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have hEi : Set.InjOn (fun d => n - d + 2) E := by
    intro d hd e he hde
    have hdlt := (hrange d (Finset.mem_filter.mp hd).1).2
    have helt := (hrange e (Finset.mem_filter.mp he).1).2
    change n - d + 2 = n - e + 2 at hde
    omega
  have hEc : E.card ≤ k := by
    have h := Finset.card_le_card hEs
    rw [Finset.card_image_of_injOn hEi] at h
    omega
  have hOs : O.image (fun d => d + 2) ⊆ L := by
    intro l hl
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
    exact hodd d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have hOi : Function.Injective (fun d : ℕ => d + 2) := by
    intro d e h
    exact Nat.add_right_cancel h
  have hOc : O.card ≤ k := by
    have h := Finset.card_le_card hOs
    rw [Finset.card_image_of_injective O hOi] at h
    omega
  have hOk : O.card = k := by omega
  have hOeq : O.image (fun d => d + 2) = L := by
    apply Finset.eq_of_subset_of_card_le hOs
    rw [Finset.card_image_of_injective O hOi, hOk]
    exact hL
  have hnO : n ∈ O.image (fun d => d + 2) := hOeq.symm ▸ hn
  obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hnO
  have hdD := (Finset.mem_filter.mp hd).1
  have hdne : d = n - 2 := by omega
  exact ⟨by omega, hdne ▸ hdD⟩

/-- On an odd cyclic group, a nonempty finite set closed under subtracting two
contains every residue. -/
theorem zmod_eq_univ_of_closed_sub_two (n : ℕ) [NeZero n] (hodd : Odd n)
    (S : Finset (ZMod n)) (hne : S.Nonempty)
    (hclosed : ∀ a ∈ S, a - 2 ∈ S) : S = Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := hne
  have horbit : ∀ t : ℕ, a - (t : ZMod n) * 2 ∈ S := by
    intro t
    induction t with
    | zero => simpa using ha
    | succ t ih =>
      have h := hclosed _ ih
      have heq : a - ((t + 1 : ℕ) : ZMod n) * 2 =
          (a - (t : ZMod n) * 2) - 2 := by
        push_cast
        ring
      exact heq ▸ h
  apply Finset.eq_univ_of_forall
  intro b
  let x := (a - b).val
  have hxcast : (x : ZMod n) = a - b := ZMod.natCast_zmod_val _
  have hrepr : ∃ t : ℕ, (t : ZMod n) * 2 = (x : ZMod n) := by
    by_cases hx : Even x
    · obtain ⟨t, ht⟩ := hx
      refine ⟨t, ?_⟩
      rw [ht]
      push_cast
      ring
    · obtain ⟨p, hp⟩ := Nat.not_even_iff_odd.mp hx
      obtain ⟨q, hq⟩ := hodd
      let t := p + q + 1
      have ht : x + n = t + t := by dsimp [t]; omega
      have hcast := congrArg (fun z : ℕ => (z : ZMod n)) ht
      push_cast at hcast
      rw [ZMod.natCast_self, add_zero] at hcast
      refine ⟨t, ?_⟩
      rw [hcast]
      ring
  obtain ⟨t, ht⟩ := hrepr
  have heq : a - (t : ZMod n) * 2 = b := by
    rw [ht, hxcast]
    ring
  exact heq ▸ horbit t

/-- Proper cyclic forward distances from a fixed residue to the other members
of a set. -/
def cyclicForwardDistances (n : ℕ) (S : Finset (ZMod n)) (a : ZMod n) : Finset ℕ :=
  (S.erase a).image (fun b => (b - a).val)

/-- Numeric rigidity for spokes from an exterior vertex to an odd cycle.
The two length-oracle hypotheses must be supplied by actual graph cycles. -/
theorem odd_cyclic_fan_rigidity (n k : ℕ) [NeZero n] (hodd : Odd n)
    (S : Finset (ZMod n)) (L : Finset ℕ)
    (hsize : 2 * k + 1 ≤ S.card) (hn : n ∈ L) (hL : L.card ≤ k)
    (hforward : ∀ a ∈ S, ∀ b ∈ S, b ≠ a →
      Odd (b - a).val → (b - a).val + 2 ∈ L)
    (hbackward : ∀ a ∈ S, ∀ b ∈ S, b ≠ a →
      Even (b - a).val → n - (b - a).val + 2 ∈ L) :
    S = Finset.univ ∧ n = 2 * k + 1 := by
  classical
  have hcalc (a : ZMod n) (ha : a ∈ S) :
      S.card = 2 * k + 1 ∧ a - 2 ∈ S := by
    let D := cyclicForwardDistances n S a
    have hi : Function.Injective (fun b : ZMod n => (b - a).val) := by
      intro b c h
      exact sub_left_injective (ZMod.val_injective n h)
    have hDc : D.card = (S.erase a).card := Finset.card_image_of_injective _ hi
    have hSc := Finset.card_erase_add_one ha
    have hrange : ∀ d ∈ D, 0 < d ∧ d < n := by
      intro d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      have hba := (Finset.mem_erase.mp hb).1
      have hz : (b - a).val ≠ 0 := by
        intro h
        have hzero : b - a = 0 := ZMod.val_injective n (by simpa using h)
        exact hba (sub_eq_zero.mp hzero)
      exact ⟨Nat.pos_of_ne_zero hz, ZMod.val_lt _⟩
    have hDsize : 2 * k ≤ D.card := by omega
    have ho : ∀ d ∈ D, Odd d → d + 2 ∈ L := by
      intro d hd hod
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
      exact hforward a ha b hb hba hod
    have he : ∀ d ∈ D, Even d → n - d + 2 ∈ L := by
      intro d hd hed
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
      exact hbackward a ha b hb hba hed
    obtain ⟨hDcard, hgap⟩ := fan_numeric_gap n k D L hrange hDsize hn hL ho he
    have hn2 : 2 ≤ n := by
      have h := (hrange (n - 2) hgap).1
      omega
    obtain ⟨b, hb, hval⟩ := Finset.mem_image.mp hgap
    have hcast := ZMod.natCast_zmod_val (b - a)
    rw [hval, Nat.cast_sub hn2, ZMod.natCast_self, zero_sub] at hcast
    have heq : b = a - 2 := by
      linear_combination -hcast
    exact ⟨by omega, heq ▸ (Finset.mem_erase.mp hb).2⟩
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have hfull : S = Finset.univ :=
    zmod_eq_univ_of_closed_sub_two n hodd S hnonempty (fun a ha => (hcalc a ha).2)
  obtain ⟨a, ha⟩ := hnonempty
  have hcard := (hcalc a ha).1
  rw [hfull, Finset.card_univ, ZMod.card] at hcard
  exact ⟨hfull, hcard⟩

/-! ## Cycle-length sets

Definitions `cycleLengths` and `oddCycleLengths` follow the Apache-2.0
Formal Conjectures Authors' Circumference.lean (2026) and are restated here so
that the package compiles on its pinned toolchain.
-/

open _root_.SimpleGraph in
def _root_.SimpleGraph.cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

open _root_.SimpleGraph in
def _root_.SimpleGraph.oddCycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m ∈ G.cycleLengths | Odd m}

section

variable {V : Type*} {G : SimpleGraph V}

/-- Public membership interface for the package-local odd-cycle-length set. -/
theorem mem_cycleLengths {n : ℕ} (h : n ∈ G.cycleLengths) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n := h

/-- Public membership interface for the package-local cycle-length set. -/
theorem mem_cycleLengths_intro {n : ℕ} {v : V} {p : G.Walk v v}
    (hc : p.IsCycle) (hlen : p.length = n) :
    n ∈ G.cycleLengths := ⟨v, p, hc, hlen⟩

theorem mem_oddCycleLengths_intro {n : ℕ} {v : V} {p : G.Walk v v}
    (hc : p.IsCycle) (hlen : p.length = n) (hodd : Odd n) :
    n ∈ G.oddCycleLengths := by
  exact ⟨⟨v, p, hc, hlen⟩, hodd⟩

/-- Public elimination interface for the package-local odd-cycle-length set. -/
theorem mem_oddCycleLengths_elim {n : ℕ} (h : n ∈ G.oddCycleLengths) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n ∧ Odd n := by
  unfold SimpleGraph.oddCycleLengths SimpleGraph.cycleLengths at h
  obtain ⟨hCycle, hOdd⟩ := h
  obtain ⟨v, p, hp, hlen⟩ := hCycle
  exact ⟨v, p, hp, hlen, hOdd⟩

/-- The properties of a finite normal DFS forest needed by the coloring proof.
They require actual simple graph paths, not merely numerical depth labels. -/
structure NormalDepth {V : Type*} (G : SimpleGraph V) where
  depth : V → ℕ
  edge_ne : ∀ {u v}, G.Adj u v → depth u ≠ depth v
  earlier_injective : ∀ {v u w}, G.Adj u v → G.Adj w v →
    depth u < depth v → depth w < depth v → depth u = depth w → u = w
  back_path : ∀ {u v}, G.Adj u v → depth u < depth v →
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = depth v - depth u

/-! ## Path offsets

Arithmetic classification of the endpoint-chord path lengths in Gyárfás
Lemma 6. This module makes no claim that the numerical paths or cycles exist;
those geometric constructions must be proved separately.

For crossing, distinct internal endpoint chords, the three intervening
segments have positive lengths `a`, `b`, `c`. The four candidate A–B path
lengths are `a+1`, `c+1`, `b+2`, and `a+b+c`.
-/

/-- Offsets obtained from the one-exterior-vertex path and the A–B paths. -/
def pathLengthOffsets (R : Finset ℕ) : Finset ℕ :=
  insert 2 (R.image (fun h => h + 2))

/-! ## Two-connector configurations

Elementary two-path fans, for the structural equality direction of Erdős #58.
All witnesses are actual simple walks with explicitly controlled supports.
-/

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace TwoConnector

/-- Stop a walk at its first visit to a set containing its end vertex. -/
theorem first_hit {a b : V} (p : G.Walk a b) (s : Set V) (hb : b ∈ s) :
    ∃ u ∈ s, ∃ q : G.Walk a u, ∃ r : G.Walk u b,
      p = q.append r ∧ ∀ z, z ∈ q.support → z ∈ s → z = u := by
  classical
  induction p with
  | nil =>
      exact ⟨_, hb, .nil, .nil, rfl, by simp⟩
  | @cons a c b hac p ih =>
      by_cases ha : a ∈ s
      · exact ⟨a, ha, .nil, .cons hac p, rfl, by simp⟩
      · obtain ⟨u, hu, q, r, hqr, hfirst⟩ := ih hb
        refine ⟨u, hu, .cons hac q, r, ?_, ?_⟩
        · simp only [Walk.cons_append, ← hqr]
        · intro z hz hzs
          rcases List.mem_cons.mp hz with hza | hzq
          · exact (ha (hza ▸ hzs)).elim
          · exact hfirst z hzq hzs

/-- The two halves of a simple path meet only at the splitting vertex. -/
theorem split_meet [DecidableEq V] {a b u : V} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) {z : V}
    (hz₁ : z ∈ (p.takeUntil u hu).support)
    (hz₂ : z ∈ (p.dropUntil u hu).support) : z = u := by
  classical
  by_contra hzu
  have hpath : ((p.takeUntil u hu).append (p.dropUntil u hu)).IsPath := by
    simpa only [Walk.take_spec] using hp
  exact hpath.ne_of_mem_support_of_append hzu hz₁ hz₂ rfl

/-- A tripod consists of a stem and two branches, meeting only at the center. -/
structure Tripod (G : SimpleGraph V) (x b₁ b₂ v : V) where
  stem : G.Walk x v
  leg₁ : G.Walk v b₁
  leg₂ : G.Walk v b₂
  stem_path : stem.IsPath
  leg₁_path : leg₁.IsPath
  leg₂_path : leg₂.IsPath
  stem_leg₁ : ∀ z, z ∈ stem.support → z ∈ leg₁.support → z = v
  stem_leg₂ : ∀ z, z ∈ stem.support → z ∈ leg₂.support → z = v
  legs : ∀ z, z ∈ leg₁.support → z ∈ leg₂.support → z = v

theorem tripod_exists (hG : G.Connected) (x b₁ b₂ : V) :
    ∃ v, Nonempty (Tripod G x b₁ b₂ v) := by
  classical
  obtain ⟨p, hp⟩ := (hG b₁ b₂).exists_isPath
  obtain ⟨r, hr⟩ := (hG x b₁).exists_isPath
  obtain ⟨v, hv, q, t, hqt, hfirst⟩ :=
    first_hit r {z | z ∈ p.support} p.start_mem_support
  have hq : q.IsPath := by
    rw [hqt] at hr
    exact hr.of_append_left
  refine ⟨v, ⟨{
    stem := q
    leg₁ := (p.takeUntil v hv).reverse
    leg₂ := p.dropUntil v hv
    stem_path := hq
    leg₁_path := (hp.takeUntil hv).reverse
    leg₂_path := hp.dropUntil hv
    stem_leg₁ := ?_
    stem_leg₂ := ?_
    legs := ?_ }⟩⟩
  · intro z hzq hzp
    simp only [Walk.support_reverse, List.mem_reverse] at hzp
    exact hfirst z hzq (p.support_takeUntil_subset_support hv hzp)
  · intro z hzq hzp
    exact hfirst z hzq (p.support_dropUntil_subset_support hv hzp)
  · intro z hz₁ hz₂
    simp only [Walk.support_reverse, List.mem_reverse] at hz₁
    exact split_meet hp hv hz₁ hz₂

theorem path_avoiding_deleted
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b v : V} (hav : a ≠ v) (hbv : b ≠ v) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ z, z ∈ p.support → z ≠ v := by
  classical
  obtain ⟨p⟩ := hdel v ⟨a, hav⟩ ⟨b, hbv⟩
  let q : G.Walk a b := p.map (Embedding.induce {w | w ≠ v}).toHom
  refine ⟨q.bypass, q.bypass_isPath, ?_⟩
  intro z hz
  have hzq := q.support_bypass_subset_support hz
  change z ∈ (p.map (Embedding.induce {w | w ≠ v}).toHom).support at hzq
  rw [Walk.support_map] at hzq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hzq
  exact u.property

def Tripod.swap {x b₁ b₂ v : V} (T : Tripod G x b₁ b₂ v) : Tripod G x b₂ b₁ v where
  stem := T.stem
  leg₁ := T.leg₂
  leg₂ := T.leg₁
  stem_path := T.stem_path
  leg₁_path := T.leg₂_path
  leg₂_path := T.leg₁_path
  stem_leg₁ := T.stem_leg₂
  stem_leg₂ := T.stem_leg₁
  legs := fun z hz₂ hz₁ => T.legs z hz₁ hz₂

/-- A segment avoiding the tripod except at its two attachments moves its center
strictly toward the root. Repeated vertices in the spliced walks are bypassed. -/
theorem tripod_shift {x b₁ b₂ v w u : V} (T : Tripod G x b₁ b₂ v)
    (hw : w ∈ T.stem.support) (hu : u ∈ T.leg₁.support)
    (hwv : w ≠ v) (huv : u ≠ v) (s : G.Walk w u)
    (hsstem : ∀ z, z ∈ s.support → z ∈ T.stem.support → z = w)
    (hslegs : ∀ z, z ∈ s.support →
      (z ∈ T.leg₁.support ∨ z ∈ T.leg₂.support) → z = u) :
    ∃ U : Tripod G x b₁ b₂ w, U.stem.length < T.stem.length := by
  classical
  have hvpre : v ∉ (T.stem.takeUntil w hw).support :=
    Walk.endpoint_notMem_support_takeUntil T.stem_path hw hwv.symm
  have hvsuffix : v ∉ (T.leg₁.dropUntil u hu).support := by
    intro hv
    have heq := split_meet T.leg₁_path hu (T.leg₁.takeUntil u hu).start_mem_support hv
    exact huv heq.symm
  have hunot₂ : u ∉ T.leg₂.support := by
    intro hu₂
    exact huv (T.legs u hu hu₂)
  let p := T.stem.takeUntil w hw
  let q₁ := (s.append (T.leg₁.dropUntil u hu)).bypass
  let q₂ := ((T.stem.dropUntil w hw).append T.leg₂).bypass
  have hp : p.IsPath := T.stem_path.takeUntil hw
  have hpq₁ : ∀ z, z ∈ p.support → z ∈ q₁.support → z = w := by
    intro z hzp hzq
    have hzstem := T.stem.support_takeUntil_subset_support hw hzp
    rcases (Walk.mem_support_append_iff _ _).mp
        ((s.append (T.leg₁.dropUntil u hu)).support_bypass_subset_support hzq) with hzs | hzleg
    · exact hsstem z hzs hzstem
    · have hz₁ := T.leg₁.support_dropUntil_subset_support hu hzleg
      have hzv := T.stem_leg₁ z hzstem hz₁
      exact (hvsuffix (hzv ▸ hzleg)).elim
  have hpq₂ : ∀ z, z ∈ p.support → z ∈ q₂.support → z = w := by
    intro z hzp hzq
    change z ∈ (T.stem.takeUntil w hw).support at hzp
    rcases (Walk.mem_support_append_iff _ _).mp
        (((T.stem.dropUntil w hw).append T.leg₂).support_bypass_subset_support hzq)
        with hzstem | hzleg
    · exact split_meet T.stem_path hw hzp hzstem
    · have hzv := T.stem_leg₂ z (T.stem.support_takeUntil_subset_support hw hzp) hzleg
      exact (hvpre (hzv ▸ hzp)).elim
  have hq₁q₂ : ∀ z, z ∈ q₁.support → z ∈ q₂.support → z = w := by
    intro z hz₁ hz₂
    rcases (Walk.mem_support_append_iff _ _).mp
        ((s.append (T.leg₁.dropUntil u hu)).support_bypass_subset_support hz₁)
        with hzs | hzleg₁
    · rcases (Walk.mem_support_append_iff _ _).mp
          (((T.stem.dropUntil w hw).append T.leg₂).support_bypass_subset_support hz₂)
          with hzstem | hzleg₂
      · exact hsstem z hzs (T.stem.support_dropUntil_subset_support hw hzstem)
      · have hzu := hslegs z hzs (Or.inr hzleg₂)
        exact (hunot₂ (hzu ▸ hzleg₂)).elim
    · have hzleg := T.leg₁.support_dropUntil_subset_support hu hzleg₁
      rcases (Walk.mem_support_append_iff _ _).mp
          (((T.stem.dropUntil w hw).append T.leg₂).support_bypass_subset_support hz₂)
          with hzstem | hzleg₂
      · have hzv := T.stem_leg₁ z (T.stem.support_dropUntil_subset_support hw hzstem) hzleg
        exact (hvsuffix (hzv ▸ hzleg₁)).elim
      · have hzv := T.legs z hzleg hzleg₂
        exact (hvsuffix (hzv ▸ hzleg₁)).elim
  refine ⟨{
    stem := p
    leg₁ := q₁
    leg₂ := q₂
    stem_path := hp
    leg₁_path := (s.append (T.leg₁.dropUntil u hu)).bypass_isPath
    leg₂_path := ((T.stem.dropUntil w hw).append T.leg₂).bypass_isPath
    stem_leg₁ := hpq₁
    stem_leg₂ := hpq₂
    legs := hq₁q₂ }, ?_⟩
  exact Walk.length_takeUntil_lt_length hw hwv

theorem tripod_shortens_to_leg₁
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x b₁ b₂ v : V} (T : Tripod G x b₁ b₂ v)
    (hvx : v ≠ x) (hbv : b₁ ≠ v) :
    ∃ w, ∃ U : Tripod G x b₁ b₂ w, U.stem.length < T.stem.length := by
  classical
  obtain ⟨r, hr, havoid⟩ := path_avoiding_deleted hdel hvx.symm hbv
  obtain ⟨u, hu, q, l, hq, hfirst⟩ :=
    first_hit r {z | z ∈ T.leg₁.support ∨ z ∈ T.leg₂.support}
      (Or.inl T.leg₁.end_mem_support)
  have hqsub : ∀ z, z ∈ q.support → z ∈ r.support := by
    intro z hz
    rw [hq]
    exact Walk.support_subset_support_append_left _ _ hz
  have huv : u ≠ v := havoid u (hqsub u q.end_mem_support)
  obtain ⟨w, hw, t, k, ht, hstem⟩ :=
    first_hit q.reverse {z | z ∈ T.stem.support} T.stem.start_mem_support
  let s := t.reverse
  have hssub : ∀ z, z ∈ s.support → z ∈ q.support := by
    intro z hz
    have hzt : z ∈ t.support := by
      simpa only [s, Walk.support_reverse, List.mem_reverse] using hz
    have hzq : z ∈ q.reverse.support := by
      rw [ht]
      exact Walk.support_subset_support_append_left _ _ hzt
    simpa only [Walk.support_reverse, List.mem_reverse] using hzq
  have hwv : w ≠ v := havoid w (hqsub w (hssub w s.start_mem_support))
  have hsstem : ∀ z, z ∈ s.support → z ∈ T.stem.support → z = w := by
    intro z hz hs
    apply hstem z _ hs
    simpa only [s, Walk.support_reverse, List.mem_reverse] using hz
  have hslegs : ∀ z, z ∈ s.support →
      (z ∈ T.leg₁.support ∨ z ∈ T.leg₂.support) → z = u := by
    intro z hz hlegs
    exact hfirst z (hssub z hz) hlegs
  rcases hu with hu₁ | hu₂
  · obtain ⟨U, hU⟩ := tripod_shift T hw hu₁ hwv huv s hsstem hslegs
    exact ⟨w, U, hU⟩
  · obtain ⟨U, hU⟩ := tripod_shift T.swap hw hu₂ hwv huv s hsstem
      (fun z hz hlegs => hslegs z hz hlegs.symm)
    exact ⟨w, U.swap, hU⟩

theorem tripod_shortens
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x b₁ b₂ v : V} (T : Tripod G x b₁ b₂ v)
    (hvx : v ≠ x) (hb : b₁ ≠ b₂) :
    ∃ w, ∃ U : Tripod G x b₁ b₂ w, U.stem.length < T.stem.length := by
  by_cases hbv : b₁ = v
  · obtain ⟨w, U, hU⟩ := tripod_shortens_to_leg₁ hdel T.swap hvx (by
      intro hb₂v
      exact hb (hbv.trans hb₂v.symm))
    exact ⟨w, U.swap, hU⟩
  · exact tripod_shortens_to_leg₁ hdel T hvx hbv

end TwoConnector

/-- Two simple paths from a vertex to two distinct targets meet only at their
common starting vertex. The proof uses only connectivity after each deletion. -/
theorem twoFan (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    (x b₁ b₂ : V) (hb : b₁ ≠ b₂) :
    ∃ p₁ : G.Walk x b₁, ∃ p₂ : G.Walk x b₂,
      p₁.IsPath ∧ p₂.IsPath ∧
      ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = x := by
  classical
  obtain ⟨v, ⟨T⟩⟩ := TwoConnector.tripod_exists hG x b₁ b₂
  have hex : ∃ m : ℕ, ∃ v, ∃ T : TwoConnector.Tripod G x b₁ b₂ v,
      T.stem.length = m := ⟨T.stem.length, v, T, rfl⟩
  obtain ⟨v, T, hT⟩ := Nat.find_spec hex
  have hv : v = x := by
    by_contra hvx
    obtain ⟨w, U, hU⟩ := TwoConnector.tripod_shortens hdel T hvx hb
    have hmin := Nat.find_min' hex (show
      ∃ v, ∃ T : TwoConnector.Tripod G x b₁ b₂ v, T.stem.length = U.stem.length
      from ⟨w, U, rfl⟩)
    omega
  subst v
  exact ⟨T.leg₁, T.leg₂, T.leg₁_path, T.leg₂_path, T.legs⟩

namespace TwoConnector

/-- Trim a simple walk so that it visits either endpoint set only at its
corresponding endpoint. The trimmed support is contained in the original one. -/
theorem trim_between_sets {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (A B : Set V) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ a' ∈ A, ∃ b' ∈ B, ∃ q : G.Walk a' b', q.IsPath ∧
      (∀ z, z ∈ q.support → z ∈ p.support) ∧
      (∀ z, z ∈ q.support → z ∈ A → z = a') ∧
      (∀ z, z ∈ q.support → z ∈ B → z = b') := by
  classical
  obtain ⟨b', hb', q, r, hqr, hB⟩ := first_hit p B hb
  have hq : q.IsPath := by
    rw [hqr] at hp
    exact hp.of_append_left
  obtain ⟨a', ha', t, k, htk, hA⟩ := first_hit q.reverse A ha
  have ht : t.IsPath := by
    have hrev := hq.reverse
    rw [htk] at hrev
    exact hrev.of_append_left
  have hsub : ∀ z, z ∈ t.reverse.support → z ∈ q.support := by
    intro z hz
    have hzt : z ∈ t.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hz
    have hzq : z ∈ q.reverse.support := by
      rw [htk]
      exact Walk.support_subset_support_append_left _ _ hzt
    simpa only [Walk.support_reverse, List.mem_reverse] using hzq
  refine ⟨a', ha', b', hb', t.reverse, ht.reverse, ?_, ?_, ?_⟩
  · intro z hz
    rw [hqr]
    exact Walk.support_subset_support_append_left _ _ (hsub z hz)
  · intro z hz hza
    apply hA z _ hza
    simpa only [Walk.support_reverse, List.mem_reverse] using hz
  · intro z hz hzb
    exact hB z (hsub z hz) hzb

/-- Attach a path reaching one branch of a fan to that branch. Its resulting
support is disjoint from the other branch, including the original fan root. -/
theorem attach_fan_leg {x c b₁ b₂ u : V}
    (p₁ : G.Walk x b₁) (p₂ : G.Walk x b₂) (hp₁ : p₁.IsPath)
    (hmeet : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = x)
    (hu : u ∈ p₁.support) (hux : u ≠ x) (q : G.Walk c u)
    (hfirst : ∀ z, z ∈ q.support →
      (z ∈ p₁.support ∨ z ∈ p₂.support) → z = u) :
    ∃ r : G.Walk c b₁, r.IsPath ∧
      ∀ z, z ∈ p₂.support → z ∈ r.support → False := by
  classical
  have hunot : u ∉ p₂.support := fun hu₂ => hux (hmeet u hu hu₂)
  have hxdrop : x ∉ (p₁.dropUntil u hu).support := by
    intro hx
    have heq := split_meet hp₁ hu (p₁.takeUntil u hu).start_mem_support hx
    exact hux heq.symm
  let r := (q.append (p₁.dropUntil u hu)).bypass
  refine ⟨r, (q.append (p₁.dropUntil u hu)).bypass_isPath, ?_⟩
  intro z hz₂ hzr
  rcases (Walk.mem_support_append_iff _ _).mp
      ((q.append (p₁.dropUntil u hu)).support_bypass_subset_support hzr)
      with hzq | hzdrop
  · have hzu := hfirst z hzq (Or.inr hz₂)
    exact hunot (hzu ▸ hz₂)
  · have hz₁ := p₁.support_dropUntil_subset_support hu hzdrop
    have hzx := hmeet z hz₁ hz₂
    exact hxdrop (hzx ▸ hzdrop)

end TwoConnector

/-- Two disjoint sets containing distinct pairs admit two vertex-disjoint
simple connectors. Each connector meets the endpoint sets only at its ends. -/
theorem twoConnectors (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    (A B : Set V) (hAB : Disjoint A B)
    (hA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂)
    (hB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      ∃ p₁ : G.Walk a₁ b₁, ∃ p₂ : G.Walk a₂ b₂,
        p₁.IsPath ∧ p₂.IsPath ∧
        (∀ z, z ∈ p₁.support → z ∈ p₂.support → False) ∧
        (∀ z, z ∈ p₁.support → z ∈ A → z = a₁) ∧
        (∀ z, z ∈ p₁.support → z ∈ B → z = b₁) ∧
        (∀ z, z ∈ p₂.support → z ∈ A → z = a₂) ∧
        (∀ z, z ∈ p₂.support → z ∈ B → z = b₂) := by
  classical
  obtain ⟨a₁, ha₁, a₂, ha₂, haa⟩ := hA
  obtain ⟨b₁, hb₁, b₂, hb₂, hbb⟩ := hB
  obtain ⟨p₁, p₂, hp₁, hp₂, hmeet⟩ := twoFan hG hdel a₁ b₁ b₂ hbb
  have hb₁a₁ : b₁ ≠ a₁ := by
    intro h
    subst b₁
    exact Set.disjoint_left.mp hAB ha₁ hb₁
  obtain ⟨r, hr, havoid⟩ := TwoConnector.path_avoiding_deleted hdel haa.symm hb₁a₁
  obtain ⟨u, hu, q, l, hq, hfirst⟩ :=
    TwoConnector.first_hit r {z | z ∈ p₁.support ∨ z ∈ p₂.support}
      (Or.inl p₁.end_mem_support)
  have hqsub : ∀ z, z ∈ q.support → z ∈ r.support := by
    intro z hz
    rw [hq]
    exact Walk.support_subset_support_append_left _ _ hz
  have hux : u ≠ a₁ := havoid u (hqsub u q.end_mem_support)
  have hpair : ∃ y₁ ∈ B, ∃ y₂ ∈ B,
      ∃ t₁ : G.Walk a₁ y₁, ∃ t₂ : G.Walk a₂ y₂,
        t₁.IsPath ∧ t₂.IsPath ∧
        ∀ z, z ∈ t₁.support → z ∈ t₂.support → False := by
    rcases hu with hu₁ | hu₂
    · obtain ⟨t, ht, hdisj⟩ :=
        TwoConnector.attach_fan_leg p₁ p₂ hp₁ hmeet hu₁ hux q hfirst
      exact ⟨b₂, hb₂, b₁, hb₁, p₂, t, hp₂, ht, hdisj⟩
    · obtain ⟨t, ht, hdisj⟩ :=
        TwoConnector.attach_fan_leg p₂ p₁ hp₂
          (fun z hz₂ hz₁ => hmeet z hz₁ hz₂) hu₂ hux q
          (fun z hz hlegs => hfirst z hz hlegs.symm)
      exact ⟨b₁, hb₁, b₂, hb₂, p₁, t, hp₁, ht, hdisj⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, t₁, t₂, ht₁, ht₂, hdisj⟩ := hpair
  obtain ⟨a₁', ha₁', b₁', hb₁', q₁, hq₁, hsub₁, hA₁, hB₁⟩ :=
    TwoConnector.trim_between_sets t₁ ht₁ A B ha₁ hy₁
  obtain ⟨a₂', ha₂', b₂', hb₂', q₂, hq₂, hsub₂, hA₂, hB₂⟩ :=
    TwoConnector.trim_between_sets t₂ ht₂ A B ha₂ hy₂
  have hd : ∀ z, z ∈ q₁.support → z ∈ q₂.support → False := by
    intro z hz₁ hz₂
    exact hdisj z (hsub₁ z hz₁) (hsub₂ z hz₂)
  have ha' : a₁' ≠ a₂' := by
    intro h
    exact hd a₁' q₁.start_mem_support (h.symm ▸ q₂.start_mem_support)
  have hb' : b₁' ≠ b₂' := by
    intro h
    exact hd b₁' q₁.end_mem_support (h.symm ▸ q₂.end_mem_support)
  exact ⟨a₁', ha₁', a₂', ha₂', b₁', hb₁', b₂', hb₂', ha', hb',
    q₁, q₂, hq₁, hq₂, hd, hA₁, hB₁, hA₂, hB₂⟩

/-! ## Normal depth -/

/-- A normal depth function with a prescribed root and actual simple paths
from that root. This extra information supports the recursive construction. -/
structure RootedNormalDepth {V : Type*} (G : SimpleGraph V) (root : V)
    extends NormalDepth G where
  root_depth : depth root = 0
  root_path : ∀ v, ∃ p : G.Walk root v, p.IsPath ∧ p.length = depth v

variable {V : Type*} (G : SimpleGraph V) (root : V)

abbrev Deleted := {v : V // v ≠ root}

abbrev deletedGraph : SimpleGraph (Deleted root) := G.induce {v | v ≠ root}

abbrev deletedHom : deletedGraph G root →g G := (Embedding.induce {v | v ≠ root}).toHom

lemma reachable_neighbor {x : V} (hx : x ≠ root) (p : G.Walk x root) :
    ∃ a : Deleted root, (deletedGraph G root).Reachable ⟨x, hx⟩ a ∧ G.Adj a.val root := by
  let rec aux {x : V} (hx : x ≠ root) (p : G.Walk x root) :
      ∃ a : Deleted root, (deletedGraph G root).Reachable ⟨x, hx⟩ a ∧ G.Adj a.val root := by
    cases p with
    | nil => exact (hx rfl).elim
    | @cons _ y _ h p =>
      by_cases hy : y = root
      · subst y
        exact ⟨⟨x, hx⟩, .rfl, h⟩
      · obtain ⟨a, ha, har⟩ := aux hy p
        exact ⟨a, (show (deletedGraph G root).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h).reachable.trans ha, har⟩
  exact aux hx p

lemma component_neighbor (hG : G.Connected)
    (c : (deletedGraph G root).ConnectedComponent) :
    ∃ a : c, G.Adj root a.val.val := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  obtain ⟨a, ha, har⟩ := reachable_neighbor G root x.property
    (hG.preconnected x.val root).some
  refine ⟨⟨a, ?_⟩, har.symm⟩
  exact (ConnectedComponent.mem_supp_iff c a).2
    ((ConnectedComponent.sound ha).symm.trans hx)

abbrev componentHom (c : (deletedGraph G root).ConnectedComponent) : c.toSimpleGraph →g G :=
  (deletedHom G root).comp c.toSimpleGraph_hom

lemma componentHom_injective (c : (deletedGraph G root).ConnectedComponent) :
    Function.Injective (componentHom G root c) := by
  intro x y h
  exact Subtype.ext (Subtype.ext h)

lemma componentHom_not_root (c : (deletedGraph G root).ConnectedComponent) (v : c) :
    componentHom G root c v ≠ root := v.val.property

lemma component_card_lt [Fintype V] (c : (deletedGraph G root).ConnectedComponent) :
    Nat.card c < Fintype.card V := by
  classical
  let := Fintype.ofFinite c
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (componentHom G root c)
    (componentHom_injective G root c) (by
      rintro ⟨v, hv⟩
      exact componentHom_not_root G root c v hv)

section Glue

variable (a : (c : (deletedGraph G root).ConnectedComponent) → c)
variable (R : (c : (deletedGraph G root).ConnectedComponent) →
  RootedNormalDepth c.toSimpleGraph (a c))

noncomputable def gluedDepth (v : V) : ℕ := by
  classical
  exact if h : v = root then 0 else
    (R ((deletedGraph G root).connectedComponentMk ⟨v, h⟩)).depth ⟨⟨v, h⟩, rfl⟩ + 1

lemma gluedDepth_root : gluedDepth G root a R root = 0 := by
  classical
  simp [gluedDepth]

lemma gluedDepth_component (c : (deletedGraph G root).ConnectedComponent) (v : c) :
    gluedDepth G root a R v.val.val = (R c).depth v + 1 := by
  classical
  rcases v with ⟨v, hv⟩
  change (deletedGraph G root).connectedComponentMk v = c at hv
  subst c
  simp [gluedDepth, v.property]

lemma gluedDepth_pos {v : V} (hv : v ≠ root) : 0 < gluedDepth G root a R v := by
  classical
  simp [gluedDepth, hv]

lemma gluedRootPath (ha : ∀ c, G.Adj root (a c).val.val) (v : V) :
    ∃ p : G.Walk root v, p.IsPath ∧ p.length = gluedDepth G root a R v := by
  classical
  by_cases hv : v = root
  · subst v
    exact ⟨.nil, by simp, by simp [gluedDepth_root]⟩
  · let c := (deletedGraph G root).connectedComponentMk ⟨v, hv⟩
    let vc : c := ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨p, hp, hl⟩ := (R c).root_path vc
    let f := componentHom G root c
    have hf : Function.Injective f := componentHom_injective G root c
    have hr : root ∉ (p.map f).support := by
      simp only [Walk.support_map, List.mem_map]
      rintro ⟨b, _, hb⟩
      exact componentHom_not_root G root c b hb
    refine ⟨.cons (ha c) (p.map f), hp.map hf |>.cons hr, ?_⟩
    change (p.map f).length + 1 = gluedDepth G root a R v
    rw [Walk.length_map, hl]
    exact (gluedDepth_component G root a R c vc).symm

noncomputable def glueRooted (ha : ∀ c, G.Adj root (a c).val.val) :
    RootedNormalDepth G root where
  depth := gluedDepth G root a R
  edge_ne := by
    classical
    intro u v huv
    by_cases hu : u = root
    · subst u
      have hv := huv.ne.symm
      have hpos := gluedDepth_pos G root a R hv
      rw [gluedDepth_root]
      omega
    by_cases hv : v = root
    · subst v
      have hpos := gluedDepth_pos G root a R hu
      rw [gluedDepth_root]
      omega
    let c := (deletedGraph G root).connectedComponentMk ⟨v, hv⟩
    let vc : c := ⟨⟨v, hv⟩, rfl⟩
    have huc : (⟨u, hu⟩ : Deleted root) ∈ c.supp :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (G := deletedGraph G root) huv
    let uc : c := ⟨⟨u, hu⟩, huc⟩
    have hne := (R c).edge_ne (u := uc) (v := vc) huv
    rw [gluedDepth_component G root a R c uc, gluedDepth_component G root a R c vc]
    omega
  earlier_injective := by
    classical
    intro v u w huv hwv hul hwl heq
    have hv : v ≠ root := by
      intro h
      subst v
      rw [gluedDepth_root] at hul
      omega
    by_cases hu : u = root
    · subst u
      by_cases hw : w = root
      · exact hw.symm
      · have hpos := gluedDepth_pos G root a R hw
        rw [gluedDepth_root] at heq
        omega
    by_cases hw : w = root
    · subst w
      have hpos := gluedDepth_pos G root a R hu
      rw [gluedDepth_root] at heq
      omega
    let c := (deletedGraph G root).connectedComponentMk ⟨v, hv⟩
    let vc : c := ⟨⟨v, hv⟩, rfl⟩
    have huc : (⟨u, hu⟩ : Deleted root) ∈ c.supp :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (G := deletedGraph G root) huv
    have hwc : (⟨w, hw⟩ : Deleted root) ∈ c.supp :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (G := deletedGraph G root) hwv
    let uc : c := ⟨⟨u, hu⟩, huc⟩
    let wc : c := ⟨⟨w, hw⟩, hwc⟩
    rw [gluedDepth_component G root a R c uc, gluedDepth_component G root a R c vc] at hul
    rw [gluedDepth_component G root a R c wc, gluedDepth_component G root a R c vc] at hwl
    rw [gluedDepth_component G root a R c uc, gluedDepth_component G root a R c wc] at heq
    have hc := (R c).earlier_injective (v := vc) (u := uc) (w := wc) huv hwv
      (by omega) (by omega) (by omega)
    exact congrArg (fun x : c => x.val.val) hc
  back_path := by
    classical
    intro u v huv hlt
    by_cases hu : u = root
    · subst u
      obtain ⟨p, hp, hl⟩ := gluedRootPath G root a R ha v
      exact ⟨p, hp, by simpa [gluedDepth_root] using hl⟩
    have hv : v ≠ root := by
      intro h
      subst v
      rw [gluedDepth_root] at hlt
      omega
    let c := (deletedGraph G root).connectedComponentMk ⟨v, hv⟩
    let vc : c := ⟨⟨v, hv⟩, rfl⟩
    have huc : (⟨u, hu⟩ : Deleted root) ∈ c.supp :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (G := deletedGraph G root) huv
    let uc : c := ⟨⟨u, hu⟩, huc⟩
    rw [gluedDepth_component G root a R c uc, gluedDepth_component G root a R c vc] at hlt
    obtain ⟨p, hp, hl⟩ := (R c).back_path (u := uc) (v := vc) huv (by omega)
    refine ⟨p.map (componentHom G root c), hp.map (componentHom_injective G root c), ?_⟩
    change @Walk.length _ G ((componentHom G root c) uc)
      ((componentHom G root c) vc) (p.map (componentHom G root c)) = _
    rw [Walk.length_map, hl, gluedDepth_component G root a R c uc,
      gluedDepth_component G root a R c vc]
    omega
  root_depth := gluedDepth_root G root a R
  root_path := gluedRootPath G root a R ha

end Glue

lemma rootedNormalDepth_exists_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (root : V),
      Fintype.card V = n → G.Connected → Nonempty (RootedNormalDepth G root) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G root hcard hG
    choose a ha using component_neighbor G root hG
    have hR : ∀ c : (deletedGraph G root).ConnectedComponent,
        Nonempty (RootedNormalDepth c.toSimpleGraph (a c)) := by
      intro c
      let := Fintype.ofFinite c
      apply ih (Fintype.card c)
      · simpa [Nat.card_eq_fintype_card, hcard] using component_card_lt G root c
      · exact rfl
      · exact c.connected_toSimpleGraph
    let R := fun c => Classical.choice (hR c)
    exact ⟨glueRooted G root a R ha⟩

/-- Every finite connected graph has a normal depth function with any chosen root.
The construction recursively processes the components left after deleting the root. -/
theorem rootedNormalDepth_exists [Finite V] (hG : G.Connected) :
    Nonempty (RootedNormalDepth G root) := by
  classical
  let := Fintype.ofFinite V
  exact rootedNormalDepth_exists_aux (Fintype.card V) G root rfl hG

section Forest

variable (R : (c : G.ConnectedComponent) → NormalDepth c.toSimpleGraph)

def forestDepth (v : V) : ℕ :=
  (R (G.connectedComponentMk v)).depth ⟨v, rfl⟩

lemma forestDepth_component (c : G.ConnectedComponent) (v : c) :
    forestDepth G R v.val = (R c).depth v := by
  rcases v with ⟨v, hv⟩
  change G.connectedComponentMk v = c at hv
  subst c
  rfl

/-- Normal depth functions glue over disjoint connected components. -/
def normalDepthOfComponents : NormalDepth G where
  depth := forestDepth G R
  edge_ne := by
    intro u v huv
    let c := G.connectedComponentMk v
    let vc : c := ⟨v, rfl⟩
    let uc : c := ⟨u, ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩
    rw [forestDepth_component G R c uc, forestDepth_component G R c vc]
    exact (R c).edge_ne (u := uc) (v := vc) huv
  earlier_injective := by
    intro v u w huv hwv hul hwl heq
    let c := G.connectedComponentMk v
    let vc : c := ⟨v, rfl⟩
    let uc : c := ⟨u, ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩
    let wc : c := ⟨w, ConnectedComponent.connectedComponentMk_eq_of_adj hwv⟩
    rw [forestDepth_component G R c uc, forestDepth_component G R c vc] at hul
    rw [forestDepth_component G R c wc, forestDepth_component G R c vc] at hwl
    rw [forestDepth_component G R c uc, forestDepth_component G R c wc] at heq
    exact congrArg Subtype.val ((R c).earlier_injective
      (u := uc) (v := vc) (w := wc) huv hwv hul hwl heq)
  back_path := by
    intro u v huv hlt
    let c := G.connectedComponentMk v
    let vc : c := ⟨v, rfl⟩
    let uc : c := ⟨u, ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩
    rw [forestDepth_component G R c uc, forestDepth_component G R c vc] at hlt
    obtain ⟨p, hp, hl⟩ := (R c).back_path (u := uc) (v := vc) huv hlt
    refine ⟨p.map c.toSimpleGraph_hom, hp.map Subtype.val_injective, ?_⟩
    change @Walk.length _ G (c.toSimpleGraph_hom uc) (c.toSimpleGraph_hom vc)
      (p.map c.toSimpleGraph_hom) = _
    rw [Walk.length_map, hl, forestDepth_component G R c uc, forestDepth_component G R c vc]

end Forest

/-- Every finite graph has a normal DFS depth function with actual tree paths. -/
theorem normalDepth_exists [Finite V] : Nonempty (NormalDepth G) := by
  classical
  have hR : ∀ c : G.ConnectedComponent, Nonempty (NormalDepth c.toSimpleGraph) := by
    intro c
    obtain ⟨R⟩ := rootedNormalDepth_exists c.toSimpleGraph
      ⟨c.out, c.out_eq⟩ c.connected_toSimpleGraph
    exact ⟨R.toNormalDepth⟩
  exact ⟨normalDepthOfComponents G (fun c => Classical.choice (hR c))⟩

end

end
/-! ### Upstream module `OddCycleExtraction108.lean` -/

/-! ## Shortest odd closed walks

A graph that is not 2-colourable contains a shortest odd closed walk, and the sequence
of its vertices induces the shortest odd cycle. -/

namespace Erdos108OddCycle

open _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem exists_minimal_odd_walk (hG : ¬ G.Colorable 2) :
    ∃ (u : V) (p : G.Walk u u), Odd p.length ∧
      (∀ v (q : G.Walk v v), Odd q.length → p.length ≤ q.length) := by
  classical
  have hloop : ∃ (u : V) (p : G.Walk u u), Odd p.length := by
    have hn : ¬ ∀ u (p : G.Walk u u), Even p.length := by
      exact fun h => hG (SimpleGraph.two_colorable_iff_forall_loop_even.mpr h)
    push Not at hn
    obtain ⟨u, p, hp⟩ := hn
    exact ⟨u, p, Nat.not_even_iff_odd.mp hp⟩
  have hex : ∃ n : ℕ, ∃ (u : V) (p : G.Walk u u), Odd p.length ∧ p.length = n := by
    obtain ⟨u, p, hp⟩ := hloop
    exact ⟨p.length, u, p, hp, rfl⟩
  obtain ⟨u, p, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨u, p, hp, ?_⟩
  intro v q hq
  rw [hlen]
  exact Nat.find_min' hex ⟨v, q, hq, rfl⟩

theorem minimal_odd_walk_distinct {u : V} (p : G.Walk u u)
    (hodd : Odd p.length)
    (hmin : ∀ v (q : G.Walk v v), Odd q.length → p.length ≤ q.length) :
    ∀ i j : ℕ, i < j → j ≤ p.length → (1 ≤ i ∨ j < p.length) →
      p.getVert i ≠ p.getVert j := by
  have heven : ∀ v (q : G.Walk v v), q.length < p.length → Even q.length := by
    intro v q hshort
    by_contra hn
    have h := hmin v q (Nat.not_even_iff_odd.mp hn)
    omega
  intro i j hij hj hscope hsame
  have hcopy : (p.drop i).getVert (j - i) = p.getVert i := by
    simp only [Walk.drop_getVert, Nat.add_sub_of_le hij.le]
    exact hsame.symm
  let q : G.Walk (p.getVert i) (p.getVert i) :=
    ((p.drop i).take (j - i)).copy rfl hcopy
  let r : G.Walk u u := (p.take i).append ((p.drop j).copy hsame.symm rfl)
  have hq : q.length = j - i := by
    simp [q, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (by omega : j - i ≤ p.length - i)]
  have hr : r.length = i + (p.length - j) := by
    simp [r, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (by omega : i ≤ p.length)]
  have hqshort : q.length < p.length := by
    rw [hq]
    rcases hscope with hi | hj'
    · omega
    · omega
  have hqe := heven (p.getVert i) q hqshort
  have hre := heven u r (by omega)
  have hall : Even p.length := by
    have hsum := hqe.add hre
    have hlen : q.length + r.length = p.length := by omega
    simpa only [hlen] using hsum
  exact (Nat.not_even_iff_odd.mpr hodd) hall

theorem minimal_odd_walk_injective {u : V} (p : G.Walk u u)
    (hodd : Odd p.length)
    (hmin : ∀ v (q : G.Walk v v), Odd q.length → p.length ≤ q.length) :
    Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (minimal_odd_walk_distinct G p hodd hmin i.val j.val hlt j.isLt.le
      (Or.inr j.isLt)) heq
  · exact (minimal_odd_walk_distinct G p hodd hmin j.val i.val hgt i.isLt.le
      (Or.inr i.isLt)) heq.symm

theorem getVert_cyclic_adj {u : V} (p : G.Walk u u) [NeZero p.length]
    (i : Fin p.length) :
    G.Adj (p.getVert i.val) (p.getVert (i + 1 : Fin p.length).val) := by
  have hval : (i + 1 : Fin p.length).val = (i.val + 1) % p.length := by
    simp [Fin.val_add, Nat.add_mod]
  have hstep := p.adj_getVert_succ i.isLt
  rw [hval]
  by_cases hlt : i.val + 1 < p.length
  · simpa only [Nat.mod_eq_of_lt hlt] using hstep
  · have heq : i.val + 1 = p.length := by omega
    simpa [heq] using hstep

theorem not_two_colorable_contains_odd_cycle
    (hG : ¬ G.Colorable 2) :
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ (cycleGraph n).IsContained G := by
  classical
  obtain ⟨u, p, hodd, hmin⟩ := exists_minimal_odd_walk G hG
  have hpos : 0 < p.length := hodd.pos
  have hneone : p.length ≠ 1 := by
    intro hlen
    exact G.irrefl (Walk.adj_of_length_eq_one hlen)
  have hnetwo : p.length ≠ 2 := by
    intro hlen
    exact (Nat.not_even_iff_odd.mpr hodd) (by rw [hlen]; decide)
  have hthree : 3 ≤ p.length := by omega
  let : NeZero p.length := ⟨by omega⟩
  let f : (cycleGraph p.length) →g G := {
    toFun := fun i => p.getVert i.val
    map_rel' := by
      intro i j hij
      rcases (SimpleGraph.cycleGraph_adj').mp hij with hsub | hsub
      · have hfin : i - j = (1 : Fin p.length) := by
          apply Fin.ext
          simpa [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using hsub
        have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hfin
        subst i
        exact (getVert_cyclic_adj G p j).symm
      · have hfin : j - i = (1 : Fin p.length) := by
          apply Fin.ext
          simpa [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < p.length)] using hsub
        have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hfin
        subst j
        exact getVert_cyclic_adj G p i
  }
  refine ⟨p.length, hthree, hodd, ⟨f.toCopy (minimal_odd_walk_injective G p hodd hmin)⟩⟩

end Erdos108OddCycle

/-! ### Upstream module `Layer258.lean` -/

section

/-- A finite graph whose edges have unequal natural levels is greedily colorable
when each vertex has at most `k` neighbors at smaller levels. -/
theorem colorable_of_earlier_neighbors {V : Type*} [Finite V]
    (G : SimpleGraph V) (d : V → ℕ) (k : ℕ)
    (hne : ∀ {u v}, G.Adj u v → d u ≠ d v)
    (hbound : ∀ v, {u | G.Adj u v ∧ d u < d v}.ncard ≤ k) :
    G.Colorable (k + 1) := by
  classical
  have choose_color (c : V → Fin (k + 1)) (v : V) :
      ∃ a : Fin (k + 1), ∀ u, G.Adj u v → d u < d v → c u ≠ a := by
    let s : Set V := {u | G.Adj u v ∧ d u < d v}
    have hcard : (c '' s).ncard ≤ k :=
      (Set.ncard_image_le (s := s) (f := c)).trans (hbound v)
    have hex : ∃ a : Fin (k + 1), a ∉ c '' s := by
      by_contra! hall
      have heq : c '' s = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [heq] at hcard
      simp only [Set.ncard_univ, Nat.card_fin] at hcard
      omega
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, fun u huv hlt heq => ha ?_⟩
    exact ⟨u, ⟨huv, hlt⟩, heq⟩
  have partial_color : ∀ n : ℕ, ∃ c : V → Fin (k + 1),
      ∀ {u v}, G.Adj u v → d u < n → d v < n → c u ≠ c v := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ => 0, fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      let a : V → Fin (k + 1) := fun v => (choose_color c v).choose
      have ha : ∀ v u, G.Adj u v → d u < d v → c u ≠ a v :=
        fun v => (choose_color c v).choose_spec
      refine ⟨fun v => if d v = n then a v else c v, ?_⟩
      intro u v huv hu hv
      by_cases hun : d u = n
      · have hvn : d v ≠ n := fun hvn => hne huv (hun.trans hvn.symm)
        have hlt : d v < d u := by omega
        simpa only [ite_eq_left hun, ite_eq_right hvn] using (ha u v huv.symm hlt).symm
      · by_cases hvn : d v = n
        · have hlt : d u < d v := by omega
          simpa only [ite_eq_right hun, ite_eq_left hvn] using ha v u huv hlt
        · have hu' : d u < n := by omega
          have hv' : d v < n := by omega
          simpa only [ite_eq_right hun, ite_eq_right hvn] using hc huv hu' hv'
  obtain ⟨N, hN⟩ := Set.finite_range d |>.bddAbove
  obtain ⟨c, hc⟩ := partial_color (N + 1)
  exact ⟨SimpleGraph.Coloring.mk c fun huv =>
    hc huv (Nat.lt_succ_of_le (hN ⟨_, rfl⟩)) (Nat.lt_succ_of_le (hN ⟨_, rfl⟩))⟩

/-- Two palettes separate depth parity, and greedy coloring needs `k + 1`
colors inside each palette. -/
theorem colorable_of_earlier_same_parity_neighbors {V : Type*} [Finite V]
    (G : SimpleGraph V) (d : V → ℕ) (k : ℕ)
    (hne : ∀ {u v}, G.Adj u v → d u ≠ d v)
    (hbound : ∀ v,
      {u | G.Adj u v ∧ d u < d v ∧ d u % 2 = d v % 2}.ncard ≤ k) :
    G.Colorable (2 * k + 2) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ d u % 2 = d v % 2
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hH : ∀ v, {u | H.Adj u v ∧ d u < d v}.ncard ≤ k := by
    intro v
    have heq : {u | H.Adj u v ∧ d u < d v} =
        {u | G.Adj u v ∧ d u < d v ∧ d u % 2 = d v % 2} := by
      ext u
      simp only [Set.mem_ofPred_eq, H]
      tauto
    rw [heq]
    exact hbound v
  obtain ⟨c⟩ := colorable_of_earlier_neighbors H d k (fun h => hne h.1) hH
  let p : V → Fin 2 := fun v => ⟨d v % 2, Nat.mod_lt _ (by omega)⟩
  let C : G.Coloring (Fin 2 × Fin (k + 1)) :=
    SimpleGraph.Coloring.mk (fun v => (p v, c v)) (by
      intro u v huv heq
      have hp : d u % 2 = d v % 2 := congrArg Fin.val (congrArg Prod.fst heq)
      exact c.valid ⟨huv, hp⟩ (congrArg Prod.snd heq))
  have hc := C.colorable
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one] using hc

/-! ## The zero-count case

The exact zero-odd-cycle-length case of Erdős #58, for arbitrary vertex
types. The odd-cycle extraction is the separately hash-gated and replayed
local #108 auxiliary theorem, not an assumption about high chromatic number.
-/

open _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- No odd simple cycle implies a two-coloring, also for infinite graphs. -/
theorem colorable_two_of_oddCycleLengths_empty
    (hEmpty : G.oddCycleLengths = ∅) : G.Colorable 2 := by
  classical
  by_contra hColor
  obtain ⟨n, hn, hOdd, hCopy⟩ :=
    Erdos108OddCycle.not_two_colorable_contains_odd_cycle G hColor
  obtain ⟨v, p, hCycle, hLength⟩ :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n)).mp hCopy
  have hMem : n ∈ G.oddCycleLengths :=
    mem_oddCycleLengths_intro hCycle hLength hOdd
  simp [hEmpty] at hMem

/-- An actual ordinary copy of K₂ is precisely a nonempty edge set. -/
theorem completeGraph_two_isContained_iff_ne_bot :
    (completeGraph (Fin 2)).IsContained G ↔ G ≠ ⊥ := by
  rw [← SimpleGraph.not_cliqueFree_iff_top_isContained, SimpleGraph.cliqueFree_two]

/-- The exact k=0 clause of the current Formal Conjectures statement of
Erdős #58, including the equality characterization. -/
theorem erdos_58_zero
    (hFinite : G.oddCycleLengths.Finite)
    (hCard : G.oddCycleLengths.ncard ≤ 0) :
    G.chromaticNumber ≤ (2 * 0 + 2 : ℕ∞) ∧
      (G.chromaticNumber = (2 * 0 + 2 : ℕ∞) ↔
        (completeGraph (Fin (2 * 0 + 2))).IsContained G) := by
  have hEmpty : G.oddCycleLengths = ∅ :=
    (Set.ncard_eq_zero hFinite).mp (Nat.eq_zero_of_le_zero hCard)
  have hColor : G.Colorable 2 := colorable_two_of_oddCycleLengths_empty G hEmpty
  have hBipartite : G.IsBipartite := hColor
  have hEquality : G.chromaticNumber = 2 ↔ (completeGraph (Fin 2)).IsContained G := by
    rw [SimpleGraph.chromaticNumber_eq_two_iff,
      completeGraph_two_isContained_iff_ne_bot]
    simp [hBipartite]
  simpa using And.intro hColor.chromaticNumber_le hEquality

end

/-! ### Upstream module `Layer358.lean` -/

/-! ## Back edges -/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Closing a simple path of length at least two by an edge gives a cycle. -/
theorem cycle_of_path_and_edge {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (h : G.Adj v u) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · simpa using hp
  · simp only [Walk.length_cons]
    omega

/-- An edge between vertices of equal depth parity closes an actual odd cycle. -/
theorem same_parity_back_edge (D : NormalDepth G) {u v : V}
    (h : G.Adj u v) (hlt : D.depth u < D.depth v)
    (hpar : D.depth u % 2 = D.depth v % 2) :
    D.depth v - D.depth u + 1 ∈ G.oddCycleLengths := by
  obtain ⟨p, hp, hlen⟩ := D.back_path h hlt
  have htwo : 2 ≤ p.length := by omega
  exact mem_oddCycleLengths_intro
    (cycle_of_path_and_edge p hp h.symm htwo)
    (by simp [hlen]) (by
      rw [Nat.odd_iff]
      have hu := Nat.mod_two_eq_zero_or_one (D.depth u)
      have hv := Nat.mod_two_eq_zero_or_one (D.depth v)
      omega)

def earlierParityNeighbors (D : NormalDepth G) (v : V) : Set V :=
  {u | G.Adj u v ∧ D.depth u < D.depth v ∧ D.depth u % 2 = D.depth v % 2}

/-- Earlier same-parity neighbors inject into the set of odd cycle lengths. -/
theorem earlier_parity_neighbors_bound [Finite V] (D : NormalDepth G)
    (hfin : G.oddCycleLengths.Finite) (v : V) :
    (earlierParityNeighbors D v).ncard ≤ G.oddCycleLengths.ncard := by
  classical
  let f : V → ℕ := fun u ↦ D.depth v - D.depth u + 1
  have hmaps : Set.MapsTo f (earlierParityNeighbors D v) G.oddCycleLengths := by
    intro u hu
    exact same_parity_back_edge D hu.1 hu.2.1 hu.2.2
  have hinj : Set.InjOn f (earlierParityNeighbors D v) := by
    intro u hu w hw heq
    apply D.earlier_injective hu.1 hw.1 hu.2.1 hw.2.1
    dsimp [f] at heq
    have hu_lt : D.depth u < D.depth v := hu.2.1
    have hw_lt : D.depth w < D.depth v := hw.2.1
    omega
  exact Set.ncard_le_ncard_of_injOn f hmaps hinj hfin

/-! ## Compactness of the configuration space

Finite-to-infinite reduction for the exact Erdős #58 statement.
The finite graph theorem is an explicit premise throughout; this module does
not assume Gyárfás's structural theorem as an axiom or assert that it is proved.
-/

end

section
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.Copy.oddCycleLengths_subset (f : SimpleGraph.Copy H G) :
    H.oddCycleLengths ⊆ G.oddCycleLengths := by
  intro n hn
  obtain ⟨a, w, hw, hlen, hodd⟩ := Erdos58.mem_oddCycleLengths_elim hn
  exact Erdos58.mem_oddCycleLengths_intro
    (p := w.map f.toHom) (hw.map f.injective)
    (by rw [w.length_map f.toHom]; exact hlen) hodd

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.Copy.oddCycleLengths_finite (f : SimpleGraph.Copy H G)
    (hG : G.oddCycleLengths.Finite) : H.oddCycleLengths.Finite :=
  hG.subset f.oddCycleLengths_subset

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.Copy.oddCycleLengths_ncard_le (f : SimpleGraph.Copy H G)
    (hG : G.oddCycleLengths.Finite) :
    H.oddCycleLengths.ncard ≤ G.oddCycleLengths.ncard :=
  Set.ncard_le_ncard f.oddCycleLengths_subset hG

end

section

open _root_.SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- The existing finite-target homomorphism compactness theorem specializes
directly to graph colorings, including zero colors and empty vertex types. -/
theorem colorable_of_finite_subgraphs {n : ℕ}
    (h : ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable n) : G.Colorable n := by
  classical
  exact nonempty_hom_of_forall_finite_subgraph_hom (fun H hH => (h H hH).some)

theorem exists_finite_subgraph_not_colorable {n : ℕ}
    (hG : ¬ G.Colorable n) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ ¬ H.coe.Colorable n := by
  by_contra! h
  exact hG (colorable_of_finite_subgraphs h)

/-- Erdős #58 restricted to finite vertex types. -/
def FiniteStatement : Prop :=
  ∀ {W : Type u} [Finite W] (H : SimpleGraph W) (k : ℕ),
    H.oddCycleLengths.Finite → H.oddCycleLengths.ncard ≤ k →
      H.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) ∧
      (H.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained H)

/-- The exact unrestricted statement, with the upstream cycle definitions. -/
def Statement : Prop :=
  ∀ {W : Type u} (H : SimpleGraph W) (k : ℕ),
    H.oddCycleLengths.Finite → H.oddCycleLengths.ncard ≤ k →
      H.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) ∧
      (H.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained H)

theorem statement_apply (h : Statement.{u}) {W : Type u}
    (H : SimpleGraph W) (k : ℕ)
    (hH : H.oddCycleLengths.Finite) (hk : H.oddCycleLengths.ncard ≤ k) :
    H.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) ∧
      (H.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained H) :=
  h H k hH hk

theorem finiteStatement_intro (f : ∀ {W : Type u} [Finite W] (H : SimpleGraph W) (k : ℕ),
    H.oddCycleLengths.Finite → H.oddCycleLengths.ncard ≤ k →
      H.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) ∧
      (H.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained H)) :
    FiniteStatement.{u} := f

/-- Only the finite upper bound is needed to lift the upper bound. -/
theorem chromatic_bound_of_finite
    (hfinite : ∀ {W : Type u} [Finite W] (H : SimpleGraph W) (k : ℕ),
      H.oddCycleLengths.Finite → H.oddCycleLengths.ncard ≤ k →
        H.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞))
    (G : SimpleGraph V) (k : ℕ) (hG : G.oddCycleLengths.Finite)
    (hk : G.oddCycleLengths.ncard ≤ k) :
    G.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
  apply chromaticNumber_le_iff_colorable.mpr
  apply colorable_of_finite_subgraphs
  intro H hH
  let := hH.fintype
  apply chromaticNumber_le_iff_colorable.mp
  exact hfinite H.coe k (H.coeCopy.oddCycleLengths_finite hG)
    ((H.coeCopy.oddCycleLengths_ncard_le hG).trans hk)

/-- A finite proof suffices for arbitrary graphs. Equality supplies a finite
obstruction to one fewer color, to which the finite equality theorem applies. -/
theorem statement_of_finite (hfinite : FiniteStatement.{u}) : Statement.{u} := by
  classical
  intro V G k hG hk
  have hbound : G.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) :=
    chromatic_bound_of_finite (fun H k hH hcard => (hfinite H k hH hcard).1) G k hG hk
  refine ⟨hbound, ⟨?_, ?_⟩⟩
  · intro heq
    have hnot : ¬ G.Colorable (2 * k + 1) := by
      intro hc
      have hle := hc.chromaticNumber_le
      rw [heq] at hle
      norm_cast at hle
      omega
    obtain ⟨H, hH, hnotH⟩ := exists_finite_subgraph_not_colorable hnot
    let := hH.fintype
    obtain ⟨hboundH, heqH⟩ := hfinite H.coe k
      (H.coeCopy.oddCycleLengths_finite hG)
      ((H.coeCopy.oddCycleLengths_ncard_le hG).trans hk)
    have hchiH : H.coe.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) := by
      have hcolorH : H.coe.Colorable ((2 * k + 1) + 1) := by
        simpa only [Nat.add_assoc] using chromaticNumber_le_iff_colorable.mp hboundH
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc, one_add_one_eq_two] using
        (chromaticNumber_eq_iff_colorable_not_colorable (G := H.coe)
          (n := 2 * k + 1)).mpr ⟨hcolorH, hnotH⟩
    exact (heqH.mp hchiH).trans H.coe_isContained
  · intro hclique
    apply le_antisymm hbound
    have hle := chromaticNumber_mono_of_hom hclique.some.toHom
    simpa only [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin] using hle

/-! ## Critical graphs

Finite vertex-critical induced cores for the equality direction of Erdős #58.
This module supplies minimality and the required lower bound on every degree.
It does not assert the remaining Gyárfás structural theorem.
-/

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Deleting any one vertex allows `n` colors, but the full graph does not. -/
structure VertexCritical (G : SimpleGraph V) (n : ℕ) : Prop where
  not_colorable : ¬ G.Colorable n
  deleted_colorable : ∀ v : V, (G.induce {w | w ≠ v}).Colorable n

/-- A coloring extends across a vertex with fewer neighbors than colors. -/
theorem colorable_of_deleted_vertex [Finite V] (v : V)
    (hdeleted : (G.induce {w | w ≠ v}).Colorable n)
    (hdegree : (G.neighborSet v).ncard < n) : G.Colorable n := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨c⟩ := hdeleted
  let c' : V → Fin n := fun w =>
    if hw : w ≠ v then c ⟨w, hw⟩ else ⟨0, hn⟩
  have hcard : (c' '' G.neighborSet v).ncard < n :=
    (Set.ncard_image_le (s := G.neighborSet v) (f := c')).trans_lt hdegree
  have hex : ∃ a : Fin n, a ∉ c' '' G.neighborSet v := by
    by_contra! hall
    have heq : c' '' G.neighborSet v = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [heq] at hcard
    simp only [Set.ncard_univ, Nat.card_fin] at hcard
    omega
  obtain ⟨a, ha⟩ := hex
  have havoid : ∀ w, G.Adj v w → c' w ≠ a := by
    intro w hvw heq
    exact ha ⟨w, hvw, heq⟩
  refine ⟨Coloring.mk (fun w => if w = v then a else c' w) ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := hxy.ne.symm
    simpa only [ite_eq_left rfl, ite_eq_right hy, ite_true] using (havoid y hxy).symm
  · by_cases hy : y = v
    · subst y
      simpa only [ite_eq_right hx, ite_eq_left rfl, ite_true] using havoid x hxy.symm
    · simpa only [ite_eq_right hx, ite_eq_right hy, c', dite_eq_left hx, dite_eq_left hy] using
        c.valid (show (G.induce {w | w ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

theorem VertexCritical.neighbor_ncard_ge [Finite V] (h : VertexCritical G n) (v : V) :
    n ≤ (G.neighborSet v).ncard := by
  by_contra! hdegree
  exact h.not_colorable (colorable_of_deleted_vertex v (h.deleted_colorable v) hdegree)

/-- A finite noncolorable graph has an induced subgraph for which every proper
induced vertex subset is colorable. No chromatic or connectivity assumption is needed. -/
theorem exists_minimal_not_colorable_induce [Finite V] (hG : ¬ G.Colorable n) :
    ∃ s : Set V, ¬ (G.induce s).Colorable n ∧
      ∀ t : Set V, t ⊂ s → (G.induce t).Colorable n := by
  classical
  let family : Set (Set V) := {s | ¬ (G.induce s).Colorable n}
  have hfamily : family.Nonempty := by
    refine ⟨Set.univ, ?_⟩
    intro hc
    exact hG (hc.of_hom G.induceUnivIso.symm.toHom)
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image family Set.ncard (Set.toFinite family) hfamily
  refine ⟨s, hs, ?_⟩
  intro t hts
  by_contra hnot
  have hle := hmin t hnot
  have hlt := Set.ncard_lt_ncard hts (Set.toFinite s)
  omega

/-- A minimal induced vertex subset is vertex-critical in its own vertex type. -/
theorem exists_vertex_critical_induce [Finite V] (hG : ¬ G.Colorable n) :
    ∃ s : Set V, VertexCritical (G.induce s) n := by
  classical
  obtain ⟨s, hs, hminimal⟩ := exists_minimal_not_colorable_induce hG
  refine ⟨s, ⟨hs, ?_⟩⟩
  intro v
  have hproper : s \ {v.val} ⊂ s := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨Set.sdiff_subset, ?_⟩
    intro heq
    have hv : v.val ∈ s \ {v.val} := heq.symm ▸ v.property
    exact hv.2 (by simp)
  have hcolor := hminimal (s \ {v.val}) hproper
  let f : (G.induce s).induce {w | w ≠ v} →g G.induce (s \ {v.val}) := {
    toFun := fun w => ⟨w.val.val, w.val.property, by
      intro heq
      apply w.property
      apply Subtype.ext
      simpa only [Set.mem_singleton_iff] using heq⟩
    map_rel' := fun h => h }
  exact hcolor.of_hom f

/-- Every proper induced vertex subset of a vertex-critical graph is colorable. -/
theorem VertexCritical.colorable_induce_of_ne_univ (h : VertexCritical G n)
    (s : Set V) (hs : s ≠ Set.univ) : (G.induce s).Colorable n := by
  classical
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).mp hs
  have hsubset : s ⊆ {w | w ≠ v} := by
    intro w hw heq
    exact hv (heq ▸ hw)
  exact (h.deleted_colorable v).of_hom (G.induceHomOfLE hsubset).toHom

theorem VertexCritical.connected (h : VertexCritical G n) : G.Connected := by
  classical
  have : Nonempty V := by
    by_contra hnonempty
    have : IsEmpty V := not_nonempty_iff.mp hnonempty
    exact h.not_colorable (Colorable.of_isEmpty n)
  refine ⟨?_⟩
  by_contra hpre
  apply h.not_colorable
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  have hc : c.supp ≠ Set.univ := by
    intro heq
    apply hpre
    intro x y
    exact c.reachable_of_mem_supp (by rw [heq]; trivial) (by rw [heq]; trivial)
  exact h.colorable_induce_of_ne_univ c.supp hc

namespace CutColoring

variable (G : SimpleGraph V) (root : V)

abbrev Deleted := {w : V | w ≠ root}
abbrev deletedGraph : SimpleGraph (Deleted root) := G.induce {w | w ≠ root}

/-- One component after deletion, together with the deleted vertex. -/
def piece (c : (deletedGraph G root).ConnectedComponent) : Set V :=
  {w | w = root ∨ ∃ hw : w ≠ root, (deletedGraph G root).connectedComponentMk ⟨w, hw⟩ = c}

theorem piece_ne_univ (hpre : ¬ (deletedGraph G root).Preconnected)
    (c : (deletedGraph G root).ConnectedComponent) : piece G root c ≠ Set.univ := by
  intro heq
  apply hpre
  intro x y
  have hcomp (w : Deleted root) : (deletedGraph G root).connectedComponentMk w = c := by
    have hw : w.val ∈ piece G root c := by rw [heq]; trivial
    rcases hw with hw | ⟨hne, hc⟩
    · exact (w.property hw).elim
    · exact hc
  exact ConnectedComponent.eq.mp ((hcomp x).trans (hcomp y).symm)

/-- Normalize each piece coloring at the root and then glue it. -/
theorem colorable_of_pieces (hn : 0 < n)
    (hcolors : ∀ c : (deletedGraph G root).ConnectedComponent,
      (G.induce (piece G root c)).Colorable n) : G.Colorable n := by
  classical
  let zero : Fin n := ⟨0, hn⟩
  have hnormalized : ∀ c : (deletedGraph G root).ConnectedComponent,
      ∃ C : (G.induce (piece G root c)).Coloring (Fin n),
        C ⟨root, Or.inl rfl⟩ = zero := by
    intro c
    obtain ⟨C⟩ := hcolors c
    let p := Equiv.swap (C ⟨root, Or.inl rfl⟩) zero
    let C' : (G.induce (piece G root c)).Coloring (Fin n) :=
      Coloring.mk (fun w => p (C w)) (fun hxy heq => C.valid hxy (p.injective heq))
    refine ⟨C', ?_⟩
    exact Equiv.swap_apply_left _ _
  choose C hC using hnormalized
  let palette : (deletedGraph G root).ConnectedComponent → V → Fin n := fun c w =>
    if hw : w ∈ piece G root c then C c ⟨w, hw⟩ else zero
  have hpalette_root (c : (deletedGraph G root).ConnectedComponent) :
      palette c root = zero := by
    simpa only [palette, dite_eq_left (show root ∈ piece G root c from Or.inl rfl)] using hC c
  have hpalette_valid (c : (deletedGraph G root).ConnectedComponent) {x y : V}
      (hx : x ∈ piece G root c) (hy : y ∈ piece G root c) (hxy : G.Adj x y) :
      palette c x ≠ palette c y := by
    simpa only [palette, dite_eq_left hx, dite_eq_left hy] using
      (C c).valid (show (G.induce (piece G root c)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  let color : V → Fin n := fun w => if hw : w = root then zero else
    palette ((deletedGraph G root).connectedComponentMk ⟨w, hw⟩) w
  refine ⟨Coloring.mk color ?_⟩
  intro x y hxy
  by_cases hx : x = root
  · subst x
    have hy : y ≠ root := hxy.ne.symm
    let c := (deletedGraph G root).connectedComponentMk ⟨y, hy⟩
    have hne := hpalette_valid c (Or.inl rfl) (Or.inr ⟨hy, rfl⟩) hxy
    rw [hpalette_root c] at hne
    simpa only [color, dite_eq_left rfl, dite_eq_right hy, dite_true] using hne
  · by_cases hy : y = root
    · subst y
      let c := (deletedGraph G root).connectedComponentMk ⟨x, hx⟩
      have hne := hpalette_valid c (Or.inr ⟨hx, rfl⟩) (Or.inl rfl) hxy
      rw [hpalette_root c] at hne
      simpa only [color, dite_eq_left rfl, dite_eq_right hx, dite_true] using hne
    · have hcomp : (deletedGraph G root).connectedComponentMk ⟨x, hx⟩ =
          (deletedGraph G root).connectedComponentMk ⟨y, hy⟩ :=
        ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (deletedGraph G root).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      let c := (deletedGraph G root).connectedComponentMk ⟨y, hy⟩
      have hne := hpalette_valid c (Or.inr ⟨hx, hcomp⟩) (Or.inr ⟨hy, rfl⟩) hxy
      simpa only [color, dite_eq_right hx, dite_eq_right hy, c, hcomp] using hne

end CutColoring

theorem VertexCritical.deleted_preconnected (h : VertexCritical G n) (hn : 0 < n)
    (root : V) : (G.induce {w | w ≠ root}).Preconnected := by
  by_contra hpre
  apply h.not_colorable
  apply CutColoring.colorable_of_pieces G root hn
  intro c
  exact h.colorable_induce_of_ne_univ (CutColoring.piece G root c)
    (CutColoring.piece_ne_univ G root hpre c)

theorem VertexCritical.deleted_connected [Finite V] (h : VertexCritical G n) (hn : 0 < n)
    (root : V) : (G.induce {w | w ≠ root}).Connected := by
  have hdegree := h.neighbor_ncard_ge root
  have hpos : 0 < (G.neighborSet root).ncard := hn.trans_le hdegree
  obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet root))).mp hpos
  have : Nonempty {w : V | w ≠ root} := ⟨⟨v, (show G.Adj root v from hv).ne.symm⟩⟩
  exact ⟨h.deleted_preconnected hn root⟩

/-- The critical core supplies the connectivity and degree hypotheses for
Gyárfás's structural theorem; the structural theorem itself is not assumed. -/
theorem exists_induced_connected_degree_core [Finite V] (hG : ¬ G.Colorable n)
    (hn : 0 < n) :
    ∃ s : Set V, VertexCritical (G.induce s) n ∧ (G.induce s).Connected ∧
      (∀ v : s, ((G.induce s).induce {w | w ≠ v}).Connected) ∧
      ∀ v : s, n ≤ ((G.induce s).neighborSet v).ncard := by
  obtain ⟨s, hs⟩ := exists_vertex_critical_induce hG
  exact ⟨s, hs, hs.connected, fun v => hs.deleted_connected hn v,
    fun v => hs.neighbor_ncard_ge v⟩

/-! ## Fan cycles

Actual fan cycles, indexed by positions on a simple graph path. Every
witness consists of the interval path and two edges from a vertex outside
the path; the resulting length is exact, and the vertices remain distinct.
-/

variable {V : Type*} {G : SimpleGraph V} {a b x : V}

/-- Delete the root and its two incident cycle edges, preserving the actual
path through every other cycle vertex. -/
def cycleWithoutRoot (c : G.Walk x x) (_hc : c.IsCycle) :
    G.Walk c.snd c.tail.penultimate := c.tail.dropLast

theorem cycleWithoutRoot_eq (c : G.Walk x x) (hc : c.IsCycle) :
    cycleWithoutRoot c hc = c.tail.dropLast := by
  simp [cycleWithoutRoot]

theorem cycleWithoutRoot_isPath (c : G.Walk x x) (hc : c.IsCycle) :
    (cycleWithoutRoot c hc).IsPath := hc.isPath_tail.dropLast

theorem cycleWithoutRoot_tail_notNil (c : G.Walk x x) (hc : c.IsCycle) :
    ¬c.tail.Nil := by
  rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
  have := hc.three_le_length
  omega

theorem cycleWithoutRoot_root_notMem (c : G.Walk x x) (hc : c.IsCycle) :
    x ∉ (cycleWithoutRoot c hc).support := by
  have ht := cycleWithoutRoot_tail_notNil c hc
  have hNodup : ((cycleWithoutRoot c hc).support ++ [x]).Nodup := by
    rw [cycleWithoutRoot, Walk.support_dropLast_concat ht]
    exact hc.isPath_tail.support_nodup
  intro hx
  exact (List.nodup_append.mp hNodup).2.2 x hx x (by simp) rfl

theorem cycleWithoutRoot_length (c : G.Walk x x) (hc : c.IsCycle) :
    (cycleWithoutRoot c hc).length = c.length - 2 := by
  simp [cycleWithoutRoot, Walk.length_dropLast, Walk.length_tail, Nat.sub_sub]

theorem cycleWithoutRoot_first_edge (c : G.Walk x x) (hc : c.IsCycle) :
    G.Adj x c.snd := c.adj_snd hc.not_nil

theorem cycleWithoutRoot_last_edge (c : G.Walk x x) (hc : c.IsCycle) :
    G.Adj x c.tail.penultimate :=
  (c.tail.adj_penultimate (cycleWithoutRoot_tail_notNil c hc)).symm

theorem cycleWithoutRoot_mem_of_ne (c : G.Walk x x) (hc : c.IsCycle)
    {u : V} (hux : u ≠ x) (hu : u ∈ c.support) :
    u ∈ (cycleWithoutRoot c hc).support := by
  rw [← Walk.cons_support_tail hc.not_nil] at hu
  rcases List.mem_cons.mp hu with hEq | hu
  · exact (hux hEq).elim
  · rw [← Walk.support_dropLast_concat (cycleWithoutRoot_tail_notNil c hc)] at hu
    simpa [cycleWithoutRoot, hux] using hu

theorem cycleWithoutRoot_covers_neighbors (c : G.Walk x x) (hc : c.IsCycle)
    (hcover : ∀ u, G.Adj x u → u ∈ c.support) :
    ∀ u, G.Adj x u → u ∈ (cycleWithoutRoot c hc).support := by
  intro u hu
  exact cycleWithoutRoot_mem_of_ne c hc hu.ne.symm (hcover u hu)

/-- All path positions adjacent to an external vertex. -/
noncomputable def pathNeighborPositions (p : G.Walk a b) (x : V) : Finset ℕ := by
  classical
  exact (Finset.range (p.length + 1)).filter (fun i ↦ G.Adj x (p.getVert i))

@[simp] theorem mem_pathNeighborPositions (p : G.Walk a b) (x : V) (i : ℕ) :
    i ∈ pathNeighborPositions p x ↔ i ≤ p.length ∧ G.Adj x (p.getVert i) := by
  classical
  simp [pathNeighborPositions]

/-- Covering the entire neighborhood by a simple path preserves its exact
cardinality when vertices are replaced by their unique path positions. -/
theorem pathNeighborPositions_card (p : G.Walk a b) (hp : p.IsPath)
    (hcover : ∀ u, G.Adj x u → u ∈ p.support) :
    (pathNeighborPositions p x).card = (G.neighborSet x).ncard := by
  have hBij : Set.BijOn p.getVert (pathNeighborPositions p x : Set ℕ)
      (G.neighborSet x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact (mem_pathNeighborPositions p x i).mp hi |>.2
    · intro i hi j hj hEq
      exact hp.getVert_injOn
        ((mem_pathNeighborPositions p x i).mp hi).1
        ((mem_pathNeighborPositions p x j).mp hj).1 hEq
    · intro u hu
      obtain ⟨i, hGet, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hcover u hu)
      refine ⟨i, (mem_pathNeighborPositions p x i).mpr ⟨hi, ?_⟩, hGet⟩
      simpa [hGet] using hu
  simpa using hBij.ncard_eq

/-- The interval from position i to position j, with the original endpoint
vertices rather than endpoints of an intermediate take/drop operation. -/
def pathInterval (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.take j).drop i).copy
    (by simp [Walk.take_getVert, Nat.min_eq_right hij]) rfl

theorem pathInterval_isPath (p : G.Walk a b) (hp : p.IsPath)
    (i j : ℕ) (hij : i ≤ j) : (pathInterval p i j hij).IsPath := by
  exact (Walk.isPath_copy _ _ _).mpr ((hp.take j).drop i)

theorem pathInterval_length (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ p.length) : (pathInterval p i j hij).length = j - i := by
  simp [pathInterval, Walk.drop_length, Walk.take_length, Nat.min_eq_left hj]

theorem pathInterval_support_subset (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) :
    (pathInterval p i j hij).support ⊆ p.support := by
  intro y hy
  simp only [pathInterval, Walk.support_copy, Walk.drop_support_eq_support_drop_min,
    Walk.support_take] at hy
  exact List.mem_of_mem_take (List.mem_of_mem_drop hy)

/-- Pointwise characterization of a copied path segment. -/
theorem pathInterval_getVert (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) (t : ℕ) :
    (i + t ≤ j) → (pathInterval p i j hij).getVert t = p.getVert (i + t) := by
  intro hijt
  simp [pathInterval, Walk.drop_getVert, Walk.take_getVert,
    Nat.min_eq_right hijt]

/-- A segment of an actual cycle is a simple path, including the degenerate
one-vertex segment used by external attachments. -/
theorem pathInterval_isPath_cycle (c : G.Walk x x) (hc : c.IsCycle)
    (i j : ℕ) (hij : i ≤ j) (hj : j < c.length) :
    (pathInterval c i j hij).IsPath := by
  exact (Walk.isPath_copy _ _ _).mpr ((hc.isPath_take hj).drop i)

/-- Two neighbors of an outside vertex, at distinct path positions,
give an actual simple cycle of length j-i+2. -/
theorem fan_cycle_witness (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∉ p.support) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hxi : G.Adj x (p.getVert i)) (hxj : G.Adj x (p.getVert j)) :
    ∃ q : G.Walk (p.getVert j) (p.getVert j),
      q.IsCycle ∧ q.length = j - i + 2 := by
  let r := pathInterval p i j hij.le
  have hr : r.IsPath := pathInterval_isPath p hp i j hij.le
  have hxr : x ∉ r.support := fun h ↦ hx (pathInterval_support_subset p i j hij.le h)
  have hPath : (Walk.cons hxi r).IsPath := hr.cons hxr
  have hrlen : r.length = j - i := pathInterval_length p i j hij.le hj
  refine ⟨Walk.cons hxj.symm (Walk.cons hxi r), ?_, ?_⟩
  · apply cycle_of_path_and_edge (Walk.cons hxi r) hPath hxj.symm
    simp only [Walk.length_cons]
    omega
  · simp only [Walk.length_cons, hrlen]

/-- Opposite-parity neighbor positions yield the corresponding original
odd simple-cycle length. -/
theorem fan_odd_cycle_length (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∉ p.support) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hxi : G.Adj x (p.getVert i)) (hxj : G.Adj x (p.getVert j))
    (hParity : i % 2 ≠ j % 2) : j - i + 2 ∈ G.oddCycleLengths := by
  obtain ⟨q, hq, hlen⟩ := fan_cycle_witness p hp hx hij hj hxi hxj
  exact mem_oddCycleLengths_intro hq hlen (by
    rw [Nat.odd_iff]
    have hi := Nat.mod_two_eq_zero_or_one i
    have hj := Nat.mod_two_eq_zero_or_one j
    omega)

/-! ## The main bound -/

variable {V : Type*} (G : SimpleGraph V)

/-- The DFS counting argument gives the exact original chromatic bound once
normal depth data has been constructed. -/
theorem colorable_of_normalDepth [Finite V] (D : NormalDepth G) (k : ℕ)
    (hG : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k) :
    G.Colorable (2 * k + 2) := by
  apply colorable_of_earlier_same_parity_neighbors G D.depth k D.edge_ne
  intro v
  exact (earlier_parity_neighbors_bound D hG v).trans hk

/-- The original Erdős #58 chromatic bound for every finite graph. -/
theorem finite_chromatic_bound [Finite V] (k : ℕ)
    (hG : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k) :
    G.chromaticNumber ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
  obtain ⟨D⟩ := normalDepth_exists G
  exact (colorable_of_normalDepth G D k hG hk).chromaticNumber_le

/-- The original chromatic bound, with no finiteness assumption on vertices. -/
theorem erdos_58_bound (k : ℕ)
    (hG : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k) :
    G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    chromatic_bound_of_finite
      (fun H k hH hcard => finite_chromatic_bound H k hH hcard) G k hG hk

/-- A complete graph copy attains the bound. The converse for positive k
is the remaining part of the full upstream theorem. -/
theorem erdos_58_clique_imp_equality (k : ℕ)
    (hG : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k)
    (hclique : (completeGraph (Fin (2 * k + 2))).IsContained G) :
    G.chromaticNumber = (2 * k + 2 : ℕ∞) := by
  apply le_antisymm (erdos_58_bound G k hG hk)
  have hle := chromaticNumber_mono_of_hom hclique.some.toHom
  simpa only [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hle

end

/-! ### Upstream module `Layer458.lean` -/

/-! ## Cycle arcs

Both actual arcs of an indexed simple cycle, and outside-root cycles.
-/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x r : V}

def cycleComplementArc (c : G.Walk x x) (i j : ℕ) :
    G.Walk (c.getVert j) (c.getVert i) := (c.drop j).append (c.take i)

theorem cycleComplementArc_eq (c : G.Walk x x) (i j : ℕ) :
    cycleComplementArc c i j = (c.drop j).append (c.take i) := by
  simp [cycleComplementArc]

theorem cycleComplementArc_length (c : G.Walk x x) {i j : ℕ}
    (hi : i ≤ c.length) (_hj : j ≤ c.length) :
    (cycleComplementArc c i j).length = c.length - j + i := by
  simp [cycleComplementArc, Walk.length_append, Walk.drop_length,
    Walk.take_length, Nat.min_eq_left hi]

theorem cycleComplementArc_support_subset (c : G.Walk x x) (i j : ℕ) :
    (cycleComplementArc c i j).support ⊆ c.support := by
  intro z hz
  simp only [cycleComplementArc, Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · rw [Walk.drop_support_eq_support_drop_min] at hz
    exact List.mem_of_mem_drop hz
  · rw [Walk.support_take] at hz
    exact List.mem_of_mem_take hz

theorem cycleComplementArc_isPath (c : G.Walk x x) (hc : c.IsCycle)
    {i j : ℕ} (hij : i < j) (hj : j < c.length) :
    (cycleComplementArc c i j).IsPath := by
  have hdrop : (c.drop j).IsPath := hc.isPath_drop (by omega)
  have htake : (c.take i).IsPath := hc.isPath_take (by omega)
  have hdis : (c.drop j).support.Disjoint (c.take i).support.tail := by
    intro z hz₁ hz₂
    obtain ⟨s, hs, hslen⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
    rw [Walk.drop_length] at hslen
    rw [Walk.drop_getVert] at hs
    have hz₂' : z ∈ (c.take i).support := List.mem_of_mem_tail hz₂
    obtain ⟨t, ht, htlen⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂'
    rw [Walk.take_length, Nat.min_eq_left (show i ≤ c.length by omega)] at htlen
    rw [Walk.take_getVert, Nat.min_eq_right htlen] at ht
    have hzx : z ≠ x := by
      intro hzx
      have hn := htake.support_nodup
      rw [← Walk.cons_tail_support] at hn
      exact (List.nodup_cons.mp hn).1 (hzx ▸ hz₂)
    have htpos : 1 ≤ t := by
      by_contra! ht0
      have hzero : t = 0 := by omega
      exact hzx (by simpa [hzero] using ht.symm)
    have heq := hc.getVert_injOn
      (show 1 ≤ j + s ∧ j + s ≤ c.length by omega)
      (show 1 ≤ t ∧ t ≤ c.length by omega) (hs.trans ht.symm)
    omega
  rw [Walk.isPath_def, cycleComplementArc, Walk.support_append]
  exact hdrop.support_nodup.append htake.support_nodup.tail hdis

/-- The complementary arc also closes through an outside common neighbor. -/
theorem outside_cycle_complement_witness (c : G.Walk x x) (hc : c.IsCycle)
    (hr : r ∉ c.support) {i j : ℕ} (hij : i < j) (hj : j < c.length)
    (hri : G.Adj r (c.getVert i)) (hrj : G.Adj r (c.getVert j)) :
    ∃ q : G.Walk (c.getVert i) (c.getVert i),
      q.IsCycle ∧ q.length = c.length - (j - i) + 2 := by
  let p := cycleComplementArc c i j
  have hp := cycleComplementArc_isPath c hc hij hj
  have hrp : r ∉ p.support := fun h ↦ hr (cycleComplementArc_support_subset c i j h)
  have hpath : (Walk.cons hrj p).IsPath := hp.cons hrp
  have hlen : p.length = c.length - j + i :=
    cycleComplementArc_length c (by omega) hj.le
  refine ⟨Walk.cons hri.symm (Walk.cons hrj p), ?_, ?_⟩
  · apply cycle_of_path_and_edge (Walk.cons hrj p) hpath hri.symm
    simp only [Walk.length_cons, hlen]
    omega
  · simp only [Walk.length_cons, hlen]
    omega

theorem outside_cycle_forward_witness (c : G.Walk x x) (hc : c.IsCycle)
    (hr : r ∉ c.support) {i j : ℕ} (hij : i < j) (hj : j < c.length)
    (hri : G.Adj r (c.getVert i)) (hrj : G.Adj r (c.getVert j)) :
    ∃ q : G.Walk (c.getVert j) (c.getVert j),
      q.IsCycle ∧ q.length = j - i + 2 := by
  let p := pathInterval c i j hij.le
  have hp : p.IsPath := by
    exact pathInterval_isPath_cycle c hc i j hij.le hj
  have hrp : r ∉ p.support := fun h ↦ hr (pathInterval_support_subset c i j hij.le h)
  have hpath : (Walk.cons hri p).IsPath := hp.cons hrp
  have hlen : p.length = j - i := pathInterval_length c i j hij.le hj.le
  refine ⟨Walk.cons hrj.symm (Walk.cons hri p), ?_, ?_⟩
  · apply cycle_of_path_and_edge (Walk.cons hri p) hpath hrj.symm
    simp only [Walk.length_cons, hlen]
    omega
  · simp only [Walk.length_cons, hlen]

/-- Both cyclic arc lengths occur as actual cycles through an exterior
common neighbor, independent of the chosen starting point of the cycle. -/
theorem outside_cycle_cyclic_arc_lengths (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hr : r ∉ c.support) (a b : ZMod c.length) (hba : b ≠ a)
    (hra : G.Adj r (c.getVert a.val)) (hrb : G.Adj r (c.getVert b.val)) :
    (b - a).val + 2 ∈ G.cycleLengths ∧
      c.length - (b - a).val + 2 ∈ G.cycleLengths := by
  have hne : b.val ≠ a.val := fun h ↦ hba (ZMod.val_injective _ h)
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rcases lt_or_gt_of_ne hne with hab | hab
  · have hd : (b - a).val = c.length - (a.val - b.val) := by
      have hnz : a - b ≠ 0 := fun h ↦ hba (sub_eq_zero.mp h).symm
      have : NeZero (a - b) := ⟨hnz⟩
      have hneg := ZMod.val_neg_of_ne_zero (a - b)
      rw [ZMod.val_sub hab.le] at hneg
      simpa only [neg_sub] using hneg
    obtain ⟨q, hq, hl⟩ := outside_cycle_complement_witness c hc hr hab ha hrb hra
    obtain ⟨p, hp, hpl⟩ := outside_cycle_forward_witness c hc hr hab ha hrb hra
    constructor
    · exact mem_cycleLengths_intro hq (by simpa only [hd] using hl)
    · refine mem_cycleLengths_intro hp ?_
      rw [hd]
      omega
  · have hd : (b - a).val = b.val - a.val := ZMod.val_sub hab.le
    obtain ⟨q, hq, hl⟩ := outside_cycle_forward_witness c hc hr hab hb hra hrb
    obtain ⟨p, hp, hpl⟩ := outside_cycle_complement_witness c hc hr hab hb hra hrb
    exact ⟨mem_cycleLengths_intro hq (by simpa only [hd] using hl),
      mem_cycleLengths_intro hp (by simpa only [hd] using hpl)⟩

theorem outside_cycle_cyclic_odd_lengths (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hodd : Odd c.length) (hr : r ∉ c.support)
    (a b : ZMod c.length) (hba : b ≠ a)
    (hra : G.Adj r (c.getVert a.val)) (hrb : G.Adj r (c.getVert b.val)) :
    (Odd (b - a).val → (b - a).val + 2 ∈ G.oddCycleLengths) ∧
      (Even (b - a).val → c.length - (b - a).val + 2 ∈ G.oddCycleLengths) := by
  obtain ⟨hforward, hbackward⟩ := outside_cycle_cyclic_arc_lengths c hc hr a b hba hra hrb
  constructor
  · intro hd
    obtain ⟨v, q, hq, hl⟩ := mem_cycleLengths hforward
    exact mem_oddCycleLengths_intro hq hl (hd.add_even (by simp))
  · intro hd
    obtain ⟨v, p, hp, hl⟩ := mem_cycleLengths hbackward
    refine mem_oddCycleLengths_intro hp hl ?_
    rw [Nat.odd_iff] at hodd ⊢
    rw [Nat.even_iff] at hd
    have := ZMod.val_lt (b - a)
    omega

/-! ## Local length counting -/

private def lengthSums (A B : Finset ℕ) : Finset ℕ :=
  (A.product B).image (fun ij => ij.1 + ij.2)

private theorem card_lengthSums_ge (A B : Finset ℕ)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card ≤ (lengthSums A B).card + 1 := by
  classical
  let a := A.max' ha
  let b := B.min' hb
  have ham : a ∈ A := A.max'_mem ha
  have hbm : b ∈ B := B.min'_mem hb
  let U := A.image (fun x => x + b)
  let W := (B.erase b).image (fun y => a + y)
  have hU : U.card = A.card := Finset.card_image_of_injective A (by
    intro x y h
    change x + b = y + b at h
    omega)
  have hW : W.card = (B.erase b).card :=
    Finset.card_image_of_injective _ (by
      intro x y h
      change a + x = a + y at h
      omega)
  have hd : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro z hzU hzW
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hzU
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hzW
    have hxle : x ≤ a := A.le_max' x hx
    have hyge : b ≤ y := B.min'_le y (Finset.mem_erase.mp hy).2
    have hyne : y ≠ b := (Finset.mem_erase.mp hy).1
    omega
  have hsub : U ∪ W ⊆ lengthSums A B := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hbm⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr
        ⟨(a, y), Finset.mem_product.mpr ⟨ham, (Finset.mem_erase.mp hy).2⟩, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hU, hW] at hle
  have herase := Finset.card_erase_add_one hbm
  omega

private theorem local_length_counting_parity_part
    (O X R : Finset ℕ) (L a q b : ℕ)
    (hcap : ∀ n ∈ O, n ≤ L)
    (hXcard : X.card = q + 1)
    (hminmem : a + 1 ∈ X)
    (hmin : ∀ x ∈ X, a + 1 ≤ x)
    (hR : R.Nonempty)
    (hRbounds : ∀ y ∈ R, 3 ≤ y ∧ y ≤ L + 1)
    (hRparity : ∀ y ∈ R, y % 2 = b)
    (hlocal : ∀ x ∈ X, x % 2 = a % 2 → x - a + 1 ∈ O)
    (hforward : ∀ x ∈ X, ∀ y ∈ R, Odd (x + y) → x + y ∈ O)
    (hbackward : ∀ x ∈ X, ∀ y ∈ R,
      Even (x + y) → x + (L + 4 - y) ∈ O) :
    q + R.card ≤ O.card := by
  classical
  let E := X.filter (fun x => x % 2 = a % 2)
  let V := X.filter (fun x => x % 2 ≠ a % 2)
  let F := E.image (fun x => x - a + 1)
  let Z := R.image (fun y => if b = a % 2 then y else L + 4 - y)
  let T := lengthSums V Z
  have hparts : E.card + V.card = X.card := by
    simpa only [E, V] using
      (Finset.card_filter_add_card_filter_not (s := X) (fun x => x % 2 = a % 2))
  have hV : V.Nonempty := by
    refine ⟨a + 1, Finset.mem_filter.mpr ⟨hminmem, ?_⟩⟩
    omega
  have hZ : Z.Nonempty := Finset.Nonempty.image hR _
  have hFcard : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    have hxge := hmin x (Finset.mem_filter.mp hx).1
    have hyge := hmin y (Finset.mem_filter.mp hy).1
    change x - a + 1 = y - a + 1 at heq
    omega
  have hZcard : Z.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    have hxle := (hRbounds x hx).2
    have hyle := (hRbounds y hy).2
    by_cases hba : b = a % 2
    · simp only [ite_eq_left hba] at heq
      exact heq
    · simp only [ite_eq_right hba] at heq
      omega
  have hFsub : F ⊆ O := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hx, hxp⟩ := Finset.mem_filter.mp hx
    exact hlocal x hx hxp
  have hTsub : T ⊆ O := by
    intro n hn
    obtain ⟨⟨v, z⟩, hvz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hv, hz⟩ := Finset.mem_product.mp hvz
    obtain ⟨hv, hvp⟩ := Finset.mem_filter.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hyp := hRparity y hy
    by_cases hba : b = a % 2
    · simp only [ite_eq_left hba]
      exact hforward v hv y hy (Nat.odd_iff.mpr (by omega))
    · simp only [ite_eq_right hba]
      apply hbackward v hv y hy
      refine ⟨(v + y) / 2, ?_⟩
      omega
  have hseparate : ∀ f ∈ F, ∀ t ∈ T, f < t := by
    intro f hf t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hx, hxp⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨v, z⟩, hvz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hv, hz⟩ := Finset.mem_product.mp hvz
    obtain ⟨hv, hvp⟩ := Finset.mem_filter.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hxge := hmin x hx
    have hvge := hmin v hv
    have hyle := (hRbounds y hy).2
    have hyp := hRparity y hy
    by_cases hba : b = a % 2
    · simp only [ite_eq_left hba]
      have hc : x + (L + 4 - y) ∈ O := by
        apply hbackward x hx y hy
        refine ⟨(x + y) / 2, ?_⟩
        omega
      have hcle := hcap _ hc
      omega
    · simp only [ite_eq_right hba]
      have hc : x + y ∈ O := hforward x hx y hy (Nat.odd_iff.mpr (by omega))
      have hcle := hcap _ hc
      omega
  have hd : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro n hnF hnT
    have hlt := hseparate n hnF n hnT
    omega
  have hsub : F ∪ T ⊆ O := Finset.union_subset hFsub hTsub
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hFcard] at hcard
  have hsum := card_lengthSums_ge V Z hV hZ
  change V.card + Z.card ≤ T.card + 1 at hsum
  rw [hZcard] at hsum
  omega

theorem local_length_counting (O X Y : Finset ℕ) (L a q : ℕ)
    (_hL : Odd L)
    (hcap : ∀ n ∈ O, n ≤ L)
    (hXcard : X.card = q + 1)
    (hminmem : a + 1 ∈ X)
    (hmin : ∀ x ∈ X, a + 1 ≤ x)
    (hY : Y.Nonempty)
    (hYbounds : ∀ y ∈ Y, 3 ≤ y ∧ y ≤ L + 1)
    (hlocal : ∀ x ∈ X, x % 2 = a % 2 → x - a + 1 ∈ O)
    (hforward : ∀ x ∈ X, ∀ y ∈ Y, Odd (x + y) → x + y ∈ O)
    (hbackward : ∀ x ∈ X, ∀ y ∈ Y,
      Even (x + y) → x + (L + 4 - y) ∈ O) :
    q + (Y.card + 1) / 2 ≤ O.card := by
  classical
  let E := Y.filter (fun y => y % 2 = 0)
  let D := Y.filter (fun y => y % 2 ≠ 0)
  have hparts : E.card + D.card = Y.card := by
    simpa only [E, D] using
      (Finset.card_filter_add_card_filter_not (s := Y) (fun y => y % 2 = 0))
  have hYpos : 0 < Y.card := Finset.card_pos.mpr hY
  have hclass : ∀ (R : Finset ℕ) (b : ℕ), R ⊆ Y → R.Nonempty →
      (∀ y ∈ R, y % 2 = b) → q + R.card ≤ O.card := by
    intro R b hsub hR hp
    exact local_length_counting_parity_part O X R L a q b hcap hXcard
      hminmem hmin hR (fun y hy => hYbounds y (hsub hy)) hp hlocal
      (fun x hx y hy => hforward x hx y (hsub hy))
      (fun x hx y hy => hbackward x hx y (hsub hy))
  by_cases hED : D.card ≤ E.card
  · have hE : E.Nonempty := Finset.card_pos.mp (by omega)
    have hcount := hclass E 0 (Finset.filter_subset _ _) hE
      (fun y hy => (Finset.mem_filter.mp hy).2)
    omega
  · have hD : D.Nonempty := Finset.card_pos.mp (by omega)
    have hcount := hclass D 1 (Finset.filter_subset _ _) hD (by
      intro y hy
      have hp := (Finset.mem_filter.mp hy).2
      omega)
    omega

/-! ## Joining cycles

Simple-path and cycle splicing with explicit support intersections.
-/

variable {V : Type*} {G : SimpleGraph V} {a b c : V}

theorem path_start_notMem_tail (p : G.Walk a b) (hp : p.IsPath) :
    a ∉ p.support.tail := by
  have hn := hp.support_nodup
  rw [← Walk.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1

theorem path_append_of_meet_only (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ z, z ∈ p.support → z ∈ q.support → z = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  apply hp.support_nodup.append hq.support_nodup.tail
  intro z hz₁ hz₂
  have hzb := hmeet z hz₁ (List.mem_of_mem_tail hz₂)
  exact path_start_notMem_tail q hq (hzb ▸ hz₂)

theorem cycle_of_two_paths (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ z, z ∈ p.support → z ∈ q.support → z = a ∨ z = b)
    (hlen : 3 ≤ p.length + q.length) :
    (p.append q.reverse).IsCycle := by
  apply hp.isCycle_append hq.reverse
  · intro z hz₁ hz₂
    have hzp := List.mem_of_mem_tail hz₁
    have hzq : z ∈ q.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using List.mem_of_mem_tail hz₂
    rcases hmeet z hzp hzq with hza | hzb
    · exact path_start_notMem_tail p hp (hza ▸ hz₁)
    · exact path_start_notMem_tail q.reverse hq.reverse (hzb ▸ hz₂)
  · rw [Walk.length_reverse]
    omega

theorem two_paths_cycle_length (p q : G.Walk a b) :
    (p.append q.reverse).length = p.length + q.length := by simp

/-! ## Fans

Fan-of-chords counting, with actual simple-cycle witnesses.
-/

variable {V : Type*} {G : SimpleGraph V} {a b x : V}

/-- Every odd difference of two neighbor positions has its own actual
odd simple-cycle length. -/
theorem fan_odd_differences_card_le (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∉ p.support) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ≤ p.length ∧ G.Adj x (p.getVert i))
    (hfin : G.oddCycleLengths.Finite) :
    (oddPositiveDifferences S).card ≤ G.oddCycleLengths.ncard := by
  classical
  have hmap : Set.MapsTo (fun d : ℕ ↦ d + 2)
      (↑(oddPositiveDifferences S) : Set ℕ) G.oddCycleLengths := by
    intro d hd
    obtain ⟨i, j, ⟨hi, hj, hlt, hodd⟩, rfl⟩ := mem_oddPositiveDifferences.mp hd
    apply fan_odd_cycle_length p hp hx hlt (hS j hj).1 (hS i hi).2 (hS j hj).2
    rw [Nat.odd_iff] at hodd
    omega
  have hinj : Set.InjOn (fun d : ℕ ↦ d + 2)
      (↑(oddPositiveDifferences S) : Set ℕ) := by
    intro i hi j hj hij
    dsimp at hij
    omega
  have hcard := Set.ncard_le_ncard_of_injOn _ hmap hinj hfin
  rw [Set.ncard_coe_finset] at hcard
  exact hcard

/-- Opposite-parity neighbors of an outside vertex give at least half as
many distinct odd lengths as the number of its path neighbors. -/
theorem fan_odd_cycle_count (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∉ p.support) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ≤ p.length ∧ G.Adj x (p.getVert i))
    (he : (S.filter Even).Nonempty) (ho : (S.filter Odd).Nonempty)
    (k : ℕ) (hsize : 2 * k + 1 ≤ S.card)
    (hfin : G.oddCycleLengths.Finite) : k ≤ G.oddCycleLengths.ncard := by
  exact (card_oddPositiveDifferences_ge S k he ho hsize).trans
    (fan_odd_differences_card_le p hp hx S hS hfin)

/-- If the outer fan cycle is odd, the fan has at least k+1 odd lengths.
The outer cycle itself is counted through its two end positions. -/
theorem odd_outer_fan_cycle_count (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∉ p.support) (hfirst : G.Adj x a) (hlast : G.Adj x b)
    (hcover : ∀ u, G.Adj x u → u ∈ p.support) (hodd : Odd p.length)
    (k : ℕ) (hdegree : 2 * k + 1 ≤ (G.neighborSet x).ncard)
    (hfin : G.oddCycleLengths.Finite) : k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  let S := pathNeighborPositions p x
  have h0 : 0 ∈ S := by
    rw [mem_pathNeighborPositions]
    simpa using hfirst
  have hL : p.length ∈ S := by
    rw [mem_pathNeighborPositions]
    simpa using hlast
  have hmax : ∀ i ∈ S, i ≤ p.length :=
    fun i hi ↦ ((mem_pathNeighborPositions p x i).mp hi).1
  have hsize : 2 * k + 1 ≤ S.card := by
    rw [pathNeighborPositions_card p hp hcover]
    exact hdegree
  exact (card_oddPositiveDifferences_ge_of_odd_endpoints S k p.length
    h0 hL hodd hmax hsize).trans
    (fan_odd_differences_card_le p hp hx S
      (fun i hi ↦ (mem_pathNeighborPositions p x i).mp hi) hfin)

/-! ## Fan paths

Actual simple paths and sumset counting for bipartite fans.
-/

variable {V : Type*} {G : SimpleGraph V} {a b r : V}

def pathLengths (G : SimpleGraph V) (u v : V) : Set ℕ :=
  {n | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n}

theorem pathLengths_finite [Finite V] (u v : V) : (pathLengths G u v).Finite := by
  classical
  let _ := Fintype.ofFinite V
  apply (Set.finite_Iio (Fintype.card V)).subset
  rintro n ⟨p, hp, rfl⟩
  exact hp.length_lt

theorem pathInterval_support_range (p : G.Walk a b) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) {z : V}
    (hz : z ∈ (pathInterval p i j hij).support) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = z := by
  obtain ⟨t, ht, htl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  rw [pathInterval_length p i j hij hj] at htl
  refine ⟨i + t, by omega, by omega, ?_⟩
  exact pathInterval_getVert p i j hij t (by omega) ▸ ht

/-- Join two disjoint path segments through one external vertex. -/
theorem path_via_external {u s t v : V} (q₁ : G.Walk u s) (q₂ : G.Walk t v)
    (h₁ : q₁.IsPath) (h₂ : q₂.IsPath)
    (hdis : ∀ z, z ∈ q₁.support → z ∈ q₂.support → False)
    (hr₁ : r ∉ q₁.support) (hr₂ : r ∉ q₂.support)
    (hrs : G.Adj r s) (hrt : G.Adj r t) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length = q₁.length + q₂.length + 2 := by
  let q := (q₁.concat hrs.symm).append (Walk.cons hrt q₂)
  refine ⟨q, ?_, ?_⟩
  · simp only [q, Walk.isPath_def, Walk.support_append, Walk.support_concat,
      Walk.support_cons, List.tail_cons]
    apply List.Nodup.append
    · simpa only [Walk.support_concat] using (h₁.concat hr₁ hrs.symm).support_nodup
    · exact h₂.support_nodup
    · intro z hz₁ hz₂
      rcases List.mem_append.mp hz₁ with hz₁ | hz₁
      · exact hdis z hz₁ hz₂
      · have hzr : z = r := by simpa using hz₁
        exact hr₂ (hzr ▸ hz₂)
  · simp only [q, Walk.length_append, Walk.length_concat, Walk.length_cons]
    omega

def pathBetween (p : G.Walk a b) (i j : ℕ) : G.Walk (p.getVert i) (p.getVert j) :=
  if h : i ≤ j then pathInterval p i j h else (pathInterval p j i (by omega)).reverse

theorem pathBetween_isPath (p : G.Walk a b) (hp : p.IsPath) (i j : ℕ) :
    (pathBetween p i j).IsPath := by
  unfold pathBetween
  split
  · exact pathInterval_isPath p hp _ _ _
  · exact (pathInterval_isPath p hp _ _ _).reverse

theorem pathBetween_length (p : G.Walk a b) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    (pathBetween p i j).length = ((i : ℤ) - j).natAbs := by
  unfold pathBetween
  split <;> rename_i h
  · rw [pathInterval_length p i j h hj]
    exact (Int.natAbs_natCast_sub_natCast_of_le h).symm
  · rw [Walk.length_reverse, pathInterval_length p j i (by omega) hi]
    exact (Int.natAbs_natCast_sub_natCast_of_ge (by omega)).symm

theorem pathBetween_support_range (p : G.Walk a b) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) {z : V}
    (hz : z ∈ (pathBetween p i j).support) :
    ∃ t, min i j ≤ t ∧ t ≤ max i j ∧ p.getVert t = z := by
  unfold pathBetween at hz
  split at hz <;> rename_i h
  · simpa [Nat.min_eq_left h, Nat.max_eq_right h] using
      pathInterval_support_range p h hj hz
  · simp only [Walk.support_reverse, List.mem_reverse] at hz
    simpa [Nat.min_eq_right (show j ≤ i by omega), Nat.max_eq_left (show j ≤ i by omega)] using
      pathInterval_support_range p (show j ≤ i by omega) hi hz

theorem fan_path_separated (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    {i j s t : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hs : s ≤ p.length) (ht : t ≤ p.length) (hsep : max i s < min t j)
    (hrs : G.Adj r (p.getVert s)) (hrt : G.Adj r (p.getVert t)) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧
      q.length = ((i : ℤ) - s).natAbs + ((t : ℤ) - j).natAbs + 2 := by
  have hsub : ∀ {u v : ℕ}, u ≤ p.length → v ≤ p.length →
      ∀ y ∈ (pathBetween p u v).support, y ∈ p.support := by
    intro u v hu hv y hy
    obtain ⟨w, _, _, hwy⟩ := pathBetween_support_range p hu hv hy
    exact hwy ▸ p.getVert_mem_support w
  obtain ⟨q, hq, hl⟩ := path_via_external (pathBetween p i s) (pathBetween p t j)
    (pathBetween_isPath p hp _ _) (pathBetween_isPath p hp _ _)
    (by
      intro z hz₁ hz₂
      obtain ⟨u, _, hu, huz⟩ := pathBetween_support_range p hi hs hz₁
      obtain ⟨v, hv, hvL, hvz⟩ := pathBetween_support_range p ht hj hz₂
      have huL : u ≤ p.length := hu.trans (max_le hi hs)
      have hvL : v ≤ p.length := hvL.trans (max_le ht hj)
      have heq := hp.getVert_injOn huL hvL (huz.trans hvz.symm)
      omega)
    (fun hz => hr (hsub hi hs r hz)) (fun hz => hr (hsub ht hj r hz)) hrs hrt
  exact ⟨q, hq, by simpa only [pathBetween_length p hi hs, pathBetween_length p ht hj] using hl⟩

def parityPathLengths (G : SimpleGraph V) (u v : V) (ε : ℕ) : Set ℕ :=
  pathLengths G u v ∩ {n | n % 2 = ε}

theorem parityPathLengths_finite [Finite V] (u v : V) (ε : ℕ) :
    (parityPathLengths G u v ε).Finite :=
  (pathLengths_finite u v).subset Set.inter_subset_left

/-- Lengths of actual simple paths whose entire support lies in `W`. -/
def pathLengthsWithin (G : SimpleGraph V) (W : Set V) (u v : V) : Set ℕ :=
  {n | ∃ q : G.Walk u v, q.IsPath ∧ q.length = n ∧ ∀ z ∈ q.support, z ∈ W}

def parityPathLengthsWithin (G : SimpleGraph V) (W : Set V)
    (u v : V) (ε : ℕ) : Set ℕ :=
  pathLengthsWithin G W u v ∩ {n | n % 2 = ε}

theorem parityPathLengthsWithin_finite [Finite V] (W : Set V) (u v : V) (ε : ℕ) :
    (parityPathLengthsWithin G W u v ε).Finite := by
  apply (parityPathLengths_finite u v ε).subset
  rintro n ⟨⟨q, hq, hl, _⟩, he⟩
  exact ⟨⟨q, hq, hl⟩, he⟩

theorem mem_pathLengthsWithin_iff {n : ℕ} :
    n ∈ pathLengthsWithin G W u v ↔
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = n ∧ ∀ z ∈ q.support, z ∈ W := Iff.rfl

theorem mem_pathLengthsWithin {n : ℕ} {q : G.Walk u v}
    (hq : q.IsPath) (hl : q.length = n)
    (hwithin : ∀ z ∈ q.support, z ∈ W) :
    n ∈ pathLengthsWithin G W u v := ⟨q, hq, hl, hwithin⟩

theorem parityPathLengthsWithin_eq {n : ℕ} {ε : ℕ} :
    n ∈ parityPathLengthsWithin G W u v ε ↔
      n ∈ pathLengthsWithin G W u v ∧ n % 2 = ε := by
  simp [parityPathLengthsWithin]

set_option backward.isDefEq.respectTransparency.types false in
/-- Mapping from an induced graph preserves simple paths, their lengths and their support bound. -/
theorem parityPathLengths_induce_subset (W : Set V) (u v : W) (ε : ℕ) :
    parityPathLengths (G.induce W) u v ε ⊆
      parityPathLengthsWithin G W u.val v.val ε := by
  rintro n ⟨⟨q, hq, hl⟩, he⟩
  let f : G.induce W →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨⟨q.map f, hq.map Subtype.val_injective,
    (Walk.length_map f q).trans hl, ?_⟩, he⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact w.property

/-- The elementary sumset bound transferred to any finite set of witnessed
nonnegative integer lengths. Both sum and difference families use this bridge. -/
theorem affine_differences_card_bound (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty)
    (P : Set ℕ) (hP : P.Finite) (c : ℤ)
    (hw : ∀ s ∈ A, ∀ t ∈ B, 0 ≤ c + s - t ∧ (c + s - t).toNat ∈ P) :
    A.card + B.card ≤ P.ncard + 1 := by
  classical
  let D := signedDifferences A B
  have hD : ∀ z ∈ D, 0 ≤ c + z ∧ (c + z).toNat ∈ P := by
    intro z hz
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_signedDifferences.mp hz
    simpa only [sub_eq_add_neg, add_assoc] using hw s hs t ht
  have hinj : Set.InjOn (fun z : ℤ => (c + z).toNat) (D : Set ℤ) := by
    intro z hz w hw heq
    have hzpos := (hD z hz).1
    have hwpos := (hD w hw).1
    change (c + z).toNat = (c + w).toNat at heq
    omega
  have hcard := Set.ncard_le_ncard_of_injOn (fun z : ℤ => (c + z).toNat)
    (fun z hz => (hD z hz).2) hinj hP
  have hdiff := card_signedDifferences_ge A B ha hb
  simp only [Set.ncard_coe_finset] at hcard
  change (signedDifferences A B).card ≤ P.ncard at hcard
  omega

theorem pathBetween_support_subset (p : G.Walk a b) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    (pathBetween p i j).support ⊆ p.support := by
  intro z hz
  obtain ⟨t, _, _, htz⟩ := pathBetween_support_range p hi hj hz
  exact htz ▸ p.getVert_mem_support t

theorem root_to_path_witness (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    {s j : ℕ} (hs : s ≤ p.length) (hj : j ≤ p.length)
    (hrs : G.Adj r (p.getVert s)) :
    ∃ q : G.Walk r (p.getVert j), q.IsPath ∧ q.length = ((s : ℤ) - j).natAbs + 1 := by
  refine ⟨.cons hrs (pathBetween p s j), ?_, ?_⟩
  · exact (pathBetween_isPath p hp s j).cons
      (fun hz => hr (pathBetween_support_subset p hs hj hz))
  · simp only [Walk.length_cons, pathBetween_length p hs hj]

theorem root_to_path_parity (s j : ℕ) (hs : Even s) :
    (((s : ℤ) - j).natAbs + 1) % 2 = (j + 1) % 2 := by
  rw [Nat.even_iff] at hs
  rcases le_total s j with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    omega

/-- A fan root has at least half as many distinct path lengths to any path
vertex as it has spokes. All lengths have the same parity. -/
theorem fan_root_many_paths [Finite V] (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s)
    {j k : ℕ} (hj : j ≤ p.length) (hsize : 2 * k + 1 ≤ S.card) :
    k + 1 ≤ (parityPathLengths G r (p.getVert j) ((j + 1) % 2)).ncard := by
  classical
  let X := S.image (fun s : ℕ => (s : ℤ) - j)
  let T := (X.image Int.natAbs).image (fun n => n + 1)
  have hX : X.card = S.card := Finset.card_image_of_injective _ (by
    intro s t heq
    change (s : ℤ) - j = (t : ℤ) - j at heq
    omega)
  have hT : T.card = (X.image Int.natAbs).card :=
    Finset.card_image_of_injective _ (by
      intro n m heq
      change n + 1 = m + 1 at heq
      omega)
  have hsub : (T : Set ℕ) ⊆ parityPathLengths G r (p.getVert j) ((j + 1) % 2) := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hsL, hrs, hseven⟩ := hS s hs
    exact ⟨root_to_path_witness p hp hr hsL hj hrs, root_to_path_parity s j hseven⟩
  have hcard := Set.ncard_le_ncard hsub (parityPathLengths_finite _ _ _)
  simp only [Set.ncard_coe_finset] at hcard
  have hfold := card_le_two_mul_card_natAbs_image X
  omega

theorem fan_gap_parity (i j s t : ℕ) (hs : Even s) (ht : Even t) :
    (((i : ℤ) - s).natAbs + ((t : ℤ) - j).natAbs + 2) % 2 = (i + j) % 2 := by
  rw [Nat.even_iff] at hs ht
  rcases le_total i s with his | hsi <;> rcases le_total t j with htj | hjt
  · rw [Int.natAbs_natCast_sub_natCast_of_le his, Int.natAbs_natCast_sub_natCast_of_le htj]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le his, Int.natAbs_natCast_sub_natCast_of_ge hjt]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge hsi, Int.natAbs_natCast_sub_natCast_of_le htj]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge hsi, Int.natAbs_natCast_sub_natCast_of_ge hjt]
    omega

theorem fan_separated_mem (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    {i j s t : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hs : s ≤ p.length) (ht : t ≤ p.length) (hsep : max i s < min t j)
    (hrs : G.Adj r (p.getVert s)) (hrt : G.Adj r (p.getVert t))
    (hseven : Even s) (hteven : Even t) :
    ((i : ℤ) - s).natAbs + ((t : ℤ) - j).natAbs + 2 ∈
      parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2) :=
  ⟨fan_path_separated p hp hr hi hj hs ht hsep hrs hrt, fan_gap_parity i j s t hseven hteven⟩

section PairFamilies

variable [Finite V] (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
variable {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i < j)
variable (A B : Finset ℕ) (ha : A.Nonempty) (hb : B.Nonempty)
variable (hA : ∀ s ∈ A, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s)
variable (hB : ∀ t ∈ B, t ≤ p.length ∧ G.Adj r (p.getVert t) ∧ Even t)

include hp hr hi hj hij ha hb hA hB

omit hij in
theorem fan_left_middle_card (hleft : ∀ s ∈ A, s ≤ i)
    (hmiddle : ∀ t ∈ B, i < t ∧ t < j) :
    A.card + B.card ≤
      (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)).ncard + 1 := by
  classical
  let X := A.image (fun s : ℕ => -(s : ℤ))
  let Y := B.image (fun t : ℕ => (t : ℤ))
  have hX : X.card = A.card := Finset.card_image_of_injective _ (by
    intro s t h; change -(s : ℤ) = -(t : ℤ) at h; omega)
  have hY : Y.card = B.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hbound := affine_differences_card_bound X Y (ha.image _) (hb.image _)
    (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2))
    (parityPathLengths_finite _ _ _) ((i : ℤ) + j + 2) (by
      intro zs hzs zt hzt
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hzs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzt
      have hsi := hleft s hs
      obtain ⟨hit, htj⟩ := hmiddle t ht
      obtain ⟨hsL, hrs, hse⟩ := hA s hs
      obtain ⟨htL, hrt, hte⟩ := hB t ht
      have hmem := fan_separated_mem p hp hr hi hj hsL htL
        (by omega) hrs hrt hse hte
      rw [Int.natAbs_natCast_sub_natCast_of_ge hsi,
        Int.natAbs_natCast_sub_natCast_of_le htj.le] at hmem
      have heq : ((i : ℤ) + j + 2 + -(s : ℤ) - t).toNat = i - s + (j - t) + 2 := by omega
      exact ⟨by omega, heq.symm ▸ hmem⟩)
  omega

omit hij in
theorem fan_middle_right_card (hmiddle : ∀ s ∈ A, i < s ∧ s < j)
    (hright : ∀ t ∈ B, j ≤ t) :
    A.card + B.card ≤
      (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)).ncard + 1 := by
  classical
  let X := A.image (fun s : ℕ => (s : ℤ))
  let Y := B.image (fun t : ℕ => -(t : ℤ))
  have hX : X.card = A.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hY : Y.card = B.card := Finset.card_image_of_injective _ (by
    intro s t h; change -(s : ℤ) = -(t : ℤ) at h; omega)
  have hbound := affine_differences_card_bound X Y (ha.image _) (hb.image _)
    (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2))
    (parityPathLengths_finite _ _ _) (2 - (i : ℤ) - j) (by
      intro zs hzs zt hzt
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hzs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzt
      obtain ⟨his, hsj⟩ := hmiddle s hs
      have hjt := hright t ht
      obtain ⟨hsL, hrs, hse⟩ := hA s hs
      obtain ⟨htL, hrt, hte⟩ := hB t ht
      have hmem := fan_separated_mem p hp hr hi hj hsL htL
        (by omega) hrs hrt hse hte
      rw [Int.natAbs_natCast_sub_natCast_of_le his.le,
        Int.natAbs_natCast_sub_natCast_of_ge hjt] at hmem
      have heq : (2 - (i : ℤ) - j + s - -(t : ℤ)).toNat = s - i + (t - j) + 2 := by omega
      exact ⟨by omega, heq.symm ▸ hmem⟩)
  omega

theorem fan_left_right_card (hleft : ∀ s ∈ A, s ≤ i)
    (hright : ∀ t ∈ B, j ≤ t) :
    A.card + B.card ≤
      (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)).ncard + 1 := by
  classical
  let X := B.image (fun t : ℕ => (t : ℤ))
  let Y := A.image (fun s : ℕ => (s : ℤ))
  have hX : X.card = B.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hY : Y.card = A.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hbound := affine_differences_card_bound X Y (hb.image _) (ha.image _)
    (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2))
    (parityPathLengths_finite _ _ _) (2 + (i : ℤ) - j) (by
      intro zt hzt zs hzs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzt
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hzs
      have hsi := hleft s hs
      have hjt := hright t ht
      obtain ⟨hsL, hrs, hse⟩ := hA s hs
      obtain ⟨htL, hrt, hte⟩ := hB t ht
      have hmem := fan_separated_mem p hp hr hi hj hsL htL
        (by omega) hrs hrt hse hte
      rw [Int.natAbs_natCast_sub_natCast_of_ge hsi,
        Int.natAbs_natCast_sub_natCast_of_ge hjt] at hmem
      have heq : (2 + (i : ℤ) - j + t - s).toNat = i - s + (t - j) + 2 := by omega
      exact ⟨by omega, heq.symm ▸ hmem⟩)
  omega

end PairFamilies

theorem fan_path_vertices_two_lengths [Finite V] (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) {i j m : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (him : i < m) (hmj : m < j)
    (h0 : G.Adj r (p.getVert 0)) (hm : G.Adj r (p.getVert m))
    (hL : G.Adj r (p.getVert p.length)) (hme : Even m) (hLe : Even p.length) :
    2 ≤ (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)).ncard := by
  classical
  let P := parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)
  have hD : j - i ∈ P := ⟨⟨pathInterval p i j (by omega),
      pathInterval_isPath p hp i j (by omega), pathInterval_length p i j (by omega) hj⟩,
      by change (j - i) % 2 = (i + j) % 2; omega⟩
  have hX := fan_separated_mem p hp hr hi hj (Nat.zero_le _) (show m ≤ p.length by omega)
    (by omega) h0 hm (by simp) hme
  have hY := fan_separated_mem p hp hr hi hj (show m ≤ p.length by omega) (le_refl _)
    (by omega) hm hL hme hLe
  have hZ := fan_separated_mem p hp hr hi hj (Nat.zero_le _) (le_refl _)
    (by omega) h0 hL (by simp) hLe
  rw [Int.natAbs_natCast_sub_natCast_of_ge (Nat.zero_le i),
    Int.natAbs_natCast_sub_natCast_of_le hmj.le] at hX
  rw [Int.natAbs_natCast_sub_natCast_of_le him.le,
    Int.natAbs_natCast_sub_natCast_of_ge hj] at hY
  rw [Int.natAbs_natCast_sub_natCast_of_ge (Nat.zero_le i),
    Int.natAbs_natCast_sub_natCast_of_ge hj] at hZ
  by_contra hn
  have hsub : P.Subsingleton := (Set.ncard_le_one (parityPathLengths_finite _ _ _)).mp (by omega)
  have hDX := hsub hD hX
  have hDY := hsub hD hY
  have hDZ := hsub hD hZ
  omega

/-- Any two path vertices in an even-spoked fan are connected by at least
k+1 actual simple paths with distinct lengths of one common parity. -/
theorem fan_path_vertices_many_paths [Finite V] (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s)
    (h0 : 0 ∈ S) (hL : p.length ∈ S)
    {i j k : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i < j)
    (hk : 1 ≤ k) (hsize : 2 * k + 1 ≤ S.card) :
    k + 1 ≤ (parityPathLengths G (p.getVert i) (p.getVert j) ((i + j) % 2)).ncard := by
  classical
  let A := S.filter (fun s => s ≤ i)
  let BC := S.filter (fun s => ¬s ≤ i)
  let B := BC.filter (fun s => s < j)
  let C := BC.filter (fun s => ¬s < j)
  have hpart₁ : A.card + BC.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun s => s ≤ i)
  have hpart₂ : B.card + C.card = BC.card :=
    Finset.card_filter_add_card_filter_not (s := BC) (fun s => s < j)
  have hA0 : 0 ∈ A := Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩
  have hCL : p.length ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hL, by omega⟩, by omega⟩
  have ha : A.Nonempty := ⟨0, hA0⟩
  have hc : C.Nonempty := ⟨p.length, hCL⟩
  have hA : ∀ s ∈ A, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s := by
    intro s hs
    exact hS s (Finset.mem_filter.mp hs).1
  have hB : ∀ s ∈ B, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s := by
    intro s hs
    exact hS s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have hC : ∀ s ∈ C, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s := by
    intro s hs
    exact hS s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have hleft : ∀ s ∈ A, s ≤ i := by intro s hs; exact (Finset.mem_filter.mp hs).2
  have hmiddle : ∀ s ∈ B, i < s ∧ s < j := by
    intro s hs
    obtain ⟨hsBC, hsj⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hsi⟩ := Finset.mem_filter.mp hsBC
    exact ⟨by omega, hsj⟩
  have hright : ∀ s ∈ C, j ≤ s := by
    intro s hs
    exact Nat.le_of_not_gt (Finset.mem_filter.mp hs).2
  have hAC := fan_left_right_card p hp hr hi hj hij A C ha hc hA hC hleft hright
  by_cases hb : B.Nonempty
  · by_cases hk₂ : 2 ≤ k
    · have hAB := fan_left_middle_card p hp hr hi hj A B ha hb hA hB hleft hmiddle
      have hBC := fan_middle_right_card p hp hr hi hj B C hb hc hB hC hmiddle hright
      omega
    · have hk₁ : k = 1 := by omega
      obtain ⟨m, hm⟩ := hb
      have hmid := hmiddle m hm
      have hms := hB m hm
      have hLs := hS p.length hL
      have h0s := hS 0 h0
      simpa only [hk₁] using fan_path_vertices_two_lengths p hp hr hi hj hmid.1 hmid.2
        h0s.2.1 hms.2.1 hLs.2.1 hms.2.2 hLs.2.2
  · have hB0 : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
    omega

theorem parityPathLengths_comm (u v : V) (ε : ℕ) :
    parityPathLengths G u v ε = parityPathLengths G v u ε := by
  ext n
  constructor <;> rintro ⟨⟨p, hp, hl⟩, he⟩ <;>
    exact ⟨⟨p.reverse, hp.reverse, by simpa only [Walk.length_reverse] using hl⟩, he⟩

/-- Gyárfás's fan path lemma, with actual simple walks and exact common parity.
The selected spokes may be any even positions including both path endpoints. -/
theorem bipartite_fan_many_paths [Finite V] (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s)
    (h0 : 0 ∈ S) (hL : p.length ∈ S) {k : ℕ} (hk : 1 ≤ k)
    (hsize : 2 * k + 1 ≤ S.card) {u v : V} (hne : u ≠ v)
    (hu : u = r ∨ u ∈ p.support) (hv : v = r ∨ v ∈ p.support) :
    ∃ ε < 2, k + 1 ≤ (parityPathLengths G u v ε).ncard := by
  classical
  rcases hu with hu | hu
  · subst u
    rcases hv with hv | hv
    · exact (hne hv.symm).elim
    · obtain ⟨j, hjv, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      refine ⟨(j + 1) % 2, Nat.mod_lt _ (by omega), ?_⟩
      simpa only [hjv] using fan_root_many_paths p hp hr S hS hj hsize
  · rcases hv with hv | hv
    · subst v
      obtain ⟨i, hiu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      refine ⟨(i + 1) % 2, Nat.mod_lt _ (by omega), ?_⟩
      rw [parityPathLengths_comm]
      simpa only [hiu] using fan_root_many_paths p hp hr S hS hi hsize
    · obtain ⟨i, hiu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      obtain ⟨j, hjv, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      have hijne : i ≠ j := by
        intro h
        subst j
        exact hne (hiu.symm.trans hjv)
      refine ⟨(i + j) % 2, Nat.mod_lt _ (by omega), ?_⟩
      rcases lt_or_gt_of_ne hijne with hij | hji
      · simpa only [hiu, hjv] using fan_path_vertices_many_paths p hp hr S hS h0 hL
          hi hj hij hk hsize
      · rw [parityPathLengths_comm]
        simpa only [hiu, hjv, Nat.add_comm] using fan_path_vertices_many_paths p hp hr S hS h0 hL
          hj hi hji hk hsize

set_option backward.isDefEq.respectTransparency.types false in
/-- The fan lemma with a support bound retained for later composition with external connectors. -/
theorem bipartite_fan_many_paths_within [Finite V] (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ p.length ∧ G.Adj r (p.getVert s) ∧ Even s)
    (h0 : 0 ∈ S) (hL : p.length ∈ S) {k : ℕ} (hk : 1 ≤ k)
    (hsize : 2 * k + 1 ≤ S.card) {u v : V} (hne : u ≠ v)
    (hu : u = r ∨ u ∈ p.support) (hv : v = r ∨ v ∈ p.support) :
    ∃ ε < 2, k + 1 ≤
      (parityPathLengthsWithin G {z | z = r ∨ z ∈ p.support} u v ε).ncard := by
  classical
  let W : Set V := {z | z = r ∨ z ∈ p.support}
  have hw : ∀ z ∈ p.support, z ∈ W := fun z hz => Or.inr hz
  let q := p.induce W hw
  let rr : W := ⟨r, Or.inl rfl⟩
  let uu : W := ⟨u, hu⟩
  let vv : W := ⟨v, hv⟩
  let f : G.induce W →g G := ⟨Subtype.val, fun h => h⟩
  have hm : q.map f = p := Walk.map_induce p hw
  have hq : q.IsPath := Walk.IsPath.of_map (by rw [hm]; exact hp)
  have hl : q.length = p.length := by
    exact (Walk.length_map f q).symm.trans (congrArg Walk.length hm)
  have hg (s : ℕ) : (q.getVert s).val = p.getVert s := by
    exact (Walk.getVert_map f q s).symm.trans
      (congrArg (fun w : G.Walk a b => w.getVert s) hm)
  have hsupp (z : W) : z ∈ q.support ↔ z.val ∈ p.support := by
    simpa only [q, Walk.support_induce] using List.mem_attachWith hw z
  have hrq : rr ∉ q.support := fun h => hr ((hsupp rr).mp h)
  have hSq : ∀ s ∈ S, s ≤ q.length ∧
      (G.induce W).Adj rr (q.getVert s) ∧ Even s := by
    intro s hs
    obtain ⟨hsl, hsr, hse⟩ := hS s hs
    refine ⟨by rwa [hl], induce_adj.mpr ?_, hse⟩
    change G.Adj r (q.getVert s).val
    rwa [hg]
  have huq : uu = rr ∨ uu ∈ q.support := by
    rcases hu with hu | hu
    · exact Or.inl (Subtype.ext hu)
    · exact Or.inr ((hsupp uu).mpr hu)
  have hvq : vv = rr ∨ vv ∈ q.support := by
    rcases hv with hv | hv
    · exact Or.inl (Subtype.ext hv)
    · exact Or.inr ((hsupp vv).mpr hv)
  obtain ⟨ε, hε, hn⟩ := bipartite_fan_many_paths q hq hrq S hSq h0
    (by rwa [hl]) hk hsize (fun h => hne (congrArg Subtype.val h)) huq hvq
  refine ⟨ε, hε, hn.trans ?_⟩
  exact Set.ncard_le_ncard (parityPathLengths_induce_subset W uu vv ε)
    (parityPathLengthsWithin_finite W u v ε)

theorem bipartite_neighbor_fan_many_paths_within [Finite V]
    (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    (h0 : G.Adj r a) (hL : G.Adj r b)
    (he : ∀ s ∈ pathNeighborPositions p r, Even s) {k : ℕ} (hk : 1 ≤ k)
    (hsize : 2 * k + 1 ≤ (pathNeighborPositions p r).card)
    {u v : V} (hne : u ≠ v) (hu : u = r ∨ u ∈ p.support) (hv : v = r ∨ v ∈ p.support) :
    ∃ ε < 2, k + 1 ≤
      (parityPathLengthsWithin G {z | z = r ∨ z ∈ p.support} u v ε).ncard := by
  apply bipartite_fan_many_paths_within p hp hr (pathNeighborPositions p r) _ _ _
    hk hsize hne hu hv
  · intro s hs
    exact ⟨(mem_pathNeighborPositions p r s).mp hs |>.1,
      (mem_pathNeighborPositions p r s).mp hs |>.2, he s hs⟩
  · exact (mem_pathNeighborPositions p r 0).mpr ⟨Nat.zero_le _, by simpa using h0⟩
  · exact (mem_pathNeighborPositions p r p.length).mpr ⟨le_refl _, by simpa using hL⟩

/-! ## Remaining configurations -/

/-- Precisely the finite positive-k equality implication still missing.
This is a proposition definition, not an axiom or a proved theorem. -/
def FinitePositiveEquality : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ),
    0 < k → G.oddCycleLengths.Finite → G.oddCycleLengths.ncard ≤ k →
      G.chromaticNumber = ((2 * k + 2 : ℕ) : ℕ∞) →
        (completeGraph (Fin (2 * k + 2))).IsContained G

/-- The completed bound, clique direction, zero case and compactness reduce
the full original statement to only the finite positive-k equality implication. -/
theorem statement_iff_finite_positive_equality :
    Statement.{u} ↔ FinitePositiveEquality.{u} := by
  constructor
  · intro h V hV G k hpos hG hk heq
    exact (Erdos58.statement_apply h G k hG hk).2.mp heq
  · intro h
    refine statement_of_finite ?_
    apply finiteStatement_intro
    intro W _ H k hG hk
    refine ⟨finite_chromatic_bound H k hG hk, ⟨?_, ?_⟩⟩
    · intro heq
      by_cases hzero : k = 0
      · subst k
        exact (erdos_58_zero H hG hk).2.mp (by simpa using heq)
      · exact h H k (Nat.pos_of_ne_zero hzero) hG hk heq
    · intro hclique
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
          erdos_58_clique_imp_equality H k hG hk hclique

/-- The clique consequence of Gyárfás's finite structural theorem, stated as a
proposition so that the reduction below is explicit about the structural input.
It is proved by `Erdos58.finite_gyarfas`. -/
@[expose] def FiniteGyarfas : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ),
    0 < k → G.Connected →
    (∀ v : V, (G.induce {w | w ≠ v}).Connected) →
    (∀ v : V, 2 * k + 1 ≤ (G.neighborSet v).ncard) →
    G.oddCycleLengths.Finite → G.oddCycleLengths.ncard = k →
      (completeGraph (Fin (2 * k + 2))).IsContained G

/-- Conditional form: the published finite structural input suffices for the
full original statement. All critical-core, connectivity, degree and
compactness bridges are proved; `hstruct` is the only remaining hypothesis,
and it is discharged in the finite Gyárfás capstone. -/
theorem statement_of_finite_gyarfas (hstruct : FiniteGyarfas.{u}) : Statement.{u} := by
  apply statement_iff_finite_positive_equality.mpr
  intro V hV G k hpos hG hk heq
  have hnot : ¬ G.Colorable (2 * k + 1) := by
    intro hc
    have hle := hc.chromaticNumber_le
    rw [heq] at hle
    norm_cast at hle
    omega
  obtain ⟨s, hs, hconn, hdeleted, hdegree⟩ :=
    exists_induced_connected_degree_core hnot (by omega)
  let f := Copy.induce G s
  have hfin : (G.induce s).oddCycleLengths.Finite := f.oddCycleLengths_finite hG
  have hjk : (G.induce s).oddCycleLengths.ncard ≤ k :=
    (f.oddCycleLengths_ncard_le hG).trans hk
  have hcount : (G.induce s).oddCycleLengths.ncard = k := by
    apply le_antisymm hjk
    by_contra! hlt
    have hbound := finite_chromatic_bound (G.induce s)
      (G.induce s).oddCycleLengths.ncard hfin le_rfl
    have hle : ((2 * (G.induce s).oddCycleLengths.ncard + 2 : ℕ) : ℕ∞) ≤
        ((2 * k + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2 * (G.induce s).oddCycleLengths.ncard + 2 ≤
        2 * k + 1 by omega)
    exact hs.not_colorable (chromaticNumber_le_iff_colorable.mp (hbound.trans hle))
  exact (hstruct (G.induce s) k hpos hconn hdeleted hdegree hfin hcount).trans ⟨f⟩

end

/-! ### Upstream module `Layer558.lean` -/

/-! ## Cycle degrees -/

/-! Degree bound at the root of an actual odd simple cycle containing all
of its neighbors, using the exact path obtained by removing that root. -/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x : V}

/-- An odd simple cycle that contains all neighbors of its root forces
the root degree to be at most twice the number of odd cycle lengths. -/
theorem odd_cycle_root_degree_le (c : G.Walk x x) (hc : c.IsCycle)
    (hodd : Odd c.length)
    (hcover : ∀ u, G.Adj x u → u ∈ c.support)
    (hfin : G.oddCycleLengths.Finite) :
    (G.neighborSet x).ncard ≤ 2 * G.oddCycleLengths.ncard := by
  by_contra hdegree
  have hdegree' : 2 * G.oddCycleLengths.ncard + 1 ≤ (G.neighborSet x).ncard := by
    omega
  have hpathodd : Odd (cycleWithoutRoot c hc).length := by
    rw [cycleWithoutRoot_length, Nat.odd_iff]
    rw [Nat.odd_iff] at hodd
    have := hc.three_le_length
    omega
  have hcount := odd_outer_fan_cycle_count (cycleWithoutRoot c hc)
    (cycleWithoutRoot_isPath c hc) (cycleWithoutRoot_root_notMem c hc)
    (cycleWithoutRoot_first_edge c hc) (cycleWithoutRoot_last_edge c hc)
    (cycleWithoutRoot_covers_neighbors c hc hcover) hpathodd
    G.oddCycleLengths.ncard hdegree' hfin
  omega

/-! ## Endpoint chord paths -/

/-! Actual endpoint-to-endpoint paths made from internal endpoint chords
of a simple path. Every witness remains inside the original path support. -/

variable {V : Type*} {G : SimpleGraph V} {a b : V}

theorem pathBetween_start_notMem (p : G.Walk a b) (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hi0 : 0 < i) (hj0 : 0 < j) :
    a ∉ (pathBetween p i j).support := by
  intro ha
  obtain ⟨t, htmin, htmax, hta⟩ := pathBetween_support_range p hi hj ha
  have htL : t ≤ p.length := htmax.trans (max_le hi hj)
  have heq : t = 0 := hp.getVert_injOn htL (Nat.zero_le _)
    (hta.trans p.getVert_zero.symm)
  have := lt_min hi0 hj0
  omega

theorem pathBetween_length_dist (p : G.Walk a b) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    (pathBetween p i j).length = Nat.dist i j := by
  rw [pathBetween_length p hi hj]
  rcases le_total i j with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

/-- Open with the chord from the first endpoint, then follow the suffix. -/
theorem endpoint_chord_suffix_mem (p : G.Walk a b) (hp : p.IsPath)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ p.length)
    (hai : G.Adj a (p.getVert i)) :
    p.length - i + 1 ∈ pathLengthsWithin G {z | z ∈ p.support} a b := by
  let q := (Walk.cons hai (pathBetween p i p.length)).copy rfl p.getVert_length
  refine mem_pathLengthsWithin (q := q) ?_ ?_ ?_
  · simpa only [q, Walk.isPath_copy] using
      (pathBetween_isPath p hp i p.length).cons
        (pathBetween_start_notMem p hp hi (le_refl _) hi0 (by omega))
  · simp only [q, Walk.length_copy, Walk.length_cons, pathBetween_length_dist p hi (le_refl _),
      Nat.dist_eq_sub_of_le hi]
  · intro z hz
    change z ∈ p.support
    simp only [q, Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simpa only [Walk.getVert_zero] using p.getVert_mem_support 0
    · exact pathBetween_support_subset p hi (le_refl _) hz

/-! ## Endpoint fans -/

/-! Trim a covered endpoint neighborhood to a genuine fan, retaining all
neighbors; too few odd lengths then force every spoke position even. -/

variable {V : Type*} {G : SimpleGraph V} {a b r : V}

theorem induce_neighbor_ncard_eq_of_all_neighbors {W : Set V} (r : W)
    (hcover : ∀ u, G.Adj r.val u → u ∈ W) :
    ((G.induce W).neighborSet r).ncard = (G.neighborSet r.val).ncard := by
  have himage : Subtype.val '' (G.induce W).neighborSet r = G.neighborSet r.val := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      exact ⟨⟨u, hcover u hu⟩, hu, rfl⟩
  rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem pathNeighborPositions_induce_map {W : Set V} {a b : W}
    (p : (G.induce W).Walk a b) (r : W) :
    pathNeighborPositions (p.map (Copy.induce G W).toHom) r.val =
      pathNeighborPositions p r := by
  classical
  ext i
  simp only [mem_pathNeighborPositions, Walk.length_map, Walk.getVert_map]
  rfl

theorem trim_path_to_last_neighbor (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (h0 : G.Adj r a)
    (hcover : ∀ u, G.Adj r u → u ∈ p.support) :
    ∃ j ≤ p.length, (p.take j).IsPath ∧ r ∉ (p.take j).support ∧
      G.Adj r (p.getVert j) ∧
      ∀ u, G.Adj r u → u ∈ (p.take j).support := by
  classical
  let S := pathNeighborPositions p r
  have hS : S.Nonempty := by
    refine ⟨0, (mem_pathNeighborPositions p r 0).mpr ⟨by omega, ?_⟩⟩
    simpa using h0
  let j := S.max' hS
  have hjmem : j ∈ S := S.max'_mem hS
  have hj := (mem_pathNeighborPositions p r j).mp hjmem
  refine ⟨j, hj.1, hp.take j, ?_, hj.2, ?_⟩
  · intro h
    rw [Walk.support_take] at h
    exact hr (List.mem_of_mem_take h)
  · intro u hu
    obtain ⟨i, hiu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hcover u hu)
    have himem : i ∈ S := (mem_pathNeighborPositions p r i).mpr ⟨hi, hiu ▸ hu⟩
    have hij : i ≤ j := S.le_max' i himem
    have hq : (p.take j).getVert i = u := by
      simpa only [Walk.take_getVert, Nat.min_eq_right hij] using hiu
    exact hq ▸ (p.take j).getVert_mem_support i

/-- A covered endpoint neighborhood of degree at least 2k+1 has a bipartite
fan when the ambient graph has fewer than k odd cycle lengths. All neighbors
and both fan endpoint edges are retained after trimming. -/
theorem low_odd_count_even_fan (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (h0 : G.Adj r a)
    (hcover : ∀ u, G.Adj r u → u ∈ p.support)
    (k : ℕ) (hdegree : 2 * k + 1 ≤ (G.neighborSet r).ncard)
    (hfin : G.oddCycleLengths.Finite) (hcount : G.oddCycleLengths.ncard < k) :
    ∃ j ≤ p.length, (p.take j).IsPath ∧ r ∉ (p.take j).support ∧
      G.Adj r (p.getVert j) ∧
      (∀ u, G.Adj r u → u ∈ (p.take j).support) ∧
      (∀ s ∈ pathNeighborPositions (p.take j) r, Even s) ∧
      2 * k + 1 ≤ (pathNeighborPositions (p.take j) r).card := by
  classical
  obtain ⟨j, hj, hq, hrq, hlast, hqcover⟩ :=
    trim_path_to_last_neighbor p hp hr h0 hcover
  let q := p.take j
  let S := pathNeighborPositions q r
  have hsize : 2 * k + 1 ≤ S.card := by
    rw [pathNeighborPositions_card q hq hqcover]
    exact hdegree
  have he : (S.filter Even).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, by simp⟩⟩
    rw [mem_pathNeighborPositions]
    simpa [q] using h0
  have heven : ∀ s ∈ S, Even s := by
    intro s hs
    by_contra hnot
    have ho : (S.filter Odd).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨hs, Nat.not_even_iff_odd.mp hnot⟩⟩
    have hbound := fan_odd_cycle_count q hq hrq S
      (fun i hi ↦ (mem_pathNeighborPositions q r i).mp hi) he ho k hsize hfin
    omega
  exact ⟨j, hj, hq, hrq, hlast, hqcover, heven, hsize⟩

/-! ## Exterior contacts

Actual cycles obtained by attaching an exterior simple path to a simple
cycle. All witnesses are built here; no cycle-membership oracle occurs in
the graph-theoretic statement boundaries.
-/

variable {V : Type*} {G : SimpleGraph V} {x A B u v : V}

def exteriorContactPath (S : G.Walk A B) (hu : G.Adj A u) (hv : G.Adj B v) :
    G.Walk u v := (Walk.cons hu.symm S).concat hv

theorem exteriorContactPath_length (S : G.Walk A B)
    (hu : G.Adj A u) (hv : G.Adj B v) :
    (exteriorContactPath S hu hv).length = S.length + 2 := by
  simp [exteriorContactPath]

theorem exteriorContactPath_isPath (S : G.Walk A B) (hS : S.IsPath)
    (hu : G.Adj A u) (hv : G.Adj B v)
    (huS : u ∉ S.support) (hvS : v ∉ S.support) (hne : u ≠ v) :
    (exteriorContactPath S hu hv).IsPath := by
  have hp : (Walk.cons hu.symm S).IsPath := hS.cons huS
  apply hp.concat _ hv
  simp only [Walk.support_cons, List.mem_cons]
  rintro (hvu | hvS')
  · exact hne hvu.symm
  · exact hvS hvS'

theorem exteriorContactPath_support (S : G.Walk A B)
    (hu : G.Adj A u) (hv : G.Adj B v) {z : V}
    (hz : z ∈ (exteriorContactPath S hu hv).support) :
    z = u ∨ z ∈ S.support ∨ z = v := by
  simpa only [exteriorContactPath, Walk.support_concat, Walk.support_cons,
    List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] using hz

/-- Attach an exterior path to any proper simple C-arc. The supports meet
only at its two contacts, so the resulting closed walk is an actual cycle. -/
theorem exterior_arc_cycle_witness (c : G.Walk x x) (S : G.Walk A B)
    (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (p : G.Walk u v) (hp : p.IsPath) (hpsub : p.support ⊆ c.support)
    (hu : G.Adj A u) (hv : G.Adj B v) (hne : u ≠ v) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.length = S.length + p.length + 2 := by
  have huS : u ∉ S.support := fun h => havoid u h (hpsub p.start_mem_support)
  have hvS : v ∉ S.support := fun h => havoid v h (hpsub p.end_mem_support)
  let P := exteriorContactPath S hu hv
  have hP : P.IsPath := exteriorContactPath_isPath S hS hu hv huS hvS hne
  have hlen : P.length = S.length + 2 := exteriorContactPath_length S hu hv
  refine ⟨P.append p.reverse, cycle_of_two_paths P p hP hp ?_ ?_, ?_⟩
  · intro z hzP hzp
    rcases exteriorContactPath_support S hu hv hzP with hzu | hzS | hzv
    · exact Or.inl hzu
    · exact (havoid z hzS (hpsub hzp)).elim
    · exact Or.inr hzv
  · omega
  · rw [two_paths_cycle_length, hlen]
    omega

/-- A common contact closes the exterior path with two different attachment
edges, giving the exact shared-contact cycle length. -/
theorem exterior_shared_contact_cycle_witness (S : G.Walk A B)
    (hS : S.IsPath) (hs : 1 ≤ S.length) (r : V) (hr : r ∉ S.support)
    (hAr : G.Adj A r) (hBr : G.Adj B r) :
    ∃ q : G.Walk B B, q.IsCycle ∧ q.length = S.length + 2 := by
  let p := Walk.cons hAr.symm S
  have hp : p.IsPath := hS.cons hr
  refine ⟨Walk.cons hBr p, cycle_of_path_and_edge p hp hBr ?_, ?_⟩
  · simp only [p, Walk.length_cons]
    omega
  · simp only [p, Walk.length_cons]

theorem exterior_shared_contact_odd_length (S : G.Walk A B)
    (hS : S.IsPath) (hs : 1 ≤ S.length) (r : V) (hr : r ∉ S.support)
    (hAr : G.Adj A r) (hBr : G.Adj B r) (hodd : Odd S.length) :
    S.length + 2 ∈ G.oddCycleLengths := by
  obtain ⟨q, hq, hl⟩ := exterior_shared_contact_cycle_witness S hS hs r hr hAr hBr
  exact mem_oddCycleLengths_intro hq hl (hodd.add_even (by simp))

private theorem exterior_arc_endpoints_ne (p : G.Walk u v) (hp : p.IsPath)
    (hlen : 1 ≤ p.length) : u ≠ v := by
  intro huv
  have heq : p.getVert 0 = p.getVert p.length := by simpa using huv
  have hind := hp.getVert_injOn (Nat.zero_le p.length) (le_refl p.length) heq
  omega

/-- Both proper C arcs give genuine cycles with the same exterior bridge. -/
theorem exterior_cycle_arc_lengths (c : G.Walk x x) (hc : c.IsCycle)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support) {i j : ℕ}
    (hij : i < j) (hj : j < c.length)
    (hAi : G.Adj A (c.getVert i)) (hBj : G.Adj B (c.getVert j)) :
    S.length + (j - i) + 2 ∈ G.cycleLengths ∧
      S.length + (c.length - (j - i)) + 2 ∈ G.cycleLengths := by
  let p := pathInterval c i j hij.le
  have hp : p.IsPath := by
    exact pathInterval_isPath_cycle c hc i j hij.le hj
  have hpl : p.length = j - i := pathInterval_length c i j hij.le hj.le
  have hps : p.support ⊆ c.support := pathInterval_support_subset c i j hij.le
  have hne : c.getVert i ≠ c.getVert j := exterior_arc_endpoints_ne p hp (by omega)
  obtain ⟨q, hq, hql⟩ := exterior_arc_cycle_witness c S hS hs havoid p hp hps hAi hBj hne
  let p' := (cycleComplementArc c i j).reverse
  have hp' : p'.IsPath := (cycleComplementArc_isPath c hc hij hj).reverse
  have hpl' : p'.length = c.length - (j - i) := by
    rw [Walk.length_reverse, cycleComplementArc_length c (by omega) hj.le]
    omega
  have hps' : p'.support ⊆ c.support := by
    intro z hz
    apply cycleComplementArc_support_subset c i j
    simpa only [p', Walk.support_reverse, List.mem_reverse] using hz
  obtain ⟨q', hq', hql'⟩ := exterior_arc_cycle_witness c S hS hs havoid p' hp' hps' hAi hBj hne
  exact ⟨mem_cycleLengths_intro hq (by simpa only [hpl] using hql),
    mem_cycleLengths_intro hq' (by simpa only [hpl'] using hql')⟩

/-- The same two genuine cycles, with no ordering required on the contacts. -/
theorem exterior_cycle_distance_lengths (c : G.Walk x x) (hc : c.IsCycle)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (hne : i ≠ j)
    (hAi : G.Adj A (c.getVert i)) (hBj : G.Adj B (c.getVert j)) :
    S.length + Nat.dist i j + 2 ∈ G.cycleLengths ∧
      S.length + (c.length - Nat.dist i j) + 2 ∈ G.cycleLengths := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : Nat.dist i j = j - i := by simp only [Nat.dist]; omega
    simpa only [hd] using exterior_cycle_arc_lengths c hc S hS hs havoid hij hj hAi hBj
  · have havoid' : ∀ z ∈ S.reverse.support, z ∉ c.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using havoid
    have hd : Nat.dist i j = i - j := by simp only [Nat.dist]; omega
    simpa only [Walk.length_reverse, hd] using
      exterior_cycle_arc_lengths c hc S.reverse hS.reverse
        (by simpa only [Walk.length_reverse] using hs) havoid' hji hi hBj hAi

/-- Parity selects the odd member among the two complementary exterior
cycles. The entire cycle witness is supplied by the preceding construction. -/
theorem exterior_cycle_distance_odd_lengths (c : G.Walk x x) (hc : c.IsCycle)
    (hCodd : Odd c.length) (S : G.Walk A B) (hS : S.IsPath)
    (hs : 1 ≤ S.length) (havoid : ∀ z ∈ S.support, z ∉ c.support) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (hne : i ≠ j)
    (hAi : G.Adj A (c.getVert i)) (hBj : G.Adj B (c.getVert j)) :
    (Odd (S.length + Nat.dist i j) →
      S.length + Nat.dist i j + 2 ∈ G.oddCycleLengths) ∧
    (Even (S.length + Nat.dist i j) →
      S.length + (c.length - Nat.dist i j) + 2 ∈ G.oddCycleLengths) := by
  obtain ⟨hf, hb⟩ := exterior_cycle_distance_lengths c hc S hS hs havoid hi hj hne hAi hBj
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hf
    refine mem_oddCycleLengths_intro hq (by rw [← hlen]) ?_
    exact hodd.add_even (by simp)
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hb
    refine mem_oddCycleLengths_intro hq (by rw [← hlen]) ?_
    have hdist : i.dist j < c.length := by simp only [Nat.dist]; omega
    simp only [Nat.odd_iff, Nat.even_iff] at hCodd heven ⊢
    have hdist_lt : i.dist j < c.length := hdist
    omega

/-- Actual indexed common C-contacts of the exterior endpoints. The closing
duplicate at index C.length is excluded. -/
noncomputable def exteriorCommonPositions (c : G.Walk x x) (A B : V) : Finset ℕ := by
  classical
  exact (Finset.range c.length).filter
    (fun i => G.Adj A (c.getVert i) ∧ G.Adj B (c.getVert i))

@[simp] theorem mem_exteriorCommonPositions (c : G.Walk x x) (A B : V) (i : ℕ) :
    i ∈ exteriorCommonPositions c A B ↔
      i < c.length ∧ G.Adj A (c.getVert i) ∧ G.Adj B (c.getVert i) := by
  classical
  simp [exteriorCommonPositions]

def exteriorCommonVertices (c : G.Walk x x) (A B : V) : Set V :=
  {z | z ∈ c.support ∧ G.Adj A z ∧ G.Adj B z}

theorem cycle_getVert_injective_below_length (c : G.Walk x x) (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  let p := c.take (c.length - 1)
  have hthree := hc.three_le_length
  have hp : p.IsPath := hc.isPath_take (by omega)
  have hpl : p.length = c.length - 1 := by
    simp only [p, Walk.take_length, Nat.min_eq_left (Nat.sub_le _ _)]
  have heq' : p.getVert i = p.getVert j := by
    simpa only [p, Walk.take_getVert,
      Nat.min_eq_right (show i ≤ c.length - 1 by omega),
      Nat.min_eq_right (show j ≤ c.length - 1 by omega)] using heq
  exact hp.getVert_injOn
    (show i ≤ p.length by rw [hpl]; omega)
    (show j ≤ p.length by rw [hpl]; omega) heq'

/-- Indexing a simple cycle counts each actual common contact exactly once. -/
theorem exteriorCommonPositions_card (c : G.Walk x x) (hc : c.IsCycle) (A B : V) :
    (exteriorCommonPositions c A B).card = (exteriorCommonVertices c A B).ncard := by
  have hBij : Set.BijOn c.getVert (exteriorCommonPositions c A B : Set ℕ)
      (exteriorCommonVertices c A B) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨_, hAi, hBi⟩ := (mem_exteriorCommonPositions c A B i).mp hi
      exact ⟨c.getVert_mem_support i, hAi, hBi⟩
    · intro i hi j hj heq
      exact cycle_getVert_injective_below_length c hc
        ((mem_exteriorCommonPositions c A B i).mp hi).1
        ((mem_exteriorCommonPositions c A B j).mp hj).1 heq
    · intro z hz
      obtain ⟨hzC, hAz, hBz⟩ := hz
      obtain ⟨i, hiz, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hzC
      by_cases hiLt : i < c.length
      · refine ⟨i, (mem_exteriorCommonPositions c A B i).mpr ⟨hiLt, ?_, ?_⟩, hiz⟩
        · simpa only [hiz] using hAz
        · simpa only [hiz] using hBz
      · have hiEq : i = c.length := by omega
        have hxz : x = z := by simpa only [hiEq, Walk.getVert_length] using hiz
        refine ⟨0, (mem_exteriorCommonPositions c A B 0).mpr
          ⟨by have := hc.three_le_length; omega, ?_, ?_⟩, ?_⟩
        · simpa only [Walk.getVert_zero, hxz] using hAz
        · simpa only [Walk.getVert_zero, hxz] using hBz
        · simpa only [Walk.getVert_zero] using hxz
  simpa using hBij.ncard_eq

/-- Rotating to any actual cycle vertex preserves the exact indexed number
of common contacts. -/
theorem exteriorCommonPositions_rotate_card [DecidableEq V]
    (c : G.Walk x x) (hc : c.IsCycle)
    (y : V) (hy : y ∈ c.support) (A B : V) :
    (exteriorCommonPositions (c.rotate y hy) A B).card =
      (exteriorCommonPositions c A B).card := by
  rw [exteriorCommonPositions_card _ (hc.rotate hy), exteriorCommonPositions_card c hc]
  have heq : exteriorCommonVertices (c.rotate y hy) A B = exteriorCommonVertices c A B := by
    ext z
    simp only [exteriorCommonVertices, Set.mem_ofPred_eq, Walk.mem_support_rotate_iff]
  rw [heq]

/-! ## Four-contact arcs -/

variable {V : Type*} {G : SimpleGraph V} {x A B : V}

/-! ## The longest odd cycle

Gyárfás's first structural lemma for Erdős #58: an odd cycle disjoint from a
longest odd cycle is strictly shorter. All joined cycles are actual simple walks.
-/

variable {V : Type*} {G : SimpleGraph V}

namespace LongestOddCycle

theorem walk_length_pos {a b : V} (p : G.Walk a b) (hab : a ≠ b) : 0 < p.length := by
  by_contra! hlen
  have hz : p.length = 0 := by omega
  exact hab ((Walk.length_eq_zero_iff.mp hz).eq)

theorem cycle_distinct_pair {a : V} (c : G.Walk a a) (hc : c.IsCycle) :
    ∃ u ∈ c.support, ∃ v ∈ c.support, u ≠ v := by
  cases c with
  | nil => exact (hc.not_nil Walk.nil_nil).elim
  | @cons _ y _ h p =>
      exact ⟨a, by simp, y, List.mem_cons_of_mem a p.start_mem_support, h.ne⟩

/-- Rotating and splitting a simple cycle gives its two simple arcs between
any two distinct vertices, with lengths adding to the original cycle length. -/
theorem two_arcs {a u v : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hu : u ∈ c.support) (hv : v ∈ c.support) (huv : u ≠ v) :
    ∃ q₁ q₂ : G.Walk u v, q₁.IsPath ∧ q₂.IsPath ∧
      (∀ z, z ∈ q₁.support → z ∈ c.support) ∧
      (∀ z, z ∈ q₂.support → z ∈ c.support) ∧
      q₁.length + q₂.length = c.length ∧ 0 < q₁.length ∧ 0 < q₂.length := by
  classical
  let r := c.rotate u hu
  have hr : r.IsCycle := hc.rotate hu
  have hvr : v ∈ r.support := (Walk.mem_support_rotate_iff c u hu).mpr hv
  let q₁ := r.takeUntil v hvr
  let q₂ := (r.dropUntil v hvr).reverse
  have hp₁ : q₁.IsPath := hr.isPath_takeUntil hvr
  have hsplit : ((r.takeUntil v hvr).append (r.dropUntil v hvr)).IsCycle := by
    simpa only [Walk.take_spec] using hr
  have hp₂ : q₂.IsPath := (hsplit.isPath_of_append_right (Walk.not_nil_of_ne huv)).reverse
  have hlen : q₁.length + q₂.length = c.length := by
    have h := congrArg Walk.length (Walk.take_spec r hvr)
    simpa only [q₁, q₂, Walk.length_append, Walk.length_reverse, r, Walk.length_rotate] using h
  refine ⟨q₁, q₂, hp₁, hp₂, ?_, ?_, hlen,
    walk_length_pos q₁ huv, walk_length_pos q₂ huv⟩
  · intro z hz
    exact (Walk.mem_support_rotate_iff c u hu).mp (r.support_takeUntil_subset_support hvr hz)
  · intro z hz
    have hzdrop : z ∈ (r.dropUntil v hvr).support := by
      simpa only [q₂, Walk.support_reverse, List.mem_reverse] using hz
    exact (Walk.mem_support_rotate_iff c u hu).mp (r.support_dropUntil_subset_support hvr hzdrop)

/-- Two disjoint connectors and one simple arc on each endpoint set produce an
actual simple cycle, provided the combined length is at least three. -/
theorem bridge_cycle_length {u₁ u₂ v₁ v₂ : V} (A B : Set V) (hAB : Disjoint A B)
    (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z, z ∈ p₁.support → z ∈ p₂.support → False)
    (hA₁ : ∀ z, z ∈ p₁.support → z ∈ A → z = u₁)
    (hB₁ : ∀ z, z ∈ p₁.support → z ∈ B → z = v₁)
    (hA₂ : ∀ z, z ∈ p₂.support → z ∈ A → z = u₂)
    (hB₂ : ∀ z, z ∈ p₂.support → z ∈ B → z = v₂)
    (qC : G.Walk u₁ u₂) (qD : G.Walk v₁ v₂)
    (hqC : qC.IsPath) (hqD : qD.IsPath)
    (hC : ∀ z, z ∈ qC.support → z ∈ A)
    (hD : ∀ z, z ∈ qD.support → z ∈ B)
    (hlen : 3 ≤ (p₁.length + p₂.length) + qC.length + qD.length) :
    (p₁.length + p₂.length) + qC.length + qD.length ∈ G.cycleLengths := by
  have hpath : (p₁.append qD).IsPath := path_append_of_meet_only p₁ qD hp₁ hqD
    (fun z hz₁ hzD => hB₁ z hz₁ (hD z hzD))
  let Q := (p₁.append qD).append p₂.reverse
  have hQ : Q.IsPath := path_append_of_meet_only (p₁.append qD) p₂.reverse hpath hp₂.reverse (by
    intro z hzQ hz₂
    have hz₂' : z ∈ p₂.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hz₂
    rcases (Walk.mem_support_append_iff _ _).mp hzQ with hz₁ | hzD
    · exact (hdisj z hz₁ hz₂').elim
    · exact hB₂ z hz₂' (hD z hzD))
  have hmeet : ∀ z, z ∈ qC.support → z ∈ Q.support → z = u₁ ∨ z = u₂ := by
    intro z hzC hzQ
    have hzA := hC z hzC
    rcases (Walk.mem_support_append_iff _ _).mp hzQ with hzQ | hz₂
    · rcases (Walk.mem_support_append_iff _ _).mp hzQ with hz₁ | hzD
      · exact Or.inl (hA₁ z hz₁ hzA)
      · exact (Set.disjoint_left.mp hAB hzA (hD z hzD)).elim
    · have hz₂' : z ∈ p₂.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hz₂
      exact Or.inr (hA₂ z hz₂' hzA)
  have hQlen : Q.length = p₁.length + qD.length + p₂.length := by simp [Q]
  have hcycle := cycle_of_two_paths qC Q hqC hQ hmeet (by omega)
  refine mem_cycleLengths_intro hcycle ?_
  simp only [Walk.length_append, Walk.length_reverse, hQlen]
  omega

end LongestOddCycle

/-- An odd simple cycle disjoint from a longest odd simple cycle is shorter.
This is Gyárfás's first structural lemma, with actual walk and length witnesses. -/
theorem longest_odd_cycle_disjoint_shorter (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (d : G.Walk b b) (hd : d.IsCycle) (hdodd : Odd d.length)
    (hdisj : c.support.Disjoint d.support) : d.length < c.length := by
  classical
  let A : Set V := {z | z ∈ c.support}
  let B : Set V := {z | z ∈ d.support}
  have hAB : Disjoint A B := Set.disjoint_left.mpr (fun z hzC hzD => hdisj hzC hzD)
  obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, huu, hvv,
    p₁, p₂, hp₁, hp₂, hpdisj, hA₁, hB₁, hA₂, hB₂⟩ :=
    twoConnectors hG hdel A B hAB
      (LongestOddCycle.cycle_distinct_pair c hc)
      (LongestOddCycle.cycle_distinct_pair d hd)
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsub₁, hCsub₂, hCsum, hCpos₁, hCpos₂⟩ :=
    LongestOddCycle.two_arcs c hc hu₁ hu₂ huu
  obtain ⟨D₁, D₂, hD₁, hD₂, hDsub₁, hDsub₂, hDsum, hDpos₁, hDpos₂⟩ :=
    LongestOddCycle.two_arcs d hd hv₁ hv₂ hvv
  have huv₁ : u₁ ≠ v₁ := by
    intro h
    exact Set.disjoint_left.mp hAB hu₁ (h.symm ▸ hv₁)
  have huv₂ : u₂ ≠ v₂ := by
    intro h
    exact Set.disjoint_left.mp hAB hu₂ (h.symm ▸ hv₂)
  have hp₁pos := LongestOddCycle.walk_length_pos p₁ huv₁
  have hp₂pos := LongestOddCycle.walk_length_pos p₂ huv₂
  let t := p₁.length + p₂.length
  have ht : 2 ≤ t := by omega
  have hm₁₁ : t + C₁.length + D₁.length ∈ G.cycleLengths :=
    LongestOddCycle.bridge_cycle_length A B hAB p₁ p₂ hp₁ hp₂ hpdisj
      hA₁ hB₁ hA₂ hB₂ C₁ D₁ hC₁ hD₁ hCsub₁ hDsub₁ (by omega)
  have hm₂₂ : t + C₂.length + D₂.length ∈ G.cycleLengths :=
    LongestOddCycle.bridge_cycle_length A B hAB p₁ p₂ hp₁ hp₂ hpdisj
      hA₁ hB₁ hA₂ hB₂ C₂ D₂ hC₂ hD₂ hCsub₂ hDsub₂ (by omega)
  have hm₁₂ : t + C₁.length + D₂.length ∈ G.cycleLengths :=
    LongestOddCycle.bridge_cycle_length A B hAB p₁ p₂ hp₁ hp₂ hpdisj
      hA₁ hB₁ hA₂ hB₂ C₁ D₂ hC₁ hD₂ hCsub₁ hDsub₂ (by omega)
  have hm₂₁ : t + C₂.length + D₁.length ∈ G.cycleLengths :=
    LongestOddCycle.bridge_cycle_length A B hAB p₁ p₂ hp₁ hp₂ hpdisj
      hA₁ hB₁ hA₂ hB₂ C₂ D₁ hC₂ hD₁ hCsub₂ hDsub₁ (by omega)
  by_contra! hge
  by_cases h₁₁ : Odd (t + C₁.length + D₁.length)
  · have h₂₂ : Odd (t + C₂.length + D₂.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    obtain ⟨_, q₁₁, hq₁₁, hlen₁₁⟩ := mem_cycleLengths hm₁₁
    obtain ⟨_, q₂₂, hq₂₂, hlen₂₂⟩ := mem_cycleLengths hm₂₂
    have hparity₂₂ : Odd q₂₂.length := by rw [hlen₂₂]; exact h₂₂
    have hparity₁₁ : Odd q₁₁.length := by rw [hlen₁₁]; exact h₁₁
    have hbound₂ := hmax _ (mem_oddCycleLengths_intro hq₁₁ rfl hparity₁₁)
    have hbound₁ := hmax _ (mem_oddCycleLengths_intro hq₂₂ rfl hparity₂₂)
    omega
  · have h₁₂ : Odd (t + C₁.length + D₂.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    have h₂₁ : Odd (t + C₂.length + D₁.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    obtain ⟨_, q₁₂, hq₁₂, hlen₁₂⟩ := mem_cycleLengths hm₁₂
    obtain ⟨_, q₂₁, hq₂₁, hlen₂₁⟩ := mem_cycleLengths hm₂₁
    have hparity₂₁ : Odd q₂₁.length := by rw [hlen₂₁]; exact h₂₁
    have hparity₁₂ : Odd q₁₂.length := by rw [hlen₁₂]; exact h₁₂
    have hbound₂ := hmax _ (mem_oddCycleLengths_intro hq₁₂ rfl hparity₁₂)
    have hbound₁ := hmax _ (mem_oddCycleLengths_intro hq₂₁ rfl hparity₂₁)
    omega

/-! ## Neighborhood splitting

Exact neighborhood and contact counts for an actual simple cycle.
The exterior degree is measured in the induced graph, including its subtype.
-/

variable {V : Type*} {G : SimpleGraph V} {x : V}

/-- Actual neighbors of `v` lying on the cycle. -/
def cycleContactVertices (c : G.Walk x x) (v : V) : Set V :=
  G.neighborSet v ∩ {z | z ∈ c.support}

/-- Positions on the cycle adjacent to `v`, with the repeated terminal root
excluded. -/
noncomputable def cycleContactPositions (c : G.Walk x x) (v : V) : Finset ℕ := by
  classical
  exact (Finset.range c.length).filter (fun i => G.Adj v (c.getVert i))

@[simp] theorem mem_cycleContactPositions (c : G.Walk x x) (v : V) (i : ℕ) :
    i ∈ cycleContactPositions c v ↔ i < c.length ∧ G.Adj v (c.getVert i) := by
  classical
  simp [cycleContactPositions]

/-- The positions strictly before the repeated terminal root are injective.
This uses the actual simple path obtained by deleting the final cycle edge. -/
theorem cycle_getVert_injOn_below_length (c : G.Walk x x) (hc : c.IsCycle) :
    Set.InjOn c.getVert {i | i < c.length} := by
  intro i hi j hj heq
  change i < c.length at hi
  change j < c.length at hj
  apply hc.isPath_dropLast.getVert_injOn
    (show i ≤ c.dropLast.length by rw [Walk.length_dropLast]; omega)
    (show j ≤ c.dropLast.length by rw [Walk.length_dropLast]; omega)
  simpa only [Walk.getVert_dropLast hi, Walk.getVert_dropLast hj] using heq

/-- Counting the contact positions counts each actual contact once. -/
theorem cycleContactPositions_card (c : G.Walk x x) (hc : c.IsCycle) (v : V) :
    (cycleContactPositions c v).card = (cycleContactVertices c v).ncard := by
  have hBij : Set.BijOn c.getVert (cycleContactPositions c v : Set ℕ)
      (cycleContactVertices c v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact ⟨((mem_cycleContactPositions c v i).mp hi).2, c.getVert_mem_support i⟩
    · intro i hi j hj heq
      exact cycle_getVert_injOn_below_length c hc
        ((mem_cycleContactPositions c v i).mp hi).1
        ((mem_cycleContactPositions c v j).mp hj).1 heq
    · intro z hz
      obtain ⟨hvz, hzC⟩ := hz
      change G.Adj v z at hvz
      obtain ⟨i, hiz, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hzC
      by_cases hiLt : i < c.length
      · refine ⟨i, (mem_cycleContactPositions c v i).mpr ⟨hiLt, ?_⟩, hiz⟩
        simpa only [hiz] using hvz
      · have hiEq : i = c.length := by omega
        have hxz : x = z := by simpa only [hiEq, Walk.getVert_length] using hiz
        refine ⟨0, (mem_cycleContactPositions c v 0).mpr
          ⟨by have := hc.three_le_length; omega, ?_⟩, ?_⟩
        · simpa only [Walk.getVert_zero, hxz] using hvz
        · simpa only [Walk.getVert_zero] using hxz
  simpa using hBij.ncard_eq

/-- Position zero is precisely the cycle root, so its contact status is the
actual root adjacency. -/
@[simp] theorem zero_mem_cycleContactPositions (c : G.Walk x x) (hc : c.IsCycle)
    (v : V) : 0 ∈ cycleContactPositions c v ↔ G.Adj v x := by
  rw [mem_cycleContactPositions]
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  simp only [hpos, true_and, Walk.getVert_zero]

/-! ## Spoke rigidity -/

variable {V : Type*} {G : SimpleGraph V} {x r : V}

/-- A vertex outside an odd cycle, with all its at least `2*k+1` neighbors on
that cycle, is adjacent to every cycle vertex and forces length `2*k+1`, when
the graph has at most `k` distinct odd cycle lengths. All cycle witnesses are
supplied by the two actual arcs, rather than by a numerical assumption. -/
theorem outside_cycle_spoke_rigidity (c : G.Walk x x) (hc : c.IsCycle)
    (hodd : Odd c.length) (hr : r ∉ c.support)
    (hcover : ∀ u, G.Adj r u → u ∈ c.support) (k : ℕ)
    (hdegree : 2 * k + 1 ≤ (G.neighborSet r).ncard)
    (hfin : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k) :
    c.length = 2 * k + 1 ∧ ∀ u ∈ c.support, G.Adj r u := by
  classical
  have : NeZero c.length := ⟨by
    have h := hc.three_le_length
    omega⟩
  let p := c.dropLast
  have hp : p.IsPath := hc.isPath_dropLast
  have hplen : p.length + 1 = c.length := Walk.length_dropLast_add_one hc.not_nil
  have hsupport : ∀ u ∈ c.support, u ∈ p.support := by
    intro u hu
    rw [← Walk.support_dropLast_concat hc.not_nil] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hu
    · have hux : u = x := by simpa using hu
      simpa only [hux] using p.start_mem_support
  have hcoverp : ∀ u, G.Adj r u → u ∈ p.support :=
    fun u hu => hsupport u (hcover u hu)
  let P := pathNeighborPositions p r
  have hPlt : ∀ i ∈ P, i < c.length := by
    intro i hi
    have := (mem_pathNeighborPositions p r i).mp hi |>.1
    omega
  let S := P.image (fun i : ℕ => (i : ZMod c.length))
  have hPi : Set.InjOn (fun i : ℕ => (i : ZMod c.length)) P := by
    intro i hi j hj heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt (hPlt i hi),
      ZMod.val_natCast_of_lt (hPlt j hj)] using h
  have hScard : S.card = (G.neighborSet r).ncard := by
    change (P.image (fun i : ℕ => (i : ZMod c.length))).card = _
    rw [Finset.card_image_of_injOn hPi]
    exact pathNeighborPositions_card p hp hcoverp
  have hSsize : 2 * k + 1 ≤ S.card := by omega
  have hSad (a : ZMod c.length) (ha : a ∈ S) : G.Adj r (c.getVert a.val) := by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp ha
    have hilt := hPlt i hi
    have hadj := (mem_pathNeighborPositions p r i).mp hi |>.2
    rw [← heq, ZMod.val_natCast_of_lt hilt]
    simpa only [p, Walk.getVert_dropLast hilt] using hadj
  let L := hfin.toFinset
  have hLcard : L.card ≤ k := by
    change hfin.toFinset.card ≤ k
    rwa [← Set.ncard_eq_toFinset_card G.oddCycleLengths hfin]
  have hLm (m : ℕ) (hm : m ∈ G.oddCycleLengths) : m ∈ L :=
    hfin.mem_toFinset.mpr hm
  have hnL : c.length ∈ L := hLm _ (mem_oddCycleLengths_intro hc rfl hodd)
  have hforward : ∀ a ∈ S, ∀ b ∈ S, b ≠ a →
      Odd (b - a).val → (b - a).val + 2 ∈ L := by
    intro a ha b hb hba hod
    exact hLm _ ((outside_cycle_cyclic_odd_lengths c hc hodd hr a b hba
      (hSad a ha) (hSad b hb)).1 hod)
  have hbackward : ∀ a ∈ S, ∀ b ∈ S, b ≠ a →
      Even (b - a).val → c.length - (b - a).val + 2 ∈ L := by
    intro a ha b hb hba hed
    exact hLm _ ((outside_cycle_cyclic_odd_lengths c hc hodd hr a b hba
      (hSad a ha) (hSad b hb)).2 hed)
  obtain ⟨hfull, hlength⟩ :=
    odd_cyclic_fan_rigidity c.length k hodd S L hSsize hnL hLcard hforward hbackward
  refine ⟨hlength, ?_⟩
  intro u hu
  obtain ⟨i, hget, hile⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupport u hu)
  have hilt : i < c.length := by omega
  have hiS : (i : ZMod c.length) ∈ S := by
    rw [hfull]
    exact Finset.mem_univ _
  have hadj := hSad (i : ZMod c.length) hiS
  rw [ZMod.val_natCast_of_lt hilt, ← Walk.getVert_dropLast hilt] at hadj
  change G.Adj r (p.getVert i) at hadj
  simpa only [hget] using hadj

/-! ## Interface equality -/

variable {V : Type*} {G : SimpleGraph V} {x v : V}

theorem cycleContactVertices_eq (c : G.Walk x x) (v : V) :
    cycleContactVertices c v = G.neighborSet v ∩ {z | z ∈ c.support} := by
  simp [cycleContactVertices]

end

/-! ### Upstream module `Layer658.lean` -/

/-! ## Common contacts of a cycle

The common-contact counting argument for actual graph cycles. The numeric
memberships are obtained from explicit cycle witnesses, and the initial
cycle position is normalized by rotation. This is an auxiliary theorem for
the positive-k equality argument, not the full Erdős 58 statement.
-/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x A B : V}

/-- Common contacts counted from a common initial cycle vertex. -/
theorem exterior_common_contacts_normalized_many_odd_lengths
    (c : G.Walk x x) (hc : c.IsCycle) (hCodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hAx : G.Adj A x) (hBx : G.Adj B x)
    (k : ℕ) (hk : 1 ≤ k)
    (hcontacts : 2 * k ≤ (exteriorCommonVertices c A B).ncard)
    (hfinite : G.oddCycleLengths.Finite) :
    k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  let X := exteriorCommonPositions c A B
  let D := X.erase 0
  let O := hfinite.toFinset
  have hzero : 0 ∈ X := by
    apply (mem_exteriorCommonPositions c A B 0).mpr
    exact ⟨by have := hc.three_le_length; omega, by simpa using hAx, by simpa using hBx⟩
  have hsize : 2 * k ≤ D.card + 1 := by
    change 2 * k ≤ (X.erase 0).card + 1
    rw [Finset.card_erase_add_one hzero]
    simpa only [X, exteriorCommonPositions_card c hc] using hcontacts
  have hD : ∀ d ∈ D, 0 < d ∧ d < c.length := by
    intro d hd
    obtain ⟨hdne, hdX⟩ := Finset.mem_erase.mp hd
    exact ⟨Nat.pos_of_ne_zero hdne, ((mem_exteriorCommonPositions c A B d).mp hdX).1⟩
  have hAd : ∀ d ∈ D, G.Adj A (c.getVert d) := by
    intro d hd
    exact ((mem_exteriorCommonPositions c A B d).mp (Finset.mem_erase.mp hd).2).2.1
  have hBd : ∀ d ∈ D, G.Adj B (c.getVert d) := by
    intro d hd
    exact ((mem_exteriorCommonPositions c A B d).mp (Finset.mem_erase.mp hd).2).2.2
  have hAout : A ∉ c.support := havoid A S.start_mem_support
  have hzeroLt : 0 < c.length := by have := hc.three_le_length; omega
  have hAx0 : G.Adj A (c.getVert 0) := by simpa using hAx
  have hmemO : ∀ n, n ∈ G.oddCycleLengths → n ∈ O := by
    intro n hn
    exact hfinite.mem_toFinset.mpr hn
  have hcount : k + 1 ≤ O.card := by
    apply common_contacts_lengths_card D O hCodd hs hk hD hsize
    · intro d hd hodd
      obtain ⟨q, hq, hql⟩ := outside_cycle_forward_witness c hc hAout
        (hD d hd).1 (hD d hd).2 hAx0 (hAd d hd)
      apply hmemO
      refine mem_oddCycleLengths_intro hq
        (by simpa only [Nat.sub_zero] using hql) ?_
      exact hodd.add_even (by simp)
    · intro d hd heven
      obtain ⟨q, hq, hql⟩ := outside_cycle_complement_witness c hc hAout
        (hD d hd).1 (hD d hd).2 hAx0 (hAd d hd)
      apply hmemO
      refine mem_oddCycleLengths_intro hq (by simpa only [Nat.sub_zero] using hql) ?_
      have hdL := (hD d hd).2
      simp only [Nat.odd_iff] at hCodd ⊢
      simp only [Nat.even_iff] at heven
      omega
    · intro d hd hodd
      have hm := (exterior_cycle_distance_odd_lengths c hc hCodd S hS hs havoid
        hzeroLt (hD d hd).2 (by have := (hD d hd).1; omega) hAx0 (hBd d hd)).1
        (by simpa only [Nat.dist_zero_left, Nat.add_comm] using hodd)
      exact hmemO _ (by simpa only [Nat.dist_zero_left, Nat.add_comm] using hm)
    · intro d hd heven
      have hm := (exterior_cycle_distance_odd_lengths c hc hCodd S hS hs havoid
        hzeroLt (hD d hd).2 (by have := (hD d hd).1; omega) hAx0 (hBd d hd)).2
        (by simpa only [Nat.dist_zero_left, Nat.add_comm] using heven)
      exact hmemO _ (by simpa only [Nat.dist_zero_left, Nat.add_comm] using hm)
    · intro hodd
      have hxC : x ∈ c.support := c.start_mem_support
      have hxS : x ∉ S.support := fun h => havoid x h hxC
      exact hmemO _ (exterior_shared_contact_odd_length S hS hs x hxS hAx hBx hodd)
  simpa only [O, ← Set.ncard_eq_toFinset_card G.oddCycleLengths hfinite] using hcount

/-- An odd simple cycle, an exterior nonempty simple path, and at least
2k common endpoint contacts force at least k+1 actual odd cycle lengths.
No maximality or longest-cycle assumption is needed. -/
theorem exterior_common_contacts_many_odd_lengths
    (c : G.Walk x x) (hc : c.IsCycle) (hCodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (k : ℕ) (hk : 1 ≤ k)
    (hcontacts : 2 * k ≤ (exteriorCommonVertices c A B).ncard)
    (hfinite : G.oddCycleLengths.Finite) :
    k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  have hcard : 0 < (exteriorCommonPositions c A B).card := by
    rw [exteriorCommonPositions_card c hc]
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  obtain ⟨_, hAi, hBi⟩ := (mem_exteriorCommonPositions c A B i).mp hi
  have hiC : c.getVert i ∈ c.support := c.getVert_mem_support i
  let c' := c.rotate (c.getVert i) hiC
  have hc' : c'.IsCycle := hc.rotate hiC
  have hCodd' : Odd c'.length := by simpa only [c', Walk.length_rotate] using hCodd
  have havoid' : ∀ z ∈ S.support, z ∉ c'.support := by
    simpa only [c', Walk.mem_support_rotate_iff] using havoid
  have hcontacts' : 2 * k ≤ (exteriorCommonVertices c' A B).ncard := by
    rw [← exteriorCommonPositions_card c' hc']
    change 2 * k ≤ (exteriorCommonPositions (c.rotate (c.getVert i) hiC) A B).card
    rw [exteriorCommonPositions_rotate_card c hc, exteriorCommonPositions_card c hc]
    exact hcontacts
  exact exterior_common_contacts_normalized_many_odd_lengths
    c' hc' hCodd' S hS hs havoid' hAi hBi k hk hcontacts' hfinite

/-! ## Contact and cycle oracle bounds

Cyclic contact-coordinate memberships supplied by actual simple cycles.
The only realization premise supplies supported positive exterior paths;
there is no cycle-membership oracle in these graph theorem boundaries.
-/

variable {V : Type*} {G : SimpleGraph V} {x A B : V}

/-- Actual common contacts in cyclic coordinates, with no closing duplicate. -/
noncomputable def exteriorCommonCyclicPositions (c : G.Walk x x) (A B : V) :
    Finset (ZMod c.length) := by
  classical
  exact (exteriorCommonPositions c A B).image (fun i : ℕ => (i : ZMod c.length))

@[simp] theorem mem_exteriorCommonCyclicPositions (c : G.Walk x x)
    [NeZero c.length] (A B : V) (a : ZMod c.length) :
    a ∈ exteriorCommonCyclicPositions c A B ↔
      G.Adj A (c.getVert a.val) ∧ G.Adj B (c.getVert a.val) := by
  classical
  unfold exteriorCommonCyclicPositions
  constructor
  · intro ha
    obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha
    obtain ⟨hiL, hAi, hBi⟩ := (mem_exteriorCommonPositions c A B i).mp hi
    have haval : a.val = i := by
      rw [← hia]
      exact ZMod.val_natCast_of_lt hiL
    simpa only [haval] using And.intro hAi hBi
  · intro ha
    exact Finset.mem_image.mpr ⟨a.val,
      (mem_exteriorCommonPositions c A B a.val).mpr ⟨ZMod.val_lt a, ha⟩,
      ZMod.natCast_zmod_val a⟩

theorem exteriorCommonCyclicPositions_card_positions (c : G.Walk x x) (A B : V) :
    (exteriorCommonCyclicPositions c A B).card = (exteriorCommonPositions c A B).card := by
  classical
  unfold exteriorCommonCyclicPositions
  apply Finset.card_image_of_injOn
  intro i hi j hj heq
  have hiL := ((mem_exteriorCommonPositions c A B i).mp hi).1
  have hjL := ((mem_exteriorCommonPositions c A B j).mp hj).1
  have hv := congrArg (fun a : ZMod c.length => a.val) heq
  simpa only [ZMod.val_natCast_of_lt hiL, ZMod.val_natCast_of_lt hjL] using hv

theorem exteriorCommonCyclicPositions_card (c : G.Walk x x) (hc : c.IsCycle) (A B : V) :
    (exteriorCommonCyclicPositions c A B).card = (exteriorCommonVertices c A B).ncard := by
  rw [exteriorCommonCyclicPositions_card_positions, exteriorCommonPositions_card c hc]

/-- The two directed cyclic arcs close through an actual exterior path. -/
theorem exterior_cycle_cyclic_arc_lengths (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (a b : ZMod c.length) (hba : b ≠ a)
    (hAa : G.Adj A (c.getVert a.val)) (hBb : G.Adj B (c.getVert b.val)) :
    S.length + (b - a).val + 2 ∈ G.cycleLengths ∧
      S.length + (c.length - (b - a).val) + 2 ∈ G.cycleLengths := by
  have hne : a.val ≠ b.val := fun h => hba (ZMod.val_injective _ h.symm)
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  obtain ⟨hf, hcpl⟩ := exterior_cycle_distance_lengths c hc S hS hs havoid ha hb hne hAa hBb
  rcases lt_or_gt_of_ne hne with hab | hba'
  · have hd : Nat.dist a.val b.val = b.val - a.val := by simp only [Nat.dist]; omega
    have hδ : (b - a).val = b.val - a.val := ZMod.val_sub hab.le
    simpa only [hd, hδ] using And.intro hf hcpl
  · have hd : Nat.dist a.val b.val = a.val - b.val := by simp only [Nat.dist]; omega
    have hδ : (b - a).val = c.length - (a.val - b.val) := by
      have hnz : a - b ≠ 0 := fun h => hba (sub_eq_zero.mp h).symm
      have : NeZero (a - b) := ⟨hnz⟩
      have hneg := ZMod.val_neg_of_ne_zero (a - b)
      rw [ZMod.val_sub hba'.le] at hneg
      simpa only [neg_sub] using hneg
    refine ⟨by simpa only [hd, hδ] using hcpl, ?_⟩
    have hδc : c.length - (b - a).val = a.val - b.val := by rw [hδ]; omega
    simpa only [hd, hδc] using hf

theorem exterior_cycle_cyclic_odd_lengths (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hCodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (a b : ZMod c.length) (hba : b ≠ a)
    (hAa : G.Adj A (c.getVert a.val)) (hBb : G.Adj B (c.getVert b.val)) :
    (Odd (S.length + (b - a).val) →
      S.length + (b - a).val + 2 ∈ G.oddCycleLengths) ∧
    (Even (S.length + (b - a).val) →
      S.length + (c.length - (b - a).val) + 2 ∈ G.oddCycleLengths) := by
  obtain ⟨hf, hb⟩ := exterior_cycle_cyclic_arc_lengths c hc S hS hs havoid a b hba hAa hBb
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hf
    refine mem_oddCycleLengths_intro hq ?_ ?_
    · rw [← hlen]
    · exact hodd.add_even (by simp)
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hb
    refine mem_oddCycleLengths_intro hq ?_ ?_
    · rw [← hlen]
    · have hparity : Odd (S.length + (c.length - (b - a).val) + 2) := by
        have hd := ZMod.val_lt (b - a)
        simp only [Nat.odd_iff] at hCodd ⊢
        simp only [Nat.even_iff] at heven
        omega
      exact hparity

/-- The cyclic contact oracle used in the saturated common-contact case.
Shift 2 is realized through the outside vertex A, and every other shift
h+2 is realized through a supplied actual positive exterior A-to-B path. -/
theorem contact_cycle_oracles (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hCodd : Odd c.length)
    (S : G.Walk A B) (_hS : S.IsPath) (_hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (X : Finset (ZMod c.length))
    (hcontacts : ∀ a ∈ X, G.Adj A (c.getVert a.val) ∧ G.Adj B (c.getVert a.val))
    (R : Finset ℕ)
    (hrealize : ∀ h ∈ R, ∃ p : G.Walk A B,
      p.IsPath ∧ p.length = h ∧ 1 ≤ p.length ∧
        ∀ z ∈ p.support, z ∉ c.support) :
    ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      ∀ t ∈ insert 2 (R.image (fun h => h + 2)),
        Odd ((b - a).val + t) → (b - a).val + t ∈ G.oddCycleLengths := by
  intro a ha b hb hab t ht hodd
  rcases Finset.mem_insert.mp ht with rfl | ht
  · have hAout : A ∉ c.support := havoid A S.start_mem_support
    have hδodd : Odd (b - a).val := by
      simp only [Nat.odd_iff] at hodd ⊢
      omega
    exact (outside_cycle_cyclic_odd_lengths c hc hCodd hAout a b hab.symm
      (hcontacts a ha).1 (hcontacts b hb).1).1 hδodd
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨p, hp, hlen, hpos, hdis⟩ := hrealize h hh
    have hpar : Odd (p.length + (b - a).val) := by
      rw [hlen]
      simp only [Nat.odd_iff] at hodd ⊢
      omega
    have hm := (exterior_cycle_cyclic_odd_lengths c hc hCodd p hp hpos hdis
      a b hab.symm (hcontacts a ha).1 (hcontacts b hb).2).1 hpar
    simpa only [hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm

/-! ## Distinct contacts

The repaired different-contact counting argument for actual graph cycles.
Only two contacts at B are needed. The 2k selected A-contacts are a subset
of the actual contacts, and every numeric membership is witnessed by an
actual simple cycle. The longest odd-cycle bound is explicit.
-/

variable {V : Type*} {G : SimpleGraph V} {x A B r : V}

/-- Both natural-distance arcs through an outside common neighbor give
actual cycles, regardless of the order of the contact positions. -/
theorem outside_cycle_distance_lengths (c : G.Walk x x) (hc : c.IsCycle)
    (hr : r ∉ c.support) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (hne : i ≠ j) (hri : G.Adj r (c.getVert i)) (hrj : G.Adj r (c.getVert j)) :
    Nat.dist i j + 2 ∈ G.cycleLengths ∧
      c.length - Nat.dist i j + 2 ∈ G.cycleLengths := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : Nat.dist i j = j - i := by simp only [Nat.dist]; omega
    obtain ⟨q, hq, hql⟩ := outside_cycle_forward_witness c hc hr hij hj hri hrj
    obtain ⟨q', hq', hql'⟩ := outside_cycle_complement_witness c hc hr hij hj hri hrj
    exact ⟨mem_cycleLengths_intro hq (by simpa only [hd] using hql),
      mem_cycleLengths_intro hq' (by simpa only [hd] using hql')⟩
  · have hd : Nat.dist i j = i - j := by simp only [Nat.dist]; omega
    obtain ⟨q, hq, hql⟩ := outside_cycle_forward_witness c hc hr hji hi hrj hri
    obtain ⟨q', hq', hql'⟩ := outside_cycle_complement_witness c hc hr hji hi hrj hri
    exact ⟨mem_cycleLengths_intro hq (by simpa only [hd] using hql),
      mem_cycleLengths_intro hq' (by simpa only [hd] using hql')⟩

theorem outside_cycle_distance_odd_lengths (c : G.Walk x x) (hc : c.IsCycle)
    (hCodd : Odd c.length) (hr : r ∉ c.support) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (hne : i ≠ j)
    (hri : G.Adj r (c.getVert i)) (hrj : G.Adj r (c.getVert j)) :
    (Odd (Nat.dist i j) → Nat.dist i j + 2 ∈ G.oddCycleLengths) ∧
    (Even (Nat.dist i j) → c.length - Nat.dist i j + 2 ∈ G.oddCycleLengths) := by
  obtain ⟨hf, hb⟩ := outside_cycle_distance_lengths c hc hr hi hj hne hri hrj
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hf
    refine mem_oddCycleLengths_intro hq ?_ ?_
    · rw [← hlen]
    · exact hodd.add_even (by simp)
  · obtain ⟨_, q, hq, hlen⟩ := mem_cycleLengths hb
    refine mem_oddCycleLengths_intro hq ?_ ?_
    · rw [← hlen]
    · have hparity : Odd (c.length - Nat.dist i j + 2) := by
        have hd : Nat.dist i j < c.length := by simp only [Nat.dist]; omega
        simp only [Nat.odd_iff] at hCodd ⊢
        simp only [Nat.even_iff] at heven
        omega
      exact hparity

/-- The normalized different-contact case. Position zero is a B-contact
outside all A-contacts; only 2k of the available A-contacts are selected. -/
theorem exterior_different_contacts_normalized_many_odd_lengths
    (c : G.Walk x x) (hc : c.IsCycle) (hCodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hAx : ¬ G.Adj A x) (hBx : G.Adj B x)
    (k : ℕ) (hk : 1 ≤ k)
    (hAcontacts : 2 * k ≤ (exteriorCommonVertices c A A).ncard)
    (hBcontacts : 2 ≤ (exteriorCommonVertices c B B).ncard)
    (hcap : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (hfinite : G.oddCycleLengths.Finite) :
    k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  let X := exteriorCommonPositions c A A
  let Z := exteriorCommonPositions c B B
  have hXcard : 2 * k ≤ X.card := by
    simpa only [X, exteriorCommonPositions_card c hc] using hAcontacts
  obtain ⟨D, hDX, hDcard⟩ := Finset.exists_subset_card_eq hXcard
  let O := hfinite.toFinset
  have hD : ∀ d ∈ D, 0 < d ∧ d < c.length := by
    intro d hd
    obtain ⟨hdL, hAd, _⟩ := (mem_exteriorCommonPositions c A A d).mp (hDX hd)
    have hdne : d ≠ 0 := by
      intro hd0
      exact hAx (by simpa only [hd0, Walk.getVert_zero] using hAd)
    exact ⟨Nat.pos_of_ne_zero hdne, hdL⟩
  have hAd : ∀ d ∈ D, G.Adj A (c.getVert d) := by
    intro d hd
    exact ((mem_exteriorCommonPositions c A A d).mp (hDX hd)).2.1
  have hZ : ∀ z ∈ Z, z < c.length := by
    intro z hz
    exact ((mem_exteriorCommonPositions c B B z).mp hz).1
  have hBz : ∀ z ∈ Z, G.Adj B (c.getVert z) := by
    intro z hz
    exact ((mem_exteriorCommonPositions c B B z).mp hz).2.1
  have hzero : 0 ∈ Z := by
    apply (mem_exteriorCommonPositions c B B 0).mpr
    exact ⟨by have := hc.three_le_length; omega, by simpa using hBx, by simpa using hBx⟩
  have hZcard : 2 ≤ Z.card := by
    simpa only [Z, exteriorCommonPositions_card c hc] using hBcontacts
  have hAout : A ∉ c.support := havoid A S.start_mem_support
  have hmemO : ∀ n, n ∈ G.oddCycleLengths → n ∈ O := by
    intro n hn
    exact hfinite.mem_toFinset.mpr hn
  have hcount : k + 1 ≤ O.card := by
    apply different_contacts_lengths_card D Z O hc.three_le_length hCodd hs hk
      hD hDcard hZ hzero hZcard
    · exact hmemO _ (mem_oddCycleLengths_intro hc rfl hCodd)
    · intro n hn
      exact hcap n (hfinite.mem_toFinset.mp hn)
    · intro d hd e he hne hodd
      exact hmemO _ ((outside_cycle_distance_odd_lengths c hc hCodd hAout
        (hD d hd).2 (hD e he).2 hne (hAd d hd) (hAd e he)).1 hodd)
    · intro d hd e he hne heven
      exact hmemO _ ((outside_cycle_distance_odd_lengths c hc hCodd hAout
        (hD d hd).2 (hD e he).2 hne (hAd d hd) (hAd e he)).2 heven)
    · intro d hd z hz hne hodd
      exact hmemO _ ((exterior_cycle_distance_odd_lengths c hc hCodd S hS hs havoid
        (hD d hd).2 (hZ z hz) hne (hAd d hd) (hBz z hz)).1 hodd)
    · intro d hd z hz hne heven
      exact hmemO _ ((exterior_cycle_distance_odd_lengths c hc hCodd S hS hs havoid
        (hD d hd).2 (hZ z hz) hne (hAd d hd) (hBz z hz)).2 heven)
  simpa only [O, ← Set.ncard_eq_toFinset_card G.oddCycleLengths hfinite] using hcount

/-- At least 2k A-contacts, two B-contacts, and one B-contact absent from A
force k+1 actual odd cycle lengths under the explicit longest-cycle bound. -/
theorem exterior_different_contacts_many_odd_lengths
    (c : G.Walk x x) (hc : c.IsCycle) (hCodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (k : ℕ) (hk : 1 ≤ k)
    (hAcontacts : 2 * k ≤ (exteriorCommonVertices c A A).ncard)
    (hBcontacts : 2 ≤ (exteriorCommonVertices c B B).ncard)
    (hdifferent : ∃ r, r ∈ c.support ∧ G.Adj B r ∧ ¬ G.Adj A r)
    (hcap : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (hfinite : G.oddCycleLengths.Finite) :
    k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  obtain ⟨r, hrC, hBr, hAr⟩ := hdifferent
  let c' := c.rotate r hrC
  have hc' : c'.IsCycle := hc.rotate hrC
  have hCodd' : Odd c'.length := by simpa only [c', Walk.length_rotate] using hCodd
  have havoid' : ∀ z ∈ S.support, z ∉ c'.support := by
    simpa only [c', Walk.mem_support_rotate_iff] using havoid
  have hAcontacts' : 2 * k ≤ (exteriorCommonVertices c' A A).ncard := by
    rw [← exteriorCommonPositions_card c' hc']
    change 2 * k ≤ (exteriorCommonPositions (c.rotate r hrC) A A).card
    rw [exteriorCommonPositions_rotate_card c hc, exteriorCommonPositions_card c hc]
    exact hAcontacts
  have hBcontacts' : 2 ≤ (exteriorCommonVertices c' B B).ncard := by
    rw [← exteriorCommonPositions_card c' hc']
    change 2 ≤ (exteriorCommonPositions (c.rotate r hrC) B B).card
    rw [exteriorCommonPositions_rotate_card c hc, exteriorCommonPositions_card c hc]
    exact hBcontacts
  have hcap' : ∀ n ∈ G.oddCycleLengths, n ≤ c'.length := by
    simpa only [c', Walk.length_rotate] using hcap
  exact exterior_different_contacts_normalized_many_odd_lengths
    c' hc' hCodd' S hS hs havoid' hAr hBr k hk hAcontacts' hBcontacts' hcap' hfinite

/-! ## Local counting in the exterior -/

/-! Distinct exterior endpoint shortcuts and their local odd cycles.
The numerical counting theorem is applied only after constructing these
actual paths and the cycles obtained from their attachment arcs. -/

variable {V : Type*} {G : SimpleGraph V} {a b r : V}

def fanShortcut (p : G.Walk a b) (r : V) (i : ℕ)
    (hi : i ≤ p.length) (hedge : G.Adj r (p.getVert i)) : G.Walk r b :=
  (Walk.cons hedge (pathInterval p i p.length hi)).copy rfl (p.getVert_length)

theorem fanShortcut_isPath (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (i : ℕ) (hi : i ≤ p.length)
    (hedge : G.Adj r (p.getVert i)) : (fanShortcut p r i hi hedge).IsPath := by
  apply (Walk.isPath_copy _ _ _).mpr
  exact (pathInterval_isPath p hp i p.length hi).cons
    (fun h => hr (pathInterval_support_subset p i p.length hi h))

theorem fanShortcut_length (p : G.Walk a b) (r : V) (i : ℕ)
    (hi : i ≤ p.length) (hedge : G.Adj r (p.getVert i)) :
    (fanShortcut p r i hi hedge).length = p.length - i + 1 := by
  simp only [fanShortcut, Walk.length_copy, Walk.length_cons,
    pathInterval_length p i p.length hi le_rfl]

theorem fanShortcut_support (p : G.Walk a b) (r : V) (i : ℕ)
    (hi : i ≤ p.length) (hedge : G.Adj r (p.getVert i)) :
    ∀ z ∈ (fanShortcut p r i hi hedge).support, z = r ∨ z ∈ p.support := by
  intro z hz
  rw [fanShortcut, Walk.support_copy, Walk.support_cons] at hz
  rcases List.mem_cons.mp hz with hzr | hz
  · exact Or.inl hzr
  · exact Or.inr (pathInterval_support_subset p i p.length hi hz)

/-- The shortcut family has precisely one length for each neighbor position.
Its least member has the opposite parity to the terminal-tail length `a`;
the other parity gives genuine local odd cycles, never the invalid length 2. -/
theorem fan_shortcut_length_family (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) (hne : (pathNeighborPositions p r).Nonempty) :
    ∃ a₀ : ℕ, ∃ X : Finset ℕ,
      X.card = (pathNeighborPositions p r).card ∧
      a₀ + 1 ∈ X ∧ (∀ x ∈ X, a₀ + 1 ≤ x) ∧
      (∀ x ∈ X, x % 2 = a₀ % 2 → x - a₀ + 1 ∈ G.oddCycleLengths) ∧
      (∀ x ∈ X, ∃ q : G.Walk r b, q.IsPath ∧ q.length = x ∧
        ∀ z ∈ q.support, z = r ∨ z ∈ p.support) := by
  classical
  let S := pathNeighborPositions p r
  let m := S.max' hne
  have hmmem : m ∈ S := S.max'_mem hne
  have hm := (mem_pathNeighborPositions p r m).mp hmmem
  let a₀ := p.length - m
  let X := S.image (fun i => p.length - i + 1)
  have hxi : Set.InjOn (fun i => p.length - i + 1) S := by
    intro i hi j hj heq
    have hi' := ((mem_pathNeighborPositions p r i).mp hi).1
    have hj' := ((mem_pathNeighborPositions p r j).mp hj).1
    change p.length - i + 1 = p.length - j + 1 at heq
    omega
  refine ⟨a₀, X, Finset.card_image_of_injOn hxi, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨m, hmmem, rfl⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have him := S.le_max' i hi
    dsimp [a₀]
    omega
  · intro x hx hpar
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have hi' := (mem_pathNeighborPositions p r i).mp hi
    have him := S.le_max' i hi
    have himlt : i < m := by
      dsimp [a₀] at hpar
      omega
    have hdiff : i % 2 ≠ m % 2 := by
      dsimp [a₀] at hpar
      omega
    have hcycle := fan_odd_cycle_length p hp hr himlt hm.1 hi'.2 hm.2 hdiff
    have hlen : x - a₀ + 1 = m - i + 2 := by dsimp [a₀]; omega
    exact hlen.symm ▸ hcycle
  · intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    have hi' := (mem_pathNeighborPositions p r i).mp hi
    refine ⟨fanShortcut p r i hi'.1 hi'.2,
      fanShortcut_isPath p hp hr i hi'.1 hi'.2, ?_,
      fanShortcut_support p r i hi'.1 hi'.2⟩
    exact (fanShortcut_length p r i hi'.1 hi'.2).trans hix

/-- Gyárfás's local endpoint count, with all three cycle families constructed
from actual paths. The chosen B contact at the cycle root is excluded from
the nonempty A-contact index set D. No cycle oracle is an input. -/
theorem exterior_local_length_count {x : V}
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    (hrC : r ∉ c.support) (hpC : ∀ z ∈ p.support, z ∉ c.support)
    (hBx : G.Adj b x) (hfin : G.oddCycleLengths.Finite)
    (D : Finset ℕ) (hD : ∀ i ∈ D, 0 < i ∧ i < c.length ∧ G.Adj r (c.getVert i))
    (hDne : D.Nonempty) (q₀ : ℕ)
    (hsize : (pathNeighborPositions p r).card = q₀ + 1) :
    q₀ + (D.card + 1) / 2 ≤ G.oddCycleLengths.ncard := by
  classical
  have hSne : (pathNeighborPositions p r).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, X, hXcard, hminmem, hmin, hlocal, hpaths⟩ :=
    fan_shortcut_length_family p hp hr hSne
  let O := hfin.toFinset
  let Y := D.image (fun i => i + 2)
  have hYcard : Y.card = D.card := Finset.card_image_of_injective D (by
    intro i j h
    change i + 2 = j + 2 at h
    omega)
  have hYne : Y.Nonempty := hDne.image _
  have hYbounds : ∀ y ∈ Y, 3 ≤ y ∧ y ≤ c.length + 1 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have := hD i hi
    omega
  have hcycles : ∀ n ∈ X, ∀ i ∈ D,
      (Odd (n + i + 2) → n + i + 2 ∈ O) ∧
      (Even (n + i + 2) → n + (c.length - i) + 2 ∈ O) := by
    intro n hn i hi
    obtain ⟨S, hS, hlen, hsub⟩ := hpaths n hn
    have hs : 1 ≤ S.length := by have := hmin n hn; omega
    have havoid : ∀ z ∈ S.support, z ∉ c.support := by
      intro z hz
      rcases hsub z hz with rfl | hzp
      · exact hrC
      · exact hpC z hzp
    have hd := hD i hi
    have hgeom := exterior_cycle_distance_odd_lengths c hc hodd S hS hs havoid (i := i) (j := 0)
      hd.2.1 (by have := hc.three_le_length; omega) (by omega) hd.2.2
      (by simpa only [Walk.getVert_zero] using hBx)
    have hdist : Nat.dist i 0 = i := by simp [Nat.dist]
    simp only [hlen, hdist] at hgeom
    constructor
    · intro hpar
      apply hfin.mem_toFinset.mpr
      exact hgeom.1 (by rw [Nat.odd_iff] at hpar ⊢; omega)
    · intro hpar
      apply hfin.mem_toFinset.mpr
      exact hgeom.2 (by rw [Nat.even_iff] at hpar ⊢; omega)
  have hcount := local_length_counting O X Y c.length a₀ q₀ hodd
    (fun n hn => hmax n (hfin.mem_toFinset.mp hn))
    (hXcard.trans hsize) hminmem hmin hYne hYbounds
    (fun n hn hpar => hfin.mem_toFinset.mpr (hlocal n hn hpar))
    (by
      intro n hn y hy hpar
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (hcycles n hn i hi).1 (by simpa only [Nat.add_assoc] using hpar))
    (by
      intro n hn y hy hpar
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hg := (hcycles n hn i hi).2 (by simpa only [Nat.add_assoc] using hpar)
      have hiL := (hD i hi).2.1
      have heq : n + (c.length + 4 - (i + 2)) = n + (c.length - i) + 2 := by omega
      exact heq.symm ▸ hg)
  simpa only [hYcard, O, ← Set.ncard_eq_toFinset_card G.oddCycleLengths hfin] using hcount

/-! ## Odd-cycle counting in the exterior

The exterior of a longest odd cycle loses that cycle's odd length.
This is a strict cardinality reduction for the actual cycle-length sets in #58.
-/

variable {V : Type*} {G : SimpleGraph V}

/-- Every exterior odd cycle maps to an ambient odd cycle, whose length differs
from the longest cycle's length by the proved disjoint-cycle comparison. -/
theorem exterior_oddCycleLengths_subset (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length) :
    (G.induce {z | z ∉ c.support}).oddCycleLengths ⊆
      G.oddCycleLengths \ {c.length} := by
  intro n hn
  let f := Copy.induce G {z | z ∉ c.support}
  have hnG := f.oddCycleLengths_subset hn
  refine ⟨hnG, ?_⟩
  intro hne
  have hnc : n = c.length := Set.mem_singleton_iff.mp hne
  obtain ⟨v, d, hd, hlen, hoddn⟩ := mem_oddCycleLengths_elim hn
  let q := Walk.map f.toHom d
  have hq : q.IsCycle := hd.map f.injective
  have hqlen : q.length = n := (Walk.length_map f.toHom d).trans hlen
  have hqodd : Odd q.length := by simpa only [hqlen] using hoddn
  have hdisj : c.support.Disjoint q.support := by
    intro z hzc hzq
    change z ∈ (Walk.map f.toHom d).support at hzq
    rw [Walk.support_map] at hzq
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hzq
    change u.val = z at heq
    exact u.property (heq.symm ▸ hzc)
  have hlt := longest_odd_cycle_disjoint_shorter hG hdel c hc hodd hmax q hq hqodd hdisj
  omega

/-- The exterior odd-length set has at least one fewer member than the ambient
set. Finiteness applies to the length set, with no finite-vertex assumption. -/
theorem exterior_oddCycleLengths_ncard_add_one_le (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (hfin : G.oddCycleLengths.Finite) :
    (G.induce {z | z ∉ c.support}).oddCycleLengths.ncard + 1 ≤
      G.oddCycleLengths.ncard := by
  have hsub := exterior_oddCycleLengths_subset hG hdel c hc hodd hmax
  have houtfin : (G.induce {z | z ∉ c.support}).oddCycleLengths.Finite :=
    hfin.subset (fun n hn => (hsub hn).1)
  have hcnot : c.length ∉ (G.induce {z | z ∉ c.support}).oddCycleLengths := by
    intro h
    exact (hsub h).2 (by simp)
  have hcmem : c.length ∈ G.oddCycleLengths :=
    mem_oddCycleLengths_intro hc rfl hodd
  have hins : insert c.length (G.induce {z | z ∉ c.support}).oddCycleLengths ⊆
      G.oddCycleLengths := Set.insert_subset hcmem (fun n hn => (hsub hn).1)
  have hcard := Set.ncard_le_ncard hins hfin
  rwa [Set.ncard_insert_of_notMem hcnot houtfin] at hcard

/-- Any ambient bound `k` strictly exceeds the exterior odd-length count.
In particular the existence of the given odd cycle makes `k ≥ 1` automatic. -/
theorem exterior_oddCycleLengths_ncard_lt (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (hfin : G.oddCycleLengths.Finite) {k : ℕ} (hcard : G.oddCycleLengths.ncard ≤ k) :
    (G.induce {z | z ∉ c.support}).oddCycleLengths.ncard < k := by
  have h := exterior_oddCycleLengths_ncard_add_one_le hG hdel c hc hodd hmax hfin
  omega

/-! ## Fan attachment

Many same-parity paths in an exterior set force many odd cycle lengths.
-/

variable {V : Type*} {G : SimpleGraph V}

theorem exterior_same_parity_paths_force_odd_lengths
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (B : Set V) (hdis : Disjoint {z | z ∈ c.support} B)
    (hBpair : ∃ u ∈ B, ∃ v ∈ B, u ≠ v) (k : ℕ)
    (hmany : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∃ ε < 2, k + 1 ≤ (parityPathLengthsWithin G B u v ε).ncard)
    (hfin : G.oddCycleLengths.Finite) : k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  let A : Set V := {z | z ∈ c.support}
  obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, huu, hvv,
    p₁, p₂, hp₁, hp₂, hpdisj, hA₁, hB₁, hA₂, hB₂⟩ :=
    twoConnectors hG hdel A B hdis (LongestOddCycle.cycle_distinct_pair c hc) hBpair
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsub₁, hCsub₂, hCsum, hCpos₁, hCpos₂⟩ :=
    LongestOddCycle.two_arcs c hc hu₁ hu₂ huu
  obtain ⟨ε, hε, hcount⟩ := hmany v₁ hv₁ v₂ hv₂ hvv
  have huv₁ : u₁ ≠ v₁ := by
    intro h
    exact Set.disjoint_left.mp hdis hu₁ (h.symm ▸ hv₁)
  have huv₂ : u₂ ≠ v₂ := by
    intro h
    exact Set.disjoint_left.mp hdis hu₂ (h.symm ▸ hv₂)
  let t := p₁.length + p₂.length
  have ht : 2 ≤ t := by
    have := LongestOddCycle.walk_length_pos p₁ huv₁
    have := LongestOddCycle.walk_length_pos p₂ huv₂
    omega
  have hchoice : ∃ C : G.Walk u₁ u₂, C.IsPath ∧
      (∀ z, z ∈ C.support → z ∈ A) ∧ 0 < C.length ∧
      (t + C.length + ε) % 2 = 1 := by
    by_cases h₁ : (t + C₁.length + ε) % 2 = 1
    · exact ⟨C₁, hC₁, hCsub₁, hCpos₁, h₁⟩
    · refine ⟨C₂, hC₂, hCsub₂, hCpos₂, ?_⟩
      rw [Nat.odd_iff] at hodd
      omega
  obtain ⟨C, hC, hCsub, hCpos, hCpar⟩ := hchoice
  let P := parityPathLengthsWithin G B v₁ v₂ ε
  have hmap : Set.MapsTo (fun n : ℕ ↦ t + C.length + n) P G.oddCycleLengths := by
    intro n hn
    have hpair := parityPathLengthsWithin_eq.mp hn
    have hpath : n ∈ pathLengthsWithin G B v₁ v₂ := hpair.1
    have hnpar : n % 2 = ε := hpair.2
    obtain ⟨q, hq, hlen, hqsub⟩ := mem_pathLengthsWithin_iff.mp hpath
    have hwn := LongestOddCycle.bridge_cycle_length A B hdis p₁ p₂ hp₁ hp₂ hpdisj
      hA₁ hB₁ hA₂ hB₂ C q hC hq hCsub hqsub (by omega)
    rw [hlen] at hwn
    obtain ⟨v, w, hwC, hwl⟩ := mem_cycleLengths hwn
    refine mem_oddCycleLengths_intro hwC hwl ?_
    rw [Nat.odd_iff]
    show (t + C.length + n) % 2 = 1
    have hkey : (t + C.length + n) % 2 = 1 := by
      omega
    exact hkey
  have hinj : Set.InjOn (fun n : ℕ ↦ t + C.length + n) P := by
    intro n hn m hm hnm
    dsimp at hnm
    omega
  exact hcount.trans (Set.ncard_le_ncard_of_injOn _ hmap hinj hfin)

/-- A bipartite fan outside an odd cycle forces k+1 distinct odd lengths
in a graph with two disjoint connectors. The counted fan paths retain
their support restriction when they are spliced to the cycle. -/
theorem exterior_bipartite_fan_force_odd_lengths [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b x r : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    (houtside : Disjoint {z | z ∈ c.support} {z | z = r ∨ z ∈ p.support})
    (h0 : G.Adj r a) (hL : G.Adj r b)
    (he : ∀ s ∈ pathNeighborPositions p r, Even s)
    {k : ℕ} (hk : 1 ≤ k) (hsize : 2 * k + 1 ≤ (pathNeighborPositions p r).card)
    (hfin : G.oddCycleLengths.Finite) : k + 1 ≤ G.oddCycleLengths.ncard := by
  apply exterior_same_parity_paths_force_odd_lengths hG hdel c hc hodd
    {z | z = r ∨ z ∈ p.support} houtside _ k _ hfin
  · refine ⟨r, Or.inl rfl, a, Or.inr p.start_mem_support, ?_⟩
    exact h0.ne
  · intro u hu v hv huv
    exact bipartite_neighbor_fan_many_paths_within p hp hr h0 hL he hk hsize huv hu hv

/-! ## Four-contact cyclic orderings -/

variable {V : Type*} {G : SimpleGraph V} {x A B u v z : V}

/-- A simple arc closes through two exterior vertices and one vertex absent
from the arc, giving an actual cycle four edges longer than that arc. -/
theorem four_contact_proper_arc_length (c : G.Walk x x) (p : G.Walk u v)
    (hp : p.IsPath) (hpsub : p.support ⊆ c.support) (huv : u ≠ v)
    (hA : A ∉ c.support) (hB : B ∉ c.support) (hAB : A ≠ B)
    (hz : z ∉ p.support) (hAu : G.Adj A u) (hBv : G.Adj B v)
    (hAz : G.Adj A z) (hBz : G.Adj B z) :
    p.length + 4 ∈ G.cycleLengths := by
  have hAv : A ≠ v := by
    intro h
    apply hA
    simpa only [h] using hpsub p.end_mem_support
  have huB : u ≠ B := by
    intro h
    apply hB
    simpa only [← h] using hpsub p.start_mem_support
  have huz : u ≠ z := by
    intro h
    exact hz (h ▸ p.start_mem_support)
  have hzv : z ≠ v := by
    intro h
    exact hz (h.symm ▸ p.end_mem_support)
  let w : G.Walk u v := Walk.cons hAu.symm
    (Walk.cons hAz (Walk.cons hBz.symm (Walk.cons hBv Walk.nil)))
  have hw : w.IsPath := by
    simp [w, Walk.isPath_def, hAu.ne.symm, hAz.ne, hAB, hAv,
      hBz.ne.symm, hzv, hBv.ne, huB, huz, huv]
  have hwlen : w.length = 4 := by simp [w]
  have hmeet : ∀ y, y ∈ p.support → y ∈ w.support → y = u ∨ y = v := by
    intro y hyp hyw
    simp only [w, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hyw
    rcases hyw with hy | hy | hy | hy | hy
    · exact Or.inl hy
    · exact (hA (hy ▸ hpsub hyp)).elim
    · exact (hz (hy ▸ hyp)).elim
    · exact (hB (hy ▸ hpsub hyp)).elim
    · exact Or.inr hy
  refine mem_cycleLengths_intro
    (cycle_of_two_paths p w hp hw hmeet (by omega)) ?_
  rw [two_paths_cycle_length, hwlen]

private theorem cyclic_val_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    (b - a).val = if a.val ≤ b.val then b.val - a.val
      else n - (a.val - b.val) := by
  split_ifs with h
  · exact ZMod.val_sub h
  · have hba : b.val < a.val := by omega
    have hne : a - b ≠ 0 := by
      intro heq
      have he := congrArg ZMod.val (sub_eq_zero.mp heq)
      omega
    have : NeZero (a - b) := ⟨hne⟩
    have he := ZMod.val_neg_of_ne_zero (a - b)
    rw [ZMod.val_sub hba.le] at he
    simpa only [neg_sub] using he

private theorem four_interval_support_range (c : G.Walk x x) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ c.length) {y : V}
    (hy : y ∈ (pathInterval c i j hij).support) :
    ∃ s, i ≤ s ∧ s ≤ j ∧ c.getVert s = y := by
  obtain ⟨s, hs, hsl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  rw [pathInterval_length c i j hij hj] at hsl
  refine ⟨i + s, by omega, by omega, ?_⟩
  simpa only [pathInterval_getVert c i j hij s
    (show i + s ≤ j by omega)] using hs

/-- Four contacts at arbitrary cyclic positions give a genuine odd cycle.
The common contact lies later than the chosen forward arc, so its vertex is
absent from that arc even when the arc crosses the indexed cycle root. -/
theorem four_contact_cyclic_odd_length (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hA : A ∉ c.support) (hB : B ∉ c.support) (hAB : A ≠ B)
    (a b t : ZMod c.length) (hodd : Odd (b - a).val)
    (hbt : (b - a).val < (t - a).val)
    (hAa : G.Adj A (c.getVert a.val)) (hBb : G.Adj B (c.getVert b.val))
    (hAt : G.Adj A (c.getVert t.val)) (hBt : G.Adj B (c.getVert t.val)) :
    (b - a).val + 4 ∈ G.oddCycleLengths := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have ht := ZMod.val_lt t
  have hdpos : 0 < (b - a).val := by
    rw [Nat.odd_iff] at hodd
    omega
  have habne : a.val ≠ b.val := by
    intro heq
    have he : a = b := ZMod.val_injective _ heq
    subst b
    simp at hdpos
  have huv : c.getVert a.val ≠ c.getVert b.val := by
    intro heq
    exact habne (hc.getVert_injOn'
      (show a.val ≤ c.length - 1 by omega)
      (show b.val ≤ c.length - 1 by omega) heq)
  have hlength : (b - a).val + 4 ∈ G.cycleLengths := by
    by_cases hab : a.val < b.val
    · let p := pathInterval c a.val b.val hab.le
      have hp : p.IsPath := pathInterval_isPath_cycle c hc a.val b.val hab.le
        (by have := hc.three_le_length; omega)
      have hpsub : p.support ⊆ c.support :=
        pathInterval_support_subset c a.val b.val hab.le
      have hplen : p.length = (b - a).val := by
        rw [ZMod.val_sub hab.le]
        exact pathInterval_length c a.val b.val hab.le hb.le
      have htnot : c.getVert t.val ∉ p.support := by
        intro hmem
        obtain ⟨s, his, hsj, hse⟩ := four_interval_support_range c hab.le hb.le hmem
        have hst := hc.getVert_injOn'
          (show s ≤ c.length - 1 by omega)
          (show t.val ≤ c.length - 1 by omega) hse
        have hval : (t - a).val = t.val - a.val := ZMod.val_sub (by omega)
        rw [ZMod.val_sub hab.le, hval] at hbt
        omega
      simpa only [hplen] using four_contact_proper_arc_length c p hp hpsub huv
        hA hB hAB htnot hAa hBb hAt hBt
    · have hba : b.val < a.val := by omega
      have hd : (b - a).val = c.length - (a.val - b.val) := by
        rw [cyclic_val_sub, ite_eq_right (show ¬a.val ≤ b.val by omega)]
      have hta : t.val < a.val := by
        by_contra! hat
        rw [hd, ZMod.val_sub hat] at hbt
        omega
      have htb : b.val < t.val := by
        rw [hd, cyclic_val_sub a t,
          ite_eq_right (show ¬a.val ≤ t.val by omega)] at hbt
        omega
      let p := cycleComplementArc c b.val a.val
      have hp : p.IsPath := cycleComplementArc_isPath c hc hba ha
      have hpsub : p.support ⊆ c.support :=
        cycleComplementArc_support_subset c b.val a.val
      have hplen : p.length = (b - a).val := by
        rw [hd]
        have he := cycleComplementArc_length c hb.le ha.le
        change (cycleComplementArc c b.val a.val).length = _
        rw [he]
        omega
      have htnot : c.getVert t.val ∉ (cycleComplementArc c b.val a.val).support := by
        intro hmem
        have hmem' :
            c.getVert t.val ∈ ((c.drop a.val).append (c.take b.val)).support := by
          rw [← cycleComplementArc_eq]
          exact hmem
        rw [Walk.mem_support_append_iff] at hmem'
        rcases hmem' with hmem | hmem
        · obtain ⟨s, hs, hsl⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
          rw [Walk.drop_length] at hsl
          rw [Walk.drop_getVert] at hs
          have he := hc.getVert_injOn
            (show 1 ≤ a.val + s ∧ a.val + s ≤ c.length by omega)
            (show 1 ≤ t.val ∧ t.val ≤ c.length by omega) hs
          omega
        · obtain ⟨s, hs, hsl⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
          rw [Walk.take_length, Nat.min_eq_left hb.le] at hsl
          rw [Walk.take_getVert, Nat.min_eq_right hsl] at hs
          have he := hc.getVert_injOn'
            (show s ≤ c.length - 1 by omega)
            (show t.val ≤ c.length - 1 by omega) hs
          omega
      simpa only [hplen] using four_contact_proper_arc_length c p hp hpsub huv
        hA hB hAB htnot hAa hBb hAt hBt
  obtain ⟨v, wc, hcyc, hclen⟩ := mem_cycleLengths hlength
  exact mem_oddCycleLengths_intro hcyc hclen (hodd.add_even ⟨2, rfl⟩)

/-! ## Independent sets outside the cycle -/

variable {V : Type*} {G : SimpleGraph V} {x T U : V}

/-- Two distinct exterior vertices each adjacent to an entire simple cycle
produce an actual simple cycle two edges longer. -/
theorem two_outside_full_spokes_long_cycle (c : G.Walk x x) (hc : c.IsCycle)
    (hT : T ∉ c.support) (hU : U ∉ c.support) (hTU : T ≠ U)
    (hTa : ∀ v ∈ c.support, G.Adj T v)
    (hUa : ∀ v ∈ c.support, G.Adj U v) :
    ∃ q : G.Walk c.tail.penultimate c.tail.penultimate,
      q.IsCycle ∧ q.length = c.length + 2 := by
  let p := cycleWithoutRoot c hc
  have hp : p.IsPath := cycleWithoutRoot_isPath c hc
  have hplen : p.length = c.length - 2 := cycleWithoutRoot_length c hc
  have hpsub : ∀ z ∈ p.support, z ∈ c.support := by
    intro z hz
    have hztail : z ∈ c.tail.support := by
      have hz' : z ∈ c.tail.dropLast.support := by
        have hzdef : p = cycleWithoutRoot c hc := rfl
        rw [hzdef, cycleWithoutRoot_eq] at hz
        exact hz
      rw [Walk.support_dropLast (cycleWithoutRoot_tail_notNil c hc)] at hz'
      have hlast := Walk.support_dropLast_concat
        (cycleWithoutRoot_tail_notNil c hc)
      have hz'' : z ∈ c.tail.dropLast.support ++ [x] := by
        rw [Walk.support_dropLast (cycleWithoutRoot_tail_notNil c hc)]
        exact List.mem_append.mpr (Or.inl hz')
      rw [hlast] at hz''
      exact hz''
    rw [← Walk.cons_support_tail hc.not_nil]
    exact List.mem_cons_of_mem _ hztail
  have hTnotp : T ∉ p.support := fun h => hT (hpsub _ h)
  have hUnotp : U ∉ p.support := fun h => hU (hpsub _ h)
  have hTx : T ≠ x := by
    intro h
    apply hT
    simpa only [h] using c.start_mem_support
  have hUx : U ≠ x := by
    intro h
    apply hU
    simpa only [h] using c.start_mem_support
  have hTxedge := hTa x c.start_mem_support
  have hxUedge := (hUa x c.start_mem_support).symm
  have hUsnd := hUa c.snd (hpsub _ p.start_mem_support)
  have hEndT := (hTa c.tail.penultimate (hpsub _ p.end_mem_support)).symm
  have hpU : (Walk.cons hUsnd p).IsPath := hp.cons hUnotp
  have hxnot : x ∉ (Walk.cons hUsnd p).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hUx.symm, cycleWithoutRoot_root_notMem c hc⟩
  have hpxU : (Walk.cons hxUedge (Walk.cons hUsnd p)).IsPath := hpU.cons hxnot
  have hTnot : T ∉ (Walk.cons hxUedge (Walk.cons hUsnd p)).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hTx, hTU, hTnotp⟩
  let q : G.Walk T c.tail.penultimate :=
    Walk.cons hTxedge (Walk.cons hxUedge (Walk.cons hUsnd p))
  have hq : q.IsPath := hpxU.cons hTnot
  have hqlen : q.length = p.length + 3 := by simp [q, Nat.add_assoc]
  have hn3 := hc.three_le_length
  refine ⟨Walk.cons hEndT q, ?_, ?_⟩
  · apply cycle_of_path_and_edge q hq hEndT
    rw [hqlen, hplen]
    omega
  · rw [Walk.length_cons, hqlen, hplen]
    omega

/-- Gyárfás's independent-exterior case: an actual longest odd cycle in a
finite graph of minimum degree at least `2*k+1`, with at most `k` distinct odd
cycle lengths and independent exterior, forces complete-graph containment. -/
theorem clique_of_independent_outside_longest_odd_cycle [Finite V] (k : ℕ)
    (hmin : ∀ v, 2 * k + 1 ≤ (G.neighborSet v).ncard)
    (hfin : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k)
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ m ∈ G.oddCycleLengths, m ≤ c.length)
    (hind : ∀ {u v}, u ∉ c.support → v ∉ c.support → ¬G.Adj u v) :
    (completeGraph (Fin (2 * k + 2))).IsContained G := by
  classical
  let := Fintype.ofFinite V
  have houtside : ∃ T : V, T ∉ c.support := by
    by_contra! hall
    have hdegree := odd_cycle_root_degree_le c hc hodd (fun u _ => hall u) hfin
    have hrootmin := hmin x
    omega
  obtain ⟨T, hT⟩ := houtside
  have hcover (v : V) (hv : v ∉ c.support) :
      ∀ u, G.Adj v u → u ∈ c.support := by
    intro u hadj
    by_contra hu
    exact hind hv hu hadj
  obtain ⟨hlen, hTa⟩ := outside_cycle_spoke_rigidity c hc hodd hT
    (hcover T hT) k (hmin T) hfin hk
  have hunique : ∀ U : V, U ∉ c.support → U = T := by
    intro U hU
    by_contra hUT
    obtain ⟨_, hUa⟩ := outside_cycle_spoke_rigidity c hc hodd hU
      (hcover U hU) k (hmin U) hfin hk
    obtain ⟨q, hq, hqlen⟩ := two_outside_full_spokes_long_cycle c hc hT hU
      (Ne.symm hUT) hTa hUa
    have hlong : c.length + 2 ∈ G.oddCycleLengths :=
      mem_oddCycleLengths_intro hq hqlen (hodd.add_even (by simp))
    have h := hmax _ hlong
    omega
  let p := c.dropLast
  have hp : p.IsPath := hc.isPath_dropLast
  have hplen : p.length + 1 = c.length := Walk.length_dropLast_add_one hc.not_nil
  have hpsub : ∀ u ∈ p.support, u ∈ c.support := by
    intro u hu
    rw [← Walk.support_dropLast_concat hc.not_nil]
    exact List.mem_append.mpr (Or.inl hu)
  have hsupport : ∀ u ∈ c.support, u ∈ p.support := by
    intro u hu
    rw [← Walk.support_dropLast_concat hc.not_nil] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hu
    · have hux : u = x := by simpa using hu
      simpa only [hux] using p.start_mem_support
  have hTnotp : T ∉ p.support.toFinset := by
    intro h
    exact hT (hpsub _ (List.mem_toFinset.mp h))
  have hall : (Finset.univ : Finset V) = insert T p.support.toFinset := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, List.mem_toFinset, true_iff]
    by_cases hu : u ∈ c.support
    · exact Or.inr (hsupport u hu)
    · exact Or.inl (hunique u hu)
  have hcyclecard : p.support.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    exact hplen
  have hcardV : Fintype.card V = 2 * k + 2 := by
    rw [← Finset.card_univ, hall, Finset.card_insert_of_notMem hTnotp, hcyclecard, hlen]
  have hdeg (v : V) : G.degree v = Fintype.card V - 1 := by
    have hcount : (G.neighborSet v).ncard = G.degree v :=
      (Set.fintypeCard_eq_ncard _).symm.trans (G.card_neighborSet_eq_degree v)
    have hlow := hmin v
    rw [hcount] at hlow
    have hup := G.degree_lt_card_verts v
    omega
  have htop : G = ⊤ := SimpleGraph.eq_top_iff_forall_isUniversal.mpr
    (fun v => (G.degree_eq_card_sub_one v).mp (hdeg v))
  have hemb : Nonempty (Fin (2 * k + 2) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin, hcardV, le_refl])
  rw [htop]
  exact SimpleGraph.isContained_top_iff.mpr hemb

/-! ## One-contact attachments

Actual odd-cycle lengths forced by many supported paths through one cycle contact.
-/

variable {V : Type*} {G : SimpleGraph V}

theorem cycle_without_root_pair {x : V} (c : G.Walk x x) (hc : c.IsCycle) :
    ∃ u, (u ∈ c.support ∧ u ≠ x) ∧
      ∃ v, (v ∈ c.support ∧ v ≠ x) ∧ u ≠ v := by
  have hl := hc.three_le_length
  have h₁ : c.getVert 1 ≠ x := by
    intro h
    have := (hc.getVert_endpoint_iff (by omega)).mp h
    omega
  have h₂ : c.getVert 2 ≠ x := by
    intro h
    have := (hc.getVert_endpoint_iff (by omega)).mp h
    omega
  refine ⟨c.getVert 1, ⟨c.getVert_mem_support _, h₁⟩,
    c.getVert 2, ⟨c.getVert_mem_support _, h₂⟩, ?_⟩
  intro h
  have := hc.getVert_injOn (by simp; omega) (by simp; omega) h
  omega

/-- Of two vertex-disjoint connectors, at least one avoids a prescribed vertex. -/
theorem connector_avoiding_vertex (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    (A B : Set V) (hAB : Disjoint A B)
    (hA : ∃ u ∈ A, ∃ v ∈ A, u ≠ v)
    (hB : ∃ u ∈ B, ∃ v ∈ B, u ≠ v) (x : V) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.IsPath ∧ x ∉ p.support ∧
      (∀ z, z ∈ p.support → z ∈ A → z = u) ∧
      (∀ z, z ∈ p.support → z ∈ B → z = v) := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, _, _,
    p₁, p₂, hp₁, hp₂, hdis, hA₁, hB₁, hA₂, hB₂⟩ :=
    twoConnectors hG hdel A B hAB hA hB
  by_cases hx : x ∈ p₁.support
  · exact ⟨u₂, hu₂, v₂, hv₂, p₂, hp₂, fun h => hdis x hx h, hA₂, hB₂⟩
  · exact ⟨u₁, hu₁, v₁, hv₁, p₁, hp₁, hx, hA₁, hB₁⟩

/-- A supported set meeting an odd cycle only at `x` cannot supply k+1
same-parity simple x-to-v path lengths without forcing k+1 odd cycle lengths. -/
theorem one_contact_same_parity_paths_force_odd_lengths
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (B : Set V) (_hxB : x ∈ B)
    (hmeet : ∀ z, z ∈ c.support → z ∈ B → z = x)
    (hBpair : ∃ u, (u ∈ B ∧ u ≠ x) ∧ ∃ v, (v ∈ B ∧ v ≠ x) ∧ u ≠ v)
    (k : ℕ) (hmany : ∀ v ∈ B, v ≠ x →
      ∃ ε < 2, k + 1 ≤ (parityPathLengthsWithin G B x v ε).ncard)
    (hfin : G.oddCycleLengths.Finite) : k + 1 ≤ G.oddCycleLengths.ncard := by
  classical
  let A : Set V := {z | z ∈ c.support ∧ z ≠ x}
  let D : Set V := {z | z ∈ B ∧ z ≠ x}
  have hAD : Disjoint A D := Set.disjoint_left.mpr (by
    intro z hzA hzD
    exact hzA.2 (hmeet z hzA.1 hzD.1))
  obtain ⟨u, hu, v, hv, p, hp, hxp, hA, hD⟩ :=
    connector_avoiding_vertex hG hdel A D hAD (cycle_without_root_pair c hc) hBpair x
  have hpC : ∀ z, z ∈ p.support → z ∈ c.support → z = u := by
    intro z hzp hzc
    have hzx : z ≠ x := fun h => hxp (h ▸ hzp)
    exact hA z hzp ⟨hzc, hzx⟩
  have hpB : ∀ z, z ∈ p.support → z ∈ B → z = v := by
    intro z hzp hzb
    have hzx : z ≠ x := fun h => hxp (h ▸ hzp)
    exact hD z hzp ⟨hzb, hzx⟩
  have huv : u ≠ v := by
    intro h
    exact hu.2 (hmeet u hu.1 (h.symm ▸ hv.1))
  have hppos := LongestOddCycle.walk_length_pos p huv
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsub₁, hCsub₂, hCsum, hCpos₁, hCpos₂⟩ :=
    LongestOddCycle.two_arcs c hc c.start_mem_support hu.1 hu.2.symm
  obtain ⟨ε, hε, hcount⟩ := hmany v hv.1 hv.2
  have hchoice : ∃ C : G.Walk x u, C.IsPath ∧
      (∀ z, z ∈ C.support → z ∈ c.support) ∧ 0 < C.length ∧
      (C.length + p.length + ε) % 2 = 1 := by
    by_cases h₁ : (C₁.length + p.length + ε) % 2 = 1
    · exact ⟨C₁, hC₁, hCsub₁, hCpos₁, h₁⟩
    · refine ⟨C₂, hC₂, hCsub₂, hCpos₂, ?_⟩
      rw [Nat.odd_iff] at hodd
      omega
  obtain ⟨C, hC, hCsub, hCpos, hCpar⟩ := hchoice
  have hCp : (C.append p).IsPath := path_append_of_meet_only C p hC hp
    (fun z hzC hzp => hpC z hzp (hCsub z hzC))
  let P := parityPathLengthsWithin G B x v ε
  have hmap : Set.MapsTo (fun n : ℕ => C.length + p.length + n) P G.oddCycleLengths := by
    intro n hn
    have hpair := parityPathLengthsWithin_eq.mp hn
    have hpath : n ∈ pathLengthsWithin G B x v := hpair.1
    have hnpar : n % 2 = ε := hpair.2
    obtain ⟨q, hq, hlen, hqsub⟩ := mem_pathLengthsWithin_iff.mp hpath
    have hqpos := LongestOddCycle.walk_length_pos q hv.2.symm
    have hcross : ∀ z, z ∈ (C.append p).support → z ∈ q.support → z = x ∨ z = v := by
      intro z hzCp hzq
      rcases (Walk.mem_support_append_iff _ _).mp hzCp with hzC | hzp
      · exact Or.inl (hmeet z (hCsub z hzC) (hqsub z hzq))
      · exact Or.inr (hpB z hzp (hqsub z hzq))
    have hcycle := cycle_of_two_paths (C.append p) q hCp hq hcross (by
      simp only [Walk.length_append]
      omega)
    refine mem_oddCycleLengths_intro hcycle ?_ ?_
    · simp only [Walk.length_append, Walk.length_reverse]
      have hq : q.length = n := hlen
      omega
    · rw [Nat.odd_iff]
      change (C.length + p.length + n) % 2 = 1
      change n % 2 = ε at hnpar
      omega
  have hinj : Set.InjOn (fun n : ℕ => C.length + p.length + n) P := by
    intro n hn m hm hnm
    dsimp at hnm
    omega
  exact hcount.trans (Set.ncard_le_ncard_of_injOn _ hmap hinj hfin)

/-- The one-contact attachment consequence for an actual supported bipartite fan.
The supplied pair is outside the contact, allowing two disjoint connectors. -/
theorem one_contact_bipartite_fan_force_odd_lengths [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b x r : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    (hxB : x = r ∨ x ∈ p.support)
    (hmeet : ∀ z, z ∈ c.support → (z = r ∨ z ∈ p.support) → z = x)
    (hBpair : ∃ u, ((u = r ∨ u ∈ p.support) ∧ u ≠ x) ∧
      ∃ v, ((v = r ∨ v ∈ p.support) ∧ v ≠ x) ∧ u ≠ v)
    (h0 : G.Adj r a) (hL : G.Adj r b)
    (he : ∀ s ∈ pathNeighborPositions p r, Even s)
    {k : ℕ} (hk : 1 ≤ k) (hsize : 2 * k + 1 ≤ (pathNeighborPositions p r).card)
    (hfin : G.oddCycleLengths.Finite) : k + 1 ≤ G.oddCycleLengths.ncard := by
  apply one_contact_same_parity_paths_force_odd_lengths hG hdel c hc hodd
    {z | z = r ∨ z ∈ p.support} hxB hmeet hBpair k _ hfin
  intro v hv hvx
  exact bipartite_neighbor_fan_many_paths_within p hp hr h0 hL he hk hsize hvx.symm hxB hv

/-! ## Single-intersection configurations

The longest-odd-cycle comparison also holds when the two cycles share at most
one vertex. This covers an exterior fan closed through a single cycle contact.
-/

variable {V : Type*} {G : SimpleGraph V}

namespace OneIntersection

theorem cycle_pair_avoiding {a x : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hx : x ∈ c.support) :
    ∃ u ∈ ({z | z ∈ c.support ∧ z ≠ x} : Set V),
      ∃ v ∈ ({z | z ∈ c.support ∧ z ≠ x} : Set V), u ≠ v := by
  classical
  let r := c.rotate x hx
  have hr : r.IsCycle := hc.rotate hx
  have hthree := hr.three_le_length
  have h₁ : r.getVert 1 ≠ x := by
    intro h
    have heq := hr.getVert_injOn'
      (show 1 ≤ r.length - 1 by omega) (Nat.zero_le _)
      (by simpa only [Walk.getVert_zero] using h)
    omega
  have h₂ : r.getVert 2 ≠ x := by
    intro h
    have heq := hr.getVert_injOn'
      (show 2 ≤ r.length - 1 by omega) (Nat.zero_le _)
      (by simpa only [Walk.getVert_zero] using h)
    omega
  have hne : r.getVert 1 ≠ r.getVert 2 := by
    intro h
    have heq := hr.getVert_injOn'
      (show 1 ≤ r.length - 1 by omega) (show 2 ≤ r.length - 1 by omega) h
    omega
  exact ⟨r.getVert 1,
    ⟨(Walk.mem_support_rotate_iff c x hx).mp (r.getVert_mem_support 1), h₁⟩,
    r.getVert 2,
    ⟨(Walk.mem_support_rotate_iff c x hx).mp (r.getVert_mem_support 2), h₂⟩, hne⟩

/-- A connector avoiding the unique common vertex joins any one arc from
each cycle into an actual simple cycle. -/
theorem bridge_cycle_length {a b x u v : V} (c : G.Walk a a) (d : G.Walk b b)
    (hinter : ∀ z, z ∈ c.support → z ∈ d.support → z = x)
    (p : G.Walk u v) (hp : p.IsPath)
    (hC : ∀ z, z ∈ p.support → z ∈ c.support → z = u)
    (hD : ∀ z, z ∈ p.support → z ∈ d.support → z = v)
    (qC : G.Walk x u) (qD : G.Walk x v)
    (hqC : qC.IsPath) (hqD : qD.IsPath)
    (hCsub : ∀ z, z ∈ qC.support → z ∈ c.support)
    (hDsub : ∀ z, z ∈ qD.support → z ∈ d.support)
    (hlen : 3 ≤ p.length + qC.length + qD.length) :
    p.length + qC.length + qD.length ∈ G.cycleLengths := by
  let P := qC.append p
  have hP : P.IsPath := path_append_of_meet_only qC p hqC hp (by
    intro z hzC hzp
    exact hC z hzp (hCsub z hzC))
  have hmeet : ∀ z, z ∈ P.support → z ∈ qD.support → z = x ∨ z = v := by
    intro z hzP hzD
    rcases (Walk.mem_support_append_iff _ _).mp hzP with hzC | hzp
    · exact Or.inl (hinter z (hCsub z hzC) (hDsub z hzD))
    · exact Or.inr (hD z hzp (hDsub z hzD))
  have hPlen : P.length = qC.length + p.length := Walk.length_append qC p
  have hcycle := cycle_of_two_paths P qD hP hqD hmeet (by omega)
  refine mem_cycleLengths_intro hcycle ?_
  simp only [Walk.length_append, Walk.length_reverse, hPlen]
  omega

end OneIntersection

/-- An odd cycle sharing exactly a specified single vertex with a longest
odd cycle is strictly shorter. -/
theorem longest_odd_cycle_shared_vertex_shorter (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b x : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (d : G.Walk b b) (hd : d.IsCycle) (hdodd : Odd d.length)
    (hxC : x ∈ c.support) (hxD : x ∈ d.support)
    (hinter : ∀ z, z ∈ c.support → z ∈ d.support → z = x) :
    d.length < c.length := by
  classical
  let A : Set V := {z | z ∈ c.support ∧ z ≠ x}
  let B : Set V := {z | z ∈ d.support ∧ z ≠ x}
  have hAB : Disjoint A B := Set.disjoint_left.mpr (by
    intro z hzC hzD
    exact hzC.2 (hinter z hzC.1 hzD.1))
  obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, huu, hvv,
    p₁, p₂, hp₁, hp₂, hpdisj, hA₁, hB₁, hA₂, hB₂⟩ :=
    twoConnectors hG hdel A B hAB
      (OneIntersection.cycle_pair_avoiding c hc hxC)
      (OneIntersection.cycle_pair_avoiding d hd hxD)
  have hchoose : ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v,
      p.IsPath ∧ x ∉ p.support ∧
      (∀ z, z ∈ p.support → z ∈ A → z = u) ∧
      (∀ z, z ∈ p.support → z ∈ B → z = v) := by
    by_cases hx₁ : x ∈ p₁.support
    · exact ⟨u₂, hu₂, v₂, hv₂, p₂, hp₂,
        (fun hx₂ => hpdisj x hx₁ hx₂), hA₂, hB₂⟩
    · exact ⟨u₁, hu₁, v₁, hv₁, p₁, hp₁, hx₁, hA₁, hB₁⟩
  obtain ⟨u, hu, v, hv, p, hp, hpx, hpA, hpB⟩ := hchoose
  have hpC : ∀ z, z ∈ p.support → z ∈ c.support → z = u := by
    intro z hzp hzC
    exact hpA z hzp ⟨hzC, fun heq => hpx (heq ▸ hzp)⟩
  have hpD : ∀ z, z ∈ p.support → z ∈ d.support → z = v := by
    intro z hzp hzD
    exact hpB z hzp ⟨hzD, fun heq => hpx (heq ▸ hzp)⟩
  have huv : u ≠ v := by
    intro heq
    exact hu.2 (hinter u hu.1 (heq.symm ▸ hv.1))
  have hppos := LongestOddCycle.walk_length_pos p huv
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsub₁, hCsub₂, hCsum, hCpos₁, hCpos₂⟩ :=
    LongestOddCycle.two_arcs c hc hxC hu.1 hu.2.symm
  obtain ⟨D₁, D₂, hD₁, hD₂, hDsub₁, hDsub₂, hDsum, hDpos₁, hDpos₂⟩ :=
    LongestOddCycle.two_arcs d hd hxD hv.1 hv.2.symm
  have hm₁₁ : p.length + C₁.length + D₁.length ∈ G.cycleLengths :=
    OneIntersection.bridge_cycle_length c d hinter p hp hpC hpD
      C₁ D₁ hC₁ hD₁ hCsub₁ hDsub₁ (by omega)
  have hm₂₂ : p.length + C₂.length + D₂.length ∈ G.cycleLengths :=
    OneIntersection.bridge_cycle_length c d hinter p hp hpC hpD
      C₂ D₂ hC₂ hD₂ hCsub₂ hDsub₂ (by omega)
  have hm₁₂ : p.length + C₁.length + D₂.length ∈ G.cycleLengths :=
    OneIntersection.bridge_cycle_length c d hinter p hp hpC hpD
      C₁ D₂ hC₁ hD₂ hCsub₁ hDsub₂ (by omega)
  have hm₂₁ : p.length + C₂.length + D₁.length ∈ G.cycleLengths :=
    OneIntersection.bridge_cycle_length c d hinter p hp hpC hpD
      C₂ D₁ hC₂ hD₁ hCsub₂ hDsub₁ (by omega)
  by_contra! hge
  by_cases h₁₁ : Odd (p.length + C₁.length + D₁.length)
  · have h₂₂ : Odd (p.length + C₂.length + D₂.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    have hcyc₁ := mem_cycleLengths hm₁₁
    have hcyc₂ := mem_cycleLengths hm₂₂
    obtain ⟨_, wc₁, hcyc₁, hlen₁⟩ := mem_cycleLengths hm₁₁
    obtain ⟨_, wc₂, hcyc₂, hlen₂⟩ := mem_cycleLengths hm₂₂
    have hbound₁ := hmax _ (mem_oddCycleLengths_intro hcyc₁ hlen₁ h₁₁)
    have hbound₂ := hmax _ (mem_oddCycleLengths_intro hcyc₂ hlen₂ h₂₂)
    omega
  · have h₁₂ : Odd (p.length + C₁.length + D₂.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    have h₂₁ : Odd (p.length + C₂.length + D₁.length) := by
      rw [Nat.odd_iff] at hodd hdodd h₁₁ ⊢
      omega
    have hcyc₁ := mem_cycleLengths hm₁₂
    have hcyc₂ := mem_cycleLengths hm₂₁
    obtain ⟨_, wc₁, hcyc₁, hlen₁⟩ := mem_cycleLengths hm₁₂
    obtain ⟨_, wc₂, hcyc₂, hlen₂⟩ := mem_cycleLengths hm₂₁
    have hbound₁ := hmax _ (mem_oddCycleLengths_intro hcyc₁ hlen₁ h₁₂)
    have hbound₂ := hmax _ (mem_oddCycleLengths_intro hcyc₂ hlen₂ h₂₁)
    omega

/-- Any odd cycle meeting a longest odd cycle in at most one vertex is
strictly shorter. No finite-vertex assumption is needed. -/
theorem longest_odd_cycle_subsingleton_intersection_shorter (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a b : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (d : G.Walk b b) (hd : d.IsCycle) (hdodd : Odd d.length)
    (hinter : Set.Subsingleton {z | z ∈ c.support ∧ z ∈ d.support}) :
    d.length < c.length := by
  classical
  by_cases hex : ∃ x, x ∈ c.support ∧ x ∈ d.support
  · obtain ⟨x, hxC, hxD⟩ := hex
    exact longest_odd_cycle_shared_vertex_shorter hG hdel c hc hodd hmax d hd hdodd
      hxC hxD (fun z hzC hzD => hinter ⟨hzC, hzD⟩ ⟨hxC, hxD⟩)
  · exact longest_odd_cycle_disjoint_shorter hG hdel c hc hodd hmax d hd hdodd (by
      intro z hzC hzD
      exact hex ⟨z, hzC, hzD⟩)

end

/-! ### Upstream module `Layer758.lean` -/

/-! ## Endpoint contacts -/

/-! A longest exterior path has a contact with the longest odd cycle at
each endpoint. The no-contact alternative gives an exterior bipartite fan,
whose supported paths contradict the ambient odd-length bound. -/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem longest_exterior_path_endpoint_contact [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (hfin : G.oddCycleLengths.Finite) (k : ℕ)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (hdegree : ∀ v, 2 * k + 1 ≤ (G.neighborSet v).ncard)
    {a b : {z // z ∉ c.support}}
    (p : (G.induce {z | z ∉ c.support}).Walk a b) (hp : p.IsPath)
    (hcover : ∀ u, (G.induce {z | z ∉ c.support}).Adj a u → u ∈ p.support) :
    ∃ u ∈ c.support, G.Adj a.val u := by
  classical
  let W : Set V := {z | z ∉ c.support}
  let H := G.induce W
  have hlow : H.oddCycleLengths.ncard < k :=
    exterior_oddCycleLengths_ncard_lt hG hdel c hc hodd hmax hfin hcard
  have hk : 1 ≤ k := by omega
  by_contra hnot
  have houtside : ∀ u, G.Adj a.val u → u ∈ W := by
    intro u hu huc
    exact hnot ⟨u, huc, hu⟩
  have hdeg : 2 * k + 1 ≤ (H.neighborSet a).ncard := by
    have heq : (H.neighborSet a).ncard = (G.neighborSet a.val).ncard :=
      induce_neighbor_ncard_eq_of_all_neighbors (G := G) (W := W) a houtside
    rw [heq]
    exact hdegree a.val
  have hnil : ¬p.Nil := by
    intro hnil
    have hz : (H.neighborSet a) = ∅ := by
      ext u
      constructor
      · intro hu
        have hup := hcover u hu
        have hua : u = a := by
          rw [Walk.nil_iff_support_eq.mp hnil] at hup
          simpa using hup
        subst u
        exact (hu.ne rfl).elim
      · simp
    rw [hz, Set.ncard_empty] at hdeg
    omega
  have hpt : p.tail.IsPath := hp.tail
  have hat : a ∉ p.tail.support := by
    rw [p.support_tail_of_not_nil hnil]
    exact path_start_notMem_tail p hp
  have htailcover : ∀ u, H.Adj a u → u ∈ p.tail.support := by
    intro u hu
    have hup := hcover u hu
    rw [← Walk.cons_support_tail hnil] at hup
    exact (List.mem_cons.mp hup).resolve_left hu.ne.symm
  have hHfin : H.oddCycleLengths.Finite :=
    (Copy.induce G W).oddCycleLengths_finite hfin
  obtain ⟨j, hj, hq, haq, hlast, hqcover, he, hsize⟩ :=
    low_odd_count_even_fan p.tail hpt hat (p.adj_snd hnil) htailcover k hdeg hHfin hlow
  let q := (p.tail.take j).map (Copy.induce G W).toHom
  have hqpath : q.IsPath := hq.map Subtype.val_injective
  have haqG : a.val ∉ q.support := by
    intro ha
    rw [Walk.support_map] at ha
    obtain ⟨u, hu, hua⟩ := List.mem_map.mp ha
    exact haq (Subtype.val_injective hua ▸ hu)
  have hdis : Disjoint {z | z ∈ c.support} {z | z = a.val ∨ z ∈ q.support} := by
    refine Set.disjoint_left.mpr ?_
    intro z hzc hz
    rcases hz with rfl | hz
    · exact a.property hzc
    · rw [Walk.support_map] at hz
      obtain ⟨u, hu, huz⟩ := List.mem_map.mp hz
      have huz' : u.val = z := huz
      have hzc' : z ∈ c.support := hzc
      apply u.property
      simpa only [huz'] using hzc'
  have heG : ∀ s ∈ pathNeighborPositions q a.val, Even s := by
    simpa only [q, pathNeighborPositions_induce_map] using he
  have hsizeG : 2 * k + 1 ≤ (pathNeighborPositions q a.val).card := by
    simpa only [q, pathNeighborPositions_induce_map] using hsize
  have hcontra := exterior_bipartite_fan_force_odd_lengths hG hdel c hc hodd
    q hqpath haqG hdis (p.adj_snd hnil) hlast heG hk hsizeG hfin
  omega

/-! ## Local counting at endpoints

Actual exterior neighborhoods and the local endpoint contact count.
-/

variable {V : Type*} {G : SimpleGraph V} {x a b r : V}

theorem covered_exterior_neighbor_positions_card (c : G.Walk x x)
    (p : G.Walk a b) (hp : p.IsPath)
    (havoid : ∀ z ∈ p.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj r u → u ∉ c.support → u ∈ p.support) :
    (pathNeighborPositions p r).card =
      (G.neighborSet r \ {z | z ∈ c.support}).ncard := by
  have hBij : Set.BijOn p.getVert (pathNeighborPositions p r : Set ℕ)
      (G.neighborSet r \ {z | z ∈ c.support}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact ⟨((mem_pathNeighborPositions p r i).mp hi).2,
        havoid _ (p.getVert_mem_support i)⟩
    · intro i hi j hj heq
      exact hp.getVert_injOn ((mem_pathNeighborPositions p r i).mp hi).1
        ((mem_pathNeighborPositions p r j).mp hj).1 heq
    · intro u hu
      obtain ⟨i, hiu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hcover u hu.1 hu.2)
      refine ⟨i, (mem_pathNeighborPositions p r i).mpr ⟨hi, ?_⟩, hiu⟩
      have hadj : G.Adj r u := hu.1
      simpa only [hiu] using hadj
  simpa using hBij.ncard_eq

noncomputable def endpointExteriorDiagonals (S : G.Walk a b) : ℕ :=
  (pathNeighborPositions S.tail a).card - 1

theorem exterior_endpoint_tail_data (c : G.Walk x x)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support) :
    a ∉ S.tail.support ∧
      (∀ z ∈ S.tail.support, z ∉ c.support) ∧
      (∀ u, G.Adj a u → u ∉ c.support → u ∈ S.tail.support) ∧
      (pathNeighborPositions S.tail a).Nonempty ∧
      (G.neighborSet a \ {z | z ∈ c.support}).ncard = endpointExteriorDiagonals S + 1 := by
  have hnil : ¬S.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
  have hat : a ∉ S.tail.support := by
    rw [S.support_tail_of_not_nil hnil]
    exact path_start_notMem_tail S hS
  have htailavoid : ∀ z ∈ S.tail.support, z ∉ c.support := by
    intro z hz
    apply havoid z
    rw [← Walk.cons_support_tail hnil]
    exact List.mem_cons_of_mem _ hz
  have htailcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.tail.support := by
    intro u hu huC
    have hup := hcover u hu huC
    rw [← Walk.cons_support_tail hnil] at hup
    exact (List.mem_cons.mp hup).resolve_left hu.ne.symm
  have hne : (pathNeighborPositions S.tail a).Nonempty := by
    refine ⟨0, (mem_pathNeighborPositions S.tail a 0).mpr ⟨by omega, ?_⟩⟩
    simpa only [Walk.getVert_zero] using S.adj_snd hnil
  have hcard := covered_exterior_neighbor_positions_card c S.tail hS.tail htailavoid htailcover
  refine ⟨hat, htailavoid, htailcover, hne, ?_⟩
  rw [← hcard]
  have hpos := Finset.card_pos.mpr hne
  dsimp [endpointExteriorDiagonals]
  omega

theorem exterior_endpoint_degree_split [Finite V] (c : G.Walk x x)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support) :
    (G.neighborSet a).ncard = (cycleContactVertices c a).ncard +
      endpointExteriorDiagonals S + 1 := by
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (G.neighborSet a) {z | z ∈ c.support}
  have htail := exterior_endpoint_tail_data c S hS hs havoid hcover
  have hcvc : cycleContactVertices c a = G.neighborSet a ∩ {z | z ∈ c.support} := by
    exact cycleContactVertices_eq c a
  rw [← hcvc] at hsplit
  rw [htail.2.2.2.2] at hsplit
  omega

/-- Rotating to a B-contact gives the actual local count. The nonempty
deleted index family explicitly excludes the singleton-contact case. -/
theorem exterior_endpoint_rotated_local_count (c : G.Walk x x)
    (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support)
    (hBx : G.Adj b x) (hfin : G.oddCycleLengths.Finite)
    (hDne : ((cycleContactPositions c a).erase 0).Nonempty) :
    endpointExteriorDiagonals S +
      (((cycleContactPositions c a).erase 0).card + 1) / 2 ≤ G.oddCycleLengths.ncard := by
  have htail := exterior_endpoint_tail_data c S hS hs havoid hcover
  refine exterior_local_length_count c hc hodd hmax S.tail hS.tail htail.1
    (havoid a S.start_mem_support) htail.2.1 hBx hfin
    ((cycleContactPositions c a).erase 0) ?_ hDne (endpointExteriorDiagonals S) ?_
  · intro i hi
    have hie := Finset.mem_erase.mp hi
    have hip := (mem_cycleContactPositions c a i).mp hie.2
    exact ⟨by omega, hip⟩
  · have hpos := Finset.card_pos.mpr htail.2.2.2.1
    dsimp [endpointExteriorDiagonals]
    omega

/-- The graph-theoretic degree and local cycle constructions leave only
zero exterior diagonals, or one with exactly 2k−1 contacts. If the chosen
B-contact is absent at A, the sole possibility is zero and exactly 2k contacts. -/
theorem exterior_endpoint_rotated_contact_cases [Finite V]
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support)
    (hBx : G.Adj b x) (hfin : G.oddCycleLengths.Finite)
    (hDne : ((cycleContactPositions c a).erase 0).Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (hcard : G.oddCycleLengths.ncard ≤ k)
    (hdegree : 2 * k + 1 ≤ (G.neighborSet a).ncard) :
    ((endpointExteriorDiagonals S = 0 ∧ 2 * k ≤ (cycleContactVertices c a).ncard) ∨
      (endpointExteriorDiagonals S = 1 ∧
        (cycleContactVertices c a).ncard = 2 * k - 1)) ∧
      (¬G.Adj a x → endpointExteriorDiagonals S = 0 ∧
        (cycleContactVertices c a).ncard = 2 * k) := by
  classical
  let P := cycleContactPositions c a
  let D := P.erase 0
  let q := endpointExteriorDiagonals S
  have hlocal := exterior_endpoint_rotated_local_count c hc hodd hmax S hS hs
    havoid hcover hBx hfin hDne
  change q + (D.card + 1) / 2 ≤ G.oddCycleLengths.ncard at hlocal
  have hsplit := exterior_endpoint_degree_split c S hS hs havoid hcover
  change (G.neighborSet a).ncard = (cycleContactVertices c a).ncard + q + 1 at hsplit
  have hPcard := cycleContactPositions_card c hc a
  change P.card = (cycleContactVertices c a).ncard at hPcard
  have hDcard : P.card ≤ D.card + 1 := by
    by_cases h0 : 0 ∈ P
    · have he : D.card + 1 = P.card := Finset.card_erase_add_one h0
      omega
    · change P.card ≤ (P.erase 0).card + 1
      rw [Finset.erase_eq_of_notMem h0]
      omega
  have hdegree' : 2 * k ≤ P.card + q := by omega
  have hfan : q + P.card / 2 ≤ k := by
    change q + (D.card + 1) / 2 ≤ G.oddCycleLengths.ncard at hlocal
    omega
  have hcases := endpoint_degree_contact_cases hk hdegree' hfan
  constructor
  · rcases hcases with hzero | hone
    · exact Or.inl ⟨hzero.1, by omega⟩
    · exact Or.inr ⟨hone.1, by omega⟩
  · intro hnot
    have h0 : 0 ∉ P := by
      intro h
      exact hnot ((zero_mem_cycleContactPositions c hc a).mp h)
    have hDP : D = P := Finset.erase_eq_of_notMem h0
    rw [hDP] at hlocal
    change q + (P.card + 1) / 2 ≤ G.oddCycleLengths.ncard at hlocal
    rcases hcases with hzero | hone
    · exact ⟨hzero.1, by omega⟩
    · exact (hone.2.2 (by omega)).elim

/-! ## One-contact exterior configurations

Keeping a single cycle contact in the exterior still excludes the longest
odd-cycle length. This is the exact count reduction needed for one-contact fans.
-/

variable {V : Type*} {G : SimpleGraph V}

/-- An odd cycle using only exterior vertices and one allowed contact meets
the longest cycle in at most that contact, so has a different odd length. -/
theorem one_contact_exterior_oddCycleLengths_subset (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length) (x : V) :
    (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths ⊆
      G.oddCycleLengths \ {c.length} := by
  intro n hn
  let f := Copy.induce G {z | z ∉ c.support ∨ z = x}
  have hnG := f.oddCycleLengths_subset hn
  refine ⟨hnG, ?_⟩
  intro hne
  have hnc : n = c.length := Set.mem_singleton_iff.mp hne
  obtain ⟨b, d, hd, hlen, hnodd⟩ := mem_oddCycleLengths_elim hn
  let q := d.map f.toHom
  have hq : q.IsCycle := hd.map f.injective
  have hqlen : q.length = n := (d.length_map f.toHom).trans hlen
  have hqodd : Odd q.length := by simpa only [hqlen] using hnodd
  have hmeet : ∀ z, z ∈ c.support → z ∈ q.support → z = x := by
    intro z hzc hzq
    change z ∈ (d.map f.toHom).support at hzq
    rw [Walk.support_map] at hzq
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hzq
    change u.val = z at heq
    rcases u.property with huC | hux
    · exact (huC (heq.symm ▸ hzc)).elim
    · exact heq.symm.trans hux
  have hinter : Set.Subsingleton {z | z ∈ c.support ∧ z ∈ q.support} := by
    intro z hz w hw
    exact (hmeet z hz.1 hz.2).trans (hmeet w hw.1 hw.2).symm
  have hlt := longest_odd_cycle_subsingleton_intersection_shorter
    hG hdel c hc hodd hmax q hq hqodd hinter
  omega

/-- Even after retaining one contact, the odd-length count drops by at
least one. The vertex type may be infinite. -/
theorem one_contact_exterior_oddCycleLengths_ncard_add_one_le (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length) (x : V)
    (hfin : G.oddCycleLengths.Finite) :
    (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths.ncard + 1 ≤
      G.oddCycleLengths.ncard := by
  have hsub := one_contact_exterior_oddCycleLengths_subset hG hdel c hc hodd hmax x
  have houtfin : (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths.Finite :=
    hfin.subset (fun n hn => (hsub hn).1)
  have hcnot : c.length ∉
      (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths := by
    intro h
    exact (hsub h).2 (by simp)
  have hcmem : c.length ∈ G.oddCycleLengths :=
    mem_oddCycleLengths_intro hc rfl hodd
  have hins : insert c.length
      (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths ⊆
      G.oddCycleLengths := Set.insert_subset hcmem (fun n hn => (hsub hn).1)
  have hcard := Set.ncard_le_ncard hins hfin
  rwa [Set.ncard_insert_of_notMem hcnot houtfin] at hcard

/-- Any ambient bound `k` strictly exceeds the odd-length count in the
exterior with one retained contact. -/
theorem one_contact_exterior_oddCycleLengths_ncard_lt (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length) (x : V)
    (hfin : G.oddCycleLengths.Finite) {k : ℕ} (hcard : G.oddCycleLengths.ncard ≤ k) :
    (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths.ncard < k := by
  have h := one_contact_exterior_oddCycleLengths_ncard_add_one_le
    hG hdel c hc hodd hmax x hfin
  omega

/-! ## Singleton-contact fans

The singleton cycle-contact branch for a covered exterior path endpoint.
-/

variable {V : Type*} {G : SimpleGraph V}

set_option backward.isDefEq.respectTransparency.types false in
/-- A covered exterior path endpoint of degree at least 2k+1 cannot have
exactly one contact with a longest odd cycle when its other endpoint also
touches that contact. All fan and cycle witnesses are actual simple walks. -/
theorem singleton_contact_path_impossible_of_exterior_count [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x A B : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hAx : G.Adj A x) (hBx : G.Adj B x)
    (hcontact : ∀ z ∈ c.support, G.Adj A z → z = x)
    (hcover : ∀ z, G.Adj A z → z ∉ c.support → z ∈ S.support)
    {k : ℕ} (hk : 1 ≤ k) (hdegree : 2 * k + 1 ≤ (G.neighborSet A).ncard)
    (hfin : G.oddCycleLengths.Finite) (hcount : G.oddCycleLengths.ncard ≤ k)
    (hcountH : (G.induce {z | z ∉ c.support ∨ z = x}).oddCycleLengths.ncard < k) : False := by
  classical
  cases S with
  | nil => simp only [Walk.length_nil] at hs; omega
  | @cons _ y _ hAy T =>
    have hT : T.IsPath := (Walk.cons_isPath_iff hAy T).mp hS |>.1
    have hAT : A ∉ T.support := (Walk.cons_isPath_iff hAy T).mp hS |>.2
    have hAout : A ∉ c.support := havoid A (by simp)
    have hTout : ∀ z ∈ T.support, z ∉ c.support := by
      intro z hz
      exact havoid z (List.mem_cons_of_mem _ hz)
    have hxT : x ∉ T.support := fun hx => hTout x hx c.start_mem_support
    let p := T.concat hBx
    have hp : p.IsPath := hT.concat hxT hBx
    have hr : A ∉ p.support := by
      simp only [p, Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hAT h
      · exact hAout (h.symm ▸ c.start_mem_support)
    let W : Set V := {z | z ∉ c.support ∨ z = x}
    have hpW : ∀ z ∈ p.support, z ∈ W := by
      intro z hz
      rcases (show z ∈ T.support ∨ z = x by simpa only [p, Walk.support_concat,
        List.mem_append, List.mem_singleton] using hz) with hzT | hzx
      · exact Or.inl (hTout z hzT)
      · exact Or.inr hzx
    let r : W := ⟨A, Or.inl hAout⟩
    let q := p.induce W hpW
    let f : G.induce W →g G := ⟨Subtype.val, fun h => h⟩
    have hm : q.map f = p := Walk.map_induce p hpW
    have hq : q.IsPath := Walk.IsPath.of_map (by rw [hm]; exact hp)
    have hqr : r ∉ q.support := by
      intro h
      apply hr
      rw [← hm, Walk.support_map]
      exact List.mem_map.mpr ⟨r, h, rfl⟩
    have hq0 : (G.induce W).Adj r (q.getVert 0) := by
      change G.Adj A (q.getVert 0).val
      simpa only [Walk.getVert_zero, q, p] using hAy
    have hfullW : ∀ z, G.Adj A z → z ∈ W := by
      intro z hz
      by_cases hzc : z ∈ c.support
      · exact Or.inr (hcontact z hzc hz)
      · exact Or.inl hzc
    have hqcover : ∀ z : W, (G.induce W).Adj r z → z ∈ q.support := by
      intro z hz
      have hzG : G.Adj A z.val := hz
      have hzp : z.val ∈ p.support := by
        by_cases hzc : z.val ∈ c.support
        · have hzx := hcontact z.val hzc hz
          simpa only [hzx] using p.end_mem_support
        · have hzS := hcover z.val hz hzc
          have hzA : z.val ≠ A := hzG.ne.symm
          have hzT : z.val ∈ T.support := by
            simpa only [Walk.support_cons, List.mem_cons, or_iff_right hzA] using hzS
          simp only [p, Walk.support_concat, List.mem_append]
          exact Or.inl hzT
      simpa only [q, Walk.support_induce] using (List.mem_attachWith hpW z).mpr hzp
    have hdegH : 2 * k + 1 ≤ ((G.induce W).neighborSet r).ncard := by
      rw [induce_neighbor_ncard_eq_of_all_neighbors r hfullW]
      exact hdegree
    have hfinH : (G.induce W).oddCycleLengths.Finite :=
      hfin.subset (Copy.induce G W).oddCycleLengths_subset
    obtain ⟨j, hj, hQ, hrQ, hlast, hQcover, he, hsize⟩ :=
      low_odd_count_even_fan q hq hqr (by simpa only [Walk.getVert_zero] using hq0)
        hqcover k hdegH hfinH hcountH
    let Q := (q.take j).map f
    have hQG : Q.IsPath := hQ.map Subtype.val_injective
    have hrG : A ∉ Q.support := by
      intro h
      rw [Walk.support_map] at h
      obtain ⟨z, hz, hzA⟩ := List.mem_map.mp h
      have hzr : z = r := Subtype.ext hzA
      exact hrQ (hzr ▸ hz)
    have hQW : ∀ z ∈ Q.support, z ∈ W := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hz
      exact hwz ▸ w.property
    have hmeet : ∀ z, z ∈ c.support → (z = A ∨ z ∈ Q.support) → z = x := by
      intro z hzC hz
      rcases hz with rfl | hz
      · exact (hAout hzC).elim
      · exact (hQW z hz).resolve_left (not_not.mpr hzC)
    have hxQ : x ∈ Q.support := by
      let xx : W := ⟨x, Or.inr rfl⟩
      have hxx : xx ∈ (q.take j).support := hQcover xx hAx
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨xx, hxx, rfl⟩
    have hpair : ∃ u, ((u = A ∨ u ∈ Q.support) ∧ u ≠ x) ∧
        ∃ v, ((v = A ∨ v ∈ Q.support) ∧ v ≠ x) ∧ u ≠ v := by
      refine ⟨A, ⟨Or.inl rfl, ?_⟩, y, ⟨Or.inr Q.start_mem_support, ?_⟩, hAy.ne⟩
      · intro h
        exact hAout (h.symm ▸ c.start_mem_support)
      · intro h
        exact hTout y T.start_mem_support (h.symm ▸ c.start_mem_support)
    have hposEq : pathNeighborPositions Q A = pathNeighborPositions (q.take j) r :=
      pathNeighborPositions_induce_map (q.take j) r
    have heG : ∀ s ∈ pathNeighborPositions Q A, Even s := by
      rwa [hposEq]
    have hsizeG : 2 * k + 1 ≤ (pathNeighborPositions Q A).card := by rwa [hposEq]
    have hbound := one_contact_bipartite_fan_force_odd_lengths hG hdel c hc hodd
      Q hQG hrG (Or.inr hxQ) hmeet hpair hAy hlast heG hk hsizeG hfin
    omega

end

/-! ### Upstream module `Layer858.lean` -/

/-! ## Saturated contacts -/

/-! The saturated endpoint-contact configuration is excluded using actual
supported exterior paths and actual arc-plus-path simple cycles. -/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x A B : V}

theorem saturated_extra_endpoint_edge (S : G.Walk A B) (hs : 1 ≤ S.length)
    (hcard : (pathNeighborPositions S.tail A).card = 2) :
    ∃ i, 2 ≤ i ∧ i ≤ S.length ∧ G.Adj A (S.getVert i) := by
  have hnil : ¬S.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
  have h0 : 0 ∈ pathNeighborPositions S.tail A := by
    rw [mem_pathNeighborPositions]
    exact ⟨Nat.zero_le _, by simpa only [Walk.getVert_zero] using S.adj_snd hnil⟩
  have herase := Finset.card_erase_add_one h0
  have hne : ((pathNeighborPositions S.tail A).erase 0).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hne
  obtain ⟨ht0, htmem⟩ := Finset.mem_erase.mp ht
  obtain ⟨htL, hAt⟩ := (mem_pathNeighborPositions S.tail A t).mp htmem
  rw [Walk.length_tail] at htL
  refine ⟨t + 1, by omega, by omega, ?_⟩
  simpa only [Walk.getVert_tail] using hAt

theorem saturated_two_same_parity_offsets {s r : ℕ}
    (hs : 0 < s) (hr : 0 < r) (hsr : s ≠ r) :
    ∃ t ∈ ({2, s + 2, r + 2} : Finset ℕ),
      ∃ u ∈ ({2, s + 2, r + 2} : Finset ℕ), t ≠ u ∧ t % 2 = u % 2 := by
  by_cases hs0 : s % 2 = 0
  · exact ⟨2, by simp, s + 2, by simp, by omega, by omega⟩
  · by_cases hr0 : r % 2 = 0
    · exact ⟨2, by simp, r + 2, by simp, by omega, by omega⟩
    · exact ⟨s + 2, by simp, r + 2, by simp, by omega, by omega⟩

theorem saturated_realize_within (c : G.Walk x x) (S : G.Walk A B)
    (havoid : ∀ z ∈ S.support, z ∉ c.support) (R : Finset ℕ)
    (hpositive : ∀ r ∈ R, 1 ≤ r)
    (hw : (R : Set ℕ) ⊆ pathLengthsWithin G {z | z ∈ S.support} A B) :
    ∀ r ∈ R, ∃ q : G.Walk A B, q.IsPath ∧ q.length = r ∧
      1 ≤ q.length ∧ ∀ z ∈ q.support, z ∉ c.support := by
  intro r hr
  obtain ⟨q, hq, hlen, hsub⟩ := mem_pathLengthsWithin_iff.mp (hw hr)
  exact ⟨q, hq, hlen, by rw [hlen]; exact hpositive r hr,
    fun z hz ↦ havoid z (hsub z hz)⟩

theorem saturated_distance_cycle_memberships (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (X : Finset (ZMod c.length))
    (hcontacts : ∀ a ∈ X, G.Adj A (c.getVert a.val) ∧ G.Adj B (c.getVert a.val))
    (R : Finset ℕ)
    (hrealize : ∀ r ∈ R, ∃ q : G.Walk A B, q.IsPath ∧ q.length = r ∧
      1 ≤ q.length ∧ ∀ z ∈ q.support, z ∉ c.support)
    (hfin : G.oddCycleLengths.Finite) :
    ∀ d ∈ contactAllDistances X, ∀ t ∈ pathLengthOffsets R,
      Odd (d + t) → d + t ∈ hfin.toFinset := by
  have horacle := contact_cycle_oracles c hc hodd S hS hs havoid X hcontacts R hrealize
  intro d hd t ht hdt
  obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨b, hb, hdb⟩ := Finset.mem_image.mp hda
  apply hfin.mem_toFinset.mpr
  have hcycle := horacle a ha b (Finset.mem_erase.mp hb).2
    (Finset.mem_erase.mp hb).1.symm t ht (by simpa only [hdb] using hdt)
  simpa only [hdb] using hcycle

/-- The invariant contacts supply a third contact beyond a minimum odd
arc; its four contact edges realize the extra cycle of length d+4. -/
theorem saturated_minimum_four_contact (c : G.Walk x x) (hc : c.IsCycle)
    [NeZero c.length] (hodd : Odd c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (X : Finset (ZMod c.length))
    (hcontacts : ∀ a ∈ X, G.Adj A (c.getVert a.val) ∧ G.Adj B (c.getVert a.val))
    {d : ℕ} (hd : d ∈ contactAllDistances X) (hdodd : Odd d)
    (hminimum : ∀ e ∈ contactAllDistances X, d ≤ e)
    (hinvariant : ∀ a ∈ X, contactAnchorDistances X a = contactAllDistances X) :
    d + 4 ∈ G.oddCycleLengths := by
  have hAout : A ∉ c.support := havoid A S.start_mem_support
  have hBout : B ∉ c.support := havoid B S.end_mem_support
  have hAB : A ≠ B := by
    intro heq
    have hidx := hS.getVert_injOn (Nat.zero_le _)
      (by change S.length ≤ S.length; rfl)
      (S.getVert_zero.trans (heq.trans S.getVert_length.symm))
    omega
  obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨t, ht, hta, hdt⟩ := contact_odd_arc_has_outside_contact X hodd hd hdodd
    hminimum hinvariant ha hda hdodd
  obtain ⟨b, hb, hdb⟩ := Finset.mem_image.mp hda
  have hcycle := four_contact_cyclic_odd_length c hc hAout hBout hAB a b t
    (by simpa only [hdb] using hdodd) (by simpa only [hdb] using hdt)
    (hcontacts a ha).1 (hcontacts b (Finset.mem_erase.mp hb).2).2
    (hcontacts t ht).1 (hcontacts t ht).2
  simpa only [hdb] using hcycle

theorem saturated_common_cyclic_positions_card (c : G.Walk x x) (hc : c.IsCycle)
    (heq : cycleContactVertices c A = cycleContactVertices c B)
    {k : ℕ} (hsize : (cycleContactVertices c A).ncard = 2 * k - 1) :
    (exteriorCommonCyclicPositions c A B).card = 2 * k - 1 := by
  have hcommon : exteriorCommonVertices c A B = cycleContactVertices c A := by
    ext z
    constructor
    · rintro ⟨hz, ha, hb⟩
      exact ⟨ha, hz⟩
    · rintro ⟨ha, hz⟩
      have hb : G.Adj B z :=
        (heq ▸ (show z ∈ cycleContactVertices c A from ⟨ha, hz⟩)).1
      exact ⟨hz, ha, hb⟩
  rw [exteriorCommonCyclicPositions_card c hc, hcommon, hsize]

/-- The full saturated endpoint data are impossible. One endpoint's extra
edge already supplies a second actual exterior path length; the remaining
contact and longest-cycle hypotheses force too many odd cycle lengths. -/
theorem saturated_exterior_path_impossible [Finite V]
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (_hcoverA : ∀ u, G.Adj A u → u ∉ c.support → u ∈ S.support)
    (_hcoverB : ∀ u, G.Adj B u → u ∉ c.support → u ∈ S.support)
    (k : ℕ) (hk : 2 ≤ k) (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (heq : cycleContactVertices c A = cycleContactVertices c B)
    (hcontactsCard : (cycleContactVertices c A).ncard = 2 * k - 1)
    (hdiagA : endpointExteriorDiagonals S = 1)
    (_hdiagB : endpointExteriorDiagonals S.reverse = 1) : False := by
  classical
  have hcL := hc.three_le_length
  let : NeZero c.length := ⟨by omega⟩
  have htailcard : (pathNeighborPositions S.tail A).card = 2 := by
    rw [show endpointExteriorDiagonals S = (pathNeighborPositions S.tail A).card - 1 from rfl] at hdiagA
    omega
  obtain ⟨i, hi2, hiL, hai⟩ := saturated_extra_endpoint_edge S hs htailcard
  let r := S.length - i + 1
  have hrpos : 0 < r := by omega
  have hrs : r < S.length := by omega
  have hsr : S.length ≠ r := by omega
  let R : Finset ℕ := {S.length, r}
  have hRcard : R.card = 2 := by
    exact Finset.card_pair hsr
  have hRpositive : ∀ h ∈ R, 1 ≤ h := by
    intro h hh
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> omega
  have hRwithin : (R : Set ℕ) ⊆ pathLengthsWithin G {z | z ∈ S.support} A B := by
    intro h hh
    simp only [R, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact mem_pathLengthsWithin hS rfl (fun _ hz ↦ hz)
    · exact endpoint_chord_suffix_mem S hS (by omega) hiL hai
  have hrealize := saturated_realize_within c S havoid R hRpositive hRwithin
  let X := exteriorCommonCyclicPositions c A B
  let D := contactAllDistances X
  let O := hfin.toFinset
  have hOcard : O.card ≤ k := by
    rw [Set.ncard_eq_toFinset_card G.oddCycleLengths hfin] at hcard
    exact hcard
  have hXsize : X.card = 2 * k - 1 :=
    saturated_common_cyclic_positions_card c hc heq hcontactsCard
  have hcontacts : ∀ a ∈ X, G.Adj A (c.getVert a.val) ∧ G.Adj B (c.getVert a.val) := by
    intro a ha
    exact (mem_exteriorCommonCyclicPositions c A B a).mp ha
  have hcycles : ∀ e ∈ D, ∀ t ∈ pathLengthOffsets R,
      Odd (e + t) → e + t ∈ O :=
    saturated_distance_cycle_memberships c hc hodd S hS hs havoid X hcontacts R hrealize hfin
  have hT : pathLengthOffsets R = {2, S.length + 2, r + 2} := by
    ext t
    simp [show pathLengthOffsets R = insert 2 (R.image (fun h => h + 2)) from rfl, R]
  obtain ⟨t, ht, u, hu, htu, hparity⟩ :=
    saturated_two_same_parity_offsets (by omega : 0 < S.length) hrpos hsr
  have htT : t ∈ pathLengthOffsets R := by rw [hT]; exact ht
  have huT : u ∈ pathLengthOffsets R := by rw [hT]; exact hu
  have hinvariance := contact_distance_invariance X O hodd hk hXsize htu hparity hOcard (by
    intro e he q hq heqodd
    rcases Finset.mem_insert.mp hq with hqt | hq
    · rw [hqt] at heqodd ⊢
      exact hcycles e he t htT heqodd
    · have hqu : q = u := Finset.mem_singleton.mp hq
      subst q
      exact hcycles e he u huT heqodd)
  have hOddCard : (D.filter Odd).card = k - 1 := hinvariance.2.1
  have hEvenCard : (D.filter Even).card = k - 1 := hinvariance.2.2
  have hDodd : (D.filter Odd).Nonempty := Finset.card_pos.mp (by rw [hOddCard]; omega)
  obtain ⟨e, he⟩ := hDodd
  have hD : D.Nonempty := ⟨e, (Finset.mem_filter.mp he).1⟩
  obtain ⟨d, hd, hminimum, hdpos, _, hdodd, _, hevenlower⟩ :=
    contact_gap_structure X hodd hD hinvariance.1
  have hfour : d + 4 ∈ O := hfin.mem_toFinset.mpr
    (saturated_minimum_four_contact c hc hodd S hS hs havoid X hcontacts
      hd hdodd hminimum hinvariance.1)
  have hreflect : ∀ e ∈ D, c.length - e ∈ D :=
    fun e he ↦ contact_structure_reflect X he
  have hdiff : ∀ e ∈ D, ∀ f ∈ D, e < f → f - e ∈ D :=
    fun e he f hf hef ↦ contact_structure_diff X hinvariance.1 he hf hef
  have hcap : ∀ o ∈ O, o ≤ c.length :=
    fun o ho ↦ hmax o (hfin.mem_toFinset.mp ho)
  have hmany := contact_two_paths_lengths_card D R O hcL hodd hk hd hdpos hdodd
    hOddCard hEvenCard hevenlower hreflect hdiff hRpositive (by omega : 2 ≤ R.card)
    hfour hcap (fun e he t ht => hcycles e he t ht)
  omega

/-! ## Singleton contacts

A completed singleton-contact branch for a longest odd cycle.
-/

variable {V : Type*} {G : SimpleGraph V}

/-- An exterior covered path cannot have one endpoint's only cycle contact
also adjacent to its other endpoint in the minimum-degree obstruction. -/
theorem singleton_contact_path_impossible [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {x A B : V} (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hAx : G.Adj A x) (hBx : G.Adj B x)
    (hcontact : ∀ z ∈ c.support, G.Adj A z → z = x)
    (hcover : ∀ z, G.Adj A z → z ∉ c.support → z ∈ S.support)
    {k : ℕ} (hk : 1 ≤ k) (hdegree : 2 * k + 1 ≤ (G.neighborSet A).ncard)
    (hfin : G.oddCycleLengths.Finite) (hcount : G.oddCycleLengths.ncard ≤ k) : False := by
  exact singleton_contact_path_impossible_of_exterior_count hG hdel c hc hodd
    S hS hs havoid hAx hBx hcontact hcover hk hdegree hfin hcount
    (one_contact_exterior_oddCycleLengths_ncard_lt hG hdel c hc hodd hmax x hfin hcount)

/-- The same branch allows the unique contact to be any vertex of the
longest cycle; rotation changes neither its support nor its length. -/
theorem singleton_contact_path_impossible_at [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    {z x A B : V} (c : G.Walk z z) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length) (hxC : x ∈ c.support)
    (S : G.Walk A B) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ u ∈ S.support, u ∉ c.support)
    (hAx : G.Adj A x) (hBx : G.Adj B x)
    (hcontact : ∀ u ∈ c.support, G.Adj A u → u = x)
    (hcover : ∀ u, G.Adj A u → u ∉ c.support → u ∈ S.support)
    {k : ℕ} (hk : 1 ≤ k) (hdegree : 2 * k + 1 ≤ (G.neighborSet A).ncard)
    (hfin : G.oddCycleLengths.Finite) (hcount : G.oddCycleLengths.ncard ≤ k) : False := by
  classical
  let d := c.rotate x hxC
  have hd : d.IsCycle := hc.rotate hxC
  have hdodd : Odd d.length := by simpa only [d, Walk.length_rotate] using hodd
  have hdmax : ∀ n ∈ G.oddCycleLengths, n ≤ d.length := by
    simpa only [d, Walk.length_rotate] using hmax
  apply singleton_contact_path_impossible hG hdel d hd hdodd hdmax S hS hs
    _ hAx hBx _ _ hk hdegree hfin hcount
  · intro u hu hud
    exact havoid u hu ((Walk.mem_support_rotate_iff c x hxC).mp hud)
  · intro u hud hau
    exact hcontact u ((Walk.mem_support_rotate_iff c x hxC).mp hud) hau
  · intro u hau hud
    exact hcover u hau (fun huc => hud ((Walk.mem_support_rotate_iff c x hxC).mpr huc))

end

/-! ### Upstream module `Layer958.lean` -/

/-! ## Contact configurations in the case analysis -/

/-! The local endpoint argument reduces a positive longest exterior path
to the saturated two-diagonal, common-contact configuration. -/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x a b : V}

theorem cycleContactVertices_rotate [DecidableEq V] (c : G.Walk x x)
    (y : V) (hy : y ∈ c.support) (v : V) :
    cycleContactVertices (c.rotate y hy) v = cycleContactVertices c v := by
  ext z
  simp only [cycleContactVertices, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Walk.mem_support_rotate_iff]

theorem commonContacts_eq_left_of_equal_contacts (c : G.Walk x x)
    (heq : cycleContactVertices c a = cycleContactVertices c b) :
    exteriorCommonVertices c a b = cycleContactVertices c a := by
  ext z
  constructor
  · rintro ⟨hz, ha, hb⟩
    exact ⟨ha, hz⟩
  · rintro ⟨ha, hz⟩
    have hb : G.Adj b z := (heq ▸ (show z ∈ cycleContactVertices c a from ⟨ha, hz⟩)).1
    exact ⟨hz, ha, hb⟩

theorem selfContacts_eq_contacts (c : G.Walk x x) (v : V) :
    exteriorCommonVertices c v v = cycleContactVertices c v := by
  ext z
  simp only [exteriorCommonVertices, cycleContactVertices, Set.mem_inter_iff,
    Set.mem_ofPred_eq, and_self]
  tauto

/-- The endpoint contact sets coincide: orienting by the smaller contact
cardinality leaves a B-only contact whenever they differ, and that case is
excluded by the actual local count and the different-contact graph lemma. -/
theorem exterior_endpoint_contacts_equal [Finite V]
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcover : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support)
    (hA : (cycleContactVertices c a).Nonempty)
    (horder : (cycleContactVertices c a).ncard ≤ (cycleContactVertices c b).ncard)
    (k : ℕ) (hk : 1 ≤ k) (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (hdegree : 2 * k + 1 ≤ (G.neighborSet a).ncard) :
    cycleContactVertices c a = cycleContactVertices c b := by
  classical
  by_contra hne
  have hnot : ¬cycleContactVertices c b ⊆ cycleContactVertices c a := by
    intro hsub
    exact hne (Set.eq_of_subset_of_ncard_le hsub horder).symm
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hnot
  have hyC : y ∈ c.support := hyB.2
  have hby : G.Adj b y := hyB.1
  have hay : ¬G.Adj a y := fun h => hyA ⟨h, hyC⟩
  let d := c.rotate y hyC
  have hd : d.IsCycle := hc.rotate hyC
  have hdodd : Odd d.length := by simpa only [d, Walk.length_rotate] using hodd
  have hdmax : ∀ n ∈ G.oddCycleLengths, n ≤ d.length := by
    simpa only [d, Walk.length_rotate] using hmax
  have hdavoid : ∀ z ∈ S.support, z ∉ d.support := by
    intro z hz hzd
    exact havoid z hz ((Walk.mem_support_rotate_iff c y hyC).mp hzd)
  have hdcover : ∀ u, G.Adj a u → u ∉ d.support → u ∈ S.support := by
    intro u hu huD
    exact hcover u hu (fun huC => huD ((Walk.mem_support_rotate_iff c y hyC).mpr huC))
  have hdA : (cycleContactVertices d a).Nonempty := by
    simpa only [d, cycleContactVertices_rotate] using hA
  have h0 : 0 ∉ cycleContactPositions d a := by
    intro h
    exact hay ((zero_mem_cycleContactPositions d hd a).mp h)
  have hDne : ((cycleContactPositions d a).erase 0).Nonempty := by
    rw [Finset.erase_eq_of_notMem h0]
    apply Finset.card_pos.mp
    rw [cycleContactPositions_card d hd a]
    exact hdA.ncard_pos
  have hcases := exterior_endpoint_rotated_contact_cases d hd hdodd hdmax S hS hs
    hdavoid hdcover hby hfin hDne k hk hcard hdegree
  have hcountA := (hcases.2 hay).2
  have hcountA' : (cycleContactVertices c a).ncard = 2 * k := by
    simpa only [d, cycleContactVertices_rotate] using hcountA
  have hmany := exterior_different_contacts_many_odd_lengths c hc hodd S hS hs havoid
    k hk (by rw [selfContacts_eq_contacts, hcountA'])
    (by rw [selfContacts_eq_contacts]; omega) ⟨y, hyC, hby, hay⟩ hmax hfin
  omega

/-- Every positive covered exterior path is forced into the sole remaining
configuration: exactly 2k−1 common contacts, one extra exterior edge at
each endpoint, and k≥2. The case of one common contact is excluded by an
actual one-contact fan, rather than applying an empty counting family. -/
theorem exterior_path_endpoint_reduction [Finite V]
    (hG : G.Connected) (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    (c : G.Walk x x) (hc : c.IsCycle) (hodd : Odd c.length)
    (hmax : ∀ n ∈ G.oddCycleLengths, n ≤ c.length)
    (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
    (havoid : ∀ z ∈ S.support, z ∉ c.support)
    (hcoverA : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support)
    (hcoverB : ∀ u, G.Adj b u → u ∉ c.support → u ∈ S.support)
    (hA : (cycleContactVertices c a).Nonempty)
    (horder : (cycleContactVertices c a).ncard ≤ (cycleContactVertices c b).ncard)
    (k : ℕ) (hk : 1 ≤ k) (hfin : G.oddCycleLengths.Finite)
    (hcard : G.oddCycleLengths.ncard ≤ k)
    (hdegreeA : 2 * k + 1 ≤ (G.neighborSet a).ncard)
    (hdegreeB : 2 * k + 1 ≤ (G.neighborSet b).ncard) :
    cycleContactVertices c a = cycleContactVertices c b ∧
      (cycleContactVertices c a).ncard = 2 * k - 1 ∧
      endpointExteriorDiagonals S = 1 ∧
      endpointExteriorDiagonals S.reverse = 1 ∧ 2 ≤ k := by
  classical
  have heq := exterior_endpoint_contacts_equal c hc hodd hmax S hS hs havoid hcoverA
    hA horder k hk hfin hcard hdegreeA
  obtain ⟨y, hay, hyC⟩ := hA
  have hby : G.Adj b y := (heq ▸ (show y ∈ cycleContactVertices c a from ⟨hay, hyC⟩)).1
  have hpa : 2 ≤ (cycleContactVertices c a).ncard := by
    by_contra! hsmall
    have hsub := (Set.ncard_le_one (s := cycleContactVertices c a)).mp (by omega)
    have hcontact : ∀ z ∈ c.support, G.Adj a z → z = y := by
      intro z hz haz
      exact hsub z ⟨haz, hz⟩ y ⟨hay, hyC⟩
    exact singleton_contact_path_impossible_at hG hdel c hc hodd hmax hyC S hS hs havoid
      hay hby hcontact hcoverA hk hdegreeA hfin hcard
  let d := c.rotate y hyC
  have hd : d.IsCycle := hc.rotate hyC
  have hdodd : Odd d.length := by simpa only [d, Walk.length_rotate] using hodd
  have hdmax : ∀ n ∈ G.oddCycleLengths, n ≤ d.length := by
    simpa only [d, Walk.length_rotate] using hmax
  have hdavoid : ∀ z ∈ S.support, z ∉ d.support := by
    intro z hz hzd
    exact havoid z hz ((Walk.mem_support_rotate_iff c y hyC).mp hzd)
  have hdcoverA : ∀ u, G.Adj a u → u ∉ d.support → u ∈ S.support := by
    intro u hu huD
    exact hcoverA u hu (fun huC => huD ((Walk.mem_support_rotate_iff c y hyC).mpr huC))
  have hdcoverB : ∀ u, G.Adj b u → u ∉ d.support → u ∈ S.reverse.support := by
    intro u hu huD
    simpa only [Walk.support_reverse, List.mem_reverse] using
      hcoverB u hu (fun huC => huD ((Walk.mem_support_rotate_iff c y hyC).mpr huC))
  have hdP : (cycleContactVertices d a).ncard = (cycleContactVertices c a).ncard := by
    simp only [d, cycleContactVertices_rotate]
  have hdPb : (cycleContactVertices d b).ncard = (cycleContactVertices c a).ncard := by
    simp only [d, cycleContactVertices_rotate, ← heq]
  have hDneA : ((cycleContactPositions d a).erase 0).Nonempty := by
    apply Finset.card_pos.mp
    have hcardpos := cycleContactPositions_card d hd a
    have he := Finset.card_erase_add_one ((zero_mem_cycleContactPositions d hd a).mpr hay)
    omega
  have hDneB : ((cycleContactPositions d b).erase 0).Nonempty := by
    apply Finset.card_pos.mp
    have hcardpos := cycleContactPositions_card d hd b
    have he := Finset.card_erase_add_one ((zero_mem_cycleContactPositions d hd b).mpr hby)
    omega
  have hcasesA := exterior_endpoint_rotated_contact_cases d hd hdodd hdmax S hS hs
    hdavoid hdcoverA hby hfin hDneA k hk hcard hdegreeA
  have hAone : endpointExteriorDiagonals S = 1 ∧
      (cycleContactVertices c a).ncard = 2 * k - 1 := by
    rcases hcasesA.1 with hzero | hone
    · have hcommon : 2 * k ≤ (exteriorCommonVertices c a b).ncard := by
        rw [commonContacts_eq_left_of_equal_contacts c heq]
        omega
      have hmany := exterior_common_contacts_many_odd_lengths c hc hodd S hS hs havoid
        k hk hcommon hfin
      omega
    · exact ⟨hone.1, by omega⟩
  have hdavoidB : ∀ z ∈ S.reverse.support, z ∉ d.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using hdavoid
  have hcasesB := exterior_endpoint_rotated_contact_cases d hd hdodd hdmax S.reverse hS.reverse
    (by simpa only [Walk.length_reverse] using hs) hdavoidB hdcoverB hay hfin hDneB
    k hk hcard hdegreeB
  have hBone : endpointExteriorDiagonals S.reverse = 1 := by
    rcases hcasesB.1 with hzero | hone
    · omega
    · exact hone.1
  exact ⟨heq, hAone.2, hAone.1, hBone, by omega⟩

end

/-! ### Upstream module `Layer1058.lean` -/

/-! ## Structural cliques

Finite structural assembly for Erdős #58. The sole local premise below is
the explicit saturated-path contradiction. It is not a mathematical axiom;
the unconditional capstone instantiates the separately proved theorem.
-/

section

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A longest odd cycle realizes the maximum member of the finite set. -/
theorem exists_longest_odd_cycle (hfin : G.oddCycleLengths.Finite)
    (hne : G.oddCycleLengths.Nonempty) :
    ∃ x : V, ∃ c : G.Walk x x, c.IsCycle ∧ Odd c.length ∧
      ∀ n ∈ G.oddCycleLengths, n ≤ c.length := by
  classical
  let S := hfin.toFinset
  have hS : S.Nonempty := by
    obtain ⟨n, hn⟩ := hne
    exact ⟨n, hfin.mem_toFinset.mpr hn⟩
  let L := S.max' hS
  have hL : L ∈ G.oddCycleLengths := hfin.mem_toFinset.mp (S.max'_mem hS)
  obtain ⟨⟨x, c, hc, hlen⟩, hodd⟩ := hL
  refine ⟨x, c, hc, by simpa only [hlen] using hodd, ?_⟩
  intro n hn
  rw [hlen]
  exact S.le_max' n (hfin.mem_toFinset.mpr hn)

/-- A longest simple path has maximal endpoints covering all their neighbors. -/
theorem exists_longest_path [Finite V] [Nonempty V] :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsPath ∧
      (∀ {u v : V} (q : G.Walk u v), q.IsPath → q.length ≤ p.length) ∧
      (∀ u, G.Adj a u → u ∈ p.support) ∧
      (∀ u, G.Adj b u → u ∈ p.support) := by
  classical
  let _ := Fintype.ofFinite V
  let S := (Finset.range (Fintype.card V)).filter
    (fun n ↦ ∃ u v : V, ∃ q : G.Walk u v, q.IsPath ∧ q.length = n)
  have hS : S.Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty V›
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, u, u, .nil, by simp, rfl⟩⟩
    exact Finset.mem_range.mpr Fintype.card_pos
  let L := S.max' hS
  obtain ⟨_, a, b, p, hp, hlen⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  have hmax : ∀ {u v : V} (q : G.Walk u v), q.IsPath → q.length ≤ p.length := by
    intro u v q hq
    rw [hlen]
    exact S.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq.length_lt, u, v, q, hq, rfl⟩)
  refine ⟨a, b, p, hp, hmax, ?_, ?_⟩
  · intro u hu
    by_contra hnot
    have hpath : (Walk.cons hu.symm p).IsPath := hp.cons hnot
    have := hmax _ hpath
    simp only [Walk.length_cons] at this
    omega
  · intro u hu
    by_contra hnot
    have hpath := hp.concat hnot hu
    have := hmax _ hpath
    simp only [Walk.length_concat] at this
    omega

/-- The saturated-path configuration of the longest-cycle argument is
impossible. It is stated as a predicate so that the finite clique assembly can
be read on its own; `Erdos58.saturated_exterior_path_impossible` proves it from
actual cycle and path witnesses. -/
@[expose] def SaturatedExteriorImpossible (G : SimpleGraph V) : Prop :=
  ∀ {x a b : V} (c : G.Walk x x), c.IsCycle → Odd c.length →
    (∀ n ∈ G.oddCycleLengths, n ≤ c.length) →
    ∀ (S : G.Walk a b), S.IsPath → 1 ≤ S.length →
      (∀ z ∈ S.support, z ∉ c.support) →
      (∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support) →
      (∀ u, G.Adj b u → u ∉ c.support → u ∈ S.support) →
      ∀ (k : ℕ), 2 ≤ k → G.oddCycleLengths.Finite →
        G.oddCycleLengths.ncard ≤ k →
        cycleContactVertices c a = cycleContactVertices c b →
        (cycleContactVertices c a).ncard = 2 * k - 1 →
        endpointExteriorDiagonals S = 1 →
        endpointExteriorDiagonals S.reverse = 1 → False

/-- The complete finite clique conclusion follows from the single explicit
saturation premise. All longest-cycle/path and contact reductions are actual
proved graph constructions. Nonempty odd lengths excludes the bipartite case. -/
theorem finite_structural_clique_of_saturated_impossible [Finite V]
    (hsaturated : SaturatedExteriorImpossible G)
    (k : ℕ) (hk : 1 ≤ k) (hG : G.Connected)
    (hdel : ∀ v, (G.induce {w | w ≠ v}).Connected)
    (hmin : ∀ v, 2 * k + 1 ≤ (G.neighborSet v).ncard)
    (hfin : G.oddCycleLengths.Finite) (hcard : G.oddCycleLengths.ncard ≤ k)
    (hne : G.oddCycleLengths.Nonempty) :
    (completeGraph (Fin (2 * k + 2))).IsContained G := by
  classical
  obtain ⟨x, c, hc, hodd, hmax⟩ := exists_longest_odd_cycle hfin hne
  have hcontra {a b : V} (S : G.Walk a b) (hS : S.IsPath) (hs : 1 ≤ S.length)
      (havoid : ∀ z ∈ S.support, z ∉ c.support)
      (hcoverA : ∀ u, G.Adj a u → u ∉ c.support → u ∈ S.support)
      (hcoverB : ∀ u, G.Adj b u → u ∉ c.support → u ∈ S.support)
      (hA : (cycleContactVertices c a).Nonempty)
      (horder : (cycleContactVertices c a).ncard ≤ (cycleContactVertices c b).ncard) :
      False := by
    obtain ⟨heq, hcontacts, hdiagA, hdiagB, hk2⟩ :=
      exterior_path_endpoint_reduction hG hdel c hc hodd hmax S hS hs havoid
        hcoverA hcoverB hA horder k hk hfin hcard (hmin a) (hmin b)
    exact hsaturated c hc hodd hmax S hS hs havoid hcoverA hcoverB
      k hk2 hfin hcard heq hcontacts hdiagA hdiagB
  have hind : ∀ {u v}, u ∉ c.support → v ∉ c.support → ¬G.Adj u v := by
    intro u v hu hv huv
    let W : Set V := {z | z ∉ c.support}
    let H := G.induce W
    let : Nonempty W := ⟨⟨u, hu⟩⟩
    obtain ⟨a, b, p, hp, hpmax, hcoverA, hcoverB⟩ := exists_longest_path (G := H)
    have hedge : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    have hedgepath : (Walk.cons hedge Walk.nil).IsPath :=
      (Walk.cons_isPath_iff hedge Walk.nil).mpr
        ⟨by simp, by simpa using hedge.ne⟩
    have hpositive : 1 ≤ p.length := by
      have h := hpmax (Walk.cons hedge Walk.nil) hedgepath
      simpa only [Walk.length_cons, Walk.length_nil] using h
    let f := Copy.induce G W
    let S := p.map f.toHom
    have hS : S.IsPath := hp.map f.injective
    have hs : 1 ≤ S.length := by
      simpa only [S, Walk.length_map] using hpositive
    have havoid : ∀ z ∈ S.support, z ∉ c.support := by
      intro z hz hzc
      change z ∈ (p.map f.toHom).support at hz
      rw [Walk.support_map] at hz
      obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hz
      change w.val = z at hwz
      exact w.property (hwz.symm ▸ hzc)
    have hcoverAG : ∀ z, G.Adj a.val z → z ∉ c.support → z ∈ S.support := by
      intro z haz hzC
      let w : W := ⟨z, hzC⟩
      have haz' : H.Adj a w := haz
      have hw : w ∈ p.support := hcoverA w haz'
      change z ∈ (p.map f.toHom).support
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have hcoverBG : ∀ z, G.Adj b.val z → z ∉ c.support → z ∈ S.support := by
      intro z hbz hzC
      let w : W := ⟨z, hzC⟩
      have hbz' : H.Adj b w := hbz
      have hw : w ∈ p.support := hcoverB w hbz'
      change z ∈ (p.map f.toHom).support
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨y, hyC, hay⟩ := longest_exterior_path_endpoint_contact
      hG hdel c hc hodd hmax hfin k hcard hmin p hp hcoverA
    have hA : (cycleContactVertices c a.val).Nonempty := ⟨y, hay, hyC⟩
    have hcoverBreverse : ∀ w, H.Adj b w → w ∈ p.reverse.support := by
      intro w hbw
      simpa only [Walk.support_reverse, List.mem_reverse] using hcoverB w hbw
    obtain ⟨z, hzC, hbz⟩ := longest_exterior_path_endpoint_contact
      hG hdel c hc hodd hmax hfin k hcard hmin p.reverse hp.reverse hcoverBreverse
    have hB : (cycleContactVertices c b.val).Nonempty := ⟨z, hbz, hzC⟩
    rcases le_total (cycleContactVertices c a.val).ncard
        (cycleContactVertices c b.val).ncard with horder | horder
    · exact hcontra S hS hs havoid hcoverAG hcoverBG hA horder
    · have havoid' : ∀ z ∈ S.reverse.support, z ∉ c.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using havoid
      have hcoverA' : ∀ z, G.Adj b.val z → z ∉ c.support → z ∈ S.reverse.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hcoverBG
      have hcoverB' : ∀ z, G.Adj a.val z → z ∉ c.support → z ∈ S.reverse.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using hcoverAG
      exact hcontra S.reverse hS.reverse
        (by simpa only [Walk.length_reverse] using hs) havoid' hcoverA' hcoverB' hB horder
  exact clique_of_independent_outside_longest_odd_cycle k hmin hfin hcard c hc hodd hmax hind

end

/-! ### Upstream module `Layer1158.lean` -/

/-! ## Finite Gyárfás configurations

The finite Gyárfás structural theorem, assembled from actual graph lemmas.
No structural or saturation premise remains in the theorem statement.
-/

theorem finite_gyarfas : FiniteGyarfas.{u} := by
  intro V _ G k hk hG hdel hmin hfin hcount
  have hne : G.oddCycleLengths.Nonempty := (Set.ncard_pos hfin).mp (by omega)
  have hsaturated : SaturatedExteriorImpossible G := by
    intro x a b c hc hodd hmax S hS hs havoid hcoverA hcoverB
      m hm hfin' hcard heq hcontacts hdiagA hdiagB
    exact saturated_exterior_path_impossible c hc hodd hmax S hS hs havoid
      hcoverA hcoverB m hm hfin' hcard heq hcontacts hdiagA hdiagB
  exact finite_structural_clique_of_saturated_impossible hsaturated k
    (Nat.succ_le_iff.mpr hk) hG hdel hmin hfin hcount.le hne

/-! ### Upstream module `Layer1258.lean` -/

/-! ## The full graph case -/

/-! The original Erdős #58 statement, including its equality characterization,
for arbitrary vertex types. The finite structural theorem is proved in the
imported development, and finite-target coloring compactness removes the
finite-vertex restriction. -/

/-! ### Upstream module `Layer1358.lean` -/

/-! ## The main proof -/

section

open _root_.SimpleGraph

/-- Erdős #58: at most `k` distinct odd simple-cycle lengths imply chromatic
number at most `2 * k + 2`, with equality exactly when the graph contains a
copy of `K_(2 * k + 2)`. -/
theorem erdos_58 {V : Type u_1} (G : SimpleGraph V) (k : ℕ)
    (hG : G.oddCycleLengths.Finite) (hk : G.oddCycleLengths.ncard ≤ k) :
    G.chromaticNumber ≤ (2 * k + 2 : ℕ∞) ∧
      (G.chromaticNumber = (2 * k + 2 : ℕ∞) ↔
        (completeGraph (Fin (2 * k + 2))).IsContained G) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    statement_apply (statement_of_finite_gyarfas finite_gyarfas) G k hG hk

end

#print axioms erdos_58
-- 'Erdos58.erdos_58' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos58
