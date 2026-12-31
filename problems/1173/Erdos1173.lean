import Mathlib

namespace Erdos1173

/-
# Erdős Problem 1173

Assume the generalised continuum hypothesis. Let $f:\omega_{\omega+1}\to [\omega_{\omega+1}]^{\leq
\aleph_\omega}$ be a set mapping such that $\lvert f(\alpha)\cap f(\beta)\rvert <\aleph_\omega$ for
all $\alpha\neq \beta$. Does there exist a free set of cardinality $\aleph_{\omega+1}$?

The answer is **no**, as Gomez and Motwani proved. `erdos_1173` shows, assuming the generalised
continuum hypothesis (the hypothesis `GCH` of the theorem, as in the problem), that some such set
mapping has no free set of cardinality $\aleph_{\omega+1}$.

Formalised by Alex Gomez and Divij Motwani in `divij-mot/erdos1173` (`Solution.lean`, a single
module). It is reproduced here with the `module` and `public` keywords removed and with the final
theorem named `erdos_1173` (upstream `under_GCH`). No mathematical content is changed.

Declarations that `erdos_1173` does not depend on have been removed.
-/
universe u

/-! ### Upstream module `Solution.lean` -/

section

open _root_.Cardinal _root_.Function Ordinal _root_.Set

open _root_.Cardinal in
def _root_.Cardinal.GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

def IsSetMapping (f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType) : Prop :=
  (∀ α : (ω_ (ω + 1)).ToType, α ∉ f α) ∧
  (∀ α : (ω_ (ω + 1)).ToType, #(f α) ≤ ℵ_ ω) ∧
  (∀ α β : (ω_ (ω + 1)).ToType, α ≠ β → #(f α ∩ f β : Set (ω_ (ω + 1)).ToType) < ℵ_ ω)

def IsFreeSet (f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType)
    (Y : Set (ω_ (ω + 1)).ToType) : Prop :=
  ∀ α ∈ Y, ∀ β ∈ Y, α ≠ β → β ∉ f α

noncomputable section

abbrev Ω : Type u := (ω_ (ω + 1) : Ordinal.{u}).ToType

lemma aleph_omega0_lt : ℵ_ ω < ℵ_ (ω + 1) := aleph_lt_aleph.2 (lt_add_one ω)

lemma mk_Ω : #Ω = ℵ_ (ω + 1) := by rw [mk_toType, card_omega]

lemma cof_Ω : Order.cof Ω = ℵ_ (ω + 1) := by rw [cof_toType, cof_omega_add_one]

instance : Nonempty Ω.{u} := mk_ne_zero_iff.1 (by rw [mk_Ω]; exact (aleph_pos _).ne')

instance : NoMaxOrder Ω.{u} :=
  isSuccPrelimit_type_lt_iff.1 (by rw [type_toType]; exact (isSuccLimit_omega _).isSuccPrelimit)

instance : IsRegularCardinalOrder Ω.{u} := ⟨by rw [cof_Ω, ord_aleph, type_toType]⟩

lemma mk_Iio_le (x : Ω) : #(Iio x) ≤ ℵ_ ω := by
  have := mk_Iio_lt x (by rw [mk_Ω, ord_aleph, type_toType])
  rwa [mk_Ω, ← succ_aleph, Order.lt_succ_iff] at this

lemma exists_gt_of_mk_le (Z : Set Ω) (hZ : #Z ≤ ℵ_ ω) : ∃ x, ∀ z ∈ Z, z < x :=
  not_isCofinal_iff.1 fun h ↦ (Order.cof_le h).not_gt (cof_Ω ▸ hZ.trans_lt aleph_omega0_lt)

lemma exists_mem_gt {Y : Set Ω} (hY : ℵ_ (ω + 1) ≤ #Y) (x : Ω) : ∃ y ∈ Y, x < y := by
  by_contra! h
  obtain ⟨z, hz⟩ := exists_gt x
  have hYz : Y ⊆ Iio z := fun y hy ↦ (h y hy).trans_lt hz
  exact (((mk_le_mk_of_subset hYz).trans (mk_Iio_le z)).trans_lt aleph_omega0_lt).not_ge hY

abbrev μ : Type u := Σ n : ℕ, (ℵ_ (n : Ordinal.{u})).out

lemma mk_μ : #μ = ℵ_ ω := by
  rw [mk_sigma]
  simp only [mk_out]
  refine le_antisymm ?_ ?_
  · calc sum (fun n : ℕ ↦ ℵ_ (n : Ordinal)) ≤ ℵ₀ * ℵ_ ω := by
          simpa using (sum_le_lift_mk_mul_iSup _).trans
            (mul_le_mul' le_rfl (ciSup_le' fun n ↦ aleph_le_aleph.2 (natCast_lt_omega0 n).le))
      _ = ℵ_ ω := aleph0_mul_eq (aleph0_le_aleph ω)
  · rw [aleph_limit isSuccLimit_omega0]
    refine ciSup_le' fun ⟨a, ha⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    exact le_sum (fun n : ℕ ↦ ℵ_ (n : Ordinal)) n

lemma mk_level_le (k : ℕ) : #{m : μ | m.1 ≤ k} ≤ ℵ_ k := by
  refine (mk_congr (Equiv.subtypeSigmaEquiv _ fun n ↦ n ≤ k)).trans_le ?_
  rw [mk_sigma]
  simp only [mk_out]
  calc sum (fun n : {n // n ≤ k} ↦ ℵ_ (n : Ordinal)) ≤ ℵ₀ * ℵ_ k :=
        (sum_le_lift_mk_mul_iSup _).trans (mul_le_mul' (lift_le_aleph0.2 mk_le_aleph0)
          (ciSup_le' fun n ↦ aleph_le_aleph.2 (by exact_mod_cast n.2)))
    _ = ℵ_ k := aleph0_mul_eq (aleph0_le_aleph _)

lemma mk_list_le : #(List μ) ≤ ℵ_ ω :=
  (mk_list_le_max _).trans (max_le (aleph0_le_aleph ω) mk_μ.le)

lemma aleph_succ_le_mk_arrow : ℵ_ (ω + 1) ≤ #(ℕ → μ) := by
  rw [mk_arrow, Cardinal.lift_uzero, mk_μ, mk_nat, lift_aleph0, ← succ_aleph]
  refine Order.succ_le_of_lt ?_
  simpa [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] using
    lt_power_cof_ord (aleph0_le_aleph ω)

lemma aleph_succ_power_le (h2 : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1)) {c : Cardinal.{u}}
    (hc : c ≤ ℵ_ ω) : ℵ_ (ω + 1) ^ c ≤ ℵ_ (ω + 1) := by
  rw [← h2, ← power_mul]
  exact power_le_power_left two_ne_zero
    ((mul_le_mul' le_rfl hc).trans (mul_eq_self (aleph0_le_aleph ω)).le)

lemma cof_Ω_ne_aleph0 : Order.cof Ω ≠ ℵ₀ := by
  rw [cof_Ω]
  exact ((aleph0_le_aleph ω).trans_lt aleph_omega0_lt).ne'

lemma isClub_Ioi (x : Ω) : IsClub (Ioi x) where
  dirSupClosed _ hd := fun ⟨_, hy⟩ _ _ ha ↦ (hd hy).trans_le (ha.1 hy)
  isCofinal y := by
    obtain ⟨z, hz⟩ := exists_gt (max x y)
    exact ⟨z, (le_max_left _ _).trans_lt hz, (le_max_right _ _).trans hz.le⟩

lemma aleph_succ_le_mk_of_isStationary {S : Set Ω} (hS : IsStationary S) : ℵ_ (ω + 1) ≤ #S := by
  rw [← cof_Ω]
  refine Order.cof_le fun y ↦ ?_
  obtain ⟨z, hzS, hz⟩ := hS (isClub_Ioi y)
  exact ⟨z, hzS, le_of_lt hz⟩

lemma isClub_closedUnder (h : Ω → Ω) : IsClub {δ | ∀ α < δ, h α < δ} := by
  refine ⟨fun d hd _ _ a ha α hα ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e, he, hαe⟩ := (lt_isLUB_iff ha).1 hα
    exact (hd he α hαe).trans_le (ha.1 he)
  choose next hnext using fun y ↦ exists_gt_of_mk_le (h '' Iio y) (mk_image_le.trans (mk_Iio_le y))
  let s : ℕ → Ω := fun n ↦ next^[n] x
  obtain ⟨b, hb⟩ := exists_gt_of_mk_le (range s)
    ((le_aleph0_iff_set_countable.2 (countable_range s)).trans (aleph0_le_aleph ω))
  obtain ⟨δ, hδ, hmin⟩ := wellFounded_lt.has_min (upperBounds (range s))
    ⟨b, fun _ hy ↦ (hb _ hy).le⟩
  have hlub : IsLUB (range s) δ := ⟨hδ, fun y hy ↦ not_lt.1 (hmin y hy)⟩
  refine ⟨δ, fun α hα ↦ ?_, hδ ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨n, rfl⟩, hαn⟩ := (lt_isLUB_iff hlub).1 hα
  refine (hnext (s n) _ ⟨α, hαn, rfl⟩).trans_le (hδ ⟨n + 1, ?_⟩)
  simp only [s, iterate_succ_apply']

def UncountableCof (δ : Ω.{u}) : Prop :=
  ∀ Z : Set Ω.{u}, Z.Countable → (∀ z ∈ Z, z < δ) → ∃ x < δ, ∀ z ∈ Z, z < x

lemma exists_uncountableCof : ∃ w : Ω.{u}, UncountableCof w := by
  obtain ⟨w, hw⟩ := typein_surj (α := Ω.{u}) (· < ·) (o := ω_ 1)
    (by rw [type_toType]; exact omega_lt_omega.2 (one_lt_omega0.trans (lt_add_one ω)))
  have hcof : ℵ₀ < Order.cof (Iio w) := by
    rw [Order.cof_Iio, hw, cof_omega_one]
    exact aleph0_lt_aleph_one
  refine ⟨w, fun Z hZ hZw ↦ ?_⟩
  have hnc : ¬ IsCofinal (Subtype.val ⁻¹' Z : Set (Iio w)) := fun hc ↦ (Order.cof_le hc).not_gt
    ((le_aleph0_iff_set_countable.2 (hZ.preimage Subtype.val_injective)).trans_lt hcof)
  obtain ⟨x, hx⟩ := not_isCofinal_iff.1 hnc
  exact ⟨x, x.2, fun z hz ↦ hx ⟨z, hZw z hz⟩ hz⟩

lemma UncountableCof.isSuccLimit {w : Ω} (hw : UncountableCof w) : Order.IsSuccLimit w := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := hw ∅ countable_empty (by simp)
    exact not_isMin_of_lt hx
  · obtain ⟨x, hxw, hbx⟩ := hw {b} (countable_singleton b) (by simpa using hb.lt)
    exact hb.2 (hbx b rfl) hxw

lemma UncountableCof.map {f : Ω → Ω} (hf : Order.IsNormal f) {w : Ω} (hw : UncountableCof w) :
    UncountableCof (f w) := by
  intro Z hZ hZw
  choose! c hcw hzc using fun z hz ↦ (hf.lt_iff_exists_lt hw.isSuccLimit).1 (hZw z hz)
  obtain ⟨x, hxw, hcx⟩ := hw (c '' Z) (hZ.image c) (by rintro _ ⟨z, hz, rfl⟩; exact hcw z hz)
  exact ⟨f x, hf.strictMono hxw,
    fun z hz ↦ (hzc z hz).trans (hf.strictMono (hcx _ ⟨z, hz, rfl⟩))⟩

lemma isStationary_uncountableCof : IsStationary {δ : Ω.{u} | UncountableCof δ} := by
  intro C hC
  obtain ⟨w, hw⟩ := exists_uncountableCof.{u}
  exact ⟨_, hw.map hC.isNormal_enum, (Order.enum C hC.isCofinal w).2⟩

def emb (α : Ω.{u}) : Iio α ↪ μ.{u} :=
  Classical.choice ((le_def _ _).1 ((mk_Iio_le α).trans mk_μ.ge))

def level (α δ : Ω.{u}) : ℕ := if h : δ < α then (emb α ⟨δ, h⟩).1 else 0

def filtration (α : Ω.{u}) (n : ℕ) : Set Ω.{u} := {δ | δ < α ∧ level α δ ≤ n}

lemma mk_filtration_le (α : Ω) (n : ℕ) : #(filtration α n) ≤ ℵ_ n := by
  have hsub : filtration α n ⊆ Subtype.val '' (emb α ⁻¹' {m | m.1 ≤ n}) :=
    fun δ ⟨h, hn⟩ ↦ ⟨⟨δ, h⟩, by simpa [level, h] using hn, rfl⟩
  exact (mk_le_mk_of_subset hsub).trans (mk_image_le.trans
    ((mk_preimage_of_injective _ _ (emb α).injective).trans (mk_level_le n)))

def IsDiamond (A : Ω.{u} → Set Ω.{u}) : Prop :=
  ∀ Y : Set Ω.{u}, IsStationary {δ | Y ∩ Iio δ = A δ}

abbrev SegFun : Type u := Σ α : Ω.{u}, (Iio α → Ω.{u})

def restrict (g : Ω.{u} → Ω.{u}) (α : Ω.{u}) : SegFun.{u} := ⟨α, fun x ↦ g x⟩

def coord {ι : Type*} (dec : Ω.{u} → ι → Ω.{u}) (i : ι) (p : SegFun.{u}) : SegFun.{u} :=
  ⟨p.1, fun x ↦ dec (p.2 x) i⟩

lemma apply_eq_of_eq_restrict {p : SegFun} {g : Ω → Ω} {α : Ω} (h : p = restrict g α)
    (x : Iio p.1) : p.2 x = g x := by
  subst h
  rfl

lemma coord_restrict {ι : Type*} {cd : (ι → Ω) → Ω} {dec : Ω → ι → Ω}
    (hdec : ∀ s, dec (cd s) = s) (g : ι → Ω → Ω) (α : Ω) (i : ι) :
    coord dec i (restrict (fun x ↦ cd fun j ↦ g j x) α) = restrict (g i) α := by
  simp [coord, restrict, hdec]

lemma mk_segFun_le (h2 : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1)) : #SegFun.{u} ≤ #Ω.{u} := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ ↦ #Ω) fun α ↦ ?_).trans ?_
  · rw [← power_def, mk_Ω]
    exact aleph_succ_power_le h2 (mk_Iio_le α)
  · rw [sum_const', mul_eq_self (mk_Ω ▸ aleph0_le_aleph _)]

theorem exists_guess_of_level_guess (h2 : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1)) {n : ℕ}
    {F : Ω.{u} → SegFun.{u}} (hF : ∀ g : Ω → Ω, IsStationary
      {δ | ∀ γ < δ, ∃ α, γ < α ∧ ∃ β ∈ filtration δ n, F β = restrict g α}) :
    ∃ G : Ω.{u} → SegFun.{u}, ∀ g : Ω → Ω, IsStationary {δ | G δ = restrict g δ} := by
  classical
  let I := (ω_ ((n + 1 : ℕ) : Ordinal.{u})).ToType
  have hI : #I = ℵ_ (n + 1 : ℕ) := by rw [mk_toType, card_omega]
  obtain ⟨cd⟩ : Nonempty ((I → Ω) ↪ Ω) := (le_def _ _).1 (by
    rw [← power_def, mk_Ω, hI]
    exact aleph_succ_power_le h2 (aleph_le_aleph.2 (natCast_lt_omega0 _).le))
  let dec := invFun cd
  have hdec : ∀ s, dec (cd s) = s := leftInverse_invFun cd.injective
  by_contra! hG
  choose bad hbad using hG
  choose E hE hdisj using fun G ↦ not_isStationary_iff.1 (hbad G)
  let Adm (ε : I) (h : ∀ ζ < ε, Ω → Ω) (δ β : Ω) : Prop :=
    β ∈ filtration δ n ∧ ∀ ζ (hζ : ζ < ε), coord dec ζ (F β) = restrict (h ζ hζ) (F β).1
  let cand (ε : I) (h : ∀ ζ < ε, Ω → Ω) (δ : Ω) : SegFun := ⟨δ, fun x ↦
    if hx : ∃ β, Adm ε h δ β ∧ x.1 < (F β).1 then dec ((F hx.choose).2 ⟨x, hx.choose_spec.2⟩) ε
    else x⟩
  obtain ⟨gs, hgs⟩ : ∃ gs : I → Ω → Ω, ∀ ε, gs ε = bad (cand ε fun ζ _ ↦ gs ζ) :=
    ⟨wellFounded_lt.fix fun ε h ↦ bad (cand ε h), wellFounded_lt.fix_eq _⟩
  let g : Ω → Ω := fun x ↦ cd fun ε ↦ gs ε x
  have hIlt : #I < Order.cof Ω := by
    rw [cof_Ω, hI]
    exact aleph_lt_aleph.2 ((natCast_lt_omega0 _).trans (lt_add_one ω))
  obtain ⟨δ, hδ, hδE⟩ := hF g (IsClub.iInter cof_Ω_ne_aleph0 (by simpa using hIlt)
    fun ε ↦ hE (cand ε fun ζ _ ↦ gs ζ))
  have hg : ∀ β α, F β = restrict g α → ∀ ζ, coord dec ζ (F β) = restrict (gs ζ) (F β).1 := by
    intro β α h ζ
    rw [h]
    exact coord_restrict hdec gs α ζ
  have hwit : ∀ ε, ∃ β, Adm ε (fun ζ _ ↦ gs ζ) δ β ∧
      coord dec ε (F β) ≠ restrict (gs ε) (F β).1 := by
    intro ε
    by_contra! hne
    refine disjoint_left.1 (hdisj (cand ε fun ζ _ ↦ gs ζ)) ?_ (mem_iInter.1 hδE ε)
    show cand ε _ δ = restrict (bad _) δ
    rw [← hgs]
    refine congrArg (Sigma.mk δ) (funext fun x ↦ ?_)
    obtain ⟨α, hxα, β, hβ, hFβ⟩ := hδ x x.2
    have hx : ∃ β, Adm ε (fun ζ _ ↦ gs ζ) δ β ∧ x.1 < (F β).1 :=
      ⟨β, ⟨hβ, fun ζ _ ↦ hg β α hFβ ζ⟩, by rw [hFβ]; exact hxα⟩
    exact (dite_eq_left hx).trans (apply_eq_of_eq_restrict (hne _ hx.choose_spec.1) _)
  choose β hβ hne using hwit
  have hinj : Injective fun ε ↦ (⟨β ε, (hβ ε).1⟩ : filtration δ n) :=
    Injective.of_lt_imp_ne fun ε ε' hlt h ↦ hne ε (by
      rw [show β ε = β ε' from congrArg Subtype.val h]
      exact (hβ ε').2 ε hlt)
  exact ((mk_le_of_injective hinj).trans (mk_filtration_le δ n)).not_gt
    (hI ▸ aleph_lt_aleph.2 (by exact_mod_cast n.lt_succ_self))

theorem exists_level_guess (h2 : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ∃ (n : ℕ) (F : Ω.{u} → SegFun.{u}), ∀ g : Ω → Ω, IsStationary
      {δ | ∀ γ < δ, ∃ α, γ < α ∧ ∃ β ∈ filtration δ n, F β = restrict g α} := by
  obtain ⟨e⟩ : Nonempty (SegFun ↪ Ω) := (le_def _ _).1 (mk_segFun_le h2)
  obtain ⟨cd⟩ : Nonempty ((ℕ → Ω) ↪ Ω) := (le_def _ _).1 (by
    rw [mk_arrow, Cardinal.lift_uzero, mk_nat, lift_aleph0, mk_Ω]
    exact aleph_succ_power_le h2 (aleph0_le_aleph ω))
  by_contra! h
  choose gs hgs using fun n ↦ h n fun β ↦ coord (invFun cd) n (invFun e β)
  choose E hE hdisj using fun n ↦ not_isStationary_iff.1 (hgs n)
  let g : Ω → Ω := fun x ↦ cd fun n ↦ gs n x
  obtain ⟨δ, hδS, hδC, hδE⟩ := isStationary_uncountableCof
    ((isClub_closedUnder fun α ↦ e (restrict g α)).inter cof_Ω_ne_aleph0
      (IsClub.iInter_of_countable cof_Ω_ne_aleph0 hE))
  have hbd : ∀ n, ∃ γ < δ, ∀ α, γ < α → ∀ β ∈ filtration δ n,
      coord (invFun cd) n (invFun e β) ≠ restrict (gs n) α := by
    intro n
    by_contra! h'
    exact disjoint_left.1 (hdisj n) h' (mem_iInter.1 hδE n)
  choose γ hγ hγ' using hbd
  obtain ⟨x, hxδ, hx⟩ := hδS (range γ) (countable_range γ) (by rintro _ ⟨n, rfl⟩; exact hγ n)
  refine hγ' _ x (hx _ ⟨_, rfl⟩) _ ⟨hδC x hxδ, le_rfl⟩ ?_
  rw [leftInverse_invFun e.injective (restrict g x)]
  exact coord_restrict (leftInverse_invFun cd.injective) gs x _

theorem exists_isDiamond (h2 : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ∃ A : Ω.{u} → Set Ω.{u}, IsDiamond A := by
  classical
  obtain ⟨n, F, hF⟩ := exists_level_guess h2
  obtain ⟨G, hG⟩ := exists_guess_of_level_guess h2 hF
  obtain ⟨o, o', ho⟩ := exists_pair_ne Ω
  refine ⟨fun δ ↦ {x | ∃ h, (G δ).2 ⟨x, h⟩ = o'}, fun Y ↦
    (hG fun x ↦ if x ∈ Y then o' else o).mono fun δ (hδ : G δ = _) ↦ ?_⟩
  ext x
  show x ∈ Y ∧ x < δ ↔ ∃ h, (G δ).2 ⟨x, h⟩ = o'
  rw [hδ]
  by_cases hx : x ∈ Y <;> simp [restrict, hx, ho]

section Construction

def branch : Ω.{u} ↪ (ℕ → μ.{u}) :=
  Classical.choice ((le_def _ _).1 (mk_Ω.trans_le aleph_succ_le_mk_arrow))

variable (A : Ω.{u} → Set Ω.{u})

def T (α δ : Ω.{u}) : Set Ω.{u} :=
  {y ∈ A δ | y < δ ∧ ∀ i < level α δ, branch y i = branch α i}

def x (α δ : Ω.{u}) : Ω.{u} := Classical.epsilon (· ∈ T A α δ)

def f (α : Ω.{u}) : Set Ω.{u} := x A α '' {δ | δ < α ∧ (T A α δ).Nonempty}

variable {A}

lemma x_mem {α δ : Ω} (h : (T A α δ).Nonempty) : x A α δ ∈ T A α δ :=
  Classical.epsilon_spec h

end Construction

section Verification

variable {A : Ω.{u} → Set Ω.{u}}

lemma lt_of_mem_f {α y : Ω} (hy : y ∈ f A α) : y < α := by
  obtain ⟨δ, ⟨hδ, hT⟩, rfl⟩ := hy
  exact (x_mem hT).2.1.trans hδ

lemma mk_f_le (α : Ω) : #(f A α) ≤ ℵ_ ω :=
  mk_image_le.trans ((mk_le_mk_of_subset fun _ h ↦ h.1).trans (mk_Iio_le α))

lemma mk_f_inter_f_lt {α β : Ω} (hne : α ≠ β) : #(f A α ∩ f A β : Set Ω) < ℵ_ ω := by
  obtain ⟨k, hk⟩ : ∃ k, branch α k ≠ branch β k := by
    by_contra! h
    exact hne (branch.injective (funext h))
  have hsub : f A α ∩ f A β ⊆ x A α '' filtration α k ∪ x A β '' filtration β k := by
    rintro _ ⟨⟨δ, ⟨hδ, hT⟩, rfl⟩, ⟨δ', ⟨hδ', hT'⟩, h⟩⟩
    by_cases hl : level α δ ≤ k
    · exact Or.inl ⟨δ, ⟨hδ, hl⟩, rfl⟩
    by_cases hl' : level β δ' ≤ k
    · exact Or.inr ⟨δ', ⟨hδ', hl'⟩, h⟩
    have h1 := (x_mem hT).2.2 k (not_le.1 hl)
    have h2 := (x_mem hT').2.2 k (not_le.1 hl')
    rw [h] at h2
    exact (hk (h1.symm.trans h2)).elim
  have hlt (γ : Ω) : #(x A γ '' filtration γ k) < ℵ_ ω :=
    mk_image_le.trans_lt ((mk_filtration_le γ k).trans_lt (aleph_lt_aleph.2 (natCast_lt_omega0 k)))
  exact (mk_le_mk_of_subset hsub).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_aleph ω) (hlt α) (hlt β)))

lemma exists_mem_f (hA : IsDiamond A) {Y : Set Ω} (hY : #Y = ℵ_ (ω + 1)) :
    ∃ α ∈ Y, ∃ y ∈ Y, y < α ∧ y ∈ f A α := by
  let C := {δ | Y ∩ Iio δ = A δ}
  have hC : ℵ_ (ω + 1) ≤ #C := aleph_succ_le_mk_of_isStationary (hA Y)
  choose a haY hδa using exists_mem_gt hY.ge
  have claim : ∃ δ ∈ C, ∀ n, ∃ y ∈ Y, y < δ ∧ ∀ i < n, branch y i = branch (a δ) i := by
    by_contra! h
    choose! n hn using h
    obtain ⟨s, D, hDC, hD, hDs⟩ := infinite_pigeonhole_set
      (fun δ : C ↦ (List.range (n δ)).map (branch (a δ))) _ hC (aleph0_le_aleph _)
      (by rw [ord_aleph, cof_omega_add_one]; exact mk_list_le.trans_lt aleph_omega0_lt)
    obtain ⟨⟨δ₀, hδ₀⟩⟩ := mk_ne_zero_iff.1 ((aleph_pos _).trans_le hD).ne'
    obtain ⟨δ₁, hδ₁, hlt⟩ := exists_mem_gt hD (a δ₀)
    obtain ⟨i, hi, hne⟩ := hn δ₁ (hDC hδ₁) (a δ₀) (haY δ₀) hlt
    have h := (hDs hδ₀).trans (hDs hδ₁).symm
    have hlen : n δ₀ = n δ₁ := by simpa using congrArg List.length h
    rw [hlen, List.map_inj_left] at h
    exact hne (h i (List.mem_range.2 hi))
  obtain ⟨δ, hδC : Y ∩ Iio δ = A δ, hδ⟩ := claim
  obtain ⟨y, hyY, hyδ, hy⟩ := hδ (level (a δ) δ)
  have hT : (T A (a δ) δ).Nonempty := ⟨y, hδC ▸ ⟨hyY, hyδ⟩, hyδ, hy⟩
  have hx : x A (a δ) δ ∈ Y ∩ Iio δ := hδC ▸ (x_mem hT).1
  exact ⟨a δ, haY δ, _, hx.1, hx.2.trans (hδa δ), δ, ⟨hδa δ, hT⟩, rfl⟩

lemma isSetMapping_f : IsSetMapping (f A) :=
  ⟨fun _ h ↦ (lt_of_mem_f h).false, mk_f_le, fun _ _ ↦ mk_f_inter_f_lt⟩

end Verification

lemma two_power_aleph_omega0 (hGCH : GCH) : (2 : Cardinal.{u}) ^ ℵ_ ω = ℵ_ (ω + 1) := by
  simpa [lift_power, lift_aleph, Order.succ_eq_add_one] using congrArg Cardinal.lift.{u} (hGCH ω)

theorem erdos_1173 (hGCH : GCH) :
    ¬ ∀ f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType,
      IsSetMapping f → ∃ Y : Set (ω_ (ω + 1)).ToType, IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1) := by
  intro h
  obtain ⟨A, hA⟩ := exists_isDiamond (two_power_aleph_omega0 hGCH)
  obtain ⟨Y, hY, hcard⟩ := h (f A) isSetMapping_f
  obtain ⟨α, hα, y, hy, hlt, hyf⟩ := exists_mem_f hA hcard
  exact hY α hα y hy hlt.ne' hyf

end
end

#print axioms erdos_1173
-- 'Erdos1173.erdos_1173' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1173
