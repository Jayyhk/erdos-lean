import Mathlib

namespace Erdos110

/-
# Erdős Problem 110

Is there some $F(n)$ such that every graph with chromatic number $\aleph_1$ has, for all large $n$,
a subgraph with chromatic number $n$ on at most $F(n)$ vertices?

The answer is **no**, by Lambie-Hanson's counterexample in ZFC (Shelah had shown it consistent):
`erdos_110` shows that no such $F$ exists.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos110.lean`), with Codex and GPT-5.6
Sol as formal authors; the 15 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed, and with the final
theorem named `erdos_110` (upstream `not_erdos_110`). No mathematical content is changed.

Declarations that `erdos_110` does not depend on have been removed.
-/
universe u v w

/-! ### Upstream module `ErdosProblems/Erdos110/PCF/Background/Ordinal.lean` -/

/-!
Portions of this file are adapted from Y. Paz, `PCF-Theory`,
licensed under Apache 2.0.  They have been updated for Mathlib v4.33.0.
-/

noncomputable section

open _root_.Set Order _root_.Cardinal

section
open _root_.Ordinal

instance : Nonempty (Iio omega0.{u}) := ⟨0, omega0_pos⟩

open _root_.Ordinal in
theorem _root_.Ordinal.coe_succ_Iio {α : Type*} [PartialOrder α] [SuccOrder α] {a : α} (h : IsSuccPrelimit a)
    {x : Iio a} : (succ x).1 = succ x.1 := by
  apply coe_succ_of_mem
  have := Subtype.mem x
  rw [mem_Iio] at this ⊢
  exact h.succ_lt this

open _root_.Ordinal in
theorem _root_.Ordinal.succ_Iio {α : Type*} [PartialOrder α] [SuccOrder α] {a : α} (h : IsSuccPrelimit a)
    {x : Iio a} : succ x = ⟨succ x.1, h.succ_lt x.2⟩ :=
  Subtype.val_inj.mp <| coe_succ_Iio h

-- #19189
open _root_.Ordinal in
/-- The order isomorphism between ℕ and the first ω ordinals. -/
@[simps! apply]
def _root_.Ordinal.relIso_nat_omega0 : ℕ ≃o Iio ω where
  toFun n := ⟨n, natCast_lt_omega0 n⟩
  invFun n := Classical.choose (lt_omega0.1 n.2)
  left_inv n := by
    have h : ∃ m : ℕ, n = (m : Ordinal) := ⟨n, rfl⟩
    exact (Nat.cast_inj.1 (Classical.choose_spec h)).symm
  right_inv n := Subtype.ext (Classical.choose_spec (lt_omega0.1 n.2)).symm
  map_rel_iff' := by
    intro a b
    change (a : Ordinal) ≤ (b : Ordinal) ↔ a ≤ b
    exact_mod_cast Iff.rfl

open _root_.Ordinal in
@[simp]
theorem _root_.Ordinal.relIso_nat_omega0_coe_symm_apply (o : Iio ω) : relIso_nat_omega0.symm o = o.1 := by
  obtain ⟨o, h⟩ := o
  rcases lt_omega0.mp h with ⟨n, hn⟩
  simp_rw [hn]
  exact congrArg Nat.cast <| relIso_nat_omega0.symm_apply_apply n

open _root_.Ordinal in
theorem _root_.Ordinal.strictMono_of_succ_lt_omega0 {α : Type*} [Preorder α] (f : Iio ω → α)
    (hf : ∀ i, f i < f (succ i)) : StrictMono f := by
  have mono := strictMono_nat_of_lt_succ fun n ↦
    (succ_Iio isSuccLimit_omega0.isSuccPrelimit) ▸ hf ⟨n, natCast_lt_omega0 n⟩
  convert mono.comp relIso_nat_omega0.symm.strictMono
  ext
  simp

-- #14060
open _root_.Ordinal in
@[elab_as_elim]
def _root_.Ordinal.boundedRec {l : Ordinal} {C : Iio l → Sort*}
    (H : (o : Iio l) → ((o' : Iio o) → C o') → C o) (o : Iio l) : C o :=
  lt_wf.fix (C := fun p ↦ (h : p < l) → C ⟨p, h⟩)
    (fun o h h' ↦ H ⟨o, h'⟩ fun o' ↦ h o'.1 o'.2 (o'.2.trans h')) o o.2

open _root_.Ordinal in
theorem _root_.Ordinal.boundedRec_eq {l} {C} (H o) :
    @boundedRec l C H o = H o (fun o' ↦ @boundedRec l C H o') := by
  rcases o with ⟨o, ho⟩
  unfold boundedRec
  rw [WellFounded.fix_eq]
  congr 1

open _root_.Ordinal in
/-- There doesn't exist a chain of subsets of `S` of length longer than `#S`. -/
theorem _root_.Ordinal.not_exists_ssubset_chain_lift {α : Type u} {S : Set α} {ℓ : Ordinal.{v}}
    (hℓ : IsSuccLimit ℓ)
    (h : Cardinal.lift.{v, u} #S < Cardinal.lift.{u, v} ℓ.card) :
    ¬ ∃ f : Iio ℓ → Set α, (∀ o, f o ⊆ S) ∧ (∀ o p, o < p → f p ⊂ f o) := by
  rintro ⟨f, hf⟩
  have hsub : ∀ (o p : ↑(Iio ℓ)), o ≤ p → f p ⊆ f o := by
    intro o p h
    rcases h.lt_or_eq with h' | h'
    · exact (hf.2 _ _ h').subset
    · rw [h']
  suffices g : Iio ℓ ↪ S by
    have hle := lift_mk_le'.mpr ⟨g⟩
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift] at hle
    have aux1 : Cardinal.lift.{v + 1, u} #↑S =
        Cardinal.lift.{v + 1} (Cardinal.lift.{v, u} #↑S) :=
      (Cardinal.lift_lift _).symm
    have aux2 : Cardinal.lift.{max (v + 1) u, v} ℓ.card =
        Cardinal.lift.{v + 1} (Cardinal.lift.{u, v} ℓ.card) :=
      (Cardinal.lift_lift _).symm
    rw [aux1, aux2, Cardinal.lift_le] at hle
    exact (not_le_of_gt h) hle
  use fun i ↦ by
    have := trivial
    have := hf.2 i (succ i) (by
      change i.1 < (succ i).1
      rw [coe_succ_Iio hℓ.isSuccPrelimit]
      exact lt_succ _)
    let x := Classical.choose <| exists_of_ssubset this
    have xmemS : x ∈ S := hf.1 i (((exists_of_ssubset this).choose_spec).1)
    exact ⟨x, xmemS⟩
  intro i j
  simp only [Subtype.mk.injEq]
  intro h
  generalize_proofs _ pfi pfj at h
  have spec := Classical.choose_spec pfi
  have spec' := h ▸ Classical.choose_spec pfj
  set x := Classical.choose pfi
  refine ((lt_trichotomy i j).resolve_left ?_).resolve_right ?_
  · intro ho
    have : succ i ≤ j := succ_le_of_lt ho
    exact spec.2 <| hsub _ _ this spec'.1
  · intro ho
    have : succ j ≤ i := succ_le_of_lt ho
    exact spec'.2 <| hsub _ _ this spec.1

open _root_.Ordinal in
theorem _root_.Ordinal.mk_Iio_subtype {o : Ordinal} {p : Iio o} : #(Iio p) = #(Iio p.1) := by
  apply mk_congr
  let f : Iio p → Iio p.1 := fun ⟨x, h⟩ ↦ ⟨x, h⟩
  let g : Iio p.1 → Iio p := fun ⟨x, h⟩ ↦ ⟨⟨x,
    have : p.1 < o := p.2
    have := h.trans this
    this⟩, h⟩
  exact ⟨f, g, congrFun rfl, congrFun rfl⟩

open _root_.Ordinal in
theorem _root_.Ordinal.succ_pred_of_finite {o : Ordinal} (h : 0 < o) (h' : o < ω) : succ o.pred = o := by
  rw [succ_pred_eq_iff_not_isSuccPrelimit]
  intro ho
  exact (not_le_of_gt h')
    (omega0_le_of_isSuccLimit ⟨fun hm ↦ h.ne' hm.eq_bot, ho⟩)

end

end

/-! ### Upstream module `ErdosProblems/Erdos110/PCF/Background/Cofinality.lean` -/

section
/-!
Adapted from Y. Paz, `PCF-Theory` (Apache 2.0), and ported to Mathlib v4.33.0.
-/

open _root_.Cardinal _root_.Set

open _root_.Ordinal in
/-- A cofinality bound on a supremum, with the universe lifts stated on cardinals. -/
theorem _root_.Ordinal.iSup_lt_ord_lift' {ι : Type v} {f : ι → Ordinal.{u}} {c : Ordinal.{u}}
    (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} c.cof) : (∀ i, f i < c) → iSup f < c := by
  intro hf
  exact lift_iSup_lt_of_lt_cof (by simpa only [lift_cof] using hι) hf

open _root_.Ordinal in
theorem _root_.Ordinal.iSup_Iio_lt_ord {δ : Ordinal.{u}} {ℓ : Ordinal.{v}} {f : Iio ℓ → Ordinal.{u}}
    (hf : ∀ i, f i < δ) (hcard : Cardinal.lift.{u} ℓ.card < Cardinal.lift.{v} δ.cof) :
    iSup f < δ := by
  refine iSup_lt_ord_lift' ?_ hf
  · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift]
    have aux1 : Cardinal.lift.{max (v + 1) u, v} ℓ.card =
      Cardinal.lift.{v + 1} (Cardinal.lift.{u, v} ℓ.card) := (Cardinal.lift_lift _).symm
    have aux2 : Cardinal.lift.{v + 1, u} δ.cof =
      Cardinal.lift.{v + 1} (Cardinal.lift.{v, u} δ.cof) := (Cardinal.lift_lift _).symm
    rwa [aux1, aux2, Cardinal.lift_lt]

end

/-! ### Upstream module `ErdosProblems/Erdos110/PCF/Background/Topology.lean` -/

section
/-!
Adapted from Y. Paz, `PCF-Theory` (Apache 2.0), and ported to Mathlib v4.33.0.
-/

open _root_.Set Order _root_.Cardinal _root_.Filter
open scoped Set.Notation

section
local instance _root_.Ordinal.ordinalLT : LT Ordinal := Ordinal.partialOrder.toLT
local instance _root_.Ordinal.ordinalLE : LE Ordinal := Ordinal.partialOrder.toLE

-- Small.{u} → Small.{max u v} isn't properly synthed, so this instance is required.
instance {o : Ordinal.{u}} : Small.{max u v} (Iio o) := small_lift (Iio o)

/- Mathlib currently exposes several definitionally equal `LT`/`LE` projections for
ordinals.  These lemmas use the projection of `partialOrder`, while other order lemmas
may select a richer projection.  These
bridges make the intended coercions explicit and keep the port independent of instance
selection. -/
open _root_.Ordinal in
private theorem _root_.Ordinal.partial_lt_iff (a b : Ordinal) :
    (@LT.lt Ordinal Ordinal.partialOrder.toLT a b) ↔ a < b := Iff.rfl

open _root_.Ordinal in
private theorem _root_.Ordinal.partial_le_iff (a b : Ordinal) :
    (@LE.le Ordinal Ordinal.partialOrder.toLE a b) ↔ a ≤ b := Iff.rfl

open _root_.Ordinal in
private theorem _root_.Ordinal.lt_trans' {a b c : Ordinal} (hab : a < b) (hbc : b < c) : a < c := by
  apply (partial_lt_iff a c).mp
  exact @lt_trans Ordinal Ordinal.partialOrder.toPreorder a b c
    ((partial_lt_iff a b).mpr hab) ((partial_lt_iff b c).mpr hbc)

open _root_.Ordinal in
private theorem _root_.Ordinal.lt_trans_le' {a b c : Ordinal} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply (partial_lt_iff a c).mp
  exact @lt_of_lt_of_le Ordinal Ordinal.partialOrder.toPreorder a b c
    ((partial_lt_iff a b).mpr hab) ((partial_le_iff b c).mpr hbc)

open _root_.Ordinal in
/-- Accumulation in the ordinal order topology, expressed using intervals below the point. -/
theorem _root_.Ordinal.accPt_principal_iff (o : Ordinal) (S : Set Ordinal) :
    AccPt o (𝓟 S) ↔ o ≠ 0 ∧ ∀ p < o, (S ∩ Ioo p o).Nonempty := by
  simpa using (SuccOrder.accPt_principal (a := o) (s := S))

open _root_.Ordinal in
/-- Closedness in an initial segment is closure under accumulation points in that segment. -/
theorem _root_.Ordinal.isClosed_Iio_iff {S : Set Ordinal} {o : Ordinal} :
    IsClosed (Iio o ↓∩ S) ↔ ∀ p < o, AccPt p (𝓟 S) → p ∈ S := by
  simp [isClosed_iff_accPt, ← comap_principal,
    isOpen_Iio.isOpenEmbedding_subtypeVal.accPt_comap_iff]

open _root_.Ordinal in
theorem _root_.Ordinal.isAcc_iSup {o : Ordinal.{u}} {α : Iio o} (ho : IsSuccLimit o)
    (f : Iio o → Ordinal.{v})
    [Small.{v} (Iio o)] (hf : ∀ α β, α < β → f α < f β)
    {S : Set Ordinal} (hp : ∀ β, α < β → f β ∈ S) :
    AccPt (iSup f) (𝓟 S) := by
  let next : Iio o → Iio o := fun i ↦
    ⟨succ i.1, (partial_lt_iff _ _).mp
      (ho.isSuccPrelimit.succ_lt ((partial_lt_iff _ _).mpr i.2))⟩
  have next_gt (i : Iio o) : i < next i := by
    change i.1 < succ i.1
    exact (partial_lt_iff _ _).mp (lt_succ i.1)
  let : Nonempty (Iio o) := ⟨α⟩
  rw [accPt_principal_iff]
  constructor
  · have flt := hf (next α) (next (next α)) (next_gt (next α))
    have lesup := le_ciSup (f := f) _root_.Ordinal.bddAbove_of_small (next (next α))
    intro h
    have := h ▸ bot_lt_of_lt (lt_trans_le' flt lesup)
    exact not_lt_bot this
  · intro β hβ
    obtain ⟨γ, hγ⟩ := (lt_ciSup_iff _root_.Ordinal.bddAbove_of_small).mp hβ
    let m : Iio o := if α ≤ γ then γ else α
    have hαm : α ≤ m := by
      dsimp [m]
      split_ifs with h
      · exact h
      · exact le_rfl
    have hγm : γ ≤ m := by
      dsimp [m]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
    let δ : Iio o := next m
    use f δ
    constructor
    · exact hp δ (hαm.trans_lt (next_gt m))
    · constructor
      · exact _root_.Ordinal.lt_trans' hγ (hf _ _ (hγm.trans_lt (next_gt m)))
      · apply (lt_ciSup_iff _root_.Ordinal.bddAbove_of_small).mpr
        use next δ
        change f δ < f (next δ)
        exact hf _ _ (next_gt δ)

open _root_.Ordinal in
theorem _root_.Ordinal.mk_derivedSet_le (S : Set Ordinal) : #(derivedSet S) ≤ #S := by
  classical
  by_cases hS : S.Finite
  · exact mk_le_mk_of_subset <| (isClosed_iff_derivedSet_subset _).mp hS.isClosed
  /- `f` sends each accumulation point of `S` to the smallest element of `S` above it,
  if it exists. This is an injection from the accumulation points to `Option S`. -/
  let f : derivedSet S → Option S := fun δ ↦ if h : (S ∩ Ioi δ).Nonempty then
    some ⟨sInf (S ∩ Ioi δ.1), inter_subset_left (csInf_mem h)⟩
    else none
  suffices hf : Function.Injective f by
    convert mk_le_of_injective hf using 1
    rw [mk_option]
    refine (add_one_of_aleph0_le ?_).symm
    exact infinite_iff.mp (infinite_coe_iff.mpr hS)
  intro a b hab
  by_cases hemp : ¬(S ∩ Ioi a.1).Nonempty ∨ ¬(S ∩ Ioi b.1).Nonempty
  · have hnone : ¬(S ∩ Ioi a.1).Nonempty ∧ ¬(S ∩ Ioi b.1).Nonempty := by
      rcases hemp with ha | hb
      · refine ⟨ha, ?_⟩
        by_contra hb
        unfold f at hab
        simp [ha, hb] at hab
      · refine ⟨?_, hb⟩
        by_contra ha
        unfold f at hab
        simp [ha, hb] at hab
    apply Subtype.ext
    apply le_antisymm
    · apply not_lt.mp
      intro hba
      obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp a.2).2 b.1 hba
      exact hnone.2 ⟨x, ⟨hx.1, hx.2.1⟩⟩
    · apply not_lt.mp
      intro hab'
      obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp b.2).2 a.1 hab'
      exact hnone.1 ⟨x, ⟨hx.1, hx.2.1⟩⟩
  push Not at hemp
  unfold f at hab
  rw [dif_pos hemp.1, dif_pos hemp.2, Option.some_inj] at hab
  have hsInf : sInf (S ∩ Ioi a.1) = sInf (S ∩ Ioi b.1) :=
    congrArg Subtype.val hab
  have hnab : ¬ a.1 < b.1 := by
    intro altb
    have blt : b.1 ≤ sInf (S ∩ Ioi b.1) :=
      le_csInf hemp.2 fun _ ⟨_, h⟩ ↦ h.le
    have ltb : sInf (S ∩ Ioi a.1) < b.1 := by
      obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp b.2).2 a.1 altb
      exact csInf_lt_of_lt (a := x) (OrderBot.bddBelow _) ⟨hx.1, hx.2.1⟩ hx.2.2
    have : sInf (S ∩ Ioi b.1) < b.1 := hsInf ▸ ltb
    exact (not_lt_of_ge blt) this
  have hnba : ¬ b.1 < a.1 := by
    intro blta
    have alt : a.1 ≤ sInf (S ∩ Ioi a.1) :=
      le_csInf hemp.1 fun _ ⟨_, h⟩ ↦ h.le
    have lta : sInf (S ∩ Ioi b.1) < a.1 := by
      obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp a.2).2 b.1 blta
      exact csInf_lt_of_lt (a := x) (OrderBot.bddBelow _) ⟨hx.1, hx.2.1⟩ hx.2.2
    have : sInf (S ∩ Ioi a.1) < a.1 := hsInf.symm ▸ lta
    exact (not_lt_of_ge alt) this
  apply Subtype.ext
  exact le_antisymm (not_lt.mp hnba) (not_lt.mp hnab)

open _root_.Ordinal in
theorem _root_.Ordinal.isClosedBelow_derivedSet {S : Set Ordinal} :
    ∀ o, IsClosed (Iio o ↓∩ (S ∪ derivedSet S)) := fun o ↦ by
  rw [isClosed_Iio_iff]
  intro p plto pacc
  right
  apply (accPt_principal_iff _ _).mpr
  refine ⟨pacc.isSuccLimit.pos.ne.symm, ?_⟩
  intro q qltp
  obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp pacc).2 q qltp
  rcases hx.1 with xs | xds
  · exact ⟨x, ⟨xs, hx.2⟩⟩
  · obtain ⟨y, hy⟩ := (SuccOrder.accPt_principal.mp xds).2 q hx.2.1
    exact ⟨y, ⟨hy.1, ⟨hy.2.1, hy.2.2.trans hx.2.2⟩⟩⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos110/PCF/Background/Club.lean` -/

/-!
Adapted from Y. Paz, `PCF-Theory` (Apache 2.0), and ported to Mathlib v4.33.0.
-/

/-!
# Club and stationary sets

This file sets up the basic theory of clubs (closed and unbounded sets) and stationary sets.

## Main definitions

* `Ordinal.IsClosed`: A set of ordinals `S` is closed in `o` if `S ⊆ Iio o`
  and `S` contains every `x < o` such that `AccPt x (𝓟 S)`.
* `Ordinal.IsClub`: A set of ordinals `S` is a club in `o` if
  it is closed in `o` and unbounded in `o`.

## Main results

* `isClub_sInter`: The intersection of fewer than `o.cof` clubs in `o` is a club in `o`.
-/

noncomputable section

open _root_.Cardinal _root_.Set Order _root_.Filter
open scoped Set.Notation

section
open _root_.Ordinal

-- Match the order projections used by the ordinal topology lemmas.
local instance _root_.Ordinal.clubOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
local instance _root_.Ordinal.clubOrdinalLE : LE Ordinal := Ordinal.partialOrder.toLE

open _root_.Ordinal in
/-- A set of ordinals is a club below an ordinal if it is closed and unbounded in it. -/
def _root_.Ordinal.IsClub (C : Set Ordinal) (o : Ordinal) : Prop :=
  IsClosed (Iio o ↓∩ C) ∧ AccPt o (𝓟 C)

open _root_.Ordinal in
structure _root_.Ordinal.Club (α : Ordinal) where
  carrier : Set Ordinal
  isClub : _root_.Ordinal.IsClub carrier α

instance {α : Ordinal} : SetLike (Club α) Ordinal where
  coe := Club.carrier
  coe_injective s t h := by cases s; cases t; congr

instance {α : Ordinal} : HasSubset (Club α) where
  Subset := fun C D ↦ C.carrier ⊆ D.carrier

instance {α : Ordinal} : HasSSubset (Club α) where
  SSubset := fun C D ↦ C.carrier ⊂ D.carrier

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.isAcc {C : Set Ordinal} {o : Ordinal} (h : _root_.Ordinal.IsClub C o) : AccPt o (𝓟 C) := h.2

open _root_.Ordinal in
theorem _root_.Ordinal.isClub_iff {C : Set Ordinal} {o : Ordinal} : _root_.Ordinal.IsClub C o
    ↔ ((∀ p < o, AccPt p (𝓟 C) → p ∈ C) ∧ (o ≠ 0 ∧ ∀ p < o, (C ∩ Ioo p o).Nonempty)) :=
  and_congr isClosed_Iio_iff (accPt_principal_iff _ _)

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.pos {C : Set Ordinal} {o : Ordinal} (h : _root_.Ordinal.IsClub C o) : 0 < o :=
  h.isAcc.isSuccLimit.pos

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.ne_zero {C : Set Ordinal} {o : Ordinal} {h : _root_.Ordinal.IsClub C o} : o ≠ 0 :=
  h.pos.ne.symm

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.mem_of_isAcc {C : Set Ordinal} {o p : Ordinal} (h : _root_.Ordinal.IsClub C o) (hp : p < o) :
    AccPt p (𝓟 C) → p ∈ C := (_root_.Ordinal.isClub_iff.mp h).1 _ hp

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.forall_lt {o : Ordinal} {S : Set Ordinal} (h : o.IsClub S) :
    ∀ p < o, (S ∩ Ioo p o).Nonempty := ((accPt_principal_iff _ _).mp h.isAcc).2

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.inter_Iio {C : Set Ordinal} {o : Ordinal} (h : _root_.Ordinal.IsClub C o) :
    _root_.Ordinal.IsClub (C ∩ Iio o) o := by
  apply _root_.Ordinal.isClub_iff.mpr
  constructor
  · exact fun p hpo hp ↦ ⟨h.mem_of_isAcc hpo (hp.mono (monotone_principal inter_subset_left)), hpo⟩
  · refine ⟨h.pos.ne.symm, fun p hpo ↦ ?_⟩
    convert (SuccOrder.accPt_principal.mp h.isAcc).2 _ hpo using 1
    ext; simp_all

open _root_.Ordinal in
theorem _root_.Ordinal.isClub_univ {α : Ordinal} (h : IsSuccLimit α) : _root_.Ordinal.IsClub Set.univ α := by
  refine _root_.Ordinal.isClub_iff.mpr ⟨?_, ?_, ?_⟩
  · exact fun _ _ _ ↦ mem_univ _
  · exact h.pos.ne.symm
  · exact fun p plt ↦ ⟨succ p, ⟨mem_univ _, ⟨lt_succ _, h.succ_lt plt⟩⟩⟩

open _root_.Ordinal in
def _root_.Ordinal.univ_club {α : Ordinal} (h : IsSuccLimit α) : Club α := ⟨Set.univ, isClub_univ h⟩

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.isClub_of_isAcc {α β : Ordinal} {C : Set Ordinal} (h : β < α) (hC : _root_.Ordinal.IsClub C α)
    (hacc : AccPt β (𝓟 C)) : _root_.Ordinal.IsClub C β := by
  refine _root_.Ordinal.isClub_iff.mpr ⟨?_, ?_, ?_⟩
  · exact fun p plt hp ↦ hC.mem_of_isAcc (plt.trans h) hp
  · exact hacc.isSuccLimit.pos.ne.symm
  · exact fun p hp ↦ (SuccOrder.accPt_principal.mp hacc).2 p hp

section ClubIntersection

variable {o : Ordinal.{u}} {S : Set (Set Ordinal)}
variable {ι : Type u} {f : ι → Set Ordinal}

open _root_.Ordinal in
/-- Given less than `o.cof` unbounded sets in `o` and some `q < o`, there is a `q < p < o`
  such that `Ioo q p` contains an element of every unbounded set. -/
theorem _root_.Ordinal.exists_above_of_lt_cof {p : Ordinal} (h : p < o) (hSemp : Nonempty S)
    (hSacc : ∀ U ∈ S, AccPt o (𝓟 U)) (hScard : #S < Cardinal.lift.{u + 1, u} o.cof) :
    ∃ q < o, p < q ∧ ∀ U ∈ S, (U ∩ Ioo p q).Nonempty := by
  rw [lift_cof] at hScard
  have oLim : IsSuccLimit o := hSemp.casesOn fun ⟨T, hT⟩ ↦ (hSacc T hT).isSuccLimit
  let f : ↑S → Ordinal := fun U ↦ _root_.Ordinal.lift.{u + 1, u} (sInf (U ∩ (Ioo p o)))
  have infMem : ∀ U : S, sInf (↑U ∩ Ioo p o) ∈ ↑U ∩ Ioo p o := fun U ↦
    csInf_mem ((SuccOrder.accPt_principal.mp (hSacc U.1 U.2)).2 _ h : (↑U ∩ Ioo p o).Nonempty)
  have flto : ∀ U : S, f U < _root_.Ordinal.lift.{u + 1, u} o := fun U ↦ by
    simp_all only [mem_inter_iff, mem_Ioo, _root_.Ordinal.lift_lt, f]
  set q := (iSup f) + 1 with qdef
  have qlto : q < _root_.Ordinal.lift.{u + 1, u} o :=
    ((isSuccLimit_lift.{u + 1, u}).mpr oLim).succ_lt (iSup_lt_of_lt_cof hScard flto)
  rcases _root_.Ordinal.mem_range_lift_of_le qlto.le with ⟨q', hq'⟩
  use q', _root_.Ordinal.lift_lt.mp (hq' ▸ qlto)
  have fltq : ∀ U, f U < q := fun U ↦ by
    convert lt_of_le_of_lt (le_ciSup (by apply _root_.Ordinal.bddAbove_of_small) U) (qdef ▸ lt_add_one (iSup f))
  constructor <;> try constructor
  · rcases hSemp with ⟨U, hU⟩
    have pltf : _root_.Ordinal.lift.{u + 1, u} p < f ⟨U, hU⟩ :=
      _root_.Ordinal.lift_lt.mpr (mem_of_mem_inter_right (infMem ⟨U, hU⟩)).1
    have := lt_of_lt_of_le pltf (fltq ⟨U, hU⟩).le
    rwa [← hq', _root_.Ordinal.lift_lt] at this
  intro U hU
  specialize infMem ⟨U, hU⟩
  specialize fltq ⟨U, hU⟩
  have : f ⟨U, hU⟩ ∈ Ioo (lift.{u + 1, u} p) q := ⟨_root_.Ordinal.lift_lt.mpr infMem.2.1, fltq⟩
  rw [← hq'] at fltq
  rcases _root_.Ordinal.mem_range_lift_of_le fltq.le with ⟨fUdown, fUlift⟩
  use fUdown
  constructor
  · simp_all only [_root_.Ordinal.lift_inj, mem_inter_iff, f]
  · exact ⟨_root_.Ordinal.lift_lt.mp <| fUlift ▸ (this.1), _root_.Ordinal.lift_lt.mp (hq'.symm ▸ (fUlift ▸ this).2)⟩

open _root_.Ordinal in
/--
Given a limit ordinal `o` and a property on pairs of ordinals `P`, such that
for any `p < o` there is a `q < o` above `p` so that `P p q`, we can construct
an increasing `ω`-sequence below `o` that satisfies `P` between every 2 consecutive elements.
Additionaly, the sequence can begin arbitrarily high in `o`. That is, above any `r < o`.
-/
theorem _root_.Ordinal.exists_omega0_seq_succ_prop (_opos : 0 < o) {P : Ordinal → Ordinal → Prop}
    (hP : ∀ p : Iio o, ∃ q, (p < q ∧ P p q)) (r : Iio o) : ∃ f : (Iio ω) → Iio o,
    (∀ i, P (f i) (f (succ i))) ∧ (∀ i j, (i < j) → f i < f j)
    ∧ r < f ⟨0, omega0_pos⟩ := by
  let step : Iio o → Iio o := fun p ↦ Classical.choose (hP p)
  let g : ℕ → Iio o := fun n ↦ Nat.rec (step r) (fun _ p ↦ step p) n
  have g_zero : g 0 = step r := rfl
  have g_succ (n : ℕ) : g (n + 1) = step (g n) := by
    simp [g]
  let f : Iio ω → Iio o := fun i ↦ g (relIso_nat_omega0.symm i)
  have symm_succ (i : Iio ω) :
      relIso_nat_omega0.symm (succ i) = Nat.succ (relIso_nat_omega0.symm i) := by
    have hmap := relIso_nat_omega0.map_succ (relIso_nat_omega0.symm i)
    rw [relIso_nat_omega0.apply_symm_apply] at hmap
    have h := congrArg relIso_nat_omega0.symm hmap
    simpa only [relIso_nat_omega0.symm_apply_apply, Order.succ_eq_add_one,
      Nat.succ_eq_add_one] using h.symm
  have f_succ (i : Iio ω) : f (succ i) = step (f i) := by
    change g (relIso_nat_omega0.symm (succ i)) = step (g (relIso_nat_omega0.symm i))
    rw [symm_succ, Nat.succ_eq_add_one, g_succ]
  use f
  constructor <;> try constructor
  · intro i
    rw [f_succ]
    exact (Classical.choose_spec (hP (f i))).2
  · have aux : ∀ i, f i < f (succ i) := fun i ↦ by
      rw [f_succ]
      exact (Classical.choose_spec (hP (f i))).1
    exact strictMono_of_succ_lt_omega0 f aux
  have symm_zero : relIso_nat_omega0.symm (⟨0, omega0_pos⟩ : Iio ω) = 0 := by
    apply relIso_nat_omega0.injective
    rw [relIso_nat_omega0.apply_symm_apply]
    rfl
  change r < g (relIso_nat_omega0.symm (⟨0, omega0_pos⟩ : Iio ω))
  rw [symm_zero, g_zero]
  exact (Classical.choose_spec (hP r)).1

open _root_.Ordinal in
/-- If between every 2 consecutive elements of a weakly increasing `δ`-sequence
  there is an element of `C`, and `δ` is a limit ordinal,
  then the supremum of the sequence is an accumulation point of `C`. -/
theorem _root_.Ordinal.isAcc_iSup_of_between {δ : Ordinal.{u}} (C : Set Ordinal) (δLim : IsSuccLimit δ)
    (s : Iio δ → Ordinal.{max u v}) (sInc : ∀ o, s o < s (succ o))
    (h : ∀ o, (C ∩ (Icc (s o) (s (succ o)))).Nonempty) :
    AccPt (iSup s) (𝓟 C) := by
  rw [accPt_principal_iff]
  constructor
  · rw [← pos_iff_ne_zero, Ordinal.lt_iSup_iff]
    have h1 : (1 : Ordinal) < δ := by
      simpa only [Order.succ_eq_add_one, zero_add] using δLim.succ_lt δLim.pos
    let z : Iio δ := ⟨0, δLim.pos⟩
    let one : Iio δ := ⟨1, h1⟩
    have hz : succ z = one := by
      apply Subtype.ext
      rw [coe_succ_Iio δLim.isSuccPrelimit]
      exact zero_add 1
    use one
    refine lt_of_le_of_lt (bot_le : (0 : Ordinal) ≤ s z) ?_
    simpa only [hz] using sInc z
  intro p hp
  rw [Ordinal.lt_iSup_iff] at hp
  obtain ⟨r, hr⟩ := hp
  obtain ⟨q, hq⟩ := h r
  use q
  refine ⟨hq.1, ⟨hr.trans_le hq.2.1, ?_⟩⟩
  rw [Ordinal.lt_iSup_iff]
  exact ⟨succ (succ r), hq.2.2.trans_lt (sInc (succ r))⟩

open _root_.Ordinal in
/--
The intersection of less than `o.cof` clubs in `o` is a club in `o`.
-/
theorem _root_.Ordinal.IsClub.sInter (hCof : ℵ₀ < o.cof) (hS : ∀ C ∈ S, _root_.Ordinal.IsClub C o) (hSemp : S.Nonempty)
    (Scard : #S < Cardinal.lift.{u + 1, u} o.cof) : _root_.Ordinal.IsClub (⋂₀ S) o := by
  refine ⟨?_, (accPt_principal_iff _ _).mpr ?_⟩
  · simpa only [preimage_sInter] using
      isClosed_biInter (fun C hC ↦ (hS C hC).1)
  have nonemptyS : Nonempty S := hSemp.to_subtype
  have oLim : IsSuccLimit o := (_root_.Ordinal.aleph0_le_cof_iff.trans _root_.Ordinal.one_lt_cof_iff).mp hCof.le
  use oLim.pos.ne.symm
  intro p plto
  let P : Ordinal → Ordinal → Prop := fun p q ↦ ∀ C ∈ S, (C ∩ Ioo p q).Nonempty
  have auxP : ∀ p : Iio o, ∃ q, p < q ∧ P p q := fun p ↦ by
    rcases exists_above_of_lt_cof p.2 nonemptyS (fun U hU ↦ (hS U hU).2) Scard with ⟨q, hq⟩
    use ⟨q, hq.1⟩, hq.2.1, hq.2.2
  rcases exists_omega0_seq_succ_prop.{u, u} oLim.pos auxP ⟨p, plto⟩ with ⟨f, hf⟩
  let sup := iSup (fun n ↦ (f n).1)
  use sup
  have suplt : sup < o := by
    apply iSup_Iio_lt_ord (fun n ↦ (f n).2)
    rwa [Cardinal.lift_id, Cardinal.lift_id, card_omega0]
  constructor
  · intro s hs
    apply (hS s hs).mem_of_isAcc suplt
    apply isAcc_iSup_of_between
    · exact isSuccLimit_omega0
    · intro n
      rw [@Subtype.coe_lt_coe]
      convert hf.2.1 n (succ n) ?_
      · apply Subtype.coe_lt_coe.mp
        rw [coe_succ_of_mem]
        · exact lt_succ n.1
        exact isSuccLimit_omega0.succ_lt n.2
    · intro n
      apply (hf.1 n s hs).mono
      exact inter_subset_inter_right _ Ioo_subset_Icc_self
  · constructor
    · rw [Ordinal.lt_iSup_iff]
      exact ⟨⟨0, omega0_pos⟩, hf.2.2⟩
    · exact suplt

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.iInter_lift {ι : Type v} {f : ι → Set Ordinal.{u}} [Nonempty ι] (hCof : ℵ₀ < o.cof)
    (hf : ∀ i, _root_.Ordinal.IsClub (f i) o) (ιCard : Cardinal.lift.{u} #ι < Cardinal.lift.{v} o.cof) :
    _root_.Ordinal.IsClub (⋂ i, f i) o := by
  refine _root_.Ordinal.IsClub.sInter (S := range f) hCof (fun y ⟨x, hx⟩ ↦ hx ▸ hf x) (range_nonempty f) ?_
  have := mk_range_le_lift (f := f)
  rw [← Cardinal.lift_lt.{_, max v (u + 1)}]
  have aux : Cardinal.lift.{max v (u + 1), u + 1} #↑(range f) =
      Cardinal.lift.{max v, u + 1} #↑(range f) := by
    simpa only [max_comm] using
      congrFun (@Cardinal.lift_umax.{u + 1, v}) #(range f)
  rw [aux]
  apply this.trans_lt
  convert lift_strictMono.{max u v, max (u + 1) v} ιCard
  · rw [Cardinal.lift_lift, Cardinal.lift_umax.{v, u + 1}]
  · rw [Cardinal.lift_lift, Cardinal.lift_lift]

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.inter {Ϟ : Ordinal.{u}} (hCof : ℵ₀ < Ϟ.cof) {C D : Set Ordinal}
    (hC : _root_.Ordinal.IsClub C Ϟ) (hD : _root_.Ordinal.IsClub D Ϟ) : _root_.Ordinal.IsClub (C ∩ D) Ϟ := by
  rw [← sInter_pair C D]
  refine _root_.Ordinal.IsClub.sInter hCof ?_ ⟨C, mem_insert C _⟩ ?_
  · simp_all
  · exact (Set.finite_singleton D).insert C |>.lt_aleph0 |>.trans
      (by simpa using Cardinal.lift_lt.2 hCof)

open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.iInter_Iio {Ϟ o : Ordinal.{u}} {p : Iio o} {f : Iio p → Set Ordinal}
    (hϞ : ℵ₀ < Ϟ.cof)
    (h : p.1.card < Ϟ.cof) (hf : ∀ x, _root_.Ordinal.IsClub (f x) Ϟ) : _root_.Ordinal.IsClub (⋂ α, f α) Ϟ := by
  by_cases h : 0 < p.1
  · have : Nonempty (Iio p) := ⟨⟨0, h.trans p.2⟩, h⟩
    apply IsClub.iInter_lift hϞ hf
    · rwa [mk_Iio_subtype, Cardinal.mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_lt]
  · have : IsEmpty (Iio p) := isEmpty_iff.mpr fun ⟨x, h'⟩ ↦
      have hp0 : p.1 = 0 := (eq_zero_or_pos p.1).resolve_right h
      have hx : x.1 < (0 : Ordinal) := by
        change x.1 < p.1 at h'
        simpa only [hp0] using h'
      (not_lt_of_ge (bot_le : (0 : Ordinal) ≤ x.1)) hx
    rw [iInter_of_empty]
    convert isClub_univ <| (_root_.Ordinal.aleph0_le_cof_iff.trans _root_.Ordinal.one_lt_cof_iff).mp hϞ.le

end ClubIntersection

/- Accumulation points of a club form a club. -/
open _root_.Ordinal in
theorem _root_.Ordinal.IsClub.derivedSet {α : Ordinal.{u}} {C : Set Ordinal} (hcof : ℵ₀ < α.cof) (h : _root_.Ordinal.IsClub C α) :
    _root_.Ordinal.IsClub (derivedSet C) α := by
  rw [_root_.Ordinal.isClub_iff]
  refine ⟨?_, h.ne_zero, ?_⟩
  · intro p pltα pacc
    change AccPt _ (𝓟 _)
    rw [accPt_principal_iff]
    refine ⟨pacc.isSuccLimit.pos.ne.symm, ?_⟩
    intro q qltp
    obtain ⟨x, hx⟩ := (SuccOrder.accPt_principal.mp pacc).2 q qltp
    exact ⟨x, ⟨h.mem_of_isAcc (hx.2.2.trans pltα) hx.1, hx.2⟩⟩
  · intro p pltα
    obtain ⟨f, hf⟩ := exists_omega0_seq_succ_prop.{_, 0} (bot_lt_of_lt pltα) (P := fun _ x ↦ x ∈ C)
      (fun p ↦ by
        obtain ⟨x, hx⟩ := h.forall_lt p p.2
        exact ⟨⟨x, hx.2.2⟩, ⟨hx.2.1, hx.1⟩⟩)
      ⟨p, pltα⟩
    use iSup (fun x ↦ f x)
    constructor
    · apply isAcc_iSup (o := ω) (α := ⟨0, omega0_pos⟩) isSuccLimit_omega0
      · exact hf.2.1
      · intro n h
        convert hf.1 ⟨_root_.Ordinal.pred n, (pred_le_self n.1).trans_lt n.2⟩
        rw [succ_Iio isSuccLimit_omega0.isSuccPrelimit]
        apply SetCoe.ext
        exact (succ_pred_of_finite (bot_lt_of_lt h) n.2).symm
    · constructor
      · exact (lt_ciSup_iff _root_.Ordinal.bddAbove_of_small).mpr ⟨⟨0, omega0_pos⟩, hf.2.2⟩
      · apply iSup_Iio_lt_ord (fun i ↦ (f i).2)
        rwa [card_omega0, lift_aleph0, Cardinal.lift_id']

open _root_.Ordinal in
theorem _root_.Ordinal.exists_unbounded_Iio_cof {α : Ordinal} (hlim : IsSuccLimit α) :
    ∃ S, S ⊆ Iio α ∧ AccPt α (𝓟 S) ∧ #S = Cardinal.lift.{u + 1, u} α.cof := by
  obtain ⟨S, hUnb, hCard⟩ := Order.exists_cof_eq (α := Iio α)
  use S
  constructor <;> try constructor
  · exact Subtype.coe_image_subset (Iio α) S
  · rw [accPt_principal_iff]
    refine ⟨hlim.pos.ne.symm, ?_⟩
    intro β βltα
    obtain ⟨x, hx⟩ := hUnb ⟨succ β, hlim.succ_lt βltα⟩
    exact ⟨x, ⟨⟨x, ⟨hx.1, rfl⟩⟩, ⟨succ_le_iff.mp hx.2, x.2⟩⟩⟩
  · rw [Cardinal.mk_image_eq Subtype.val_injective, hCard, Ordinal.cof_Iio]
    exact (lift_cof α).symm

open _root_.Ordinal in
theorem _root_.Ordinal.exists_club_card {o : Ordinal.{u}} (h : IsSuccLimit o) :
    ∃ C : Club o, #C = Cardinal.lift.{u + 1, u} o.cof := by
  obtain ⟨S, hS⟩ := exists_unbounded_Iio_cof h
  let C := S ∪ (derivedSet S)
  use ⟨C, ⟨isClosedBelow_derivedSet o, hS.2.1.mono (monotone_principal subset_union_left)⟩⟩
  apply (hS.2.2 ▸ mk_le_mk_of_subset subset_union_left).antisymm'
  calc
    #C ≤ #S + #(derivedSet S) := mk_union_le _ _
    _ ≤ #S + #S := by
      simpa [add_comm] using add_le_add_left (mk_derivedSet_le S) #S
    _ = max #S #S := add_eq_max <| by
      rw [hS.2.2, ← lift_aleph0.{u + 1, u}, Cardinal.lift_le]
      exact (_root_.Ordinal.aleph0_le_cof_iff.trans _root_.Ordinal.one_lt_cof_iff).mpr h
    _ = #S := max_self _
    _ = Cardinal.lift.{u + 1, u} o.cof := hS.2.2

open _root_.Ordinal in
/-- A set of ordinals is stationary below an ordinal if it intersects every club of it. -/
def _root_.Ordinal.IsStationary (S : Set Ordinal) (o : Ordinal) : Prop :=
  ∀ C, _root_.Ordinal.IsClub C o → (S ∩ C).Nonempty

open _root_.Ordinal in
theorem _root_.Ordinal.IsStationary.inter_Iio {o : Ordinal} {S : Set Ordinal} (hS : _root_.Ordinal.IsStationary S o) :
    _root_.Ordinal.IsStationary (S ∩ Iio o) o := by
  intro C hC
  convert hS _ hC.inter_Iio using 1
  rw [inter_comm C, inter_assoc]

open _root_.Ordinal in
theorem _root_.Ordinal.IsStationary.inter_isClub {o : Ordinal} {S C : Set Ordinal} (hS : _root_.Ordinal.IsStationary S o)
    (hC : _root_.Ordinal.IsClub C o) : (S ∩ C ∩ (Iio o)).Nonempty := by
  have := hS.inter_Iio C hC
  rwa [inter_assoc, inter_comm C, ← inter_assoc]

end

end

/-! ### Upstream module `ErdosProblems/Erdos110/PCF/ClubGuessing.lean` -/

/-!
Adapted from Y. Paz, `PCF-Theory` (Apache 2.0), and ported to Mathlib v4.33.0.
-/

/-
This file formalizes `theorem 2.17` in the chapter "Cardinal Arithmetic" in the "Handbook
of set theory."

For `δ` an ordinal, let `S ⊆ δ`, and `f : (α : S) → Club α` a function assigning a club
to each element of `S`.
Then `f` is said to be "club guessing" if for every club of `δ`, `C : Club δ`, there is some
`α ∈ S` such that `f α ⊆ C`. That is, `f` guesses `C` at `α`.

There are many existence results on club guessing sequences. The one we need is `theorem 2.17`:
  Let `Ϟ` be an ordinal and let `S` be a stationary set below `Ϟ`, such that every
  element of `S` has the same cofinality `κ`. Further assume `succ κ < Ϟ.cof`.
  Then there exists a club guessing sequence on `S`.

## definitions

* `IsClubGuessing {S} f γ` says `f : (α : S) → Club α` is a club guessing sequence for `γ`.
  Unlike in the typical definition, we don't assume `S ⊆ Iio γ`. This makes no mathematical
  difference but allows us to have `IsClubGuessing f γ` for many different `γ`.

## theorems

* `exists_isClubGuessing_of_cof_uncountable`: Let `Ϟ` be an ordinal and `S` stationary below
  `Ϟ`, such that `∀ α ∈ S, α.cof = κ`, for a constant `κ` satisfying `succ κ < Ϟ.cof`.
  Assume also that `ℵ₀ < κ`. Then there exists `f : (α : S) → Club α` that is club guessing
  below `Ϟ`.

The countable-cofinality version is separate and is not needed for the
uncountable-cofinality specialization used here.
-/

noncomputable section

open _root_.Cardinal Order _root_.Set _root_.Filter

section
local instance _root_.Ordinal.clubGuessingOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
open _root_.Ordinal in
def _root_.Ordinal.IsClubGuessing {S : Set Ordinal} (f : (α : S) → Club α) (γ : Ordinal) : Prop :=
  ∀ C : Club γ, ∃ δ, (f δ).carrier ⊆ C.carrier

open _root_.Ordinal in
theorem _root_.Ordinal.exists_club_of_not_isClubGuessing {S : Set Ordinal} {γ : Ordinal} (f : (α : S) → Club α)
    (h : ¬ IsClubGuessing f γ) : ∃ C : Club γ, ∀ δ, ¬ (f δ).carrier ⊆ C := by
  dsimp [IsClubGuessing] at h
  push Not at h
  exact h

open _root_.Ordinal in
class _root_.Ordinal.ClubGuessing.Assumptions where
  Ϟ : Ordinal.{u}
  κ : Cardinal.{u}
  hκ : ℵ₀ < κ
  hcof : succ κ < Ϟ.cof
  S : Set Ordinal.{u}
  hStat : _root_.Ordinal.IsStationary S Ϟ
  hSub : S ⊆ Iio Ϟ
  hS : ∀ α ∈ S, α.cof = κ
  hCont : ∀ f : (α : S) → Club.{u} α, ¬ IsClubGuessing f Ϟ

section
open Ordinal.ClubGuessing.Assumptions
variable [assumptions : _root_.Ordinal.ClubGuessing.Assumptions.{u}]

instance : Nonempty (Iio (succ κ).ord) := ⟨0,
  ord_zero ▸ (ord_lt_ord.mpr <| (aleph0_pos.trans hκ).trans (lt_succ κ))⟩

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.isLimit_of_mem_S {α : S} : IsSuccLimit α.1 :=
  (_root_.Ordinal.aleph0_le_cof_iff.trans _root_.Ordinal.one_lt_cof_iff).mp (hS α α.2 ▸ hκ).le

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.aleph0_lt_cof_Ϟ : ℵ₀ < Ϟ.cof := by
    calc
      ℵ₀ < κ := hκ
      _ < succ κ := lt_succ _
      _ < Ϟ.cof := hcof

/- We start by picking an arbitrary club of cardinality `κ` below each element of `S`. This
is out first attempt at a club guessing sequence. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.f : (α : S) → Club α := fun _ ↦ Classical.choose <| exists_club_card isLimit_of_mem_S

/- If `E` is a club that is not guessed by `f`, we can "force" `f` to guess `E` at every
point in `S` that is an accumulation point of `E`, by intersecting every `f α` with `E`.
This is the "restriction" of `f` to `E`. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.restrict (E : Club Ϟ) : (α : S) → Club α := by
  classical
  exact fun α ↦ if h : AccPt α.1 (𝓟 E) then
    ⟨(f α).1 ∩ E, _root_.Ordinal.IsClub.inter (hS α α.2 ▸ hκ) (f α).2 <|
      IsClub.isClub_of_isAcc (hSub α.2) E.2 h⟩
    else univ_club isLimit_of_mem_S

/- We assume there is no club guessing sequence, so `f ↾ E₀` is not club guessing. We choose
a club `E₁` that `f ↾ E₀` doesn't guess, and look at `f ↾ (E₀ ∩ E₁)`. Let `E₂` be a club this
function doesn't guess. Using `succ κ < Ϟ.cof`, we can do this `succ κ` many times. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.F : Iio (succ κ).ord → Club Ϟ := by
  refine @boundedRec (succ κ).ord (fun _ ↦ Club Ϟ) fun o ih ↦
    Classical.choose <| exists_club_of_not_isClubGuessing _
      ((hCont <| _root_.Ordinal.ClubGuessing.Assumptions.restrict ⟨⋂ α, ih α, ?_⟩))
  apply IsClub.iInter_Iio aleph0_lt_cof_Ϟ
  · exact (lt_ord.mp o.2).trans hcof
  · exact fun x ↦ (ih x).isClub

/- Prefix intersections of `F` for convenience. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.F' : Iio (succ κ).ord → Club Ϟ := fun δ ↦ ⟨⋂ α : Iio δ, F α,
  IsClub.iInter_Iio aleph0_lt_cof_Ϟ ((lt_ord.mp δ.2).trans hcof) fun x ↦ (F x).2⟩

/- Using `succ κ < Ϟ.cof` we can intersect all `E_α` for `α < succ κ`. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.E : Club Ϟ := ⟨⋂ α : Iio (succ κ).ord, F α, by
  apply IsClub.iInter_lift aleph0_lt_cof_Ϟ fun i ↦ (F i).2
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_lt, card_ord]
  exact hcof⟩

/- E is a club and `S` is stationary, so there is some `α ∈ S ∩ E'`. -/
open _root_.Ordinal in
def _root_.Ordinal.ClubGuessing.Assumptions.α : S := by
  have : Set.Nonempty _ := hStat.inter_isClub (E.2.derivedSet aleph0_lt_cof_Ϟ)
  exact ⟨Classical.choose this, (Classical.choose_spec this).1.1⟩

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.isAcc_α : AccPt α.1 (𝓟 E) := by
  unfold α
  generalize_proofs pf
  exact (Classical.choose_spec pf).1.2

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.isAcc_α_F' (β : Iio (succ κ).ord) : AccPt α.1 (𝓟 (F' β)) :=
  isAcc_α.mono (monotone_principal (by exact fun x hx y ⟨z, hz⟩ ↦ hx y ⟨z, hz⟩))

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.restrict_subset_α (β : Iio (succ κ).ord) : _root_.Ordinal.ClubGuessing.Assumptions.restrict (F' β) α ⊆ f α := by
  rw [_root_.Ordinal.ClubGuessing.Assumptions.restrict, dif_pos (isAcc_α_F' _)]
  exact inter_subset_left

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.restrict_subset_restrict {C D : Club Ϟ} (h : C ⊆ D) (ha : AccPt α.1 (𝓟 C)) :
    _root_.Ordinal.ClubGuessing.Assumptions.restrict C α ⊆ _root_.Ordinal.ClubGuessing.Assumptions.restrict D α := by
  unfold _root_.Ordinal.ClubGuessing.Assumptions.restrict
  rw [dif_pos ha, dif_pos (by exact ha.mono (monotone_principal h))]
  exact inter_subset_inter (fun _ H ↦ H) h

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.restrict_not_subset (β : Iio (succ κ).ord) :
    ¬ (_root_.Ordinal.ClubGuessing.Assumptions.restrict (F' β) α).carrier ⊆ (F β).carrier := by
  rw [F, boundedRec_eq]
  generalize_proofs _ _ _ pf
  exact Classical.choose_spec pf α

open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.restrict_subset {β γ : Iio (succ κ).ord} (h : β < γ) :
    (_root_.Ordinal.ClubGuessing.Assumptions.restrict (F' γ) α).carrier ⊆ (F β).carrier := by
  rw [_root_.Ordinal.ClubGuessing.Assumptions.restrict, dif_pos (isAcc_α_F' γ)]
  refine inter_subset_right.trans ?_
  intro x xmem
  exact xmem (F β).carrier ⟨⟨β, h⟩, rfl⟩

/- At each of the `succ κ` steps, when we chose a club `C` that is not guessed so far,
we shrunk the club we started with below `α`, `f α`.
In fact we shrunk the club below every element of `S ∩ C'`, because no club guessed `C`.
 -/
open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.restrict_ssubset_restrict {β γ : Iio (succ κ).ord} (h : β < γ) :
    _root_.Ordinal.ClubGuessing.Assumptions.restrict (F' γ) α ⊂ _root_.Ordinal.ClubGuessing.Assumptions.restrict (F' β) α := by
  change (_root_.Ordinal.ClubGuessing.Assumptions.restrict (F' γ) α).carrier ⊂ (_root_.Ordinal.ClubGuessing.Assumptions.restrict (F' β) α).carrier
  rw [ssubset_iff_subset_ne]
  constructor
  · apply restrict_subset_restrict
    · exact fun x hx s ⟨z, hz⟩ ↦ hx s ⟨⟨z.1, z.2.trans h⟩, hz⟩
    · exact isAcc_α_F' _
  · exact fun heq ↦ restrict_not_subset β (heq ▸ (restrict_subset h))

/- `f α` has cardinality `κ`, but we removed elements from it `succ κ` many times. -/
open _root_.Ordinal in
theorem _root_.Ordinal.ClubGuessing.Assumptions.contradiction : False := by
  have : Cardinal.lift.{u, u + 1} #(f α).carrier
      < Cardinal.lift.{u + 1, u} (succ κ).ord.card := by
    have : #↑(f α).carrier = Cardinal.lift.{u + 1, u} κ := by
      calc
        #↑(f α).carrier = Cardinal.lift.{u + 1, u} α.1.cof := by
          change #(f α) = Cardinal.lift.{u + 1, u} α.1.cof
          simpa only [f] using
            (Classical.choose_spec (exists_club_card (isLimit_of_mem_S (α := α))))
        _ = Cardinal.lift.{u + 1, u} κ :=
          congrArg (Cardinal.lift.{u + 1, u}) (hS α α.2)
    rw [card_ord, this, Cardinal.lift_lift, Cardinal.lift_lt]
    exact lt_succ κ
  apply not_exists_ssubset_chain_lift (isSuccLimit_ord (hκ.trans (lt_succ κ)).le) this
  use fun x ↦ _root_.Ordinal.ClubGuessing.Assumptions.restrict (F' x) α
  constructor
  · exact restrict_subset_α
  · exact fun β γ ↦ restrict_ssubset_restrict

end
open _root_.Ordinal in
/-- Club guessing when the common cofinality is uncountable. -/
theorem _root_.Ordinal.exists_isClubGuessing_of_cof_uncountable {Ϟ : Ordinal} {κ : Cardinal} (hκ : ℵ₀ < κ)
    (hcof : succ κ < Ϟ.cof) {S : Set Ordinal} (hStat : _root_.Ordinal.IsStationary S Ϟ)
    (hS : ∀ α ∈ S, α.cof = κ) : ∃ f : (α : S) → Club α, IsClubGuessing f Ϟ := by
  classical
  by_contra! h
  have : ClubGuessing.Assumptions := ⟨Ϟ, κ, hκ, hcof, S ∩ Iio Ϟ, hStat.inter_Iio,
    inter_subset_right, (fun _ ⟨h, _⟩ ↦ hS _ h), ?_⟩
  · exact ClubGuessing.Assumptions.contradiction
  · intro f hf
    let g : (α : S) → (Club α) := fun α ↦ if hα : α.1 ∈ (Iio Ϟ) then (f ⟨α.1, ⟨α.2, hα⟩⟩) else
      univ_club ((_root_.Ordinal.aleph0_le_cof_iff.trans _root_.Ordinal.one_lt_cof_iff).mp (hS α α.2 ▸ hκ).le)
    refine h g fun C ↦ ?_
    obtain ⟨δ, hδ⟩ := hf ⟨C.1 ∩ Iio Ϟ, C.2.inter_Iio⟩
    use ⟨δ.1, δ.2.1⟩
    unfold g
    rw [dif_pos δ.2.2]
    exact hδ.trans inter_subset_left

end

end

/-! ### Upstream module `ErdosProblems/Erdos110/Stationary.lean` -/

/-!
# A stationary cofinality slice for Erdős Problem 110

The club-guessing theorem imported above is formulated for uncountable
cofinality.  We therefore use the harmless variant of Lambie-Hanson's
construction with heights in `S^λ_κ`, where `κ = ℵ₁` and
`λ = κ⁺⁺ = ℵ₃`.
-/

noncomputable section

open _root_.Cardinal _root_.Set Order

namespace Height

open _root_.Ordinal

-- Match the order projections used by the ordinal club API.
local instance stationaryOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
/-- The common cofinality of the height ordinals. -/
abbrev kappa : Cardinal.{0} := succ ℵ₀

/-- The ambient regular cardinal.  There is one full cardinal between `kappa`
and `lambda`, as required by Shelah's club-guessing theorem. -/
abbrev lambda : Cardinal.{0} := succ (succ kappa)

/-- Ordinals below `lambda` having cofinality `kappa`. -/
def S : Set Ordinal.{0} := {a | a < lambda.ord ∧ a.cof = kappa}

theorem regular_kappa : kappa.IsRegular :=
  isRegular_succ le_rfl

theorem aleph0_lt_kappa : ℵ₀ < kappa := lt_succ _

theorem regular_lambda : lambda.IsRegular :=
  isRegular_succ
    (regular_kappa.aleph0_le.trans (le_succ kappa))

theorem kappa_lt_lambda : kappa < lambda :=
  (lt_succ _).trans (lt_succ _)

theorem succ_kappa_lt_cof_lambda : succ kappa < lambda.ord.cof := by
  rw [regular_lambda.cof_ord]
  exact lt_succ _

/-- The first chosen point of `C` strictly above `p`. -/
private def clubNext (C : Ordinal.Club lambda.ord) (p : Set.Iio lambda.ord) :
    Set.Iio lambda.ord :=
  ⟨Classical.choose (C.isClub.forall_lt p.1 p.2),
    (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).2.2⟩

private theorem clubNext_mem (C : Ordinal.Club lambda.ord)
    (p : Set.Iio lambda.ord) : (clubNext C p).1 ∈ C :=
  (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).1

private theorem clubNext_above (C : Ordinal.Club lambda.ord)
    (p : Set.Iio lambda.ord) : p.1 < (clubNext C p).1 :=
  (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).2.1

/-- Recursively choose points of a club, always above all earlier chosen
points. -/
private def clubSeq (C : Ordinal.Club lambda.ord) :
    Set.Iio kappa.ord → Set.Iio lambda.ord := by
  refine @Ordinal.boundedRec kappa.ord (fun _ ↦ Set.Iio lambda.ord) (fun i ih ↦ ?_)
  let p : Ordinal := ⨆ j, (ih j).1
  have hp : p < lambda.ord := by
    apply Ordinal.iSup_lt_ord_lift'
      (ι := Set.Iio i) (f := fun j ↦ (ih j).1)
    · rw [Ordinal.mk_Iio_subtype, Cardinal.mk_Iio_ordinal,
        Cardinal.lift_lift, regular_lambda.cof_ord, Cardinal.lift_lt]
      exact (Cardinal.lt_ord.mp i.2).trans kappa_lt_lambda
    · exact fun j ↦ (ih j).2
  exact clubNext C ⟨p, hp⟩

private theorem clubSeq_mem (C : Ordinal.Club lambda.ord) (i : Set.Iio kappa.ord) :
    (clubSeq C i).1 ∈ C := by
  rw [clubSeq, Ordinal.boundedRec_eq]
  exact clubNext_mem C _

private theorem clubSeq_above (C : Ordinal.Club lambda.ord) (i : Set.Iio kappa.ord) :
    (⨆ j : Set.Iio i, (clubSeq C j).1) < (clubSeq C i).1 := by
  rw [clubSeq, Ordinal.boundedRec_eq]
  exact clubNext_above C _

private theorem clubSeq_strictMono (C : Ordinal.Club lambda.ord) :
    StrictMono (fun i ↦ (clubSeq C i).1) := by
  intro i j hij
  refine lt_of_le_of_lt ?_ (clubSeq_above C j)
  exact le_ciSup (f := fun x : Set.Iio j ↦ (clubSeq C x).1)
    bddAbove_of_small ⟨i, hij⟩

private theorem clubSeq_sup_lt (C : Ordinal.Club lambda.ord) :
    (⨆ i, (clubSeq C i).1) < lambda.ord := by
  apply Ordinal.iSup_lt_ord_lift'
    (ι := Set.Iio kappa.ord) (f := fun i ↦ (clubSeq C i).1)
  · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.card_ord,
      regular_lambda.cof_ord, Cardinal.lift_lt]
    exact kappa_lt_lambda
  · exact fun i ↦ (clubSeq C i).2

private theorem clubSeq_sup_cof (C : Ordinal.Club lambda.ord) :
    (⨆ i, (clubSeq C i).1).cof = kappa := by
  simpa only [regular_kappa.cof_ord] using
    Ordinal.cof_iSup_Iio (clubSeq_strictMono C)
      (Cardinal.isSuccLimit_ord regular_kappa.aleph0_le).isSuccPrelimit

private theorem clubSeq_sup_mem (C : Ordinal.Club lambda.ord) :
    (⨆ i, (clubSeq C i).1) ∈ C := by
  apply C.isClub.mem_of_isAcc (clubSeq_sup_lt C)
  let z : Set.Iio kappa.ord := ⟨0, regular_kappa.ord_pos⟩
  apply Ordinal.isAcc_iSup (o := kappa.ord) (α := z)
    (Cardinal.isSuccLimit_ord regular_kappa.aleph0_le)
    (fun i ↦ (clubSeq C i).1)
  · exact fun i j hij ↦ clubSeq_strictMono C hij
  · exact fun i _ ↦ clubSeq_mem C i

/-- The standard cofinality slice `S^λ_κ` is stationary. -/
theorem stationary : Ordinal.IsStationary S lambda.ord := by
  intro C hC
  let D : Ordinal.Club lambda.ord := ⟨C, hC⟩
  refine ⟨⨆ i, (clubSeq D i).1, ?_, clubSeq_sup_mem D⟩
  exact ⟨clubSeq_sup_lt D, clubSeq_sup_cof D⟩

/-- A club-guessing sequence on the height set used by the construction. -/
theorem exists_clubGuessing :
    ∃ C : (a : S) → Ordinal.Club a.1,
      Ordinal.IsClubGuessing C lambda.ord :=
  Ordinal.exists_isClubGuessing_of_cof_uncountable aleph0_lt_kappa
    succ_kappa_lt_cof_lambda stationary (fun _ ha ↦ ha.2)

end Height
end
/-! ### Upstream module `ErdosProblems/Erdos110/Ladder.lean` -/

/-!
# Club ladders and the countable-cell lemma

This file turns each club supplied by club guessing into a chosen increasing
`kappa`-sequence and proves the countable partition argument used in the
diagonal coloring contradiction.
-/

noncomputable section

open _root_.Cardinal _root_.Set Order

namespace Height

open _root_.Ordinal

local instance ladderOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
private def nextInClub {a : Ordinal} (C : Ordinal.Club a) (p : Set.Iio a) :
    Set.Iio a :=
  ⟨Classical.choose (C.isClub.forall_lt p.1 p.2),
    (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).2.2⟩

private theorem nextInClub_mem {a : Ordinal} (C : Ordinal.Club a)
    (p : Set.Iio a) : (nextInClub C p).1 ∈ C :=
  (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).1

private theorem nextInClub_above {a : Ordinal} (C : Ordinal.Club a)
    (p : Set.Iio a) : p.1 < (nextInClub C p).1 :=
  (Classical.choose_spec (C.isClub.forall_lt p.1 p.2)).2.1

/-- A chosen increasing cofinal-length sequence through the club at `a`. -/
def ladder (C : (a : S) → Ordinal.Club a.1) (a : S) :
    Set.Iio kappa.ord → Set.Iio a.1 := by
  refine @Ordinal.boundedRec kappa.ord (fun _ ↦ Set.Iio a.1) (fun i ih ↦ ?_)
  let p : Ordinal := ⨆ j, (ih j).1
  have hp : p < a.1 := by
    apply Ordinal.iSup_lt_ord_lift'
      (ι := Set.Iio i) (f := fun j ↦ (ih j).1)
    · rw [Ordinal.mk_Iio_subtype, Cardinal.mk_Iio_ordinal,
        Cardinal.lift_lift, a.2.2, Cardinal.lift_lt]
      exact Cardinal.lt_ord.mp i.2
    · exact fun j ↦ (ih j).2
  exact nextInClub (C a) ⟨p, hp⟩

theorem ladder_mem (C : (a : S) → Ordinal.Club a.1) (a : S)
    (i : Set.Iio kappa.ord) : (ladder C a i).1 ∈ C a := by
  rw [ladder, Ordinal.boundedRec_eq]
  exact nextInClub_mem (C a) _

theorem ladder_above (C : (a : S) → Ordinal.Club a.1) (a : S)
    (i : Set.Iio kappa.ord) :
    (⨆ j : Set.Iio i, (ladder C a j).1) < (ladder C a i).1 := by
  rw [ladder, Ordinal.boundedRec_eq]
  exact nextInClub_above (C a) _

theorem ladder_strictMono (C : (a : S) → Ordinal.Club a.1) (a : S) :
    StrictMono (fun i ↦ (ladder C a i).1) := by
  intro i j hij
  refine lt_of_le_of_lt ?_ (ladder_above C a j)
  exact le_ciSup (f := fun x : Set.Iio j ↦ (ladder C a x).1)
    bddAbove_of_small ⟨i, hij⟩

/-- Every natural number is an index below `kappa = aleph_1`. -/
def natIndex (n : ℕ) : Set.Iio kappa.ord := ⟨n, by
  change (n : Ordinal) < kappa.ord
  rw [Cardinal.lt_ord]
  rw [Ordinal.card_nat]
  exact (Cardinal.natCast_lt_aleph0 (n := n)).trans aleph0_lt_kappa⟩

/-- The `n`-th selected point of the club ladder at `a`. -/
def point (C : (a : S) → Ordinal.Club a.1) (a : S) (n : ℕ) : Ordinal :=
  (ladder C a (natIndex n)).1

theorem point_lt_height (C : (a : S) → Ordinal.Club a.1) (a : S) (n : ℕ) :
    point C a n < a.1 :=
  (ladder C a (natIndex n)).2

theorem point_mem (C : (a : S) → Ordinal.Club a.1) (a : S) (n : ℕ) :
    point C a n ∈ C a :=
  ladder_mem C a (natIndex n)

theorem point_strictMono (C : (a : S) → Ordinal.Club a.1) (a : S) :
    StrictMono (point C a) := by
  intro m n hmn
  apply ladder_strictMono C a
  change (m : Ordinal) < (n : Ordinal)
  exact_mod_cast hmn

/-- Some cell of every countable partition retains the club-guessing
property. -/
theorem exists_guessing_color
    (C : (a : S) → Ordinal.Club a.1)
    (hC : Ordinal.IsClubGuessing C lambda.ord) (color : S → ℕ) :
    ∃ k : ℕ, ∀ D : Ordinal.Club lambda.ord,
      ∃ a : S, color a = k ∧ (C a).carrier ⊆ D.carrier := by
  by_contra! h
  choose D hD using h
  let E : Ordinal.Club lambda.ord :=
    ⟨⋂ k : ℕ, (D k).carrier, by
      apply Ordinal.IsClub.iInter_lift
        (by rw [regular_lambda.cof_ord]; exact aleph0_lt_kappa.trans kappa_lt_lambda)
        (fun k ↦ (D k).isClub)
      simpa only [Cardinal.mk_nat, regular_lambda.cof_ord,
        Cardinal.lift_id] using aleph0_lt_kappa.trans kappa_lt_lambda⟩
  obtain ⟨a, ha⟩ := hC E
  exact hD (color a) a rfl (ha.trans (Set.iInter_subset (fun k ↦ (D k).carrier) (color a)))

end Height
end
/-! ### Upstream module `ErdosProblems/Erdos110/Closure.lean` -/

/-!
# Clubs closed under countably many finite-arity Skolem functions

The elementary-submodel argument in Lambie-Hanson's type-realization lemma
only uses closure under countably many explicitly selected witnesses.  This
file proves the precise closure-club statement directly.
-/

noncomputable section

open _root_.Cardinal _root_.Set Order

namespace Height

local instance closureOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
local instance closureOrdinalLE : LE Ordinal := Ordinal.partialOrder.toLE

/-- Regard a finite list below `b` as a list below the ambient `lambda`. -/
private def liftList (b : Set.Iio lambda.ord) (xs : List (Set.Iio b.1)) :
    List (Set.Iio lambda.ord) :=
  xs.map fun x ↦ ⟨x.1, Set.mem_Iio.mpr (x.2.trans b.2)⟩

/-- Lower a list whose entries are all below `b`. -/
private def lowerList (b : Set.Iio lambda.ord) :
    (xs : List (Set.Iio lambda.ord)) →
      (∀ x ∈ xs, x.1 < b.1) → List (Set.Iio b.1)
  | [], _ => []
  | x :: xs, h =>
      ⟨x.1, by
        exact Set.mem_Iio.mpr (h x (by simp))⟩ ::
        lowerList b xs (fun y hy ↦ h y (by simp [hy]))

private theorem liftList_lowerList (b : Set.Iio lambda.ord)
    (xs : List (Set.Iio lambda.ord)) (h : ∀ x ∈ xs, x.1 < b.1) :
    liftList b (lowerList b xs h) = xs := by
  induction xs with
  | nil => simp [lowerList, liftList]
  | cons x xs ih =>
      simp only [lowerList, liftList, List.map_cons]
      apply congrArg₂ List.cons
      · exact Subtype.ext (by rfl)
      · change liftList b (lowerList b xs _) = xs
        exact ih (fun y hy ↦ h y (by simp [hy]))

/-- The supremum of all values of `F` on finite lists below `b`, with a
successor added so that it strictly dominates every such value. -/
private def outputSup
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (b : Set.Iio lambda.ord) : Ordinal :=
  ⨆ xs : List (Set.Iio b.1), ⨆ k : ℕ, (F k (liftList b xs)).1 + 1

private theorem outputSup_lt
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (b : Set.Iio lambda.ord) : outputSup F b < lambda.ord := by
  apply Ordinal.iSup_lt_ord_lift'
    (ι := List (Set.Iio b.1))
    (f := fun xs ↦ ⨆ k : ℕ, (F k (liftList b xs)).1 + 1)
  · rw [regular_lambda.cof_ord]
    refine (Cardinal.lift_le.2 (Cardinal.mk_list_le_max _)).trans_lt ?_
    rw [Cardinal.lift_max]
    apply max_lt
    · simpa only [Cardinal.lift_aleph0] using
        (Cardinal.lift_lt.{0, 1}.2
          (aleph0_lt_kappa.trans kappa_lt_lambda))
    · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_lt]
      exact Cardinal.lt_ord.mp b.2
  · intro xs
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [regular_lambda.cof_ord, Cardinal.mk_nat]
      exact aleph0_lt_kappa.trans kappa_lt_lambda
    · intro k
      exact (Cardinal.isSuccLimit_ord regular_lambda.aleph0_le).succ_lt
        (F k (liftList b xs)).2

/-- One closure step, strictly above `b` and above every relevant value of
`F` on parameters below `b`. -/
private def closeStep
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (b : Set.Iio lambda.ord) : Set.Iio lambda.ord :=
  ⟨max (b.1 + 1) (outputSup F b + 1), by
    change max (b.1 + 1) (outputSup F b + 1) < lambda.ord
    apply max_lt
    · exact (Cardinal.isSuccLimit_ord regular_lambda.aleph0_le).succ_lt b.2
    · exact (Cardinal.isSuccLimit_ord regular_lambda.aleph0_le).succ_lt
        (outputSup_lt F b)⟩

private theorem lt_closeStep
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (b : Set.Iio lambda.ord) : b.1 < (closeStep F b).1 := by
  exact (lt_add_one b.1).trans_le (le_max_left _ _)

private theorem value_lt_closeStep
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (b : Set.Iio lambda.ord) (k : ℕ) (xs : List (Set.Iio lambda.ord))
    (hxs : ∀ x ∈ xs, x.1 < b.1) :
    (F k xs).1 < (closeStep F b).1 := by
  let ys := lowerList b xs hxs
  have hEq : liftList b ys = xs := liftList_lowerList b xs hxs
  have hleInner : (F k (liftList b ys)).1 + 1 ≤
      (⨆ j : ℕ, (F j (liftList b ys)).1 + 1) :=
    le_ciSup Ordinal.bddAbove_of_small k
  have hleOuter : (⨆ j : ℕ, (F j (liftList b ys)).1 + 1) ≤
      outputSup F b :=
    le_ciSup Ordinal.bddAbove_of_small ys
  rw [← hEq]
  exact ((lt_add_one _).trans_le (hleInner.trans hleOuter)).trans
    ((lt_add_one _).trans_le (le_max_right _ _))

/-- The countable closure iteration starting at `p`. -/
private def closeIter
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (p : Set.Iio lambda.ord) : ℕ → Set.Iio lambda.ord
  | 0 => p
  | n + 1 => closeStep F (closeIter F p n)

private theorem closeIter_succ
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (p : Set.Iio lambda.ord) (n : ℕ) :
    closeIter F p (n + 1) = closeStep F (closeIter F p n) := rfl

private theorem closeIter_strictMono
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (p : Set.Iio lambda.ord) : StrictMono (fun n ↦ (closeIter F p n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [closeIter_succ]
  exact lt_closeStep F _

private theorem closeIter_sup_lt
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (p : Set.Iio lambda.ord) :
    (⨆ n : ℕ, (closeIter F p n).1) < lambda.ord := by
  apply Ordinal.iSup_lt_of_lt_cof
  · rw [regular_lambda.cof_ord, Cardinal.mk_nat]
    exact aleph0_lt_kappa.trans kappa_lt_lambda
  · exact fun n ↦ (closeIter F p n).2

/-- A finite list below the supremum of a monotone sequence is already
bounded by one member of the sequence. -/
private theorem exists_common_stage
    (f : ℕ → Ordinal) (hf : Monotone f) (xs : List (Set.Iio lambda.ord))
    (hxs : ∀ x ∈ xs, x.1 < ⨆ n, f n) :
    ∃ n : ℕ, ∀ x ∈ xs, x.1 < f n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
      obtain ⟨nx, hnx⟩ := Ordinal.lt_iSup_iff.mp (hxs x (by simp))
      obtain ⟨nxs, hnxs⟩ := ih (fun y hy ↦ hxs y (by simp [hy]))
      refine ⟨max nx nxs, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hnx.trans_le (hf (le_max_left _ _))
      · exact (hnxs y hy).trans_le (hf (le_max_right _ _))

/-- An ordinal is closed under all the selected finite-parameter functions. -/
def ClosedUnder
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (d : Ordinal) : Prop :=
  d < lambda.ord ∧
    ∀ k xs, (∀ x ∈ xs, x.1 < d) → (F k xs).1 < d

private theorem closeIter_sup_closed
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    (p : Set.Iio lambda.ord) :
    ClosedUnder F (⨆ n : ℕ, (closeIter F p n).1) := by
  refine ⟨closeIter_sup_lt F p, ?_⟩
  intro k xs hxs
  obtain ⟨n, hn⟩ := exists_common_stage
    (fun j ↦ (closeIter F p j).1)
    (closeIter_strictMono F p).monotone xs hxs
  have hv := value_lt_closeStep F (closeIter F p n) k xs hn
  rw [← closeIter_succ] at hv
  exact hv.trans_le (le_ciSup Ordinal.bddAbove_of_small (n + 1))

private def listMax : List (Set.Iio lambda.ord) → Ordinal
  | [] => 0
  | x :: xs => max x.1 (listMax xs)

private theorem le_listMax {x : Set.Iio lambda.ord} {xs}
    (hx : x ∈ xs) : x.1 ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

private theorem listMax_lt {xs : List (Set.Iio lambda.ord)} {d : Ordinal}
    (hd : 0 < d) (hxs : ∀ x ∈ xs, x.1 < d) : listMax xs < d := by
  induction xs with
  | nil => simpa [listMax] using hd
  | cons x xs ih =>
      simp only [listMax]
      exact max_lt (hxs x (by simp))
        (ih (fun y hy ↦ hxs y (by simp [hy])))

/-- Closure points of `F` form a club in `lambda`. -/
theorem closedUnder_isClub
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord) :
    Ordinal.IsClub {d | ClosedUnder F d} lambda.ord := by
  constructor
  · rw [Ordinal.isClosed_Iio_iff]
    intro d hd hacc
    refine ⟨hd, ?_⟩
    intro k xs hxs
    have hdpos : 0 < d := hacc.isSuccLimit.pos
    have hm : listMax xs < d := listMax_lt hdpos hxs
    obtain ⟨q, hq⟩ := (SuccOrder.accPt_principal.mp hacc).2 (listMax xs) hm
    exact hq.1.2 k xs (fun x hx ↦
      (le_listMax hx).trans_lt hq.2.1) |>.trans hq.2.2
  · rw [Ordinal.accPt_principal_iff]
    refine ⟨(Cardinal.isSuccLimit_ord regular_lambda.aleph0_le).pos.ne.symm, ?_⟩
    intro p hp
    let p' : Set.Iio lambda.ord := ⟨p, hp⟩
    let d : Ordinal := ⨆ n : ℕ, (closeIter F p' n).1
    refine ⟨d, closeIter_sup_closed F p', ?_⟩
    constructor
    · exact (lt_closeStep F p').trans_le
        (le_ciSup Ordinal.bddAbove_of_small 1)
    · exact closeIter_sup_lt F p'

/-- The bundled club of closure points. -/
def closureClub
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord) :
    Ordinal.Club lambda.ord :=
  ⟨{d | ClosedUnder F d}, closedUnder_isClub F⟩

theorem closureClub_closed
    (F : ℕ → List (Set.Iio lambda.ord) → Set.Iio lambda.ord)
    {d : Ordinal} (hd : d ∈ closureClub F) (k : ℕ)
    (xs : List (Set.Iio lambda.ord)) (hxs : ∀ x ∈ xs, x.1 < d) :
    (F k xs).1 < d :=
  hd.2 k xs hxs

end Height
end
/-! ### Upstream module `ErdosProblems/Erdos110/TypeRealization.lean` -/

/-!
# Realizing finite interleaving patterns

This is the club-guessing/type-realization lemma used in the
Lambie-Hanson construction.  It is phrased by recording, for each selected
point of the lower ladder, the interval between consecutive points of the
upper ladder in which it lies.
-/

noncomputable section

open _root_.Cardinal _root_.Set Order

namespace Height

open _root_.Ordinal

local instance realizationOrdinalLT : LT Ordinal := Ordinal.partialOrder.toLT
local instance realizationOrdinalLE : LE Ordinal := Ordinal.partialOrder.toLE

private def zeroBelowLambda : Set.Iio lambda.ord :=
  ⟨0, regular_lambda.ord_pos⟩

/-- The first `n` selected points of a ladder, regarded as ordinals below
`lambda`. -/
def initial (C : (a : S) → Ordinal.Club a.1) (a : S) (n : ℕ) :
    List (Set.Iio lambda.ord) :=
  List.ofFn fun i : Fin n ↦
    ⟨point C a i, (point_lt_height C a i).trans a.2.1⟩

@[simp] theorem length_initial (C : (a : S) → Ordinal.Club a.1)
    (a : S) (n : ℕ) : (initial C a n).length = n := by
  simp [initial]

/-- A list occurs as an initial ladder segment at a height satisfying `P`. -/
def HasPrefix (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (xs : List (Set.Iio lambda.ord)) : Prop :=
  ∃ a : S, P a ∧ initial C a xs.length = xs

/-- `Rich r xs` means that `xs` admits `r` successive unbounded choices and
then occurs as a ladder prefix in `P`. -/
def Rich (C : (a : S) → Ordinal.Club a.1) (P : S → Prop) :
    ℕ → List (Set.Iio lambda.ord) → Prop
  | 0, xs => HasPrefix C P xs
  | r + 1, xs => ∀ b : Set.Iio lambda.ord,
      ∃ x : Set.Iio lambda.ord, b.1 < x.1 ∧ Rich C P r (xs ++ [x])

private def badBound
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs : List (Set.Iio lambda.ord)) : Set.Iio lambda.ord := by
  classical
  exact if h : ∃ b : Set.Iio lambda.ord,
      ∀ x : Set.Iio lambda.ord, b.1 < x.1 → ¬ Rich C P r (xs ++ [x])
    then Classical.choose h else zeroBelowLambda

private theorem badBound_spec
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs : List (Set.Iio lambda.ord))
    (h : ¬ Rich C P (r + 1) xs) :
    ∀ x : Set.Iio lambda.ord,
      (badBound C P r xs).1 < x.1 → ¬ Rich C P r (xs ++ [x]) := by
  have hex : ∃ b : Set.Iio lambda.ord,
      ∀ x : Set.Iio lambda.ord, b.1 < x.1 → ¬ Rich C P r (xs ++ [x]) := by
    simpa only [Rich, not_forall, not_exists, not_and,
      Classical.not_not] using h
  rw [badBound, dif_pos hex]
  exact Classical.choose_spec hex

private def goodWitness
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs : List (Set.Iio lambda.ord))
    (b : Set.Iio lambda.ord) : Set.Iio lambda.ord := by
  classical
  exact if h : Rich C P (r + 1) xs then Classical.choose (h b)
    else zeroBelowLambda

private theorem goodWitness_spec
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs : List (Set.Iio lambda.ord))
    (b : Set.Iio lambda.ord) (h : Rich C P (r + 1) xs) :
    b.1 < (goodWitness C P r xs b).1 ∧
      Rich C P r (xs ++ [goodWitness C P r xs b]) := by
  rw [goodWitness, dif_pos h]
  exact Classical.choose_spec (h b)

private def prefixHeight
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (xs : List (Set.Iio lambda.ord)) : Set.Iio lambda.ord := by
  classical
  exact if h : HasPrefix C P xs then
    ⟨(Classical.choose h).1, (Classical.choose h).2.1⟩
    else zeroBelowLambda

private theorem prefixHeight_spec
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (xs : List (Set.Iio lambda.ord)) (h : HasPrefix C P xs) :
    ∃ a : S, P a ∧ initial C a xs.length = xs ∧
      a.1 = (prefixHeight C P xs).1 := by
  rw [prefixHeight, dif_pos h]
  exact ⟨Classical.choose h, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2, rfl⟩

/-- A single countable family containing the three kinds of Skolem choices
needed in the realization proof. -/
private def realizationSkolem
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (op : ℕ) (xs : List (Set.Iio lambda.ord)) : Set.Iio lambda.ord :=
  if op % 3 = 0 then prefixHeight C P xs
  else if op % 3 = 1 then badBound C P (op / 3) xs
  else match xs with
    | [] => zeroBelowLambda
    | b :: pre => goodWitness C P (op / 3) pre b

private theorem realizationSkolem_height
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop) (xs) :
    realizationSkolem C P 0 xs = prefixHeight C P xs := by
  simp [realizationSkolem]

private theorem realizationSkolem_bad
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs) :
    realizationSkolem C P (3 * r + 1) xs = badBound C P r xs := by
  simp [realizationSkolem, Nat.add_mod]
  congr 3
  omega

private theorem realizationSkolem_good
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (r : ℕ) (xs) (b : Set.Iio lambda.ord) :
    realizationSkolem C P (3 * r + 2) (b :: xs) =
      goodWitness C P r xs b := by
  simp [realizationSkolem, Nat.add_mod]
  congr 4
  omega

private theorem rich_of_closed_extension
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (D : Ordinal.Club lambda.ord)
    (hD : ∀ d ∈ D.carrier, ∀ op xs,
      (∀ x ∈ xs, x.1 < d) →
        (realizationSkolem C P op xs).1 < d)
    (pre suf : List (Set.Iio lambda.ord))
    (hfull : HasPrefix C P (pre ++ suf))
    (hcross : ∀ x ∈ pre, ∀ y ∈ suf, x.1 < y.1)
    (hpair : suf.Pairwise fun x y ↦ x.1 < y.1)
    (hclosed : ∀ x ∈ suf, x.1 ∈ D.carrier) :
    Rich C P suf.length pre := by
  induction suf generalizing pre with
  | nil => simpa [Rich] using hfull
  | cons x xs ih =>
      have hpair' := (List.pairwise_cons.1 hpair)
      have hnext : Rich C P xs.length (pre ++ [x]) := by
        apply ih (pre := pre ++ [x])
        · simpa [List.append_assoc] using hfull
        · intro y hy z hz
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hcross y hy z (by simp [hz])
          · exact hpair'.1 z hz
        · exact hpair'.2
        · exact fun y hy ↦ hclosed y (by simp [hy])
      have hgoal : Rich C P (xs.length + 1) pre := by
        by_contra hn
        have hb := hD x.1 (hclosed x (by simp)) (3 * xs.length + 1) pre
          (fun y hy ↦ hcross y hy x (by simp))
        rw [realizationSkolem_bad] at hb
        exact badBound_spec C P xs.length pre hn x hb hnext
      simpa only [List.length_cons] using hgoal

private theorem exists_placed
    (C : (a : S) → Ordinal.Club a.1) (P : S → Prop)
    (D : Ordinal.Club lambda.ord)
    (hD : ∀ d ∈ D.carrier, ∀ op xs,
      (∀ x ∈ xs, x.1 < d) →
        (realizationSkolem C P op xs).1 < d)
    (pre : List (Set.Iio lambda.ord))
    (bounds : List (Set.Iio lambda.ord × Set.Iio lambda.ord))
    (hrich : Rich C P bounds.length pre)
    (hlt : ∀ b ∈ bounds, b.1.1 < b.2.1)
    (hmono : bounds.Pairwise fun b c ↦ b.2.1 ≤ c.2.1)
    (hpre : ∀ x ∈ pre, ∀ b ∈ bounds, x.1 < b.2.1)
    (hclosed : ∀ b ∈ bounds, b.2.1 ∈ D.carrier) :
    ∃ tail : List (Set.Iio lambda.ord),
      HasPrefix C P (pre ++ tail) ∧
      List.Forall₂ (fun b x ↦ b.1.1 < x.1 ∧ x.1 < b.2.1) bounds tail := by
  induction bounds generalizing pre with
  | nil =>
      exact ⟨[], by simpa [Rich] using hrich, .nil⟩
  | cons b bounds ih =>
      have hmono' := List.pairwise_cons.1 hmono
      have hw := goodWitness_spec C P bounds.length pre b.1 (by
        simpa only [List.length_cons] using hrich)
      let x := goodWitness C P bounds.length pre b.1
      have hxlt : x.1 < b.2.1 := by
        have hc := hD b.2.1 (hclosed b (by simp))
          (3 * bounds.length + 2) (b.1 :: pre) (by
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hlt b (by simp)
            · exact hpre y hy b (by simp))
        rw [realizationSkolem_good] at hc
        exact hc
      obtain ⟨tail, htail, hrel⟩ := ih (pre := pre ++ [x]) hw.2
        (fun c hc ↦ hlt c (by simp [hc])) hmono'.2 (by
          intro y hy c hc
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact (hpre y hy b (by simp)).trans_le (hmono'.1 c hc)
          · exact hxlt.trans_le (hmono'.1 c hc))
        (fun c hc ↦ hclosed c (by simp [hc]))
      refine ⟨x :: tail, ?_, .cons ⟨hw.1, hxlt⟩ hrel⟩
      simpa [List.append_assoc] using htail

def upperPoint (C : (a : S) → Ordinal.Club a.1)
    (a : S) (r : ℕ) : Set.Iio lambda.ord :=
  ⟨point C a r, (point_lt_height C a r).trans a.2.1⟩

def lowerPoint (C : (a : S) → Ordinal.Club a.1)
    (a : S) (r : ℕ) : Set.Iio lambda.ord :=
  if r = 0 then zeroBelowLambda else upperPoint C a (r - 1)

private def interval (C : (a : S) → Ordinal.Club a.1)
    (a : S) (r : ℕ) : Set.Iio lambda.ord × Set.Iio lambda.ord :=
  (lowerPoint C a r, upperPoint C a r)

private theorem interval_lt
    (C : (a : S) → Ordinal.Club a.1) (a : S) (r : ℕ) :
    (interval C a r).1.1 < (interval C a r).2.1 := by
  by_cases hr : r = 0
  · subst r
    have : IsEmpty (Set.Iio (natIndex 0)) := isEmpty_iff.mpr fun j ↦ by
      have hj : j.1.1 < (0 : Ordinal) := by
        exact j.2
      exact (not_lt_of_ge (bot_le : (0 : Ordinal) ≤ j.1.1)) hj
    simpa [interval, lowerPoint, upperPoint, point, zeroBelowLambda,
      iSup_of_empty] using ladder_above C a (natIndex 0)
  · simp only [interval, lowerPoint, hr, if_false]
    change point C a (r - 1) < point C a r
    apply point_strictMono C a
    exact Nat.sub_one_lt hr

private theorem upperPoint_mono
    (C : (a : S) → Ordinal.Club a.1) (a : S) {r s : ℕ} (h : r ≤ s) :
    (upperPoint C a r).1 ≤ (upperPoint C a s).1 :=
  (point_strictMono C a).monotone h

private theorem upperPoint_mem
    (C : (a : S) → Ordinal.Club a.1) (a : S) (r : ℕ) :
    (upperPoint C a r).1 ∈ C a :=
  point_mem C a r

private theorem forall_right_lt_of_forall₂
    {bounds : List (Set.Iio lambda.ord × Set.Iio lambda.ord)}
    {xs : List (Set.Iio lambda.ord)} {d : Ordinal}
    (hupper : ∀ b ∈ bounds, b.2.1 < d)
    (h : List.Forall₂ (fun b x ↦ b.1.1 < x.1 ∧ x.1 < b.2.1) bounds xs) :
    ∀ x ∈ xs, x.1 < d := by
  induction h with
  | nil => simp
  | cons hr hrs ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr.2.trans (hupper _ (by simp))
      · exact ih (fun b hb ↦ hupper b (by simp [hb])) x hx

/-- Finite rank patterns are simultaneously realized inside every
club-guessing cell. -/
theorem realizeRanks
    (C : (a : S) → Ordinal.Club a.1)
    (P : S → Prop)
    (hguess : ∀ D : Ordinal.Club lambda.ord,
      ∃ a : S, P a ∧ (C a).carrier ⊆ D.carrier)
    (ranks : List ℕ)
    (hmono : ranks.Pairwise (fun r s ↦ r ≤ s)) :
    ∃ a b : S, P a ∧ P b ∧ a.1 < b.1 ∧
      List.Forall₂
        (fun r x ↦ (lowerPoint C b r).1 < x.1 ∧
          x.1 < (upperPoint C b r).1)
        ranks (initial C a ranks.length) := by
  let F := realizationSkolem C P
  let D := closureClub F
  obtain ⟨b, hPb, hbD⟩ := hguess D
  have hpointD (r : ℕ) : (upperPoint C b r).1 ∈ D.carrier :=
    hbD (upperPoint_mem C b r)
  have hrich : Rich C P ranks.length [] := by
    simpa only [length_initial] using
      (rich_of_closed_extension C P D
        (fun d hd op xs hxs ↦ closureClub_closed F hd op xs hxs)
        [] (initial C b ranks.length)
        (by
          refine ⟨b, hPb, ?_⟩
          simp) (by simp) (by
          rw [initial, List.pairwise_ofFn]
          intro i j hij
          apply point_strictMono C b
          exact hij) (by
            rw [initial, List.forall_mem_ofFn_iff]
            intro i
            exact hbD (point_mem C b i)))
  let bounds := ranks.map (interval C b)
  obtain ⟨tail, htail, hrel⟩ := exists_placed C P D
    (fun d hd op xs hxs ↦ closureClub_closed F hd op xs hxs)
    [] bounds (by simpa [bounds] using hrich)
    (by intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        exact interval_lt C b r)
    (by rw [List.pairwise_map]
        exact hmono.imp (fun h ↦ upperPoint_mono C b h))
    (by simp) (by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact hpointD r)
  have hbmem : b.1 ∈ D.carrier := by
    apply D.isClub.mem_of_isAcc b.2.1
    exact (C b).isClub.isAcc.mono (Filter.monotone_principal hbD)
  have htailBound : ∀ x ∈ tail, x.1 < b.1 := by
    apply forall_right_lt_of_forall₂
      (bounds := bounds) (h := hrel)
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact point_lt_height C b r
  have hheight := closureClub_closed F hbmem 0 tail htailBound
  change (realizationSkolem C P 0 tail).1 < b.1 at hheight
  rw [realizationSkolem_height] at hheight
  obtain ⟨a, hPa, haprefix, haheight⟩ := prefixHeight_spec C P tail htail
  have hab : a.1 < b.1 := haheight.trans_lt hheight
  refine ⟨a, b, hPa, hPb, hab, ?_⟩
  have hlen : tail.length = ranks.length := by
    simpa [bounds] using hrel.length_eq.symm
  have hpref : initial C a ranks.length = tail := by
    simpa [hlen] using haprefix
  rw [hpref]
  exact List.forall₂_map_left_iff.mp hrel

end Height
end
/-! ### Upstream module `ErdosProblems/Erdos110/Specker.lean` -/

/-!
# A Specker relation with no short odd closed walks

We use the interval consequences of the disjoint type
`0^s (01)^(n-s) 1^s`.  A deliberately generous width bound permits a
fixed middle coordinate throughout a walk; this is the standard Specker
argument with the inessential sharp constant removed.
-/

noncomputable section

namespace Specker

/-- A strictly increasing `n`-tuple. -/
structure IncSeq (n : ℕ) (α : Type*) [LinearOrder α] where
  val : Fin n → α
  strictMono : StrictMono val

instance {n : ℕ} {α : Type*} [LinearOrder α] :
    CoeFun (IncSeq n α) (fun _ ↦ Fin n → α) :=
  ⟨IncSeq.val⟩

/-- The inequalities forced by the oriented Specker type. -/
def Up {n : ℕ} {α : Type*} [LinearOrder α]
    (s : ℕ) (a b : IncSeq n α) : Prop :=
  ∀ i : ℕ, ∀ _hsi : s < i, ∀ hin : i < n,
    b ⟨i - s - 1, (Nat.sub_le i (s + 1)).trans_lt hin⟩ < a ⟨i, hin⟩ ∧
      a ⟨i, hin⟩ < b ⟨i - s, (Nat.sub_le i s).trans_lt hin⟩

/-- The symmetric Specker relation. -/
def Adj {n : ℕ} {α : Type*} [LinearOrder α]
    (s : ℕ) (a b : IncSeq n α) : Prop :=
  Up s a b ∨ Up s b a

theorem not_adj_self {n : ℕ} {α : Type*} [LinearOrder α]
    {s : ℕ} {a : IncSeq n α} (hs : s + 1 < n) : ¬ Adj s a a := by
  intro h
  rcases h with h | h
  all_goals
    have hbad := (h (s + 1) (by omega) hs).2
    have h1n : 1 < n := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le s)) hs
    have hidx : (⟨1, h1n⟩ : Fin n) ≤ ⟨s + 1, hs⟩ := by
      exact Nat.succ_le_succ (Nat.zero_le s)
    have hgood : a ⟨1, h1n⟩ ≤ a ⟨s + 1, hs⟩ :=
      a.strictMono.monotone hidx
    have hsubn : s + 1 - s < n := by omega
    have heq : (⟨s + 1 - s, hsubn⟩ : Fin n) = ⟨1, h1n⟩ := by
      apply Fin.ext
      simp
    rw [heq] at hbad
    exact (not_lt_of_ge hgood) hbad

/-- Number of forward-oriented steps before `j`. -/
private def upCount (up : ℕ → Prop) [DecidablePred up] (j : ℕ) : ℕ :=
  ((Finset.range j).filter up).card

/-- Number of backward-oriented steps before `j`. -/
private def downCount (up : ℕ → Prop) [DecidablePred up] (j : ℕ) : ℕ :=
  j - upCount up j

private theorem upCount_le (up : ℕ → Prop) [DecidablePred up] (j : ℕ) :
    upCount up j ≤ j := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

private theorem upCount_succ_true (up : ℕ → Prop) [DecidablePred up]
    (j : ℕ) (h : up j) : upCount up (j + 1) = upCount up j + 1 := by
  change ((Finset.range (j + 1)).filter up).card =
    ((Finset.range j).filter up).card + 1
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [h, if_pos]
  exact Finset.card_insert_of_notMem (by simp)

private theorem upCount_succ_false (up : ℕ → Prop) [DecidablePred up]
    (j : ℕ) (h : ¬ up j) : upCount up (j + 1) = upCount up j := by
  change ((Finset.range (j + 1)).filter up).card =
    ((Finset.range j).filter up).card
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

private theorem downCount_succ_true (up : ℕ → Prop) [DecidablePred up]
    (j : ℕ) (h : up j) : downCount up (j + 1) = downCount up j := by
  rw [downCount, downCount, upCount_succ_true up j h]
  have := upCount_le up j
  omega

private theorem downCount_succ_false (up : ℕ → Prop) [DecidablePred up]
    (j : ℕ) (h : ¬ up j) : downCount up (j + 1) = downCount up j + 1 := by
  rw [downCount, downCount, upCount_succ_false up j h]
  have := upCount_le up j
  omega

private def lowerIndex (ell s u d : ℕ) : ℕ :=
  (ell - u) * (s + 1) + d * s

private def middleIndex (ell s : ℕ) : ℕ := ell * (s + 1)

private def upperIndex (ell s u d : ℕ) : ℕ :=
  (ell - u) * (s + 1) + u + d * (s + 1)

private theorem count_sum (up : ℕ → Prop) [DecidablePred up] (j : ℕ) :
    upCount up j + downCount up j = j := by
  dsimp [downCount]
  have := upCount_le up j
  omega

private theorem lower_le_upper (ell s u d : ℕ) :
    lowerIndex ell s u d ≤ upperIndex ell s u d := by
  dsimp [lowerIndex, upperIndex]
  nlinarith

private theorem indices_lt {ell s n j u d : ℕ}
    (hj : j ≤ ell) (hu : u ≤ j) (hud : u + d = j)
    (hn : 3 * ell * (s + 1) + s + 1 < n) :
    lowerIndex ell s u d < n ∧ middleIndex ell s < n ∧
      upperIndex ell s u d < n := by
  dsimp [lowerIndex, middleIndex, upperIndex]
  have helu : ell - u ≤ ell := Nat.sub_le _ _
  have hd : d ≤ ell := by omega
  have hu' : u ≤ ell := hu.trans hj
  have h1 := Nat.mul_le_mul_right (s + 1) helu
  have h2 := Nat.mul_le_mul_right s hd
  have h3 := Nat.mul_le_mul_right (s + 1) hd
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem lower_pos_of_step {ell s j u d : ℕ}
    (hj : j < ell) (hu : u ≤ j) : 0 < lowerIndex ell s u d := by
  dsimp [lowerIndex]
  have : u < ell := hu.trans_lt hj
  have hsub : 0 < ell - u := Nat.sub_pos_of_lt this
  have hmul : 0 < (ell - u) * (s + 1) := Nat.mul_pos hsub (by omega)
  omega

private theorem lower_gt_s_of_step {ell s j u d : ℕ}
    (hj : j < ell) (hu : u ≤ j) : s < lowerIndex ell s u d := by
  dsimp [lowerIndex]
  have hsub : 0 < ell - u := Nat.sub_pos_of_lt (hu.trans_lt hj)
  have hone : 1 ≤ ell - u := hsub
  have hmul := Nat.mul_le_mul_right (s + 1) hone
  nlinarith

private theorem upper_shift_lt {ell s n j u d : ℕ}
    (hj : j ≤ ell) (hu : u ≤ j) (hud : u + d = j)
    (hn : 3 * ell * (s + 1) + s + 1 < n) :
    upperIndex ell s u d + s + 1 < n := by
  dsimp [upperIndex]
  have helu : ell - u ≤ ell := Nat.sub_le _ _
  have hd : d ≤ ell := by omega
  have hu' : u ≤ ell := hu.trans hj
  have h1 := Nat.mul_le_mul_right (s + 1) helu
  have h2 := Nat.mul_le_mul_right (s + 1) hd
  nlinarith

/-- Coordinate bounds propagated along an oriented walk. -/
private theorem path_bounds
    {n : ℕ} {α : Type*} [LinearOrder α]
    (s ell : ℕ) (hn : 3 * ell * (s + 1) + s + 1 < n)
    (v : ℕ → IncSeq n α) (up : ℕ → Prop) [DecidablePred up]
    (hedge : ∀ j < ell, if up j then Up s (v j) (v (j + 1))
      else Up s (v (j + 1)) (v j)) :
    ∀ j, ∀ hj : j ≤ ell,
      let u := upCount up j
      let d := downCount up j
      let L := lowerIndex ell s u d
      let M := middleIndex ell s
      let R := upperIndex ell s u d
      (v j ⟨L, by
          simpa only [L, u, d] using
            (indices_lt (ell := ell) (s := s) (n := n) (j := j)
              (u := upCount up j) (d := downCount up j) hj
              (upCount_le up j) (count_sum up j) hn).1⟩ ≤
          v 0 ⟨M, by
            simpa only [M] using
              (indices_lt (ell := ell) (s := s) (n := n) (j := j)
                (u := upCount up j) (d := downCount up j) hj
                (upCount_le up j) (count_sum up j) hn).2.1⟩ ∧
        v 0 ⟨M, by
          simpa only [M] using
            (indices_lt (ell := ell) (s := s) (n := n) (j := j)
              (u := upCount up j) (d := downCount up j) hj
              (upCount_le up j) (count_sum up j) hn).2.1⟩ ≤
          v j ⟨R, by
            simpa only [R, u, d] using
              (indices_lt (ell := ell) (s := s) (n := n) (j := j)
                (u := upCount up j) (d := downCount up j) hj
                (upCount_le up j) (count_sum up j) hn).2.2⟩) ∧
      (0 < j →
        v j ⟨L, by
          simpa only [L, u, d] using
            (indices_lt (ell := ell) (s := s) (n := n) (j := j)
              (u := upCount up j) (d := downCount up j) hj
              (upCount_le up j) (count_sum up j) hn).1⟩ <
            v 0 ⟨M, by
              simpa only [M] using
                (indices_lt (ell := ell) (s := s) (n := n) (j := j)
                  (u := upCount up j) (d := downCount up j) hj
                  (upCount_le up j) (count_sum up j) hn).2.1⟩ ∧
          v 0 ⟨M, by
            simpa only [M] using
              (indices_lt (ell := ell) (s := s) (n := n) (j := j)
                (u := upCount up j) (d := downCount up j) hj
                (upCount_le up j) (count_sum up j) hn).2.1⟩ <
            v j ⟨R, by
              simpa only [R, u, d] using
                (indices_lt (ell := ell) (s := s) (n := n) (j := j)
                  (u := upCount up j) (d := downCount up j) hj
                  (upCount_le up j) (count_sum up j) hn).2.2⟩) := by
  intro j hj
  induction j with
  | zero =>
      simp [upCount, downCount, lowerIndex, middleIndex, upperIndex]
  | succ j ih =>
      have hjlt : j < ell := by omega
      have hih := ih (by omega)
      let u := upCount up j
      let d := downCount up j
      have hu : u ≤ j := upCount_le up j
      have hud : u + d = j := by dsimp [d, downCount]; omega
      have hLpos : 0 < lowerIndex ell s u d := lower_pos_of_step hjlt hu
      have hLlarge : s < lowerIndex ell s u d := lower_gt_s_of_step hjlt hu
      have hLR : lowerIndex ell s u d ≤ upperIndex ell s u d :=
        lower_le_upper ell s u d
      have hRpos : 0 < upperIndex ell s u d :=
        hLpos.trans_le hLR
      have hRlarge : s < upperIndex ell s u d := hLlarge.trans_le hLR
      have hRshift : upperIndex ell s u d + s + 1 < n :=
        upper_shift_lt (by omega) hu hud hn
      have hLshift : lowerIndex ell s u d + s + 1 < n :=
        (Nat.add_le_add_right (lower_le_upper ell s u d) (s + 1)).trans_lt hRshift
      by_cases hup : up j
      · have he := by simpa [hup] using hedge j hjlt
        have hlow := (he (lowerIndex ell s u d) hLlarge
          (indices_lt (by omega) hu hud hn).1).1
        have hupp := (he (upperIndex ell s u d) hRlarge
          (indices_lt (by omega) hu hud hn).2.2).2
        have hu' := upCount_succ_true up j hup
        have hd' := downCount_succ_true up j hup
        dsimp only
        simp only [hu', hd']
        have hLidx : lowerIndex ell s (u + 1) d + s + 1 =
            lowerIndex ell s u d := by
          have hsub : ell - (u + 1) + 1 = ell - u := by omega
          have hmul := congrArg (fun x : ℕ ↦ x * (s + 1)) hsub
          dsimp [lowerIndex]
          nlinarith
        have hRidx : upperIndex ell s (u + 1) d + s =
            upperIndex ell s u d := by
          have hsub : ell - (u + 1) + 1 = ell - u := by omega
          have hmul := congrArg (fun x : ℕ ↦ x * (s + 1)) hsub
          dsimp [upperIndex]
          nlinarith
        have hlow' :
            v (j + 1) ⟨lowerIndex ell s (u + 1) d, by
              exact (indices_lt (j := j + 1) (by omega) (by omega)
                (by omega) hn).1⟩ <
              v j ⟨lowerIndex ell s u d, (indices_lt (by omega) hu hud hn).1⟩ := by
          convert hlow using 1; congr 1; apply Fin.ext; simp; omega
        have hupp' :
            v j ⟨upperIndex ell s u d, (indices_lt (by omega) hu hud hn).2.2⟩ <
              v (j + 1) ⟨upperIndex ell s (u + 1) d, by
                exact (indices_lt (j := j + 1) (by omega) (by omega)
                  (by omega) hn).2.2⟩ := by
          convert hupp using 1; congr 1; apply Fin.ext; simp; omega
        exact ⟨⟨hlow'.le.trans hih.1.1, hih.1.2.trans hupp'.le⟩,
          fun _ ↦ ⟨hlow'.trans_le hih.1.1, hih.1.2.trans_lt hupp'⟩⟩
      · have he := by simpa [hup] using hedge j hjlt
        have hlowA := (he (lowerIndex ell s u d + s) (by omega)
          (by omega)).2
        have huppB := (he (upperIndex ell s u d + s + 1) (by omega)
          hRshift).1
        have hu' := upCount_succ_false up j hup
        have hd' := downCount_succ_false up j hup
        dsimp only
        simp only [hu', hd']
        have hLidx : lowerIndex ell s u (d + 1) =
            lowerIndex ell s u d + s := by
          dsimp [lowerIndex]
          ring
        have hRidx : upperIndex ell s u (d + 1) =
            upperIndex ell s u d + s + 1 := by
          dsimp [upperIndex]
          ring
        have hlow' :
            v (j + 1) ⟨lowerIndex ell s u (d + 1), by
              exact (indices_lt (j := j + 1) (by omega) (by omega)
                (by omega) hn).1⟩ <
              v j ⟨lowerIndex ell s u d, (indices_lt (by omega) hu hud hn).1⟩ := by
          convert hlowA using 1 <;> congr 1 <;> apply Fin.ext <;> simp; omega
        have hupp' :
            v j ⟨upperIndex ell s u d, (indices_lt (by omega) hu hud hn).2.2⟩ <
              v (j + 1) ⟨upperIndex ell s u (d + 1), by
                exact (indices_lt (j := j + 1) (by omega) (by omega)
                  (by omega) hn).2.2⟩ := by
          convert huppB using 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
        exact ⟨⟨hlow'.le.trans hih.1.1, hih.1.2.trans hupp'.le⟩,
          fun _ ↦ ⟨hlow'.trans_le hih.1.1, hih.1.2.trans_lt hupp'⟩⟩

private theorem counts_ne_of_odd (up : ℕ → Prop) [DecidablePred up]
    {ell : ℕ} (hodd : Odd ell) : upCount up ell ≠ downCount up ell := by
  intro h
  obtain ⟨k, hk⟩ := hodd
  have hu := upCount_le up ell
  have hud : upCount up ell + downCount up ell = ell := by
    simp [downCount]
    omega
  omega

/-- The Specker relation has no odd closed walk of length at most `2s+1`
when the tuple width satisfies the displayed generous bound. -/
theorem no_short_odd_closed_walk
    {n : ℕ} {α : Type*} [LinearOrder α]
    (s ell : ℕ) (_hs : 1 ≤ s) (hell : ell ≤ 2 * s + 1)
    (hn : 3 * ell * (s + 1) + s + 1 < n)
    (hodd : Odd ell) (v : ℕ → IncSeq n α)
    (hedge : ∀ j < ell, Adj s (v j) (v (j + 1)))
    (hclosed : v ell = v 0) : False := by
  classical
  let up : ℕ → Prop := fun j ↦ Up s (v j) (v (j + 1))
  have hedge' : ∀ j < ell, if up j then Up s (v j) (v (j + 1))
      else Up s (v (j + 1)) (v j) := by
    intro j hj
    by_cases h : up j
    · simpa [h]
    · simpa [h, up] using (hedge j hj).resolve_left h
  have hb := path_bounds s ell hn v up hedge' ell le_rfl
  have hellpos : 0 < ell := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hstrict := hb.2 hellpos
  let u := upCount up ell
  let d := downCount up ell
  have hu : u ≤ ell := upCount_le up ell
  have hud : u + d = ell := by dsimp [d, downCount]; omega
  have hne : u ≠ d := counts_ne_of_odd up hodd
  have hidxL : lowerIndex ell s u d < middleIndex ell s := by
    rw [hclosed] at hstrict
    exact (v 0).strictMono.lt_iff_lt.mp hstrict.1
  have hidxR : middleIndex ell s < upperIndex ell s u d := by
    rw [hclosed] at hstrict
    exact (v 0).strictMono.lt_iff_lt.mp hstrict.2
  rcases lt_or_gt_of_ne hne with hudlt | hdult
  · have hu_le_s : u ≤ s := by omega
    have hsub : ell - u = d := by omega
    dsimp [lowerIndex, middleIndex] at hidxL
    rw [hsub] at hidxL
    have : (u + 1) * s ≤ d * s := Nat.mul_le_mul_right s hudlt
    nlinarith
  · have hd_le_s : d ≤ s := by omega
    have hsub : ell - u = d := by omega
    dsimp [middleIndex, upperIndex] at hidxR
    rw [hsub] at hidxR
    have : (d + 1) * s ≤ u * s := Nat.mul_le_mul_right s hdult
    nlinarith

/-- A width sufficient for odd girth greater than `2s+1`. -/
def width (s : ℕ) : ℕ :=
  3 * (2 * s + 1) * (s + 1) + s + 2

theorem width_bound (s ell : ℕ) (hell : ell ≤ 2 * s + 1) :
    3 * ell * (s + 1) + s + 1 < width s := by
  dsimp [width]
  nlinarith

end Specker
end
/-! ### Upstream module `ErdosProblems/Erdos110/Blocks.lean` -/

/-!
# Finite blocks used in the Lambie--Hanson graph

This file packages the finite concatenation bookkeeping.  For a requested
scale `q k`, block `k` uses the Specker parameter `q k + 1` and the generous
width from `Specker.width`.  `realizeBlocks` is the exact simultaneous
finite-type consequence of `Height.realizeRanks` used to create an edge.
-/

noncomputable section

namespace Blocks

open Erdos110.Height

/-- Specker parameter at scale `k`. -/
def scale (q : ℕ → ℕ) (k : ℕ) : ℕ := q k + 1

/-- Width of block `k`. -/
def blockWidth (q : ℕ → ℕ) (k : ℕ) : ℕ :=
  Specker.width (scale q k)

/-- First ladder coordinate belonging to block `k`. -/
def blockStart (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart q k + blockWidth q k

@[simp] theorem blockStart_zero (q : ℕ → ℕ) : blockStart q 0 = 0 := rfl

@[simp] theorem blockStart_succ (q : ℕ → ℕ) (k : ℕ) :
    blockStart q (k + 1) = blockStart q k + blockWidth q k := rfl

theorem blockWidth_pos (q : ℕ → ℕ) (k : ℕ) : 0 < blockWidth q k := by
  simp [blockWidth, Specker.width]

theorem blockStart_strictMono (q : ℕ → ℕ) : StrictMono (blockStart q) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [blockStart_succ]
  exact Nat.lt_add_of_pos_right (blockWidth_pos q k)

/-- Ranks for one block, shifted past all preceding blocks. -/
def rankBlock (q : ℕ → ℕ) (k : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (blockWidth q k) ↦
    blockStart q k + (i.1 - scale q k)

@[simp] theorem length_rankBlock (q : ℕ → ℕ) (k : ℕ) :
    (rankBlock q k).length = blockWidth q k := by
  simp [rankBlock]

theorem rankBlock_pairwise (q : ℕ → ℕ) (k : ℕ) :
    (rankBlock q k).Pairwise (· ≤ ·) := by
  rw [rankBlock, List.pairwise_ofFn]
  intro i j hij
  exact Nat.add_le_add_left (Nat.sub_le_sub_right hij.le (scale q k)) _

theorem mem_rankBlock_lower {q : ℕ → ℕ} {k x : ℕ}
    (hx : x ∈ rankBlock q k) : blockStart q k ≤ x := by
  rw [rankBlock, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Nat.le_add_right _ _

theorem mem_rankBlock_upper {q : ℕ → ℕ} {k x : ℕ}
    (hx : x ∈ rankBlock q k) : x < blockStart q (k + 1) := by
  rw [rankBlock, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [blockStart_succ]
  exact Nat.add_lt_add_left ((Nat.sub_le i.1 _).trans_lt i.2) _

/-- Concatenation of ranks for blocks `0,...,k`. -/
def ranksThrough (q : ℕ → ℕ) : ℕ → List ℕ
  | 0 => rankBlock q 0
  | k + 1 => ranksThrough q k ++ rankBlock q (k + 1)

@[simp] theorem ranksThrough_zero (q : ℕ → ℕ) :
    ranksThrough q 0 = rankBlock q 0 := rfl

@[simp] theorem ranksThrough_succ (q : ℕ → ℕ) (k : ℕ) :
    ranksThrough q (k + 1) = ranksThrough q k ++ rankBlock q (k + 1) := rfl

@[simp] theorem length_ranksThrough (q : ℕ → ℕ) (k : ℕ) :
    (ranksThrough q k).length = blockStart q (k + 1) := by
  induction k with
  | zero => simp [ranksThrough]
  | succ k ih => simp [ranksThrough, ih, Nat.add_assoc]

theorem mem_ranksThrough_upper {q : ℕ → ℕ} {k x : ℕ}
    (hx : x ∈ ranksThrough q k) : x < blockStart q (k + 1) := by
  induction k with
  | zero =>
      simpa only [ranksThrough_zero] using mem_rankBlock_upper hx
  | succ k ih =>
      rw [ranksThrough_succ, List.mem_append] at hx
      rcases hx with hx | hx
      · exact (ih hx).trans (blockStart_strictMono q (Nat.lt_succ_self _))
      · simpa only [Nat.add_eq, blockStart_succ] using mem_rankBlock_upper hx

theorem ranksThrough_pairwise (q : ℕ → ℕ) (k : ℕ) :
    (ranksThrough q k).Pairwise (· ≤ ·) := by
  induction k with
  | zero => exact rankBlock_pairwise q 0
  | succ k ih =>
      rw [ranksThrough_succ, List.pairwise_append]
      refine ⟨ih, rankBlock_pairwise q (k + 1), ?_⟩
      intro a ha b hb
      exact (mem_ranksThrough_upper ha).le.trans (mem_rankBlock_lower hb)

private theorem block_position_lt (q : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k)
    (i : Fin (blockWidth q j)) :
    blockStart q j + i.1 < blockStart q (k + 1) := by
  have hlocal : blockStart q j + i.1 < blockStart q (j + 1) := by
    rw [blockStart_succ]
    exact Nat.add_lt_add_left i.2 _
  exact hlocal.trans_le ((blockStart_strictMono q).monotone (Nat.succ_le_succ hjk))

theorem getElem_ranksThrough_block (q : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k)
    (i : Fin (blockWidth q j)) :
    (ranksThrough q k)[blockStart q j + i.1]'(by
      simpa only [length_ranksThrough] using block_position_lt q hjk i) =
      blockStart q j + (i.1 - scale q j) := by
  induction k with
  | zero =>
      have hj : j = 0 := by omega
      subst j
      simp [ranksThrough, rankBlock]
  | succ k ih =>
      by_cases hj : j ≤ k
      · simp only [ranksThrough_succ]
        rw [List.getElem_append_left]
        exact ih hj
      · have hj' : j = k + 1 := by omega
        subst j
        simp only [ranksThrough_succ]
        rw [List.getElem_append_right (by
          rw [length_ranksThrough]
          exact Nat.le_add_right _ _)]
        simp [rankBlock]

/-- The increasing tuple cut out by block `k` of the ladder at `a`. -/
def tuple (C : (a : Height.S) → Ordinal.Club a.1)
    (q : ℕ → ℕ) (a : Height.S) (k : ℕ) :
    Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord) where
  val i :=
    ⟨Height.point C a (blockStart q k + i.1),
      (Height.point_lt_height C a _).trans a.2.1⟩
  strictMono i j hij := by
    apply Height.point_strictMono C a
    exact Nat.add_lt_add_left hij _

/-- All Specker block inequalities through `k` hold between two heights. -/
def CompatibleThrough
    (C : (a : Height.S) → Ordinal.Club a.1)
    (q : ℕ → ℕ) (a b : Height.S) (k : ℕ) : Prop :=
  ∀ j ≤ k, Specker.Up (scale q j) (tuple C q a j) (tuple C q b j)

/-- A club-guessing cell contains two increasing heights which realize every
Specker block through a prescribed finite stage. -/
theorem realizeBlocks
    (C : (a : Height.S) → Ordinal.Club a.1)
    (q : ℕ → ℕ) (P : Height.S → Prop)
    (hguess : ∀ D : Ordinal.Club Height.lambda.ord,
      ∃ a : Height.S, P a ∧ (C a).carrier ⊆ D.carrier)
    (k : ℕ) :
    ∃ a b : Height.S, P a ∧ P b ∧ a.1 < b.1 ∧
      CompatibleThrough C q a b k := by
  obtain ⟨a, b, hPa, hPb, hab, hrel⟩ :=
    Height.realizeRanks C P hguess (ranksThrough q k)
      (ranksThrough_pairwise q k)
  refine ⟨a, b, hPa, hPb, hab, ?_⟩
  intro j hj i hsi hin
  let p := blockStart q j + i
  have hp : p < (ranksThrough q k).length := by
    simpa only [length_ranksThrough] using
      block_position_lt q hj ⟨i, hin⟩
  have hp' : p < (Height.initial C a (ranksThrough q k).length).length := by
    simpa only [Height.length_initial] using hp
  have hr := hrel.get hp hp'
  have hrank : (ranksThrough q k).get ⟨p, hp⟩ =
      blockStart q j + (i - scale q j) := by
    simpa [p] using getElem_ranksThrough_block q hj ⟨i, hin⟩
  have hpoint : (Height.initial C a (ranksThrough q k).length).get ⟨p, hp'⟩ =
      ⟨Height.point C a p, (Height.point_lt_height C a p).trans a.2.1⟩ := by
    simp [Height.initial]
  rw [hrank, hpoint] at hr
  have hrpos : blockStart q j + (i - scale q j) ≠ 0 := by
    have : 0 < i - scale q j := Nat.sub_pos_of_lt hsi
    omega
  rw [Height.lowerPoint, if_neg hrpos] at hr
  have hidx : blockStart q j + (i - scale q j) - 1 =
      blockStart q j + (i - scale q j - 1) := by
    have : 0 < i - scale q j := Nat.sub_pos_of_lt hsi
    omega
  change
    Height.point C b (blockStart q j + (i - scale q j - 1)) <
        Height.point C a (blockStart q j + i) ∧
      Height.point C a (blockStart q j + i) <
        Height.point C b (blockStart q j + (i - scale q j))
  simpa [Height.upperPoint, p, hidx] using hr

end Blocks
end
/-! ### Upstream module `ErdosProblems/Erdos110/GraphLemmas.lean` -/

/-!
# Finite graph lemmas for Erdős Problem 110

The key lemma below avoids a missing library equivalence between
bipartiteness and absence of odd cycles.  A spanning forest supplies a
two-coloring.  Any edge violating that coloring closes a forest path to a
short odd walk, which can then be ruled out after applying a homomorphism.
-/

noncomputable section

namespace GraphLemmas

/-- A finite graph is two-colorable if it maps to a graph with no odd closed
walk of length at most the number of its vertices. -/
theorem colorable_two_of_hom_no_short_odd_walk
    {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (K : SimpleGraph W) (f : G →g K)
    (hK : ∀ (u : W) (p : K.Walk u u), Odd p.length →
      p.length ≤ Fintype.card V → False) :
    G.Colorable 2 := by
  classical
  obtain ⟨F, hFG, hFac, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  let cF : F.Coloring Bool :=
    F.recolorOfEquiv finTwoEquiv hFac.coloringTwo
  let cG : G.Coloring Bool := SimpleGraph.Coloring.mk (fun v ↦ cF v) (by
    intro u v huv huvColor
    have huvReach : F.Reachable u v := by
      rw [hreach]
      exact huv.reachable
    let p : F.Walk u v := huvReach.some.toPath
    have hpPath : p.IsPath := huvReach.some.toPath.prop
    have hpEven : Even p.length := by
      apply (cF.even_length_iff_congr p).2
      rw [huvColor]
    let inc : F →g G := SimpleGraph.Hom.ofLE hFG
    let w : G.Walk u u := (p.map inc).concat huv.symm
    have hwOdd : Odd w.length := by
      simp only [w, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_map]
      exact hpEven.add_one
    have hwBound : w.length ≤ Fintype.card V := by
      simp only [w, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_map]
      exact hpPath.length_lt
    exact hK (f u) (w.map f) (by simpa using hwOdd) (by simpa using hwBound))
  simpa using cG.colorable

end GraphLemmas
end
/-! ### Upstream module `ErdosProblems/Erdos110/Construction.lean` -/

/-!
# The Lambie--Hanson graph

Vertices are natural-valued histories indexed by the stationary height set.
For each upper vertex and label there is at most one chosen lower restriction.
Eligibility records all finite Specker block conditions through the label.
-/

noncomputable section

open _root_.Cardinal _root_.Set

namespace Construction

open Erdos110.Height Blocks

variable (C : (a : Height.S) → Ordinal.Club a.1)
variable (q : ℕ → ℕ)

/-- A tagged natural-valued history. -/
structure Vertex : Type 1 where
  height : Height.S
  value : (a : Height.S) → a.1 < height.1 → ℕ

@[ext] theorem Vertex.ext {x y : Vertex}
    (hh : x.height = y.height)
    (hv : ∀ a ha hb, x.value a ha = y.value a hb) : x = y := by
  cases x with
  | mk xh xv =>
    cases y with
    | mk yh yv =>
      dsimp at hh
      subst yh
      congr
      funext a ha
      exact hv a ha ha

/-- Restriction of a history to a smaller stationary height. -/
def restrict (v : Vertex) (a : Height.S) (ha : a.1 < v.height.1) :
    Vertex where
  height := a
  value b hb := v.value b (hb.trans ha)

/-- An eligible lower height for one labeled edge entering `v`. -/
structure Candidate (v : Vertex) (k : ℕ) : Type 1 where
  lower : Height.S
  lower_lt : lower.1 < v.height.1
  label_eq : v.value lower lower_lt = k
  compatible : CompatibleThrough C q lower v.height k

/-- The uniquely selected incoming lower vertex for label `k`, if one exists. -/
def chosen (v : Vertex) (k : ℕ) : Option Vertex := by
  classical
  exact if h : Nonempty (Candidate C q v k) then
    some (restrict v h.some.lower h.some.lower_lt)
  else none

theorem chosen_spec {v x : Vertex} {k : ℕ}
    (h : chosen C q v k = some x) :
    ∃ e : Candidate C q v k,
      x = restrict v e.lower e.lower_lt := by
  rw [chosen] at h
  split at h
  next he =>
    refine ⟨he.some, ?_⟩
    exact Option.some.inj h |>.symm
  next he => simp at h

theorem chosen_exists (v : Vertex) (k : ℕ)
    (e : Candidate C q v k) :
    ∃ x : Vertex, chosen C q v k = some x := by
  rw [chosen, dif_pos ⟨e⟩]
  exact ⟨_, rfl⟩

theorem chosen_lower {v x : Vertex} {k : ℕ}
    (h : chosen C q v k = some x) : x.height.1 < v.height.1 := by
  obtain ⟨e, rfl⟩ := chosen_spec C q h
  exact e.lower_lt

theorem chosen_compatible {v x : Vertex} {k : ℕ}
    (h : chosen C q v k = some x) :
    CompatibleThrough C q x.height v.height k := by
  obtain ⟨e, rfl⟩ := chosen_spec C q h
  exact e.compatible

/-- An oriented label-`k` edge, from the selected lower restriction to its
upper history. -/
def Directed (k : ℕ) (x y : Vertex) : Prop :=
  chosen C q y k = some x

/-- The Lambie--Hanson graph. -/
def graph : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun x y ↦ ∃ k, Directed C q k x y

theorem adj_iff {x y : Vertex} :
    (graph C q).Adj x y ↔
      x ≠ y ∧ ∃ k, Directed C q k x y ∨ Directed C q k y x := by
  rw [graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨hne, k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨hne, k, Or.inr hk⟩
  · rintro ⟨hne, k, hk | hk⟩
    · exact ⟨hne, Or.inl ⟨k, hk⟩⟩
    · exact ⟨hne, Or.inr ⟨k, hk⟩⟩

theorem adj_has_label {x y : Vertex} (h : (graph C q).Adj x y) :
    ∃ k, Directed C q k x y ∨ Directed C q k y x :=
  (adj_iff C q).1 h |>.2

private theorem vertexHeight_wf :
    WellFounded (fun x y : Vertex ↦ x.height.1 < y.height.1) := by
  exact Ordinal.lt_wf.onFun

private def layerStep (k : ℕ) (v : Vertex)
    (rec : ∀ w : Vertex, w.height.1 < v.height.1 → Bool) : Bool := by
  classical
  exact if h : ∃ w, chosen C q v k = some w then
    !(rec h.choose (chosen_lower C q h.choose_spec))
  else false

/-- The canonical two-coloring of one label layer, defined recursively by
toggling the color of its unique selected parent. -/
def layerColor (k : ℕ) : Vertex → Bool :=
  vertexHeight_wf.fix (fun v rec ↦ layerStep C q k v rec)

theorem layerColor_eq (k : ℕ) (v : Vertex) :
    layerColor C q k v =
      layerStep C q k v (fun w _ ↦ layerColor C q k w) := by
  rw [layerColor, WellFounded.fix_eq]

theorem layerColor_ne {k : ℕ} {x y : Vertex}
    (h : Directed C q k x y) : layerColor C q k x ≠ layerColor C q k y := by
  have h' : chosen C q y k = some x := h
  let hex : ∃ w, chosen C q y k = some w := ⟨x, h'⟩
  rw [layerColor_eq C q k y, layerStep, dif_pos hex]
  have hchoose : hex.choose = x := by
    exact Option.some.inj (hex.choose_spec.symm.trans h')
  change layerColor C q k x ≠ !layerColor C q k hex.choose
  rw [hchoose]
  simp

private theorem succ_lt_omegaOne (o : Ordinal.{0})
    (ho : o < Ordinal.omega.{0} 1) :
    Order.succ o < Ordinal.omega.{0} 1 := by
  rw [Cardinal.lt_omega_iff_card_lt]
  change (o + 1).card < Cardinal.aleph 1
  rw [Ordinal.card_add_one]
  have hocard : o.card ≤ Cardinal.aleph 0 := by
    simpa only [Cardinal.aleph_zero] using
      Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp ho)
  exact lt_of_le_of_lt
    (Cardinal.add_le_aleph0.2 ⟨by simpa only [Cardinal.aleph_zero] using hocard, by simp⟩)
    Cardinal.aleph0_lt_aleph_one

private theorem countableSuccSup_lt_omegaOne
    (f : ℕ → Set.Iio (Ordinal.omega.{0} 1)) :
    (⨆ k, Order.succ (f k).1) < Ordinal.omega.{0} 1 := by
  apply Ordinal.iSup_lt_ord_lift'
    (ι := ℕ) (f := fun k ↦ Order.succ (f k).1)
  · rw [Cardinal.mk_nat]
    rw [← Cardinal.ord_aleph, Cardinal.isRegular_aleph_one.cof_ord]
    simpa only [Cardinal.lift_id] using
      Cardinal.aleph0_lt_aleph_one
  · exact fun k ↦ succ_lt_omegaOne (f k).1 (f k).2

private def freshColor (f : ℕ → Set.Iio (Ordinal.omega.{0} 1)) :
    Set.Iio (Ordinal.omega.{0} 1) :=
  ⟨⨆ k, Order.succ (f k).1, countableSuccSup_lt_omegaOne f⟩

private theorem lt_freshColor
    (f : ℕ → Set.Iio (Ordinal.omega.{0} 1)) (k : ℕ) :
    (f k).1 < (freshColor f).1 := by
  have hb : BddAbove (Set.range fun k ↦ Order.succ (f k).1) :=
    ⟨Ordinal.omega 1, by
      rintro _ ⟨k, rfl⟩
      exact (succ_lt_omegaOne (f k).1 (f k).2).le⟩
  exact (Order.lt_succ _).trans_le
    (le_ciSup (f := fun k ↦ Order.succ (f k).1) hb k)

private def omegaStep (v : Vertex)
    (rec : ∀ w : Vertex, w.height.1 < v.height.1 →
      Set.Iio (Ordinal.omega.{0} 1)) : Set.Iio (Ordinal.omega.{0} 1) := by
  classical
  let lowerColor : ℕ → Set.Iio (Ordinal.omega.{0} 1) := fun k ↦
    if h : ∃ w, chosen C q v k = some w then
      rec h.choose (chosen_lower C q h.choose_spec)
    else ⟨0, Ordinal.omega_pos 1⟩
  exact freshColor lowerColor

/-- A proper `ω₁`-coloring, obtained by avoiding the countably many selected
lower-neighbor colors at every height. -/
def omegaColor : Vertex → Set.Iio (Ordinal.omega.{0} 1) :=
  vertexHeight_wf.fix (fun v rec ↦ omegaStep C q v rec)

theorem omegaColor_eq (v : Vertex) :
    omegaColor C q v = omegaStep C q v (fun w _ ↦ omegaColor C q w) := by
  rw [omegaColor, WellFounded.fix_eq]

theorem omegaColor_lt_of_directed {k : ℕ} {x y : Vertex}
    (h : Directed C q k x y) :
    (omegaColor C q x).1 < (omegaColor C q y).1 := by
  classical
  have h' : chosen C q y k = some x := h
  let hex : ∃ w, chosen C q y k = some w := ⟨x, h'⟩
  have hchoose : hex.choose = x :=
    Option.some.inj (hex.choose_spec.symm.trans h')
  rw [omegaColor_eq C q y]
  change (omegaColor C q x).1 <
    (freshColor (fun j ↦ if hj : ∃ w, chosen C q y j = some w then
      omegaColor C q hj.choose else ⟨0, Ordinal.omega_pos 1⟩)).1
  have hlt := lt_freshColor
    (fun j ↦ if hj : ∃ w, chosen C q y j = some w then
      omegaColor C q hj.choose else ⟨0, Ordinal.omega_pos 1⟩) k
  simp only [dif_pos hex] at hlt
  simpa only [hchoose] using hlt

theorem has_omegaOne_coloring :
    Nonempty ((graph C q).Coloring (Set.Iio (Ordinal.omega.{0} 1))) := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ omegaColor C q v) ?_⟩
  intro x y hxy
  obtain ⟨k, hk | hk⟩ := adj_has_label C q hxy
  · intro heq
    exact (omegaColor_lt_of_directed C q hk).ne
      (congrArg Subtype.val heq)
  · intro heq
    exact (omegaColor_lt_of_directed C q hk).ne
      (congrArg Subtype.val heq.symm)

private theorem heightS_wf :
    WellFounded (fun a b : Height.S ↦ a.1 < b.1) := by
  exact Ordinal.lt_wf.onFun

private def historyVertex (a : Height.S)
    (rec : ∀ b : Height.S, b.1 < a.1 → ℕ) : Vertex where
  height := a
  value := rec

/-- The diagonal history induced by a hypothetical countable coloring. -/
def diagonal (c : (graph C q).Coloring ℕ) : Height.S → ℕ :=
  heightS_wf.fix fun a rec ↦ c (historyVertex a rec)

theorem diagonal_eq (c : (graph C q).Coloring ℕ) (a : Height.S) :
    diagonal C q c a = c (historyVertex a
      (fun b _ ↦ diagonal C q c b)) := by
  rw [diagonal, WellFounded.fix_eq]

/-- The fully assembled history at height `a` for a diagonal function. -/
def diagonalVertex (c : (graph C q).Coloring ℕ) (a : Height.S) :
    Vertex := historyVertex a (fun b _ ↦ diagonal C q c b)

theorem diagonal_color (c : (graph C q).Coloring ℕ) (a : Height.S) :
    c (diagonalVertex C q c a) = diagonal C q c a := by
  exact (diagonal_eq C q c a).symm

theorem restrict_diagonalVertex (c : (graph C q).Coloring ℕ)
    {a b : Height.S} (hab : a.1 < b.1) :
    restrict (diagonalVertex C q c b) a hab = diagonalVertex C q c a := by
  apply Vertex.ext rfl
  intro d hd₁ hd₂
  rfl

/-- Club guessing and simultaneous block realization contradict every
countable proper coloring of the construction. -/
theorem no_nat_coloring
    (hC : Ordinal.IsClubGuessing C Height.lambda.ord) :
    IsEmpty ((graph C q).Coloring ℕ) := by
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨k, hk⟩ := Height.exists_guessing_color C hC (diagonal C q c)
  let P : Height.S → Prop := fun a ↦ diagonal C q c a = k
  have hguess : ∀ D : Ordinal.Club Height.lambda.ord,
      ∃ a : Height.S, P a ∧ (C a).carrier ⊆ D.carrier := by
    intro D
    obtain ⟨a, ha, hsub⟩ := hk D
    exact ⟨a, ha, hsub⟩
  obtain ⟨a, b, hPa, hPb, hab, hcompat⟩ :=
    Blocks.realizeBlocks C q P hguess k
  let y := diagonalVertex C q c b
  let e : Candidate C q y k :=
    ⟨a, hab, (show diagonal C q c a = k from hPa), hcompat⟩
  obtain ⟨x, hx⟩ := chosen_exists C q y k e
  have hadj : (graph C q).Adj x y := by
    rw [adj_iff C q]
    refine ⟨?_, k, Or.inl hx⟩
    intro hxy
    exact (chosen_lower C q hx).ne (congrArg (fun v : Vertex ↦ v.height.1) hxy)
  have hxform := chosen_spec C q hx
  obtain ⟨e', rfl⟩ := hxform
  have hrestrict : restrict y e'.lower e'.lower_lt =
      diagonalVertex C q c e'.lower := by
    exact restrict_diagonalVertex C q c e'.lower_lt
  have heP : diagonal C q c e'.lower = k := by
    simpa [y, diagonalVertex, historyVertex] using e'.label_eq
  have hcx : c (restrict y e'.lower e'.lower_lt) = k := by
    rw [hrestrict, diagonal_color C q c, heP]
  have hcy : c y = k := by
    simpa [y] using (diagonal_color C q c b).trans hPb
  exact c.valid hadj (hcx.trans hcy.symm)

end Construction
end
/-! ### Upstream module `ErdosProblems/Erdos110/FiniteEstimate.lean` -/

/-!
# The finite-subgraph estimate

For a fixed stage `k`, high-label edges map to the `k`th Specker relation.
A spanning-forest argument makes that finite tail bipartite.  The remaining
`k` label layers already have their recursive two-colorings, and their
product uses `2^(k+1)` colors.
-/

noncomputable section

open _root_.Set

namespace FiniteEstimate

open Blocks Construction GraphLemmas

variable (C : (a : Height.S) → Ordinal.Club a.1)
variable (q : ℕ → ℕ)

/-- The symmetric Specker graph used by block `k`. -/
def speckerGraph (k : ℕ) :
    SimpleGraph (Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord)) :=
  SimpleGraph.fromRel fun a b ↦ Specker.Up (scale q k) a b

/-- High-label edges of a finite subgraph. -/
def tail (H : (graph C q).Subgraph) (k : ℕ) : SimpleGraph H.verts :=
  SimpleGraph.fromRel fun x y ↦
    H.coe.Adj x y ∧ ∃ j, k ≤ j ∧ Directed C q j x.1 y.1

private theorem blockWidth_large (k : ℕ) :
    scale q k + 1 < blockWidth q k := by
  simp [scale, blockWidth, Specker.width]

private theorem specker_adj_of_up {k : ℕ}
    {a b : Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord)}
    (h : Specker.Up (scale q k) a b) : (speckerGraph q k).Adj a b := by
  rw [speckerGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl h⟩
  intro hab
  subst b
  exact Specker.not_adj_self (blockWidth_large q k) (Or.inl h)

/-- The block map is a graph homomorphism from the high-label tail. -/
def tailHom (H : (graph C q).Subgraph) (k : ℕ) :
    tail C q H k →g speckerGraph q k where
  toFun x := tuple C q x.1.height k
  map_rel' := by
    intro x y hxy
    rw [tail, SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with hxy | hyx
    · obtain ⟨_, j, hkj, hj⟩ := hxy
      apply specker_adj_of_up q
      exact (chosen_compatible C q hj) k hkj
    · obtain ⟨_, j, hkj, hj⟩ := hyx
      exact (specker_adj_of_up q ((chosen_compatible C q hj) k hkj)).symm

private theorem speckerGraph_no_short_odd_walk (k : ℕ)
    (u : Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord))
    (p : (speckerGraph q k).Walk u u)
    (hodd : Odd p.length) (hlen : p.length ≤ q k) : False := by
  let v : ℕ → Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord) :=
    fun i ↦ p.getVert i
  have hedge : ∀ j < p.length,
      Specker.Adj (scale q k) (v j) (v (j + 1)) := by
    intro j hj
    have ha := p.adj_getVert_succ hj
    change (SimpleGraph.fromRel (fun a b :
      Specker.IncSeq (blockWidth q k) (Set.Iio Height.lambda.ord) ↦
        Specker.Up (scale q k) a b)).Adj (v j) (v (j + 1)) at ha
    rw [SimpleGraph.fromRel_adj] at ha
    exact ha.2
  have hclosed : v p.length = v 0 := by
    simp [v, SimpleGraph.Walk.getVert_length]
  have hell : p.length ≤ 2 * scale q k + 1 := by
    dsimp [scale]
    omega
  exact Specker.no_short_odd_closed_walk (scale q k) p.length (by
      simp [scale]) hell (by
      simpa [blockWidth] using Specker.width_bound (scale q k) p.length hell)
    hodd v hedge hclosed

/-- The high-label part of every subgraph with at most `q k` vertices is
two-colorable. -/
theorem tail_colorable_two (H : (graph C q).Subgraph) (k : ℕ)
    [Fintype H.verts] (hcard : Fintype.card H.verts ≤ q k) :
    (tail C q H k).Colorable 2 := by
  apply colorable_two_of_hom_no_short_odd_walk
    (tail C q H k) (speckerGraph q k) (tailHom C q H k)
  intro u p hodd hlen
  exact speckerGraph_no_short_odd_walk q k u p hodd (hlen.trans hcard)

/-- Small subgraphs have the required exponential coloring bound. -/
theorem chromaticNumber_le (H : (graph C q).Subgraph) (k : ℕ)
    (hfin : H.verts.Finite) (hcard : H.verts.ncard ≤ q k) :
    H.coe.chromaticNumber ≤ (2 ^ (k + 1) : ℕ) := by
  classical
  let : Fintype H.verts := hfin.fintype
  have hcard' : Fintype.card H.verts ≤ q k := by
    rwa [Set.fintypeCard_eq_ncard]
  obtain ⟨ct⟩ := tail_colorable_two C q H k hcard'
  let ctBool : (tail C q H k).Coloring Bool :=
    (tail C q H k).recolorOfEquiv finTwoEquiv ct
  let color : H.coe.Coloring (Fin (k + 1) → Bool) :=
    SimpleGraph.Coloring.mk (fun x i ↦
      if hi : i.1 = 0 then ctBool x
      else layerColor C q (i.1 - 1) x.1) (by
        intro x y hxy
        have hglobal : (graph C q).Adj x.1 y.1 := H.coe_adj_sub x y hxy
        obtain ⟨j, hj | hj⟩ := adj_has_label C q hglobal
        · by_cases hkj : k ≤ j
          · have htail : (tail C q H k).Adj x y := by
              rw [tail, SimpleGraph.fromRel_adj]
              exact ⟨hxy.ne, Or.inl ⟨hxy, j, hkj, hj⟩⟩
            intro heq
            have := congrFun heq ⟨0, by omega⟩
            simp only at this
            exact ctBool.valid htail this
          · have hjk : j < k := by omega
            intro heq
            have := congrFun heq ⟨j + 1, by omega⟩
            simp only [Nat.add_sub_cancel] at this
            exact layerColor_ne C q hj this
        · by_cases hkj : k ≤ j
          · have htail : (tail C q H k).Adj x y := by
              rw [tail, SimpleGraph.fromRel_adj]
              exact ⟨hxy.ne, Or.inr ⟨hxy.symm, j, hkj, hj⟩⟩
            intro heq
            have := congrFun heq ⟨0, by omega⟩
            simp only at this
            exact ctBool.valid htail this
          · have hjk : j < k := by omega
            intro heq
            have := congrFun heq ⟨j + 1, by omega⟩
            simp only [Nat.add_sub_cancel] at this
            exact layerColor_ne C q hj this.symm)
  have hc := color.colorable
  simpa using hc.chromaticNumber_le

end FiniteEstimate
end
/-! ### Upstream module `ErdosProblems/Erdos110.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 110.
https://www.erdosproblems.com/forum/thread/110

Informal authors:
- Chris Lambie-Hanson

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos110.md
-/
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 110

There is no uniform eventual bound on the order of finite subgraphs of
prescribed chromatic number in graphs of chromatic number `ℵ₁`.

The mathematical construction and a lemma-by-lemma Leanization plan are in
`tex/110.tex`.
-/

open _root_.Filter _root_.Set

noncomputable section

/-- Exact chromatic number `ℵ₁`: an `ω₁`-coloring exists, but a countable
coloring does not. -/
def IsAlephOneChromatic {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (G.Coloring (Set.Iio (Ordinal.omega.{0} 1))) ∧
    IsEmpty (G.Coloring ℕ)

/-- A graph together with its vertex type.  The universe is fixed only so
that the collection of graphs quantified over below is itself a Lean type. -/
structure BundledGraph where
  Vertex : Type 1
  graph : SimpleGraph Vertex

/-- `F` is the uniform bound proposed in Problem 110.  The subgraph is an
arbitrary (not necessarily induced) Mathlib subgraph, and finiteness is stated
explicitly because `Set.ncard` is zero on infinite sets. -/
def HasUniformBound (F : ℕ → ℕ) : Prop :=
  ∀ X : BundledGraph,
    IsAlephOneChromatic X.graph →
      ∀ᶠ n : ℕ in atTop,
        ∃ H : X.graph.Subgraph,
          H.verts.Finite ∧ H.verts.ncard ≤ F n ∧
            H.coe.chromaticNumber = n

/-- A graph witnessing failure of `F` at arbitrarily large chromatic
numbers.  This is exactly the pointwise negation needed for the eventual
quantifier in `HasUniformBound`. -/
def IsCounterexampleFor (F : ℕ → ℕ) (X : BundledGraph) : Prop :=
  IsAlephOneChromatic X.graph ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ H : X.graph.Subgraph,
        H.verts.Finite → H.verts.ncard ≤ F n →
          H.coe.chromaticNumber ≠ n

/-- An arbitrarily-late pointwise counterexample defeats an eventual uniform
bound. -/
lemma not_hasUniformBound_of_counterexample {F : ℕ → ℕ} {X : BundledGraph}
    (hX : IsCounterexampleFor F X) : ¬HasUniformBound F := by
  intro hF
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (hF X hX.1))
  obtain ⟨n, hnN, hn⟩ := hX.2 N
  obtain ⟨H, hHfin, hHcard, hHchi⟩ := hN n hnN
  exact hn H hHfin hHcard hHchi

/-- The specialized form of Lambie-Hanson's ZFC construction needed for
Problem 110. -/
def LambieHansonConclusion : Prop :=
  ∀ F : ℕ → ℕ, ∃ X : BundledGraph, IsCounterexampleFor F X

/-- Lambie-Hanson's construction immediately gives the exact logical
negation of the proposed uniform bound. -/
lemma not_exists_uniformBound_of_lambieHanson
    (hLH : LambieHansonConclusion) : ¬∃ F : ℕ → ℕ, HasUniformBound F := by
  rintro ⟨F, hF⟩
  obtain ⟨X, hX⟩ := hLH F
  exact not_hasUniformBound_of_counterexample hX hF

/-- The ZFC Lambie--Hanson construction, specialized to the exponentially
spaced chromatic targets needed to refute a proposed bound `F`. -/
theorem lambieHansonConclusion : LambieHansonConclusion := by
  intro F
  let target : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) + 1
  let q : ℕ → ℕ := fun k ↦ F (target k)
  obtain ⟨C, hC⟩ := Height.exists_clubGuessing
  let X : BundledGraph :=
    ⟨Construction.Vertex, Construction.graph C q⟩
  refine ⟨X, ?_, ?_⟩
  · exact ⟨Construction.has_omegaOne_coloring C q,
      Construction.no_nat_coloring C q hC⟩
  · intro N
    let k := N
    have hNk : N ≤ target k := by
      have hpow : N < 2 ^ N := N.lt_two_pow_self
      have hmono : 2 ^ N ≤ 2 ^ (N + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ N)
      dsimp [target, k]
      omega
    refine ⟨target k, hNk, ?_⟩
    intro H hHfin hHcard
    have hsmall : H.coe.chromaticNumber ≤ (2 ^ (k + 1) : ℕ) := by
      apply FiniteEstimate.chromaticNumber_le C q H k hHfin
      simpa [q, target] using hHcard
    intro heq
    rw [heq] at hsmall
    have hsmallNat : target k ≤ 2 ^ (k + 1) := by
      exact_mod_cast hsmall
    dsimp [target] at hsmallNat
    omega

/-- Resolution of Erdős Problem 110: the proposed eventual uniform bound
does not exist. -/
theorem erdos_110 :
    ¬ ∃ F : ℕ → ℕ, HasUniformBound F := by
  exact not_exists_uniformBound_of_lambieHanson lambieHansonConclusion

end

end

#print axioms erdos_110
-- 'Erdos110.erdos_110' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos110
