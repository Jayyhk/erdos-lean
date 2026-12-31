import Mathlib

namespace Erdos1188

/-
# Erdős Problem 1188

Call a set of distinct integers $1<n_1<\cdots<n_k$ with associated congruence classes
$a_i\pmod{n_i}$ a distinct covering system if every integer satisfies at least one of these
congruences. A minimal distinct covering system is one such that no proper subset forms a covering
system. Let $F(x)$ count the number of minimal distinct covering systems with all moduli in $[1,x]$.
Estimate $F(x)$.

`erdos_1188` proves that $\log\log F(x)/\log x \to 1$, that is, $F(x)=\exp(x^{1+o(1)})$.

Formalised by Will Blair in `williamjblair/lean-proofs`
(`starfleet/erdos-1188/Research/SparseAsymptotic.lean`); the 31 modules forming its import closure
are flattened here in dependency order, with the `module` and `public` keywords removed. The final
theorem `erdos_1188` restates upstream's `erdos1188_loglog_ratio_tendsto_one`. Upstream uses Lean
4.31.0; the proof is compiled here with Lean 4.36.0. A few proof steps were updated for it. No
mathematical content is changed.

Declarations that `erdos_1188` does not depend on have been removed.
-/
universe u v

/-! ### Upstream module `Research/Frame.lean` -/

/-!
# Abstract frames

The elementary combinatorial engine behind the large lower-bound construction.
Coordinates are linearly ordered.  For every nonzero value in a coordinate we
choose a hyperplane that fixes that value and may additionally fix any earlier
coordinates to zero.  Together with the all-zero point, these hyperplanes form
a minimal cover.
-/

namespace Research

variable {n : ℕ} (S : Fin n → Type u)
variable [(i : Fin n) → Zero (S i)]
variable [(i : Fin n) → DecidableEq (S i)]

/-- An index for one of the non-axis hyperplanes of a frame. -/
structure FrameChoice where
  index : Fin n
  value : S index
  value_ne_zero : value ≠ 0

/-- `FrameChoice` is the dependent sum of a coordinate and a nonzero value. -/
def frameChoiceEquiv : FrameChoice S ≃ Σ i : Fin n, {a : S i // a ≠ 0} where
  toFun c := ⟨c.index, ⟨c.value, c.value_ne_zero⟩⟩
  invFun c := ⟨c.1, c.2.1, c.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [(i : Fin n) → Fintype (S i)] : Fintype (FrameChoice S) :=
  Fintype.ofEquiv (Σ i : Fin n, {a : S i // a ≠ 0}) (frameChoiceEquiv S).symm

/-- The point which is `c.value` in coordinate `c.index` and zero elsewhere. -/
def frameSpike (c : FrameChoice S) : (i : Fin n) → S i :=
  Pi.single c.index c.value

/-- `fixed c` lists the optional earlier coordinates fixed to zero in the
hyperplane indexed by `c`. -/
def FrameMember (fixed : FrameChoice S → Finset (Fin n))
    (c : FrameChoice S) (x : (i : Fin n) → S i) : Prop :=
  x c.index = c.value ∧ ∀ j ∈ fixed c, x j = 0

/-- The extra member of a frame is the all-zero point. -/
def OnFrameAxis (x : (i : Fin n) → S i) : Prop := ∀ i, x i = 0

/-- The arithmetic/frame condition: optional fixed coordinates are earlier than
that member's distinguished coordinate. -/
def FrameFixesEarlier (fixed : FrameChoice S → Finset (Fin n)) : Prop :=
  ∀ c j, j ∈ fixed c → j < c.index

/-- Every point is either the axis point or belongs to one of the frame
hyperplanes. -/
theorem frame_covers (fixed : FrameChoice S → Finset (Fin n))
    (hfixed : FrameFixesEarlier S fixed) (x : (i : Fin n) → S i) :
    OnFrameAxis S x ∨ ∃ c : FrameChoice S, FrameMember S fixed c x := by
  classical
  by_cases haxis : OnFrameAxis S x
  · exact Or.inl haxis
  · right
    let support : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
    have hs : support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply haxis
      intro i
      by_contra hi
      have himem : i ∈ support := by simp [support, hi]
      simpa [hempty] using himem
    let i : Fin n := support.min' hs
    have hi_mem : i ∈ support := Finset.min'_mem support hs
    have hi : x i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    let c : FrameChoice S := ⟨i, x i, hi⟩
    refine ⟨c, rfl, ?_⟩
    intro j hj
    have hji : j < i := hfixed c j hj
    by_contra hj0
    have hj_mem : j ∈ support := by simp [support, hj0]
    have hij : i ≤ j := Finset.min'_le support j hj_mem
    exact (not_le_of_gt hji) hij

/-- The spike belonging to a frame member lies in that member. -/
theorem frameSpike_mem (fixed : FrameChoice S → Finset (Fin n))
    (hfixed : FrameFixesEarlier S fixed) (c : FrameChoice S) :
    FrameMember S fixed c (frameSpike S c) := by
  constructor
  · simp [frameSpike]
  · intro j hj
    have hne : j ≠ c.index := ne_of_lt (hfixed c j hj)
    simp [frameSpike, hne]

/-- No frame hyperplane other than `c` contains the private point belonging to
`c`. -/
theorem frameSpike_private (fixed : FrameChoice S → Finset (Fin n))
    (c d : FrameChoice S)
    (hmem : FrameMember S fixed d (frameSpike S c)) : d = c := by
  classical
  have hindex : d.index = c.index := by
    by_contra hne
    have hz : frameSpike S c d.index = 0 := by simp [frameSpike, hne]
    exact d.value_ne_zero (by simpa [hz] using hmem.1.symm)
  cases c with
  | mk ci cv hc =>
      cases d with
      | mk di dv hd =>
          simp only at hindex
          subst di
          have hv : dv = cv := by
            simpa [frameSpike] using hmem.1.symm
          subst dv
          rfl

/-- The all-zero point used as the axis member. -/
def frameAxisPoint : (i : Fin n) → S i := fun _ => 0

/-- No non-axis frame hyperplane contains the axis point. -/
theorem frameAxisPoint_private (fixed : FrameChoice S → Finset (Fin n))
    (c : FrameChoice S) : ¬ FrameMember S fixed c (frameAxisPoint S) := by
  intro h
  exact c.value_ne_zero (by simpa [frameAxisPoint] using h.1.symm)

end Research

/-! ### Upstream module `Research/SparseFrame.lean` -/

/-!
# Sparse frames closed by a final coordinate

A usual earlier-coordinate frame leaves only its all-zero axis uncovered.  We
close that axis with one hyperplane for every value of an extra coordinate,
instead of using a single full-support axis member.  If the closing supports
collectively contain every base coordinate, the old frame spikes remain
private after choosing a suitable value in the closing coordinate.
-/

namespace Research

variable {m : ℕ} (S : Fin m → Type u) (T : Type v)
variable [(i : Fin m) → Zero (S i)]
variable [(i : Fin m) → DecidableEq (S i)]
variable [DecidableEq T]

/-- Members are either ordinary members of the base frame or one member for
an arbitrary value of the closing coordinate. -/
abbrev SparseFrameChoice := Sum (FrameChoice S) T

/-- A point in the base product together with its closing-coordinate value. -/
abbrev SparseFramePoint := ((i : Fin m) → S i) × T

/-- Membership in a sparse closed frame.  A closing member fixes its closing
value and fixes a selected set of base coordinates to zero. -/
def SparseFrameMember
    (fixed : FrameChoice S → Finset (Fin m))
    (closingFixed : T → Finset (Fin m))
    (c : SparseFrameChoice S T) (x : SparseFramePoint S T) : Prop :=
  match c with
  | Sum.inl b => FrameMember S fixed b x.1
  | Sum.inr a => x.2 = a ∧ ∀ j ∈ closingFixed a, x.1 j = 0

/-- The base frame plus all closing members covers the enlarged product. -/
theorem sparseFrame_covers
    (fixed : FrameChoice S → Finset (Fin m))
    (closingFixed : T → Finset (Fin m))
    (hfixed : FrameFixesEarlier S fixed)
    (x : SparseFramePoint S T) :
    ∃ c : SparseFrameChoice S T, SparseFrameMember S T fixed closingFixed c x := by
  rcases frame_covers S fixed hfixed x.1 with haxis | ⟨c, hc⟩
  · refine ⟨Sum.inr x.2, rfl, ?_⟩
    intro j _
    exact haxis j
  · exact ⟨Sum.inl c, hc⟩

/-- A closing support system can protect every old frame spike if each base
coordinate occurs in at least one closing support. -/
def ClosingProtects
    (closingFixed : T → Finset (Fin m)) (escape : Fin m → T) : Prop :=
  ∀ i, i ∈ closingFixed (escape i)

/-- Private witness: closing members use the zero base point; base members use
their old spike and select a closing value whose support contains the spike
coordinate. -/
def sparseFrameWitness (escape : Fin m → T)
    (c : SparseFrameChoice S T) : SparseFramePoint S T :=
  match c with
  | Sum.inl b => (frameSpike S b, escape b.index)
  | Sum.inr a => (frameAxisPoint S, a)

/-- Every sparse-frame member has an explicit point contained in no other
member. -/
theorem sparseFrame_private
    (fixed : FrameChoice S → Finset (Fin m))
    (closingFixed : T → Finset (Fin m))
    (hfixed : FrameFixesEarlier S fixed)
    (escape : Fin m → T)
    (hprotect : ClosingProtects T closingFixed escape)
    (c : SparseFrameChoice S T) :
    SparseFrameMember S T fixed closingFixed c (sparseFrameWitness S T escape c) ∧
      ∀ d : SparseFrameChoice S T,
        SparseFrameMember S T fixed closingFixed d
          (sparseFrameWitness S T escape c) → d = c := by
  cases c with
  | inl b =>
      constructor
      · exact frameSpike_mem S fixed hfixed b
      · intro d hd
        cases d with
        | inl e =>
            exact congrArg Sum.inl (frameSpike_private S fixed b e hd)
        | inr a =>
            exfalso
            have ha : a = escape b.index := hd.1.symm
            subst a
            have hz := hd.2 b.index (hprotect b.index)
            have hnz : frameSpike S b b.index ≠ 0 := by
              simpa [frameSpike] using b.value_ne_zero
            exact hnz hz
  | inr a =>
      constructor
      · constructor
        · rfl
        · intro j _
          rfl
      · intro d hd
        cases d with
        | inl b =>
            exact False.elim (frameAxisPoint_private S fixed b hd)
        | inr b =>
            exact congrArg Sum.inr hd.1.symm

end Research

/-! ### Upstream module `Research/Basic.lean` -/

/-!
# Minimal distinct covering systems

This file pins down the objects counted in Erdős Problem 1188.  A congruence
class is stored canonically as `(modulus, residue)` with `2 ≤ modulus` and
`residue < modulus`.  Thus two pairs represent the same class exactly when they
are equal.

The phrase "estimate `F(x)`" in the source problem does not prescribe one
particular asymptotic assertion.  `coveringCount` is the faithful formal object;
all proposed upper or lower estimates must be theorems about this function.
-/

namespace Research

/-- A canonical congruence class, represented by its modulus and least
nonnegative residue.  Validity is imposed separately by `ValidClass`. -/
abbrev CongruenceClass := ℕ × ℕ

/-- The pair `(n,a)` canonically represents `a (mod n)`, with the problem's
condition `1 < n`. -/
def ValidClass (c : CongruenceClass) : Prop := 2 ≤ c.1 ∧ c.2 < c.1

/-- An integer belongs to the congruence class `(n,a)`. -/
def Satisfies (z : ℤ) (c : CongruenceClass) : Prop :=
  z % (c.1 : ℤ) = (c.2 : ℤ)

/-- Every integer lies in at least one member of `S`. -/
def Covers (S : Finset CongruenceClass) : Prop :=
  ∀ z : ℤ, ∃ c ∈ S, Satisfies z c

/-- No two classes in `S` have the same modulus. -/
def HasDistinctModuli (S : Finset CongruenceClass) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ S → ∀ ⦃c₂⦄, c₂ ∈ S → c₁.1 = c₂.1 → c₁ = c₂

/-- A direct transcription of a minimal distinct covering system: all classes
are canonical and have modulus greater than one, the moduli are distinct, the
classes cover every integer, and no proper subfamily covers every integer. -/
def IsMinimalDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧
  HasDistinctModuli S ∧
  Covers S ∧
  ∀ T : Finset CongruenceClass, T ⊂ S → ¬ Covers T

/-- All canonical congruence classes whose moduli lie in `[2,x]`. -/
def ClassesUpTo (x : ℕ) : Finset CongruenceClass :=
  (Finset.Icc 2 x).biUnion fun n =>
    (Finset.range n).image fun a => (n, a)

/-- The finite collection of all minimal distinct covering systems with every
modulus at most `x`.  Classical decidability is used only to filter a finite
powerset by the mathematical covering predicate. -/
noncomputable def MinimalDistinctCoveringSystemsUpTo (x : ℕ) :
    Finset (Finset CongruenceClass) := by
  classical
  exact (ClassesUpTo x).powerset.filter IsMinimalDistinctCoveringSystem

/-- The counting function `F(x)` in Erdős Problem 1188. -/
noncomputable def coveringCount (x : ℕ) : ℕ :=
  (MinimalDistinctCoveringSystemsUpTo x).card

end Research

/-! ### Upstream module `Research/Periodic.lean` -/

namespace Research

/-- Exact finite-period coverage test used by the independent checker. -/
def CoversResidues (N : ℕ) (S : Finset CongruenceClass) : Prop :=
  ∀ r : Fin N, ∃ c ∈ S, Satisfies (r.val : ℤ) c

/-- The canonical residue in `Fin N` of an integer, for positive `N`. -/
def intResidueFin (z : ℤ) (N : ℕ) (hN : N ≠ 0) : Fin N :=
  ⟨z.natMod (N : ℤ), Int.natMod_lt hN⟩

/-- Reducing an integer first modulo a common multiple `N` does not change
membership in a class whose modulus divides `N`. -/
theorem satisfies_intResidueFin_iff {N : ℕ} (hN : 0 < N) (z : ℤ)
    (c : CongruenceClass) (hdvd : c.1 ∣ N) :
    Satisfies ((intResidueFin z N (Nat.ne_of_gt hN)).val : ℤ) c ↔ Satisfies z c := by
  unfold Satisfies
  have hval : ((intResidueFin z N (Nat.ne_of_gt hN)).val : ℤ) = z % (N : ℤ) := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast (Nat.ne_of_gt hN)))
  rw [hval]
  have hdvdZ : (c.1 : ℤ) ∣ (N : ℤ) := by exact_mod_cast hdvd
  have heq : z % (N : ℤ) % (c.1 : ℤ) = z % (c.1 : ℤ) := by
    apply Int.ModEq.eq
    exact Int.ModEq.of_dvd hdvdZ (Int.mod_modEq z (N : ℤ))
  rw [heq]

/-- If every modulus divides a positive `N`, checking all residues modulo `N`
is exactly equivalent to checking every integer. -/
theorem covers_iff_coversResidues {N : ℕ} (hN : 0 < N)
    (S : Finset CongruenceClass) (hdiv : ∀ c ∈ S, c.1 ∣ N) :
    Covers S ↔ CoversResidues N S := by
  constructor
  · intro h r
    exact h (r.val : ℤ)
  · intro h z
    obtain ⟨c, hcS, hc⟩ := h (intResidueFin z N (Nat.ne_of_gt hN))
    exact ⟨c, hcS, (satisfies_intResidueFin_iff hN z c (hdiv c hcS)).mp hc⟩

end Research

/-! ### Upstream module `Research/Transport.lean` -/

/-!
# Transporting finite private-point covers to congruence systems
-/

namespace Research

variable {M : Type u} [Fintype M] [DecidableEq M]
variable {X : Type v}

/-- A finite indexed cover with private witnesses, represented as congruence
classes on one common period, transports to a minimal distinct covering system
of the integers. -/
theorem minimalDistinctCover_of_equiv
    {N : ℕ} (hN : 0 < N)
    (member : M → X → Prop)
    (witness : M → X)
    (hcover : ∀ x : X, ∃ m : M, member m x)
    (hprivate : ∀ m : M, member m (witness m) ∧
      ∀ d : M, member d (witness m) → d = m)
    (e : Fin N ≃ X)
    (cls : M → CongruenceClass)
    (hvalid : ∀ m : M, ValidClass (cls m))
    (hdiv : ∀ m : M, (cls m).1 ∣ N)
    (hmodinj : Function.Injective fun m : M => (cls m).1)
    (hcorr : ∀ (m : M) (r : Fin N),
      member m (e r) ↔ Satisfies (r.val : ℤ) (cls m)) :
    IsMinimalDistinctCoveringSystem (Finset.univ.image cls) := by
  classical
  let S : Finset CongruenceClass := Finset.univ.image cls
  have hcls_inj : Function.Injective cls := by
    intro a b hab
    apply hmodinj
    exact congrArg Prod.fst hab
  have hvalidS : ∀ c ∈ S, ValidClass c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨m, -, rfl⟩
    exact hvalid m
  have hdivS : ∀ c ∈ S, c.1 ∣ N := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨m, -, rfl⟩
    exact hdiv m
  have hcoverResidues : CoversResidues N S := by
    intro r
    obtain ⟨m, hm⟩ := hcover (e r)
    exact ⟨cls m, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩,
      (hcorr m r).mp hm⟩
  have hcovers : Covers S :=
    (covers_iff_coversResidues hN S hdivS).mpr hcoverResidues
  have hdistinct : HasDistinctModuli S := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases Finset.mem_image.mp hc₁ with ⟨m₁, -, hm₁⟩
    rcases Finset.mem_image.mp hc₂ with ⟨m₂, -, hm₂⟩
    subst c₁
    subst c₂
    exact congrArg cls (hmodinj heq)
  refine ⟨hvalidS, hdistinct, hcovers, ?_⟩
  intro T hT hTCovers
  obtain ⟨c, hcS, hcT⟩ := Finset.exists_of_ssubset hT
  rcases Finset.mem_image.mp hcS with ⟨m, -, rfl⟩
  let r : Fin N := e.symm (witness m)
  obtain ⟨d, hdT, hdSat⟩ := hTCovers (r.val : ℤ)
  have hdS : d ∈ S := hT.subset hdT
  rcases Finset.mem_image.mp hdS with ⟨m', -, hm'⟩
  subst d
  have hmemb : member m' (witness m) := by
    have heval : e r = witness m := e.apply_symm_apply (witness m)
    rw [← heval]
    exact (hcorr m' r).mpr hdSat
  have hmm : m' = m := (hprivate m).2 m' hmemb
  subst m'
  exact hcT (by simpa using hdT)

end Research

/-! ### Upstream module `Research/Squarefree.lean` -/

namespace Research

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def natResidueFin (r d : ℕ) (hd : d ≠ 0) : Fin d :=
  ⟨r % d, Nat.mod_lt r (Nat.pos_of_ne_zero hd)⟩

theorem satisfies_nat_iff_fin_eq {d r a : ℕ} (hd : 0 < d) (ha : a < d) :
    Satisfies (r : ℤ) (d, a) ↔
      natResidueFin r d (Nat.ne_of_gt hd) = (⟨a, ha⟩ : Fin d) := by
  unfold Satisfies
  rw [← Int.natCast_mod]
  norm_cast
  constructor
  · intro h
    apply Fin.ext
    simpa [natResidueFin] using h
  · intro h
    have hv := congrArg Fin.val h
    simpa [natResidueFin] using hv

theorem zmod_finEquiv_apply (n : ℕ) [NeZero n] (r : Fin n) :
    ZMod.finEquiv n r = (r.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply Fin.ext
    change r.val = r.val % (n + 1)
    exact (Nat.mod_eq_of_lt r.isLt).symm

noncomputable def crtFinEquiv (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) :
    Fin (∏ i, q i) ≃ ((i : ι) → ZMod (q i)) := by
  letI : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => Nat.ne_of_gt (hq i)⟩
  exact (ZMod.finEquiv (∏ i, q i)).toEquiv.trans (ZMod.prodEquivPi q hcop).toEquiv

theorem crtFinEquiv_apply (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (r : Fin (∏ i, q i)) (i : ι) :
    crtFinEquiv q hq hcop r i = (r.val : ZMod (q i)) := by
  letI : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => Nat.ne_of_gt (hq i)⟩
  change (ZMod.prodEquivPi q hcop (ZMod.finEquiv (∏ i, q i) r)) i = _
  rw [zmod_finEquiv_apply]
  simp [ZMod.prodEquivPi, Ideal.quotientInfRingEquivPiQuotient]

/-- Product of a selected subfamily of pairwise-coprime moduli. -/
def subsetModulus (q : ι → ℕ) (J : Finset ι) : ℕ := ∏ j : ↥J, q j

theorem subsetModulus_pos (q : ι → ℕ) (hq : ∀ i, 0 < q i) (J : Finset ι) :
    0 < subsetModulus q J := by
  apply Finset.prod_pos
  intro j _
  exact hq j

noncomputable def subsetCrtFinEquiv (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (J : Finset ι) :
    Fin (subsetModulus q J) ≃ ((j : ↥J) → ZMod (q j)) := by
  apply crtFinEquiv (fun j : ↥J => q j)
  · exact fun j => hq j
  · intro a b hab
    apply hcop
    intro heq
    apply hab
    exact Subtype.ext heq

/-- Canonical CRT residue having the prescribed coordinates on `J`. -/
noncomputable def subsetCrtResidue (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (J : Finset ι) (v : (j : ↥J) → ZMod (q j)) : ℕ :=
  ((subsetCrtFinEquiv q hq hcop J).symm v).val

noncomputable def subsetCrtClass (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (J : Finset ι) (v : (j : ↥J) → ZMod (q j)) : CongruenceClass :=
  (subsetModulus q J, subsetCrtResidue q hq hcop J v)

theorem subsetModulus_eq_prod (q : ι → ℕ) (J : Finset ι) :
    subsetModulus q J = ∏ j ∈ J, q j := by
  unfold subsetModulus
  symm
  exact Finset.prod_subtype J (fun _ => Iff.rfl) q

theorem subsetModulus_dvd_full (q : ι → ℕ) (J : Finset ι) :
    subsetModulus q J ∣ ∏ i, q i := by
  rw [subsetModulus_eq_prod]
  exact Finset.prod_dvd_prod_of_subset J Finset.univ q (Finset.subset_univ J)

/-- A nonempty CRT support with factors at least two gives a valid canonical
congruence class. -/
theorem subsetCrtClass_valid (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (J : Finset ι) (hJ : J.Nonempty)
    (v : (j : ↥J) → ZMod (q j)) :
    (2 ≤ (subsetCrtClass q (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i)) hcop J v).1) ∧
      (subsetCrtClass q (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i)) hcop J v).2 <
        (subsetCrtClass q (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i)) hcop J v).1 := by
  let hqpos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i)
  obtain ⟨i, hi⟩ := hJ
  have hfac : q i ∣ subsetModulus q J := by
    rw [subsetModulus_eq_prod]
    exact Finset.dvd_prod_of_mem q hi
  constructor
  · exact le_trans (hq i) (Nat.le_of_dvd (subsetModulus_pos q hqpos J) hfac)
  · exact ((subsetCrtFinEquiv q hqpos hcop J).symm v).isLt

/-- A CRT class fixes exactly the selected coordinates to their prescribed
values. -/
theorem satisfies_subsetCrtClass_iff (q : ι → ℕ)
    (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (J : Finset ι) (v : (j : ↥J) → ZMod (q j))
    (r : Fin (∏ i, q i)) :
    Satisfies (r.val : ℤ) (subsetCrtClass q hq hcop J v) ↔
      ∀ j : ↥J, crtFinEquiv q hq hcop r j = v j := by
  let d := subsetModulus q J
  have hd : 0 < d := subsetModulus_pos q hq J
  have ha : subsetCrtResidue q hq hcop J v < d :=
    ((subsetCrtFinEquiv q hq hcop J).symm v).isLt
  change Satisfies (r.val : ℤ) (d, subsetCrtResidue q hq hcop J v) ↔ _
  rw [satisfies_nat_iff_fin_eq hd ha]
  let rf : Fin d := natResidueFin r.val d (Nat.ne_of_gt hd)
  let af : Fin d := ⟨subsetCrtResidue q hq hcop J v, ha⟩
  have hresFin : af = (subsetCrtFinEquiv q hq hcop J).symm v := by
    apply Fin.ext
    rfl
  have hfactor (j : ↥J) : q j ∣ d := by
    exact Finset.dvd_prod_of_mem (fun k : ↥J => q k) (Finset.mem_univ j)
  have hcast (j : ↥J) : (rf.val : ZMod (q j)) = (r.val : ZMod (q j)) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    apply Nat.ModEq.of_dvd (hfactor j)
    exact Nat.mod_modEq r.val d
  have hsub (j : ↥J) :
      subsetCrtFinEquiv q hq hcop J rf j = (r.val : ZMod (q j)) := by
    change crtFinEquiv (fun k : ↥J => q k) _ _ rf j = _
    exact (crtFinEquiv_apply _ _ _ rf j).trans (hcast j)
  constructor
  · intro heq j
    have heq' : rf = af := by simpa [rf, af] using heq
    rw [crtFinEquiv_apply q hq hcop]
    rw [← hsub j, heq']
    change subsetCrtFinEquiv q hq hcop J af j = _
    rw [hresFin, Equiv.apply_symm_apply]
  · intro hall
    apply (subsetCrtFinEquiv q hq hcop J).injective
    funext j
    change subsetCrtFinEquiv q hq hcop J rf j =
      subsetCrtFinEquiv q hq hcop J af j
    rw [hsub j, hresFin, Equiv.apply_symm_apply]
    rw [← hall j]
    exact (crtFinEquiv_apply q hq hcop r j).symm

end Research

/-! ### Upstream module `Research/SupportInjective.lean` -/

namespace Research

variable {ι : Type u} [DecidableEq ι]

/-- Products of subsets of pairwise-coprime integers greater than one uniquely
determine their support. -/
theorem coprime_subsetProduct_injective
    (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) :
    Function.Injective (fun J : Finset ι => ∏ j ∈ J, q j) := by
  intro A B hprod
  apply Finset.ext
  intro i
  constructor
  · intro hiA
    by_contra hiB
    have hdivA : q i ∣ ∏ j ∈ A, q j := Finset.dvd_prod_of_mem q hiA
    have hdivB : q i ∣ ∏ j ∈ B, q j := by simpa [hprod] using hdivA
    have hcopB : (q i).Coprime (∏ j ∈ B, q j) := by
      apply Nat.Coprime.prod_right
      intro j hjB
      apply hcop
      intro hij
      subst j
      exact hiB hjB
    have hone : q i = 1 := by
      calc
        q i = Nat.gcd (q i) (∏ j ∈ B, q j) :=
          (Nat.gcd_eq_left_iff_dvd.mpr hdivB).symm
        _ = 1 := hcopB
    have hqi := hq i
    omega
  · intro hiB
    by_contra hiA
    have hdivB : q i ∣ ∏ j ∈ B, q j := Finset.dvd_prod_of_mem q hiB
    have hdivA : q i ∣ ∏ j ∈ A, q j := by simpa [hprod] using hdivB
    have hcopA : (q i).Coprime (∏ j ∈ A, q j) := by
      apply Nat.Coprime.prod_right
      intro j hjA
      apply hcop
      intro hij
      subst j
      exact hiA hjA
    have hone : q i = 1 := by
      calc
        q i = Nat.gcd (q i) (∏ j ∈ A, q j) :=
          (Nat.gcd_eq_left_iff_dvd.mpr hdivA).symm
        _ = 1 := hcopA
    have hqi := hq i
    omega

end Research

/-! ### Upstream module `Research/ArithmeticFrame.lean` -/

/-!
# Squarefree arithmetic frames
-/

namespace Research

variable {n : ℕ} (q : Fin n → ℕ)

abbrev ZModCoordinates (q : Fin n → ℕ) := (i : Fin n) → ZMod (q i)

/-- Coordinates fixed by a non-axis frame member. -/
def frameSupport
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin n))
    (c : FrameChoice (fun i => ZMod (q i))) : Finset (Fin n) :=
  insert c.index (fixed c)

/-- Values prescribed on the support are the restriction of the private spike. -/
def frameSupportValues
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin n))
    (c : FrameChoice (fun i => ZMod (q i)))
    (j : ↥(frameSupport q fixed c)) : ZMod (q j) :=
  frameSpike (fun i => ZMod (q i)) c j

/-- Frame membership is exactly equality to the spike on the support. -/
theorem frameMember_iff_support
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin n))
    (hfixed : FrameFixesEarlier (fun i => ZMod (q i)) fixed)
    (c : FrameChoice (fun i => ZMod (q i)))
    (x : ZModCoordinates q) :
    FrameMember (fun i => ZMod (q i)) fixed c x ↔
      ∀ j : ↥(frameSupport q fixed c), x j = frameSupportValues q fixed c j := by
  constructor
  · rintro ⟨hindex, hzeros⟩ j
    rcases Finset.mem_insert.mp j.property with hji | hjfixed
    · cases j with
      | mk j hj =>
          simp only [Subtype.coe_mk] at hji ⊢
          subst j
          simpa [frameSupportValues, frameSpike] using hindex
    · have hne : (j : Fin n) ≠ c.index := ne_of_lt (hfixed c j hjfixed)
      rw [hzeros j hjfixed]
      simp [frameSupportValues, frameSpike, hne]
  · intro h
    constructor
    · have hi := h (⟨c.index, Finset.mem_insert_self _ _⟩ : ↥(frameSupport q fixed c))
      simpa [frameSupportValues, frameSpike] using hi
    · intro j hj
      have hne : j ≠ c.index := ne_of_lt (hfixed c j hj)
      have hj' := h (⟨j, Finset.mem_insert_of_mem hj⟩ : ↥(frameSupport q fixed c))
      simpa [frameSupportValues, frameSpike, hne] using hj'

/-- An earlier-coordinate frame has injective supports as soon as choices at
the same distinguished coordinate receive different fixed sets. -/
theorem frameSupport_injective_of_local
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin n))
    (hfixed : FrameFixesEarlier (fun i => ZMod (q i)) fixed)
    (hlocal : ∀ c d, c.index = d.index → fixed c = fixed d → c = d) :
    Function.Injective (frameSupport q fixed) := by
  intro c d hsupport
  have hindex : c.index = d.index := by
    rcases lt_trichotomy c.index d.index with hcd | hcd | hdc
    · have hdmem : d.index ∈ frameSupport q fixed d := Finset.mem_insert_self _ _
      rw [← hsupport] at hdmem
      rcases Finset.mem_insert.mp hdmem with heq | hmem
      · exact False.elim ((ne_of_lt hcd) heq.symm)
      · exact False.elim ((not_lt_of_ge (le_of_lt hcd)) (hfixed c d.index hmem))
    · exact hcd
    · have hcmem : c.index ∈ frameSupport q fixed c := Finset.mem_insert_self _ _
      rw [hsupport] at hcmem
      rcases Finset.mem_insert.mp hcmem with heq | hmem
      · exact False.elim ((ne_of_lt hdc) heq.symm)
      · exact False.elim ((not_lt_of_ge (le_of_lt hdc)) (hfixed d c.index hmem))
  apply hlocal c d hindex
  apply Finset.ext
  intro j
  constructor
  · intro hjc
    have hjmem : j ∈ frameSupport q fixed c := Finset.mem_insert_of_mem hjc
    rw [hsupport] at hjmem
    rcases Finset.mem_insert.mp hjmem with hjd | hjd
    · subst j
      have hcself : c.index ∈ fixed c := by simpa [hindex] using hjc
      exact False.elim ((lt_irrefl _) (hfixed c c.index hcself))
    · exact hjd
  · intro hjd
    have hjmem : j ∈ frameSupport q fixed d := Finset.mem_insert_of_mem hjd
    rw [← hsupport] at hjmem
    rcases Finset.mem_insert.mp hjmem with hjc | hjc
    · subst j
      have hdself : d.index ∈ fixed d := by simpa [hindex] using hjd
      exact False.elim ((lt_irrefl _) (hfixed d d.index hdself))
    · exact hjc

end Research

/-! ### Upstream module `Research/SparseArithmetic.lean` -/

/-!
# Arithmetic realization of sparse closed frames

We index the extra closing coordinate by `none` and the base coordinates by
`some i`.  This makes the dependent CRT product split definitionally into a
base point and one closing value.
-/

namespace Research

variable {m : ℕ} (q : Fin m → ℕ) (P : ℕ)

/-- Add a closing factor, indexed by `none`, to the base CRT factors. -/
def sparseFactors : Option (Fin m) → ℕ
  | none => P
  | some i => q i

@[simp] theorem sparseFactors_none : sparseFactors q P none = P := rfl
@[simp] theorem sparseFactors_some (i : Fin m) : sparseFactors q P (some i) = q i := rfl

/-- The CRT coordinate product is the base product paired with the closing
coordinate. -/
def sparseCoordinatesEquiv :
    ((j : Option (Fin m)) → ZMod (sparseFactors q P j)) ≃
      SparseFramePoint (fun i => ZMod (q i)) (ZMod P) :=
  Equiv.piOptionEquivProd.trans
    (Equiv.prodComm (ZMod P) ((i : Fin m) → ZMod (q i)))

@[simp] theorem sparseCoordinatesEquiv_symm_base
    (x : SparseFramePoint (fun i => ZMod (q i)) (ZMod P)) (i : Fin m) :
    (sparseCoordinatesEquiv q P).symm x (some i) = x.1 i := by
  rfl

@[simp] theorem sparseCoordinatesEquiv_symm_closing
    (x : SparseFramePoint (fun i => ZMod (q i)) (ZMod P)) :
    (sparseCoordinatesEquiv q P).symm x none = x.2 := by
  rfl

/-- Support of a sparse member in the enlarged coordinate type. -/
def sparseFrameSupport
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P)) :
    Finset (Option (Fin m)) :=
  match c with
  | Sum.inl b => (frameSupport q fixed b).map Function.Embedding.some
  | Sum.inr a => insert none ((closingFixed a).map Function.Embedding.some)

/-- Base-support and closing-support injectivity together imply injectivity of
all sparse supports.  The two kinds cannot collide because precisely the
closing supports contain `none`. -/
theorem sparseFrameSupport_injective_of
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (hbase : Function.Injective (frameSupport q fixed))
    (hclosing : Function.Injective closingFixed) :
    Function.Injective (sparseFrameSupport q P fixed closingFixed) := by
  classical
  intro a b hab
  cases a with
  | inl c =>
      cases b with
      | inl d =>
          apply congrArg Sum.inl
          apply hbase
          apply Finset.map_injective Function.Embedding.some
          simpa [sparseFrameSupport] using hab
      | inr d =>
          have hn : none ∉ sparseFrameSupport q P fixed closingFixed (Sum.inl c) := by
            simp [sparseFrameSupport]
          have hm : none ∈ sparseFrameSupport q P fixed closingFixed (Sum.inr d) := by
            simp [sparseFrameSupport]
          exact False.elim (hn (by simpa [hab] using hm))
  | inr c =>
      cases b with
      | inl d =>
          have hm : none ∈ sparseFrameSupport q P fixed closingFixed (Sum.inr c) := by
            simp [sparseFrameSupport]
          have hn : none ∉ sparseFrameSupport q P fixed closingFixed (Sum.inl d) := by
            simp [sparseFrameSupport]
          exact False.elim (hn (by simpa [← hab] using hm))
      | inr d =>
          apply congrArg Sum.inr
          apply hclosing
          have he := congrArg (fun s : Finset (Option (Fin m)) => s.erase none) hab
          apply Finset.map_injective Function.Embedding.some
          simpa [sparseFrameSupport] using he

/-- A canonical point whose restriction to the member support gives the
coordinate values defining that member. -/
def sparseSupportPoint
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P)) :
    (j : Option (Fin m)) → ZMod (sparseFactors q P j) :=
  match c with
  | Sum.inl b => fun j => match j with
      | none => 0
      | some i => frameSpike (fun k => ZMod (q k)) b i
  | Sum.inr a => fun j => match j with
      | none => a
      | some _ => 0

/-- The congruence class represented by a sparse member. -/
noncomputable def sparseArithmeticClass
    (hqpos : ∀ i, 0 < q i) (hPpos : 0 < P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P)) :
    CongruenceClass :=
  subsetCrtClass (sparseFactors q P)
    (fun j => match j with | none => hPpos | some i => hqpos i) hcop
    (sparseFrameSupport q P fixed closingFixed c)
    (fun j => sparseSupportPoint q P c j)

/-- Sparse membership is exactly agreement with the canonical point on the
member's support. -/
theorem sparseFrameMember_iff_support
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (hfixed : FrameFixesEarlier (fun i => ZMod (q i)) fixed)
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P))
    (x : SparseFramePoint (fun i => ZMod (q i)) (ZMod P)) :
    SparseFrameMember (fun i => ZMod (q i)) (ZMod P) fixed closingFixed c x ↔
      ∀ j : ↥(sparseFrameSupport q P fixed closingFixed c),
        (sparseCoordinatesEquiv q P).symm x j = sparseSupportPoint q P c j := by
  classical
  cases c with
  | inl b =>
      change FrameMember (fun i => ZMod (q i)) fixed b x.1 ↔ _
      rw [frameMember_iff_support q fixed hfixed b x.1]
      constructor
      · intro h j
        have hjp := j.property
        simp only [sparseFrameSupport, Finset.mem_map] at hjp
        obtain ⟨k, hk, hkj⟩ := hjp
        have hj : j.val = some k := hkj.symm
        cases j with
        | mk j hjmem =>
            simp only at hj
            subst j
            simpa [sparseSupportPoint, frameSupportValues] using h ⟨k, hk⟩
      · intro h k
        have hkmap : some k.val ∈
            (frameSupport q fixed b).map Function.Embedding.some :=
          Finset.mem_map.mpr ⟨k, k.property, rfl⟩
        have hh := h ⟨some k.val, by simpa [sparseFrameSupport] using hkmap⟩
        simpa [sparseSupportPoint, frameSupportValues] using hh
  | inr a =>
      change (x.2 = a ∧ ∀ j ∈ closingFixed a, x.1 j = 0) ↔ _
      constructor
      · rintro ⟨htop, hzero⟩ j
        have hjmem : j.val ∈ insert none ((closingFixed a).map Function.Embedding.some) := by
          simpa [sparseFrameSupport] using j.property
        rcases Finset.mem_insert.mp hjmem with hjnone | hjsome
        · have hj : j.val = none := hjnone
          cases j with
          | mk j hjmem =>
              simp only at hj
              subst j
              simpa [sparseSupportPoint] using htop
        · rw [Finset.mem_map] at hjsome
          obtain ⟨k, hk, hkj⟩ := hjsome
          have hj : j.val = some k := hkj.symm
          cases j with
          | mk j hjmem =>
              simp only at hj
              subst j
              change x.1 k = (0 : ZMod (q k))
              exact hzero k hk
      · intro h
        constructor
        · have hnone : none ∈ sparseFrameSupport q P fixed closingFixed (Sum.inr a) := by
            simp [sparseFrameSupport]
          have hh := h ⟨none, hnone⟩
          simpa [sparseSupportPoint] using hh
        · intro k hk
          have hkmap : some k ∈ (closingFixed a).map Function.Embedding.some :=
            Finset.mem_map.mpr ⟨k, hk, rfl⟩
          have hsupp : some k ∈ sparseFrameSupport q P fixed closingFixed (Sum.inr a) := by
            simp [sparseFrameSupport, hkmap]
          have hh := h ⟨some k, hsupp⟩
          change x.1 k = (0 : ZMod (q k)) at hh
          exact hh

/-- Pointwise correspondence between sparse product members and CRT classes. -/
theorem sparseFrameMember_iff_satisfies
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (hfixed : FrameFixesEarlier (fun i => ZMod (q i)) fixed)
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P))
    (r : Fin (∏ i, sparseFactors q P i)) :
    SparseFrameMember (fun i => ZMod (q i)) (ZMod P) fixed closingFixed c
      (sparseCoordinatesEquiv q P
        (crtFinEquiv (sparseFactors q P)
          (fun j => match j with
            | none => lt_of_lt_of_le Nat.zero_lt_two hP
            | some i => lt_of_lt_of_le Nat.zero_lt_two (hq i)) hcop r)) ↔
      Satisfies (r.val : ℤ)
        (sparseArithmeticClass q P
          (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i))
          (lt_of_lt_of_le Nat.zero_lt_two hP) hcop fixed closingFixed c) := by
  rw [sparseFrameMember_iff_support q P fixed closingFixed hfixed]
  simp only [Equiv.symm_apply_apply]
  unfold sparseArithmeticClass
  rw [satisfies_subsetCrtClass_iff]

/-- If sparse supports are injective, then their squarefree arithmetic
realization is a minimal distinct covering system. -/
theorem sparseArithmeticFrame_isMinimalDistinct_of_support
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (fixed : FrameChoice (fun i => ZMod (q i)) → Finset (Fin m))
    (closingFixed : ZMod P → Finset (Fin m))
    (hfixed : FrameFixesEarlier (fun i => ZMod (q i)) fixed)
    (escape : Fin m → ZMod P)
    (hprotect : ClosingProtects (ZMod P) closingFixed escape)
    (hsupport : Function.Injective (sparseFrameSupport q P fixed closingFixed)) :
    IsMinimalDistinctCoveringSystem
      (Finset.univ.image
        (sparseArithmeticClass q P
          (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i))
          (lt_of_lt_of_le Nat.zero_lt_two hP) hcop fixed closingFixed)) := by
  classical
  let Q := sparseFactors q P
  let hQpos : ∀ i, 0 < Q i := fun j => match j with
    | none => lt_of_lt_of_le Nat.zero_lt_two hP
    | some i => lt_of_lt_of_le Nat.zero_lt_two (hq i)
  let X := SparseFramePoint (fun i => ZMod (q i)) (ZMod P)
  let M := SparseFrameChoice (fun i => ZMod (q i)) (ZMod P)
  let member := SparseFrameMember (fun i => ZMod (q i)) (ZMod P) fixed closingFixed
  let witness := sparseFrameWitness (fun i => ZMod (q i)) (ZMod P) escape
  let e := (crtFinEquiv Q hQpos hcop).trans (sparseCoordinatesEquiv q P)
  let cls := sparseArithmeticClass q P
    (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i))
    (lt_of_lt_of_le Nat.zero_lt_two hP) hcop fixed closingFixed
  apply minimalDistinctCover_of_equiv
      (N := ∏ i, Q i) (M := M) (X := X)
      (member := member) (witness := witness) (e := e) (cls := cls)
  · exact Finset.prod_pos fun i _ => hQpos i
  · exact sparseFrame_covers (fun i => ZMod (q i)) (ZMod P)
      fixed closingFixed hfixed
  · exact sparseFrame_private (fun i => ZMod (q i)) (ZMod P)
      fixed closingFixed hfixed escape hprotect
  · intro c
    apply subsetCrtClass_valid Q
      (fun j => match j with | none => hP | some i => hq i) hcop
    cases c with
    | inl b =>
        refine ⟨some b.index, ?_⟩
        simp [sparseFrameSupport, frameSupport]
    | inr a =>
        exact ⟨none, by simp [sparseFrameSupport]⟩
  · intro c
    exact subsetModulus_dvd_full Q (sparseFrameSupport q P fixed closingFixed c)
  · intro a b hab
    apply hsupport
    apply coprime_subsetProduct_injective Q
      (fun j => match j with | none => hP | some i => hq i) hcop
    simpa [cls, sparseArithmeticClass, subsetCrtClass,
      subsetModulus_eq_prod] using hab
  · intro c r
    exact sparseFrameMember_iff_satisfies q P hq hP hcop fixed closingFixed hfixed c r

end Research

/-! ### Upstream module `Research/Assignments.lean` -/

/-!
# Injective assignments of frame supports
-/

namespace Research

variable {n : ℕ} (q : Fin n → ℕ)

abbrev NonzeroResidue (m : ℕ) := {a : ZMod m // a ≠ 0}

theorem card_nonzeroResidue (m : ℕ) [NeZero m] :
    Fintype.card (NonzeroResidue m) = m - 1 := by
  calc
    Fintype.card (NonzeroResidue m) = Fintype.card (ZMod m) - 1 :=
      Set.card_ne_eq (0 : ZMod m)
    _ = m - 1 := by rw [ZMod.card]

theorem card_earlierSubsets (i : Fin n) :
    Fintype.card (Finset (Fin i.val)) = 2 ^ i.val := by
  simp [Fintype.card_finset]

/-- Embed the first `i` finite indices as precisely the coordinates earlier
than `i : Fin n`. -/
def earlierEmbedding (i : Fin n) : Fin i.val ↪ Fin n where
  toFun j := ⟨j.val, lt_trans j.isLt i.isLt⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

/-- An assignment gives every nonzero value in coordinate `i` a distinct
subset of the `i` earlier coordinates. -/
abbrev FrameAssignment (q : Fin n → ℕ) :=
  (i : Fin n) → NonzeroResidue (q i) ↪ Finset (Fin i.val)

/-- If each coordinate has no more nonzero values than subsets of its earlier
coordinates, injective assignments exist. -/
theorem frameAssignment_nonempty
    [(i : Fin n) → NeZero (q i)]
    (hcap : ∀ i, q i - 1 ≤ 2 ^ i.val) : Nonempty (FrameAssignment q) := by
  classical
  have hi : ∀ i : Fin n,
      Nonempty (NonzeroResidue (q i) ↪ Finset (Fin i.val)) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    simpa [card_nonzeroResidue, card_earlierSubsets] using hcap i
  exact ⟨fun i => Classical.choice (hi i)⟩

/-- Convert an assignment into the earlier-coordinate fixed sets of a frame. -/
def assignedFixed (A : FrameAssignment q)
    (c : FrameChoice (fun i => ZMod (q i))) : Finset (Fin n) :=
  (A c.index ⟨c.value, c.value_ne_zero⟩).map (earlierEmbedding c.index)

/-- Assigned fixed coordinates really are earlier. -/
theorem assignedFixed_fixesEarlier (A : FrameAssignment q) :
    FrameFixesEarlier (fun i => ZMod (q i)) (assignedFixed q A) := by
  intro c j hj
  rw [assignedFixed, Finset.mem_map] at hj
  obtain ⟨k, _, rfl⟩ := hj
  exact k.isLt

/-- At one distinguished coordinate, equality of assigned fixed sets forces
frame-choice equality. -/
theorem assignedFixed_local_injective (A : FrameAssignment q) :
    ∀ c d : FrameChoice (fun i => ZMod (q i)),
      c.index = d.index → assignedFixed q A c = assignedFixed q A d → c = d := by
  intro c d hindex hfixed
  cases c with
  | mk ci cv hcv =>
      cases d with
      | mk di dv hdv =>
          simp only at hindex
          subst di
          simp only [assignedFixed] at hfixed
          have hsets : A ci ⟨cv, hcv⟩ = A ci ⟨dv, hdv⟩ :=
            Finset.map_injective (earlierEmbedding ci) hfixed
          have hvals : (⟨cv, hcv⟩ : NonzeroResidue (q ci)) = ⟨dv, hdv⟩ :=
            (A ci).injective hsets
          have : cv = dv := congrArg Subtype.val hvals
          subst dv
          rfl

/-- Every assignment has injective non-axis supports. -/
theorem assignedFrameSupport_injective (A : FrameAssignment q) :
    Function.Injective (frameSupport q (assignedFixed q A)) := by
  apply frameSupport_injective_of_local q (assignedFixed q A)
    (assignedFixed_fixesEarlier q A)
  exact assignedFixed_local_injective q A

end Research

/-! ### Upstream module `Research/AssignmentCounting.lean` -/

/-!
# Recovering assignment ranges and counting arithmetic frames
-/

namespace Research

variable {n : ℕ} (q : Fin n → ℕ)

/-- The raw range of subsets assigned to nonzero values in one coordinate. -/
noncomputable def assignmentRange [(i : Fin n) → NeZero (q i)]
    (A : FrameAssignment q) (i : Fin n) : Finset (Finset (Fin i.val)) :=
  Finset.univ.image (A i)

theorem mem_classesUpTo_iff (x : ℕ) (c : CongruenceClass) :
    c ∈ ClassesUpTo x ↔ 2 ≤ c.1 ∧ c.1 ≤ x ∧ c.2 < c.1 := by
  rcases c with ⟨m, a⟩
  simp [ClassesUpTo, and_assoc]

/-- The counting function is monotone in the modulus cutoff. -/
theorem coveringCount_mono : Monotone coveringCount := by
  classical
  intro x y hxy
  unfold coveringCount
  apply Finset.card_le_card
  intro S hS
  rw [MinimalDistinctCoveringSystemsUpTo, Finset.mem_filter,
    Finset.mem_powerset] at hS ⊢
  refine ⟨?_, hS.2⟩
  intro c hc
  have hcx := hS.1 hc
  rw [mem_classesUpTo_iff] at hcx ⊢
  exact ⟨hcx.1, le_trans hcx.2.1 hxy, hcx.2.2⟩

end Research

/-! ### Upstream module `Research/SparseAssignments.lean` -/

/-!
# Assignments and support-range recovery for sparse frames
-/

namespace Research

variable {m : ℕ} (q : Fin m → ℕ) (P : ℕ)

/-- The sparse arithmetic system built from a base frame assignment and a
fixed closing support map. -/
noncomputable def sparseAssignmentSystem
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (A : FrameAssignment q) : Finset CongruenceClass :=
  Finset.univ.image
    (sparseArithmeticClass q P
      (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i))
      (lt_of_lt_of_le Nat.zero_lt_two hP) hcop
      (assignedFixed q A) closingFixed)

/-- The unlabeled family of all sparse supports. -/
noncomputable def sparseAssignmentSupportFamily
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (closingFixed : ZMod P → Finset (Fin m))
    (A : FrameAssignment q) : Finset (Finset (Option (Fin m))) :=
  Finset.univ.image (sparseFrameSupport q P (assignedFixed q A) closingFixed)

@[simp] theorem sparseArithmeticClass_modulus
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (A : FrameAssignment q)
    (c : SparseFrameChoice (fun i => ZMod (q i)) (ZMod P)) :
    (sparseArithmeticClass q P
      (fun i => lt_of_lt_of_le Nat.zero_lt_two (hq i))
      (lt_of_lt_of_le Nat.zero_lt_two hP) hcop
      (assignedFixed q A) closingFixed c).1 =
      ∏ j ∈ sparseFrameSupport q P (assignedFixed q A) closingFixed c,
        sparseFactors q P j := by
  simp [sparseArithmeticClass, subsetCrtClass, subsetModulus_eq_prod]

/-- The modulus set is exactly the set of products of sparse supports. -/
theorem sparseAssignmentSystem_moduli
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (A : FrameAssignment q) :
    (sparseAssignmentSystem q P hq hP hcop closingFixed A).image Prod.fst =
      (sparseAssignmentSupportFamily q P closingFixed A).image
        (fun J => ∏ j ∈ J, sparseFactors q P j) := by
  classical
  simp only [sparseAssignmentSystem, sparseAssignmentSupportFamily, Finset.image_image]
  apply Finset.image_congr
  intro c _
  exact sparseArithmeticClass_modulus q P hq hP hcop closingFixed A c

/-- Equality of sparse systems forces equality of their complete support
families. -/
theorem sparseSupportFamily_eq_of_system_eq
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (A B : FrameAssignment q)
    (hsys : sparseAssignmentSystem q P hq hP hcop closingFixed A =
      sparseAssignmentSystem q P hq hP hcop closingFixed B) :
    sparseAssignmentSupportFamily q P closingFixed A =
      sparseAssignmentSupportFamily q P closingFixed B := by
  have hm := congrArg (fun S : Finset CongruenceClass => S.image Prod.fst) hsys
  rw [sparseAssignmentSystem_moduli q P hq hP hcop closingFixed A,
      sparseAssignmentSystem_moduli q P hq hP hcop closingFixed B] at hm
  exact Finset.image_injective
    (coprime_subsetProduct_injective (sparseFactors q P)
      (fun j => match j with | none => hP | some i => hq i) hcop) hm

/-- Under an injective closing support map protecting every coordinate, every
assignment gives a minimal distinct covering system. -/
theorem sparseAssignmentSystem_isMinimal
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (escape : Fin m → ZMod P)
    (hprotect : ClosingProtects (ZMod P) closingFixed escape)
    (hclosing : Function.Injective closingFixed)
    (A : FrameAssignment q) :
    IsMinimalDistinctCoveringSystem
      (sparseAssignmentSystem q P hq hP hcop closingFixed A) := by
  unfold sparseAssignmentSystem
  apply sparseArithmeticFrame_isMinimalDistinct_of_support q P hq hP hcop
    (assignedFixed q A) closingFixed (assignedFixed_fixesEarlier q A)
    escape hprotect
  exact sparseFrameSupport_injective_of q P (assignedFixed q A) closingFixed
    (assignedFrameSupport_injective q A) hclosing

/-- Recover supports whose distinguished (largest) base coordinate is `i`.
Closing supports are discarded by the requirement `none ∉ J`. -/
def recoverSparseRange (i : Fin m)
    (supports : Finset (Finset (Option (Fin m)))) :
    Finset (Finset (Option (Fin m))) :=
  (supports.filter fun J =>
      none ∉ J ∧ some i ∈ J ∧ ∀ j ∈ J, ∃ k : Fin m, j = some k ∧ k ≤ i).image
    (fun J => J.erase (some i))

/-- The raw range at `i`, embedded into optional ambient coordinates. -/
noncomputable def optionalEmbeddedAssignmentRange
    [(i : Fin m) → NeZero (q i)]
    (A : FrameAssignment q) (i : Fin m) :
    Finset (Finset (Option (Fin m))) :=
  Finset.univ.image (fun a : NonzeroResidue (q i) =>
    (A i a).map ((earlierEmbedding i).trans Function.Embedding.some))

/-- Sparse support recovery exactly gives the assignment range at every base
coordinate. -/
theorem recoverSparseRange_assignment
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (closingFixed : ZMod P → Finset (Fin m))
    (A : FrameAssignment q) (i : Fin m) :
    recoverSparseRange i (sparseAssignmentSupportFamily q P closingFixed A) =
      optionalEmbeddedAssignmentRange q A i := by
  classical
  apply Finset.ext
  intro K
  constructor
  · intro hK
    rw [recoverSparseRange, Finset.mem_image] at hK
    obtain ⟨J, hJfilter, rfl⟩ := hK
    have hJfamily := (Finset.mem_filter.mp hJfilter).1
    obtain ⟨hnone, hiJ, hle⟩ := (Finset.mem_filter.mp hJfilter).2
    rw [sparseAssignmentSupportFamily, Finset.mem_image] at hJfamily
    obtain ⟨c, _, rfl⟩ := hJfamily
    cases c with
    | inr a =>
        exfalso
        apply hnone
        simp [sparseFrameSupport]
    | inl c =>
        have hindex : c.index = i := by
          have hcJ : some c.index ∈
              sparseFrameSupport q P (assignedFixed q A) closingFixed (Sum.inl c) := by
            simp [sparseFrameSupport, frameSupport]
          obtain ⟨k, hkEq, hkLe⟩ := hle (some c.index) hcJ
          simp only [Option.some.injEq] at hkEq
          subst k
          rcases Finset.mem_map.mp hiJ with ⟨u, hu, hui⟩
          have hui' : u = i := Option.some.inj hui
          rcases Finset.mem_insert.mp hu with huc | hufixed
          · simpa [huc] using hui'
          · have hlt := assignedFixed_fixesEarlier q A c u hufixed
            subst u
            exact False.elim ((not_lt_of_ge hkLe) hlt)
        cases c with
        | mk ci cv hcv =>
            simp only at hindex
            subst ci
            rw [optionalEmbeddedAssignmentRange, Finset.mem_image]
            refine ⟨⟨cv, hcv⟩, Finset.mem_univ _, ?_⟩
            simp only [sparseFrameSupport, frameSupport, assignedFixed]
            have hnot : some i ∉
                ((A i ⟨cv, hcv⟩).map (earlierEmbedding i)).map
                  Function.Embedding.some := by
              intro hm
              rw [Finset.mem_map] at hm
              obtain ⟨u, hu, hum⟩ := hm
              rw [Finset.mem_map] at hu
              obtain ⟨v, hv, hvu⟩ := hu
              have hui : u = i := Option.some.inj hum
              have : v.val = i.val := by
                have hvu' := congrArg Fin.val hvu
                exact hvu'.trans (congrArg Fin.val hui)
              exact (ne_of_lt v.isLt) this
            rw [Finset.map_insert]
            have hkey : Function.Embedding.some i = some i := rfl
            rw [hkey, Finset.erase_insert hnot, Finset.map_map]
  · intro hK
    rw [optionalEmbeddedAssignmentRange, Finset.mem_image] at hK
    obtain ⟨a, _, rfl⟩ := hK
    rw [recoverSparseRange, Finset.mem_image]
    let c : FrameChoice (fun j => ZMod (q j)) := ⟨i, a.1, a.2⟩
    let J := sparseFrameSupport q P (assignedFixed q A) closingFixed (Sum.inl c)
    refine ⟨J, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [sparseAssignmentSupportFamily, Finset.mem_image]
        exact ⟨Sum.inl c, Finset.mem_univ _, rfl⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp [J, sparseFrameSupport]
        · simp [J, c, sparseFrameSupport, frameSupport]
        · intro j hj
          simp only [J, sparseFrameSupport, Finset.mem_map] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          refine ⟨k, rfl, ?_⟩
          rcases Finset.mem_insert.mp hk with hki | hkfixed
          · simpa [hki, c]
          · exact (assignedFixed_fixesEarlier q A c k hkfixed).le
    · simp only [J, c, sparseFrameSupport, frameSupport, assignedFixed]
      have hnot : some i ∉
          ((A i a).map (earlierEmbedding i)).map Function.Embedding.some := by
        intro hm
        rw [Finset.mem_map] at hm
        obtain ⟨u, hu, hum⟩ := hm
        rw [Finset.mem_map] at hu
        obtain ⟨v, hv, hvu⟩ := hu
        have hui : u = i := Option.some.inj hum
        have : v.val = i.val := by
          have hvu' := congrArg Fin.val hvu
          exact hvu'.trans (congrArg Fin.val hui)
        exact (ne_of_lt v.isLt) this
      rw [Finset.map_insert]
      have hkey : Function.Embedding.some i = some i := rfl
      rw [hkey, Finset.erase_insert hnot, Finset.map_map]

end Research

/-! ### Upstream module `Research/SparseRangeCounting.lean` -/

/-!
# Simultaneously varying support ranges at every base coordinate
-/

namespace Research

variable {m : ℕ} (q : Fin m → ℕ) (P : ℕ)
variable (Pool : Fin m → Type u)
variable [(i : Fin m) → Fintype (Pool i)]
variable [(i : Fin m) → DecidableEq (Pool i)]

/-- At coordinate `i`, choose exactly one pool support per nonzero residue. -/
abbrev SparseRangeChoice (i : Fin m) [NeZero (q i)] :=
  {R : Finset (Pool i) // R.card = q i - 1}

/-- Make an independent range choice at every base coordinate. -/
abbrev SparseRangeProfile [(i : Fin m) → NeZero (q i)] :=
  (i : Fin m) → SparseRangeChoice q Pool i

/-- Turn a range profile into a frame assignment by choosing a bijection from
nonzero residues to each prescribed range. -/
noncomputable def assignmentForSparseRanges
    [(i : Fin m) → NeZero (q i)]
    (poolSupport : (i : Fin m) → Pool i ↪ Finset (Fin i.val))
    (R : SparseRangeProfile q Pool) : FrameAssignment q := fun i =>
  let hcard : Fintype.card (NonzeroResidue (q i)) = Fintype.card ↥(R i).val := by
    rw [card_nonzeroResidue, Fintype.card_coe, (R i).property]
  let e : NonzeroResidue (q i) ≃ ↥(R i).val :=
    Classical.choice (Fintype.card_eq.mp hcard)
  e.toEmbedding |>.trans
    (Function.Embedding.subtype fun s : Pool i => s ∈ (R i).val) |>.trans
    (poolSupport i)

/-- The assignment range is exactly the image of the chosen pool range. -/
@[simp] theorem assignmentForSparseRanges_range
    [(i : Fin m) → NeZero (q i)]
    (poolSupport : (i : Fin m) → Pool i ↪ Finset (Fin i.val))
    (R : SparseRangeProfile q Pool) (i : Fin m) :
    assignmentRange q (assignmentForSparseRanges q Pool poolSupport R) i =
      (R i).val.image (poolSupport i) := by
  classical
  apply Finset.ext
  intro s
  simp only [assignmentRange, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    let hcard : Fintype.card (NonzeroResidue (q i)) = Fintype.card ↥(R i).val := by
      rw [card_nonzeroResidue, Fintype.card_coe, (R i).property]
    let e : NonzeroResidue (q i) ≃ ↥(R i).val :=
      Classical.choice (Fintype.card_eq.mp hcard)
    refine ⟨e a, (e a).property, ?_⟩
    rfl
  · rintro ⟨r, hr, rfl⟩
    let hcard : Fintype.card (NonzeroResidue (q i)) = Fintype.card ↥(R i).val := by
      rw [card_nonzeroResidue, Fintype.card_coe, (R i).property]
    let e : NonzeroResidue (q i) ≃ ↥(R i).val :=
      Classical.choice (Fintype.card_eq.mp hcard)
    refine ⟨e.symm ⟨r, hr⟩, ?_⟩
    change (poolSupport i) (e (e.symm ⟨r, hr⟩)).val = (poolSupport i) r
    rw [e.apply_symm_apply]

/-- Optional ambient ranges are just images of ordinary assignment ranges. -/
theorem optionalEmbeddedAssignmentRange_eq_image
    [(i : Fin m) → NeZero (q i)]
    (A : FrameAssignment q) (i : Fin m) :
    optionalEmbeddedAssignmentRange q A i =
      (assignmentRange q A i).image
        (Finset.map ((earlierEmbedding i).trans Function.Embedding.some)) := by
  classical
  simp [optionalEmbeddedAssignmentRange, assignmentRange, Finset.image_image,
    Function.comp_def]

/-- Distinct range profiles produce distinct unordered sparse systems.  The
proof uses only modulus supports: at each coordinate the supports having that
coordinate as their greatest base coordinate recover its complete range. -/
theorem sparseSystemForRanges_injective
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (poolSupport : (i : Fin m) → Pool i ↪ Finset (Fin i.val)) :
    Function.Injective (fun R : SparseRangeProfile q Pool =>
      sparseAssignmentSystem q P hq hP hcop closingFixed
        (assignmentForSparseRanges q Pool poolSupport R)) := by
  classical
  intro R T hsys
  have hsupp := sparseSupportFamily_eq_of_system_eq q P hq hP hcop closingFixed
    (assignmentForSparseRanges q Pool poolSupport R)
    (assignmentForSparseRanges q Pool poolSupport T) hsys
  funext i
  apply Subtype.ext
  have hrecover := congrArg (recoverSparseRange i) hsupp
  rw [recoverSparseRange_assignment q P closingFixed,
      recoverSparseRange_assignment q P closingFixed,
      optionalEmbeddedAssignmentRange_eq_image,
      optionalEmbeddedAssignmentRange_eq_image] at hrecover
  have hranges :
      assignmentRange q (assignmentForSparseRanges q Pool poolSupport R) i =
        assignmentRange q (assignmentForSparseRanges q Pool poolSupport T) i :=
    Finset.image_injective
      (Finset.map_injective ((earlierEmbedding i).trans Function.Embedding.some))
      hrecover
  rw [assignmentForSparseRanges_range, assignmentForSparseRanges_range] at hranges
  exact Finset.image_injective (poolSupport i).injective hranges

/-- Number of range profiles: a product of binomial coefficients. -/
theorem card_sparseRangeProfile
    [(i : Fin m) → NeZero (q i)] :
    Fintype.card (SparseRangeProfile q Pool) =
      ∏ i : Fin m, (Fintype.card (Pool i)).choose (q i - 1) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact Fintype.card_finset_len (α := Pool i) (q i - 1)

/-- Every sparse range system whose moduli are bounded by `X` is counted by
`coveringCount X`. -/
theorem sparseSystemForRanges_mem_counted
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (escape : Fin m → ZMod P)
    (hprotect : ClosingProtects (ZMod P) closingFixed escape)
    (hclosing : Function.Injective closingFixed)
    (poolSupport : (i : Fin m) → Pool i ↪ Finset (Fin i.val))
    (X : ℕ)
    (hbound : ∀ R : SparseRangeProfile q Pool,
      ∀ c ∈ sparseAssignmentSystem q P hq hP hcop closingFixed
        (assignmentForSparseRanges q Pool poolSupport R), c.1 ≤ X)
    (R : SparseRangeProfile q Pool) :
    sparseAssignmentSystem q P hq hP hcop closingFixed
        (assignmentForSparseRanges q Pool poolSupport R) ∈
      MinimalDistinctCoveringSystemsUpTo X := by
  classical
  have hmin := sparseAssignmentSystem_isMinimal q P hq hP hcop closingFixed
    escape hprotect hclosing (assignmentForSparseRanges q Pool poolSupport R)
  rw [MinimalDistinctCoveringSystemsUpTo, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hmin⟩
  intro c hc
  rw [mem_classesUpTo_iff]
  have hvalid := hmin.1 c hc
  exact ⟨hvalid.1, hbound R c hc, hvalid.2⟩

/-- Generic simultaneous range-counting theorem. -/
theorem sparseRangeProfile_card_le_coveringCount
    [NeZero P] [(i : Fin m) → NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (hP : 2 ≤ P)
    (hcop : Pairwise (Function.onFun Nat.Coprime (sparseFactors q P)))
    (closingFixed : ZMod P → Finset (Fin m))
    (escape : Fin m → ZMod P)
    (hprotect : ClosingProtects (ZMod P) closingFixed escape)
    (hclosing : Function.Injective closingFixed)
    (poolSupport : (i : Fin m) → Pool i ↪ Finset (Fin i.val))
    (X : ℕ)
    (hbound : ∀ R : SparseRangeProfile q Pool,
      ∀ c ∈ sparseAssignmentSystem q P hq hP hcop closingFixed
        (assignmentForSparseRanges q Pool poolSupport R), c.1 ≤ X) :
    (∏ i : Fin m, (Fintype.card (Pool i)).choose (q i - 1)) ≤
      coveringCount X := by
  classical
  let counted := MinimalDistinctCoveringSystemsUpTo X
  let f : SparseRangeProfile q Pool → ↥counted := fun R =>
    ⟨sparseAssignmentSystem q P hq hP hcop closingFixed
        (assignmentForSparseRanges q Pool poolSupport R),
      sparseSystemForRanges_mem_counted q P Pool hq hP hcop closingFixed
        escape hprotect hclosing poolSupport X hbound R⟩
  have hfinj : Function.Injective f := by
    intro R T h
    apply sparseSystemForRanges_injective q P Pool hq hP hcop closingFixed poolSupport
    exact congrArg Subtype.val h
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [card_sparseRangeProfile q Pool] at hcard
  simpa [coveringCount, counted] using hcard

end Research

/-! ### Upstream module `Research/CrossPairPool.lean` -/

/-!
# Low-product cross-pair support pools

A cross pair has one coordinate below a small threshold `h` and one coordinate
at least `h`.  Thus there are `h(i-h)` choices, while its factor product uses
only one large-index factor.
-/

namespace Research

/-- Codes for one low and one high coordinate below `i`. -/
abbrev CrossPair (i h : ℕ) := Fin h × Fin (i - h)

/-- The two-element support encoded by a cross pair. -/
def crossPairSupport {i h : ℕ} (hle : h ≤ i) (c : CrossPair i h) :
    Finset (Fin i) :=
  {⟨c.1.val, lt_of_lt_of_le c.1.isLt hle⟩,
    ⟨h + c.2.val, by
      have hv := Nat.add_lt_add_left c.2.isLt h
      simpa [Nat.add_sub_of_le hle] using hv⟩}

theorem crossPair_low_ne_high {i h : ℕ} (hle : h ≤ i)
    (c : CrossPair i h) :
    (⟨c.1.val, lt_of_lt_of_le c.1.isLt hle⟩ : Fin i) ≠
      ⟨h + c.2.val, by
        have hv := Nat.add_lt_add_left c.2.isLt h
        simpa [Nat.add_sub_of_le hle] using hv⟩ := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_mk] at hv
  have hu := c.1.isLt
  omega

/-- Different pair codes give different two-element supports. -/
theorem crossPairSupport_injective {i h : ℕ} (hle : h ≤ i) :
    Function.Injective (crossPairSupport hle) := by
  intro a b hab
  let alow : Fin i := ⟨a.1.val, lt_of_lt_of_le a.1.isLt hle⟩
  let ahigh : Fin i := ⟨h + a.2.val, by
    have hv := Nat.add_lt_add_left a.2.isLt h
    simpa [Nat.add_sub_of_le hle] using hv⟩
  let blow : Fin i := ⟨b.1.val, lt_of_lt_of_le b.1.isLt hle⟩
  let bhigh : Fin i := ⟨h + b.2.val, by
    have hv := Nat.add_lt_add_left b.2.isLt h
    simpa [Nat.add_sub_of_le hle] using hv⟩
  have halow : alow ∈ crossPairSupport hle b := by
    rw [← hab]
    simp [crossPairSupport, alow]
  simp only [crossPairSupport, Finset.mem_insert, Finset.mem_singleton,
    alow, blow, bhigh] at halow
  have hlow : a.1 = b.1 := by
    rcases halow with hablow | hahigh
    · apply Fin.ext
      have hv := congrArg Fin.val hablow
      simpa using hv
    · have hv := congrArg Fin.val hahigh
      simp only [Fin.val_mk] at hv
      have ha := a.1.isLt
      omega
  have hahigh : ahigh ∈ crossPairSupport hle b := by
    rw [← hab]
    simp [crossPairSupport, ahigh]
  simp only [crossPairSupport, Finset.mem_insert, Finset.mem_singleton,
    ahigh, blow, bhigh] at hahigh
  have hhigh : a.2 = b.2 := by
    rcases hahigh with hbad | hgood
    · have hv := congrArg Fin.val hbad
      simp only [Fin.val_mk] at hv
      have hb := b.1.isLt
      omega
    · apply Fin.ext
      have hv := congrArg Fin.val hgood
      simp only [Fin.val_mk] at hv
      omega
  exact Prod.ext hlow hhigh

/-- The finite family of all cross-pair supports. -/
def crossPairFamily (i h : ℕ) (hle : h ≤ i) : Finset (Finset (Fin i)) :=
  Finset.univ.image (crossPairSupport hle)

@[simp] theorem card_crossPairFamily (i h : ℕ) (hle : h ≤ i) :
    (crossPairFamily i h hle).card = h * (i - h) := by
  rw [crossPairFamily,
    Finset.card_image_of_injective _ (crossPairSupport_injective hle)]
  simp [Fintype.card_prod]

/-- Every member of the cross-pair family has exactly its advertised code. -/
theorem mem_crossPairFamily_iff {i h : ℕ} (hle : h ≤ i)
    (s : Finset (Fin i)) :
    s ∈ crossPairFamily i h hle ↔ ∃ c : CrossPair i h, crossPairSupport hle c = s := by
  simp [crossPairFamily]

section Pools

variable {m : ℕ} (q : Fin m → ℕ)
variable [(i : Fin m) → NeZero (q i)]

/-- Use a fixed assignment range before threshold `B`, and cross pairs after
`B`. -/
noncomputable def sparsePooledSupports
    (B : ℕ) (h : ℕ → ℕ)
    (hh : ∀ i : Fin m, B ≤ i.val → h i.val ≤ i.val)
    (A₀ : FrameAssignment q) (i : Fin m) : Finset (Finset (Fin i.val)) :=
  if hi : B ≤ i.val then crossPairFamily i.val (h i.val) (hh i hi)
  else assignmentRange q A₀ i

/-- The support pool is the subtype of the corresponding finite family. -/
abbrev SparseSupportPool
    (B : ℕ) (h : ℕ → ℕ)
    (hh : ∀ i : Fin m, B ≤ i.val → h i.val ≤ i.val)
    (A₀ : FrameAssignment q) (i : Fin m) :=
  ↥(sparsePooledSupports q B h hh A₀ i)

/-- Forget the pool membership proof. -/
def sparsePoolSupport
    (B : ℕ) (h : ℕ → ℕ)
    (hh : ∀ i : Fin m, B ≤ i.val → h i.val ≤ i.val)
    (A₀ : FrameAssignment q) (i : Fin m) :
    SparseSupportPool q B h hh A₀ i ↪ Finset (Fin i.val) :=
  Function.Embedding.subtype (fun s => s ∈ sparsePooledSupports q B h hh A₀ i)

/-- Exact pool cardinality in the late, cross-pair regime. -/
theorem card_sparseSupportPool_of_late
    (B : ℕ) (h : ℕ → ℕ)
    (hh : ∀ i : Fin m, B ≤ i.val → h i.val ≤ i.val)
    (A₀ : FrameAssignment q) (i : Fin m) (hi : B ≤ i.val) :
    Fintype.card (SparseSupportPool q B h hh A₀ i) =
      h i.val * (i.val - h i.val) := by
  rw [Fintype.card_coe]
  simp [sparsePooledSupports, hi, card_crossPairFamily]

/-- Before the threshold, the fixed assignment range has exactly `q_i-1`
members. -/
theorem card_sparseSupportPool_of_early
    (B : ℕ) (h : ℕ → ℕ)
    (hh : ∀ i : Fin m, B ≤ i.val → h i.val ≤ i.val)
    (A₀ : FrameAssignment q) (i : Fin m) (hi : ¬ B ≤ i.val) :
    Fintype.card (SparseSupportPool q B h hh A₀ i) = q i - 1 := by
  rw [Fintype.card_coe]
  simp only [sparsePooledSupports, dif_neg hi]
  rw [assignmentRange, Finset.card_image_of_injective _ (A₀ i).injective]
  simp [card_nonzeroResidue]

end Pools

end Research

/-! ### Upstream module `Research/SparseClosing.lean` -/

/-!
# Closing the sparse frame with empty, singleton, and cross-pair supports
-/

namespace Research

/-- Codes for the closing supports: empty, a singleton, or a cross pair. -/
abbrev ClosingSupportCode (m h : ℕ) := Option (Fin m ⊕ CrossPair m h)

/-- Convert a closing code to its base-coordinate support. -/
def closingCodeSupport {m h : ℕ} (hle : h ≤ m) :
    ClosingSupportCode m h → Finset (Fin m)
  | none => ∅
  | some (Sum.inl i) => {i}
  | some (Sum.inr c) => crossPairSupport hle c

/-- Closing code supports are injective when both sides of the cross-pair split
are nonempty. -/
theorem closingCodeSupport_injective {m h : ℕ}
    (hhpos : 0 < h) (hhlt : h < m) :
    Function.Injective (closingCodeSupport (Nat.le_of_lt hhlt)) := by
  intro a b hab
  have hle := Nat.le_of_lt hhlt
  have hpair : ∀ c : CrossPair m h, (crossPairSupport hle c).card = 2 := by
    intro c
    exact Finset.card_pair (crossPair_low_ne_high hle c)
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some b =>
          cases b with
          | inl j => simpa [closingCodeSupport] using hab
          | inr c =>
              exfalso
              have hc := congrArg (fun s : Finset (Fin m) => s.card) hab
              simp only [closingCodeSupport, Finset.card_empty, hpair c] at hc
              omega
  | some a =>
      cases a with
      | inl i =>
          cases b with
          | none => simpa [closingCodeSupport] using hab
          | some b =>
              cases b with
              | inl j =>
                  simp only [closingCodeSupport, Finset.singleton_inj] at hab
                  exact congrArg (fun x => some (Sum.inl x)) hab
              | inr c =>
                  exfalso
                  have hc := congrArg (fun s : Finset (Fin m) => s.card) hab
                  simp only [closingCodeSupport, Finset.card_singleton, hpair c] at hc
                  omega
      | inr c =>
          cases b with
          | none =>
              exfalso
              have hc := congrArg (fun s : Finset (Fin m) => s.card) hab
              simp only [closingCodeSupport, hpair c, Finset.card_empty] at hc
              omega
          | some b =>
              cases b with
              | inl j =>
                  exfalso
                  have hc := congrArg (fun s : Finset (Fin m) => s.card) hab
                  simp only [closingCodeSupport, hpair c, Finset.card_singleton] at hc
                  omega
              | inr d =>
                  exact congrArg (fun x => some (Sum.inr x))
                    (crossPairSupport_injective hle hab)

/-- `Fin m ⊕ Fin 1` is the empty-or-singleton code type. -/
def finSumOneEquivOption (m : ℕ) : Fin m ⊕ Fin 1 ≃ Option (Fin m) where
  toFun
    | Sum.inl i => some i
    | Sum.inr _ => none
  invFun
    | none => Sum.inr 0
    | some i => Sum.inl i
  left_inv x := by
    cases x with
    | inl i => rfl
    | inr j => simp only; congr; exact Subsingleton.elim _ _
  right_inv x := by cases x <;> rfl

/-- The first `m+1` indices encode all singletons and the empty support. -/
def finSuccEquivOption (m : ℕ) : Fin (m + 1) ≃ Option (Fin m) :=
  (finSumFinEquiv (m := m) (n := 1)).symm.trans (finSumOneEquivOption m)

/-- Reassociate `Option A ⊕ B` as `Option (A ⊕ B)`. -/
def optionSumEquivOptionSum (A B : Type*) : Option A ⊕ B ≃ Option (A ⊕ B) where
  toFun
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  invFun
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  left_inv x := by
    cases x with
    | inl x => cases x <;> rfl
    | inr x => rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some x => cases x <;> rfl

/-- Split `Fin P` into the reserved first `m+1` indices and a remainder. -/
def splitClosingFin {m P : ℕ} (hsize : m + 1 ≤ P) :
    Fin P ≃ Fin (m + 1) ⊕ Fin (P - (m + 1)) :=
  (finCongr (Nat.add_sub_of_le hsize).symm).trans
    (finSumFinEquiv (m := m + 1) (n := P - (m + 1))).symm

/-- Embed closing residues into empty/singleton/cross-pair codes, reserving all
singletons and the empty code before using arbitrary cross pairs. -/
noncomputable def closingCodeEmbedding {m h P : ℕ}
    (hsize : m + 1 ≤ P) (hcap : P - (m + 1) ≤ h * (m - h)) :
    Fin P ↪ ClosingSupportCode m h := by
  let rem : Fin (P - (m + 1)) ↪ CrossPair m h :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa [CrossPair, Fintype.card_prod] using hcap))
  exact (splitClosingFin hsize).toEmbedding |>.trans
    (Function.Embedding.sumMap (finSuccEquivOption m).toEmbedding rem) |>.trans
    (optionSumEquivOptionSum (Fin m) (CrossPair m h)).toEmbedding

/-- The closing support map on `ZMod P`. -/
noncomputable def sparseClosingFixed {m h P : ℕ} [NeZero P]
    (hle : h ≤ m) (hsize : m + 1 ≤ P)
    (hcap : P - (m + 1) ≤ h * (m - h)) :
    ZMod P → Finset (Fin m) := fun a =>
  closingCodeSupport hle
    (closingCodeEmbedding hsize hcap ((ZMod.finEquiv P).symm a))

/-- The closing support map is injective. -/
theorem sparseClosingFixed_injective {m h P : ℕ} [NeZero P]
    (hhpos : 0 < h) (hhlt : h < m)
    (hsize : m + 1 ≤ P)
    (hcap : P - (m + 1) ≤ h * (m - h)) :
    Function.Injective
      (sparseClosingFixed (Nat.le_of_lt hhlt) hsize hcap) := by
  exact (closingCodeSupport_injective hhpos hhlt).comp
    ((closingCodeEmbedding hsize hcap).injective.comp (ZMod.finEquiv P).symm.injective)

/-- The reserved closing residue protecting base coordinate `i`. -/
noncomputable def sparseClosingEscape {m h P : ℕ} [NeZero P]
    (hsize : m + 1 ≤ P) (hcap : P - (m + 1) ≤ h * (m - h))
    (i : Fin m) : ZMod P :=
  ZMod.finEquiv P
    ((splitClosingFin hsize).symm
      (Sum.inl ((finSuccEquivOption m).symm (some i))))

/-- Every base coordinate occurs in its reserved singleton closing support. -/
theorem sparseClosing_protects {m h P : ℕ} [NeZero P]
    (hle : h ≤ m) (hsize : m + 1 ≤ P)
    (hcap : P - (m + 1) ≤ h * (m - h)) :
    ClosingProtects (ZMod P)
      (sparseClosingFixed hle hsize hcap)
      (sparseClosingEscape hsize hcap) := by
  intro i
  simp [sparseClosingFixed, sparseClosingEscape, closingCodeEmbedding,
    closingCodeSupport, optionSumEquivOptionSum]

end Research

/-! ### Upstream module `Research/PrimeConstruction.lean` -/

/-!
# An elementary prime sequence for large arithmetic frames
-/

namespace Research

noncomputable section

abbrev nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

@[simp] theorem nthPrime_prime (i : ℕ) : Nat.Prime (nthPrime i) :=
  Nat.prime_nth_prime i

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

/-- Bertrand's postulate bounds each next prime by twice its predecessor. -/
theorem nthPrime_succ_le_two_mul (i : ℕ) :
    nthPrime (i + 1) ≤ 2 * nthPrime i := by
  have hnonzero : nthPrime i ≠ 0 := (nthPrime_prime i).ne_zero
  obtain ⟨p, hp, hip, hp2⟩ := Nat.bertrand (nthPrime i) hnonzero
  have hleP : nthPrime (i + 1) ≤ p :=
    (Nat.isLeast_nth_of_infinite Nat.infinite_setOf_prime (i + 1)).2 <| by
      refine ⟨hp, ?_⟩
      intro k hk
      have hki : k ≤ i := Nat.le_of_lt_succ (by simpa using hk)
      exact lt_of_le_of_lt (nthPrime_strictMono.monotone hki) hip
  exact le_trans hleP hp2

private theorem nthPrime_five_eq_thirteen : nthPrime 5 = 13 := by
  have hp : Nat.Prime 13 := by norm_num
  have h := Nat.nth_count hp
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [hc] at h
  exact h

/-- From the fifth indexed prime onward, the crude exponential bound
`p_i ≤ 2^(i-1)` follows by Bertrand induction. -/
theorem nthPrime_le_two_pow_pred {i : ℕ} (hi : 5 ≤ i) :
    nthPrime i ≤ 2 ^ (i - 1) := by
  induction i, hi using Nat.le_induction with
  | base => norm_num [nthPrime_five_eq_thirteen]
  | succ i hi ih =>
      calc
        nthPrime (i + 1) ≤ 2 * nthPrime i := nthPrime_succ_le_two_mul i
        _ ≤ 2 * 2 ^ (i - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((i + 1) - 1) := by
          rw [Nat.succ_sub_one]
          calc
            2 * 2 ^ (i - 1) = 2 ^ (i - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((i - 1) + 1) := (pow_succ 2 (i - 1)).symm
            _ = 2 ^ i := by congr 1 <;> omega

/-- Every indexed prime has enough earlier subsets for its nonzero residues. -/
theorem nthPrime_sub_one_le_two_pow (i : ℕ) :
    nthPrime i - 1 ≤ 2 ^ i := by
  by_cases hi : i < 5
  · interval_cases i <;>
      simp [nthPrime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
        Nat.nth_prime_four_eq_eleven]
  · have h5 : 5 ≤ i := by omega
    have hbound := nthPrime_le_two_pow_pred h5
    have hp : 2 ^ (i - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.sub_le i 1)
    omega

/-- Distinct indexed primes are pairwise coprime. -/
theorem nthPrime_pairwise_coprime :
    Pairwise (Function.onFun Nat.Coprime nthPrime) := by
  intro i j hij
  change Nat.Coprime (nthPrime i) (nthPrime j)
  rw [Nat.coprime_primes (nthPrime_prime i) (nthPrime_prime j)]
  exact fun h => hij (nthPrime_strictMono.injective h)

end

end Research

/-! ### Upstream module `Research/BinomialBounds.lean` -/

namespace Research

/-- A convenient exponential lower bound for central binomial coefficients. -/
theorem two_pow_lt_choose_two_mul (k : ℕ) (hk : 4 ≤ k) :
    2 ^ k < (2 * k).choose k := by
  have hcentral := Nat.four_pow_lt_mul_centralBinom k hk
  have hkpow : k ≤ 2 ^ k := by
    exact le_trans (Nat.le_mul_of_pos_left k (by decide : 0 < 2))
      (Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) k)
  have hmul : 2 ^ k * 2 ^ k < 2 ^ k * Nat.centralBinom k := by
    calc
      2 ^ k * 2 ^ k = 4 ^ k := by
        rw [← mul_pow]
        norm_num
      _ < k * Nat.centralBinom k := hcentral
      _ ≤ 2 ^ k * Nat.centralBinom k := Nat.mul_le_mul_right _ hkpow
  have := Nat.lt_of_mul_lt_mul_left hmul
  simpa [Nat.centralBinom, Nat.mul_comm] using this

/-- If `k` lies below half of `N`, then the `k`th binomial coefficient of `N`
is at least `2^k`. -/
theorem two_pow_le_choose_of_two_mul_le (N k : ℕ) (hk : 4 ≤ k)
    (h2k : 2 * k ≤ N) :
    2 ^ k ≤ N.choose k := by
  exact le_trans (two_pow_lt_choose_two_mul k hk).le
    (Nat.choose_le_choose k h2k)

end Research

/-! ### Upstream module `Research/ExplicitLower.lean` -/

/-!
# An explicit elementary double-exponential lower bound
-/

/-! ### Upstream module `Research/PrimePolynomial.lean` -/

/-!
# Polynomial upper bound for indexed primes and a sharper cutoff
-/

/-! ### Upstream module `Research/PrimeLinearLog.lean` -/

/-!
# A linear-times-binary-log prime bound and asymptotically sharp frame cutoff
-/

namespace Research

noncomputable section

/-- A convenient direct form of Mathlib's explicit Chebyshev lower bound. -/
theorem primeCounting_ge_quarter_div_log (n : ℕ) (hn : 256 ≤ n) :
    (n : ℝ) / (4 * Real.log n) ≤ (Nat.primeCounting n : ℝ) := by
  have hN : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ n := by positivity
  have hN1 : (1 : ℝ) < n := lt_of_lt_of_le (by norm_num) hN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hsqrtN1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / 8 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hprod : 0 ≤ ((n : ℝ) - 256) * ((n : ℝ) + 192) := by positivity
      nlinarith
  have hlogN1 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 4 := by
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h := Real.log_le_rpow_div hnonneg (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num at h ⊢
    linarith
  have hnum : (n : ℝ) / 4 ≤
      (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
    nlinarith
  calc
    (n : ℝ) / (4 * Real.log n) = ((n : ℝ) / 4) / Real.log n := by ring
    _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log n :=
      (div_le_div_iff_of_pos_right (Real.log_pos hN1)).2 hnum
    _ ≤ (Nat.primeCounting n : ℝ) := Chebyshev.pi_ge n

/-- Explicit near-linear bound for the indexed primes, in terms of the binary
logarithm `r=floor(log₂(i+1))+1`. -/
theorem nthPrime_le_binary_log (i : ℕ) :
    nthPrime i ≤
      128 * (Nat.log 2 (i + 1) + 1) * 2 ^ (Nat.log 2 (i + 1) + 1) := by
  let s := i + 1
  let r := Nat.log 2 s + 1
  let N := 128 * r * 2 ^ r
  have hr1 : 1 ≤ r := by simp [r]
  have hsPow : s < 2 ^ r := by
    simpa [r] using Nat.lt_pow_succ_log_self (b := 2) (by decide) s
  have hN : 256 ≤ N := by
    have hp : 2 ≤ 2 ^ r := by
      simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hr1)
    simp only [N]
    nlinarith
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hlogN : Real.log N ≤ 9 * (r : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hp0 : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
    have h128 : (128 : ℝ) = 2 ^ 7 := by norm_num
    have hlogr : Real.log (r : ℝ) ≤ r := Real.log_le_self (by positivity)
    have hlogpow : Real.log ((2 ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [h128, Real.log_pow]
      norm_num
    rw [show (N : ℝ) = (128 : ℝ) * r * (2 ^ r : ℕ) by norm_num [N],
      Real.log_mul (by positivity) hp0, Real.log_mul (by norm_num) hr0,
      hlog128, hlogpow]
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    nlinarith
  have hlogpos : 0 < Real.log N := Real.log_pos (by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 256) hN))
  have hsdiv : (s : ℝ) ≤ (N : ℝ) / (4 * Real.log N) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hlogpos)]
    calc
      (s : ℝ) * (4 * Real.log N) ≤ (s : ℝ) * (4 * (9 * r)) := by
        gcongr
      _ ≤ ((2 ^ r : ℕ) : ℝ) * (4 * (9 * r)) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hsPow.le
        · positivity
      _ ≤ (N : ℝ) := by
        rw [show (N : ℝ) = 128 * (r : ℝ) * (2 ^ r : ℕ) by norm_num [N]]
        have hr : (0 : ℝ) ≤ r := by positivity
        have hp : (0 : ℝ) ≤ (2 ^ r : ℕ) := by positivity
        nlinarith [mul_nonneg hr hp]
  have hpiR : (s : ℝ) ≤ Nat.primeCounting N :=
    le_trans hsdiv (primeCounting_ge_quarter_div_log N hN)
  have hpi : s ≤ Nat.primeCounting N := by exact_mod_cast hpiR
  have hi : i < Nat.primeCounting N := by simp [s] at hpi ⊢; omega
  rw [Nat.primeCounting] at hi
  exact Nat.le_of_lt_succ
    ((Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp hi)

/-- A common upper scale for all of the first `m` indexed primes. -/
def binaryPrimeScale (m : ℕ) : ℕ :=
  128 * (Nat.log 2 m + 1) * 2 ^ (Nat.log 2 m + 1)

end

end Research

/-! ### Upstream module `Research/SparsePrimeCapacity.lean` -/

/-!
# Explicit prime and cross-pair capacity bounds for sparse frames
-/

namespace Research

/-- Binary-log parameter used throughout the sparse construction. -/
def sparseLog (i : ℕ) : ℕ := Nat.log 2 (i + 1) + 1

/-- Number of low coordinates allowed in a cross pair. -/
def sparseHeight (i : ℕ) : ℕ := 2048 * sparseLog i

/-- A fixed threshold after which binary logarithms are dominated by the
coordinate index with ample room for the cross-pair argument. -/
def sparseSeed : ℕ := 2 ^ 21 - 1

/-- Exponential domination needed for the explicit threshold. -/
theorem linear_le_two_pow_sub_one {k : ℕ} (hk : 21 ≤ k) :
    4096 * (k + 1) ≤ 2 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk hrec =>
      rw [pow_succ]
      have hp0 : 0 < 2 ^ k := pow_pos (by decide) k
      omega

set_option maxRecDepth 100000 in
/-- Past `sparseSeed`, twice the low-coordinate budget is at most the current
index. -/
theorem two_sparseHeight_le {i : ℕ} (hi : sparseSeed ≤ i) :
    2 * sparseHeight i ≤ i := by
  set k := Nat.log 2 (i + 1) with hkdef
  have hs : 2 ^ 21 ≤ i + 1 := by
    unfold sparseSeed at hi
    omega
  have hk : 21 ≤ k := by
    rw [hkdef]
    exact Nat.le_log_of_pow_le (by decide) hs
  have hlin := linear_le_two_pow_sub_one hk
  have hs0 : i + 1 ≠ 0 := by omega
  have hp0 := Nat.pow_log_le_self 2 hs0
  have hp : 2 ^ k ≤ i + 1 := by simpa [hkdef] using hp0
  unfold sparseHeight sparseLog
  rw [← hkdef]
  clear hkdef hp0 hs0 hs hk
  omega

/-- In particular the cross-pair split is proper and nonempty. -/
theorem sparseHeight_pos (i : ℕ) : 0 < sparseHeight i := by
  simp [sparseHeight, sparseLog]

theorem sparseHeight_lt {i : ℕ} (hi : sparseSeed ≤ i) :
    sparseHeight i < i := by
  have htwo := two_sparseHeight_le hi
  have hpos := sparseHeight_pos i
  omega

/-- Convenient upper bound replacing `2^sparseLog` by twice the index. -/
theorem two_pow_sparseLog_le (i : ℕ) :
    2 ^ sparseLog i ≤ 2 * (i + 1) := by
  have hs0 : i + 1 ≠ 0 := by omega
  have hp := Nat.pow_log_le_self 2 hs0
  unfold sparseLog
  rw [pow_succ]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hp

/-- The cross-pair pool contains at least twice as many supports as needed for
the nonzero residues of the indexed prime. -/
theorem twice_nthPrime_sub_one_le_crossCapacity {i : ℕ}
    (hi : sparseSeed ≤ i) :
    2 * (nthPrime i - 1) ≤ sparseHeight i * (i - sparseHeight i) := by
  let r := sparseLog i
  let h := sparseHeight i
  have hp0 := nthPrime_le_binary_log i
  have hpow := two_pow_sparseLog_le i
  have hp : nthPrime i ≤ 256 * r * (i + 1) := by
    calc
      nthPrime i ≤ 128 * r * 2 ^ r := by simpa [r, sparseLog] using hp0
      _ ≤ 128 * r * (2 * (i + 1)) := Nat.mul_le_mul_left (128 * r) hpow
      _ = 256 * r * (i + 1) := by ring
  have htwo : 2 * h ≤ i := by simpa [h] using two_sparseHeight_le hi
  have hi1 : 1 ≤ i := by
    unfold sparseSeed at hi
    omega
  have hlin : i + 1 ≤ 4 * (i - h) := by omega
  calc
    2 * (nthPrime i - 1) ≤ 2 * nthPrime i :=
      Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    _ ≤ 512 * r * (i + 1) := by
      have := Nat.mul_le_mul_left 2 hp
      nlinarith
    _ ≤ 512 * r * (4 * (i - h)) := Nat.mul_le_mul_left (512 * r) hlin
    _ = h * (i - h) := by simp [h, sparseHeight]; ring

/-- Indexed primes grow at least one per index. -/
theorem index_add_two_le_nthPrime (i : ℕ) : i + 2 ≤ nthPrime i := by
  induction i with
  | zero => simp [nthPrime, Nat.nth_prime_zero_eq_two]
  | succ i ih =>
      have hs : nthPrime i < nthPrime (i + 1) :=
        nthPrime_strictMono (Nat.lt_succ_self i)
      omega

/-- Indexed primes are nonzero, exposed as an instance for dependent products. -/
instance nthPrime_neZero (i : ℕ) : NeZero (nthPrime i) :=
  ⟨(nthPrime_prime i).ne_zero⟩

/-- Pairwise coprimality after adjoining the next indexed prime as the closing
factor. -/
theorem sparseNthPrime_pairwise_coprime (m : ℕ) :
    Pairwise (Function.onFun Nat.Coprime
      (sparseFactors (fun i : Fin m => nthPrime i.val) (nthPrime m))) := by
  intro a b hab
  cases a with
  | none =>
      cases b with
      | none => exact False.elim (hab rfl)
      | some j =>
          exact nthPrime_pairwise_coprime (by omega)
  | some i =>
      cases b with
      | none =>
          exact nthPrime_pairwise_coprime (by omega)
      | some j =>
          apply nthPrime_pairwise_coprime
          intro hij
          apply hab
          congr
          exact Fin.ext hij

/-- The indexed-prime frame always has an unrestricted default assignment. -/
noncomputable def primeDefaultAssignment (m : ℕ) :
    FrameAssignment (fun i : Fin m => nthPrime i.val) :=
  Classical.choice (frameAssignment_nonempty
    (fun i : Fin m => nthPrime i.val)
    (fun i => nthPrime_sub_one_le_two_pow i.val))

/-- The sparse mixed support family for indexed primes. -/
noncomputable abbrev PrimeSparsePool (m : ℕ) (i : Fin m) :=
  SparseSupportPool (fun j : Fin m => nthPrime j.val)
    sparseSeed sparseHeight
    (fun j hj => (sparseHeight_lt hj).le)
    (primeDefaultAssignment m) i

/-- Its canonical support embedding. -/
noncomputable def primeSparsePoolSupport (m : ℕ) (i : Fin m) :
    PrimeSparsePool m i ↪ Finset (Fin i.val) :=
  sparsePoolSupport (fun j : Fin m => nthPrime j.val)
    sparseSeed sparseHeight
    (fun j hj => (sparseHeight_lt hj).le)
    (primeDefaultAssignment m) i

/-- Exact late pool cardinality and its useful capacity bound. -/
theorem primeSparsePool_late_capacity {m : ℕ} (i : Fin m)
    (hi : sparseSeed ≤ i.val) :
    2 * (nthPrime i.val - 1) ≤ Fintype.card (PrimeSparsePool m i) := by
  rw [card_sparseSupportPool_of_late
    (fun j : Fin m => nthPrime j.val) sparseSeed sparseHeight
    (fun j hj => (sparseHeight_lt hj).le) (primeDefaultAssignment m) i hi]
  exact twice_nthPrime_sub_one_le_crossCapacity hi

/-- Early pools have exactly the required size. -/
theorem primeSparsePool_early_card {m : ℕ} (i : Fin m)
    (hi : ¬ sparseSeed ≤ i.val) :
    Fintype.card (PrimeSparsePool m i) = nthPrime i.val - 1 := by
  exact card_sparseSupportPool_of_early
    (fun j : Fin m => nthPrime j.val) sparseSeed sparseHeight
    (fun j hj => (sparseHeight_lt hj).le) (primeDefaultAssignment m) i hi

end Research

/-! ### Upstream module `Research/SparsePrimeCount.lean` -/

/-!
# Quantitative counting for indexed-prime sparse support profiles
-/

namespace Research

/-- Sum of the nonzero-residue counts over late coordinates. -/
noncomputable def sparsePrimeExponent (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => sparseSeed ≤ i.val).sum
    (fun i => nthPrime i.val - 1)

/-- The product of all pool-range binomial coefficients dominates an
exponential whose exponent is the total late-coordinate demand. -/
theorem two_pow_sparsePrimeExponent_le_profile_count (m : ℕ) :
    2 ^ sparsePrimeExponent m ≤
      ∏ i : Fin m,
        (Fintype.card (PrimeSparsePool m i)).choose (nthPrime i.val - 1) := by
  classical
  let k : Fin m → ℕ := fun i => nthPrime i.val - 1
  calc
    2 ^ sparsePrimeExponent m =
        ∏ i : Fin m with sparseSeed ≤ i.val, 2 ^ k i := by
      rw [sparsePrimeExponent]
      convert (Finset.prod_pow_eq_pow_sum
        (Finset.univ.filter fun i : Fin m => sparseSeed ≤ i.val) k 2).symm using 1 <;>
        simp [k]
    _ = ∏ i : Fin m, if sparseSeed ≤ i.val then 2 ^ k i else 1 := by
      rw [Finset.prod_filter]
    _ ≤ ∏ i : Fin m,
        (Fintype.card (PrimeSparsePool m i)).choose (k i) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      split_ifs with hi
      · apply two_pow_le_choose_of_two_mul_le
        · have hp := index_add_two_le_nthPrime i.val
          unfold sparseSeed at hi
          dsimp [k]
          omega
        · simpa [k] using primeSparsePool_late_capacity i hi
      · simpa [k, primeSparsePool_early_card i hi] using Nat.choose_self (k i)

/-- Data needed by the closing coordinate are available at every late
dimension. -/
theorem sparseClosing_numeric_data {m : ℕ} (hm : sparseSeed ≤ m) :
    m + 1 ≤ nthPrime m ∧
    nthPrime m - (m + 1) ≤ sparseHeight m * (m - sparseHeight m) := by
  have hlo := index_add_two_le_nthPrime m
  have hcap := twice_nthPrime_sub_one_le_crossCapacity hm
  constructor
  · omega
  · omega

/-- Canonical closing support map for the prime construction. -/
noncomputable def primeSparseClosingFixed (m : ℕ) (hm : sparseSeed ≤ m) :
    ZMod (nthPrime m) → Finset (Fin m) :=
  sparseClosingFixed (sparseHeight_lt hm).le
    (sparseClosing_numeric_data hm).1 (sparseClosing_numeric_data hm).2

/-- Canonical reserved escape values. -/
noncomputable def primeSparseClosingEscape (m : ℕ) (hm : sparseSeed ≤ m) :
    Fin m → ZMod (nthPrime m) :=
  sparseClosingEscape (sparseClosing_numeric_data hm).1
    (sparseClosing_numeric_data hm).2

/-- The canonical closing supports are injective. -/
theorem primeSparseClosingFixed_injective {m : ℕ} (hm : sparseSeed ≤ m) :
    Function.Injective (primeSparseClosingFixed m hm) := by
  unfold primeSparseClosingFixed
  exact sparseClosingFixed_injective (sparseHeight_pos m) (sparseHeight_lt hm)
    (sparseClosing_numeric_data hm).1 (sparseClosing_numeric_data hm).2

/-- They protect every base coordinate. -/
theorem primeSparseClosing_protects {m : ℕ} (hm : sparseSeed ≤ m) :
    ClosingProtects (ZMod (nthPrime m))
      (primeSparseClosingFixed m hm) (primeSparseClosingEscape m hm) := by
  unfold primeSparseClosingFixed primeSparseClosingEscape
  exact sparseClosing_protects (sparseHeight_lt hm).le
    (sparseClosing_numeric_data hm).1 (sparseClosing_numeric_data hm).2

end Research

/-! ### Upstream module `Research/SparseModulusBound.lean` -/

/-!
# Polynomial-times-polylogarithmic modulus cutoff for sparse prime frames
-/

namespace Research

/-- The binary prime scale is monotone. -/
theorem binaryPrimeScale_mono : Monotone binaryPrimeScale := by
  intro a b hab
  unfold binaryPrimeScale
  have hr : Nat.log 2 a + 1 ≤ Nat.log 2 b + 1 := by
    exact Nat.add_le_add_right (Nat.log_mono_right hab) 1
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 128
    (Nat.mul_le_mul hr (Nat.pow_le_pow_right (n := 2) (by decide) hr))

/-- Every indexed prime below index `n` is bounded by the common scale at
`n`. -/
theorem nthPrime_le_binaryPrimeScale {i n : ℕ} (hin : i < n) :
    nthPrime i ≤ binaryPrimeScale n := by
  have hself := nthPrime_le_binary_log i
  have hmono := binaryPrimeScale_mono (Nat.succ_le_of_lt hin)
  exact hself.trans (by simpa [binaryPrimeScale] using hmono)

/-- Sparse heights are monotone. -/
theorem sparseHeight_mono : Monotone sparseHeight := by
  intro a b hab
  unfold sparseHeight sparseLog
  exact Nat.mul_le_mul_left 2048
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hab 1)) 1)

/-- Fixed product absorbing the finitely many unrestricted seed coordinates. -/
noncomputable def sparseSeedProduct : ℕ :=
  ∏ i ∈ Finset.range sparseSeed, nthPrime i

/-- The genuinely growing part of the maximum-modulus cutoff. -/
def sparseLateScale (m : ℕ) : ℕ :=
  (binaryPrimeScale (m + 1)) ^ 2 * binaryPrimeScale (sparseHeight m)

/-- Full explicit cutoff. -/
noncomputable def sparsePrimeCutoff (m : ℕ) : ℕ :=
  sparseSeedProduct * sparseLateScale m

/-- The fixed seed product is positive. -/
theorem sparseSeedProduct_pos : 0 < sparseSeedProduct := by
  apply Finset.prod_pos
  intro i _
  exact (nthPrime_prime i).pos

/-- A support using only seed indices has product at most the seed product. -/
theorem earlyPrimeSupport_le_seed {m : ℕ} (J : Finset (Fin m))
    (hJ : ∀ j ∈ J, j.val < sparseSeed) :
    (∏ j ∈ J, nthPrime j.val) ≤ sparseSeedProduct := by
  let V : Finset ℕ := J.image Fin.val
  have hV : V ⊆ Finset.range sparseSeed := by
    intro v hv
    change v ∈ J.image Fin.val at hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact Finset.mem_range.mpr (hJ j hj)
  have hprod : (∏ v ∈ V, nthPrime v) = ∏ j ∈ J, nthPrime j.val := by
    exact Finset.prod_image (fun _ _ _ _ h => Fin.ext h)
  have hdvd := Finset.prod_dvd_prod_of_subset V (Finset.range sparseSeed)
    nthPrime hV
  rw [hprod] at hdvd
  exact Nat.le_of_dvd sparseSeedProduct_pos hdvd

/-- Products over optionalized base supports are unchanged. -/
theorem sparseBaseSupportProduct_eq {m : ℕ} (J : Finset (Fin m)) :
    (∏ j ∈ J.map Function.Embedding.some,
      sparseFactors (fun i : Fin m => nthPrime i.val) (nthPrime m) j) =
      ∏ j ∈ J, nthPrime j.val := by
  rw [Finset.prod_map]
  rfl

/-- A closing support contributes the closing prime times its base product. -/
theorem sparseClosingSupportProduct_eq {m : ℕ} (J : Finset (Fin m)) :
    (∏ j ∈ insert none (J.map Function.Embedding.some),
      sparseFactors (fun i : Fin m => nthPrime i.val) (nthPrime m) j) =
      nthPrime m * ∏ j ∈ J, nthPrime j.val := by
  have hn : none ∉ J.map Function.Embedding.some := by simp
  rw [Finset.prod_insert hn, Finset.prod_map]
  rfl

/-- The common indexed-prime scale is positive. -/
theorem binaryPrimeScale_pos (n : ℕ) : 0 < binaryPrimeScale n := by
  unfold binaryPrimeScale
  have hr : 0 < Nat.log 2 n + 1 := by omega
  exact Nat.mul_pos (Nat.mul_pos (by decide) hr) (pow_pos (by decide) _)

/-- The late scale is positive. -/
theorem sparseLateScale_pos (m : ℕ) : 0 < sparseLateScale m := by
  unfold sparseLateScale
  exact Nat.mul_pos (pow_pos (binaryPrimeScale_pos _) _)
    (binaryPrimeScale_pos _)

/-- The product attached to a late base cross-pair support is bounded by the
late scale. -/
theorem crossPairFrameProduct_le_scale {m : ℕ} (i : Fin m)
    (hi : sparseSeed ≤ i.val) (c : CrossPair i.val (sparseHeight i.val)) :
    (∏ j ∈ insert i
        ((crossPairSupport (sparseHeight_lt hi).le c).map (earlierEmbedding i)),
      nthPrime j.val) ≤ sparseLateScale m := by
  let lo : Fin i.val :=
    ⟨c.1.val, lt_of_lt_of_le c.1.isLt (sparseHeight_lt hi).le⟩
  let hiidx : Fin i.val :=
    ⟨sparseHeight i.val + c.2.val, by
      calc
        sparseHeight i.val + c.2.val <
            sparseHeight i.val + (i.val - sparseHeight i.val) :=
          Nat.add_lt_add_left c.2.isLt _
        _ = i.val := Nat.add_sub_of_le (sparseHeight_lt hi).le⟩
  have hlohi : lo ≠ hiidx := by
    exact crossPair_low_ne_high (sparseHeight_lt hi).le c
  have hnoti : i ∉
      (crossPairSupport (sparseHeight_lt hi).le c).map (earlierEmbedding i) := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨j, _, hji⟩ := hmem
    have hv := congrArg Fin.val hji
    exact (ne_of_lt j.isLt) hv
  have hpi : nthPrime i.val ≤ binaryPrimeScale (m + 1) :=
    nthPrime_le_binaryPrimeScale (by omega)
  have hphi : nthPrime hiidx.val ≤ binaryPrimeScale (m + 1) :=
    nthPrime_le_binaryPrimeScale (by omega)
  have hhmono : sparseHeight i.val ≤ sparseHeight m :=
    sparseHeight_mono (by omega)
  have hplo : nthPrime lo.val ≤ binaryPrimeScale (sparseHeight m) := by
    apply nthPrime_le_binaryPrimeScale
    have hlo := c.1.isLt
    dsimp [lo]
    omega
  rw [Finset.prod_insert hnoti]
  have hpair : crossPairSupport (sparseHeight_lt hi).le c = {lo, hiidx} := rfl
  rw [hpair, Finset.prod_map]
  rw [Finset.prod_insert (by simpa using hlohi), Finset.prod_singleton]
  change nthPrime i.val * (nthPrime lo.val * nthPrime hiidx.val) ≤ sparseLateScale m
  unfold sparseLateScale
  calc
    nthPrime i.val * (nthPrime lo.val * nthPrime hiidx.val) ≤
        binaryPrimeScale (m + 1) *
          (binaryPrimeScale (sparseHeight m) * binaryPrimeScale (m + 1)) := by
      gcongr
    _ = (binaryPrimeScale (m + 1)) ^ 2 * binaryPrimeScale (sparseHeight m) := by
      ring

/-- Every allowed closing code also has product bounded by the late scale. -/
theorem closingCodePrimeProduct_le_scale {m : ℕ} (hm : sparseSeed ≤ m)
    (code : ClosingSupportCode m (sparseHeight m)) :
    nthPrime m *
        (∏ j ∈ closingCodeSupport (sparseHeight_lt hm).le code,
          nthPrime j.val) ≤ sparseLateScale m := by
  let S := binaryPrimeScale (m + 1)
  let T := binaryPrimeScale (sparseHeight m)
  have hSpos : 0 < S := binaryPrimeScale_pos _
  have hTpos : 0 < T := binaryPrimeScale_pos _
  have hpm : nthPrime m ≤ S := nthPrime_le_binaryPrimeScale (by omega)
  cases code with
  | none =>
      simp only [closingCodeSupport, Finset.prod_empty, mul_one]
      calc
        nthPrime m ≤ S := hpm
        _ ≤ S * S := Nat.le_mul_of_pos_right S hSpos
        _ ≤ S * S * T := Nat.le_mul_of_pos_right (S * S) hTpos
        _ = sparseLateScale m := by simp [sparseLateScale, S, T, pow_two]
  | some code =>
      cases code with
      | inl j =>
          simp only [closingCodeSupport, Finset.prod_singleton]
          have hpj : nthPrime j.val ≤ S := nthPrime_le_binaryPrimeScale (by omega)
          calc
            nthPrime m * nthPrime j.val ≤ S * S := Nat.mul_le_mul hpm hpj
            _ ≤ S * S * T := Nat.le_mul_of_pos_right (S * S) hTpos
            _ = sparseLateScale m := by simp [sparseLateScale, S, T, pow_two]
      | inr c =>
          let lo : Fin m :=
            ⟨c.1.val, lt_of_lt_of_le c.1.isLt (sparseHeight_lt hm).le⟩
          let hiidx : Fin m :=
            ⟨sparseHeight m + c.2.val, by
              calc
                sparseHeight m + c.2.val <
                    sparseHeight m + (m - sparseHeight m) :=
                  Nat.add_lt_add_left c.2.isLt _
                _ = m := Nat.add_sub_of_le (sparseHeight_lt hm).le⟩
          have hlohi : lo ≠ hiidx :=
            crossPair_low_ne_high (sparseHeight_lt hm).le c
          have hplo : nthPrime lo.val ≤ T := by
            apply nthPrime_le_binaryPrimeScale
            exact c.1.isLt
          have hphi : nthPrime hiidx.val ≤ S :=
            nthPrime_le_binaryPrimeScale (by omega)
          have hpair : closingCodeSupport (sparseHeight_lt hm).le
              (some (Sum.inr c)) = {lo, hiidx} := rfl
          rw [hpair, Finset.prod_insert (by simpa using hlohi),
            Finset.prod_singleton]
          calc
            nthPrime m * (nthPrime lo.val * nthPrime hiidx.val) ≤
                S * (T * S) := by gcongr
            _ = sparseLateScale m := by simp [sparseLateScale, S, T, pow_two]; ring

/-- Every support used by the assignment built from a range profile belongs
to its advertised mixed pool. -/
theorem primeSparseAssigned_mem_pool {m : ℕ}
    (R : SparseRangeProfile (fun i : Fin m => nthPrime i.val)
      (PrimeSparsePool m))
    (i : Fin m) (a : NonzeroResidue (nthPrime i.val)) :
    assignmentForSparseRanges (fun j : Fin m => nthPrime j.val)
        (PrimeSparsePool m) (primeSparsePoolSupport m) R i a ∈
      sparsePooledSupports (fun j : Fin m => nthPrime j.val)
        sparseSeed sparseHeight
        (fun j hj => (sparseHeight_lt hj).le)
        (primeDefaultAssignment m) i := by
  let A := assignmentForSparseRanges (fun j : Fin m => nthPrime j.val)
    (PrimeSparsePool m) (primeSparsePoolSupport m) R
  have hm : A i a ∈ assignmentRange (fun j : Fin m => nthPrime j.val) A i := by
    rw [assignmentRange, Finset.mem_image]
    exact ⟨a, Finset.mem_univ _, rfl⟩
  rw [assignmentForSparseRanges_range] at hm
  obtain ⟨s, hs, hsa⟩ := Finset.mem_image.mp hm
  have hp := s.property
  simpa [primeSparsePoolSupport] using hsa ▸ hp

/-- Every modulus in every prime sparse range-profile system is below the
explicit sparse cutoff. -/
theorem primeSparseSystem_modulus_le_cutoff {m : ℕ} (hm : sparseSeed ≤ m)
    (R : SparseRangeProfile (fun i : Fin m => nthPrime i.val)
      (PrimeSparsePool m))
    (c : CongruenceClass)
    (hc : c ∈ sparseAssignmentSystem
      (fun i : Fin m => nthPrime i.val) (nthPrime m)
      (fun i => (nthPrime_prime i.val).two_le) (nthPrime_prime m).two_le
      (sparseNthPrime_pairwise_coprime m)
      (primeSparseClosingFixed m hm)
      (assignmentForSparseRanges (fun i : Fin m => nthPrime i.val)
        (PrimeSparsePool m) (primeSparsePoolSupport m) R)) :
    c.1 ≤ sparsePrimeCutoff m := by
  classical
  let q := fun i : Fin m => nthPrime i.val
  let P := nthPrime m
  let A := assignmentForSparseRanges q (PrimeSparsePool m)
    (primeSparsePoolSupport m) R
  let close := primeSparseClosingFixed m hm
  rw [sparseAssignmentSystem, Finset.mem_image] at hc
  obtain ⟨d, _, rfl⟩ := hc
  rw [sparseArithmeticClass_modulus q P
    (fun i => (nthPrime_prime i.val).two_le) (nthPrime_prime m).two_le
    (sparseNthPrime_pairwise_coprime m) close A d]
  cases d with
  | inl d =>
      rw [sparseFrameSupport, sparseBaseSupportProduct_eq]
      by_cases hi : sparseSeed ≤ d.index.val
      · have hmem := primeSparseAssigned_mem_pool R d.index
          ⟨d.value, d.value_ne_zero⟩
        simp only [sparsePooledSupports, dif_pos hi] at hmem
        rw [mem_crossPairFamily_iff (sparseHeight_lt hi).le] at hmem
        obtain ⟨code, hcode⟩ := hmem
        have hb := crossPairFrameProduct_le_scale d.index hi code
        have heq : assignedFixed q A d =
            (crossPairSupport (sparseHeight_lt hi).le code).map
              (earlierEmbedding d.index) := by
          unfold assignedFixed A q
          rw [hcode]
        have hb' :
            (∏ j ∈ frameSupport q (assignedFixed q A) d,
              nthPrime j.val) ≤ sparseLateScale m := by
          simpa [frameSupport, heq] using hb
        calc
          (∏ j ∈ frameSupport q (assignedFixed q A) d,
              nthPrime j.val) ≤ sparseLateScale m := hb'
          _ ≤ sparseSeedProduct * sparseLateScale m :=
            Nat.le_mul_of_pos_left _ sparseSeedProduct_pos
          _ = sparsePrimeCutoff m := by rfl
      · have hseed := earlyPrimeSupport_le_seed
          (frameSupport q (assignedFixed q A) d) (by
            intro j hj
            rcases Finset.mem_insert.mp hj with hjd | hjfixed
            · simpa [hjd] using Nat.lt_of_not_ge hi
            · have hlt := assignedFixed_fixesEarlier q A d j hjfixed
              exact lt_trans hlt (Nat.lt_of_not_ge hi))
        calc
          (∏ j ∈ frameSupport q (assignedFixed q A) d,
              nthPrime j.val) ≤ sparseSeedProduct := hseed
          _ ≤ sparseSeedProduct * sparseLateScale m :=
            Nat.le_mul_of_pos_right _ (sparseLateScale_pos m)
          _ = sparsePrimeCutoff m := by rfl
  | inr a =>
      rw [sparseFrameSupport, sparseClosingSupportProduct_eq]
      let code : ClosingSupportCode m (sparseHeight m) :=
        closingCodeEmbedding (sparseClosing_numeric_data hm).1
          (sparseClosing_numeric_data hm).2 ((ZMod.finEquiv (nthPrime m)).symm a)
      have hclose : close a = closingCodeSupport (sparseHeight_lt hm).le code := by
        rfl
      change primeSparseClosingFixed m hm a =
        closingCodeSupport (sparseHeight_lt hm).le code at hclose
      change nthPrime m *
        (∏ j ∈ primeSparseClosingFixed m hm a, nthPrime j.val) ≤
          sparsePrimeCutoff m
      rw [hclose]
      have hb := closingCodePrimeProduct_le_scale hm code
      calc
        nthPrime m *
            (∏ j ∈ closingCodeSupport (sparseHeight_lt hm).le code,
              nthPrime j.val) ≤ sparseLateScale m := hb
        _ ≤ sparseSeedProduct * sparseLateScale m :=
          Nat.le_mul_of_pos_left _ sparseSeedProduct_pos
        _ = sparsePrimeCutoff m := by rfl

end Research

/-! ### Upstream module `Research/SparseParametricLower.lean` -/

/-!
# Parametric near-linear-exponent lower bound
-/

namespace Research

/-- All indexed-prime sparse range profiles are counted below the explicit
polynomial-times-polylogarithmic cutoff. -/
theorem primeSparseProfile_count_le_coveringCount (m : ℕ)
    (hm : sparseSeed ≤ m) :
    (∏ i : Fin m,
        (Fintype.card (PrimeSparsePool m i)).choose (nthPrime i.val - 1)) ≤
      coveringCount (sparsePrimeCutoff m) := by
  apply sparseRangeProfile_card_le_coveringCount
    (fun i : Fin m => nthPrime i.val) (nthPrime m) (PrimeSparsePool m)
    (fun i => (nthPrime_prime i.val).two_le) (nthPrime_prime m).two_le
    (sparseNthPrime_pairwise_coprime m)
    (primeSparseClosingFixed m hm) (primeSparseClosingEscape m hm)
    (primeSparseClosing_protects hm) (primeSparseClosingFixed_injective hm)
    (primeSparsePoolSupport m) (sparsePrimeCutoff m)
  intro R c hc
  exact primeSparseSystem_modulus_le_cutoff hm R c hc

/-- Main finite lower bound: independently varying low-product support ranges
at all late coordinates gives exponentially many systems. -/
theorem explicit_sparse_parametric_lower (m : ℕ) (hm : sparseSeed ≤ m) :
    2 ^ sparsePrimeExponent m ≤ coveringCount (sparsePrimeCutoff m) := by
  exact (two_pow_sparsePrimeExponent_le_profile_count m).trans
    (primeSparseProfile_count_le_coveringCount m hm)

end Research

/-! ### Upstream module `Research/SparseExponentBound.lean` -/

/-!
# Elementary quadratic lower bound for the sparse profile exponent
-/

namespace Research

/-- Adding one late coordinate adds its complete nonzero-residue count to the
sparse exponent. -/
theorem sparsePrimeExponent_succ {m : ℕ} (hm : sparseSeed ≤ m) :
    sparsePrimeExponent (m + 1) = sparsePrimeExponent m + (nthPrime m - 1) := by
  unfold sparsePrimeExponent
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [hm]

/-- A binomial (triangular-number) lower bound for the exponent. -/
theorem choose_two_le_sparsePrimeExponent {m : ℕ} (hm : sparseSeed ≤ m) :
    (m - sparseSeed).choose 2 ≤ sparsePrimeExponent m := by
  induction m, hm using Nat.le_induction with
  | base =>
      have hempty :
          (Finset.univ.filter fun i : Fin sparseSeed => sparseSeed ≤ i.val) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hi
        omega
      simp [sparsePrimeExponent, hempty]
  | succ m hm ih =>
      rw [sparsePrimeExponent_succ hm]
      have hp := index_add_two_le_nthPrime m
      have ht : m - sparseSeed ≤ nthPrime m - 1 := by omega
      have hsub : m + 1 - sparseSeed = (m - sparseSeed) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.choose_one_right]
      calc
        m - sparseSeed + (m - sparseSeed).choose 2 ≤
            (nthPrime m - 1) + sparsePrimeExponent m := Nat.add_le_add ht ih
        _ = sparsePrimeExponent m + (nthPrime m - 1) := Nat.add_comm _ _

/-- The exponent is at least a triangular number, hence quadratic in the
number of late coordinates. -/
theorem triangular_le_sparsePrimeExponent {m : ℕ} (hm : sparseSeed ≤ m) :
    (m - sparseSeed) * (m - sparseSeed - 1) / 2 ≤ sparsePrimeExponent m := by
  rw [← Nat.choose_two_right]
  exact choose_two_le_sparsePrimeExponent hm

/-- Strengthened finite parametric lower bound with a simple explicit
quadratic exponent. -/
theorem explicit_sparse_quadratic_parametric_lower (m : ℕ)
    (hm : sparseSeed ≤ m) :
    2 ^ ((m - sparseSeed) * (m - sparseSeed - 1) / 2) ≤
      coveringCount (sparsePrimeCutoff m) := by
  exact (Nat.pow_le_pow_right (by decide) (triangular_le_sparsePrimeExponent hm)).trans
    (explicit_sparse_parametric_lower m hm)

end Research

/-! ### Upstream module `Research/SparseCutoffPolynomial.lean` -/

/-!
# Elementary polynomial-polylog upper bound for the sparse cutoff
-/

namespace Research

/-- A direct linear-times-log upper bound for the common prime scale. -/
theorem binaryPrimeScale_le_linear_log {n : ℕ} (hn : 0 < n) :
    binaryPrimeScale n ≤ 256 * n * (Nat.log 2 n + 1) := by
  let r := Nat.log 2 n + 1
  have hp0 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hp : 2 ^ r ≤ 2 * n := by
    dsimp [r]
    rw [pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hp0
  unfold binaryPrimeScale
  calc
    128 * r * 2 ^ r ≤ 128 * r * (2 * n) := Nat.mul_le_mul_left (128 * r) hp
    _ = 256 * n * r := by ring

/-- The exact sparse cutoff is at most a fixed constant times
`(m+1)^2 * sparseLog(m)^4`. -/
theorem sparsePrimeCutoff_le_polynomial_log (m : ℕ) :
    sparsePrimeCutoff m ≤
      (sparseSeedProduct * (256 ^ 3 * 2048 * 2049)) *
        (m + 1) ^ 2 * (sparseLog m) ^ 4 := by
  let r := sparseLog m
  let h := sparseHeight m
  let S := binaryPrimeScale (m + 1)
  let T := binaryPrimeScale h
  have hr : 1 ≤ r := by simp [r, sparseLog]
  have hh : h = 2048 * r := by rfl
  have hS : S ≤ 256 * (m + 1) * r := by
    simpa [S, r, sparseLog] using
      (binaryPrimeScale_le_linear_log (n := m + 1) (by omega))
  have hlogh : Nat.log 2 h + 1 ≤ 2049 * r := by
    have hlog := Nat.log_le_self 2 h
    rw [hh] at hlog ⊢
    nlinarith
  have hT0 := binaryPrimeScale_le_linear_log (n := h) (sparseHeight_pos m)
  have hT : T ≤ 256 * (2048 * r) * (2049 * r) := by
    calc
      T ≤ 256 * h * (Nat.log 2 h + 1) := hT0
      _ ≤ 256 * h * (2049 * r) := Nat.mul_le_mul_left (256 * h) hlogh
      _ = 256 * (2048 * r) * (2049 * r) := by rw [hh]
  unfold sparsePrimeCutoff sparseLateScale
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hS hS) hT
  calc
    sparseSeedProduct * (S ^ 2 * T) ≤
        sparseSeedProduct *
          ((256 * (m + 1) * r) ^ 2 *
            (256 * (2048 * r) * (2049 * r))) := by
      apply Nat.mul_le_mul_left
      simpa [pow_two] using hmul
    _ = sparseSeedProduct * (256 ^ 3 * 2048 * 2049) *
          (m + 1) ^ 2 * r ^ 4 := by ring

end Research

/-! ### Upstream module `Research/SparseAllCutoff.lean` -/

/-!
# Explicit sparse lower bound at every sufficiently large cutoff
-/

namespace Research

/-- The pre-subtraction quotient in the all-cutoff interpolation. -/
def sparseAllCutoffQuotient (D x : ℕ) : ℕ :=
  Nat.sqrt (x / D) / (Nat.log 2 (x + 1) + 1) ^ 2

/-- Dimension selected from an arbitrary cutoff, with `D` any fixed
coefficient dominating the construction's seed coefficient. -/
def sparseAllCutoffIndex (D x : ℕ) : ℕ :=
  sparseAllCutoffQuotient D x - 1

/-- By construction, the explicit parametric cutoff at the selected dimension
fits under `x`. -/
theorem sparsePrimeCutoff_selected_le (D x : ℕ)
    (hD : sparseSeedProduct * (256 ^ 3 * 2048 * 2049) ≤ D)
    (hm : sparseSeed ≤ sparseAllCutoffIndex D x) :
    sparsePrimeCutoff (sparseAllCutoffIndex D x) ≤ x := by
  let R := Nat.log 2 (x + 1) + 1
  let t := Nat.sqrt (x / D)
  let q := sparseAllCutoffQuotient D x
  let m := sparseAllCutoffIndex D x
  have hDpos : 0 < D := by
    have hc : 0 < sparseSeedProduct * (256 ^ 3 * 2048 * 2049) :=
      Nat.mul_pos sparseSeedProduct_pos (by norm_num)
    omega
  have hR : 0 < R := by simp [R]
  have hqdef : q = t / R ^ 2 := by rfl
  have hmdef : m = q - 1 := by rfl
  have hqpos : 0 < q := by
    change sparseSeed ≤ m at hm
    rw [hmdef] at hm
    unfold sparseSeed at hm
    omega
  have hm1 : m + 1 = q := by omega
  have hqt : q * R ^ 2 ≤ t := by
    rw [hqdef]
    exact Nat.div_mul_le_self _ _
  have htdiv : t ^ 2 ≤ x / D := by
    simpa [t, pow_two] using Nat.sqrt_le (x / D)
  have hDx : D * (x / D) ≤ x := Nat.mul_div_le x D
  have hqx : q ≤ x := by
    have hqt' : q ≤ t := by
      calc
        q = q * 1 := by omega
        _ ≤ q * R ^ 2 := Nat.mul_le_mul_left q (by nlinarith)
        _ ≤ t := hqt
    exact hqt'.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
  have hmx : m + 1 ≤ x + 1 := by omega
  have hrR : sparseLog m ≤ R := by
    unfold sparseLog R
    exact Nat.add_le_add_right (Nat.log_mono_right hmx) 1
  have ha : (m + 1) * (sparseLog m) ^ 2 ≤ t := by
    calc
      (m + 1) * (sparseLog m) ^ 2 = q * (sparseLog m) ^ 2 := by rw [hm1]
      _ ≤ q * R ^ 2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hrR 2)
      _ ≤ t := hqt
  have hsq : ((m + 1) * (sparseLog m) ^ 2) ^ 2 ≤ t ^ 2 :=
    Nat.pow_le_pow_left ha 2
  have hpoly := sparsePrimeCutoff_le_polynomial_log m
  calc
    sparsePrimeCutoff m ≤
        (sparseSeedProduct * (256 ^ 3 * 2048 * 2049)) *
          (m + 1) ^ 2 * (sparseLog m) ^ 4 := hpoly
    _ ≤ D * (m + 1) ^ 2 * (sparseLog m) ^ 4 := by gcongr
    _ = D * (((m + 1) * (sparseLog m) ^ 2) ^ 2) := by ring
    _ ≤ D * t ^ 2 := Nat.mul_le_mul_left D hsq
    _ ≤ D * (x / D) := Nat.mul_le_mul_left D htdiv
    _ ≤ x := hDx

set_option maxRecDepth 100000 in
/-- A simpler direct all-cutoff form: the exponent is quadratic in the
explicit quotient `sqrt(x/D)/(log_2(x+1)+1)^2`. -/
theorem explicit_sparse_quotient_lower (D x : ℕ)
    (hD : sparseSeedProduct * (256 ^ 3 * 2048 * 2049) ≤ D)
    (hq : 2 * (sparseSeed + 1) ≤ sparseAllCutoffQuotient D x) :
    2 ^ ((sparseAllCutoffQuotient D x / 2).choose 2) ≤ coveringCount x := by
  set q := sparseAllCutoffQuotient D x with hqdef
  set m := sparseAllCutoffIndex D x with hmraw
  change 2 * (sparseSeed + 1) ≤ q at hq
  have hqpos : 0 < q := by omega
  have hmdef : m = q - 1 := by
    rw [hmraw, hqdef]
    rfl
  have hseedq : sparseSeed + 1 ≤ q := by
    exact (Nat.le_mul_of_pos_left (sparseSeed + 1) (by decide : 0 < 2)).trans hq
  have hm : sparseSeed ≤ m := by
    rw [hmdef]
    exact Nat.le_sub_of_add_le hseedq
  have hhalf : q / 2 ≤ m - sparseSeed := by
    rw [hmdef, Nat.sub_sub]
    have hseedhalf : sparseSeed + 1 ≤ q / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      simpa [Nat.mul_comm] using hq
    have hdiv : q / 2 * 2 ≤ q := Nat.div_mul_le_self _ _
    apply Nat.le_sub_of_add_le
    calc
      q / 2 + (1 + sparseSeed) ≤ q / 2 + q / 2 := by
        gcongr
        simpa [Nat.add_comm] using hseedhalf
      _ = q / 2 * 2 := by ring
      _ ≤ q := hdiv
  have hchoose : (q / 2).choose 2 ≤ (m - sparseSeed).choose 2 :=
    Nat.choose_le_choose 2 hhalf
  have hparam := explicit_sparse_quadratic_parametric_lower m hm
  rw [← Nat.choose_two_right] at hparam
  have hcut0 := sparsePrimeCutoff_selected_le D x hD (by simpa [hmraw] using hm)
  have hcut : sparsePrimeCutoff m ≤ x := by simpa [hmraw] using hcut0
  exact (Nat.pow_le_pow_right (by decide) hchoose).trans
    (hparam.trans (coveringCount_mono hcut))

end Research

/-! ### Upstream module `Research/UpperBound.lean` -/

/-!
# An explicit universal upper bound
-/

namespace Research

noncomputable section

/-- Record, for each potential modulus `n≤x`, the unique selected residue if
one exists. Values 0 and 1 are harmless unused coordinates. -/
def encodeDistinctSystem (x : ℕ) (S : Finset CongruenceClass) :
    Fin (x + 1) → Option (Fin (x + 1)) := fun n =>
  if h : ∃ a : Fin (x + 1), (n.val, a.val) ∈ S then
    some (Classical.choose h)
  else none

/-- For a distinct-modulus family, the encoding at `n` equals `some a`
exactly when `(n,a)` is in the family. -/
theorem encodeDistinctSystem_eq_some_iff (x : ℕ)
    (S : Finset CongruenceClass) (hdist : HasDistinctModuli S)
    (n a : Fin (x + 1)) :
    encodeDistinctSystem x S n = some a ↔ (n.val, a.val) ∈ S := by
  classical
  unfold encodeDistinctSystem
  split_ifs with h
  · let b := Classical.choose h
    have hb : (n.val, b.val) ∈ S := Classical.choose_spec h
    constructor
    · intro heq
      have hba : b = a := Option.some.inj heq
      simpa [b, hba] using hb
    · intro ha
      have hpairs : (n.val, b.val) = (n.val, a.val) :=
        hdist hb ha rfl
      have hba : b = a := Fin.ext (congrArg Prod.snd hpairs)
      exact congrArg some hba
  · constructor
    · simp
    · intro ha
      exact False.elim (h ⟨a, ha⟩)

/-- The encoding is injective on the systems counted by `coveringCount`. -/
theorem encodeDistinctSystem_injective (x : ℕ) :
    Function.Injective (fun S : ↥(MinimalDistinctCoveringSystemsUpTo x) =>
      encodeDistinctSystem x S.val) := by
  classical
  intro S T henc
  apply Subtype.ext
  apply Finset.ext
  intro c
  have hSdata : S.val ⊆ ClassesUpTo x ∧
      IsMinimalDistinctCoveringSystem S.val := by
    have hmem := S.property
    change S.val ∈ (ClassesUpTo x).powerset.filter
      IsMinimalDistinctCoveringSystem at hmem
    have hd := Finset.mem_filter.mp hmem
    exact ⟨Finset.mem_powerset.mp hd.1, hd.2⟩
  have hTdata : T.val ⊆ ClassesUpTo x ∧
      IsMinimalDistinctCoveringSystem T.val := by
    have hmem := T.property
    change T.val ∈ (ClassesUpTo x).powerset.filter
      IsMinimalDistinctCoveringSystem at hmem
    have hd := Finset.mem_filter.mp hmem
    exact ⟨Finset.mem_powerset.mp hd.1, hd.2⟩
  have hSmin := hSdata.2
  have hTmin := hTdata.2
  have hSsub := hSdata.1
  have hTsub := hTdata.1
  constructor
  · intro hcS
    have hcUp := hSsub hcS
    rcases c with ⟨n, a⟩
    have hn : n < x + 1 := by
      simp [ClassesUpTo] at hcUp
      omega
    have ha : a < x + 1 := by
      have hv := hSmin.1 (n, a) hcS
      change 2 ≤ n ∧ a < n at hv
      omega
    let nf : Fin (x + 1) := ⟨n, hn⟩
    let af : Fin (x + 1) := ⟨a, ha⟩
    have hs : encodeDistinctSystem x S.val nf = some af :=
      (encodeDistinctSystem_eq_some_iff x S.val hSmin.2.1 nf af).2 hcS
    have ht : encodeDistinctSystem x T.val nf = some af := by
      have he := congrFun henc nf
      change encodeDistinctSystem x S.val nf =
        encodeDistinctSystem x T.val nf at he
      rw [← he]
      exact hs
    exact (encodeDistinctSystem_eq_some_iff x T.val hTmin.2.1 nf af).1 ht
  · intro hcT
    have hcUp := hTsub hcT
    rcases c with ⟨n, a⟩
    have hn : n < x + 1 := by
      simp [ClassesUpTo] at hcUp
      omega
    have ha : a < x + 1 := by
      have hv := hTmin.1 (n, a) hcT
      change 2 ≤ n ∧ a < n at hv
      omega
    let nf : Fin (x + 1) := ⟨n, hn⟩
    let af : Fin (x + 1) := ⟨a, ha⟩
    have ht : encodeDistinctSystem x T.val nf = some af :=
      (encodeDistinctSystem_eq_some_iff x T.val hTmin.2.1 nf af).2 hcT
    have hs : encodeDistinctSystem x S.val nf = some af := by
      have he := congrFun henc nf
      change encodeDistinctSystem x S.val nf =
        encodeDistinctSystem x T.val nf at he
      rw [he]
      exact ht
    exact (encodeDistinctSystem_eq_some_iff x S.val hSmin.2.1 nf af).1 hs

/-- Explicit version of the standard `exp(O(x log x))` upper bound. -/
theorem coveringCount_le_elementary (x : ℕ) :
    coveringCount x ≤ (x + 2) ^ (x + 1) := by
  classical
  have hcard := Fintype.card_le_of_injective
    (fun S : ↥(MinimalDistinctCoveringSystemsUpTo x) =>
      encodeDistinctSystem x S.val)
    (encodeDistinctSystem_injective x)
  simpa [coveringCount] using hcard

end

end Research

/-! ### Upstream module `Research/SparseFinalEstimate.lean` -/

/-!
# Matching exponent-scale estimate for the covering-system count
-/

/-! ### Upstream module `Research/SparseCoarseBound.lean` -/

/-!
# A simpler coarse exponent extracted from the sparse all-cutoff bound
-/

namespace Research

/-- A denominator convenient for stating the sparse lower exponent without
nested integer square roots or binomial coefficients. -/
def sparseCoarseDenominator (D x : ℕ) : ℕ :=
  2048 * D * (Nat.log 2 (x + 1) + 1) ^ 4

/-- Once the interpolation quotient is nontrivial, its binomial exponent
absorbs `x` divided by a fixed constant and four binary logarithms. -/
theorem sparse_coarseExponent_le_choose (D x : ℕ) (hD : 0 < D)
    (hq : 8 ≤ sparseAllCutoffQuotient D x) :
    x / sparseCoarseDenominator D x ≤
      (sparseAllCutoffQuotient D x / 2).choose 2 := by
  let R := Nat.log 2 (x + 1) + 1
  let y := x / D
  let t := Nat.sqrt y
  let q := sparseAllCutoffQuotient D x
  let n := q / 2
  let e := n.choose 2
  have hR : 0 < R := by simp [R]
  have hR2 : 0 < R ^ 2 := pow_pos hR _
  have hqdef : q = t / R ^ 2 := by rfl
  have hndef : n = q / 2 := by rfl
  have hedef : e = n.choose 2 := by rfl
  have hqt : q * R ^ 2 ≤ t := by
    rw [hqdef]
    exact Nat.div_mul_le_self _ _
  have htpos : 0 < t := by
    have hqpos : 0 < q := by omega
    nlinarith
  have htupper : t < (q + 1) * R ^ 2 := by
    have hm := Nat.mod_lt t hR2
    have heq := Nat.div_add_mod t (R ^ 2)
    rw [← hqdef] at heq
    nlinarith
  have htq : t ≤ 2 * q * R ^ 2 := by
    have hqone : q + 1 ≤ 2 * q := by omega
    exact (Nat.le_of_lt htupper).trans (Nat.mul_le_mul_right (R ^ 2) hqone)
  have hypos : 0 < y := by
    have hyt := Nat.sqrt_le y
    nlinarith
  have hysq : y ≤ 4 * t ^ 2 := by
    have hylt := Nat.lt_succ_sqrt' y
    have htone : t + 1 ≤ 2 * t := by omega
    have hs : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left htone 2
    nlinarith
  have hxdiv : x < D * (y + 1) := by
    have hm := Nat.mod_lt x hD
    have heq := Nat.div_add_mod x D
    change D * y + x % D = x at heq
    nlinarith
  have hxy : x ≤ 2 * D * y := by
    have hyone : y + 1 ≤ 2 * y := by omega
    have htmp : D * (y + 1) ≤ 2 * D * y := by nlinarith
    exact (Nat.le_of_lt hxdiv).trans htmp
  have hxq : x ≤ 32 * D * R ^ 4 * q ^ 2 := by
    have htq2 : t ^ 2 ≤ (2 * q * R ^ 2) ^ 2 := Nat.pow_le_pow_left htq 2
    calc
      x ≤ 2 * D * y := hxy
      _ ≤ 2 * D * (4 * t ^ 2) := Nat.mul_le_mul_left (2 * D) hysq
      _ ≤ 2 * D * (4 * (2 * q * R ^ 2) ^ 2) := by gcongr
      _ = 32 * D * R ^ 4 * q ^ 2 := by ring
  have hn : 4 ≤ n := by
    rw [hndef]
    omega
  have hqn : q ≤ 3 * n := by
    have hdiv := Nat.div_add_mod q 2
    have hmod := Nat.mod_lt q (by decide : 0 < 2)
    rw [← hndef] at hdiv
    omega
  have heq : 2 * e = n * (n - 1) := by
    rw [hedef, Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    omega
  have hnchoose : n ^ 2 ≤ 4 * e := by
    have hnlin : n ≤ 2 * (n - 1) := by omega
    nlinarith
  have hqchoose : q ^ 2 ≤ 36 * e := by
    have hs : q ^ 2 ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left hqn 2
    nlinarith
  have hxchoose : x ≤ sparseCoarseDenominator D x * e := by
    unfold sparseCoarseDenominator
    change x ≤ 2048 * D * R ^ 4 * e
    calc
      x ≤ 32 * D * R ^ 4 * q ^ 2 := hxq
      _ ≤ 32 * D * R ^ 4 * (36 * e) := Nat.mul_le_mul_left _ hqchoose
      _ ≤ 2048 * D * R ^ 4 * e := by nlinarith
  have hden : 0 < sparseCoarseDenominator D x := by
    unfold sparseCoarseDenominator
    positivity
  change x / sparseCoarseDenominator D x ≤ e
  exact Nat.div_le_of_le_mul hxchoose

/-- A pointwise power-of-two lower bound with exponent
`x / (2048 D (log₂(x+1)+1)^4)`. -/
theorem explicit_sparse_coarse_lower (D x : ℕ)
    (hD : sparseSeedProduct * (256 ^ 3 * 2048 * 2049) ≤ D)
    (hq : 2 * (sparseSeed + 1) ≤ sparseAllCutoffQuotient D x) :
    2 ^ (x / sparseCoarseDenominator D x) ≤ coveringCount x := by
  have hDpos : 0 < D := by
    have hc : 0 < sparseSeedProduct * (256 ^ 3 * 2048 * 2049) :=
      Nat.mul_pos sparseSeedProduct_pos (by norm_num)
    omega
  have hseed8 : 8 ≤ 2 * (sparseSeed + 1) := by
    unfold sparseSeed
    norm_num
  have hq8 : 8 ≤ sparseAllCutoffQuotient D x := hseed8.trans hq
  exact (Nat.pow_le_pow_right (by decide)
      (sparse_coarseExponent_le_choose D x hDpos hq8)).trans
    (explicit_sparse_quotient_lower D x hD hq)

end Research

/-! ### Upstream module `Research/SparseAsymptotic.lean` -/

/-!
# Asymptotic exponent scale of the sparse construction
-/

namespace Research

open _root_.Filter _root_.Asymptotics
open scoped _root_.Topology

/-- Every fixed power of the integer binary logarithm occurring in the sparse
cutoff is little-o of the cutoff itself. -/
theorem sparseBinaryLogPow_isLittleO (k : ℕ) :
    (fun x : ℕ => (((Nat.log 2 (x + 1) + 1 : ℕ) : ℝ) ^ k)) =o[atTop]
      (fun x : ℕ => (x : ℝ)) := by
  have hshift : Tendsto (fun x : ℕ => ((x + 1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := k)).comp_tendsto hshift
  rw [isLittleO_iff]
  intro ε hε
  let c : ℝ := (Real.log 2)⁻¹ + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hδ : 0 < ε / (2 * c ^ k) := by positivity
  have hb := hlog.bound hδ
  have hloglarge : ∀ᶠ x : ℕ in atTop,
      1 ≤ Real.log ((x + 1 : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp hshift).eventually_ge_atTop 1
  filter_upwards [hb, hloglarge, Ici_mem_atTop 1] with x hx hL hx1
  let L := Real.log ((x + 1 : ℕ) : ℝ)
  let R : ℕ := Nat.log 2 (x + 1) + 1
  have hnatlog := Real.natLog_le_logb (x + 1) 2
  have hR : (R : ℝ) ≤ c * L := by
    have hbase : Real.logb 2 ((x + 1 : ℕ) : ℝ) = L * (Real.log 2)⁻¹ := by
      simp [Real.logb, L, div_eq_mul_inv]
    dsimp only [R]
    push_cast
    have hnatlog' : ((Nat.log 2 (x + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (((x + 1 : ℕ) : ℝ)) := by simpa using hnatlog
    rw [hbase] at hnatlog'
    dsimp [c]
    nlinarith
  have hRnonneg : (0 : ℝ) ≤ R := by positivity
  have hLnonneg : 0 ≤ L := le_trans (by norm_num) hL
  have hpow : (R : ℝ) ^ k ≤ c ^ k * L ^ k := by
    calc
      (R : ℝ) ^ k ≤ (c * L) ^ k := pow_le_pow_left₀ hRnonneg hR k
      _ = c ^ k * L ^ k := mul_pow c L k
  have hxnorm : ‖L ^ k‖ ≤ (ε / (2 * c ^ k)) * ‖((x + 1 : ℕ) : ℝ)‖ := by
    simpa [L] using hx
  have hxcast : (((x + 1 : ℕ) : ℝ)) ≤ 2 * (x : ℝ) := by
    have hx1' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    push_cast
    linarith
  rw [Real.norm_of_nonneg (pow_nonneg hLnonneg k), Real.norm_of_nonneg (by positivity)] at hxnorm
  rw [Real.norm_of_nonneg (pow_nonneg hRnonneg k), Real.norm_of_nonneg (by positivity)]
  calc
    (R : ℝ) ^ k ≤ c ^ k * L ^ k := hpow
    _ ≤ c ^ k * ((ε / (2 * c ^ k)) * (((x + 1 : ℕ) : ℝ))) := by gcongr
    _ ≤ c ^ k * ((ε / (2 * c ^ k)) * (2 * (x : ℝ))) := by gcongr
    _ = ε * (x : ℝ) := by field_simp [ne_of_gt hc]

/-- The logarithm of the integer binary-log factor is negligible compared
with the logarithm of the cutoff. -/
theorem sparseBinaryLog_log_ratio_tendsto_zero :
    Tendsto (fun x : ℕ =>
      Real.log ((Nat.log 2 (x + 1) + 1 : ℕ) : ℝ) /
        Real.log (x : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Ici_mem_atTop 2] with x hx
    have hxpos : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hR : (1 : ℝ) ≤ ((Nat.log 2 (x + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Nat.log 2 (x + 1) + 1)
    have hratio : 0 ≤
        Real.log ((Nat.log 2 (x + 1) + 1 : ℕ) : ℝ) /
          Real.log (x : ℝ) := div_nonneg (Real.log_nonneg hR)
            (Real.log_pos hxpos).le
    exact ha.trans_le hratio
  · intro a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    let k := n + 1
    have hk : 0 < k := by omega
    have hkreal : (0 : ℝ) < (k : ℝ) := by positivity
    have hkfrac : (1 : ℝ) / (k : ℝ) < a := by simpa [k] using hn
    have hb := (sparseBinaryLogPow_isLittleO k).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, Ici_mem_atTop 2] with x hpow hx
    let R := Nat.log 2 (x + 1) + 1
    have hR : (1 : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast (by simp [R] : 1 ≤ R)
    have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR
    have hxpos : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hxlog : 0 < Real.log (x : ℝ) := Real.log_pos hxpos
    have hpow' : (R : ℝ) ^ k ≤ (x : ℝ) := by
      rw [Real.norm_of_nonneg (pow_nonneg hRpos.le k),
        Real.norm_of_nonneg (by positivity)] at hpow
      simpa [R] using hpow
    have hlogs : (k : ℝ) * Real.log (R : ℝ) ≤ Real.log (x : ℝ) := by
      rw [← Real.log_pow]
      exact Real.strictMonoOn_log.monotoneOn (pow_pos hRpos k)
        (zero_lt_one.trans hxpos) hpow'
    have hsmall : Real.log (R : ℝ) / Real.log (x : ℝ) ≤ (1 : ℝ) / k := by
      rw [div_le_iff₀ hxlog]
      have hdiv : Real.log (R : ℝ) ≤ Real.log (x : ℝ) / (k : ℝ) :=
        (le_div_iff₀ hkreal).2 (by simpa [mul_comm] using hlogs)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hdiv
    exact hsmall.trans_lt hkfrac

/-- The logarithm of the coarse denominator is negligible compared with
`log x`. -/
theorem sparseCoarseDenominator_log_ratio_tendsto_zero (D : ℕ) (hD : 0 < D) :
    Tendsto (fun x : ℕ =>
      Real.log (sparseCoarseDenominator D x : ℝ) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
  let A : ℕ := 2048 * D
  have hA : 0 < A := by dsimp [A]; positivity
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun x : ℕ => Real.log (A : ℝ) / Real.log (x : ℝ))
      atTop (𝓝 0) := hlogx.const_div_atTop _
  have hR := sparseBinaryLog_log_ratio_tendsto_zero
  have hsum : Tendsto (fun x : ℕ =>
      Real.log (A : ℝ) / Real.log (x : ℝ) +
        4 * (Real.log ((Nat.log 2 (x + 1) + 1 : ℕ) : ℝ) /
          Real.log (x : ℝ))) atTop (𝓝 0) := by
    convert hc.add (hR.const_mul 4) using 1 <;> norm_num
  apply hsum.congr'
  filter_upwards [Ici_mem_atTop 2] with x hx
  let R : ℕ := Nat.log 2 (x + 1) + 1
  have hRpos : 0 < R := by simp [R]
  have hxlog : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  have hlogden : Real.log (sparseCoarseDenominator D x : ℝ) =
      Real.log (A : ℝ) + 4 * Real.log (R : ℝ) := by
    unfold sparseCoarseDenominator
    change Real.log (((A * R ^ 4 : ℕ) : ℝ)) = _
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [hlogden]
  dsimp only [R]
  field_simp [hxlog]

/-- The dimension quotient used in the all-cutoff construction tends to
infinity for every fixed positive coefficient. -/
theorem sparseAllCutoffQuotient_tendsto_atTop (D : ℕ) (hD : 0 < D) :
    Tendsto (sparseAllCutoffQuotient D) atTop atTop := by
  rw [tendsto_atTop]
  intro Q
  let C : ℕ := D * (Q + 1) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : (0 : ℝ) < (C : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hb := (sparseBinaryLogPow_isLittleO 4).bound hε
  filter_upwards [hb] with x hx
  let R := Nat.log 2 (x + 1) + 1
  have hR : 0 < R := by simp [R]
  have hxreal : (C : ℝ) * (R : ℝ) ^ 4 ≤ (x : ℝ) := by
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) 4),
      Real.norm_of_nonneg (by positivity)] at hx
    change (R : ℝ) ^ 4 ≤ (C : ℝ)⁻¹ * (x : ℝ) at hx
    calc
      (C : ℝ) * (R : ℝ) ^ 4 ≤
          (C : ℝ) * ((C : ℝ)⁻¹ * (x : ℝ)) := by gcongr
      _ = (x : ℝ) := by field_simp
  have hxnat : C * R ^ 4 ≤ x := by exact_mod_cast hxreal
  have hsmall : D * (Q * R ^ 2) ^ 2 ≤ x := by
    calc
      D * (Q * R ^ 2) ^ 2 = D * Q ^ 2 * R ^ 4 := by ring
      _ ≤ D * (Q + 1) ^ 2 * R ^ 4 := by gcongr <;> omega
      _ = C * R ^ 4 := by simp [C]
      _ ≤ x := hxnat
  have hsq : (Q * R ^ 2) ^ 2 ≤ x / D := by
    rw [Nat.le_div_iff_mul_le hD]
    simpa [mul_comm] using hsmall
  have hsqrt : Q * R ^ 2 ≤ Nat.sqrt (x / D) := Nat.le_sqrt'.2 hsq
  unfold sparseAllCutoffQuotient
  change Q ≤ Nat.sqrt (x / D) / R ^ 2
  rw [Nat.le_div_iff_mul_le (pow_pos hR 2)]
  exact hsqrt

/-- The elementary exponent `x/(2048 D log₂(x+1)^4)` tends to infinity. -/
theorem sparseCoarseExponent_tendsto_atTop (D : ℕ) (hD : 0 < D) :
    Tendsto (fun x => x / sparseCoarseDenominator D x) atTop atTop := by
  rw [tendsto_atTop]
  intro Q
  let C : ℕ := (Q + 1) * 2048 * D
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : (0 : ℝ) < (C : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hb := (sparseBinaryLogPow_isLittleO 4).bound hε
  filter_upwards [hb] with x hx
  let R := Nat.log 2 (x + 1) + 1
  have hxreal : (C : ℝ) * (R : ℝ) ^ 4 ≤ (x : ℝ) := by
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) 4),
      Real.norm_of_nonneg (by positivity)] at hx
    change (R : ℝ) ^ 4 ≤ (C : ℝ)⁻¹ * (x : ℝ) at hx
    calc
      (C : ℝ) * (R : ℝ) ^ 4 ≤
          (C : ℝ) * ((C : ℝ)⁻¹ * (x : ℝ)) := by gcongr
      _ = (x : ℝ) := by field_simp
  have hxnat : C * R ^ 4 ≤ x := by exact_mod_cast hxreal
  have hmul : Q * sparseCoarseDenominator D x ≤ x := by
    unfold sparseCoarseDenominator
    change Q * (2048 * D * R ^ 4) ≤ x
    calc
      Q * (2048 * D * R ^ 4) ≤ (Q + 1) * (2048 * D * R ^ 4) := by
        gcongr <;> omega
      _ = C * R ^ 4 := by simp [C]; ring
      _ ≤ x := hxnat
  rw [Nat.le_div_iff_mul_le]
  · exact hmul
  · unfold sparseCoarseDenominator
    positivity

/-- The logarithm of the coarse exponent is asymptotic to `log x`. -/
theorem sparseCoarseExponent_log_ratio_tendsto_one (D : ℕ) (hD : 0 < D) :
    Tendsto (fun x : ℕ =>
      Real.log (x / sparseCoarseDenominator D x : ℕ) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
  let E : ℕ → ℕ := fun x => x / sparseCoarseDenominator D x
  let N : ℕ → ℕ := fun x => sparseCoarseDenominator D x
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun x : ℕ => Real.log 2 / Real.log (x : ℝ))
      atTop (𝓝 0) := hlogx.const_div_atTop _
  have hN := sparseCoarseDenominator_log_ratio_tendsto_zero D hD
  have herror : Tendsto (fun x : ℕ =>
      (Real.log 2 + Real.log (N x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
    convert hconst.add hN using 1 <;> simp [N, add_div]
  have hlower : Tendsto (fun x : ℕ =>
      1 - (Real.log 2 + Real.log (N x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
    convert tendsto_const_nhds.sub herror using 1 <;> norm_num
  apply hlower.squeeze' tendsto_const_nhds
  · have hEtop := sparseCoarseExponent_tendsto_atTop D hD
    filter_upwards [hEtop.eventually_ge_atTop 1, Ici_mem_atTop 2] with x hE hx
    have hNpos : 0 < N x := by
      dsimp [N]
      unfold sparseCoarseDenominator
      positivity
    have hxpos : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hxlog : 0 < Real.log (x : ℝ) := Real.log_pos hxpos
    have hE' : 1 ≤ E x := by simpa [E] using hE
    have hEpos : (0 : ℝ) < (E x : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hE')
    have hNxpos : (0 : ℝ) < (N x : ℝ) := by exact_mod_cast hNpos
    have hxlt : x < 2 * E x * N x := by
      have hmod := Nat.mod_lt x hNpos
      have heq := Nat.div_add_mod x (N x)
      change N x * E x + x % N x = x at heq
      have hfirst : x < N x * (E x + 1) := by
        calc
          x = N x * E x + x % N x := heq.symm
          _ < N x * E x + N x := Nat.add_lt_add_left hmod _
          _ = N x * (E x + 1) := by ring
      calc
        x < N x * (E x + 1) := hfirst
        _ ≤ N x * (2 * E x) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * E x * N x := by ring
    have hlogmul : Real.log (x : ℝ) ≤
        Real.log 2 + Real.log (E x : ℝ) + Real.log (N x : ℝ) := by
      have hrightpos : (0 : ℝ) < 2 * (E x : ℝ) * (N x : ℝ) :=
        mul_pos (mul_pos (by norm_num) hEpos) hNxpos
      have hcast : (x : ℝ) ≤ 2 * (E x : ℝ) * (N x : ℝ) := by
        exact_mod_cast (Nat.le_of_lt hxlt)
      have hmono := Real.strictMonoOn_log.monotoneOn
        (zero_lt_one.trans hxpos) hrightpos hcast
      rw [Real.log_mul (mul_ne_zero (by norm_num) hEpos.ne') hNxpos.ne',
        Real.log_mul (by norm_num) hEpos.ne'] at hmono
      linarith
    change 1 - (Real.log 2 + Real.log (N x : ℝ)) / Real.log (x : ℝ) ≤
      Real.log (E x : ℝ) / Real.log (x : ℝ)
    calc
      1 - (Real.log 2 + Real.log (N x : ℝ)) / Real.log (x : ℝ) =
          (Real.log (x : ℝ) - (Real.log 2 + Real.log (N x : ℝ))) /
            Real.log (x : ℝ) := by field_simp
      _ ≤ Real.log (E x : ℝ) / Real.log (x : ℝ) :=
        (div_le_div_iff_of_pos_right hxlog).2 (by linarith)
  · have hEtop := sparseCoarseExponent_tendsto_atTop D hD
    filter_upwards [hEtop.eventually_ge_atTop 1, Ici_mem_atTop 2] with x hE hx
    have hxpos : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hxlog : 0 < Real.log (x : ℝ) := Real.log_pos hxpos
    have hEx : E x ≤ x := Nat.div_le_self _ _
    have hEpos : (0 : ℝ) < (E x : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hE)
    have hlogle : Real.log (E x : ℝ) ≤ Real.log (x : ℝ) :=
      Real.strictMonoOn_log.monotoneOn hEpos
        (zero_lt_one.trans hxpos) (by exact_mod_cast hEx)
    change Real.log (E x : ℝ) / Real.log (x : ℝ) ≤ 1
    exact (div_le_iff₀ hxlog).2 (by simpa using hlogle)

/-- The iterated logarithm of the explicit power-of-two coarse lower function
has ratio one to `log x`. -/
theorem sparsePowerLower_loglog_ratio_tendsto_one (D : ℕ) (hD : 0 < D) :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log ((2 ^ (x / sparseCoarseDenominator D x) : ℕ) : ℝ)) /
        Real.log (x : ℝ)) atTop (𝓝 1) := by
  let E : ℕ → ℕ := fun x => x / sparseCoarseDenominator D x
  have hEratio := sparseCoarseExponent_log_ratio_tendsto_one D hD
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun x : ℕ =>
      Real.log (Real.log 2) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    hlogx.const_div_atTop _
  have hsum : Tendsto (fun x : ℕ =>
      Real.log (E x : ℝ) / Real.log (x : ℝ) +
        Real.log (Real.log 2) / Real.log (x : ℝ)) atTop (𝓝 1) := by
    convert hEratio.add hc using 1 <;> norm_num [E]
  apply hsum.congr'
  have hEtop := sparseCoarseExponent_tendsto_atTop D hD
  filter_upwards [hEtop.eventually_ge_atTop 1, Ici_mem_atTop 2] with x hE hx
  have hE' : 0 < E x := by
    change 0 < x / sparseCoarseDenominator D x
    omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  have hinner : Real.log ((2 ^ E x : ℕ) : ℝ) =
      (E x : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow 2 (E x)
  have houter : Real.log (Real.log ((2 ^ E x : ℕ) : ℝ)) =
      Real.log (E x : ℝ) + Real.log (Real.log 2) := by
    rw [hinner, Real.log_mul (by exact_mod_cast hE'.ne') hlog2.ne']
  rw [houter]
  dsimp only [E]
  field_simp [hxlog]

/-- Shifting a natural argument by a fixed real constant does not change its
logarithm at first order. -/
theorem log_add_nat_ratio_tendsto_one (c : ℝ) :
    Tendsto (fun x : ℕ => Real.log ((x : ℝ) + c) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun x : ℕ =>
      Real.log ((x : ℝ) + c) - Real.log (x : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log c).comp tendsto_natCast_atTop_atTop
  have hzero := hdiff.div_atTop hlogx
  have hone : Tendsto (fun x : ℕ =>
      1 + (Real.log ((x : ℝ) + c) - Real.log (x : ℝ)) /
        Real.log (x : ℝ)) atTop (𝓝 1) := by
    convert tendsto_const_nhds.add hzero using 1 <;> norm_num
  apply hone.congr'
  filter_upwards [Ici_mem_atTop 2] with x hx
  have hxlog : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  field_simp [hxlog]
  ring

/-- One further logarithm of a shifted natural logarithm is negligible
compared with `log x`. -/
theorem log_log_add_nat_ratio_tendsto_zero (c : ℝ) :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log ((x : ℝ) + c)) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + c)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto hg).tendsto_div_nhds_zero
  have hratio := log_add_nat_ratio_tendsto_one c
  have hprod := hsmall.mul hratio
  have hprod' : Tendsto (fun x : ℕ =>
      Real.log (Real.log ((x : ℝ) + c)) / Real.log (x : ℝ))
      atTop (𝓝 (0 * 1)) := by
    apply hprod.congr'
    filter_upwards [hg.eventually_gt_atTop 0, Ici_mem_atTop 2] with x hgpos hx
    have hxlog : Real.log (x : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hx)).ne'
    simp only [Function.comp_apply, id_eq]
    field_simp [hgpos.ne', hxlog]
  simpa using hprod'

/-- The iterated logarithm of the elementary encoding upper function also has
ratio one to `log x`. -/
theorem elementaryUpper_loglog_ratio_tendsto_one :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log (((x + 2) ^ (x + 1) : ℕ) : ℝ)) /
        Real.log (x : ℝ)) atTop (𝓝 1) := by
  have hfirst := log_add_nat_ratio_tendsto_one 1
  have hsecond := log_log_add_nat_ratio_tendsto_zero 2
  have hsum : Tendsto (fun x : ℕ =>
      Real.log ((x : ℝ) + 1) / Real.log (x : ℝ) +
        Real.log (Real.log ((x : ℝ) + 2)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
    convert hfirst.add hsecond using 1 <;> norm_num
  apply hsum.congr'
  filter_upwards [Ici_mem_atTop 2] with x hx
  have hbase : (0 : ℝ) < (x : ℝ) + 2 := by positivity
  have hexp : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hlogbase : 0 < Real.log ((x : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < x + 2))
  have hxlog : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  have hinner : Real.log ((((x + 2) ^ (x + 1) : ℕ) : ℝ)) =
      ((x : ℝ) + 1) * Real.log ((x : ℝ) + 2) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have houter : Real.log (Real.log ((((x + 2) ^ (x + 1) : ℕ) : ℝ))) =
      Real.log ((x : ℝ) + 1) + Real.log (Real.log ((x : ℝ) + 2)) := by
    rw [hinner, Real.log_mul hexp.ne' hlogbase.ne']
  rw [houter]
  field_simp [hxlog]

/-- The asymptotic estimate obtained from any fixed coefficient large enough
for the sparse construction.  The conclusion is independent of that auxiliary
coefficient. -/
theorem erdos1188_loglog_ratio_tendsto_one_of_coefficient (D : ℕ)
    (hDlarge : sparseSeedProduct * (256 ^ 3 * 2048 * 2049) ≤ D) :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
  let E : ℕ → ℕ := fun x => x / sparseCoarseDenominator D x
  let P : ℕ → ℕ := fun x => 2 ^ E x
  let U : ℕ → ℕ := fun x => (x + 2) ^ (x + 1)
  have hD : 0 < D := by
    have hc : 0 < sparseSeedProduct * (256 ^ 3 * 2048 * 2049) :=
      Nat.mul_pos sparseSeedProduct_pos (by norm_num)
    omega
  have hlower := sparsePowerLower_loglog_ratio_tendsto_one D hD
  have hupper := elementaryUpper_loglog_ratio_tendsto_one
  apply hlower.squeeze' hupper
  · have hqtop := sparseAllCutoffQuotient_tendsto_atTop D hD
    have hEtop := sparseCoarseExponent_tendsto_atTop D hD
    filter_upwards [hqtop.eventually_ge_atTop (2 * (sparseSeed + 1)),
      hEtop.eventually_ge_atTop 1, Ici_mem_atTop 2] with x hq hE hx
    have hconstruct : P x ≤ coveringCount x := by
      dsimp [P, E]
      exact explicit_sparse_coarse_lower D x hDlarge hq
    have hPone : 1 < P x := by
      dsimp [P]
      have hE' : 1 ≤ E x := by simpa [E] using hE
      exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.ne_of_gt hE')
    have hPpos : (0 : ℝ) < (P x : ℝ) := by positivity
    have hCpos : (0 : ℝ) < (coveringCount x : ℝ) := by
      exact lt_of_lt_of_le hPpos (by exact_mod_cast hconstruct)
    have hlogPpos : 0 < Real.log (P x : ℝ) :=
      Real.log_pos (by exact_mod_cast hPone)
    have hlogCpos : 0 < Real.log (coveringCount x : ℝ) := by
      have hlogle : Real.log (P x : ℝ) ≤ Real.log (coveringCount x : ℝ) :=
        Real.log_le_log hPpos (by exact_mod_cast hconstruct)
      exact lt_of_lt_of_le hlogPpos hlogle
    have hlogle : Real.log (P x : ℝ) ≤ Real.log (coveringCount x : ℝ) :=
      Real.log_le_log hPpos (by exact_mod_cast hconstruct)
    have hloglogle := Real.strictMonoOn_log.monotoneOn hlogPpos hlogCpos hlogle
    have hxlog : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast hx)
    change Real.log (Real.log (P x : ℝ)) / Real.log (x : ℝ) ≤
      Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ)
    exact (div_le_div_iff_of_pos_right hxlog).2 hloglogle
  · have hqtop := sparseAllCutoffQuotient_tendsto_atTop D hD
    have hEtop := sparseCoarseExponent_tendsto_atTop D hD
    filter_upwards [hqtop.eventually_ge_atTop (2 * (sparseSeed + 1)),
      hEtop.eventually_ge_atTop 1, Ici_mem_atTop 2] with x hq hE hx
    have hconstruct : P x ≤ coveringCount x := by
      dsimp [P, E]
      exact explicit_sparse_coarse_lower D x hDlarge hq
    have hupperCount : coveringCount x ≤ U x := by
      dsimp [U]
      exact coveringCount_le_elementary x
    have hPone : 1 < P x := by
      dsimp [P]
      have hE' : 1 ≤ E x := by simpa [E] using hE
      exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.ne_of_gt hE')
    have hCpos : (0 : ℝ) < (coveringCount x : ℝ) := by
      have hPpos : (0 : ℝ) < (P x : ℝ) := by positivity
      exact lt_of_lt_of_le hPpos (by exact_mod_cast hconstruct)
    have hUposNat : 0 < U x := by
      dsimp [U]
      exact pow_pos (by omega) _
    have hUpos : (0 : ℝ) < (U x : ℝ) := by exact_mod_cast hUposNat
    have hPoneR : (1 : ℝ) < (P x : ℝ) := by exact_mod_cast hPone
    have hconstructR : (P x : ℝ) ≤ (coveringCount x : ℝ) := by
      exact_mod_cast hconstruct
    have hCone : (1 : ℝ) < (coveringCount x : ℝ) :=
      hPoneR.trans_le hconstructR
    have hlogCpos : 0 < Real.log (coveringCount x : ℝ) := Real.log_pos hCone
    have hlogle : Real.log (coveringCount x : ℝ) ≤ Real.log (U x : ℝ) :=
      Real.log_le_log hCpos (by exact_mod_cast hupperCount)
    have hlogUpos : 0 < Real.log (U x : ℝ) := lt_of_lt_of_le hlogCpos hlogle
    have hloglogle := Real.strictMonoOn_log.monotoneOn hlogCpos hlogUpos hlogle
    have hxlog : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast hx)
    change Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ) ≤
      Real.log (Real.log (U x : ℝ)) / Real.log (x : ℝ)
    exact (div_le_div_iff_of_pos_right hxlog).2 hloglogle

/-- **Asymptotic estimate for Erdős Problem 1188.**  The double logarithm of
the number of minimal distinct covering systems has the same first-order
growth as the logarithm of the modulus cutoff:
`log(log F(x)) / log x → 1`. -/
theorem erdos1188_loglog_ratio_tendsto_one :
    Tendsto (fun x : ℕ =>
      Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) :=
  erdos1188_loglog_ratio_tendsto_one_of_coefficient
    (sparseSeedProduct * (256 ^ 3 * 2048 * 2049)) le_rfl

end Research

/-- Erdős Problem 1188: `log (log F(x)) / log x → 1`, where `F(x)` is the number of minimal distinct
covering systems with all moduli in `[1, x]`. -/
theorem erdos_1188 :
    Filter.Tendsto (fun x : ℕ =>
      Real.log (Real.log (Research.coveringCount x : ℝ)) / Real.log (x : ℝ))
      Filter.atTop (nhds 1) :=
  Research.erdos1188_loglog_ratio_tendsto_one

#print axioms erdos_1188
-- 'Erdos1188.erdos_1188' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1188
