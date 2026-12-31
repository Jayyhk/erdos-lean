import Mathlib

namespace Erdos769

/-
# Erdős Problem 769

Let $c(n)$ be minimal such that if $k\geq c(n)$ then the $n$-dimensional unit cube can be decomposed
into $k$ homothetic $n$-dimensional cubes. Give good bounds for $c(n)$ - in particular, is it true
that $c(n) \gg n^n$?

The answer to the question is **no**. `erdos_769` shows that no constant $C>0$ has $c(n)\geq Cn^n$
for all large $n$; it does not give good bounds for $c(n)$ in general.

Formalised by Will Blair in `williamjblair/lean-proofs`
(`starfleet/erdos-769/Research/Solution.lean`); the 12 modules forming its import closure are
flattened here in dependency order, with the `module` and `public` keywords removed and with the
final theorem named `erdos_769` (upstream `erdos769_lower_bound_false`). Upstream uses Lean 4.31.0;
the proof is compiled here with Lean 4.36.0. No mathematical content is changed.

Declarations that `erdos_769` does not depend on have been removed.
-/
/-! ### Upstream module `Research/NumericalSemigroup.lean` -/

/-!
# An explicit numerical-semigroup conductor extension

This is the elementary induction step behind Brauer's gcd-chain conductor
bound.  It is stated for an arbitrary additive submonoid of `ℕ` so it can be
reused independently of the cubical geometry.
-/

/-- If an additive submonoid contains `a` and has a representative at most
`R` for every residue modulo `a`, it contains every integer at least `R`. -/
theorem _root_.AddSubmonoid.all_ge_of_bounded_complete_residues
    (S : AddSubmonoid ℕ) {a R : ℕ} (ha0 : 0 < a) (ha : a ∈ S)
    (hres : ∀ r < a, ∃ w, w ≤ R ∧ w ∈ S ∧ w % a = r) :
    ∀ N, R ≤ N → N ∈ S := by
  intro N hRN
  obtain ⟨w, hwR, hwS, hwmod⟩ := hres (N % a) (Nat.mod_lt N ha0)
  have hwN : w ≤ N := le_trans hwR hRN
  have hwmodeq : w ≡ N % a [MOD a] := by
    change w % a = (N % a) % a
    rw [Nat.mod_eq_of_lt (Nat.mod_lt N ha0)]
    exact hwmod
  have hmodeq : w ≡ N [MOD a] := hwmodeq.trans (Nat.mod_modEq N a)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add hwN).1 hmodeq
  rw [hq]
  exact S.add_mem hwS (by simpa [mul_comm] using S.nsmul_mem ha q)

/-! ### Upstream module `Research/Erdos769.lean` -/

/-!
# Erdős Problem 769: a faithful formal specification

A homothetic copy of the standard cube has a positive common side length and
is translated without rotation.  We represent all cubes by half-open boxes.
For a finite family with positive side lengths, unique coverage of `[0,1)^n`
is equivalent to the usual decomposition of the closed unit cube into closed
homothetic cubes with pairwise disjoint interiors.  The half-open convention
assigns shared boundary points to one tile and avoids a separate
"disjoint interiors" predicate.
-/

/-- An axis-parallel homothetic copy of the standard `n`-cube. -/
structure Cube (n : ℕ) where
  lower : Fin n → ℝ
  side : ℝ

/-- Membership in the half-open cube `∏ j, [lower j, lower j + side)`. -/
def Cube.Mem {n : ℕ} (Q : Cube n) (x : Fin n → ℝ) : Prop :=
  ∀ j, Q.lower j ≤ x j ∧ x j < Q.lower j + Q.side

/-- Membership in the half-open unit cube `[0,1)^n`. -/
def InUnit {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j < 1

/-- A cube is nondegenerate and contained in the closed unit cube. -/
def Cube.InsideUnit {n : ℕ} (Q : Cube n) : Prop :=
  0 < Q.side ∧ ∀ j, 0 ≤ Q.lower j ∧ Q.lower j + Q.side ≤ 1

/-- `tiles` is an exact decomposition of the unit `n`-cube: every tile is a
positive homothet inside the unit cube, and every point of `[0,1)^n` belongs
to exactly one half-open tile. -/
def IsTiling {n k : ℕ} (tiles : Fin k → Cube n) : Prop :=
  (∀ i, (tiles i).InsideUnit) ∧
    ∀ x, InUnit x → ∃! i, (tiles i).Mem x

/-- Exactly `k` homothetic `n`-cubes can tile the unit `n`-cube. -/
def Admissible (n k : ℕ) : Prop :=
  ∃ tiles : Fin k → Cube n, IsTiling tiles

/-- `c` is the minimal eventual-admissibility threshold in dimension `n`.
The second conjunct expresses minimality: when `c > 0`, `c-1` itself is not
admissible. -/
def IsCutoff (n c : ℕ) : Prop :=
  (∀ k, c ≤ k → Admissible n k) ∧ (c = 0 ∨ ¬Admissible n (c - 1))

/-- The highlighted question in Erdős Problem 769, in integer-rational form.
It says that there is an absolute positive constant `A/B` such that every
minimal cutoff satisfies `c(n) ≥ (A/B) n^n` for all sufficiently large `n`.
Using positive natural `A,B` is equivalent to the usual real-valued `≫`
notation. -/
def Erdos769LowerBound : Prop :=
  ∃ A B N : ℕ,
    0 < A ∧ 0 < B ∧
      ∀ n c : ℕ, N ≤ n → IsCutoff n c → A * n ^ n ≤ B * c

/-! ### Upstream module `Research/Grid.lean` -/

/-!
# Regular cubical grids

A direct construction, in the canonical half-open model, of the regular
`m^n`-tile grid of the unit `n`-cube.
-/

/-- Reindex a tiling carried by any finite type into the canonical `Fin k`
indexing used by `Admissible`. -/
theorem admissible_of_fintype_tiling {n k : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = k) (tiles : ι → Cube n)
    (hinside : ∀ i, (tiles i).InsideUnit)
    (hcover : ∀ x, InUnit x → ∃! i, (tiles i).Mem x) :
    Admissible n k := by
  classical
  let e : ι ≃ Fin k := (Fintype.equivFin ι).trans (finCongr hcard)
  refine ⟨fun i => tiles (e.symm i), ?_⟩
  constructor
  · intro i
    exact hinside (e.symm i)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := hcover x hx
    refine ⟨e i, ?_, ?_⟩
    · simpa [e] using hi
    · intro j hj
      have heq : e.symm j = i := hui (e.symm j) (by simpa [e] using hj)
      apply e.symm.injective
      simpa using heq

/-- The cube in position `q` of the regular base-`m` grid. -/
noncomputable def regularGridCube {n m : ℕ} (q : Fin n → Fin m) : Cube n where
  lower j := (q j : ℝ) / m
  side := 1 / (m : ℝ)

/-- Every positive-base regular grid is an exact canonical tiling. -/
theorem regularGrid_admissible (n m : ℕ) (hm : 0 < m) :
    Admissible n (m ^ n) := by
  classical
  let tiles : (Fin n → Fin m) → Cube n := regularGridCube
  apply admissible_of_fintype_tiling (ι := Fin n → Fin m)
      (k := m ^ n) (by simp) tiles
  · intro q
    constructor
    · dsimp [tiles, regularGridCube]
      positivity
    · intro j
      dsimp [tiles, regularGridCube]
      constructor
      · positivity
      · have hq : (q j : ℕ) + 1 ≤ m := q j |>.isLt
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        rw [← add_div]
        rw [div_le_one hmR]
        exact_mod_cast hq
  · intro x hx
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let q : Fin n → Fin m := fun j =>
      ⟨⌊(m : ℝ) * x j⌋₊, (Nat.floor_lt (mul_nonneg hmR.le (hx j).1)).2 <| by
        nlinarith [(hx j).2]⟩
    have hqmem : (tiles q).Mem x := by
      intro j
      have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
      have hf := (Nat.floor_eq_iff hmx0).1 rfl
      dsimp [tiles, regularGridCube]
      constructor <;> (field_simp; nlinarith [hf.1, hf.2])
    refine ⟨q, hqmem, ?_⟩
    intro r hr
    funext j
    apply Fin.ext
    change (r j : ℕ) = ⌊(m : ℝ) * x j⌋₊
    symm
    have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
    apply (Nat.floor_eq_iff hmx0).2
    have hrj := hr j
    dsimp [tiles, regularGridCube] at hrj
    constructor <;> (field_simp at hrj ⊢; nlinarith [hrj.1, hrj.2])

/-! ### Upstream module `Research/Substitution.lean` -/

/-!
# Substitution of one cubical tiling into a tile

This formalizes the basic count operation used by all numerical-semigroup
upper bounds: replacing one tile in a `k`-tiling by a scaled `m`-tiling gives
a `k + m - 1` tiling.
-/

/-- Affinely scale a unit-cube tile into an outer cube. -/
noncomputable def Cube.embed {n : ℕ} (outer inner : Cube n) : Cube n where
  lower j := outer.lower j + outer.side * inner.lower j
  side := outer.side * inner.side

/-- Coordinates of a point after normalizing an outer cube to the unit cube. -/
noncomputable def Cube.normalize {n : ℕ} (outer : Cube n) (x : Fin n → ℝ) :
    Fin n → ℝ := fun j => (x j - outer.lower j) / outer.side

lemma Cube.embed_mem_iff_normalize_mem {n : ℕ} {outer inner : Cube n}
    (hs : 0 < outer.side) (x : Fin n → ℝ) :
    (outer.embed inner).Mem x ↔ inner.Mem (outer.normalize x) := by
  constructor
  · intro h j
    have hj := h j
    dsimp [Cube.embed, Cube.normalize] at hj ⊢
    constructor
    · rw [le_div_iff₀ hs]
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs]
      nlinarith [hj.2]
  · intro h j
    have hj := h j
    dsimp [Cube.embed, Cube.normalize] at hj ⊢
    constructor
    · rw [le_div_iff₀ hs] at hj
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs] at hj
      nlinarith [hj.2]

lemma Cube.normalize_inUnit {n : ℕ} {outer : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hx : outer.Mem x) :
    InUnit (outer.normalize x) := by
  intro j
  have hs := ho.1
  have hj := hx j
  dsimp [Cube.normalize]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hj.1) hs.le
  · rw [div_lt_one hs]
    nlinarith [hj.2]

lemma Cube.embed_inside {n : ℕ} {outer inner : Cube n}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit) :
    (outer.embed inner).InsideUnit := by
  constructor
  · dsimp [Cube.embed]
    exact mul_pos ho.1 hi.1
  · intro j
    have hos := ho.1
    have his := hi.1
    have hoj := ho.2 j
    have hij := hi.2 j
    dsimp [Cube.embed]
    constructor
    · nlinarith [mul_nonneg hos.le hij.1]
    · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
        nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
      nlinarith [hoj.2]

lemma Cube.embed_mem_outer {n : ℕ} {outer inner : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit)
    (hx : (outer.embed inner).Mem x) : outer.Mem x := by
  intro j
  have hos := ho.1
  have hij := hi.2 j
  have hxj := hx j
  dsimp [Cube.embed] at hxj
  constructor
  · nlinarith [mul_nonneg hos.le hij.1]
  · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
      nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
    nlinarith [hxj.2]

/-- Replacing a selected tile of a `k`-tiling by a scaled copy of an
`m`-tiling gives a `k+m-1` tiling. -/
theorem admissible_substitute {n k m : ℕ}
    (hk : Admissible n k) (hm : Admissible n m) (i0 : Fin k) :
    Admissible n (k + m - 1) := by
  classical
  obtain ⟨outer, houter⟩ := hk
  obtain ⟨inner, hinner⟩ := hm
  let ι := {i : Fin k // i ≠ i0} ⊕ Fin m
  let newTiles : ι → Cube n
    | Sum.inl i => outer i.1
    | Sum.inr b => (outer i0).embed (inner b)
  have hkpos : 0 < k := Nat.zero_lt_of_lt i0.isLt
  apply admissible_of_fintype_tiling (ι := ι) (k := k + m - 1)
      (by dsimp [ι]; simp; omega) newTiles
  · intro z
    cases z with
    | inl i =>
        exact houter.1 i.1
    | inr b =>
        exact Cube.embed_inside (houter.1 i0) (hinner.1 b)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := houter.2 x hx
    by_cases hio : i = i0
    · subst i
      let y := (outer i0).normalize x
      have hy : InUnit y := Cube.normalize_inUnit (houter.1 i0) hi
      obtain ⟨b, hb, hub⟩ := hinner.2 y hy
      refine ⟨Sum.inr b, ?_, ?_⟩
      · exact (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).2 hb
      · intro z hz
        cases z with
        | inl a =>
            have haold : (outer a.1).Mem x := hz
            have hae : a.1 = i0 := hui a.1 haold
            exact (a.2 hae).elim
        | inr b' =>
            have hb' : (inner b').Mem y :=
              (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).1 hz
            have hbe : b' = b := hub b' hb'
            simp [hbe]
    · let a : {i : Fin k // i ≠ i0} := ⟨i, hio⟩
      refine ⟨Sum.inl a, hi, ?_⟩
      intro z hz
      cases z with
      | inl a' =>
          have haold : (outer a'.1).Mem x := hz
          have hae : a'.1 = i := hui a'.1 haold
          have hasub : a' = a := Subtype.ext hae
          simp [hasub]
      | inr b =>
          have hbold : (outer i0).Mem x :=
            Cube.embed_mem_outer (houter.1 i0) (hinner.1 b) hz
          have hbe : i0 = i := hui i0 hbold
          exact (hio hbe.symm).elim

/-! ### Upstream module `Research/CutoffBridge.lean` -/

/-!
# Cutoff bridge for a negative answer to Erdős 769

These lemmas isolate the order-theoretic part of the proposed disproof.  An
explicit eventual-admissibility threshold automatically bounds the minimal
cutoff.  Thresholds which are arbitrarily smaller than `n^n` contradict the
canonical big-Omega proposition.
-/

/-- Any explicit eventual-admissibility threshold bounds an actual minimal
cutoff.  This uses only well-ordering of `ℕ`; no pre-existing cutoff theorem is
needed. -/
theorem exists_cutoff_le_of_eventually_admissible {n U : ℕ}
    (hU : ∀ k, U ≤ k → Admissible n k) :
    ∃ c, IsCutoff n c ∧ c ≤ U := by
  classical
  let P : ℕ → Prop := fun c => ∀ k, c ≤ k → Admissible n k
  have hex : ∃ c, P c := ⟨U, hU⟩
  let c := Nat.find hex
  have hcP : P c := Nat.find_spec hex
  have hcU : c ≤ U := Nat.find_min' hex hU
  refine ⟨c, ?_, hcU⟩
  constructor
  · exact hcP
  · by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      intro hadm
      have hprev : P (c - 1) := by
        intro k hk
        by_cases hck : c ≤ k
        · exact hcP k hck
        · have hkeq : k = c - 1 := by omega
          simpa [hkeq] using hadm
      have hlt : c - 1 < c := by omega
      exact (Nat.find_min hex hlt) hprev

/-- If, for every proposed rational lower-bound constant and starting point,
there is a dimension with a smaller explicit eventual-admissibility threshold,
then the canonical `c(n) ≫ n^n` proposition is false. -/
theorem erdos769LowerBound_false_of_thresholds
    (U : ℕ → ℕ)
    (hU : ∀ A B N : ℕ, 0 < A → 0 < B →
      ∃ n, N ≤ n ∧ B * U n < A * n ^ n ∧
        ∀ k, U n ≤ k → Admissible n k) :
    ¬ Erdos769LowerBound := by
  rintro ⟨A, B, N, hA, hB, hlower⟩
  obtain ⟨n, hnN, hsmall, hadm⟩ := hU A B N hA hB
  obtain ⟨c, hcut, hcU⟩ :=
    exists_cutoff_le_of_eventually_admissible hadm
  have hl := hlower n c hnN hcut
  have hBc : B * c ≤ B * U n := Nat.mul_le_mul_left B hcU
  omega

/-! ### Upstream module `Research/RegularSemigroup.lean` -/

/-!
# Regular-grid increments as a numerical semigroup

This is the exact geometric-to-arithmetic bridge used in the proposed BCZ
upper bound.  Every element of the additive semigroup generated by increments
`m^n-1` is realizable as a tile-count increment.
-/

/-- The set of all positive-base regular-grid substitution increments in
dimension `n`. -/
def regularIncrements (n : ℕ) : Set ℕ :=
  {x | ∃ m : ℕ, 0 < m ∧ x = m ^ n - 1}

/-- Every nonnegative sum of regular-grid increments is geometrically
realizable, starting from the one-tile tiling. -/
theorem admissible_one_add_of_mem_regularIncrementClosure {n x : ℕ}
    (hx : x ∈ AddSubmonoid.closure (regularIncrements n)) :
    Admissible n (1 + x) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have hg := regularGrid_admissible n m hm
      have hp : 0 < m ^ n := pow_pos hm n
      convert hg using 1 <;> omega
  | zero =>
      simpa using regularGrid_admissible n 1 (by omega)
  | add x y hx hy ihx ihy =>
      let i0 : Fin (1 + x) := ⟨0, by omega⟩
      have hs := admissible_substitute ihx ihy i0
      convert hs using 1 <;> omega

/-! ### Upstream module `Research/OddGcdTruncation.lean` -/

/-!
# The collective regular-grid gcd is one in large odd dimensions

This develops an elementary interval-of-roots argument, independent of the
BCZ estimate for the first two generators.
-/

/-- Package any coprime natural root modulo `p` as a unit in the power
kernel. -/
noncomputable def natRootToPowerKernel {n p t : ℕ}
    (hcop : t.Coprime p) (hroot : (t : ZMod p) ^ n = 1) :
    (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime t hcop
  refine ⟨u, (MonoidHom.mem_ker).2 ?_⟩
  rw [powMonoidHom_apply]
  apply Units.ext
  simpa [u, ZMod.coe_unitOfCoprime] using hroot

@[simp] lemma coe_natRootToPowerKernel {n p t : ℕ}
    (hcop : t.Coprime p) (hroot : (t : ZMod p) ^ n = 1) :
    (((natRootToPowerKernel hcop hroot :
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker) : (ZMod p)ˣ) : ZMod p) =
      (t : ZMod p) := by
  simp [natRootToPowerKernel, ZMod.coe_unitOfCoprime]

/-! ### Upstream module `Research/DenseGcdTruncation.lean` -/

/-!
# A 49/100 truncation with collective gcd one

This strengthens the endpoint used in F-015 just enough to make the elementary
Brauer upper bound exponentially smaller than `n^n`.
-/

/-- `ceil(49n/100)`, written with natural arithmetic. -/
def denseBase (n : ℕ) : ℕ := (49 * n + 99) / 100

inductive DenseRootIndex (M : ℕ)
  | one : Fin M → DenseRootIndex M
  | two : Fin (M - M / 2) → DenseRootIndex M
  | three : Fin (M - (2 * M) / 3) → DenseRootIndex M
  | four : Fin (M - (3 * M) / 4) → DenseRootIndex M
  deriving Fintype, DecidableEq

def DenseRootIndex.val {M : ℕ} : DenseRootIndex M → ℕ
  | .one i => i + 1
  | .two i => 2 * (M / 2 + 1 + i)
  | .three i => 3 * ((2 * M) / 3 + 1 + i)
  | .four i => 4 * ((3 * M) / 4 + 1 + i)

lemma DenseRootIndex.val_injective {M : ℕ} :
    Function.Injective (@DenseRootIndex.val M) := by
  intro x y h
  cases x <;> cases y <;>
    simp [DenseRootIndex.val] at h ⊢ <;> omega

def DenseRootIndex.equivSum (M : ℕ) :
    DenseRootIndex M ≃
      Fin M ⊕ Fin (M - M / 2) ⊕ Fin (M - (2 * M) / 3) ⊕
        Fin (M - (3 * M) / 4) where
  toFun
    | .one i => Sum.inl i
    | .two i => Sum.inr (Sum.inl i)
    | .three i => Sum.inr (Sum.inr (Sum.inl i))
    | .four i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl i => .one i
    | Sum.inr (Sum.inl i) => .two i
    | Sum.inr (Sum.inr (Sum.inl i)) => .three i
    | Sum.inr (Sum.inr (Sum.inr i)) => .four i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨x | ⟨x | x⟩⟩ <;> rfl

lemma DenseRootIndex.card (M : ℕ) :
    Fintype.card (DenseRootIndex M) =
      M + (M - M / 2) + (M - (2 * M) / 3) + (M - (3 * M) / 4) := by
  rw [Fintype.card_congr (DenseRootIndex.equivSum M)]
  simp
  omega

lemma denseBase_bounds {n : ℕ} (hn : 201 ≤ n) :
    4 ≤ denseBase n ∧ n < 3 * denseBase n ∧ 4 * denseBase n ≤ 2 * n := by
  dsimp [denseBase]
  omega

lemma DenseRootIndex.card_gt {n : ℕ} (hn : 201 ≤ n) :
    n < Fintype.card (DenseRootIndex (denseBase n)) := by
  rw [DenseRootIndex.card]
  have hb := denseBase_bounds hn
  dsimp [denseBase] at hb ⊢
  omega

lemma DenseRootIndex.val_pos {M : ℕ} (i : DenseRootIndex M) : 0 < i.val := by
  cases i <;> simp [DenseRootIndex.val] <;> omega

lemma DenseRootIndex.val_le_four_mul {M : ℕ} (i : DenseRootIndex M) :
    i.val ≤ 4 * M := by
  cases i <;> simp [DenseRootIndex.val] <;> omega

lemma DenseRootIndex.exists_factors {M : ℕ} (hM : 4 ≤ M)
    (i : DenseRootIndex M) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ M ∧ 1 ≤ b ∧ b ≤ M ∧ i.val = a * b := by
  cases i with
  | one i =>
      refine ⟨1, i + 1, by omega, by omega, by omega, ?_, by simp [DenseRootIndex.val]⟩
      omega
  | two i =>
      refine ⟨2, M / 2 + 1 + i, by omega, by omega, by omega, ?_, rfl⟩
      omega
  | three i =>
      refine ⟨3, (2 * M) / 3 + 1 + i, by omega, by omega, by omega, ?_, rfl⟩
      omega
  | four i =>
      refine ⟨4, (3 * M) / 4 + 1 + i, by omega, by omega, by omega, ?_, rfl⟩
      omega

lemma DenseRootIndex.cast_pow_eq_one {M n p : ℕ} (hM : 4 ≤ M)
    (hall : ∀ j : ℕ, 1 ≤ j → j ≤ M → (j : ZMod p) ^ n = 1)
    (i : DenseRootIndex M) : (i.val : ZMod p) ^ n = 1 := by
  obtain ⟨a, b, ha1, haM, hb1, hbM, hab⟩ := i.exists_factors hM
  rw [hab, Nat.cast_mul, mul_pow, hall a ha1 haM, hall b hb1 hbM, one_mul]

noncomputable def DenseRootIndex.toPowerKernel {M n p : ℕ}
    (hp : p.Prime) (hval : ∀ i : DenseRootIndex M, i.val < p)
    (hM : 4 ≤ M)
    (hall : ∀ j : ℕ, 1 ≤ j → j ≤ M → (j : ZMod p) ^ n = 1)
    (i : DenseRootIndex M) :
    (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
  have hi0 : i.val ≠ 0 := Nat.ne_of_gt i.val_pos
  have hcop : i.val.Coprime p :=
    (Nat.coprime_of_lt_prime hi0 (hval i) hp).symm
  exact natRootToPowerKernel hcop (i.cast_pow_eq_one hM hall)

@[simp] lemma DenseRootIndex.coe_toPowerKernel {M n p : ℕ}
    (hp : p.Prime) (hval : ∀ i : DenseRootIndex M, i.val < p)
    (hM : 4 ≤ M)
    (hall : ∀ j : ℕ, 1 ≤ j → j ≤ M → (j : ZMod p) ^ n = 1)
    (i : DenseRootIndex M) :
    (((i.toPowerKernel hp hval hM hall :
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker) : (ZMod p)ˣ) : ZMod p) =
      (i.val : ZMod p) := by
  simp [DenseRootIndex.toPowerKernel]

/-- The four full blocks give too many roots once `p>2n`. -/
theorem dense_not_all_roots_of_large_prime
    {n p : ℕ} (hn : 201 ≤ n) (hp : p.Prime) (hpbig : 2 * n < p)
    (hall : ∀ j : ℕ, 1 ≤ j → j ≤ denseBase n →
      (j : ZMod p) ^ n = 1) : False := by
  let M := denseBase n
  have hM : 4 ≤ M := (denseBase_bounds hn).1
  have hval : ∀ i : DenseRootIndex M, i.val < p := by
    intro i
    exact lt_of_le_of_lt (le_trans i.val_le_four_mul (denseBase_bounds hn).2.2) hpbig
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let f : DenseRootIndex M →
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker :=
    fun i => i.toPowerKernel hp hval hM hall
  have hf : Function.Injective f := by
    intro i j hij
    have hz : (i.val : ZMod p) = (j.val : ZMod p) := by
      have := congrArg (fun z => (((z :
        (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker) : (ZMod p)ˣ) : ZMod p)) hij
      simpa [f] using this
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (hval i), ZMod.val_natCast_of_lt (hval j)] at hv
    exact DenseRootIndex.val_injective hv
  have hcardle := Fintype.card_le_of_injective f hf
  have hker : Fintype.card
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker ≤ n := by
    rw [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_ker]
    exact Nat.gcd_le_right (Nat.card (ZMod p)ˣ) (by omega)
  have hgt : n < Fintype.card (DenseRootIndex M) := by
    simpa [M] using DenseRootIndex.card_gt hn
  omega

/-- No prime divides every regular increment through base `ceil(49n/100)` in
an odd dimension `n≥201`. -/
theorem dense_no_prime_divides_all_increments
    {n p : ℕ} (hn : 201 ≤ n) (hnodd : Odd n) (hp : p.Prime)
    (hall : ∀ j : ℕ, 1 ≤ j → j ≤ denseBase n →
      (j : ZMod p) ^ n = 1) : False := by
  let M := denseBase n
  letI : Fact p.Prime := ⟨hp⟩
  have hMbounds := denseBase_bounds hn
  have hMpos : 0 < M := by omega
  have hpM : M < p := by
    by_contra h
    have hp_le : p ≤ M := by omega
    have hroot := hall p hp.pos hp_le
    have hn0 : n ≠ 0 := by omega
    have hz : (0 : ZMod p) = 1 := by simpa [hn0] using hroot
    exact zero_ne_one hz
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let f : Fin M → (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker := fun i => by
    let t : ℕ := i + 1
    have ht0 : t ≠ 0 := by dsimp [t]; omega
    have htM : t ≤ M := by dsimp [t]; omega
    have htp : t < p := lt_of_le_of_lt htM hpM
    have hcop : t.Coprime p := (Nat.coprime_of_lt_prime ht0 htp hp).symm
    exact natRootToPowerKernel hcop (hall t (by dsimp [t]; omega) htM)
  have hf : Function.Injective f := by
    intro i j hij
    have hz : ((i + 1 : ℕ) : ZMod p) = ((j + 1 : ℕ) : ZMod p) := by
      have := congrArg (fun z => (((z :
        (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker) : (ZMod p)ˣ) : ZMod p)) hij
      simpa [f] using this
    have hv := congrArg ZMod.val hz
    have hip : i.val + 1 < p := lt_of_le_of_lt (by omega) hpM
    have hjp : j.val + 1 < p := lt_of_le_of_lt (by omega) hpM
    rw [ZMod.val_natCast_of_lt hip, ZMod.val_natCast_of_lt hjp] at hv
    apply Fin.ext
    omega
  have hMker : M ≤ Fintype.card
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    simpa using Fintype.card_le_of_injective f hf
  have hkerEq : Fintype.card
      (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker = (p - 1).gcd n := by
    rw [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_ker]
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hMg : M ≤ (p - 1).gcd n := by rw [← hkerEq]; exact hMker
  have hgle : (p - 1).gcd n ≤ n := Nat.gcd_le_right (p - 1) (by omega)
  have hgeq : (p - 1).gcd n = n := by
    by_contra hne
    have hglt : (p - 1).gcd n < n := lt_of_le_of_ne hgle hne
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (p - 1) n
    have hqgt : 1 < q := by
      by_contra hqnot
      have hqcases : q = 0 ∨ q = 1 := by omega
      rcases hqcases with rfl | rfl
      · simp at hq; omega
      · simp at hq; omega
    have hqodd : Odd q := by
      have hprod : Odd ((p - 1).gcd n * q) := hq ▸ hnodd
      exact Nat.Odd.of_mul_right hprod
    obtain ⟨r, hr⟩ := hqodd
    have hq3 : 3 ≤ q := by omega
    have h3g : 3 * (p - 1).gcd n ≤ n := by
      calc
        3 * (p - 1).gcd n = (p - 1).gcd n * 3 := by omega
        _ ≤ (p - 1).gcd n * q := Nat.mul_le_mul_left ((p - 1).gcd n) hq3
        _ = n := hq.symm
    omega
  have hndvd : n ∣ p - 1 := by rw [← hgeq]; exact Nat.gcd_dvd_left (p - 1) n
  obtain ⟨q, hq⟩ := hndvd
  have hpform : p = n * q + 1 := by omega
  have hq2 : 2 ≤ q := by
    by_contra hqnot
    have hqcases : q = 0 ∨ q = 1 := by omega
    rcases hqcases with rfl | rfl
    · simp at hpform; omega
    · simp at hpform
      have hpeven : Even p := by
        obtain ⟨r, hr⟩ := hnodd
        refine ⟨r + 1, ?_⟩
        omega
      have hp2 : p = 2 := (hp.even_iff).1 hpeven
      omega
  have hpbig : 2 * n < p := by rw [hpform]; nlinarith
  exact dense_not_all_roots_of_large_prime hn hp hpbig hall

/-- The regular-grid increments through base `ceil(49n/100)` have gcd one. -/
theorem dense_regular_increment_gcd_eq_one
    {n : ℕ} (hn : 201 ≤ n) (hnodd : Odd n) :
    (Finset.Icc 2 (denseBase n)).gcd (fun j => j ^ n - 1) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  apply dense_no_prime_divides_all_increments hn hnodd hp
  intro j hj1 hjM
  by_cases hjone : j = 1
  · subst j; simp
  have hj2 : 2 ≤ j := by omega
  have hpinc : p ∣ j ^ n - 1 :=
    (Finset.dvd_gcd_iff.mp hpdvd) j (Finset.mem_Icc.mpr ⟨hj2, hjM⟩)
  obtain ⟨q, hq⟩ := hpinc
  have hjpow : 0 < j ^ n := pow_pos (by omega) n
  have heq : j ^ n = 1 + p * q := by omega
  have heqcast := congrArg (fun x : ℕ => (x : ZMod p)) heq
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow] at heqcast
  simpa using heqcast

/-! ### Upstream module `Research/AsymptoticBound.lean` -/

/-!
# Elementary decay of the proposed BCZ cutoff bound
-/

lemma two_ratio_le {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) / (n ^ n : ℕ) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hnpos : (0 : ℝ) < (n ^ n : ℕ) := by positivity
  rw [div_le_iff₀ hnpos]
  rw [div_pow]
  norm_num
  rw [show (2 : ℝ) * (2 ^ n : ℝ)⁻¹ * (n : ℝ) ^ n =
      (2 * (n : ℝ) ^ n) / 2 ^ n by field_simp]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  have hpow : 2 ^ n ≤ n ^ n := Nat.pow_le_pow_left hn n
  exact_mod_cast Nat.mul_le_mul_left 2 hpow

/-! ### Upstream module `Research/ElementaryAsymptotic.lean` -/

/-!
# Decay of the elementary 49/100 Brauer threshold
-/

/-- The elementary eventual-admissibility threshold. -/
def elementaryThreshold (n : ℕ) : ℕ :=
  n * 2 ^ n * (denseBase n) ^ n + 2

lemma denseBase_cross_bound {n : ℕ} (hn : 201 ≤ n) :
    200 * denseBase n ≤ 99 * n := by
  dsimp [denseBase]
  omega

lemma elementary_main_crossmul {n : ℕ} (hn : 201 ≤ n) :
    100 ^ n * (2 ^ n * (denseBase n) ^ n) ≤ 99 ^ n * n ^ n := by
  have hpow := Nat.pow_le_pow_left (denseBase_cross_bound hn) n
  calc
    100 ^ n * (2 ^ n * (denseBase n) ^ n) =
        (100 ^ n * 2 ^ n) * (denseBase n) ^ n := by ring
    _ = 200 ^ n * (denseBase n) ^ n := by
      rw [show 100 ^ n * 2 ^ n = 200 ^ n by rw [← mul_pow]; norm_num]
    _ = (200 * denseBase n) ^ n := by rw [mul_pow]
    _ ≤ (99 * n) ^ n := hpow
    _ = 99 ^ n * n ^ n := by rw [mul_pow]

lemma elementary_main_ratio_le {n : ℕ} (hn : 201 ≤ n) :
    (((n * 2 ^ n * (denseBase n) ^ n : ℕ) : ℝ) / (n ^ n : ℕ)) ≤
      (n : ℝ) * (99 / 100 : ℝ) ^ n := by
  have hnpos : (0 : ℝ) < (n ^ n : ℕ) := by positivity
  rw [div_le_iff₀ hnpos, div_pow]
  norm_num
  rw [show (n : ℝ) * (99 ^ n / 100 ^ n) * (n : ℝ) ^ n =
      ((n : ℝ) * 99 ^ n * (n : ℝ) ^ n) / 100 ^ n by ring]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 ^ n)]
  have h := Nat.mul_le_mul_left n (elementary_main_crossmul hn)
  exact_mod_cast (by simpa [mul_assoc, mul_left_comm, mul_comm] using h)

noncomputable def elementaryRatio (n : ℕ) : ℝ :=
  (elementaryThreshold n : ℝ) / (n ^ n : ℕ)

lemma elementaryRatio_le_geometric {n : ℕ} (hn : 201 ≤ n) :
    elementaryRatio n ≤
      (n : ℝ) * (99 / 100 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ n := by
  have h1 := elementary_main_ratio_le hn
  have h2 := two_ratio_le (show 2 ≤ n by omega)
  dsimp [elementaryRatio, elementaryThreshold]
  push_cast
  rw [add_div]
  norm_num only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add] at h1 h2 ⊢
  nlinarith

/-- The elementary threshold is `o(n^n)`. -/
theorem elementaryRatio_tendsto_zero :
    Filter.Tendsto elementaryRatio Filter.atTop (nhds 0) := by
  apply squeeze_zero'
  · filter_upwards with n
    exact div_nonneg (by positivity) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 201] with n hn
    exact elementaryRatio_le_geometric hn
  · have h99 : Filter.Tendsto
        (fun n : ℕ => (n : ℝ) * (99 / 100 : ℝ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
    have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    convert h99.add (hhalf.const_mul 2) using 1 <;> norm_num

 theorem eventually_mul_elementaryThreshold_lt
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in Filter.atTop,
      B * elementaryThreshold n < A * n ^ n := by
  have hratio : ∀ᶠ n : ℕ in Filter.atTop,
      elementaryRatio n < (A : ℝ) / (B : ℝ) :=
    (tendsto_order.1 elementaryRatio_tendsto_zero).2
      ((A : ℝ) / (B : ℝ)) (by positivity)
  filter_upwards [hratio, Filter.eventually_ge_atTop 1] with n hnratio hn
  have hden : (0 : ℝ) < (n ^ n : ℕ) := by positivity
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hcross := (div_lt_div_iff₀ hden hBR).1 hnratio
  have hreal :
      (B : ℝ) * (elementaryThreshold n : ℝ) < (A : ℝ) * (n ^ n : ℕ) := by
    simpa [elementaryRatio, mul_comm] using hcross
  exact_mod_cast hreal

/-- Eventual admissibility at the elementary threshold in odd dimensions
formally disproves the canonical lower bound. -/
theorem erdos769LowerBound_false_of_eventually_odd_elementaryThreshold
    (hadm : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Odd n →
      ∀ k, elementaryThreshold n ≤ k → Admissible n k) :
    ¬ Erdos769LowerBound := by
  apply erdos769LowerBound_false_of_thresholds elementaryThreshold
  intro A B N hA hB
  obtain ⟨N₀, hadm⟩ := hadm
  obtain ⟨N₁, hsmall⟩ :=
    Filter.eventually_atTop.1 (eventually_mul_elementaryThreshold_lt A B hA hB)
  let L := max N (max N₀ N₁)
  let n := 2 * L + 1
  have hnL : L ≤ n := by dsimp [n]; omega
  have hnN : N ≤ n := le_trans (le_max_left N (max N₀ N₁)) hnL
  have hnN₀ : N₀ ≤ n :=
    le_trans (le_trans (le_max_left N₀ N₁) (le_max_right N (max N₀ N₁))) hnL
  have hnN₁ : N₁ ≤ n :=
    le_trans (le_trans (le_max_right N₀ N₁) (le_max_right N (max N₀ N₁))) hnL
  have hnodd : Odd n := by dsimp [n]; exact odd_two_mul_add_one L
  exact ⟨n, hnN, hsmall n hnN₁, hadm n hnN₀ hnodd⟩

/-! ### Upstream module `Research/ElementaryConductor.lean` -/

/-!
# An explicit elementary conductor for the dense regular increments

A finite family of natural numbers with gcd one gives all residues modulo any
positive modulus.  Reducing Bezout coefficients modulo the modulus makes the
representatives quantitatively bounded.  Applied to regular-grid increments,
this supplies the conductor needed by the elementary asymptotic reduction.
-/

lemma intCast_finset_gcd (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.gcd f : ℕ) : ℤ) = s.gcd (fun i => (f i : ℤ)) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ← ih]
    rw [← Int.coe_gcd, Int.gcd_natCast_natCast]
    rfl

/-- Quantitative Bezout residues.  If the values of `f` on `s` have gcd one,
lie below `L`, and belong to `S`, then every residue modulo `a` has a
representative in `S` bounded by `s.card * (a-1) * L`. -/
theorem _root_.AddSubmonoid.bounded_residues_of_finset_gcd_one
    (S : AddSubmonoid ℕ) (s : Finset ℕ) (f : ℕ → ℕ) {a L : ℕ}
    (ha : 0 < a) (hgcd : s.gcd f = 1)
    (hbound : ∀ i ∈ s, f i ≤ L)
    (hmem : ∀ i ∈ s, f i ∈ S) :
    ∀ r < a, ∃ w,
      w ≤ s.card * (a - 1) * L ∧ w ∈ S ∧ w % a = r := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have hgcdInt : s.gcd (fun i => (f i : ℤ)) = 1 := by
    rw [← intCast_finset_gcd, hgcd]
    norm_num
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul s (fun i => (f i : ℤ))
  rw [hgcdInt] at hg
  intro r hr
  let coeff : ℕ → ℕ := fun i => ((r : ZMod a) * (g i : ZMod a)).val
  let w : ℕ := ∑ i ∈ s, coeff i * f i
  refine ⟨w, ?_, ?_, ?_⟩
  · calc
      w ≤ ∑ i ∈ s, (a - 1) * L := by
        dsimp [w]
        apply Finset.sum_le_sum
        intro i hi
        have hc : coeff i ≤ a - 1 := by
          have := ZMod.val_lt ((r : ZMod a) * (g i : ZMod a))
          dsimp [coeff]
          omega
        exact Nat.mul_le_mul hc (hbound i hi)
      _ = s.card * (a - 1) * L := by
        simp [mul_assoc]
  · dsimp [w]
    apply S.sum_mem
    intro i hi
    exact S.nsmul_mem (hmem i hi) (coeff i)
  · have hgmod := congrArg (fun z : ℤ => (z : ZMod a)) hg
    have hcast : (w : ZMod a) = (r : ZMod a) := by
      dsimp [w]
      push_cast
      simp_rw [show ∀ i, ((coeff i : ℕ) : ZMod a) =
          (r : ZMod a) * (g i : ZMod a) by
        intro i
        exact ZMod.natCast_zmod_val _]
      calc
        ∑ i ∈ s, ((r : ZMod a) * (g i : ZMod a)) * (f i : ZMod a) =
            (r : ZMod a) * ∑ i ∈ s, (f i : ZMod a) * (g i : ZMod a) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (r : ZMod a) * 1 := by
              congr 1
              simpa using hgmod.symm
        _ = (r : ZMod a) := mul_one _
    have hmod := (ZMod.natCast_eq_natCast_iff' w r a).mp hcast
    simpa [Nat.mod_eq_of_lt hr] using hmod

lemma regularIncrement_mem {n j : ℕ} (hj : 0 < j) :
    j ^ n - 1 ∈ AddSubmonoid.closure (regularIncrements n) := by
  apply AddSubmonoid.subset_closure
  exact ⟨j, hj, rfl⟩

/-- In every odd dimension at least 201, all increments above the elementary
threshold's main term belong to the semigroup of regular-grid increments. -/
theorem dense_regularIncrement_conductor
    {n : ℕ} (hn : 201 ≤ n) (hnodd : Odd n) :
    ∀ x, n * 2 ^ n * (denseBase n) ^ n ≤ x →
      x ∈ AddSubmonoid.closure (regularIncrements n) := by
  let M := denseBase n
  let s : Finset ℕ := Finset.Icc 2 M
  let f : ℕ → ℕ := fun j => j ^ n - 1
  let a := 2 ^ n - 1
  let R := n * 2 ^ n * M ^ n
  let S := AddSubmonoid.closure (regularIncrements n)
  have hM : 2 ≤ M := by
    have := (denseBase_bounds hn).1
    simpa [M] using (show 2 ≤ denseBase n by omega)
  have ha : 0 < a := by
    dsimp [a]
    have : 1 < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have hgcd : s.gcd f = 1 := by
    simpa [s, f, M] using dense_regular_increment_gcd_eq_one hn hnodd
  have hbound : ∀ j ∈ s, f j ≤ M ^ n := by
    intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    dsimp [f]
    have hp := Nat.pow_le_pow_left hjM n
    omega
  have hmem : ∀ j ∈ s, f j ∈ S := by
    intro j hj
    have hjpos : 0 < j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    exact regularIncrement_mem hjpos
  have hcard : s.card ≤ n := by
    dsimp [s]
    rw [Nat.card_Icc]
    have hb := denseBase_bounds hn
    dsimp [M]
    omega
  have ha_le : a - 1 ≤ 2 ^ n := by
    dsimp [a]
    omega
  have hres0 := AddSubmonoid.bounded_residues_of_finset_gcd_one
    S s f ha hgcd hbound hmem
  have hres : ∀ r < a, ∃ w, w ≤ R ∧ w ∈ S ∧ w % a = r := by
    intro r hr
    obtain ⟨w, hw, hwS, hwmod⟩ := hres0 r hr
    refine ⟨w, ?_, hwS, hwmod⟩
    dsimp [R]
    calc
      w ≤ s.card * (a - 1) * M ^ n := hw
      _ ≤ n * 2 ^ n * M ^ n :=
        Nat.mul_le_mul_right (M ^ n) (Nat.mul_le_mul hcard ha_le)
  have haS : a ∈ S := by
    dsimp [a, S]
    exact regularIncrement_mem (n := n) (j := 2) (by omega)
  intro x hx
  exact AddSubmonoid.all_ge_of_bounded_complete_residues
    S ha haS hres x (by simpa [R] using hx)

/-- The elementary threshold is eventually an actual cubical admissibility
threshold in every odd dimension. -/
theorem eventually_odd_elementaryThreshold_admissible :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Odd n →
      ∀ k, elementaryThreshold n ≤ k → Admissible n k := by
  refine ⟨201, ?_⟩
  intro n hn hnodd k hk
  let x := k - 1
  have hxbound : n * 2 ^ n * denseBase n ^ n ≤ x := by
    dsimp [elementaryThreshold] at hk
    dsimp [x]
    omega
  have hxmem := dense_regularIncrement_conductor hn hnodd x hxbound
  have hadm := admissible_one_add_of_mem_regularIncrementClosure hxmem
  have hkpos : 0 < k := by
    have : 2 ≤ elementaryThreshold n := by
      dsimp [elementaryThreshold]
      omega
    omega
  have heq : 1 + x = k := by
    dsimp [x]
    omega
  simpa [heq] using hadm

/-! ### Upstream module `Research/Solution.lean` -/

/-- The proposed asymptotic lower bound in Erdős Problem 769 is false. -/
theorem erdos_769 : ¬ Erdos769LowerBound := by
  exact erdos769LowerBound_false_of_eventually_odd_elementaryThreshold
    eventually_odd_elementaryThreshold_admissible

#print axioms erdos_769
-- 'Erdos769.erdos_769' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos769
