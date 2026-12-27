import Mathlib

namespace Erdos157

/-
# Erdős Problem 157

Does there exist an infinite Sidon set which is an asymptotic basis of order 3?

The answer is **yes**, by Pilatte: `erdos_157` gives an infinite Sidon set which is an asymptotic
basis of order $3$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos157/Unconditional.lean`); the 89
modules forming its import closure are flattened here in dependency order, with the upstream
trust-base print lines and trailing `alias` removed. No mathematical content is changed.

Declarations that `erdos_157` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos157/Basic.lean` -/

section
/-!
# Shared definitions, mixed-radix arithmetic, and auxiliary digits for Erdős 157

Extracted without changing statements from the existing development.
All proofs use the default computational limits.
-/

open _root_.Filter

/-- A Sidon set has unique unordered two-term sums. -/
def IsSidon (S : Set ℕ) : Prop :=
  ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Every sufficiently large natural number is the sum of exactly three
members of `S`. Repetition of summands is allowed. -/
def IsAsymptoticBasisOfOrderThree (S : Set ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, n = a + b + c

/-- A set whose three-fold sum contains every sufficiently large natural is
necessarily infinite. -/
theorem infinite_of_isAsymptoticBasisOfOrderThree {S : Set ℕ}
    (hS : IsAsymptoticBasisOfOrderThree S) : S.Infinite := by
  intro hfinite
  obtain ⟨M, hM⟩ := hfinite.exists_le
  obtain ⟨N₀, hN₀⟩ := hS
  let n := max N₀ (3 * M + 1)
  obtain ⟨a, ha, b, hb, c, hc, hn⟩ := hN₀ n (le_max_left _ _)
  have haM := hM a ha
  have hbM := hM b hb
  have hcM := hM c hc
  have hnM : 3 * M + 1 ≤ n := le_max_right _ _
  omega

/-- Membership in the explicit triple-sum predicate, separated out for the
final conversion from Pilatte's probabilistic construction. -/
def TripleSumset (S : Set ℕ) : Set ℕ :=
  {n | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, n = a + b + c}

/-- The threshold and cofinite formulations of an asymptotic basis agree on
the natural numbers. -/
theorem isAsymptoticBasisOfOrderThree_iff_eventually (S : Set ℕ) :
    IsAsymptoticBasisOfOrderThree S ↔ ∀ᶠ n : ℕ in atTop, n ∈ TripleSumset S := by
  rw [eventually_atTop]
  rfl

/-! ## Generalized-base arithmetic -/

namespace MixedRadix

/-- A least-significant-digit-first generalized-base encoding.  A pair
`(b, d)` records a radix `b` and the digit `d` in that position. -/
def encode : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b, d) :: xs => d + b * encode xs

/-- The place value immediately above a finite digit string. -/
def place (xs : List (ℕ × ℕ)) : ℕ := (xs.map Prod.fst).prod

/-- Every radix is at least two and every digit is normalized. -/
def Valid : List (ℕ × ℕ) → Prop
  | [] => True
  | (b, d) :: xs => 2 ≤ b ∧ d < b ∧ Valid xs

@[simp] theorem encode_nil : encode [] = 0 := rfl
@[simp] theorem encode_cons (b d : ℕ) (xs) :
    encode ((b, d) :: xs) = d + b * encode xs := rfl
@[simp] theorem place_nil : place [] = 1 := rfl
@[simp] theorem place_cons (b d : ℕ) (xs) :
    place ((b, d) :: xs) = b * place xs := rfl

/-- Concatenating a higher digit block multiplies that block by the place
value of the lower block. -/
theorem encode_append (xs ys : List (ℕ × ℕ)) :
    encode (xs ++ ys) = encode xs + place xs * encode ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b, d⟩
    simp only [List.cons_append, encode_cons, place_cons, ih]
    simp [mul_add, mul_assoc, add_assoc]

/-- A normalized digit string lies strictly below its next place value. -/
theorem encode_lt_place {xs : List (ℕ × ℕ)} (h : Valid xs) :
    encode xs < place xs := by
  induction xs with
  | nil => simp [encode, place]
  | cons x xs ih =>
    rcases x with ⟨b, d⟩
    obtain ⟨_hb, hd, hxs⟩ := h
    have hi := ih hxs
    rw [encode_cons, place_cons]
    calc
      d + b * encode xs < b + b * encode xs := Nat.add_lt_add_right hd _
      _ = b * (encode xs + 1) := by simp [mul_add, add_comm]
      _ ≤ b * place xs := Nat.mul_le_mul_left b (Nat.succ_le_iff.2 hi)

/-- Normalized generalized-base digits are unique once the radices agree. -/
theorem encode_injective_of_valid {xs ys : List (ℕ × ℕ)}
    (hx : Valid xs) (hy : Valid ys)
    (hbases : xs.map Prod.fst = ys.map Prod.fst)
    (he : encode xs = encode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hbases
  | cons x xs ih =>
    cases ys with
    | nil => simp at hbases
    | cons y ys =>
      rcases x with ⟨b, d⟩
      rcases y with ⟨b', d'⟩
      simp only [List.map_cons] at hbases
      injection hbases with hbb hbases
      subst b'
      obtain ⟨hbase, hd, hxs⟩ := hx
      obtain ⟨_, hd', hys⟩ := hy
      have hdd : d = d' := by
        have hm := congrArg (fun n : ℕ => n % b) he
        have hdmod : d % b = d := Nat.mod_eq_of_lt hd
        have hdmod' : d' % b = d' := Nat.mod_eq_of_lt hd'
        simpa only [encode_cons, Nat.add_mul_mod_self_left, hdmod, hdmod'] using hm
      subst d'
      have henc : encode xs = encode ys := by
        simp only [encode_cons] at he
        have hmul : b * encode xs = b * encode ys := Nat.add_left_cancel he
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have htails : xs = ys := ih hxs hys hbases henc
      simp [htails]

/-- Adding two normalized digits and an incoming carry at most one produces
an outgoing carry at most one. -/
theorem two_digit_carry_le_one {b x y carry : ℕ}
    (hb : 0 < b) (hx : x < b) (hy : y < b) (hc : carry ≤ 1) :
    (x + y + carry) / b ≤ 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb]
  omega

/-- Adding three normalized digits and an incoming carry at most two
produces an outgoing carry at most two. -/
theorem three_digit_carry_le_two {b x y z carry : ℕ}
    (hb : 0 < b) (hx : x < b) (hy : y < b) (hz : z < b)
    (hc : carry ≤ 2) :
    (x + y + z + carry) / b ≤ 2 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb]
  omega

end MixedRadix

/-! ## The finite auxiliary digit interface -/

namespace AuxiliaryDigits

/-- An integer has a three-term representation using digits from `A`. -/
def TripleRepresentedBy (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, n = a + b + c

/-- The separation property `A ∩ (A + A + {0,1}) = ∅`, written without
pointwise-set notation so its carry parameter is explicit. -/
def Separated (A : Set ℕ) : Prop :=
  ∀ ⦃a b c κ : ℕ⦄, a ∈ A → b ∈ A → c ∈ A → κ ≤ 1 →
    a ≠ b + c + κ

/-- A target even-position digit is compatible with every carry that can
come from adding three preceding digits. -/
def CarryCovered (A : Set ℕ) (y : ℕ) : Prop :=
  ∀ κ : ℕ, κ ≤ 2 →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c + κ = y

/-- The exact two finite properties required of Pilatte's auxiliary set.
The interval `[L, L + p + 1]` has `p + 2` members. -/
def IsAuxiliarySet (p : ℕ) (A : Set ℕ) : Prop :=
  A ⊆ Set.Ico 1 (p / 2) ∧ Separated A ∧
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → n ≤ L + p + 1 → TripleRepresentedBy A n

/-- An explicit certificate replacing the probabilistic existence proof of
the finite auxiliary set. -/
def auxiliaryDigitList : List ℕ :=
  [10, 13, 14, 15, 16, 17, 22, 41, 42, 43, 46, 47, 48, 49, 50]

/-- The concrete auxiliary digit set used in the formal development. -/
def auxiliaryDigitSet : Set ℕ := (auxiliaryDigitList.toFinset : Set ℕ)

private def auxiliarySeparationCheck : Bool :=
  auxiliaryDigitList.all fun a =>
    auxiliaryDigitList.all fun b =>
      auxiliaryDigitList.all fun c =>
        (a != b + c) && (a != b + c + 1)

private def auxiliaryRepresentationCheck (n : ℕ) : Bool :=
  auxiliaryDigitList.any fun a =>
    auxiliaryDigitList.any fun b =>
      auxiliaryDigitList.any fun c => n == a + b + c

private def auxiliaryCoverageCheck : Bool :=
  (List.range' 37 105).all auxiliaryRepresentationCheck

private theorem auxiliarySeparationCheck_eq_true :
    auxiliarySeparationCheck = true := by decide

private theorem auxiliaryCoverageCheck_eq_true :
    auxiliaryCoverageCheck = true := by decide

/-- Direct access to the certified block of `105 = 103 + 2` consecutive
triple sums. -/
theorem explicitTripleCoverage {n : ℕ} (hnlo : 37 ≤ n) (hnhi : n ≤ 141) :
    TripleRepresentedBy auxiliaryDigitSet n := by
  have hnmem : n ∈ List.range' 37 105 := by
    simp only [List.mem_range'_1]
    omega
  have hh := (List.all_eq_true.mp auxiliaryCoverageCheck_eq_true) n hnmem
  simp only [auxiliaryRepresentationCheck, List.any_eq_true, beq_iff_eq] at hh
  obtain ⟨a, ha, b, hb, c, hc, hsum⟩ := hh
  exact ⟨a, by simpa [auxiliaryDigitSet] using ha,
    b, by simpa [auxiliaryDigitSet] using hb,
    c, by simpa [auxiliaryDigitSet] using hc, hsum⟩

/-- The explicit set has both properties of Pilatte's auxiliary-set lemma:
it lies in `{1, ..., floor(103/2)-1}`, is separated from its two-fold sums
with binary carry, and its triple sumset contains `[37,141]`, a block of
`103+2` consecutive integers.  The two finite certificates above are
evaluated by kernel reduction. -/
theorem explicitAuxiliarySet : IsAuxiliarySet 103 auxiliaryDigitSet := by
  refine ⟨?_, ?_, ⟨37, ?_⟩⟩
  · intro a ha
    have hal : a ∈ auxiliaryDigitList := by
      simpa [auxiliaryDigitSet] using ha
    simp [auxiliaryDigitList] at hal
    simp only [Set.mem_Ico]
    omega
  · intro a b c κ ha hb hc hκ
    have hal : a ∈ auxiliaryDigitList := by
      simpa [auxiliaryDigitSet] using ha
    have hbl : b ∈ auxiliaryDigitList := by
      simpa [auxiliaryDigitSet] using hb
    have hcl : c ∈ auxiliaryDigitList := by
      simpa [auxiliaryDigitSet] using hc
    have hh := (List.all_eq_true.mp auxiliarySeparationCheck_eq_true) a hal
    have hh := (List.all_eq_true.mp hh) b hbl
    have hh := (List.all_eq_true.mp hh) c hcl
    simp only [Bool.and_eq_true, bne_iff_ne] at hh
    interval_cases κ
    · simpa using hh.1
    · simpa using hh.2
  · intro n hnlo hnhi
    exact explicitTripleCoverage hnlo (by omega)

/-- A canonical member of `[39,141]` congruent to `m` modulo `103`.
The interval has exactly one representative of each residue class. -/
def compatibleTripleDigit (m : ℕ) : ℕ :=
  39 + (m + 64) % 103

theorem compatibleTripleDigit_modEq (m : ℕ) :
    Nat.ModEq 103 (compatibleTripleDigit m) m := by
  rw [Nat.modEq_iff_dvd]
  unfold compatibleTripleDigit
  omega

end AuxiliaryDigits

end

/-! ### Upstream module `ErdosProblems/Erdos157/PairDigits.lean` -/

/-! A data digit followed by its auxiliary digit: normalization and separation. -/

namespace Elementary

open AuxiliaryDigits

abbrev AuxiliaryDigit := ↑auxiliaryDigitList.toFinset

theorem auxiliaryDigit_card : Fintype.card AuxiliaryDigit = 15 := by
  norm_num [AuxiliaryDigit, auxiliaryDigitList]

theorem auxiliaryDigit_mem (a : AuxiliaryDigit) : (a : ℕ) ∈ auxiliaryDigitSet := a.2

theorem auxiliaryDigit_bounds (a : AuxiliaryDigit) : 1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ 50 := by
  have h := explicitAuxiliarySet.1 (auxiliaryDigit_mem a)
  change 1 ≤ (a : ℕ) ∧ (a : ℕ) < 103 / 2 at h
  omega

namespace PairDigits

def pack (b x : ℕ) (a : AuxiliaryDigit) : ℕ := x + b * a.1

theorem pack_lt (b x : ℕ) (a : AuxiliaryDigit) (hx : x < b) : pack b x a < 51 * b := by
  have ha := (auxiliaryDigit_bounds a).2
  have hm := Nat.mul_le_mul_left b ha
  unfold pack
  omega

theorem pack_pair_decomposition (b x y κ : ℕ) (a c : AuxiliaryDigit) :
    pack b x a + pack b y c + κ =
      (x + y + κ) % b + b * (a.1 + c.1 + (x + y + κ) / b) := by
  have h := Nat.mod_add_div (x + y + κ) b
  unfold pack
  nlinarith

theorem pack_div (b x : ℕ) (a : AuxiliaryDigit) (hx : x < b) : pack b x a / b = a.1 := by
  unfold pack
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hx, zero_add]

/-- A clean auxiliary position distinguishes one summand from two summands. -/
theorem single_ne_pair (b x y z κ : ℕ) (a c d : AuxiliaryDigit)
    (hx : x < b) (hy : y < b) (hz : z < b) (hκ : κ ≤ 1) :
    pack b x a ≠ pack b y c + pack b z d + κ := by
  intro heq
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hx
  have hcarry : (y + z + κ) / b ≤ 1 := MixedRadix.two_digit_carry_le_one hb hy hz hκ
  have hm := congrArg (fun n => n / b) heq
  rw [pack_div b x a hx, pack_pair_decomposition,
    Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), zero_add] at hm
  exact explicitAuxiliarySet.2.1 (auxiliaryDigit_mem a) (auxiliaryDigit_mem c)
    (auxiliaryDigit_mem d) hcarry hm

theorem data_pair_modEq_of_pack_pair_eq (b x₁ x₂ x₃ x₄ : ℕ) (a₁ a₂ a₃ a₄ : AuxiliaryDigit)
    (h : pack b x₁ a₁ + pack b x₂ a₂ = pack b x₃ a₃ + pack b x₄ a₄) :
    Nat.ModEq b (x₁ + x₂) (x₃ + x₄) := by
  have hp : (x₁ + x₂) + b * (a₁.1 + a₂.1) = (x₃ + x₄) + b * (a₃.1 + a₄.1) := by
    unfold pack at h
    nlinarith
  have hm := congrArg (fun n => n % b) hp
  exact_mod_cast (show (x₁ + x₂) % b = (x₃ + x₄) % b by
    simpa only [Nat.add_mul_mod_self_left] using hm)

theorem zmod_pair_eq_of_pack_pair_eq (b : ℕ) [NeZero b] (x₁ x₂ x₃ x₄ : ZMod b)
    (a₁ a₂ a₃ a₄ : AuxiliaryDigit)
    (h : pack b x₁.val a₁ + pack b x₂.val a₂ = pack b x₃.val a₃ + pack b x₄.val a₄) :
    x₁ + x₂ = x₃ + x₄ := by
  have hm := data_pair_modEq_of_pack_pair_eq b _ _ _ _ a₁ a₂ a₃ a₄ h
  have hc : ((x₁.val + x₂.val : ℕ) : ZMod b) = ((x₃.val + x₄.val : ℕ) : ZMod b) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hc

theorem zmod_eq_of_pack_eq (b : ℕ) [NeZero b] (x y : ZMod b) (a c : AuxiliaryDigit)
    (h : pack b x.val a = pack b y.val c) : x = y := by
  have hm := congrArg (fun n => n % b) h
  have hv : x.val = y.val := by
    simpa only [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt x),
      Nat.mod_eq_of_lt (ZMod.val_lt y)] using hm
  exact ZMod.val_injective b hv

end PairDigits
end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PairedTargets.lean` -/

/-! Carry-compatible target expansions for any finite list of paired data radices. -/

namespace Elementary.PairedTargets

open AuxiliaryDigits

structure Digit (b : ℕ) where
  data : Fin b
  auxiliary : Fin 103

def Digit.aux {b : ℕ} (d : Digit b) : ℕ := 39 + d.auxiliary.val
def Digit.value {b : ℕ} (d : Digit b) : ℕ := d.data.val + b * d.aux

theorem Digit.aux_bounds {b : ℕ} (d : Digit b) : 39 ≤ d.aux ∧ d.aux ≤ 141 := by
  have h := d.auxiliary.isLt
  dsimp only [Digit.aux]
  omega

theorem Digit.aux_carryCovered {b : ℕ} (d : Digit b) : CarryCovered auxiliaryDigitSet d.aux := by
  intro κ hκ
  have hb := d.aux_bounds
  obtain ⟨a, ha, c, hc, e, he, heq⟩ := explicitTripleCoverage
    (n := d.aux - κ) (by omega) (by omega)
  exact ⟨a, ha, c, hc, e, he, by omega⟩

theorem Digit.value_add_two_le {b : ℕ} (d : Digit b) : d.value + 2 ≤ 2 * (103 * b) := by
  have hx := d.data.isLt
  have hy := d.aux_bounds.2
  have hm := Nat.mul_le_mul_left b hy
  dsimp only [Digit.value]
  omega

def digitFrom (b m : ℕ) (hb : 0 < b) : Digit b :=
  ⟨⟨m % b, Nat.mod_lt _ hb⟩, ⟨(m / b + 64) % 103, Nat.mod_lt _ (by decide)⟩⟩

theorem digitFrom_congruent (b m : ℕ) (hb : 0 < b) :
    Nat.ModEq (103 * b) (digitFrom b m hb).value m := by
  have hy : Nat.ModEq 103 (digitFrom b m hb).aux (m / b) := compatibleTripleDigit_modEq _
  have hmul := hy.mul_left' b
  have hadd := hmul.add_left (m % b)
  rw [Nat.mod_add_div] at hadd
  simpa only [Digit.value, digitFrom, mul_comm 103 b] using hadd

theorem exists_step (b P m : ℕ) (hb : 0 < b) (hP : 0 < P)
    (hm : 6 * (103 * b * P) ≤ m + 2) :
    ∃ d : Digit b, ∃ t : ℕ, m = d.value + 103 * b * t ∧ 6 * P ≤ t + 2 := by
  let d := digitFrom b m hb
  have hd := d.value_add_two_le
  have hR : 0 < 103 * b := by omega
  have hRP : 103 * b ≤ 103 * b * P := Nat.le_mul_of_pos_right _ hP
  have hdm : d.value ≤ m := by omega
  have hc := digitFrom_congruent b m hb
  have hv : 103 * b ∣ m - d.value := (Nat.modEq_iff_dvd' hdm).mp hc
  obtain ⟨t, ht⟩ := hv
  have heq : m = d.value + 103 * b * t := by omega
  refine ⟨d, t, heq, ?_⟩
  have hmul : (103 * b) * (6 * P) ≤ (103 * b) * (t + 2) := by nlinarith
  nlinarith

/-- The product type follows the list, so splitting a target list never loses
the relation between a data digit and its radix. -/
def Digits : List ℕ → Type
  | [] => Unit
  | b :: bs => Digit b × Digits bs

def value : {bs : List ℕ} → Digits bs → ℕ
  | [], _ => 0
  | b :: _, d => d.1.value + 103 * b * value d.2

def place (bs : List ℕ) : ℕ := (bs.map (fun b => 103 * b)).prod

theorem place_pos {bs : List ℕ} (hbs : ∀ b ∈ bs, 0 < b) : 0 < place bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    change 0 < 103 * b * place bs
    exact Nat.mul_pos (by have := hbs b (by simp); omega)
      (ih (fun c hc => hbs c (by simp [hc])))

theorem exists_expansion (bs : List ℕ) (hbs : ∀ b ∈ bs, 0 < b)
    (m : ℕ) (hm : 6 * place bs ≤ m + 2) :
    ∃ d : Digits bs, ∃ z : ℕ, m = value d + place bs * z ∧ 4 ≤ z := by
  induction bs generalizing m with
  | nil => exact ⟨(), m, by simp [value, place], by simpa [place] using hm⟩
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have htail : ∀ c ∈ bs, 0 < c := fun c hc => hbs c (by simp [hc])
    obtain ⟨d, t, heq, ht⟩ := exists_step b (place bs) m hb (place_pos htail) hm
    obtain ⟨ds, z, hz, hz4⟩ := ih htail t ht
    refine ⟨(d, ds), z, ?_, hz4⟩
    change m = d.value + 103 * b * value ds + (103 * b * place bs) * z
    rw [heq, hz]
    ring

end Elementary.PairedTargets

/-! ### Upstream module `ErdosProblems/Erdos157/TargetLists.lean` -/

/-! Splitting and assembling carry-compatible target lists. -/

namespace Elementary.PairedTargets

def appendEquiv : (xs ys : List ℕ) → Digits xs × Digits ys ≃ Digits (xs ++ ys)
  | [], _ =>
    { toFun := Prod.snd
      invFun := fun d => ((), d)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | b :: bs, ys =>
    (Equiv.prodAssoc (Digit b) (Digits bs) (Digits ys)).trans
      (Equiv.prodCongr (Equiv.refl (Digit b)) (appendEquiv bs ys))

theorem place_append (xs ys : List ℕ) : place (xs ++ ys) = place xs * place ys := by
  simp only [place, List.map_append, List.prod_append]

def replicateEquiv (b : ℕ) : (n : ℕ) → Digits (List.replicate n b) ≃ (Fin n → Digit b)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | n + 1 =>
    (Equiv.prodCongr (Equiv.refl (Digit b)) (replicateEquiv b n)).trans
      (Fin.consEquiv (fun _ => Digit b))

def digitList : {bs : List ℕ} → Digits bs → List (ℕ × ℕ)
  | [], _ => []
  | b :: _, d => (103 * b, d.1.value) :: digitList d.2

theorem encode_digitList {bs : List ℕ} (d : Digits bs) :
    MixedRadix.encode (digitList d) = value d := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change d.1.value + 103 * b * MixedRadix.encode (digitList d.2) = _
    rw [ih]
    rfl

theorem place_digitList {bs : List ℕ} (d : Digits bs) :
    MixedRadix.place (digitList d) = place bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change 103 * b * MixedRadix.place (digitList d.2) = _
    rw [ih]
    rfl

theorem digitList_append (xs ys : List ℕ) (d : Digits xs) (e : Digits ys) :
    digitList (appendEquiv xs ys (d, e)) = digitList d ++ digitList e := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change (103 * b, d.1.value) :: digitList (appendEquiv bs ys (d.2, e)) =
      (103 * b, d.1.value) :: (digitList d.2 ++ digitList e)
    rw [ih]

theorem digitList_replicate (b n : ℕ) (d : Digits (List.replicate n b)) :
    digitList d = List.ofFn (fun i => (103 * b, (replicateEquiv b n d i).value)) := by
  induction n with
  | zero => simp [digitList]
  | succ n ih =>
    change (103 * b, d.1.value) :: digitList d.2 = _
    rw [ih, List.ofFn_succ]
    rfl

end Elementary.PairedTargets

/-! ### Upstream module `ErdosProblems/Erdos157/ScalarSeriesUniqueness.lean` -/

/-! Uniqueness of scalar coefficients in an absolutely convergent local series. -/

namespace Elementary

theorem hasFPowerSeriesAt_of_scalar_hasSum (c : ℕ → ℂ) (f : ℂ → ℂ)
    (r : ℝ) (hr : 0 < r)
    (hc : Summable (fun n => ‖c n‖ * r ^ n))
    (hf : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => c n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine ⟨ENNReal.ofReal r, ?_⟩
  refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · have h := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm
      (r := ⟨r, hr.le⟩) (by
        change Summable (fun n => ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * r ^ n)
        simpa only [FormalMultilinearSeries.ofScalars_norm] using hc)
    convert h using 1
    exact ENNReal.ofReal_eq_coe_nnreal hr.le
  · intro z hz
    have hznorm : ‖z‖ < r := by
      simpa only [Metric.eball_ofReal, Metric.mem_ball, _root_.dist_zero_right] using hz
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hf z hznorm

theorem scalar_coefficients_eq (a b : ℕ → ℂ) (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (ha : Summable (fun n => ‖a n‖ * r ^ n))
    (hb : Summable (fun n => ‖b n‖ * r ^ n))
    (hfa : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z))
    (hfb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => b n * z ^ n) (f z)) : a = b := by
  apply FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
  exact (hasFPowerSeriesAt_of_scalar_hasSum a f r hr ha hfa).eq_formalMultilinearSeries
    (hasFPowerSeriesAt_of_scalar_hasSum b f r hr hb hfb)

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/GradedSeries.lean` -/

/-! Regrouping an absolutely convergent series by its natural-number degree. -/

namespace Elementary

variable {ι : Type*}

noncomputable def gradedCoefficient (degree : ι → ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑' i : {i // degree i = n}, c i.1

theorem summable_norm_grade_fiber (degree : ι → ℕ) (c : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (hc : Summable (fun i => ‖c i‖ * r ^ degree i)) (n : ℕ) :
    Summable (fun i : {i // degree i = n} => ‖c i.1‖) := by
  have h := (hc.subtype (fun i => degree i = n)).div_const (r ^ n)
  apply h.congr
  intro i
  simp only [Function.comp_def, i.2, mul_div_cancel_right₀ _ (pow_ne_zero n hr.ne')]

theorem norm_gradedCoefficient_mul_le (degree : ι → ℕ) (c : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (hc : Summable (fun i => ‖c i‖ * r ^ degree i)) (n : ℕ) :
    ‖gradedCoefficient degree c n‖ * r ^ n ≤
      ∑' i : {i // degree i = n}, ‖c i.1‖ * r ^ degree i.1 := by
  have h := norm_tsum_le_tsum_norm (summable_norm_grade_fiber degree c r hr hc n)
  calc
    _ ≤ (∑' i : {i // degree i = n}, ‖c i.1‖) * r ^ n :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro i
      rw [i.2]

theorem summable_gradedCoefficient (degree : ι → ℕ) (c : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (hc : Summable (fun i => ‖c i‖ * r ^ degree i)) :
    Summable (fun n => ‖gradedCoefficient degree c n‖ * r ^ n) := by
  have h := (hc.hasSum.tsum_fiberwise degree).summable
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (norm_gradedCoefficient_mul_le degree c r hr hc)
  exact h

theorem hasSum_gradedCoefficient (degree : ι → ℕ) (c : ι → ℂ) (r : ℝ) (_hr : 0 < r)
    (hc : Summable (fun i => ‖c i‖ * r ^ degree i)) (z : ℂ) (hz : ‖z‖ ≤ r) :
    HasSum (fun n => gradedCoefficient degree c n * z ^ n)
      (∑' i, c i * z ^ degree i) := by
  have hs : Summable (fun i => c i * z ^ degree i) := by
    apply hc.of_norm_bounded
    intro i
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  have h := hs.hasSum.tsum_fiberwise degree
  apply h.congr_fun
  intro n
  unfold gradedCoefficient
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [i.2]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PolynomialDivision.lean` -/

/-! Generic long-division coordinates, shared by the character argument. -/

namespace PolynomialDivision

variable (K : Type*) [Field K]

/-- Reconstruct a monic degree-`n` polynomial from its remainder modulo a
monic degree-`m` polynomial and a monic quotient of degree `n-m`. -/
noncomputable def monicDegreeEqOfRemainderQuotient
    {m n : ℕ} (g r : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hrdeg : r.degree < (m : WithBot ℕ))
    (hmn : m ≤ n) (H : Polynomial.MonicDegreeEq K (n - m)) :
    Polynomial.MonicDegreeEq K n := by
  have hp : (g * H.1).Monic := hg.mul H.monic
  have hprodNat : (g * H.1).natDegree = n := by
    rw [hg.natDegree_mul H.monic, hgdeg, H.natDegree]
    omega
  have hprodDegree : (g * H.1).degree = ((n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hprodNat]
  have hrlt : r.degree < (g * H.1).degree := by
    rw [hprodDegree]
    exact hrdeg.trans_le (WithBot.coe_le_coe.mpr hmn)
  have hdegree : (r + g * H.1).degree = ((n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_right_of_degree_lt hrlt, hprodDegree]
  have hnat : (r + g * H.1).natDegree = n :=
    Polynomial.natDegree_eq_of_degree_eq_some hdegree
  apply Polynomial.MonicDegreeEq.mk (r + g * H.1) _ hnat
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnat,
    Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_degree_lt (hrlt.trans_eq hprodDegree),
    zero_add]
  change (g * H.1).coeff n = 1
  simpa only [hprodNat] using hp.coeff_natDegree

theorem monicDegreeEqOfRemainderQuotient_modByMonic
    {m n : ℕ} (g r : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hrdeg : r.degree < (m : WithBot ℕ))
    (hmn : m ≤ n) (H : Polynomial.MonicDegreeEq K (n - m)) :
    (monicDegreeEqOfRemainderQuotient K g r hg hgdeg hrdeg hmn H).1 %ₘ g = r := by
  rw [show
    (monicDegreeEqOfRemainderQuotient K g r hg hgdeg hrdeg hmn H).1 =
      r + g * H.1 by rfl]
  rw [Polynomial.add_modByMonic]
  rw [(Polynomial.modByMonic_eq_self_iff hg).2 (by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgdeg]
    exact hrdeg)]
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hg).2 (dvd_mul_right g H.1)]
  simp

theorem monicDegreeEqOfRemainderQuotient_divByMonic
    {m n : ℕ} (g r : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hrdeg : r.degree < (m : WithBot ℕ))
    (hmn : m ≤ n) (H : Polynomial.MonicDegreeEq K (n - m)) :
    (monicDegreeEqOfRemainderQuotient K g r hg hgdeg hrdeg hmn H).1 /ₘ g = H.1 := by
  exact (Polynomial.div_modByMonic_unique H.1 r hg ⟨rfl, by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgdeg]
    exact hrdeg⟩).1

/-- Euclidean division gives the free monic quotient coordinate. -/
noncomputable def monicQuotientOfDegree
    {m n : ℕ} (g : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hmn : m ≤ n)
    (F : Polynomial.MonicDegreeEq K n) :
    Polynomial.MonicDegreeEq K (n - m) := by
  have hdegree : g.degree ≤ F.1.degree := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero,
      Polynomial.degree_eq_natDegree F.monic.ne_zero, hgdeg, F.natDegree]
    exact WithBot.coe_le_coe.mpr hmn
  apply Polynomial.MonicDegreeEq.mk (F.1 /ₘ g)
  · rw [Polynomial.Monic.def,
      Polynomial.leadingCoeff_divByMonic_of_monic hg hdegree]
    exact F.monic.leadingCoeff
  · rw [Polynomial.natDegree_divByMonic F.1 hg,
      F.natDegree, hgdeg]

theorem monicDegreeEq_reconstruct
    {m n : ℕ} (g : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hmn : m ≤ n)
    (F : Polynomial.MonicDegreeEq K n) :
    monicDegreeEqOfRemainderQuotient K g (F.1 %ₘ g) hg hgdeg
        (by
          have hd := Polynomial.degree_modByMonic_lt F.1 hg
          rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgdeg] at hd
          exact hd) hmn
        (monicQuotientOfDegree K g hg hgdeg hmn F) = F := by
  apply Subtype.ext
  exact Polynomial.modByMonic_add_div F.1 g

/-- Long division gives product coordinates: a monic polynomial of degree `n` is exactly its
  degree-`<m`
remainder and a monic quotient of degree `n-m`. -/
noncomputable def monicRemainderQuotientEquiv
    {m n : ℕ} (g : Polynomial K) (hg : g.Monic)
    (hgdeg : g.natDegree = m) (hmn : m ≤ n) :
    Polynomial.MonicDegreeEq K n ≃
      {r : Polynomial K // r.degree < (m : WithBot ℕ)} ×
        Polynomial.MonicDegreeEq K (n - m) where
  toFun F :=
    (⟨F.1 %ₘ g, by
      have hd := Polynomial.degree_modByMonic_lt F.1 hg
      rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgdeg] at hd
      exact hd⟩,
      monicQuotientOfDegree K g hg hgdeg hmn F)
  invFun x :=
    monicDegreeEqOfRemainderQuotient K g x.1.1 hg hgdeg x.1.2 hmn x.2
  left_inv F := monicDegreeEq_reconstruct K g hg hgdeg hmn F
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      exact monicDegreeEqOfRemainderQuotient_modByMonic K
        g x.1.1 hg hgdeg x.1.2 hmn x.2
    · exact Subtype.ext (monicDegreeEqOfRemainderQuotient_divByMonic K
        g x.1.1 hg hgdeg x.1.2 hmn x.2)

end PolynomialDivision

/-! ### Upstream module `ErdosProblems/Erdos157/PolynomialCharacters.lean` -/

/-!
# Polynomial character coefficients

Long division makes every residue class occur equally often among monic
polynomials of any degree at least the modulus degree. Hence a nonprincipal
character's generating series has only finitely many nonzero coefficients.
-/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
variable {K : Type*} [Field K]

/-- A character of a finite unit group has values in the closed unit disk. -/
theorem character_norm_le_one {R : Type*} [CommMonoid R] [Finite Rˣ]
    (χ : MulChar R ℂ) (a : R) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hp : χ (u : R) ^ Nat.card Rˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hp Nat.card_pos.ne').le
  · rw [χ.map_nonunit ha, norm_zero]
    exact zero_le_one

/-- Odd-order unit groups have no nonprincipal quadratic character. -/
theorem character_sq_ne_one {R : Type*} [CommMonoid R] [Fintype Rˣ]
    (hodd : Odd (Fintype.card Rˣ)) (χ : MulChar R ℂ) (hχ : χ ≠ 1) : χ ^ 2 ≠ 1 := by
  intro hsq
  obtain ⟨k, hk⟩ := hodd
  have hp := χ.pow_card_eq_one
  have hk' : Fintype.card Rˣ = 2 * k + 1 := by omega
  rw [hk', pow_succ, pow_mul, hsq, one_pow, one_mul] at hp
  exact hχ hp

theorem monic_coefficients_injective (d : ℕ) :
    Function.Injective (fun f : MonicDegreeEq K d => fun i : Fin d => f.1.coeff i) := by
  intro f g h
  apply Subtype.ext
  ext i
  by_cases hi : i < d
  · exact congrFun h ⟨i, hi⟩
  · rw [f.coeff_of_ge i (by omega), g.coeff_of_ge i (by omega)]

instance monicFinite [Finite K] (d : ℕ) : Finite (MonicDegreeEq K d) :=
  Finite.of_injective _ (monic_coefficients_injective d)

noncomputable instance monicFintype [Finite K] (d : ℕ) : Fintype (MonicDegreeEq K d) :=
  Fintype.ofFinite _

/-- Unique bounded-degree representatives for the quotient by a monic polynomial. -/
noncomputable def residueEquiv (g : K[X]) (hg : g.Monic) :
    AdjoinRoot g ≃ {r : K[X] // r.degree < (g.natDegree : WithBot ℕ)} where
  toFun a := ⟨AdjoinRoot.modByMonicHom hg a, by
    induction a using AdjoinRoot.induction_on
    rw [AdjoinRoot.modByMonicHom_mk, ← Polynomial.degree_eq_natDegree hg.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hg⟩
  invFun r := AdjoinRoot.mk g r.1
  left_inv := AdjoinRoot.mk_leftInverse hg
  right_inv r := by
    apply Subtype.ext
    change r.1 %ₘ g = r.1
    apply (Polynomial.modByMonic_eq_self_iff hg).mpr
    simpa only [Polynomial.degree_eq_natDegree hg.ne_zero] using r.2

/-- A monic polynomial is its residue and a free monic quotient. -/
noncomputable def monicResidueEquiv (g : K[X]) (hg : g.Monic) (d : ℕ)
    (hd : g.natDegree ≤ d) :
    MonicDegreeEq K d ≃ AdjoinRoot g × MonicDegreeEq K (d - g.natDegree) :=
  (PolynomialDivision.monicRemainderQuotientEquiv K g hg rfl hd).trans
    (Equiv.prodCongr (residueEquiv g hg).symm (Equiv.refl _))

theorem monicResidueEquiv_fst (g : K[X]) (hg : g.Monic) (d : ℕ)
    (hd : g.natDegree ≤ d) (f : MonicDegreeEq K d) :
    (monicResidueEquiv g hg d hd f).1 = AdjoinRoot.mk g f.1 := by
  change AdjoinRoot.mk g (f.1 %ₘ g) = AdjoinRoot.mk g f.1
  apply AdjoinRoot.mk_eq_mk.mpr
  exact Polynomial.dvd_modByMonic_sub f.1 g

/-- The degree coefficient of the character's monic-polynomial generating series. -/
noncomputable def coefficient [Finite K] (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (d : ℕ) : ℂ := ∑ f : MonicDegreeEq K d, χ (AdjoinRoot.mk g f.1)

/-- Monic polynomials have exactly one free coefficient at every lower degree. -/
noncomputable def monicCoefficientsEquiv (d : ℕ) :
    MonicDegreeEq K d ≃ (Fin d → K) :=
  ({ toFun := fun f => ⟨f.1, f.monic, f.natDegree⟩
     invFun := fun f => MonicDegreeEq.mk f.1 f.2.1 f.2.2
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } :
    MonicDegreeEq K d ≃ {f : K[X] // f.Monic ∧ f.natDegree = d}).trans
      ((Polynomial.monicEquivDegreeLT d).trans (Polynomial.degreeLTEquiv K d).toEquiv)

theorem card_monic [Fintype K] (d : ℕ) :
    Fintype.card (MonicDegreeEq K d) = Fintype.card K ^ d := by
  simpa using Fintype.card_congr (monicCoefficientsEquiv (K := K) d)

theorem coefficient_zero [Finite K] (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) :
    coefficient g χ 0 = 1 := by
  have hpoly : ∀ f : MonicDegreeEq K 0, f.1 = 1 :=
    fun f => eq_one_of_monic_natDegree_zero f.monic f.natDegree
  have hcard : Fintype.card (MonicDegreeEq K 0) = 1 := by
    let : Fintype K := Fintype.ofFinite _
    rw [card_monic, pow_zero]
  simp only [coefficient, hpoly, map_one, Finset.sum_const,
    Finset.card_univ, hcard, one_smul]

/-- Nonprincipal character coefficients vanish beyond the modulus degree. -/
theorem coefficient_eq_zero [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (d : ℕ) (hd : g.natDegree ≤ d) :
    coefficient g χ d = 0 := by
  classical
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  let : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  let e := monicResidueEquiv g hg d hd
  have he : coefficient g χ d =
      ∑ p : AdjoinRoot g × MonicDegreeEq K (d - g.natDegree), χ p.1 := by
    have hs := Equiv.sum_comp e (fun p => χ p.1)
    simpa only [e, monicResidueEquiv_fst, coefficient] using hs
  rw [he, Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- The finite polynomial equal to the complete monic character series. -/
noncomputable def lPolynomial [Finite K] (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) : ℂ[X] :=
  ∑ d ∈ Finset.range g.natDegree, Polynomial.monomial d (coefficient g χ d)

theorem lPolynomial_coeff [Finite K] (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (d : ℕ) :
    (lPolynomial g χ).coeff d = if d < g.natDegree then coefficient g χ d else 0 := by
  simp [lPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

theorem lPolynomial_coeff_eq [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (d : ℕ) :
    (lPolynomial g χ).coeff d = coefficient g χ d := by
  rw [lPolynomial_coeff]
  split_ifs with hd
  · rfl
  · exact (coefficient_eq_zero g hg χ hχ d (by omega)).symm

theorem lPolynomial_constantCoeff [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) :
    (lPolynomial g χ).coeff 0 = 1 := by
  rw [lPolynomial_coeff_eq g hg χ hχ, coefficient_zero]

theorem lPolynomial_degree_lt [Finite K] (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) :
    (lPolynomial g χ).degree < (g.natDegree : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro d hd
  rw [lPolynomial_coeff, if_neg (by omega)]

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterSeries.lean` -/

/-!
# The analytic monic character series

The series over all monic polynomials converges absolutely in the elementary
disk `card K * norm z < 1` and agrees there with the finite character polynomial.
-/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
variable {K : Type*} [Field K] [Fintype K]

/-- Monic polynomials, with their degree retained as an explicit summation index. -/
abbrev AllMonic (K : Type*) [Field K] := Σ d : ℕ, MonicDegreeEq K d

/-- A summand of the character generating series. -/
noncomputable def monicTerm (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (z : ℂ) (f : AllMonic K) : ℂ := χ (AdjoinRoot.mk g f.2.1) * z ^ f.1

theorem summable_norm_monicTerm (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Summable (fun f : AllMonic K => ‖monicTerm g χ z f‖) := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  apply (summable_sigma_of_nonneg (fun f => norm_nonneg _)).mpr
  refine ⟨fun d => (hasSum_fintype _).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun d => tsum_nonneg (fun _ => norm_nonneg _))
    (f := fun d : ℕ => ((Fintype.card K : ℝ) * ‖z‖) ^ d)
  · intro d
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _f : MonicDegreeEq K d, ‖z‖ ^ d := by
        apply Finset.sum_le_sum
        intro f _
        simp only [monicTerm, norm_mul, norm_pow]
        exact mul_le_of_le_one_left (by positivity) (character_norm_le_one χ _)
      _ = _ := by simp [card_monic, mul_pow]
  · exact summable_geometric_of_lt_one (by positivity) hz

omit [Fintype K] in
theorem hasSum_coefficient [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ) :
    HasSum (fun d => coefficient g χ d * z ^ d) ((lPolynomial g χ).eval z) := by
  have hfin : ∀ d ∉ Finset.range g.natDegree, coefficient g χ d * z ^ d = 0 := by
    intro d hd
    rw [coefficient_eq_zero g hg χ hχ d (by simpa using hd), zero_mul]
  have hs : HasSum (fun d => coefficient g χ d * z ^ d)
      (∑ d ∈ Finset.range g.natDegree, coefficient g χ d * z ^ d) :=
    hasSum_sum_of_ne_finset_zero hfin
  simpa only [lPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hs

/-- The complete absolutely convergent character series equals its finite polynomial. -/
theorem tsum_monicTerm_eq_lPolynomial (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    (∑' f : AllMonic K, monicTerm g χ z f) = (lPolynomial g χ).eval z := by
  have hs := (summable_norm_monicTerm g hg χ z hz).of_norm
  rw [hs.tsum_sigma]
  have hinner : ∀ d, (∑' f : MonicDegreeEq K d, monicTerm g χ z ⟨d, f⟩) =
      coefficient g χ d * z ^ d := by
    intro d
    rw [tsum_fintype]
    simp only [monicTerm, coefficient, Finset.sum_mul]
  simp_rw [hinner]
  exact (hasSum_coefficient g hg χ hχ z).tsum_eq

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/MonicFactorization.lean` -/

/-!
# Prime factor coordinates on monic polynomials

Unique factorization gives an exact equivalence with finite multisets of
monic irreducibles. This is the indexing change for the Euler product.
-/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K] [DecidableEq K]

abbrev MonicPolynomial (K : Type*) [Field K] := {f : K[X] // f.Monic}
abbrev PrimePolynomial (K : Type*) [Field K] := {f : K[X] // f.Monic ∧ Irreducible f}

/-- Forget the recorded degree; it can be recovered from the polynomial. -/
noncomputable def allMonicEquiv : AllMonic K ≃ MonicPolynomial K where
  toFun f := ⟨f.2.1, f.2.monic⟩
  invFun f := ⟨f.1.natDegree, MonicDegreeEq.mk f.1 f.2 rfl⟩
  left_inv f := by
    rcases f with ⟨d, f⟩
    rcases f with ⟨p, hp⟩
    have hd : p.natDegree = d := MonicDegreeEq.natDegree ⟨p, hp⟩
    subst d
    rfl
  right_inv _ := rfl

/-- The normalized prime factors, with their monicity and irreducibility retained. -/
noncomputable def primeFactors (f : MonicPolynomial K) : Multiset (PrimePolynomial K) := by
  classical
  exact (normalizedFactors f.1).attach.map fun p =>
    ⟨p.1, ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp p.2).2.1,
      ((Polynomial.mem_normalizedFactors_iff f.2.ne_zero).mp p.2).1⟩

theorem primeFactors_map_val (f : MonicPolynomial K) :
    (primeFactors f).map Subtype.val = normalizedFactors f.1 := by
  classical
  simp only [primeFactors, Multiset.map_map, Function.comp_def, Multiset.attach_map_val]

/-- Multiply a finite multiset of prime polynomials. -/
noncomputable def primeProduct (s : Multiset (PrimePolynomial K)) : MonicPolynomial K :=
  ⟨(s.map Subtype.val).prod, Polynomial.monic_multiset_prod_of_monic s Subtype.val
    (fun p _ => p.2.1)⟩

theorem primeProduct_primeFactors (f : MonicPolynomial K) :
    primeProduct (primeFactors f) = f := by
  classical
  apply Subtype.ext
  change ((primeFactors f).map Subtype.val).prod = f.1
  rw [primeFactors_map_val, prod_normalizedFactors_eq f.2.ne_zero, f.2.normalize_eq_self]

theorem primeFactors_primeProduct (s : Multiset (PrimePolynomial K)) :
    primeFactors (primeProduct s) = s := by
  classical
  apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
  rw [primeFactors_map_val]
  change normalizedFactors (s.map Subtype.val).prod = s.map Subtype.val
  rw [normalizedFactors_prod_eq _ (by
    intro p hp
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hp
    exact p.2.2)]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro p _
  exact p.2.1.normalize_eq_self

/-- Exact prime factorization, including the empty multiset representing one. -/
noncomputable def primeFactorizationEquiv : MonicPolynomial K ≃ Multiset (PrimePolynomial K) where
  toFun := primeFactors
  invFun := primeProduct
  left_inv := primeProduct_primeFactors
  right_inv := primeFactors_primeProduct

omit [DecidableEq K] in
/-- Every prime polynomial has positive degree. -/
theorem primePolynomial_degree_pos (p : PrimePolynomial K) : 0 < p.1.natDegree := by
  by_contra h
  have hz : p.1.natDegree = 0 := by omega
  exact p.2.2.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero p.2.1 hz]; exact
    isUnit_one)

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/MultisetEuler.lean` -/

/-!
# An elementary nonvanishing lemma for a free commutative monoid

If the sum of all finite-multiset products is absolutely convergent, it is
nonzero. Finite sieving gives the Euler identity; dominated convergence
removes every nonempty multiset. No analytic continuation is involved.
-/

namespace Elementary.MultisetEuler

open _root_.Filter _root_.Topology
variable {α : Type*} [DecidableEq α]

noncomputable def weight (w : α → ℂ) (s : Multiset α) : ℂ := (s.map w).prod

noncomputable def sievedWeight (w : α → ℂ) (A : Finset α) (s : Multiset α) : ℂ :=
  if ∀ a ∈ A, a ∉ s then weight w s else 0

noncomputable def tailSum (w : α → ℂ) (A : Finset α) : ℂ :=
  ∑' s : Multiset α, sievedWeight w A s

theorem norm_sievedWeight_le (w : α → ℂ) (A : Finset α) (s : Multiset α) :
    ‖sievedWeight w A s‖ ≤ ‖weight w s‖ := by
  unfold sievedWeight
  split_ifs <;> simp

theorem summable_sievedWeight (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) (A : Finset α) :
    Summable (sievedWeight w A) :=
  hw.of_norm_bounded (norm_sievedWeight_le w A)

/-- Consing a fixed element bijects all multisets with those containing it. -/
def consEquiv (a : α) : Multiset α ≃ {s : Multiset α // a ∈ s} where
  toFun s := ⟨a ::ₘ s, Multiset.mem_cons_self _ _⟩
  invFun s := s.1.erase a
  left_inv := Multiset.erase_cons_head a
  right_inv s := Subtype.ext (Multiset.cons_erase s.2)

theorem sievedWeight_cons (w : α → ℂ) (A : Finset α) {a : α} (ha : a ∉ A)
    (s : Multiset α) :
    sievedWeight w A (a ::ₘ s) = w a * sievedWeight w A s := by
  have hc : (∀ b ∈ A, b ∉ a ::ₘ s) ↔ ∀ b ∈ A, b ∉ s := by
    constructor
    · intro h b hb hs
      exact h b hb (Multiset.mem_cons_of_mem hs)
    · intro h b hb
      simp only [Multiset.mem_cons, not_or]
      exact ⟨fun heq => ha (heq ▸ hb), h b hb⟩
  simp only [sievedWeight, hc, weight, Multiset.map_cons, Multiset.prod_cons]
  split_ifs <;> simp

theorem tailSum_insert (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) (A : Finset α)
    {a : α} (ha : a ∉ A) :
    tailSum w (insert a A) = (1 - w a) * tailSum w A := by
  classical
  have hs := summable_sievedWeight w hw A
  have hsplit := (hs.subtype (fun s => a ∈ s)).tsum_add_tsum_compl
    (hs.subtype (fun s => a ∉ s))
  have hmem : (∑' s : {s : Multiset α // a ∈ s}, sievedWeight w A s.1) =
      w a * tailSum w A := by
    rw [← (consEquiv a).tsum_eq]
    simp only [consEquiv, Equiv.coe_fn_mk, sievedWeight_cons w A ha]
    exact tsum_mul_left
  have hnotmem : (∑' s : {s : Multiset α // a ∉ s}, sievedWeight w A s.1) =
      tailSum w (insert a A) := by
    calc
      _ = ∑' s : Multiset α, {s : Multiset α | a ∉ s}.indicator (sievedWeight w A) s :=
        tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro s
        by_cases hsa : a ∈ s
        · simp [Set.indicator, hsa, sievedWeight]
        · simp [Set.indicator, hsa, sievedWeight]
  change (∑' s : {s : Multiset α // a ∈ s}, sievedWeight w A s.1) +
    (∑' s : {s : Multiset α // a ∉ s}, sievedWeight w A s.1) = tailSum w A at hsplit
  rw [hmem, hnotmem] at hsplit
  linear_combination hsplit

/-- Finite Euler factors sieve out every multiset containing one of their indices. -/
theorem finite_euler_identity (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) (A : Finset α) :
    tailSum w A = (∏ a ∈ A, (1 - w a)) * ∑' s : Multiset α, weight w s := by
  induction A using Finset.induction with
  | empty => simp [tailSum, sievedWeight]
  | @insert a A ha ih =>
    rw [tailSum_insert w hw A ha, Finset.prod_insert ha, ih, mul_assoc]

/-- As the sieving set grows, only the empty multiset remains. -/
theorem tendsto_tailSum (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) :
    Tendsto (tailSum w) atTop (𝓝 1) := by
  classical
  have hp : ∀ s : Multiset α, Tendsto (fun A : Finset α => sievedWeight w A s)
      atTop (𝓝 (if s = 0 then (1 : ℂ) else 0)) := by
    intro s
    rcases s.empty_or_exists_mem with rfl | ⟨a, ha⟩
    · simp [sievedWeight, weight]
    · have hs : s ≠ 0 := by intro h; simp [h] at ha
      rw [if_neg hs]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({a} : Finset α)] with A hA
      have hamem : a ∈ A := hA (Finset.mem_singleton_self a)
      simp only [sievedWeight]
      rw [if_neg (fun h => h a hamem ha)]
  have ht := tendsto_tsum_of_dominated_convergence hw hp
    (Filter.Eventually.of_forall (fun A s => norm_sievedWeight_le w A s))
  change Tendsto (fun A => ∑' s : Multiset α, sievedWeight w A s) atTop (𝓝 1)
  simpa only [tsum_ite_eq, if_true] using ht

omit [DecidableEq α] in
/-- Absolute convergence of the multiset expansion forces its sum to be nonzero. -/
theorem tsum_weight_ne_zero (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) :
    (∑' s : Multiset α, weight w s) ≠ 0 := by
  classical
  intro hz
  have hall : ∀ A, tailSum w A = 0 := by
    intro A
    rw [finite_euler_identity w hw A, hz, mul_zero]
  have ht : Tendsto (tailSum w) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact Filter.Eventually.of_forall (fun A => (hall A).symm)
  exact zero_ne_one (tendsto_nhds_unique ht (tendsto_tailSum w hw))

omit [DecidableEq α] in
/-- Absolute convergence over all multisets includes convergence over singleton factors. -/
theorem summable_norm_weight_singleton (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) : Summable (fun a => ‖w a‖) := by
  have hinj : Function.Injective (fun a : α => ({a} : Multiset α)) := by
    intro a b h
    simpa using h
  have h := hw.comp_injective hinj
  simpa only [Function.comp_def, weight, Multiset.map_singleton, Multiset.prod_singleton] using h

omit [DecidableEq α] in
/-- The convergent Euler product is the reciprocal of the multiset expansion. -/
theorem tprod_mul_tsum_eq_one (w : α → ℂ)
    (hw : Summable (fun s : Multiset α => ‖weight w s‖)) :
    (∏' a, (1 - w a)) * (∑' s : Multiset α, weight w s) = 1 := by
  classical
  have hnorm : Summable (fun a => ‖-w a‖) := by
    simpa only [norm_neg] using summable_norm_weight_singleton w hw
  have hp : Multipliable (fun a => 1 - w a) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hnorm
  have hprod := hp.hasProd
  change Tendsto (fun A : Finset α => ∏ a ∈ A, (1 - w a)) atTop
    (𝓝 (∏' a, (1 - w a))) at hprod
  have htail := (tendsto_tailSum w hw).congr'
    (Filter.Eventually.of_forall (finite_euler_identity w hw))
  exact tendsto_nhds_unique (hprod.mul_const _) htail

end Elementary.MultisetEuler

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterNonvanishing.lean` -/

/-!
# Nonvanishing in the elementary disk

Absolute convergence, unique factorization, and finite sieving prove that a
nonprincipal character polynomial has no zero in `card K * norm z < 1`.
-/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def monicWeight (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (z : ℂ) (f : MonicPolynomial K) : ℂ := χ (AdjoinRoot.mk g f.1) * z ^ f.1.natDegree

noncomputable def primeWeight (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (z : ℂ) (p : PrimePolynomial K) : ℂ := χ (AdjoinRoot.mk g p.1) * z ^ p.1.natDegree

omit [DecidableEq K] in
theorem monicWeight_primeProduct (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (z : ℂ) (s : Multiset (PrimePolynomial K)) :
    monicWeight g χ z (primeProduct s) = MultisetEuler.weight (primeWeight g χ z) s := by
  induction s using Multiset.induction with
  | empty => simp [monicWeight, primeProduct, MultisetEuler.weight]
  | cons p s ih =>
    have hdeg : (p.1 * (primeProduct s).1).natDegree =
        p.1.natDegree + (primeProduct s).1.natDegree :=
      Polynomial.natDegree_mul p.2.1.ne_zero (primeProduct s).2.ne_zero
    simp only [monicWeight, primeProduct, MultisetEuler.weight,
      Multiset.map_cons, Multiset.prod_cons]
    change χ (AdjoinRoot.mk g (p.1 * (primeProduct s).1)) *
      z ^ (p.1 * (primeProduct s).1).natDegree =
      primeWeight g χ z p * MultisetEuler.weight (primeWeight g χ z) s
    rw [hdeg, map_mul, map_mul, pow_add, ← ih]
    unfold primeWeight monicWeight
    ring

/-- Reindex the complete monic series by prime multisets. -/
noncomputable def primeMultisetEquiv : Multiset (PrimePolynomial K) ≃ AllMonic K :=
  primeFactorizationEquiv.symm.trans allMonicEquiv.symm

theorem monicTerm_primeMultisetEquiv (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (z : ℂ) (s : Multiset (PrimePolynomial K)) :
    monicTerm g χ z (primeMultisetEquiv s) = MultisetEuler.weight (primeWeight g χ z) s :=
  monicWeight_primeProduct g χ z s

omit [DecidableEq K] in
theorem summable_norm_primeMultisetWeight [Fintype K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Summable (fun s : Multiset (PrimePolynomial K) =>
      ‖MultisetEuler.weight (primeWeight g χ z) s‖) := by
  classical
  have h := (summable_norm_monicTerm g hg χ z hz).comp_injective
    primeMultisetEquiv.injective
  simpa only [Function.comp_def, monicTerm_primeMultisetEquiv] using h

omit [DecidableEq K] in
/-- The character polynomial is nonzero throughout its disk of absolute convergence. -/
theorem lPolynomial_eval_ne_zero [Fintype K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    (lPolynomial g χ).eval z ≠ 0 := by
  classical
  have hsum := primeMultisetEquiv.tsum_eq (monicTerm g χ z)
  simp only [monicTerm_primeMultisetEquiv,
    tsum_monicTerm_eq_lPolynomial g hg χ hχ z hz] at hsum
  rw [← hsum]
  exact MultisetEuler.tsum_weight_ne_zero (primeWeight g χ z)
    (summable_norm_primeMultisetWeight g hg χ z hz)

omit [DecidableEq K] in
/-- Consequently every inverse root has modulus at most the field cardinality. -/
theorem norm_inverseRoot_le_card [Fintype K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (a : ℂ)
    (ha : (lPolynomial g χ).eval a⁻¹ = 0) : ‖a‖ ≤ Fintype.card K := by
  by_contra hbad
  have hlt : (Fintype.card K : ℝ) < ‖a‖ := lt_of_not_ge hbad
  have hpos : 0 < ‖a‖ := (by positivity : (0 : ℝ) ≤ Fintype.card K).trans_lt hlt
  apply lPolynomial_eval_ne_zero g hg χ hχ a⁻¹ _ ha
  rw [norm_inv, ← div_eq_mul_inv]
  exact (div_lt_one hpos).mpr hlt

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterEulerProduct.lean` -/

/-!
# The character Euler product

The product identity follows from finite sieving and absolute convergence.
It is valid for every character; the finite-polynomial identification is
only used for a nonprincipal character.
-/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem eulerProduct_mul_monicSeries (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    (∏' p : PrimePolynomial K, (1 - primeWeight g χ z p)) *
      (∑' f : AllMonic K, monicTerm g χ z f) = 1 := by
  classical
  have h := MultisetEuler.tprod_mul_tsum_eq_one (primeWeight g χ z)
    (summable_norm_primeMultisetWeight g hg χ z hz)
  have hsum := primeMultisetEquiv.tsum_eq (monicTerm g χ z)
  simp only [monicTerm_primeMultisetEquiv] at hsum
  rwa [hsum] at h

omit [DecidableEq K] in
theorem eulerProduct_eq_inv_lPolynomial (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    (∏' p : PrimePolynomial K, (1 - primeWeight g χ z p)) =
      ((lPolynomial g χ).eval z)⁻¹ := by
  have h := eulerProduct_mul_monicSeries g hg χ z hz
  rw [tsum_monicTerm_eq_lPolynomial g hg χ hχ z hz] at h
  exact eq_inv_of_mul_eq_one_left h

omit [DecidableEq K] in
theorem summable_primeWeight (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Summable (primeWeight g χ z) := by
  exact (MultisetEuler.summable_norm_weight_singleton (primeWeight g χ z)
    (summable_norm_primeMultisetWeight g hg χ z hz)).of_norm

omit [DecidableEq K] in
theorem primeWeight_norm_lt_one (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) (p : PrimePolynomial K) :
    ‖primeWeight g χ z p‖ < 1 := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have hcard : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hzlt : ‖z‖ < 1 := (le_mul_of_one_le_left (norm_nonneg z) hcard).trans_lt hz
  calc
    _ ≤ ‖z‖ ^ p.1.natDegree := by
      rw [primeWeight, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (character_norm_le_one χ _)
    _ < 1 := pow_lt_one₀ (norm_nonneg z) hzlt (by
      exact ne_of_gt (primePolynomial_degree_pos p))

omit [DecidableEq K] in
theorem eulerFactor_ne_zero (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) (p : PrimePolynomial K) :
    1 - primeWeight g χ z p ≠ 0 := by
  intro h
  have heq : primeWeight g χ z p = 1 := (sub_eq_zero.mp h).symm
  have hnorm := primeWeight_norm_lt_one g hg χ z hz p
  simp [heq] at hnorm

omit [DecidableEq K] in
/-- The logarithms converge in the disk of absolute convergence. -/
theorem summable_log_eulerFactor (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Summable (fun p : PrimePolynomial K => Complex.log (1 - primeWeight g χ z p)) := by
  simpa only [sub_eq_add_neg] using
    Complex.summable_log_one_add_of_summable (summable_primeWeight g hg χ z hz).neg

omit [DecidableEq K] in
/-- The logarithmic series exponentiates to the reciprocal character polynomial. -/
theorem exp_sum_log_eq_inv_lPolynomial (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Complex.exp (∑' p : PrimePolynomial K, Complex.log (1 - primeWeight g χ z p)) =
      ((lPolynomial g χ).eval z)⁻¹ := by
  rw [Complex.cexp_tsum_eq_tprod (eulerFactor_ne_zero g hg χ z hz)
    (summable_log_eulerFactor g hg χ z hz)]
  exact eulerProduct_eq_inv_lPolynomial g hg χ hχ z hz

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterMomentBounds.lean` -/

/-! Summable degree weights for differentiating the Euler logarithmic series. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem summable_monic_degree_weight (r : ℝ) (hr : 0 ≤ r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun f : AllMonic K => (f.1 : ℝ) * r ^ f.1) := by
  have hgeom : Summable (fun d : ℕ => (d : ℝ) * ((Fintype.card K : ℝ) * r) ^ d) := by
    have hnorm : ‖(Fintype.card K : ℝ) * r‖ < 1 := by
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  apply (summable_sigma_of_nonneg (fun f => by positivity)).mpr
  refine ⟨fun d => (hasSum_fintype _).summable, ?_⟩
  convert hgeom using 1
  funext d
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, card_monic, mul_pow]
  ring

/-- Regard a prime polynomial as a monic polynomial with its degree recorded. -/
noncomputable def primeToAllMonic (p : PrimePolynomial K) : AllMonic K :=
  ⟨p.1.natDegree, MonicDegreeEq.mk p.1 p.2.1 rfl⟩

omit [DecidableEq K] [Fintype K] in
theorem primeToAllMonic_injective : Function.Injective (primeToAllMonic (K := K)) := by
  intro p q hpq
  apply Subtype.ext
  exact congrArg (fun f : AllMonic K => f.2.1) hpq

omit [DecidableEq K] in
theorem summable_prime_degree_weight (r : ℝ) (hr : 0 ≤ r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun p : PrimePolynomial K => (p.1.natDegree : ℝ) * r ^ p.1.natDegree) := by
  have h := (summable_monic_degree_weight (K := K) r hr hqr).comp_injective
    primeToAllMonic_injective
  simpa only [Function.comp_def, primeToAllMonic] using h

omit [DecidableEq K] in
/-- The derivative majorant remains summable on every smaller disk. -/
theorem summable_prime_derivative_weight (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun p : PrimePolynomial K => (p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1)) := by
  have h := (summable_prime_degree_weight (K := K) r hr.le hqr).div_const r
  apply h.congr
  intro p
  have hd : p.1.natDegree = (p.1.natDegree - 1) + 1 := by
    have := primePolynomial_degree_pos p
    omega
  have hpow : r ^ p.1.natDegree = r ^ (p.1.natDegree - 1) * r := by
    nth_rw 1 [hd]
    rw [pow_succ]
  rw [hpow, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne']

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterLogDerivative.lean` -/

/-! Differentiation of the convergent character Euler logarithmic series. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial _root_.Complex
open _root_.Filter _root_.Topology

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def eulerLogDerivative (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) : ℂ :=
  -(χ (AdjoinRoot.mk g p.1) * ((p.1.natDegree : ℂ) * z ^ (p.1.natDegree - 1))) /
    (1 - primeWeight g χ z p)

omit [DecidableEq K] in
theorem hasDerivAt_log_eulerFactor (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (p : PrimePolynomial K) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    HasDerivAt (fun z => Complex.log (1 - primeWeight g χ z p))
      (eulerLogDerivative g χ p z) z := by
  have hslit : 1 - primeWeight g χ z p ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg, norm_neg] using
      Complex.mem_slitPlane_of_norm_lt_one
        (z := -primeWeight g χ z p) (by
          simpa only [norm_neg] using primeWeight_norm_lt_one g hg χ z hz p)
  exact (((hasDerivAt_pow p.1.natDegree z).const_mul
    (χ (AdjoinRoot.mk g p.1))).const_sub 1).clog hslit

omit [DecidableEq K] in
/-- Uniform derivative control on any smaller closed disk. -/
theorem norm_eulerLogDerivative_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (p : PrimePolynomial K)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖eulerLogDerivative g χ p z‖ ≤ 2 * (p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1) := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have htwo : (2 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Fintype.one_lt_card (α := K)
  have hhalf : r < 1 / 2 := by
    have := mul_le_mul_of_nonneg_right htwo hr.le
    nlinarith
  have hrone : r ≤ 1 := by linarith
  have hweight : ‖primeWeight g χ z p‖ ≤ r := by
    calc
      _ ≤ ‖z‖ ^ p.1.natDegree := by
        rw [primeWeight, norm_mul, norm_pow]
        exact mul_le_of_le_one_left (by positivity) (character_norm_le_one χ _)
      _ ≤ r ^ p.1.natDegree := pow_le_pow_left₀ (norm_nonneg _) hz _
      _ ≤ r := by
        have hp : 1 ≤ p.1.natDegree := primePolynomial_degree_pos p
        simpa only [pow_one] using pow_le_pow_of_le_one hr.le hrone hp
  have hden : (1 / 2 : ℝ) ≤ ‖1 - primeWeight g χ z p‖ := by
    have htriangle := norm_sub_norm_le (1 : ℂ) (primeWeight g χ z p)
    simp only [norm_one] at htriangle
    linarith
  have hnum : ‖-(χ (AdjoinRoot.mk g p.1) *
      ((p.1.natDegree : ℂ) * z ^ (p.1.natDegree - 1)))‖ ≤
      (p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1) := by
    simp only [norm_neg, norm_mul, Complex.norm_natCast, norm_pow]
    calc
      _ ≤ 1 * ((p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1)) := by
        apply mul_le_mul (character_norm_le_one χ _)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
        · positivity
        · positivity
      _ = _ := one_mul _
  rw [eulerLogDerivative, norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - primeWeight g χ z p‖)).mpr
  have hmul := mul_le_mul_of_nonneg_left hden
    (by positivity : 0 ≤ 2 * (p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1))
  nlinarith

noncomputable def logEulerSeries (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (z : ℂ) : ℂ :=
  ∑' p : PrimePolynomial K, Complex.log (1 - primeWeight g χ z p)

omit [DecidableEq K] in
theorem summable_eulerLogDerivative (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ ≤ r) :
    Summable (fun p : PrimePolynomial K => eulerLogDerivative g χ p z) := by
  apply ((summable_prime_derivative_weight (K := K) r hr hqr).mul_left 2).of_norm_bounded
  intro p
  simpa only [mul_assoc] using norm_eulerLogDerivative_le g hg χ r hr hqr p z hz

omit [DecidableEq K] in
/-- The logarithmic Euler series may be differentiated throughout every smaller disk. -/
theorem hasDerivAt_logEulerSeries (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    HasDerivAt (logEulerSeries g χ)
      (∑' p : PrimePolynomial K, eulerLogDerivative g χ p z) z := by
  have hs : Summable (fun p : PrimePolynomial K =>
      2 * (p.1.natDegree : ℝ) * r ^ (p.1.natDegree - 1)) := by
    simpa only [mul_assoc] using (summable_prime_derivative_weight (K := K) r hr hqr).mul_left 2
  apply hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (y₀ := (0 : ℂ))
  · intro p y hy
    apply hasDerivAt_log_eulerFactor g hg χ p y
    have hynorm : ‖y‖ < r := by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_left hynorm.le (by positivity)).trans_lt hqr
  · intro p y hy
    apply norm_eulerLogDerivative_le g hg χ r hr hqr p y
    exact (by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hy : ‖y‖ < r).le
  · simpa only [Metric.mem_ball, _root_.dist_self] using hr
  · exact summable_log_eulerFactor g hg χ 0 (by simp)
  · simpa only [Metric.mem_ball, _root_.dist_zero_right] using hz

omit [DecidableEq K] in
/-- The polynomial logarithmic derivative is the negative sum of Euler-factor derivatives. -/
theorem lPolynomial_logDerivative_eq (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    (lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z =
      -(∑' p : PrimePolynomial K, eulerLogDerivative g χ p z) := by
  have hsmall : (Fintype.card K : ℝ) * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr
  have hlog := hasDerivAt_logEulerSeries g hg χ r hr hqr z hz
  have hpoly := (lPolynomial g χ).hasDerivAt z
  have hproduct := hlog.cexp.mul hpoly
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hz)
  have heq : (fun w => Complex.exp (logEulerSeries g χ w) * (lPolynomial g χ).eval w) =ᶠ[𝓝 z]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [hball] with w hw
    have hwnorm : ‖w‖ < r := by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hw
    have hwsmall : (Fintype.card K : ℝ) * ‖w‖ < 1 :=
      (mul_le_mul_of_nonneg_left hwnorm.le (by positivity)).trans_lt hqr
    rw [logEulerSeries, exp_sum_log_eq_inv_lPolynomial g hg χ hχ w hwsmall]
    exact inv_mul_cancel₀ (lPolynomial_eval_ne_zero g hg χ hχ w hwsmall)
  have hzero := hproduct.unique ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq heq)
  have hfactor : Complex.exp (logEulerSeries g χ z) *
      ((∑' p : PrimePolynomial K, eulerLogDerivative g χ p z) * (lPolynomial g χ).eval z +
        (lPolynomial g χ).derivative.eval z) = 0 := by
    linear_combination hzero
  have hinside := (mul_eq_zero.mp hfactor).resolve_left (Complex.exp_ne_zero _)
  apply (div_eq_iff (lPolynomial_eval_ne_zero g hg χ hχ z hsmall)).mpr
  linear_combination hinside

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PolynomialZeta.lean` -/

/-! The elementary zeta series of the polynomial ring. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
open _root_.Filter _root_.Topology

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] [Fintype K] in
theorem trivial_modulus_character (f : K[X]) :
    (1 : MulChar (AdjoinRoot (1 : K[X])) ℂ) (AdjoinRoot.mk 1 f) = 1 := by
  have heq : AdjoinRoot.mk (1 : K[X]) f = 1 := by
    rw [← map_one (AdjoinRoot.mk (1 : K[X])), AdjoinRoot.mk_eq_mk]
    exact one_dvd _
  rw [heq, map_one]

omit [DecidableEq K] in
theorem polynomial_zeta_series (z : ℂ) (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    (∑' f : AllMonic K, monicTerm 1 1 z f) = (1 - (Fintype.card K : ℂ) * z)⁻¹ := by
  have hs := (summable_norm_monicTerm (1 : K[X]) monic_one 1 z hz).of_norm
  rw [hs.tsum_sigma]
  have hin : ∀ d, (∑' f : MonicDegreeEq K d, monicTerm 1 1 z ⟨d, f⟩) =
      ((Fintype.card K : ℂ) * z) ^ d := by
    intro d
    rw [tsum_fintype]
    simp [monicTerm, trivial_modulus_character, card_monic, mul_pow]
  simp_rw [hin]
  exact (hasSum_geometric_of_norm_lt_one (by
    simpa only [norm_mul, Complex.norm_natCast] using hz)).tsum_eq

omit [DecidableEq K] in
theorem exp_logEulerSeries_zeta (z : ℂ) (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    Complex.exp (logEulerSeries (1 : K[X]) 1 z) = 1 - (Fintype.card K : ℂ) * z := by
  have heuler := eulerProduct_mul_monicSeries (1 : K[X]) monic_one 1 z hz
  rw [polynomial_zeta_series z hz] at heuler
  rw [logEulerSeries, Complex.cexp_tsum_eq_tprod
    (eulerFactor_ne_zero (1 : K[X]) monic_one 1 z hz)
    (summable_log_eulerFactor (1 : K[X]) monic_one 1 z hz)]
  have hne : 1 - (Fintype.card K : ℂ) * z ≠ 0 := by
    intro h
    have heq : (Fintype.card K : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    have hn : ‖(Fintype.card K : ℂ) * z‖ < 1 := by
      simpa only [norm_mul, Complex.norm_natCast] using hz
    simp [heq] at hn
  calc
    _ = ((∏' p : PrimePolynomial K, (1 - primeWeight 1 1 z p)) *
          (1 - (Fintype.card K : ℂ) * z)⁻¹) * (1 - (Fintype.card K : ℂ) * z) := by
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    _ = _ := by rw [heuler, one_mul]

omit [DecidableEq K] in
/-- The logarithmic derivative of the zeta Euler product is explicit. -/
theorem zeta_logDerivative (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    (∑' p : PrimePolynomial K, eulerLogDerivative 1 1 p z) =
      -(Fintype.card K : ℂ) / (1 - (Fintype.card K : ℂ) * z) := by
  have hsmall : (Fintype.card K : ℝ) * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr
  have hlog := (hasDerivAt_logEulerSeries (1 : K[X]) monic_one 1 r hr hqr z hz).cexp
  have hlinear := ((hasDerivAt_id z).const_mul (Fintype.card K : ℂ)).const_sub 1
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hz)
  have heq : (fun w => Complex.exp (logEulerSeries (1 : K[X]) 1 w)) =ᶠ[𝓝 z]
      (fun w => 1 - (Fintype.card K : ℂ) * w) := by
    filter_upwards [hball] with w hw
    apply exp_logEulerSeries_zeta
    have hwnorm : ‖w‖ < r := by simpa only [Metric.mem_ball, _root_.dist_zero_right] using hw
    exact (mul_le_mul_of_nonneg_left hwnorm.le (by positivity)).trans_lt hqr
  have hder := hlog.unique (hlinear.congr_of_eventuallyEq heq)
  rw [exp_logEulerSeries_zeta z hsmall] at hder
  have hne : 1 - (Fintype.card K : ℂ) * z ≠ 0 := by
    rw [← exp_logEulerSeries_zeta z hsmall]
    exact Complex.exp_ne_zero _
  apply (eq_div_iff hne).mpr
  simpa only [mul_one, mul_comm] using hder

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/ElementaryBounds.lean` -/

/-!
# Explicit elementary estimates for Erdős problem 157

The real-part bound below is the elementary disk estimate used in the
zero-free-region argument. It does not invoke a Riemann hypothesis or a
finite-field point-count theorem.
-/

namespace Elementary

/-- The two possible polynomial coincidences cannot both fail at large levels. -/
theorem scale_contradiction (a b : ℝ) (ha : 400 ≤ a) (hb : b ≤ a)
    (hprod : (b - 4) ^ 2 ≤ (7 / 20 : ℝ) * ((a + 2) ^ 2 + (b + 5) ^ 2))
    (hsingle : (a - 1) ^ 2 - (b + 7) ^ 2 ≤ (7 / 20 : ℝ) * (a + 2) ^ 2) :
    False := by
  have hupper : b ^ 2 ≤ (7 / 13 : ℝ) * a ^ 2 + 20 * a := by nlinarith
  have hlower : (13 / 20 : ℝ) * a ^ 2 - 18 * a ≤ b ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  have hquad : 400 * a ≤ a ^ 2 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]
  nlinarith

namespace ElementaryCharacterBound

/-- The positivity identity underlying the elementary Euler-product argument. -/
theorem character_positivity {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
  have hs : w.re * w.re + w.im * w.im ≤ 1 := by
    have hnorm : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    simpa only [Complex.sq_norm, Complex.normSq_apply] using hnorm
  simp only [pow_two, Complex.mul_re]
  nlinarith [sq_nonneg (w.re + 1)]

/-- One inverse root's contribution to `z L'(z) / L(z)`. -/
noncomputable def contribution (w : ℂ) : ℂ := -w / (1 - w)

/-- Every nonsingular point in the closed unit disk contributes at most one half. -/
theorem contribution_re_le_half {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    (contribution w).re ≤ 1 / 2 := by
  have hden : 0 < Complex.normSq (1 - w) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hs : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  simp only [contribution, Complex.div_re, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  rw [← add_div, div_le_iff₀ hden]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, zero_sub] at hs ⊢
  nlinarith

/-- The numerical contradiction giving an explicit elementary zero-free radius. -/
theorem inverse_root_numeric_contradiction (H u v : ℝ) (hH : 0 < H)
    (hu : u = 10 * H - 1) (hv : 100 * H / 11 - 1 ≤ v)
    (hpositive : 0 ≤ 3 * u - 4 * v + (5 * H - 9) / 2) : False := by
  nlinarith

/-- The test radius is inside the unit disk and bounded away from zero. -/
theorem test_radius_bounds {H : ℝ} (hH : 1 ≤ H) :
    0 < 1 - 1 / (10 * H) ∧ 1 - 1 / (10 * H) < 1 := by
  have hden : 0 < 10 * H := by positivity
  have hfrac : 0 < 1 / (10 * H) := one_div_pos.mpr hden
  have hsmall : 1 / (10 * H) < 1 := (div_lt_one hden).mpr (by linarith)
  constructor <;> linarith

/-- An inverse root too close to the boundary contradicts Euler-product positivity. -/
theorem normalized_root_numeric_contradiction (H y : ℝ) (hH : 1 ≤ H)
    (hylo : (1 - 1 / (100 * H)) * (1 - 1 / (10 * H)) ≤ y)
    (hyhi : y < 1)
    (hpositive : 0 ≤ 3 * ((1 - 1 / (10 * H)) / (1 - (1 - 1 / (10 * H)))) -
      4 * (y / (1 - y)) + (5 * H - 9) / 2) : False := by
  have hH0 : 0 < H := by linarith
  have hu : (1 - 1 / (10 * H)) / (1 - (1 - 1 / (10 * H))) = 10 * H - 1 := by
    field_simp
    ring
  have hlo : 1 - 11 / (100 * H) ≤ y := by
    have hcalc : (1 - 1 / (100 * H)) * (1 - 1 / (10 * H)) =
        1 - 11 / (100 * H) + 1 / (1000 * H ^ 2) := by ring
    rw [hcalc] at hylo
    have : 0 ≤ 1 / (1000 * H ^ 2) := by positivity
    linarith
  have hv : 100 * H / 11 - 1 ≤ y / (1 - y) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - y)).mpr
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 100 * H)
    have hcancel : 100 * H * (11 / (100 * H)) = 11 :=
      mul_div_cancel₀ 11 (by positivity)
    nlinarith
  exact inverse_root_numeric_contradiction H _ _ hH0 hu hv hpositive

end ElementaryCharacterBound
end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/EulerPositivity.lean` -/

/-! Positivity of the Euler-factor combination used in the zero-free region. -/

namespace Elementary.ElementaryCharacterBound

theorem hasSum_geometric_succ {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => w ^ (n + 1)) (w / (1 - w)) := by
  simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hw).mul_left w

/-- A geometric average preserves the elementary character positivity identity. -/
theorem geometric_character_positivity (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1)
    (a : ℂ) (ha : ‖a‖ ≤ 1) :
    0 ≤ 3 * (t / (1 - t)) + 4 * (((t : ℂ) * a) / (1 - (t : ℂ) * a)).re +
      (((t : ℂ) * a ^ 2) / (1 - (t : ℂ) * a ^ 2)).re := by
  have htC : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg ht] using ht1
  have hta : ‖(t : ℂ) * a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht ha).trans_lt ht1
  have hta2 : ‖(t : ℂ) * a ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht (pow_le_one₀ (norm_nonneg _) ha)).trans_lt ht1
  have hs := (((hasSum_geometric_succ htC).mul_left 3).add
    ((hasSum_geometric_succ hta).mul_left 4)).add (hasSum_geometric_succ hta2)
  have hre := hs.map Complex.reCLM Complex.reCLM.continuous
  have hterm : ∀ n : ℕ,
      0 ≤ (3 * (t : ℂ) ^ (n + 1) + 4 * ((t : ℂ) * a) ^ (n + 1) +
        ((t : ℂ) * a ^ 2) ^ (n + 1)).re := by
    intro n
    have han : ‖a ^ (n + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha
    have h := mul_nonneg (pow_nonneg ht (n + 1)) (character_positivity han)
    have hp : (a ^ 2) ^ (n + 1) = (a ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (n + 1)]
    simp only [mul_pow, hp, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, sub_zero] at ⊢
    nlinarith
  have hnonneg := HasSum.nonneg hterm hre
  simpa only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.ofReal_re] using hnonneg

end Elementary.ElementaryCharacterBound

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterRootBound.lean` -/

/-!
# An elementary zero-free-region criterion

The criterion isolates exactly the Euler-product positivity inequality which
must be supplied by the polynomial character sums. All estimates for the
inverse roots themselves are proved here by elementary complex algebra.
-/

namespace Elementary.ElementaryCharacterBound

/-- The real logarithmic derivative associated to a finite list of inverse roots. -/
noncomputable def rootSum {m : ℕ} (α : Fin m → ℂ) (z : ℂ) : ℝ :=
  ∑ i, (contribution (α i * z)).re

theorem contribution_mul_le_half {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) :
    (contribution (a * z)).re ≤ 1 / 2 := by
  have hnorm : ‖a * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt hz
  apply contribution_re_le_half hnorm.le
  intro heq
  simp [heq] at hnorm

theorem rootSum_le {m : ℕ} (α : Fin m → ℂ) (hα : ∀ i, ‖α i‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) : rootSum α z ≤ (m : ℝ) / 2 := by
  calc
    _ ≤ ∑ _i : Fin m, (1 / 2 : ℝ) :=
      Finset.sum_le_sum (fun i _ => contribution_mul_le_half (hα i) hz)
    _ = _ := by simp; ring

/-- Isolate the inverse root pointing directly towards the test point. -/
theorem rootSum_le_distinguished {m : ℕ} (α : Fin m → ℂ)
    (hα : ∀ i, ‖α i‖ ≤ 1) (j : Fin m) {z : ℂ} (hz : ‖z‖ < 1)
    {y : ℝ} (hreal : α j * z = (y : ℂ)) :
    rootSum α z ≤ -y / (1 - y) + ((m : ℝ) - 1) / 2 := by
  classical
  have hrest : (∑ i ∈ Finset.univ.erase j, (contribution (α i * z)).re) ≤
      ((m : ℝ) - 1) / 2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, (1 / 2 : ℝ) :=
        Finset.sum_le_sum (fun i _ => contribution_mul_le_half (hα i) hz)
      _ = _ := by
        have hm : 1 ≤ m := by have := j.isLt; omega
        simp [Finset.card_erase_of_mem, Nat.cast_sub hm]
        ring
  have hdist : (contribution (α j * z)).re = -y / (1 - y) := by
    rw [hreal]
    rw [contribution, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
  unfold rootSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hdist]
  linarith

/-- Square the phase without changing the radius. -/
noncomputable def squaredPhase (z : ℂ) : ℂ := z ^ 2 / (‖z‖ : ℂ)

theorem norm_squaredPhase (z : ℂ) : ‖squaredPhase z‖ = ‖z‖ := by
  rw [squaredPhase, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z)]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp

/-- Positivity of `3 + 4 cos θ + cos 2θ` gives a quantitative root gap.
The roots are normalized by the field cardinality, so the ambient disk has radius one. -/
theorem norm_root_lt_of_euler_positivity {m n H : ℕ} (hH : 1 ≤ H)
    (α : Fin m → ℂ) (β : Fin n → ℂ)
    (hm : m + 1 ≤ H) (hn : n + 1 ≤ H)
    (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hpositive : ∀ z : ℂ, ‖z‖ < 1 →
      0 ≤ 3 * (‖z‖ / (1 - ‖z‖)) + 4 * rootSum α z + rootSum β (squaredPhase z))
    (j : Fin m) : ‖α j‖ < 1 - 1 / (100 * (H : ℝ)) := by
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  let x : ℝ := 1 - 1 / (10 * (H : ℝ))
  obtain ⟨hxpos, hxlt⟩ := test_radius_bounds hHreal
  change 0 < x at hxpos
  change x < 1 at hxlt
  by_contra hbad
  have hrlo : 1 - 1 / (100 * (H : ℝ)) ≤ ‖α j‖ := le_of_not_gt hbad
  have hrpos : 0 < ‖α j‖ := by
    have hfrac : 1 / (100 * (H : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hane : α j ≠ 0 := norm_pos_iff.mp hrpos
  let z : ℂ := ((‖α j‖ * x : ℝ) : ℂ) / α j
  have hznorm : ‖z‖ = x := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hrpos hxpos)]
    exact mul_div_cancel_left₀ x hrpos.ne'
  have hz : ‖z‖ < 1 := hznorm ▸ hxlt
  have hreal : α j * z = ((‖α j‖ * x : ℝ) : ℂ) := mul_div_cancel₀ _ hane
  have hfirst := rootSum_le_distinguished α hα j hz hreal
  rw [neg_div] at hfirst
  have hsecond := rootSum_le β hβ (z := squaredPhase z) (by rwa [norm_squaredPhase])
  have hpos := hpositive z hz
  rw [hznorm] at hpos
  have hmreal : (m : ℝ) + 1 ≤ H := by exact_mod_cast hm
  have hnreal : (n : ℝ) + 1 ≤ H := by exact_mod_cast hn
  have hylo : (1 - 1 / (100 * (H : ℝ))) * x ≤ ‖α j‖ * x :=
    mul_le_mul_of_nonneg_right hrlo hxpos.le
  have hyhi : ‖α j‖ * x < 1 :=
    (mul_le_of_le_one_left hxpos.le (hα j)).trans_lt hxlt
  apply normalized_root_numeric_contradiction (H : ℝ) (‖α j‖ * x) hHreal hylo hyhi
  change 0 ≤ 3 * (x / (1 - x)) - 4 * (‖α j‖ * x / (1 - ‖α j‖ * x)) +
    (5 * (H : ℝ) - 9) / 2
  nlinarith

/-- The root gap gives an explicit exponentially decaying power-sum error. -/
theorem norm_rootPowerSum_le {m H : ℕ} (hH : 1 ≤ H) (α : Fin m → ℂ)
    (hα : ∀ i, ‖α i‖ ≤ 1 - 1 / (100 * (H : ℝ))) (d : ℕ) :
    ‖∑ i, α i ^ d‖ ≤ (m : ℝ) * Real.exp (-(d : ℝ) / (100 * (H : ℝ))) := by
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hden : (0 : ℝ) < 100 * H := by positivity
  have hfrac : 1 / (100 * (H : ℝ)) ≤ 1 :=
    (div_le_one hden).mpr (by linarith)
  have hrho : 0 ≤ 1 - 1 / (100 * (H : ℝ)) := by linarith
  have hpow : (1 - 1 / (100 * (H : ℝ))) ^ d ≤
      Real.exp (-(d : ℝ) / (100 * (H : ℝ))) := by
    calc
      _ ≤ (Real.exp (-(1 / (100 * (H : ℝ))))) ^ d :=
        pow_le_pow_left₀ hrho (Real.one_sub_le_exp_neg _) d
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ ∑ i, ‖α i ^ d‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, (1 - 1 / (100 * (H : ℝ))) ^ d := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hα i) d
    _ = (m : ℝ) * (1 - 1 / (100 * (H : ℝ))) ^ d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end Elementary.ElementaryCharacterBound

/-! ### Upstream module `ErdosProblems/Erdos157/EulerPrimeTerms.lean` -/

/-! Prime-factor terms in the logarithmic derivative. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def primeEulerTerm (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) : ℂ :=
  (p.1.natDegree : ℂ) * (primeWeight g χ z p / (1 - primeWeight g χ z p))

omit [DecidableEq K] [Fintype K] in
theorem primeEulerTerm_eq_logDerivative (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) :
    primeEulerTerm g χ p z = -z * eulerLogDerivative g χ p z := by
  have hd : p.1.natDegree = (p.1.natDegree - 1) + 1 := by
    have := primePolynomial_degree_pos p
    omega
  have hpow : z ^ p.1.natDegree = z ^ (p.1.natDegree - 1) * z := by
    nth_rw 1 [hd]
    rw [pow_succ]
  unfold primeEulerTerm eulerLogDerivative
  unfold primeWeight
  rw [hpow]
  ring

omit [DecidableEq K] in
theorem summable_primeEulerTerm (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ ≤ r) :
    Summable (fun p : PrimePolynomial K => primeEulerTerm g χ p z) := by
  simpa only [primeEulerTerm_eq_logDerivative] using
    (summable_eulerLogDerivative g hg χ r hr hqr z hz).mul_left (-z)

omit [DecidableEq K] in
theorem sum_primeEulerTerm (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    (∑' p : PrimePolynomial K, primeEulerTerm g χ p z) =
      z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z) := by
  simp_rw [primeEulerTerm_eq_logDerivative]
  rw [tsum_mul_left, lPolynomial_logDerivative_eq g hg χ hχ r hr hqr z hz]
  ring

omit [DecidableEq K] in
theorem sum_zeta_primeEulerTerm (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    (∑' p : PrimePolynomial K, primeEulerTerm 1 1 p z) =
      (Fintype.card K : ℂ) * z / (1 - (Fintype.card K : ℂ) * z) := by
  simp_rw [primeEulerTerm_eq_logDerivative]
  rw [tsum_mul_left, zeta_logDerivative r hr hqr z hz]
  ring

omit [DecidableEq K] [Fintype K] in
theorem primeWeight_zeta (p : PrimePolynomial K) (z : ℂ) :
    primeWeight 1 1 z p = z ^ p.1.natDegree := by
  simp only [primeWeight, trivial_modulus_character, one_mul]

/-- Normalize the phase of a nonzero argument and apply a character to it. -/
noncomputable def characterPhase (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) : ℂ :=
  χ (AdjoinRoot.mk g p.1) * (z / (‖z‖ : ℂ)) ^ p.1.natDegree

omit [DecidableEq K] [Fintype K] in
theorem characterPhase_norm_le [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (p : PrimePolynomial K) (z : ℂ)
    (hz : z ≠ 0) : ‖characterPhase g χ p z‖ ≤ 1 := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have hphase : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  rw [characterPhase, norm_mul, norm_pow, hphase, one_pow, mul_one]
  exact character_norm_le_one χ _

omit [DecidableEq K] [Fintype K] in
theorem radius_mul_characterPhase (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) (hz : z ≠ 0) :
    ((‖z‖ ^ p.1.natDegree : ℝ) : ℂ) * characterPhase g χ p z = primeWeight g χ z p := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  unfold characterPhase primeWeight
  rw [Complex.ofReal_pow, div_pow]
  field_simp

omit [DecidableEq K] [Fintype K] in
theorem radius_mul_characterPhase_sq (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (p : PrimePolynomial K) (z : ℂ) (hz : z ≠ 0) :
    ((‖z‖ ^ p.1.natDegree : ℝ) : ℂ) * characterPhase g χ p z ^ 2 =
      primeWeight g (χ ^ 2) (ElementaryCharacterBound.squaredPhase z) p := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  have hcancel : (‖z‖ : ℂ) ^ p.1.natDegree * ((‖z‖ : ℂ)⁻¹) ^ p.1.natDegree = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hnorm, one_pow]
  unfold characterPhase primeWeight ElementaryCharacterBound.squaredPhase
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [Complex.ofReal_pow, mul_pow, div_pow, div_pow]
  field_simp [hnorm]
  linear_combination -(χ (AdjoinRoot.mk g p.1) ^ 2 * z ^ (p.1.natDegree * 2)) * hcancel

omit [DecidableEq K] [Fintype K] in
/-- Each prime contributes a nonnegative amount to the `3,4,1` combination. -/
theorem primeEulerTerm_positivity [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (p : PrimePolynomial K) (z : ℂ) (hz : ‖z‖ < 1) :
    0 ≤ 3 * (primeEulerTerm 1 1 p (‖z‖ : ℂ)).re +
      4 * (primeEulerTerm g χ p z).re +
      (primeEulerTerm g (χ ^ 2) p (ElementaryCharacterBound.squaredPhase z)).re := by
  by_cases hz0 : z = 0
  · subst z
    have hd : p.1.natDegree ≠ 0 := ne_of_gt (primePolynomial_degree_pos p)
    simp [primeEulerTerm, primeWeight, hd, ElementaryCharacterBound.squaredPhase]
  have ht : ‖z‖ ^ p.1.natDegree < 1 :=
    pow_lt_one₀ (norm_nonneg z) hz (ne_of_gt (primePolynomial_degree_pos p))
  have h := ElementaryCharacterBound.geometric_character_positivity
    (‖z‖ ^ p.1.natDegree) (by positivity) ht (characterPhase g χ p z)
    (characterPhase_norm_le g hg χ p z hz0)
  rw [radius_mul_characterPhase g χ p z hz0,
    radius_mul_characterPhase_sq g χ p z hz0] at h
  have hmul := mul_nonneg (show (0 : ℝ) ≤ p.1.natDegree by positivity) h
  have hre : (((‖z‖ ^ p.1.natDegree : ℝ) : ℂ) /
      (1 - ((‖z‖ ^ p.1.natDegree : ℝ) : ℂ))).re =
      ‖z‖ ^ p.1.natDegree / (1 - ‖z‖ ^ p.1.natDegree) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  simp only [primeEulerTerm, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  rw [primeWeight_zeta, ← Complex.ofReal_pow, hre]
  nlinarith

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimePowerSeries.lean` -/

/-! Weighted prime-power coefficients of the polynomial logarithmic derivative. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def primePowerDegree (i : PrimePolynomial K × ℕ) : ℕ := i.1.1.natDegree * (i.2 + 1)

noncomputable def primePowerWeight (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ)
    (i : PrimePolynomial K × ℕ) : ℂ :=
  (i.1.1.natDegree : ℂ) * χ (AdjoinRoot.mk g i.1.1) ^ (i.2 + 1)

noncomputable def primePowerCoefficient (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  gradedCoefficient primePowerDegree (primePowerWeight g χ) n

theorem hasSum_real_geometric_succ (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun k : ℕ => t ^ (k + 1)) (t / (1 - t)) := by
  have h := (hasSum_geometric_of_lt_one ht ht1).mul_left t
  simpa only [pow_succ', div_eq_mul_inv] using h

omit [DecidableEq K] in
theorem summable_primePower_majorant (r : ℝ) (hr : 0 ≤ r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun i : PrimePolynomial K × ℕ =>
      (i.1.1.natDegree : ℝ) * (r ^ i.1.1.natDegree) ^ (i.2 + 1)) := by
  have htwo : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hrhalf : r < 1 / 2 := by
    have := mul_le_mul_of_nonneg_right htwo hr
    linarith
  have hrone : r < 1 := by linarith
  have hp : ∀ p : PrimePolynomial K, r ^ p.1.natDegree ≤ r := by
    intro p
    exact pow_le_of_le_one hr hrone.le (ne_of_gt (primePolynomial_degree_pos p))
  have hp_lt : ∀ p : PrimePolynomial K, r ^ p.1.natDegree < 1 :=
    fun p => (hp p).trans_lt hrone
  apply (summable_prod_of_nonneg (fun i => by positivity)).mpr
  refine ⟨?_, ?_⟩
  · intro p
    have hs : Summable (fun k : ℕ => (r ^ p.1.natDegree) ^ (k + 1)) :=
      (hasSum_real_geometric_succ _ (by positivity) (hp_lt p)).summable
    exact hs.mul_left (p.1.natDegree : ℝ)
  · apply Summable.of_nonneg_of_le (fun p => tsum_nonneg (fun _ => by positivity))
      (f := fun p : PrimePolynomial K => 2 * ((p.1.natDegree : ℝ) * r ^ p.1.natDegree))
    · intro p
      have hgeom : (∑' k : ℕ, (r ^ p.1.natDegree) ^ (k + 1)) =
          r ^ p.1.natDegree / (1 - r ^ p.1.natDegree) :=
        (hasSum_real_geometric_succ _ (by positivity) (hp_lt p)).tsum_eq
      dsimp only at ⊢
      rw [tsum_mul_left, hgeom, ← mul_div_assoc]
      apply (div_le_iff₀ (by linarith [hp_lt p] : 0 < 1 - r ^ p.1.natDegree)).mpr
      have hden : (1 / 2 : ℝ) ≤ 1 - r ^ p.1.natDegree := by linarith [hp p]
      have hmul := mul_le_mul_of_nonneg_left hden
        (by positivity : 0 ≤ 2 * ((p.1.natDegree : ℝ) * r ^ p.1.natDegree))
      nlinarith
    · exact (summable_prime_degree_weight (K := K) r hr hqr).mul_left 2

omit [DecidableEq K] in
theorem summable_norm_primePowerWeight (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun i : PrimePolynomial K × ℕ =>
      ‖primePowerWeight g χ i‖ * r ^ primePowerDegree i) := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  apply Summable.of_nonneg_of_le (fun i => by positivity)
    (f := fun i : PrimePolynomial K × ℕ =>
      (i.1.1.natDegree : ℝ) * (r ^ i.1.1.natDegree) ^ (i.2 + 1))
  · intro i
    rw [primePowerWeight, norm_mul, Complex.norm_natCast, norm_pow, primePowerDegree, pow_mul]
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (character_norm_le_one χ _))
    · positivity
  · exact summable_primePower_majorant r hr hqr

omit [DecidableEq K] in
theorem summable_norm_primePowerCoefficient (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) :
    Summable (fun n => ‖primePowerCoefficient g χ n‖ * r ^ n) := by
  exact summable_gradedCoefficient primePowerDegree (primePowerWeight g χ) r hr
    (summable_norm_primePowerWeight g hg χ r hr.le hqr)

omit [DecidableEq K] in
theorem hasSum_primePowerTerm (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (p : PrimePolynomial K) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    HasSum (fun k : ℕ => primePowerWeight g χ (p, k) * z ^ primePowerDegree (p, k))
      (primeEulerTerm g χ p z) := by
  have h := (ElementaryCharacterBound.hasSum_geometric_succ
    (primeWeight_norm_lt_one g hg χ z hz p)).mul_left (p.1.natDegree : ℂ)
  apply h.congr_fun
  intro k
  simp only [primePowerWeight, primePowerDegree, primeWeight, mul_pow, pow_mul]
  ring

omit [DecidableEq K] in
theorem hasSum_primePowerCoefficient (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun n => primePowerCoefficient g χ n * z ^ n)
      (z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z)) := by
  have hsmall : (Fintype.card K : ℝ) * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr
  have habs := summable_norm_primePowerWeight g hg χ ‖z‖ (norm_nonneg z) hsmall
  have hs :
      Summable (fun i : PrimePolynomial K × ℕ => primePowerWeight g χ i * z ^ primePowerDegree
    i) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow] using habs
  have htotal : (∑' i : PrimePolynomial K × ℕ, primePowerWeight g χ i * z ^ primePowerDegree i) =
      z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z) := by
    rw [hs.tsum_prod]
    simp_rw [(hasSum_primePowerTerm g hg χ _ z hsmall).tsum_eq]
    exact sum_primeEulerTerm g hg χ hχ r hr hqr z hz
  have h := hasSum_gradedCoefficient primePowerDegree (primePowerWeight g χ) r hr
    (summable_norm_primePowerWeight g hg χ r hr.le hqr) z hz.le
  rwa [htotal] at h

omit [DecidableEq K] in
/-- The principal zeta specialization, whose logarithmic derivative is rational. -/
theorem hasSum_zeta_primePowerCoefficient (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun n => primePowerCoefficient (1 : K[X]) 1 n * z ^ n)
      ((Fintype.card K : ℂ) * z / (1 - (Fintype.card K : ℂ) * z)) := by
  have hsmall : (Fintype.card K : ℝ) * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr
  have habs := summable_norm_primePowerWeight (1 : K[X]) monic_one 1 ‖z‖ (norm_nonneg z) hsmall
  have hs :
      Summable (fun i : PrimePolynomial K × ℕ => primePowerWeight 1 1 i * z ^ primePowerDegree
    i) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow] using habs
  have htotal : (∑' i : PrimePolynomial K × ℕ, primePowerWeight 1 1 i * z ^ primePowerDegree i) =
      (Fintype.card K : ℂ) * z / (1 - (Fintype.card K : ℂ) * z) := by
    rw [hs.tsum_prod]
    simp_rw [(hasSum_primePowerTerm (1 : K[X]) monic_one 1 _ z hsmall).tsum_eq]
    exact sum_zeta_primeEulerTerm r hr hqr z hz
  have h := hasSum_gradedCoefficient primePowerDegree (primePowerWeight (1 : K[X]) 1) r hr
    (summable_norm_primePowerWeight (1 : K[X]) monic_one 1 r hr.le hqr) z hz.le
  rwa [htotal] at h

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PolynomialInverseRoots.lean` -/

/-! Indexed inverse roots and their logarithmic-derivative formula. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
/-- Index roots with multiplicity, using the finite list supplied by the multiset. -/
noncomputable def rootAt (p : ℂ[X]) : Fin p.roots.toList.length → ℂ := p.roots.toList.get

noncomputable def inverseRootAt (p : ℂ[X]) (i : Fin p.roots.toList.length) : ℂ := (rootAt p i)⁻¹

theorem rootAt_mem (p : ℂ[X]) (i : Fin p.roots.toList.length) : rootAt p i ∈ p.roots := by
  exact Multiset.mem_toList.mp (List.get_mem _ _)

theorem sum_rootAt (p : ℂ[X]) (f : ℂ → ℂ) :
    (∑ i, f (rootAt p i)) = (p.roots.map f).sum := by
  rw [← List.sum_ofFn]
  have hlist : List.ofFn (fun i => f (rootAt p i)) = p.roots.toList.map f := by
    change List.ofFn (f ∘ p.roots.toList.get) = p.roots.toList.map f
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hlist]
  simp

theorem rootAt_ne_zero (p : ℂ[X]) (hp : p.coeff 0 = 1)
    (i : Fin p.roots.toList.length) : rootAt p i ≠ 0 := by
  have hpne : p ≠ 0 := by intro h; simp [h] at hp
  have hr := (Polynomial.mem_roots hpne).mp (rootAt_mem p i)
  intro hz
  have heval : p.eval (rootAt p i) = 0 := hr
  rw [hz] at heval
  have hzero : p.eval 0 = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
  rw [hzero, hp] at heval
  exact one_ne_zero heval

theorem contribution_inverse_mul (a z : ℂ) (ha : a ≠ 0) :
    ElementaryCharacterBound.contribution (a⁻¹ * z) = z / (z - a) := by
  by_cases hza : z = a
  · simp [hza, ElementaryCharacterBound.contribution, ha]
  have hden : 1 - a⁻¹ * z ≠ 0 := by
    intro h
    have heq : a = z := by
      have hm := congrArg (fun w : ℂ => a * w) h
      apply sub_eq_zero.mp
      simpa [mul_sub, mul_assoc, ha] using hm
    exact hza heq.symm
  unfold ElementaryCharacterBound.contribution
  apply (div_eq_div_iff hden (sub_ne_zero.mpr hza)).mpr
  field_simp
  ring

/-- The polynomial logarithmic derivative in inverse-root coordinates. -/
theorem inverseRoots_logDerivative (p : ℂ[X]) (hp : p.coeff 0 = 1)
    (z : ℂ) (hz : p.eval z ≠ 0) :
    z * (p.derivative.eval z / p.eval z) =
      ∑ i, ElementaryCharacterBound.contribution (inverseRootAt p i * z) := by
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz, ← sum_rootAt]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inverseRootAt, contribution_inverse_mul _ _ (rootAt_ne_zero p hp i)]
  ring

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem lPolynomial_inverseRoot_norm_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1)
    (i : Fin (lPolynomial g χ).roots.toList.length) :
    ‖inverseRootAt (lPolynomial g χ) i‖ ≤ Fintype.card K := by
  apply norm_inverseRoot_le_card g hg χ hχ
  simp only [inverseRootAt, inv_inv]
  apply (Polynomial.mem_roots ?_).mp (rootAt_mem _ i)
  intro heq
  have hconstant := lPolynomial_constantCoeff g hg χ hχ
  simp [heq] at hconstant

omit [DecidableEq K] [Fintype K] in
theorem lPolynomial_root_count_lt [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) :
    (lPolynomial g χ).roots.toList.length < g.natDegree := by
  have hpne : lPolynomial g χ ≠ 0 := by
    intro h
    have hc := lPolynomial_constantCoeff g hg χ hχ
    simp [h] at hc
  have hdeg := (Polynomial.natDegree_lt_iff_degree_lt hpne).mpr (lPolynomial_degree_lt g χ)
  simpa only [Multiset.length_toList] using (Polynomial.card_roots' (lPolynomial g χ)).trans_lt hdeg

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/InverseRootSeries.lean` -/

/-! The inverse-root power sums as coefficients of the logarithmic derivative. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial ElementaryCharacterBound
noncomputable def rootPowerCoefficient {m : ℕ} (α : Fin m → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else -(∑ i, α i ^ n)

theorem hasSum_rootPowerCoefficient {m : ℕ} (α : Fin m → ℂ) (z : ℂ)
    (hα : ∀ i, ‖α i * z‖ < 1) :
    HasSum (fun n => rootPowerCoefficient α n * z ^ n)
      (∑ i, contribution (α i * z)) := by
  have hi : ∀ i : Fin m, HasSum (fun n : ℕ => -((α i * z) ^ (n + 1)))
      (contribution (α i * z)) := by
    intro i
    simpa only [contribution, neg_div] using (hasSum_geometric_succ (hα i)).neg
  have hs : HasSum (fun n : ℕ => ∑ i, -((α i * z) ^ (n + 1)))
      (∑ i, contribution (α i * z)) := hasSum_sum (fun i _ => hi i)
  have hshift : HasSum (fun n : ℕ => rootPowerCoefficient α (n + 1) * z ^ (n + 1))
      (∑ i, contribution (α i * z)) := by
    apply hs.congr_fun
    intro n
    simp [rootPowerCoefficient, mul_pow, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  apply (hasSum_nat_add_iff' 1).mp
  simpa [rootPowerCoefficient] using hshift

theorem summable_norm_rootPowerCoefficient {m : ℕ} (α : Fin m → ℂ)
    (r : ℝ) (hr : 0 ≤ r) (hα : ∀ i, ‖α i‖ * r < 1) :
    Summable (fun n => ‖rootPowerCoefficient α n‖ * r ^ n) := by
  have hs : Summable (fun n : ℕ => ∑ i, (‖α i‖ * r) ^ n) :=
    summable_sum (fun i _ => summable_geometric_of_lt_one (by positivity) (hα i))
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (g := fun n => ‖rootPowerCoefficient α n‖ * r ^ n)
    (f := fun n : ℕ => ∑ i, (‖α i‖ * r) ^ n)
  · intro n
    by_cases hn : n = 0
    · simp [rootPowerCoefficient, hn]
    · rw [rootPowerCoefficient, if_neg hn, norm_neg]
      calc
        _ ≤ (∑ i, ‖α i ^ n‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
        _ = _ := by simp [Finset.sum_mul, norm_pow, mul_pow]
  · exact hs

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem hasSum_lPolynomial_rootPowerCoefficient (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (Fintype.card K : ℝ) * ‖z‖ < 1) :
    HasSum (fun n => rootPowerCoefficient (inverseRootAt (lPolynomial g χ)) n * z ^ n)
      (z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z)) := by
  rw [inverseRoots_logDerivative (lPolynomial g χ) (lPolynomial_constantCoeff g hg χ hχ) z
    (lPolynomial_eval_ne_zero g hg χ hχ z hz)]
  apply hasSum_rootPowerCoefficient
  intro i
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (lPolynomial_inverseRoot_norm_le g hg χ hχ i)
    (norm_nonneg z)).trans_lt hz

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterPositivity.lean` -/

/-! The full Euler logarithmic-derivative positivity inequality. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
open ElementaryCharacterBound

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem hasSum_re_primeEulerTerm (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun p : PrimePolynomial K => (primeEulerTerm g χ p z).re)
      (z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z)).re := by
  have h := (summable_primeEulerTerm g hg χ r hr hqr z hz.le).hasSum.map
    Complex.reCLM Complex.reCLM.continuous
  simpa only [Function.comp_def, Complex.reCLM_apply,
    sum_primeEulerTerm g hg χ hχ r hr hqr z hz] using h

omit [DecidableEq K] in
theorem hasSum_re_zeta_primeEulerTerm (r : ℝ) (hr : 0 < r)
    (hqr : (Fintype.card K : ℝ) * r < 1) (t : ℝ) (ht : 0 ≤ t) (htr : t < r) :
    HasSum (fun p : PrimePolynomial K => (primeEulerTerm 1 1 p (t : ℂ)).re)
      ((Fintype.card K : ℝ) * t / (1 - (Fintype.card K : ℝ) * t)) := by
  have htC : ‖(t : ℂ)‖ < r := by simpa [Complex.norm_real, abs_of_nonneg ht] using htr
  have h := (summable_primeEulerTerm (1 : K[X]) monic_one 1 r hr hqr (t : ℂ) htC.le).hasSum.map
    Complex.reCLM Complex.reCLM.continuous
  rw [sum_zeta_primeEulerTerm r hr hqr (t : ℂ) htC] at h
  have hreal : (((Fintype.card K : ℂ) * (t : ℂ)) /
      (1 - (Fintype.card K : ℂ) * (t : ℂ))).re =
      (Fintype.card K : ℝ) * t / (1 - (Fintype.card K : ℝ) * t) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa only [Function.comp_def, Complex.reCLM_apply, hreal] using h

omit [DecidableEq K] in
/-- The elementary positivity inequality for a character and its square. -/
theorem euler_logDerivative_positivity (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1)
    (r : ℝ) (hr : 0 < r) (hqr : (Fintype.card K : ℝ) * r < 1)
    (z : ℂ) (hz : ‖z‖ < r) :
    0 ≤ 3 * ((Fintype.card K : ℝ) * ‖z‖ / (1 - (Fintype.card K : ℝ) * ‖z‖)) +
      4 * (z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z)).re +
      (squaredPhase z * ((lPolynomial g (χ ^ 2)).derivative.eval (squaredPhase z) /
        (lPolynomial g (χ ^ 2)).eval (squaredPhase z))).re := by
  have hw : ‖squaredPhase z‖ < r := by rwa [norm_squaredPhase]
  have h0 := hasSum_re_zeta_primeEulerTerm (K := K) r hr hqr ‖z‖ (norm_nonneg z) hz
  have h1 := hasSum_re_primeEulerTerm g hg χ hχ r hr hqr z hz
  have h2 := hasSum_re_primeEulerTerm g hg (χ ^ 2) hχ2 r hr hqr (squaredPhase z) hw
  have hs := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  have hcard : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hrone : r < 1 := (le_mul_of_one_le_left hr.le hcard).trans_lt hqr
  exact HasSum.nonneg (fun p => primeEulerTerm_positivity g hg χ p z (hz.trans hrone)) hs

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterZeroFree.lean` -/

/-! An explicit elementary zero-free region for polynomial characters. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial ElementaryCharacterBound

theorem rootSum_div {m : ℕ} (α : Fin m → ℂ) (q : ℝ) (z : ℂ) :
    rootSum (fun i => α i / (q : ℂ)) z = rootSum α (z / (q : ℂ)) := by
  unfold rootSum
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  ring

theorem rootSum_inverseRootAt (p : ℂ[X]) (hp : p.coeff 0 = 1)
    (z : ℂ) (hz : p.eval z ≠ 0) :
    rootSum (inverseRootAt p) z = (z * (p.derivative.eval z / p.eval z)).re := by
  have h := congrArg Complex.re (inverseRoots_logDerivative p hp z hz)
  simpa only [Complex.re_sum, rootSum] using h.symm

theorem squaredPhase_div_pos (z : ℂ) (q : ℝ) (hq : 0 < q) :
    squaredPhase (z / (q : ℂ)) = squaredPhase z / (q : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, squaredPhase]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hnC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  unfold squaredPhase
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, Complex.ofReal_div]
  field_simp

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
/-- The elementary inverse-root bound for a character with nonprincipal square. -/
theorem norm_inverseRoot_lt_explicit (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1)
    (j : Fin (lPolynomial g χ).roots.toList.length) :
    ‖inverseRootAt (lPolynomial g χ) j‖ <
      (Fintype.card K : ℝ) * (1 - 1 / (100 * (g.natDegree : ℝ))) := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := K)
  let p := lPolynomial g χ
  let p2 := lPolynomial g (χ ^ 2)
  let α := fun i => inverseRootAt p i / (q : ℂ)
  let β := fun i => inverseRootAt p2 i / (q : ℂ)
  have hm := lPolynomial_root_count_lt g hg χ hχ
  have hn := lPolynomial_root_count_lt g hg (χ ^ 2) hχ2
  have hH : 1 ≤ g.natDegree := by omega
  have hα : ∀ i, ‖α i‖ ≤ 1 := by
    intro i
    dsimp only [α]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact (div_le_one hq).mpr (lPolynomial_inverseRoot_norm_le g hg χ hχ i)
  have hβ : ∀ i, ‖β i‖ ≤ 1 := by
    intro i
    dsimp only [β]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact (div_le_one hq).mpr (lPolynomial_inverseRoot_norm_le g hg (χ ^ 2) hχ2 i)
  have hpositive : ∀ z : ℂ, ‖z‖ < 1 →
      0 ≤ 3 * (‖z‖ / (1 - ‖z‖)) + 4 * rootSum α z + rootSum β (squaredPhase z) := by
    intro z hz
    have hscale : q * ‖z / (q : ℂ)‖ = ‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      exact mul_div_cancel₀ _ hq.ne'
    have hsmall : q * ‖z / (q : ℂ)‖ < 1 := by rwa [hscale]
    have hlt : ‖z / (q : ℂ)‖ < 1 / q :=
      (lt_div_iff₀ hq).mpr (by simpa only [mul_comm] using hsmall)
    obtain ⟨r, hrz, hrq⟩ := exists_between hlt
    have hr : 0 < r := (norm_nonneg _).trans_lt hrz
    have hqr : (Fintype.card K : ℝ) * r < 1 := by
      have := (lt_div_iff₀ hq).mp hrq
      simpa only [q, mul_comm] using this
    have hfirst : rootSum α z =
        ((z / (q : ℂ)) * (p.derivative.eval (z / (q : ℂ)) / p.eval (z / (q : ℂ)))).re := by
      rw [show rootSum α z = rootSum (inverseRootAt p) (z / (q : ℂ)) from rootSum_div _ q z]
      exact rootSum_inverseRootAt p (lPolynomial_constantCoeff g hg χ hχ) _
        (lPolynomial_eval_ne_zero g hg χ hχ _ hsmall)
    have hsecond : rootSum β (squaredPhase z) =
        (squaredPhase (z / (q : ℂ)) *
          (p2.derivative.eval (squaredPhase (z / (q : ℂ))) /
            p2.eval (squaredPhase (z / (q : ℂ))))).re := by
      rw [show rootSum β (squaredPhase z) =
          rootSum (inverseRootAt p2) (squaredPhase z / (q : ℂ)) from rootSum_div _ q _]
      rw [← squaredPhase_div_pos z q hq]
      apply rootSum_inverseRootAt p2 (lPolynomial_constantCoeff g hg (χ ^ 2) hχ2)
      apply lPolynomial_eval_ne_zero g hg (χ ^ 2) hχ2
      rwa [norm_squaredPhase]
    have h := euler_logDerivative_positivity g hg χ hχ hχ2 r hr hqr (z / (q : ℂ)) hrz
    change 0 ≤ 3 * (q * ‖z / (q : ℂ)‖ / (1 - q * ‖z / (q : ℂ)‖)) +
      4 * ((z / (q : ℂ)) * (p.derivative.eval (z / (q : ℂ)) / p.eval (z / (q : ℂ)))).re +
      (squaredPhase (z / (q : ℂ)) *
        (p2.derivative.eval (squaredPhase (z / (q : ℂ))) /
          p2.eval (squaredPhase (z / (q : ℂ))))).re at h
    rwa [hscale, ← hfirst, ← hsecond] at h
  have hroot := norm_root_lt_of_euler_positivity hH α β
    (by dsimp only [p]; omega) (by dsimp only [p2]; omega) hα hβ hpositive j
  dsimp only [α] at hroot
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at hroot
  have := (div_lt_iff₀ hq).mp hroot
  simpa only [p, q, mul_comm] using this

omit [DecidableEq K] in
/-- Explicit power-sum error term, using only the elementary zero-free region. -/
theorem norm_inverseRoot_powerSum_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (d : ℕ) :
    ‖∑ j, inverseRootAt (lPolynomial g χ) j ^ d‖ ≤
      (g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ d *
        Real.exp (-(d : ℝ) / (100 * (g.natDegree : ℝ))) := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let p := lPolynomial g χ
  let α := fun j => inverseRootAt p j / (q : ℂ)
  have hm := lPolynomial_root_count_lt g hg χ hχ
  have hH : 1 ≤ g.natDegree := by omega
  have hα : ∀ j, ‖α j‖ ≤ 1 - 1 / (100 * (g.natDegree : ℝ)) := by
    intro j
    dsimp only [α]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    apply (div_le_iff₀ hq).mpr
    have h := (norm_inverseRoot_lt_explicit g hg χ hχ hχ2 j).le
    simpa only [q, mul_comm] using h
  have hbound := norm_rootPowerSum_le hH α hα d
  have hsum : (∑ j, inverseRootAt p j ^ d) = (q : ℂ) ^ d * ∑ j, α j ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [α]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hqC)]
  have hmreal : (p.roots.toList.length : ℝ) ≤ g.natDegree := by exact_mod_cast hm.le
  change ‖∑ j, inverseRootAt p j ^ d‖ ≤ _
  rw [hsum, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  calc
    _ ≤ q ^ d * ((p.roots.toList.length : ℝ) *
        Real.exp (-(d : ℝ) / (100 * (g.natDegree : ℝ)))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ q ^ d * ((g.natDegree : ℝ) *
        Real.exp (-(d : ℝ) / (100 * (g.natDegree : ℝ)))) := by
      gcongr
    _ = _ := by dsimp only [q]; ring

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimePowerEstimate.lean` -/

/-! The elementary quantitative estimate for weighted prime-power sums. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] [Fintype K] in
/-- The prime-power and inverse-root expansions have identical scalar coefficients. -/
theorem primePowerCoefficient_eq_rootPowerCoefficient [Finite K] (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (n : ℕ) :
    primePowerCoefficient g χ n = rootPowerCoefficient (inverseRootAt (lPolynomial g χ)) n := by
  let : Fintype K := Fintype.ofFinite _
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  let r : ℝ := 1 / (2 * q)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hqr : q * r < 1 := by
    have heq : q * r = 1 / 2 := by dsimp only [r]; field_simp
    rw [heq]
    norm_num
  let f := fun z : ℂ => z * ((lPolynomial g χ).derivative.eval z / (lPolynomial g χ).eval z)
  have ha := summable_norm_primePowerCoefficient g hg χ r hr hqr
  have hb := summable_norm_rootPowerCoefficient (inverseRootAt (lPolynomial g χ)) r hr.le
    (fun i => (mul_le_mul_of_nonneg_right (lPolynomial_inverseRoot_norm_le g hg χ hχ i)
      hr.le).trans_lt hqr)
  have heq := scalar_coefficients_eq (primePowerCoefficient g χ)
    (rootPowerCoefficient (inverseRootAt (lPolynomial g χ))) f r hr ha hb
    (fun z hz => hasSum_primePowerCoefficient g hg χ hχ r hr hqr z hz)
    (fun z hz => hasSum_lPolynomial_rootPowerCoefficient g hg χ hχ z
      ((mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr))
  exact congrFun heq n

omit [DecidableEq K] in
/-- Quantitative cancellation in each positive-degree weighted prime-power sum. -/
theorem norm_primePowerCoefficient_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1)
    (n : ℕ) (hn : 0 < n) :
    ‖primePowerCoefficient g χ n‖ ≤
      (g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ n *
        Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ))) := by
  rw [primePowerCoefficient_eq_rootPowerCoefficient g hg χ hχ,
    rootPowerCoefficient, if_neg hn.ne', norm_neg]
  exact norm_inverseRoot_powerSum_le g hg χ hχ hχ2 n

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeDegreeCounts.lean` -/

/-! Finite degree classes and a coarse count of proper prime powers. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable (K : Type*) [Field K] [DecidableEq K]

abbrev PrimeDegree (n : ℕ) := {p : MonicDegreeEq K n // Irreducible p.1}

noncomputable instance primeDegreeFintype [Fintype K] (n : ℕ) : Fintype (PrimeDegree K n) :=
  Fintype.ofFinite _

def primeDegreeToPrime {n : ℕ} (p : PrimeDegree K n) : PrimePolynomial K :=
  ⟨p.1.1, p.1.monic, p.2⟩

omit [DecidableEq K] in
theorem primeDegreeToPrime_natDegree {n : ℕ} (p : PrimeDegree K n) :
    (primeDegreeToPrime K p).1.natDegree = n := p.1.natDegree

omit [DecidableEq K] in
theorem card_primeDegree_le [Fintype K] (n : ℕ) :
    Fintype.card (PrimeDegree K n) ≤ Fintype.card K ^ n := by
  exact (Fintype.card_subtype_le (fun p : MonicDegreeEq K n => Irreducible p.1)).trans_eq
    (card_monic n)

abbrev PrimesAtMost (N : ℕ) := Σ d : Fin (N + 1), PrimeDegree K d.1

omit [DecidableEq K] in
theorem card_primesAtMost_le [Fintype K] (N : ℕ) :
    Fintype.card (PrimesAtMost K N) ≤ (N + 1) * Fintype.card K ^ N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _d : Fin (N + 1), Fintype.card K ^ N := by
      apply Finset.sum_le_sum
      intro d _
      exact (card_primeDegree_le K d.1).trans
        (Nat.pow_le_pow_right (Fintype.card_pos (α := K)) (by omega))
    _ = _ := by simp

def primeToBounded (N : ℕ) (p : PrimePolynomial K) (hp : p.1.natDegree ≤ N) : PrimesAtMost K N :=
  ⟨⟨p.1.natDegree, by omega⟩, ⟨MonicDegreeEq.mk p.1 p.2.1 rfl, p.2.2⟩⟩

variable {K}

abbrev PrimePowerFiber (n : ℕ) := {i : PrimePolynomial K × ℕ // primePowerDegree i = n}
abbrev ProperPrimePowerFiber (n : ℕ) := {i : PrimePowerFiber (K := K) n // 0 < i.1.2}

omit [DecidableEq K] in
theorem primePowerFiber_degree_le {n : ℕ} (i : PrimePowerFiber (K := K) n) :
    i.1.1.1.natDegree ≤ n := by
  have h := Nat.mul_le_mul_left i.1.1.1.natDegree (by omega : 1 ≤ i.1.2 + 1)
  simpa only [Nat.mul_one, ← i.2, primePowerDegree] using h

omit [DecidableEq K] in
theorem properPrimePowerFiber_degree_le {n : ℕ} (i : ProperPrimePowerFiber (K := K) n) :
    i.1.1.1.1.natDegree ≤ n / 2 := by
  have h := Nat.mul_le_mul_left i.1.1.1.1.natDegree (by have := i.2; omega : 2 ≤ i.1.1.2 + 1)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  simpa only [← i.1.2, primePowerDegree] using h

omit [DecidableEq K] in
/-- Once the prime and total degree are fixed, the exponent is unique. -/
theorem primePowerFiber_prime_injective (n : ℕ) :
    Function.Injective (fun i : PrimePowerFiber (K := K) n => i.1.1) := by
  intro i j hij
  change i.1.1 = j.1.1 at hij
  apply Subtype.ext
  apply Prod.ext hij
  have hi : i.1.1.1.natDegree * (i.1.2 + 1) = n := i.2
  have hj : j.1.1.1.natDegree * (j.1.2 + 1) = n := j.2
  have hdegree := congrArg (fun p : PrimePolynomial K => p.1.natDegree) hij
  rw [hdegree] at hi
  have hd : j.1.1.1.natDegree ≠ 0 := ne_of_gt (primePolynomial_degree_pos j.1.1)
  have heq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (hi.trans hj.symm)
  omega

noncomputable instance primePowerFiberFintype [Fintype K] (n : ℕ) :
    Fintype (PrimePowerFiber (K := K) n) := by
  let f : PrimePowerFiber (K := K) n → PrimesAtMost K n :=
    fun i => primeToBounded K n i.1.1 (primePowerFiber_degree_le i)
  have hf : Function.Injective f := by
    intro i j h
    apply primePowerFiber_prime_injective n
    apply Subtype.ext
    exact congrArg (fun p : PrimesAtMost K n => p.2.1.1) h
  let : Finite (PrimePowerFiber (K := K) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

noncomputable instance properPrimePowerFiberFintype [Fintype K] (n : ℕ) :
    Fintype (ProperPrimePowerFiber (K := K) n) := Fintype.ofFinite _

omit [DecidableEq K] in
theorem card_properPrimePowerFiber_le [Fintype K] (n : ℕ) :
    Fintype.card (ProperPrimePowerFiber (K := K) n) ≤
      (n / 2 + 1) * Fintype.card K ^ (n / 2) := by
  let f : ProperPrimePowerFiber (K := K) n → PrimesAtMost K (n / 2) :=
    fun i => primeToBounded K (n / 2) i.1.1.1 (properPrimePowerFiber_degree_le i)
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply primePowerFiber_prime_injective n
    apply Subtype.ext
    exact congrArg (fun p : PrimesAtMost K (n / 2) => p.2.1.1) h
  exact (Fintype.card_le_of_injective f hf).trans (card_primesAtMost_le K (n / 2))

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/ProperPrimePowers.lean` -/

/-! Separating ordinary primes from the proper prime-power contribution. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def primeCharacterSum (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ p : PrimeDegree K n, χ (AdjoinRoot.mk g p.1.1)

noncomputable def properPrimePowerSum (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ i : ProperPrimePowerFiber (K := K) n, primePowerWeight g χ i.1.1

/-- The exponent-one fiber is exactly the ordinary primes of the target degree. -/
noncomputable def primeDegreeEquivExponentOne (n : ℕ) :
    PrimeDegree K n ≃ {i : PrimePowerFiber (K := K) n // i.1.2 = 0} where
  toFun p := ⟨⟨(primeDegreeToPrime K p, 0), by
    simpa only [primePowerDegree, zero_add, mul_one] using primeDegreeToPrime_natDegree K p⟩, rfl⟩
  invFun i := ⟨MonicDegreeEq.mk i.1.1.1.1 i.1.1.1.2.1 (by
    have h := i.1.2
    have hk := i.2
    simpa only [primePowerDegree, hk, zero_add, mul_one] using h), i.1.1.1.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact i.2.symm

omit [DecidableEq K] in
theorem sum_exponentOne (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    (∑ i : {i : PrimePowerFiber (K := K) n // i.1.2 = 0}, primePowerWeight g χ i.1.1) =
      (n : ℂ) * primeCharacterSum g χ n := by
  have h := Equiv.sum_comp (primeDegreeEquivExponentOne (K := K) n)
    (fun i => primePowerWeight g χ i.1.1)
  rw [← h]
  simp only [primeDegreeEquivExponentOne, Equiv.coe_fn_mk, primePowerWeight,
    zero_add, pow_one, primeDegreeToPrime, primeCharacterSum, MonicDegreeEq.natDegree,
    Finset.mul_sum]

omit [DecidableEq K] in
theorem primePowerCoefficient_split (g : K[X]) (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    primePowerCoefficient g χ n = (n : ℂ) * primeCharacterSum g χ n +
      properPrimePowerSum g χ n := by
  classical
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : PrimePowerFiber (K := K) n => i.1.2 = 0)
    (fun i => primePowerWeight g χ i.1)
  let e : {i : PrimePowerFiber (K := K) n // ¬i.1.2 = 0} ≃ ProperPrimePowerFiber (K := K) n :=
    Equiv.subtypeEquivRight (fun i => Nat.pos_iff_ne_zero.symm)
  have he := Equiv.sum_comp e (fun i => primePowerWeight g χ i.1.1)
  rw [sum_exponentOne] at hsplit
  have hproper :
      (∑ i : {i : PrimePowerFiber (K := K) n // ¬i.1.2 = 0}, primePowerWeight g χ i.1.1) =
      properPrimePowerSum g χ n := by
    calc
      _ = ∑ i : {i : PrimePowerFiber (K := K) n // ¬i.1.2 = 0},
          primePowerWeight g χ (e i).1.1 := by
        apply Finset.sum_congr rfl
        intro i _
        rfl
      _ = _ := he
  rw [hproper] at hsplit
  change (∑' i : PrimePowerFiber (K := K) n, primePowerWeight g χ i.1) = _
  rw [tsum_fintype]
  exact hsplit.symm

omit [DecidableEq K] in
theorem norm_properPrimePowerSum_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    ‖properPrimePowerSum g χ n‖ ≤
      (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2) := by
  classical
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have hterm : ∀ i : ProperPrimePowerFiber (K := K) n, ‖primePowerWeight g χ i.1.1‖ ≤ n := by
    intro i
    rw [primePowerWeight, norm_mul, Complex.norm_natCast, norm_pow]
    calc
      _ ≤ (i.1.1.1.1.natDegree : ℝ) :=
        mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg _) (character_norm_le_one χ _))
      _ ≤ _ := by exact_mod_cast primePowerFiber_degree_le i.1
  calc
    _ ≤ ∑ i : ProperPrimePowerFiber (K := K) n, ‖primePowerWeight g χ i.1.1‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ProperPrimePowerFiber (K := K) n, (n : ℝ) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Fintype.card (ProperPrimePowerFiber (K := K) n) : ℝ) * n := by simp
    _ ≤ (((n / 2 + 1) * Fintype.card K ^ (n / 2) : ℕ) : ℝ) * n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_properPrimePowerFiber_le (K := K) n
    _ = _ := by push_cast; ring

omit [DecidableEq K] in
/-- Removing higher powers leaves an explicit nonprincipal prime-character bound. -/
theorem norm_nat_mul_primeCharacterSum_le (g : K[X]) (hg : g.Monic)
    (χ : MulChar (AdjoinRoot g) ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1)
    (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * ‖primeCharacterSum g χ n‖ ≤
      (g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ n *
        Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ))) +
      (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2) := by
  have heq : (n : ℂ) * primeCharacterSum g χ n =
      primePowerCoefficient g χ n - properPrimePowerSum g χ n := by
    rw [primePowerCoefficient_split]
    ring
  calc
    _ = ‖(n : ℂ) * primeCharacterSum g χ n‖ := by rw [norm_mul, Complex.norm_natCast]
    _ = ‖primePowerCoefficient g χ n - properPrimePowerSum g χ n‖ := congrArg norm heq
    _ ≤ ‖primePowerCoefficient g χ n‖ + ‖properPrimePowerSum g χ n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (norm_primePowerCoefficient_le g hg χ hχ hχ2 n hn)
      (norm_properPrimePowerSum_le g hg χ n)

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimePolynomialEstimate.lean` -/

/-! Elementary estimates for monic prime polynomials. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
open ElementaryCharacterBound

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
/-- The polynomial zeta function has weighted prime-power coefficient `q^n`. -/
theorem zeta_primePowerCoefficient (n : ℕ) (hn : 0 < n) :
    primePowerCoefficient (1 : K[X]) 1 n = (Fintype.card K : ℂ) ^ n := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  let r : ℝ := 1 / (2 * q)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hqr : q * r < 1 := by
    have heq : q * r = 1 / 2 := by dsimp only [r]; field_simp
    rw [heq]
    norm_num
  let α : Fin 1 → ℂ := fun _ => (Fintype.card K : ℂ)
  let b : ℕ → ℂ := fun n => -rootPowerCoefficient α n
  let f : ℂ → ℂ := fun z => (Fintype.card K : ℂ) * z / (1 - (Fintype.card K : ℂ) * z)
  have ha := summable_norm_primePowerCoefficient (1 : K[X]) monic_one 1 r hr hqr
  have hb : Summable (fun n => ‖b n‖ * r ^ n) := by
    have h := summable_norm_rootPowerCoefficient α r hr.le (fun i => by
      simpa only [α, Complex.norm_natCast, q] using hqr)
    simpa only [b, norm_neg] using h
  have hfb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => b n * z ^ n) (f z) := by
    intro z hz
    have hsmall : (Fintype.card K : ℝ) * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_lt hqr
    have h := (hasSum_rootPowerCoefficient α z (fun i => by
      simpa only [α, norm_mul, Complex.norm_natCast] using hsmall)).neg
    have hs : HasSum (fun n => b n * z ^ n) (-(∑ i, contribution (α i * z))) := by
      apply h.congr_fun
      intro d
      exact neg_mul _ _
    simpa only [f, α, Fin.sum_univ_one, contribution, neg_div, neg_neg] using hs
  have heq := scalar_coefficients_eq (primePowerCoefficient (1 : K[X]) 1) b f r hr ha hb
    (fun z hz => hasSum_zeta_primePowerCoefficient r hr hqr z hz) hfb
  simpa only [b, rootPowerCoefficient, if_neg hn.ne', neg_neg, α, Fin.sum_univ_one] using congrFun
    heq n

omit [DecidableEq K] in
theorem zeta_primeCharacterSum (n : ℕ) :
    primeCharacterSum (1 : K[X]) 1 n = Fintype.card (PrimeDegree K n) := by
  simp [primeCharacterSum, trivial_modulus_character]

omit [DecidableEq K] in
/-- A coarse explicit prime polynomial theorem, sufficient for the construction. -/
theorem abs_primeDegree_count_error_le (n : ℕ) (hn : 0 < n) :
    |(n : ℝ) * Fintype.card (PrimeDegree K n) - (Fintype.card K : ℝ) ^ n| ≤
      (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2) := by
  have h := primePowerCoefficient_split (1 : K[X]) 1 n
  rw [zeta_primePowerCoefficient n hn, zeta_primeCharacterSum] at h
  have heq : (n : ℂ) * Fintype.card (PrimeDegree K n) - (Fintype.card K : ℂ) ^ n =
      -properPrimePowerSum (1 : K[X]) 1 n := by
    linear_combination -h
  have hnorm := norm_properPrimePowerSum_le (1 : K[X]) monic_one 1 n
  rw [← norm_neg, ← heq] at hnorm
  have hcast : ((n : ℂ) * Fintype.card (PrimeDegree K n) - (Fintype.card K : ℂ) ^ n) =
      (((n : ℝ) * Fintype.card (PrimeDegree K n) - (Fintype.card K : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/CharacterOrthogonality.lean` -/

/-! Finite character orthogonality and a uniform fiber-count estimate. -/

namespace Elementary.PolynomialCharacters

variable {R : Type*} [CommMonoid R] [Finite R]

noncomputable instance complexCharacterFintype : Fintype (MulChar R ℂ) :=
  Fintype.ofFinite _

instance complexExponentCastNeZero :
    NeZero ((Monoid.exponent Rˣ : ℕ) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩

theorem complexCharacter_card : Fintype.card (MulChar R ℂ) = Nat.card Rˣ := by
  rw [← Nat.card_eq_fintype_card]
  exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ

theorem sum_characters_eq_zero {x : R} (hx : x ≠ 1) :
    ∑ χ : MulChar R ℂ, χ x = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hx
  refine eq_zero_of_mul_eq_self_left hχ₀ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ₀) _ _ (fun _ => rfl)

theorem sum_characters [DecidableEq R] (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Nat.card Rˣ : ℂ) else 0 := by
  classical
  split_ifs with hx
  · subst x
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      complexCharacter_card]
  · exact sum_characters_eq_zero hx

omit [Finite R] in
theorem unit_ratio_eq_one_iff (x : R) (u : Rˣ) :
    (↑u⁻¹ : R) * x = 1 ↔ x = ↑u := by
  constructor
  · intro h
    have hm := congrArg (fun y : R => (u : R) * y) h
    simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      mul_one] using hm
  · rintro rfl
    exact u.inv_mul

/-- Fourier inversion for the fiber of any finite family over a unit. -/
theorem character_fiber_identity {A : Type*} [Fintype A] (x : A → R) (u : Rˣ) :
    ∑ χ : MulChar R ℂ, χ (↑u⁻¹ : R) * ∑ a, χ (x a) =
      (Nat.card Rˣ : ℂ) * (Nat.card {a // x a = ↑u} : ℂ) := by
  classical
  simp_rw [Finset.mul_sum, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_characters, unit_ratio_eq_one_iff]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun a => x a = ↑u) _ (by simp)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [mul_comm]

/-- A bound for all nonprincipal character sums controls every unit fiber. -/
theorem character_fiber_error_le {A : Type*} [Fintype A] (x : A → R)
    (hx : ∀ a, IsUnit (x a)) (u : Rˣ) (c E : ℝ) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hbound : ∀ χ : MulChar R ℂ, χ ≠ 1 → c * ‖∑ a, χ (x a)‖ ≤ E) :
    |c * ((Nat.card Rˣ : ℝ) * Nat.card {a // x a = ↑u} - Fintype.card A)| ≤
      (Nat.card Rˣ : ℝ) * E := by
  classical
  let F : MulChar R ℂ → ℂ := fun χ => χ (↑u⁻¹ : R) * ∑ a, χ (x a)
  let S : Finset (MulChar R ℂ) := Finset.univ.erase 1
  have hprincipal : F 1 = Fintype.card A := by
    simp only [F, MulChar.one_apply_coe, one_mul]
    simp only [MulChar.one_apply (hx _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hsum : (∑ χ ∈ S, F χ) =
      (Nat.card Rˣ : ℂ) * Nat.card {a // x a = ↑u} - Fintype.card A := by
    have h := Finset.sum_erase_add Finset.univ F (Finset.mem_univ (1 : MulChar R ℂ))
    rw [hprincipal, character_fiber_identity x u] at h
    exact eq_sub_of_add_eq h
  have hterm : ∀ χ ∈ S, c * ‖F χ‖ ≤ E := by
    intro χ hχ
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    calc
      _ = c * (‖χ (↑u⁻¹ : R)‖ * ‖∑ a, χ (x a)‖) := by
        change c * ‖χ (↑u⁻¹ : R) * ∑ a, χ (x a)‖ = _
        rw [norm_mul]
      _ ≤ c * ‖∑ a, χ (x a)‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (character_norm_le_one χ _)) hc
      _ ≤ E := hbound χ hne
  have hnorm : c * ‖∑ χ ∈ S, F χ‖ ≤ (Nat.card Rˣ : ℝ) * E := by
    calc
      _ ≤ c * ∑ χ ∈ S, ‖F χ‖ := mul_le_mul_of_nonneg_left (norm_sum_le S F) hc
      _ = ∑ χ ∈ S, c * ‖F χ‖ := Finset.mul_sum ..
      _ ≤ ∑ _χ ∈ S, E := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * E := by simp
      _ ≤ (Fintype.card (MulChar R ℂ) : ℝ) * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact_mod_cast Finset.card_le_card (Finset.erase_subset (1 : MulChar R ℂ) Finset.univ)
      _ = _ := by rw [complexCharacter_card]
  rw [hsum] at hnorm
  have hcast : (Nat.card Rˣ : ℂ) * Nat.card {a // x a = ↑u} - Fintype.card A =
      (((Nat.card Rˣ : ℝ) * Nat.card {a // x a = ↑u} - Fintype.card A : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  simpa only [abs_mul, abs_of_nonneg hc] using hnorm

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeProgressions.lean` -/

/-! Elementary prime distribution in polynomial residue classes with odd unit group. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def primeProgressionCount (g : K[X]) (n : ℕ) (a : AdjoinRoot g) : ℕ :=
  Nat.card {p : PrimeDegree K n // AdjoinRoot.mk g p.1.1 = a}

omit [DecidableEq K] in
theorem natCard_adjoinRoot (g : K[X]) (hg : g.Monic) :
    Nat.card (AdjoinRoot g) = Fintype.card K ^ g.natDegree := by
  calc
    _ = Nat.card (Fin g.natDegree → K) :=
      Nat.card_congr (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv
    _ = _ := by simp [Nat.card_eq_fintype_card]

omit [DecidableEq K] in
theorem natCard_adjoinRoot_units_le (g : K[X]) (hg : g.Monic) :
    Nat.card (AdjoinRoot g)ˣ ≤ Fintype.card K ^ g.natDegree := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  rw [← natCard_adjoinRoot g hg]
  exact Nat.card_le_card_of_injective Units.val Units.val_injective

omit [DecidableEq K] [Fintype K] in
theorem isUnit_mk_of_isCoprime (g f : K[X]) (h : IsCoprime g f) :
    IsUnit (AdjoinRoot.mk g f) := by
  obtain ⟨b, c, hbc⟩ := h
  refine isUnit_iff_exists_inv'.mpr ⟨AdjoinRoot.mk g c, ?_⟩
  have hm := congrArg (AdjoinRoot.mk g) hbc
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] using hm

omit [DecidableEq K] [Fintype K] in
theorem isUnit_primeResidue (g : K[X]) (hg : g.Monic) {n : ℕ}
    (hn : g.natDegree < n) (p : PrimeDegree K n) : IsUnit (AdjoinRoot.mk g p.1.1) := by
  apply isUnit_mk_of_isCoprime
  apply IsCoprime.symm
  apply p.2.coprime_iff_not_dvd.mpr
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hg.ne_zero
  rw [p.1.natDegree] at hle
  omega

omit [DecidableEq K] in
/-- An explicit residue-class error; no square-root cancellation is required. -/
theorem abs_primeProgression_count_error_le (g : K[X]) (hg : g.Monic)
    (hodd : Odd (Nat.card (AdjoinRoot g)ˣ)) (n : ℕ) (hn : g.natDegree < n)
    (a : (AdjoinRoot g)ˣ) :
    |(n : ℝ) * (Nat.card (AdjoinRoot g)ˣ : ℝ) * primeProgressionCount g n ↑a -
      (Fintype.card K : ℝ) ^ n| ≤
      (Nat.card (AdjoinRoot g)ˣ : ℝ) *
        ((g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ n *
          Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ))) +
        2 * (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2)) := by
  classical
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  let : Fintype (AdjoinRoot g)ˣ := Fintype.ofFinite _
  let φ : ℝ := Nat.card (AdjoinRoot g)ˣ
  let q : ℝ := Fintype.card K
  let P : ℝ := (n : ℝ) * (n / 2 + 1 : ℕ) * q ^ (n / 2)
  let D : ℝ := (g.natDegree : ℝ) * q ^ n *
    Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ)))
  have hφ : 1 ≤ φ := by
    dsimp only [φ]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := (AdjoinRoot g)ˣ)))
  have hP : 0 ≤ P := by dsimp only [P, q]; positivity
  have hD : 0 ≤ D := by dsimp only [D, q]; positivity
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hf := character_fiber_error_le (fun p : PrimeDegree K n => AdjoinRoot.mk g p.1.1)
    (isUnit_primeResidue g hg hn) a (n : ℝ) (D + P) (by positivity) (by positivity)
    (fun χ hχ => norm_nat_mul_primeCharacterSum_le g hg χ hχ
      (character_sq_ne_one (by simpa only [Nat.card_eq_fintype_card] using hodd) χ hχ) n hnpos)
  change |(n : ℝ) * (φ * primeProgressionCount g n ↑a - Fintype.card (PrimeDegree K n))| ≤
    φ * (D + P) at hf
  have hp := abs_primeDegree_count_error_le (K := K) n hnpos
  change |(n : ℝ) * Fintype.card (PrimeDegree K n) - q ^ n| ≤ P at hp
  have hsplit : (n : ℝ) * φ * primeProgressionCount g n ↑a - q ^ n =
      (n : ℝ) * (φ * primeProgressionCount g n ↑a - Fintype.card (PrimeDegree K n)) +
        ((n : ℝ) * Fintype.card (PrimeDegree K n) - q ^ n) := by ring
  change |(n : ℝ) * φ * primeProgressionCount g n ↑a - q ^ n| ≤ _
  rw [hsplit]
  calc
    _ ≤ |(n : ℝ) * (φ * primeProgressionCount g n ↑a - Fintype.card (PrimeDegree K n))| +
        |(n : ℝ) * Fintype.card (PrimeDegree K n) - q ^ n| := abs_add_le _ _
    _ ≤ φ * (D + P) + P := add_le_add hf hp
    _ ≤ φ * (D + 2 * P) := by nlinarith
    _ = _ := by dsimp only [D, P, φ, q]; ring

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/ProgressionErrorBounds.lean` -/

/-! Relative error bounds suitable for a growing polynomial modulus. -/

namespace Elementary.PolynomialCharacters

open _root_.Filter
open scoped _root_.Topology

noncomputable def progressionRelativeError (q H n : ℝ) : ℝ :=
  H * Real.exp (H * Real.log q - n / (100 * H)) +
    2 * n * (n + 1) * Real.exp ((H - n / 2) * Real.log q)

theorem progressionRelativeError_nonneg (q H n : ℝ) (hH : 0 ≤ H) (hn : 0 ≤ n) :
    0 ≤ progressionRelativeError q H n := by
  unfold progressionRelativeError
  positivity

theorem normalize_progression_error (q : ℝ) (hq : 1 ≤ q) (H n : ℕ) :
    q ^ H * ((H : ℝ) * q ^ n * Real.exp (-(n : ℝ) / (100 * H)) +
      2 * (n : ℝ) * (n / 2 + 1 : ℕ) * q ^ (n / 2)) ≤
    q ^ n * progressionRelativeError q H n := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have hpow (d : ℕ) : q ^ d = Real.exp ((d : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hqpos]
  have hhalf : (n / 2 : ℕ) ≤ n := Nat.div_le_self _ _
  have hhalf' : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have h := Nat.div_mul_le_self n 2
    have hc : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast h
    linarith
  have hfirst : q ^ H * ((H : ℝ) * q ^ n * Real.exp (-(n : ℝ) / (100 * H))) =
      q ^ n * ((H : ℝ) * Real.exp ((H : ℝ) * Real.log q - (n : ℝ) / (100 * H))) := by
    rw [Real.exp_sub, hpow H, neg_div, Real.exp_neg]
    ring
  have hsecond : q ^ H * q ^ (n / 2) ≤
      q ^ n * Real.exp (((H : ℝ) - (n : ℝ) / 2) * Real.log q) := by
    rw [hpow H, hpow (n / 2), hpow n, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ = q ^ H * ((H : ℝ) * q ^ n * Real.exp (-(n : ℝ) / (100 * H))) +
        2 * (n : ℝ) * (n / 2 + 1 : ℕ) * (q ^ H * q ^ (n / 2)) := by ring
    _ ≤ q ^ H * ((H : ℝ) * q ^ n * Real.exp (-(n : ℝ) / (100 * H))) +
        2 * (n : ℝ) * ((n : ℝ) + 1) *
          (q ^ n * Real.exp (((H : ℝ) - (n : ℝ) / 2) * Real.log q)) := by
      apply add_le_add le_rfl
      apply mul_le_mul _ hsecond (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.add_le_add_right hhalf 1
    _ = _ := by rw [hfirst]; unfold progressionRelativeError; ring

/-- The modulus may grow, provided its degree is small compared with the scale. -/
theorem progressionRelativeError_le (q H n k : ℝ) (hq : 1 ≤ q)
    (hH : 0 < H) (hn : 0 ≤ n) (hk : 0 ≤ k) (hHk : H ≤ k)
    (hlarge : 100 * (Real.log q + 1) * H * k ≤ n) (hquarter : H ≤ n / 4) :
    progressionRelativeError q H n ≤
      k * Real.exp (-k) + 2 * n * (n + 1) * Real.exp (-(Real.log q / 4) * n) := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have hdiv : (Real.log q + 1) * k ≤ n / (100 * H) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [hlarge]
  have hexp : H * Real.log q - n / (100 * H) ≤ -k := by
    nlinarith
  have hpow : (H - n / 2) * Real.log q ≤ -(Real.log q / 4) * n := by
    nlinarith
  unfold progressionRelativeError
  apply add_le_add
  · exact mul_le_mul hHk (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) hk
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by positivity)

theorem tendsto_primePowerRelativeMajorant (q : ℝ) (hq : 1 < q) :
    Tendsto (fun n : ℝ => 2 * n * (n + 1) * Real.exp (-(Real.log q / 4) * n))
      atTop (𝓝 0) := by
  have hb : 0 < Real.log q / 4 := div_pos (Real.log_pos hq) (by norm_num)
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log q / 4) hb
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.log q / 4) hb
  have h := (h2.add h1).const_mul 2
  convert h using 1
  · ext n
    simp only [Real.rpow_one, Real.rpow_two]
    ring
  · norm_num

theorem tendsto_progressionRelativeError_of_bounds {ι : Type*} {l : Filter ι}
    (q : ℝ) (hq : 1 < q) (H n k : ι → ℝ)
    (hnlim : Tendsto n l atTop) (hklim : Tendsto k l atTop)
    (hbounds : ∀ᶠ i in l, 0 < H i ∧ 0 ≤ n i ∧ 0 ≤ k i ∧ H i ≤ k i ∧
      100 * (Real.log q + 1) * H i * k i ≤ n i ∧ H i ≤ n i / 4) :
    Tendsto (fun i => progressionRelativeError q (H i) (n i)) l (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hklim
  have h2 := (tendsto_primePowerRelativeMajorant q hq).comp hnlim
  have hsum : Tendsto (fun i => k i * Real.exp (-k i) +
      2 * n i * (n i + 1) * Real.exp (-(Real.log q / 4) * n i)) l (𝓝 0) := by
    simpa only [pow_one, zero_add, Function.comp_def] using h1.add h2
  apply squeeze_zero' _ _ hsum
  · filter_upwards [hbounds] with i hi
    exact progressionRelativeError_nonneg q _ _ hi.1.le hi.2.1
  · filter_upwards [hbounds] with i hi
    exact progressionRelativeError_le q _ _ _ hq.le hi.1 hi.2.1 hi.2.2.1
      hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2

/-- Sublinear modulus degree and quadratic prime degree force vanishing relative error. -/
theorem tendsto_progressionRelativeError_of_sublinear {ι : Type*} {l : Filter ι}
    (q : ℝ) (hq : 1 < q) (H n k : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hnlim : Tendsto n l atTop) (hklim : Tendsto k l atTop)
    (hsmall : Tendsto (fun i => H i / k i) l (𝓝 0))
    (hHpos : ∀ᶠ i in l, 0 < H i) (hlower : ∀ᶠ i in l, c * k i ^ 2 ≤ n i) :
    Tendsto (fun i => progressionRelativeError q (H i) (n i)) l (𝓝 0) := by
  apply tendsto_progressionRelativeError_of_bounds q hq H n k hnlim hklim
  let A : ℝ := 100 * (Real.log q + 1)
  have hA : 0 < A := by dsimp only [A]; have := Real.log_pos hq; positivity
  have hε : 0 < c / A := div_pos hc hA
  filter_upwards [hHpos, hlower, hklim.eventually_ge_atTop 1,
    hklim.eventually_ge_atTop (4 / c), hsmall.eventually (gt_mem_nhds zero_lt_one),
    hsmall.eventually (gt_mem_nhds hε)] with i hHi hni hki hklarge hHi1 hHic
  have hkpos : 0 < k i := lt_of_lt_of_le zero_lt_one hki
  have hHk : H i ≤ k i := by
    have h := (div_lt_iff₀ hkpos).mp hHi1
    simpa only [one_mul] using h.le
  have hHle : H i ≤ c / A * k i := (div_lt_iff₀ hkpos).mp hHic |>.le
  have hAH : A * H i ≤ c * k i := by
    calc
      _ ≤ A * (c / A * k i) := mul_le_mul_of_nonneg_left hHle hA.le
      _ = _ := by field_simp
  have hlarge : 100 * (Real.log q + 1) * H i * k i ≤ n i := by
    calc
      _ ≤ c * k i * k i := mul_le_mul_of_nonneg_right hAH hkpos.le
      _ = c * k i ^ 2 := by ring
      _ ≤ _ := hni
  have hck : 4 ≤ c * k i := by
    have h := (div_le_iff₀ hc).mp hklarge
    nlinarith
  have hquarter : H i ≤ n i / 4 := by
    have h4 : 4 * k i ≤ c * k i ^ 2 := by nlinarith
    linarith
  exact ⟨hHi, (by nlinarith [sq_nonneg (k i)]), hkpos.le, hHk, hlarge, hquarter⟩

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrefixParameters.lean` -/

/-! The logarithmic prefix and the even quadratic degree sequence. -/

namespace Elementary

open _root_.Filter
open scoped _root_.Topology
open PolynomialCharacters

/-- One extra coordinate avoids a zero-degree prefix at the initial levels. -/
def prefixLength (k : ℕ) : ℕ := 12 * Nat.clog 7 k + 1

def levelDegree (k : ℕ) : ℕ := 2 * ((7 * k ^ 2 + 39) / 40)

theorem prefixLength_pos (k : ℕ) : 0 < prefixLength k := by
  unfold prefixLength
  omega

theorem trialCount_le_pow_prefixLength (k : ℕ) : k ^ 12 ≤ 7 ^ prefixLength k := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 7) k) 12
  calc
    _ ≤ (7 ^ Nat.clog 7 k) ^ 12 := h
    _ = 7 ^ (12 * Nat.clog 7 k) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold prefixLength; omega)

theorem prefixLength_le_log (k : ℕ) (hk : 1 ≤ k) :
    (prefixLength k : ℝ) ≤ 12 * Real.logb 7 k + 13 := by
  have hlog : 0 ≤ Real.logb 7 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have hceil : (Nat.clog 7 k : ℝ) ≤ Real.logb 7 k + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact (Nat.ceil_lt_add_one hlog).le
  dsimp only [prefixLength]
  push_cast
  linarith

theorem tendsto_prefixDegree_div_level :
    Tendsto (fun k : ℕ => (prefixLength k : ℝ) ^ 2 / k) atTop (𝓝 0) := by
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 7) 1 0 2 one_ne_zero).comp hcast
  have h1 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 7) 1 0 1 one_ne_zero).comp hcast
  have h0 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 7) 1 0 0 one_ne_zero).comp hcast
  have hlim : Tendsto (fun k : ℕ => (12 * Real.logb 7 k + 13) ^ 2 / k) atTop (𝓝 0) := by
    have h := ((h2.const_mul 144).add (h1.const_mul 312)).add (h0.const_mul 169)
    convert h using 1
    · ext k
      simp only [Function.comp_def, one_mul, add_zero, pow_zero, pow_one]
      ring
    · norm_num
  apply squeeze_zero' (Eventually.of_forall (fun k => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (prefixLength_le_log k hk) 2

theorem levelDegree_even (k : ℕ) : Even (levelDegree k) := by
  exact ⟨(7 * k ^ 2 + 39) / 40, by unfold levelDegree; omega⟩

theorem levelDegree_lower (k : ℕ) : (7 / 20 : ℝ) * (k : ℝ) ^ 2 ≤ levelDegree k := by
  have hmod := Nat.mod_lt (7 * k ^ 2 + 39) (by decide : 0 < 40)
  have hdiv := Nat.mod_add_div (7 * k ^ 2 + 39) 40
  have hnat : 7 * k ^ 2 ≤ 20 * levelDegree k := by unfold levelDegree; omega
  have hc : (7 : ℝ) * (k : ℝ) ^ 2 ≤ 20 * (levelDegree k : ℝ) := by exact_mod_cast hnat
  linarith

theorem levelDegree_upper (k : ℕ) : (levelDegree k : ℝ) < (7 / 20 : ℝ) * (k : ℝ) ^ 2 + 2 := by
  have hdiv := Nat.mod_add_div (7 * k ^ 2 + 39) 40
  have hnat : 20 * levelDegree k < 7 * k ^ 2 + 40 := by unfold levelDegree; omega
  have hc : 20 * (levelDegree k : ℝ) < 7 * (k : ℝ) ^ 2 + 40 := by exact_mod_cast hnat
  linarith

theorem double_levelDegree_lt_square (k : ℕ) (hk : 4 ≤ k) : 2 * levelDegree k < k ^ 2 := by
  have h := levelDegree_upper k
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hreal : 2 * (levelDegree k : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hreal

theorem square_le_triple_levelDegree (k : ℕ) : k ^ 2 ≤ 3 * levelDegree k := by
  have h := levelDegree_lower k
  have hreal : (k : ℝ) ^ 2 ≤ 3 * (levelDegree k : ℝ) := by nlinarith [sq_nonneg (k : ℝ)]
  exact_mod_cast hreal

theorem levelDegree_lt_next_window (k : ℕ) (hk : 3 ≤ k) :
    (levelDegree k : ℝ) < (7 / 20 : ℝ) * (k + 1 : ℝ) ^ 2 := by
  have h := levelDegree_upper k
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem tendsto_levelDegree : Tendsto (fun k : ℕ => (levelDegree k : ℝ)) atTop atTop := by
  have hquad : Tendsto (fun k : ℕ => (7 / 20 : ℝ) * (k : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  exact tendsto_atTop_mono levelDegree_lower hquad

theorem tendsto_prefix_relativeError (q : ℝ) (hq : 1 < q) :
    Tendsto (fun k : ℕ => progressionRelativeError q ((prefixLength k : ℝ) ^ 2)
      (levelDegree k)) atTop (𝓝 0) := by
  apply tendsto_progressionRelativeError_of_sublinear q hq
    (fun k => (prefixLength k : ℝ) ^ 2) (fun k => (levelDegree k : ℝ))
    (fun k => (k : ℝ)) (7 / 20) (by norm_num) tendsto_levelDegree
    tendsto_natCast_atTop_atTop tendsto_prefixDegree_div_level
  · exact Eventually.of_forall (fun k => pow_pos (by exact_mod_cast prefixLength_pos k) _)
  · exact Eventually.of_forall levelDegree_lower

theorem eventually_prefixDegree_lt_levelDegree :
    ∀ᶠ k in atTop, prefixLength k ^ 2 < levelDegree k := by
  filter_upwards [tendsto_prefixDegree_div_level.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 3] with k hsmall hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) hk
  have hH : (prefixLength k : ℝ) ^ 2 < k := by
    simpa only [one_mul] using (div_lt_iff₀ hkpos).mp hsmall
  have hklower : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hdegree := levelDegree_lower k
  have hlt : (prefixLength k : ℝ) ^ 2 < levelDegree k := by nlinarith
  exact_mod_cast hlt

theorem eventually_twice_prefixDegree_le_levelDegree :
    ∀ᶠ k in atTop, 2 * prefixLength k ^ 2 ≤ levelDegree k := by
  filter_upwards [tendsto_prefixDegree_div_level.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 6] with k hsmall hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 6) hk
  have hH : (prefixLength k : ℝ) ^ 2 < k := by
    simpa only [one_mul] using (div_lt_iff₀ hkpos).mp hsmall
  have hklower : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hdegree := levelDegree_lower k
  have hle : 2 * (prefixLength k : ℝ) ^ 2 ≤ levelDegree k := by nlinarith
  exact_mod_cast hle

theorem eventually_prefixLength_le : ∀ᶠ k in atTop, prefixLength k ≤ k := by
  filter_upwards [tendsto_prefixDegree_div_level.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with k hsmall hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hH : (prefixLength k : ℝ) ^ 2 < k := by
    simpa only [one_mul] using (div_lt_iff₀ hkpos).mp hsmall
  have hpos : (1 : ℝ) ≤ prefixLength k := by exact_mod_cast Nat.succ_le_of_lt (prefixLength_pos k)
  have hle : (prefixLength k : ℝ) ≤ k := by nlinarith
  exact_mod_cast hle

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeProgressionLowerBound.lean` -/

/-! Converting the elementary residue-class estimate into a prime-count lower bound. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem abs_primeProgression_count_error_le_relative (g : K[X]) (hg : g.Monic)
    (hodd : Odd (Nat.card (AdjoinRoot g)ˣ)) (n : ℕ) (hn : g.natDegree < n)
    (a : (AdjoinRoot g)ˣ) :
    |(n : ℝ) * (Nat.card (AdjoinRoot g)ˣ : ℝ) * primeProgressionCount g n ↑a -
      (Fintype.card K : ℝ) ^ n| ≤
      (Fintype.card K : ℝ) ^ n *
        progressionRelativeError (Fintype.card K) g.natDegree n := by
  have hcard : (Nat.card (AdjoinRoot g)ˣ : ℝ) ≤ (Fintype.card K : ℝ) ^ g.natDegree := by
    exact_mod_cast natCard_adjoinRoot_units_le g hg
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := K))
  calc
    _ ≤ (Nat.card (AdjoinRoot g)ˣ : ℝ) *
        ((g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ n *
          Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ))) +
        2 * (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2)) :=
      abs_primeProgression_count_error_le g hg hodd n hn a
    _ ≤ (Fintype.card K : ℝ) ^ g.natDegree *
        ((g.natDegree : ℝ) * (Fintype.card K : ℝ) ^ n *
          Real.exp (-(n : ℝ) / (100 * (g.natDegree : ℝ))) +
        2 * (n : ℝ) * (n / 2 + 1 : ℕ) * (Fintype.card K : ℝ) ^ (n / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := normalize_progression_error _ hq _ _

omit [DecidableEq K] in
/-- Once the relative error is at most one half, each unit class has many primes. -/
theorem primeProgressionCount_lower (g : K[X]) (hg : g.Monic)
    (hodd : Odd (Nat.card (AdjoinRoot g)ˣ)) (n : ℕ) (hn : g.natDegree < n)
    (hsmall : progressionRelativeError (Fintype.card K) g.natDegree n ≤ 1 / 2)
    (a : (AdjoinRoot g)ˣ) :
    (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ) * Nat.card (AdjoinRoot g)ˣ) ≤
      primeProgressionCount g n ↑a := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have hφ : (0 : ℝ) < Nat.card (AdjoinRoot g)ˣ := by exact_mod_cast Nat.card_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hn
  have he := abs_primeProgression_count_error_le_relative g hg hodd n hn a
  have he' : |(n : ℝ) * (Nat.card (AdjoinRoot g)ˣ : ℝ) * primeProgressionCount g n ↑a -
      (Fintype.card K : ℝ) ^ n| ≤ (Fintype.card K : ℝ) ^ n / 2 := by
    calc
      _ ≤ _ := he
      _ ≤ (Fintype.card K : ℝ) ^ n * (1 / 2) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity)).mpr
  have hl := (abs_le.mp he').1
  nlinarith

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/ShortPrefixPrimes.lean` -/

/-! Uniform prime supply for every modulus with the prescribed short-prefix degree. -/

namespace Elementary

open _root_.Filter _root_.Polynomial PolynomialCharacters
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
/-- Eventually, every unit class of every eligible prefix modulus contains
at least half of the expected number of prime polynomials. -/
theorem eventually_shortPrefix_prime_lower :
    ∀ᶠ k in atTop, ∀ (g : K[X]), g.Monic → g.natDegree = prefixLength k ^ 2 →
      Odd (Nat.card (AdjoinRoot g)ˣ) → ∀ a : (AdjoinRoot g)ˣ,
      (Fintype.card K : ℝ) ^ levelDegree k /
          (2 * (levelDegree k : ℝ) * Nat.card (AdjoinRoot g)ˣ) ≤
        primeProgressionCount g (levelDegree k) ↑a := by
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have herr := (tendsto_prefix_relativeError (Fintype.card K) hq).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [herr, eventually_prefixDegree_lt_levelDegree] with k hk hdegree
  intro g hg hdeg hodd a
  apply primeProgressionCount_lower g hg hodd (levelDegree k) (by simpa only [hdeg] using hdegree)
  simpa only [hdeg, Nat.cast_pow] using hk.le

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/AuxiliaryModuli.lean` -/

/-! Odd-degree auxiliary moduli over a finite field of characteristic two. -/

namespace Elementary

instance two_isPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev CoefficientField := GaloisField 2 1024

noncomputable instance coefficientFieldFintype : Fintype CoefficientField := Fintype.ofFinite _
noncomputable instance coefficientFieldDecidableEq :
    DecidableEq CoefficientField := Classical.decEq _

theorem card_coefficientField : Fintype.card CoefficientField = 2 ^ 1024 := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 2 1024 (by decide)

namespace AuxiliaryModuli

open _root_.Polynomial

variable (K : Type*) [Field K] [Finite K] [CharP K 2]

theorem exists_monic_irreducible_natDegree (n : ℕ) (hn : n ≠ 0) :
    ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n := by
  let : NeZero n := ⟨hn⟩
  let E := FiniteField.Extension K 2 n
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top K E
  have hi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly K α, minpoly.monic hi, minpoly.irreducible hi, ?_⟩
  calc
    _ = Module.finrank K E := (Field.primitive_element_iff_minpoly_natDegree_eq K α).mp hα
    _ = n := FiniteField.finrank_extension K 2 n

noncomputable def factor (i : ℕ) : K[X] :=
  (exists_monic_irreducible_natDegree K (2 * i + 1) (by omega)).choose

theorem factor_monic (i : ℕ) : (factor K i).Monic :=
  (exists_monic_irreducible_natDegree K (2 * i + 1) (by omega)).choose_spec.1

theorem factor_irreducible (i : ℕ) : Irreducible (factor K i) :=
  (exists_monic_irreducible_natDegree K (2 * i + 1) (by omega)).choose_spec.2.1

theorem factor_natDegree (i : ℕ) : (factor K i).natDegree = 2 * i + 1 :=
  (exists_monic_irreducible_natDegree K (2 * i + 1) (by omega)).choose_spec.2.2

theorem factor_coprime {i j : ℕ} (hij : i ≠ j) : IsCoprime (factor K i) (factor K j) := by
  rw [(factor_irreducible K i).coprime_iff_not_dvd]
  intro hdvd
  have heq := Polynomial.eq_of_monic_of_associated (factor_monic K i) (factor_monic K j)
    ((factor_irreducible K i).associated_of_dvd (factor_irreducible K j) hdvd)
  have hdeg := congrArg Polynomial.natDegree heq
  rw [factor_natDegree, factor_natDegree] at hdeg
  omega

noncomputable def product (k : ℕ) : K[X] := ∏ i ∈ Finset.range k, factor K i

theorem product_monic (k : ℕ) : (product K k).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro i _
  exact factor_monic K i

theorem product_natDegree (k : ℕ) : (product K k).natDegree = k ^ 2 := by
  have hsum : ∑ i ∈ Finset.range k, (2 * i + 1) = k ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  unfold product
  rw [Polynomial.natDegree_prod_of_monic]
  · simpa only [factor_natDegree] using hsum
  · intro i _; exact factor_monic K i

theorem product_dvd {k : ℕ} {f : K[X]} (h : ∀ i < k, factor K i ∣ f) : product K k ∣ f := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij; exact factor_coprime K hij
  · intro i hi; exact h i (Finset.mem_range.mp hi)

noncomputable abbrev ResidueField (i : ℕ) := AdjoinRoot (factor K i)

noncomputable instance factorIrreducibleFact (i : ℕ) : Fact (Irreducible (factor K i)) :=
  ⟨factor_irreducible K i⟩

noncomputable instance residueFieldModuleFinite (i : ℕ) : Module.Finite K (ResidueField K i) :=
  (factor_monic K i).finite_adjoinRoot

noncomputable instance residueFieldFinite (i : ℕ) : Finite (ResidueField K i) :=
  Module.finite_of_finite K

theorem residueField_natCard (i : ℕ) : Nat.card (ResidueField K i) = Nat.card K ^ (2 * i + 1) := by
  classical
  let : Fintype K := Fintype.ofFinite _
  rw [PolynomialCharacters.natCard_adjoinRoot _ (factor_monic K i), factor_natDegree,
    Nat.card_eq_fintype_card]

theorem residueField_units_natCard (i : ℕ) :
    Nat.card (ResidueField K i)ˣ = Nat.card K ^ (2 * i + 1) - 1 := by
  rw [Nat.card_units, residueField_natCard]

noncomputable abbrev factorIdeal (i : ℕ) : Ideal K[X] := Ideal.span {factor K i}

theorem factorIdeals_pairwise (k : ℕ) :
    Pairwise (fun i j : Fin k => IsCoprime (factorIdeal K i) (factorIdeal K j)) := by
  intro i j hij
  rw [factorIdeal, factorIdeal, Ideal.isCoprime_span_singleton_iff]
  exact factor_coprime K (fun h => hij (Fin.ext h))

theorem factorIdeals_iInf (k : ℕ) :
    (⨅ i : Fin k, factorIdeal K i) = Ideal.span {product K k} := by
  rw [show (⨅ i : Fin k, factorIdeal K i) = Ideal.span {∏ i : Fin k, factor K i} by
    exact Ideal.iInf_span_singleton (fun i j hij => factor_coprime K (fun h => hij (Fin.ext h)))]
  rw [Fin.prod_univ_eq_prod_range]
  rfl

noncomputable def quotientEquiv (k : ℕ) :
    AdjoinRoot (product K k) ≃+* (∀ i : Fin k, ResidueField K i) :=
  (Ideal.quotientEquivAlgOfEq K (factorIdeals_iInf K k).symm).toRingEquiv.trans
    (Ideal.quotientInfRingEquivPiQuotient (fun i : Fin k => factorIdeal K i)
      (factorIdeals_pairwise K k))

theorem quotientEquiv_mk_apply (k : ℕ) (f : K[X]) (i : Fin k) :
    quotientEquiv K k (AdjoinRoot.mk (product K k) f) i = AdjoinRoot.mk (factor K i) f := by
  have hfirst : (Ideal.quotientEquivAlgOfEq K (factorIdeals_iInf K k).symm).toRingEquiv
      (Ideal.Quotient.mk (Ideal.span {product K k}) f) =
        Ideal.Quotient.mk (⨅ i : Fin k, factorIdeal K i) f :=
    Ideal.quotientEquivAlgOfEq_mk K (factorIdeals_iInf K k).symm f
  exact (congrArg (fun a => Ideal.quotientInfToPiQuotient
    (fun j : Fin k => factorIdeal K j) a i) hfirst).trans
      (Ideal.quotientInfToPiQuotient_mk' (fun j : Fin k => factorIdeal K j) f i)

noncomputable def quotientUnitsEquiv (k : ℕ) :
    (AdjoinRoot (product K k))ˣ ≃* (∀ i : Fin k, (ResidueField K i)ˣ) :=
  (Units.mapEquiv (quotientEquiv K k).toMulEquiv).trans MulEquiv.piUnits

theorem quotientUnitsEquiv_val_apply (k : ℕ) (u : (AdjoinRoot (product K k))ˣ) (i : Fin k) :
    ↑(quotientUnitsEquiv K k u i) = quotientEquiv K k ↑u i := rfl

theorem quotient_units_natCard (k : ℕ) :
    Nat.card (AdjoinRoot (product K k))ˣ =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (2 * i + 1) - 1) := by
  rw [Nat.card_congr (quotientUnitsEquiv K k).toEquiv, Nat.card_pi]
  simp_rw [residueField_units_natCard]
  exact Fin.prod_univ_eq_prod_range (fun i => Nat.card K ^ (2 * i + 1) - 1) k

theorem card_even : Even (Nat.card K) := by
  let : Fintype K := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  exact FiniteField.even_card_of_char_two (ringChar.eq K 2)

theorem residueField_units_card_odd (i : ℕ) : Odd (Nat.card (ResidueField K i)ˣ) := by
  rw [residueField_units_natCard]
  apply Nat.Even.sub_odd (Nat.one_le_pow _ _ (Nat.succ_le_of_lt Nat.card_pos))
  · exact (Nat.even_pow.mpr ⟨card_even K, by omega⟩)
  · exact odd_one

theorem quotient_units_card_odd (k : ℕ) : Odd (Nat.card (AdjoinRoot (product K k))ˣ) := by
  rw [quotient_units_natCard]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact ih.mul (by simpa only [residueField_units_natCard] using residueField_units_card_odd K k)

theorem factor_not_dvd_even_prime {n : ℕ} (hn : Even n)
    (f : PolynomialCharacters.PrimeDegree K n) (i : ℕ) : ¬factor K i ∣ f.1.1 := by
  intro hdvd
  have heq := Polynomial.eq_of_monic_of_associated (factor_monic K i) f.1.monic
    ((factor_irreducible K i).associated_of_dvd f.2 hdvd)
  have hdeg := congrArg Polynomial.natDegree heq
  rw [factor_natDegree, f.1.natDegree] at hdeg
  rw [← hdeg] at hn
  exact (Nat.not_even_iff_odd.mpr (by exact ⟨i, by omega⟩)) hn

theorem product_isCoprime_even_prime {n : ℕ} (hn : Even n)
    (f : PolynomialCharacters.PrimeDegree K n) (k : ℕ) : IsCoprime (product K k) f.1.1 := by
  apply IsCoprime.prod_left
  intro i _
  exact (factor_irreducible K i).coprime_iff_not_dvd.mpr (factor_not_dvd_even_prime K hn f i)

theorem eventually_prefix_prime_lower [Fintype K] :
    ∀ᶠ k in Filter.atTop, ∀ a : (AdjoinRoot (product K (prefixLength k)))ˣ,
      (Fintype.card K : ℝ) ^ levelDegree k /
          (2 * (levelDegree k : ℝ) * Nat.card (AdjoinRoot (product K (prefixLength k)))ˣ) ≤
        PolynomialCharacters.primeProgressionCount (product K (prefixLength k))
          (levelDegree k) ↑a := by
  classical
  filter_upwards [eventually_shortPrefix_prime_lower (K := K)] with k hk
  exact hk _ (product_monic K _) (product_natDegree K _) (quotient_units_card_odd K _)

end AuxiliaryModuli
end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeTriples.lean` -/

/-! Unordered distinct prime triples and the disjointness of their product fibers. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def primeSetProduct {n : ℕ} (s : Finset (PrimeDegree K n)) : K[X] :=
  ∏ f ∈ s, f.1.1

omit [DecidableEq K] [Fintype K] in
theorem primeSetProduct_monic {n : ℕ} (s : Finset (PrimeDegree K n)) :
    (primeSetProduct s).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro f _
  exact f.1.monic

omit [DecidableEq K] [Fintype K] in
theorem primeSetProduct_natDegree {n : ℕ} (s : Finset (PrimeDegree K n)) :
    (primeSetProduct s).natDegree = s.card * n := by
  unfold primeSetProduct
  rw [Polynomial.natDegree_prod_of_monic]
  · simp only [MonicDegreeEq.natDegree, Finset.sum_const_nat]
  · intro f _; exact f.1.monic

omit [DecidableEq K] [Fintype K] in
theorem prime_dvd_primeSetProduct_iff {n : ℕ} (f : PrimeDegree K n) (s : Finset (PrimeDegree K n)) :
    f.1.1 ∣ primeSetProduct s ↔ f ∈ s := by
  classical
  constructor
  · intro hdvd
    obtain ⟨g, hg, hfg⟩ := f.2.prime.dvd_finsetProd_iff
      (fun g : PrimeDegree K n => g.1.1) |>.mp hdvd
    have heq : f = g := Subtype.ext (Subtype.ext (Polynomial.eq_of_monic_of_associated
      f.1.monic g.1.monic (f.2.associated_of_dvd g.2 hfg)))
    simpa only [heq] using hg
  · intro hf
    exact Finset.dvd_prod_of_mem _ hf

omit [DecidableEq K] [Fintype K] in
theorem primeSetProduct_injective (n : ℕ) :
    Function.Injective (primeSetProduct (K := K) (n := n)) := by
  intro s t h
  ext f
  rw [← prime_dvd_primeSetProduct_iff, ← prime_dvd_primeSetProduct_iff, h]

abbrev PrimeTriple (K : Type*) [Field K] (n : ℕ) :=
  {s : Finset (PrimeDegree K n) // s.card = 3}

noncomputable instance primeTripleFintype (n : ℕ) : Fintype (PrimeTriple K n) := Fintype.ofFinite _

noncomputable def PrimeTriple.product {n : ℕ} (T : PrimeTriple K n) : K[X] := primeSetProduct T.1

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.product_monic {n : ℕ} (T : PrimeTriple K n) : T.product.Monic := by
  exact primeSetProduct_monic T.1

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.product_natDegree {n : ℕ} (T : PrimeTriple K n) :
    T.product.natDegree = 3 * n := by
  rw [PrimeTriple.product, primeSetProduct_natDegree, T.2]

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.product_injective (n : ℕ) :
    Function.Injective (PrimeTriple.product (K := K) (n := n)) := by
  intro s t h
  exact Subtype.ext (primeSetProduct_injective n h)

omit [DecidableEq K] [Fintype K] in
/-- After removing a shared prime, both remaining products have degree `2n`. -/
theorem PrimeTriple.eq_of_shared_factor_residue {n : ℕ} (g : K[X])
    (hdeg : 2 * n < g.natDegree) (U V : PrimeTriple K n) (f : PrimeDegree K n)
    (hfU : f ∈ U.1) (hfV : f ∈ V.1) (hcoprime : IsCoprime g f.1.1)
    (hres : AdjoinRoot.mk g U.product = AdjoinRoot.mk g V.product) : U = V := by
  classical
  have hU : f.1.1 * primeSetProduct (U.1.erase f) = U.product :=
    Finset.mul_prod_erase _ _ hfU
  have hV : f.1.1 * primeSetProduct (V.1.erase f) = V.product :=
    Finset.mul_prod_erase _ _ hfV
  have hdiv : g ∣ f.1.1 * (primeSetProduct (U.1.erase f) - primeSetProduct (V.1.erase f)) := by
    have h := AdjoinRoot.mk_eq_mk.mp hres
    rw [← hU, ← hV, ← mul_sub] at h
    exact h
  have hdiv' := hcoprime.dvd_of_dvd_mul_left hdiv
  have hUdeg : (primeSetProduct (U.1.erase f)).natDegree = 2 * n := by
    rw [primeSetProduct_natDegree, Finset.card_erase_of_mem hfU, U.2]
  have hVdeg : (primeSetProduct (V.1.erase f)).natDegree = 2 * n := by
    rw [primeSetProduct_natDegree, Finset.card_erase_of_mem hfV, V.2]
  have hlt :
      (primeSetProduct (U.1.erase f) - primeSetProduct (V.1.erase f)).natDegree < g.natDegree := by
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (by rw [hUdeg, hVdeg, max_self]; exact hdeg)
  have heq := sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv' hlt)
  apply PrimeTriple.product_injective n
  rw [← hU, ← hV, heq]

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.residue_fiber_pairwise_disjoint {n : ℕ} (g : K[X])
    (hdeg : 2 * n < g.natDegree) (hcoprime : ∀ f : PrimeDegree K n, IsCoprime g f.1.1)
    (a : AdjoinRoot g) :
    Set.Pairwise {T : PrimeTriple K n | AdjoinRoot.mk g T.product = a}
      (fun U V => Disjoint U.1 V.1) := by
  intro U hU V hV hne
  rw [Finset.disjoint_left]
  intro f hfU hfV
  exact hne (PrimeTriple.eq_of_shared_factor_residue g hdeg U V f hfU hfV
    (hcoprime f) (hU.trans hV.symm))

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/MonicProgressions.lean` -/

/-! Exact counts in monic polynomial residue fibers. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def monicResidueFiberEquiv (g : K[X]) (hg : g.Monic) (d : ℕ)
    (hd : g.natDegree ≤ d) (a : AdjoinRoot g) :
    {f : MonicDegreeEq K d // AdjoinRoot.mk g f.1 = a} ≃ MonicDegreeEq K (d - g.natDegree) where
  toFun f := (monicResidueEquiv g hg d hd f.1).2
  invFun Q := ⟨(monicResidueEquiv g hg d hd).symm (a, Q), by
    rw [← monicResidueEquiv_fst g hg d hd]
    exact congrArg Prod.fst ((monicResidueEquiv g hg d hd).apply_symm_apply (a, Q))⟩
  left_inv f := by
    apply Subtype.ext
    apply (monicResidueEquiv g hg d hd).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rw [monicResidueEquiv_fst]
      exact f.2.symm
    · rfl
  right_inv Q := by
    exact congrArg Prod.snd ((monicResidueEquiv g hg d hd).apply_symm_apply (a, Q))

omit [DecidableEq K] in
theorem card_monicResidueFiber (g : K[X]) (hg : g.Monic) (d : ℕ)
    (hd : g.natDegree ≤ d) (a : AdjoinRoot g) :
    Nat.card {f : MonicDegreeEq K d // AdjoinRoot.mk g f.1 = a} =
      Fintype.card K ^ (d - g.natDegree) := by
  rw [Nat.card_congr (monicResidueFiberEquiv g hg d hd a), Nat.card_eq_fintype_card,
    card_monic]

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/TripleResidues.lean` -/

/-! Triple-product residue fibers: their exact ambient ceiling and disjoint supports. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem PrimeTriple.residue_fiber_card_le {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hd : g.natDegree ≤ 3 * n) (a : AdjoinRoot g) :
    Nat.card {T : PrimeTriple K n // AdjoinRoot.mk g T.product = a} ≤
      Fintype.card K ^ (3 * n - g.natDegree) := by
  let f : {T : PrimeTriple K n // AdjoinRoot.mk g T.product = a} →
      {P : MonicDegreeEq K (3 * n) // AdjoinRoot.mk g P.1 = a} := fun T =>
    ⟨MonicDegreeEq.mk T.1.product T.1.product_monic T.1.product_natDegree, T.2⟩
  have hinj : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    apply PrimeTriple.product_injective n
    exact congrArg (fun P => P.1.1) h
  calc
    _ ≤ Nat.card {P : MonicDegreeEq K (3 * n) // AdjoinRoot.mk g P.1 = a} :=
      Nat.card_le_card_of_injective f hinj
    _ = _ := card_monicResidueFiber g hg _ hd a

noncomputable def PrimeTriple.residueUnit {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (T : PrimeTriple K n) : (AdjoinRoot g)ˣ :=
  (isUnit_mk_of_isCoprime g T.product (by
    apply IsCoprime.prod_right
    intro f _
    exact hc f)).unit

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.residueUnit_val {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (T : PrimeTriple K n) :
    ↑(T.residueUnit g hc) = AdjoinRoot.mk g T.product := IsUnit.unit_spec _

omit [DecidableEq K] in
theorem PrimeTriple.residueUnit_fiber_card_le {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hd : g.natDegree ≤ 3 * n) (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1)
    (a : (AdjoinRoot g)ˣ) :
    Nat.card {T : PrimeTriple K n // T.residueUnit g hc = a} ≤
      Fintype.card K ^ (3 * n - g.natDegree) := by
  have hiff (T : PrimeTriple K n) : T.residueUnit g hc = a ↔ AdjoinRoot.mk g T.product = ↑a := by
    rw [← Units.val_inj, PrimeTriple.residueUnit_val]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact PrimeTriple.residue_fiber_card_le g hg hd ↑a

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.residueUnit_fiber_pairwise_disjoint {n : ℕ} (g : K[X])
    (hd : 2 * n < g.natDegree) (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1)
    (a : (AdjoinRoot g)ˣ) :
    Set.Pairwise {T : PrimeTriple K n | T.residueUnit g hc = a}
      (fun U V => Disjoint U.1 V.1) := by
  intro U hU V hV hne
  have hU' : AdjoinRoot.mk g U.product = ↑a := by rw [← U.residueUnit_val g hc, hU]
  have hV' : AdjoinRoot.mk g V.product = ↑a := by rw [← V.residueUnit_val g hc, hV]
  exact PrimeTriple.residue_fiber_pairwise_disjoint g hd hc ↑a hU' hV' hne

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/FiniteFiberCounts.lean` -/

/-! Finite fiber counts and the elementary many-large-fibers inequality. -/

namespace Elementary.FiniteFiberCounts

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def fiberCard (f : A → B) (b : B) : ℕ := Nat.card {a // f a = b}

theorem sum_fiberCard (f : A → B) : ∑ b, fiberCard f b = Fintype.card A := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Fintype.card_sigma, fiberCard, Nat.card_eq_fintype_card] using h

theorem sum_fiberCard_real (f : A → B) : ∑ b, (fiberCard f b : ℝ) = Fintype.card A := by
  exact_mod_cast sum_fiberCard f

theorem card_le_of_fiber_lower (f : A → B) (L : ℝ)
    (hlower : ∀ b, L ≤ fiberCard f b) : (Fintype.card B : ℝ) * L ≤ Fintype.card A := by
  calc
    _ = ∑ _b : B, L := by simp
    _ ≤ ∑ b, (fiberCard f b : ℝ) := Finset.sum_le_sum (fun b _ => hlower b)
    _ = _ := sum_fiberCard_real f

theorem sum_le_threshold_add_cap (w : B → ℝ) (T U : ℝ) (hT : 0 ≤ T)
    (hcap : ∀ b, w b ≤ U) :
    ∑ b, w b ≤ (Fintype.card B : ℝ) * T + (Nat.card {b // T ≤ w b} : ℝ) * U := by
  classical
  let : Fintype {b // T ≤ w b} := Fintype.ofFinite _
  have hterm (b : B) : w b ≤ T + if T ≤ w b then U else 0 := by
    split_ifs with hb
    · linarith [hcap b]
    · have hlt := lt_of_not_ge hb
      linarith
  have hsum : (∑ b : B, if T ≤ w b then U else 0) = (Nat.card {b // T ≤ w b} : ℝ) * U := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun b => T ≤ w b) _ (by simp)]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    · infer_instance
  calc
    _ ≤ ∑ b, (T + if T ≤ w b then U else 0) := Finset.sum_le_sum (fun b _ => hterm b)
    _ = _ := by rw [Finset.sum_add_distrib, hsum]; simp

/-- If the small fibers account for at most half the mass, the remaining
mass forces many fibers above the threshold. -/
theorem many_large_fibers (f : A → B) (M T U : ℝ) (hT : 0 ≤ T) (hU : 0 < U)
    (hmass : M ≤ Fintype.card A) (hsmall : (Fintype.card B : ℝ) * T ≤ M / 2)
    (hcap : ∀ b, (fiberCard f b : ℝ) ≤ U) :
    M / (2 * U) ≤ Nat.card {b // T ≤ (fiberCard f b : ℝ)} := by
  have h := sum_le_threshold_add_cap (fun b => (fiberCard f b : ℝ)) T U hT hcap
  rw [sum_fiberCard_real] at h
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem many_large_fibers_fraction (f : A → B) (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 < U)
    (hmass : 2 * (Fintype.card B : ℝ) * ε * U ≤ Fintype.card A)
    (hcap : ∀ b, (fiberCard f b : ℝ) ≤ U) :
    ε * (Fintype.card B : ℝ) ≤ Nat.card {b // ε * U ≤ (fiberCard f b : ℝ)} := by
  have h := many_large_fibers f (2 * (Fintype.card B : ℝ) * ε * U) (ε * U) U
    (by positivity) hU hmass (by nlinarith) hcap
  have heq : 2 * (Fintype.card B : ℝ) * ε * U / (2 * U) = ε * Fintype.card B := by
    field_simp
  rwa [heq] at h

def fiberRestriction {C : Type*} (f : A → B) (p : B → C) (u : C) :
    {a // p (f a) = u} → {b // p b = u} := fun a => ⟨f a.1, a.2⟩

def fiberRestrictionEquiv {C : Type*} (f : A → B) (p : B → C) (u : C)
    (b : {b // p b = u}) :
    {a : {a // p (f a) = u} // fiberRestriction f p u a = b} ≃ {a // f a = b.1} where
  toFun a := ⟨a.1.1, congrArg Subtype.val a.2⟩
  invFun a := ⟨⟨a.1, by rw [a.2]; exact b.2⟩, Subtype.ext a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] [Fintype B] in
theorem fiberCard_restriction {C : Type*} (f : A → B) (p : B → C) (u : C)
    (b : {b // p b = u}) :
    fiberCard (fiberRestriction f p u) b = fiberCard f b.1 :=
  Nat.card_congr (fiberRestrictionEquiv f p u b)

end Elementary.FiniteFiberCounts

/-! ### Upstream module `ErdosProblems/Erdos157/Parabola.lean` -/

/-!
# Parabola tags for the elementary construction in Erdős problem 157

All arguments are algebraic. In characteristic seven the triple fiber admits
an explicit parametrization by a prescribed-product fiber. No point-count
estimate is used. All declarations use the default computational limits.
-/

namespace Elementary.Parabola

section PairDecoding

variable {K : Type*} [Field K]

/-- The sum and sum of squares recover an unordered pair. -/
theorem pair_eq_of_sum_and_sq_sum (h2 : (2 : K) ≠ 0)
    (a b c d : K) (hsum : a + b = c + d)
    (hsquares : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hsumsq : (a + b) ^ 2 = (c + d) ^ 2 := congrArg (fun x : K => x ^ 2) hsum
  have htwice : (2 : K) * (a * b - c * d) = 0 := by
    linear_combination hsumsq - hsquares
  have hprod : a * b = c * d :=
    sub_eq_zero.mp ((mul_eq_zero.mp htwice).resolve_left h2)
  have hroot : (a - c) * (a - d) = 0 := by
    linear_combination a * hsum - hprod
  rcases mul_eq_zero.mp hroot with hac | had
  · have hac' : a = c := sub_eq_zero.mp hac
    exact Or.inl ⟨hac', by simpa [hac'] using hsum⟩
  · have had' : a = d := sub_eq_zero.mp had
    refine Or.inr ⟨had', ?_⟩
    linear_combination hsum - had'

end PairDecoding

section TripleParametrization

variable {K : Type*} [Field K] [CharP K 7]

/-- An ordered triple with the specified two tag sums. -/
def IsTriple (u v : K) (t : K × K × K) : Prop :=
  t.1 + t.2.1 + t.2.2 = u ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = v

/-- The first prescribed-product coordinate of a triple. -/
def firstParameter (u : K) (t : K × K × K) : K :=
  3 * t.1 + t.2.1 + u

/-- An inverse linear change of coordinates, valid in characteristic seven. -/
def ofParameters (u r s : K) : K × K × K :=
  (3 * r + 2 * s + 5 * u, -r + s - 2 * u, -2 * r - 3 * s - 2 * u)

omit [CharP K 7] in
theorem ofParameters_sum (u r s : K) :
    (ofParameters u r s).1 + (ofParameters u r s).2.1 +
      (ofParameters u r s).2.2 = u := by
  simp only [ofParameters]
  ring

theorem firstParameter_ofParameters (u r s : K) :
    firstParameter u (ofParameters u r s) = r := by
  have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
  simp only [firstParameter, ofParameters]
  linear_combination (r + s + 2 * u) * h7

theorem ofParameters_sq_sum (u r s : K) :
    (ofParameters u r s).1 ^ 2 + (ofParameters u r s).2.1 ^ 2 +
      (ofParameters u r s).2.2 ^ 2 = r * s + 5 * u ^ 2 := by
  have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
  simp only [ofParameters]
  linear_combination (2 * r ^ 2 + 3 * r * s + 6 * r * u +
    2 * s ^ 2 + 4 * s * u + 4 * u ^ 2) * h7

theorem ofParameters_isTriple (u v r s : K) (hprod : r * s = v + 2 * u ^ 2) :
    IsTriple u v (ofParameters u r s) := by
  refine ⟨ofParameters_sum u r s, ?_⟩
  rw [ofParameters_sq_sum, hprod]
  have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
  linear_combination u ^ 2 * h7

/-- A family of at least `|K|-1` ordered tag representations of each target. -/
def unitTriple (u v : K) (r : Kˣ) : K × K × K :=
  ofParameters u (r : K) ((v + 2 * u ^ 2) / (r : K))

theorem unitTriple_isTriple (u v : K) (r : Kˣ) :
    IsTriple u v (unitTriple u v r) := by
  apply ofParameters_isTriple
  exact mul_div_cancel₀ _ r.ne_zero

theorem firstParameter_unitTriple (u v : K) (r : Kˣ) :
    firstParameter u (unitTriple u v r) = (r : K) :=
  firstParameter_ofParameters _ _ _

theorem unitTriple_injective (u v : K) : Function.Injective (unitTriple u v) := by
  intro r s hrs
  apply Units.ext
  simpa only [firstParameter_unitTriple] using congrArg (firstParameter u) hrs

end TripleParametrization

section DisjointSupports

variable {K : Type*} [Field K] [DecidableEq K]

/-- The set of tags used by an ordered triple, allowing repeated tags. -/
def support (t : K × K × K) : Finset K := {t.1, t.2.1, t.2.2}

omit [Field K] in
theorem support_card_le (t : K × K × K) : (support t).card ≤ 3 := by
  simp only [support]
  calc
    _ ≤ ({t.2.1, t.2.2} : Finset K).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := by
      have := Finset.card_insert_le t.2.1 ({t.2.2} : Finset K)
      simp only [Finset.card_singleton] at this
      omega

/-- A member of the support can be moved into the first coordinate. -/
theorem exists_first_of_mem_support {u v a : K} {t : K × K × K}
    (ht : IsTriple u v t) (ha : a ∈ support t) :
    ∃ b c, IsTriple u v (a, b, c) ∧ support (a, b, c) = support t := by
  rcases t with ⟨x, y, z⟩
  simp only [support, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨y, z, ht, rfl⟩
  · refine ⟨x, z, ?_, ?_⟩
    · simpa only [IsTriple, add_comm a x, add_comm (a ^ 2) (x ^ 2)] using ht
    · ext a
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · refine ⟨x, y, ?_, ?_⟩
    · rcases ht with ⟨hsum, hsq⟩
      constructor <;> dsimp
      · linear_combination hsum
      · linear_combination hsq
    · ext a
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- For one target, two triple supports either coincide or are disjoint. -/
theorem support_eq_or_disjoint (h2 : (2 : K) ≠ 0) {u v : K}
    {t w : K × K × K} (ht : IsTriple u v t) (hw : IsTriple u v w) :
    support t = support w ∨ Disjoint (support t) (support w) := by
  by_cases hd : Disjoint (support t) (support w)
  · exact Or.inr hd
  left
  obtain ⟨a, hat, haw⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨b, c, habc, hst⟩ := exists_first_of_mem_support ht hat
  obtain ⟨d, e, hade, hsw⟩ := exists_first_of_mem_support hw haw
  have hsum : b + c = d + e := by
    linear_combination habc.1 - hade.1
  have hsq : b ^ 2 + c ^ 2 = d ^ 2 + e ^ 2 := by
    linear_combination habc.2 - hade.2
  rw [← hst, ← hsw]
  rcases pair_eq_of_sum_and_sq_sum h2 b c d e hsum hsq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ext x
    simp only [support, Finset.mem_insert, Finset.mem_singleton]
    tauto

omit [Field K] in
/-- A coarse count that avoids choosing an ordering of the support. -/
theorem card_le_twentyseven_mul_card_support_image (s : Finset (K × K × K)) :
    s.card ≤ 27 * (s.image support).card := by
  classical
  rw [Finset.card_eq_sum_card_image support s]
  calc
    _ ≤ ∑ a ∈ s.image support, 27 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      have hsub : {w ∈ s | support w = support t} ⊆
          (support t) ×ˢ ((support t) ×ˢ (support t)) := by
        intro w hw
        have heq := (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_product, ← heq]
        simp [support]
      calc
        _ ≤ ((support t) ×ˢ ((support t) ×ˢ (support t))).card :=
          Finset.card_le_card hsub
        _ = (support t).card * ((support t).card * (support t).card) := by
          simp only [Finset.card_product]
        _ ≤ 3 * (3 * 3) :=
          Nat.mul_le_mul (support_card_le t)
            (Nat.mul_le_mul (support_card_le t) (support_card_le t))
        _ = 27 := rfl
    _ = _ := by simp [Nat.mul_comm]

end DisjointSupports

section FiniteFamilies

variable {K : Type*} [Field K] [CharP K 7] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
private theorem two_ne_zero : (2 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K 7 2).mp h
  norm_num at this

omit [Fintype K] [DecidableEq K] in
private theorem three_ne_zero : (3 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K 7 3).mp h
  norm_num at this

/-- All supports furnished by the explicit prescribed-product parametrization. -/
noncomputable def allSupports (u v : K) : Finset (Finset K) :=
  (Finset.univ.image (unitTriple u v)).image support

/-- Remove the possible constant triple. Every remaining support contains a
tag which occurs exactly once, so its mask sum has a uniform free coordinate. -/
noncomputable def tagSupports (u v : K) : Finset (Finset K) :=
  (allSupports u v).erase {u / 3}

theorem mem_allSupports {u v : K} {s : Finset K} (hs : s ∈ allSupports u v) :
    ∃ t, IsTriple u v t ∧ support t = s := by
  obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨unitTriple u v r, unitTriple_isTriple u v r, hts⟩

theorem tagSupports_pairwise_disjoint (u v : K) :
    (↑(tagSupports u v) : Set (Finset K)).Pairwise Disjoint := by
  intro s hs t ht hst
  obtain ⟨a, ha, has⟩ := mem_allSupports (Finset.mem_of_mem_erase hs)
  obtain ⟨b, hb, hbt⟩ := mem_allSupports (Finset.mem_of_mem_erase ht)
  rcases support_eq_or_disjoint (two_ne_zero (K := K)) ha hb with heq | hd
  · exact False.elim (hst (has.symm.trans (heq.trans hbt)))
  · simpa only [has, hbt] using hd

theorem tagSupports_card_bounds {u v : K} {s : Finset K}
    (hs : s ∈ tagSupports u v) : 2 ≤ s.card ∧ s.card ≤ 3 := by
  have hne : s ≠ {u / 3} := (Finset.mem_erase.mp hs).1
  obtain ⟨t, ht, hts⟩ := mem_allSupports (Finset.mem_of_mem_erase hs)
  refine ⟨?_, hts ▸ support_card_le t⟩
  by_contra hn
  have hsmall : (support t).card ≤ 1 := by rw [hts]; omega
  have hxy : t.1 = t.2.1 := Finset.card_le_one.mp hsmall _ (by simp [support])
    _ (by simp [support])
  have hxz : t.1 = t.2.2 := Finset.card_le_one.mp hsmall _ (by simp [support])
    _ (by simp [support])
  have hx : t.1 = u / 3 := by
    apply (eq_div_iff (three_ne_zero (K := K))).mpr
    have hsum := ht.1
    rw [← hxy, ← hxz] at hsum
    linear_combination hsum
  apply hne
  rw [← hts]
  simp [support, ← hxy, ← hxz, hx]

/-- There are at least `(card K - 1) / 27 - 1` independent tag supports.
The factor 27 is deliberately coarse; it suffices for all subsequent bounds. -/
theorem card_field_le_twentyseven_mul_tagSupports (u v : K) :
    Fintype.card K - 1 ≤ 27 * ((tagSupports u v).card + 1) := by
  have h := card_le_twentyseven_mul_card_support_image
    (Finset.univ.image (unitTriple u v))
  rw [Finset.card_image_of_injective _ (unitTriple_injective u v),
    Finset.card_univ, Fintype.card_units] at h
  have herase : (allSupports u v).card ≤ (tagSupports u v).card + 1 := by
    by_cases hm : ({u / 3} : Finset K) ∈ allSupports u v
    · rw [tagSupports, Finset.card_erase_of_mem hm]
      have hpos := Finset.card_pos.mpr ⟨_, hm⟩
      omega
    · simp only [tagSupports, Finset.erase_eq_of_notMem hm]
      omega
  exact h.trans (Nat.mul_le_mul_left 27 herase)

omit [Field K] [CharP K 7] [Fintype K] in
/-- A nonconstant ordered triple has a coordinate occurring exactly once. -/
theorem singleton_coordinate_of_two_le_card {t : K × K × K}
    (ht : 2 ≤ (support t).card) :
    (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2) ∨
    (t.2.1 ≠ t.1 ∧ t.2.1 ≠ t.2.2) ∨
    (t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1) := by
  by_cases hxy : t.1 = t.2.1
  · by_cases hxz : t.1 = t.2.2
    · simp [support, ← hxy, ← hxz] at ht
    · exact Or.inr (Or.inr ⟨Ne.symm hxz, by simpa [← hxy] using Ne.symm hxz⟩)
  · by_cases hxz : t.1 = t.2.2
    · exact Or.inr (Or.inl ⟨Ne.symm hxy, by simpa [← hxz] using Ne.symm hxy⟩)
    · exact Or.inl ⟨hxy, hxz⟩

/-- Enough field elements give an indexed family of independent tag trials. -/
theorem exists_disjoint_triples (u v : K) (n : ℕ)
    (hn : 1 ≤ n) (hcard : 49 * n ≤ Fintype.card K) :
    ∃ T : Fin n → K × K × K,
      (∀ i, IsTriple u v (T i)) ∧
      (∀ i, 2 ≤ (support (T i)).card) ∧
      Pairwise (fun i j => Disjoint (support (T i)) (support (T j))) := by
  have hbound := card_field_le_twentyseven_mul_tagSupports u v
  have hncard : n ≤ (tagSupports u v).card := by omega
  have hle : Fintype.card (Fin n) ≤ Fintype.card ↥(tagSupports u v) := by
    simpa using hncard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  have hex : ∀ i : Fin n, ∃ t, IsTriple u v t ∧ support t = (e i).1 :=
    fun i => mem_allSupports (Finset.mem_of_mem_erase (e i).2)
  choose T hT hs using hex
  refine ⟨T, hT, ?_, ?_⟩
  · intro i
    rw [hs i]
    exact (tagSupports_card_bounds (e i).2).1
  · intro i j hij
    rw [hs i, hs j]
    apply tagSupports_pairwise_disjoint u v (e i).2 (e j).2
    intro heq
    exact hij (e.injective (Subtype.ext heq))

end FiniteFamilies

end Elementary.Parabola

/-! ### Upstream module `ErdosProblems/Erdos157/GroupTripleCounts.lean` -/

/-! Triple-product counts from uniform one-variable fibers. -/

namespace Elementary.GroupTripleCounts

open FiniteFiberCounts

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

def tripleProduct (x : A → G) (t : A × A × A) : G := x t.1 * x t.2.1 * x t.2.2

def tripleFiberEquiv (x : A → G) (u : G) :
    {t : A × A × A // tripleProduct x t = u} ≃
      (Σ ab : A × A, {c : A // x c = (x ab.1 * x ab.2)⁻¹ * u}) where
  toFun t := ⟨(t.1.1, t.1.2.1), t.1.2.2, by
    simpa only [tripleProduct, inv_mul_cancel_left] using
      congrArg (fun v => (x t.1.1 * x t.1.2.1)⁻¹ * v) t.2⟩
  invFun t := ⟨(t.1.1, t.1.2, t.2.1), by
    change (x t.1.1 * x t.1.2) * x t.2.1 = u
    rw [t.2.2, mul_inv_cancel_left]⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype G] in
theorem triple_fiber_lower (x : A → G) (u : G) (L : ℝ)
    (hlower : ∀ b, L ≤ fiberCard x b) :
    (Fintype.card A : ℝ) ^ 2 * L ≤ fiberCard (tripleProduct x) u := by
  classical
  have hcard : fiberCard (tripleProduct x) u =
      ∑ ab : A × A, fiberCard x ((x ab.1 * x ab.2)⁻¹ * u) := by
    rw [fiberCard, Nat.card_congr (tripleFiberEquiv x u), Nat.card_sigma]
    rfl
  rw [hcard, Nat.cast_sum]
  calc
    _ = ∑ _ab : A × A, L := by simp [pow_two]
    _ ≤ _ := Finset.sum_le_sum (fun ab _ => hlower _)

def Distinct (t : A × A × A) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

omit [Fintype A] in
theorem support_card_of_distinct [DecidableEq A] {t : A × A × A} (ht : Distinct t) :
    (Parabola.support t).card = 3 := by
  rcases t with ⟨a, b, c⟩
  rcases ht with ⟨hab, hac, hbc⟩
  simp [Parabola.support, hab, hac, hbc]

omit [Fintype A] in
theorem support_prod_of_distinct {B : Type*} [CommMonoid B] [DecidableEq A]
    (x : A → B) {t : A × A × A} (ht : Distinct t) :
    (∏ a ∈ Parabola.support t, x a) = x t.1 * x t.2.1 * x t.2.2 := by
  rcases t with ⟨a, b, c⟩
  rcases ht with ⟨hab, hac, hbc⟩
  simp [Parabola.support, hab, hac, hbc, mul_assoc]

noncomputable def repeatedTriples : Finset (A × A × A) := by
  classical
  exact Finset.univ.filter (fun t => ¬Distinct t)

theorem repeatedTriples_card_le : (repeatedTriples (A := A)).card ≤ 3 * Fintype.card A ^ 2 := by
  classical
  let s : Finset (A × A) := Finset.univ
  let s1 := s.image (fun ab => (ab.1, ab.1, ab.2))
  let s2 := s.image (fun ab => (ab.1, ab.2, ab.1))
  let s3 := s.image (fun ab => (ab.1, ab.2, ab.2))
  have hsub : repeatedTriples (A := A) ⊆ s1 ∪ s2 ∪ s3 := by
    rintro ⟨a, b, c⟩ ht
    have h : a = b ∨ a = c ∨ b = c := by
      have h' := (Finset.mem_filter.mp ht).2
      simpa only [Distinct, not_and_or, not_not] using h'
    rcases h with rfl | rfl | rfl
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_univ _, rfl⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  calc
    _ ≤ (s1 ∪ s2 ∪ s3).card := Finset.card_le_card hsub
    _ ≤ (s1.card + s2.card) + s3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (s.card + s.card) + s.card := by
      exact Nat.add_le_add (Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le))
        (Finset.card_image_le)
    _ = _ := by simp only [s, Finset.card_univ, Fintype.card_prod]; ring

noncomputable def productTriples (x : A → G) (u : G) : Finset (A × A × A) := by
  classical
  exact Finset.univ.filter (fun t => tripleProduct x t = u)

noncomputable def distinctTriples (x : A → G) (u : G) : Finset (A × A × A) := by
  classical
  exact (productTriples x u).filter Distinct

omit [Fintype G] in
theorem mem_distinctTriples (x : A → G) (u : G) (t : A × A × A) :
    t ∈ distinctTriples x u ↔ tripleProduct x t = u ∧ Distinct t := by
  classical
  simp only [distinctTriples, productTriples, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype G] in
theorem productTriples_card (x : A → G) (u : G) :
    (productTriples x u).card = fiberCard (tripleProduct x) u := by
  classical
  simp only [productTriples, fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem distinctTriples_card_lower (x : A → G) (u : G) (L : ℝ) (hL : 6 ≤ L)
    (hlower : ∀ b, L ≤ fiberCard x b) :
    (Fintype.card G : ℝ) ^ 2 * L ^ 3 / 2 ≤ (distinctTriples x u).card := by
  classical
  have hA := card_le_of_fiber_lower x L hlower
  have htotal := triple_fiber_lower x u L hlower
  have hsplit := Finset.card_filter_add_card_filter_not (s := productTriples x u) Distinct
  have hbad :
      ((productTriples x u).filter (fun t => ¬Distinct t)).card ≤ 3 * Fintype.card A ^ 2 := by
    apply le_trans (Finset.card_le_card (show (productTriples x u).filter (fun t => ¬Distinct t) ⊆
        repeatedTriples from fun t ht => by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩))
    exact repeatedTriples_card_le
  have hsplit' : ((distinctTriples x u).card : ℝ) +
      (((productTriples x u).filter (fun t => ¬Distinct t)).card : ℝ) =
        fiberCard (tripleProduct x) u := by
    rw [← productTriples_card]
    exact_mod_cast hsplit
  have hbad' : (((productTriples x u).filter (fun t => ¬Distinct t)).card : ℝ) ≤
      3 * (Fintype.card A : ℝ) ^ 2 := by exact_mod_cast hbad
  have hhalf : (Fintype.card A : ℝ) ^ 2 * L / 2 ≤ (distinctTriples x u).card := by
    nlinarith [sq_nonneg (Fintype.card A : ℝ)]
  have hsq : ((Fintype.card G : ℝ) * L) ^ 2 ≤ (Fintype.card A : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hA
  nlinarith

theorem support_image_card_lower [DecidableEq A] (x : A → G) (u : G) (L : ℝ) (hL : 6 ≤ L)
    (hlower : ∀ b, L ≤ fiberCard x b) :
    (Fintype.card G : ℝ) ^ 2 * L ^ 3 / 54 ≤
      ((distinctTriples x u).image Parabola.support).card := by
  classical
  have hlow := distinctTriples_card_lower x u L hL hlower
  have hhigh := Parabola.card_le_twentyseven_mul_card_support_image (distinctTriples x u)
  have hc : ((distinctTriples x u).card : ℝ) ≤
      27 * (((distinctTriples x u).image Parabola.support).card : ℝ) := by exact_mod_cast hhigh
  linarith

end Elementary.GroupTripleCounts

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeTripleCounts.lean` -/

/-! Unordered prime-triple supply from the elementary prime-distribution estimate. -/

namespace Elementary.PolynomialCharacters

open _root_.Polynomial
open FiniteFiberCounts GroupTripleCounts

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def primeResidueUnit {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (f : PrimeDegree K n) : (AdjoinRoot g)ˣ :=
  (isUnit_mk_of_isCoprime g f.1.1 (hc f)).unit

omit [DecidableEq K] [Fintype K] in
theorem primeResidueUnit_val {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (f : PrimeDegree K n) :
    ↑(primeResidueUnit g hc f) = AdjoinRoot.mk g f.1.1 := IsUnit.unit_spec _

omit [DecidableEq K] [Fintype K] in
theorem primeResidueUnit_fiberCard {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (a : (AdjoinRoot g)ˣ) :
    fiberCard (primeResidueUnit g hc) a = primeProgressionCount g n ↑a := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  rw [← Units.val_inj, primeResidueUnit_val]

omit [DecidableEq K] [Fintype K] in
theorem PrimeTriple.residueUnit_eq_prod {n : ℕ} (g : K[X])
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (T : PrimeTriple K n) :
    T.residueUnit g hc = ∏ f ∈ T.1, primeResidueUnit g hc f := by
  apply Units.ext
  rw [PrimeTriple.residueUnit_val]
  simp only [PrimeTriple.product, primeSetProduct, map_prod, Units.coe_prod, primeResidueUnit_val]

omit [DecidableEq K] [Fintype K] in
/-- A coarse factor `27` for forgetting the order is sufficient here. -/
theorem PrimeTriple.residueUnit_fiber_card_lower [Finite K] {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1) (L : ℝ) (hL : 6 ≤ L)
    (hlower : ∀ a : (AdjoinRoot g)ˣ, L ≤ primeProgressionCount g n ↑a)
    (u : (AdjoinRoot g)ˣ) :
    (Nat.card (AdjoinRoot g)ˣ : ℝ) ^ 2 * L ^ 3 / 54 ≤
      Nat.card {T : PrimeTriple K n // T.residueUnit g hc = u} := by
  classical
  let : Fintype K := Fintype.ofFinite _
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  let : Fintype (AdjoinRoot g)ˣ := Fintype.ofFinite _
  let x : PrimeDegree K n → (AdjoinRoot g)ˣ := primeResidueUnit g hc
  let S := (distinctTriples x u).image Parabola.support
  have hs (s : ↥S) : s.1.card = 3 ∧ (∏ f ∈ s.1, x f) = u := by
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp s.2
    have hd : Distinct t := ((mem_distinctTriples x u t).mp ht).2
    have hp : tripleProduct x t = u := ((mem_distinctTriples x u t).mp ht).1
    rw [← heq]
    exact ⟨support_card_of_distinct hd, (support_prod_of_distinct x hd).trans hp⟩
  let f : ↥S → {T : PrimeTriple K n // T.residueUnit g hc = u} := fun s =>
    ⟨⟨s.1, (hs s).1⟩, by rw [PrimeTriple.residueUnit_eq_prod]; exact (hs s).2⟩
  have hinj : Function.Injective f := by
    intro s t h
    exact Subtype.ext (congrArg (fun T => T.1.1) h)
  have hcount := support_image_card_lower x u L hL (fun a => by
    rw [primeResidueUnit_fiberCard]
    exact hlower a)
  rw [← Nat.card_eq_fintype_card] at hcount
  calc
    _ ≤ (S.card : ℝ) := hcount
    _ ≤ _ := by
      have hcard := Nat.card_le_card_of_injective f hinj
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        (show (Nat.card ↥S : ℝ) ≤ Nat.card {T : PrimeTriple K n // T.residueUnit g hc = u} by
          exact_mod_cast hcard)

end Elementary.PolynomialCharacters

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeSupplySize.lean` -/

/-! The lower bound for the number of primes per short-prefix class tends to infinity. -/

namespace Elementary

open _root_.Filter _root_.Polynomial PolynomialCharacters
theorem tendsto_exponential_primeSupply (q : ℝ) (hq : 1 < q) :
    Tendsto (fun n : ℝ => Real.exp ((Real.log q / 2) * n) / (2 * n)) atTop atTop := by
  have hb : 0 < Real.log q / 2 := div_pos (Real.log_pos hq) (by norm_num)
  have h := (tendsto_exp_mul_div_rpow_atTop 1 (Real.log q / 2) hb).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  convert h using 1
  ext n
  simp only [Real.rpow_one]
  ring

theorem exponential_le_primeSupply (q φ : ℝ) (hq : 1 < q) (hφ : 0 < φ)
    (H n : ℕ) (hn : 0 < n) (hH : 2 * H ≤ n) (hcard : φ ≤ q ^ H) :
    Real.exp ((Real.log q / 2) * (n : ℝ)) / (2 * (n : ℝ)) ≤
      q ^ n / (2 * (n : ℝ) * φ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hpow (d : ℕ) : q ^ d = Real.exp ((d : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hqpos]
  have hratio : Real.exp ((Real.log q / 2) * (n : ℝ)) ≤ q ^ n / q ^ H := by
    rw [hpow n, hpow H, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hH' : 2 * (H : ℝ) ≤ n := by exact_mod_cast hH
    have hlog := (Real.log_pos hq).le
    nlinarith
  calc
    _ ≤ (q ^ n / q ^ H) / (2 * (n : ℝ)) := div_le_div_of_nonneg_right hratio (by positivity)
    _ = q ^ n / (2 * (n : ℝ) * q ^ H) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hcard (by positivity))

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem eventually_six_le_prefix_primeSupply :
    ∀ᶠ k in atTop, ∀ g : K[X], g.Monic → g.natDegree = prefixLength k ^ 2 →
      (6 : ℝ) ≤ (Fintype.card K : ℝ) ^ levelDegree k /
        (2 * (levelDegree k : ℝ) * Nat.card (AdjoinRoot g)ˣ) := by
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hlim := (tendsto_exponential_primeSupply (Fintype.card K) hq).comp tendsto_levelDegree
  have hexp := hlim.eventually_ge_atTop 6
  filter_upwards [hexp, eventually_twice_prefixDegree_le_levelDegree,
    eventually_prefixDegree_lt_levelDegree] with k hk hhalf hdeg
  intro g hg hdegree
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  have hφ : (0 : ℝ) < Nat.card (AdjoinRoot g)ˣ := by exact_mod_cast Nat.card_pos
  apply hk.trans (exponential_le_primeSupply _ _ hq hφ g.natDegree (levelDegree k)
    (lt_of_le_of_lt (Nat.zero_le _) hdeg) (by simpa only [hdegree] using hhalf) _)
  exact_mod_cast natCard_adjoinRoot_units_le g hg

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrefixTripleSupply.lean` -/

/-! Quantitative triple supply in each short-prefix residue class. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters _root_.Filter

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem primeTriple_fiber_lower_of_primeSupply {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hn : 0 < n) (hc : ∀ f : PrimeDegree K n, IsCoprime g f.1.1)
    (hsize : (6 : ℝ) ≤ (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ) * Nat.card (AdjoinRoot g)ˣ))
    (hlower : ∀ a : (AdjoinRoot g)ˣ,
      (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ) * Nat.card (AdjoinRoot g)ˣ) ≤
        primeProgressionCount g n ↑a) (u : (AdjoinRoot g)ˣ) :
    (Fintype.card K : ℝ) ^ (3 * n) / (512 * (n : ℝ) ^ 3 * Nat.card (AdjoinRoot g)ˣ) ≤
      Nat.card {T : PrimeTriple K n // T.residueUnit g hc = u} := by
  let : Finite (AdjoinRoot g) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hg).equivFun
      (AdjoinRoot.powerBasisAux' hg).equivFun.injective
  let q : ℝ := Fintype.card K
  let φ : ℝ := Nat.card (AdjoinRoot g)ˣ
  let L : ℝ := q ^ n / (2 * (n : ℝ) * φ)
  have hφ : 0 < φ := by dsimp only [φ]; exact_mod_cast Nat.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain := PrimeTriple.residueUnit_fiber_card_lower g hg hc L hsize hlower u
  have heq : φ ^ 2 * L ^ 3 / 54 = q ^ (3 * n) / (432 * (n : ℝ) ^ 3 * φ) := by
    dsimp only [L]
    rw [show 3 * n = n * 3 by omega, pow_mul]
    field_simp
    ring
  change φ ^ 2 * L ^ 3 / 54 ≤ _ at hmain
  rw [heq] at hmain
  calc
    _ ≤ q ^ (3 * n) / (432 * (n : ℝ) ^ 3 * φ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      change 432 * (n : ℝ) ^ 3 * φ ≤ 512 * (n : ℝ) ^ 3 * φ
      nlinarith [mul_pos (pow_pos hn' 3) hφ]
    _ ≤ _ := hmain

variable [CharP K 2]

/-- A level-`k` triple, reduced modulo the first `j` auxiliary factors. -/
noncomputable def levelTripleResidue (k j : ℕ) (T : PrimeTriple K (levelDegree k)) :
    (AdjoinRoot (AuxiliaryModuli.product K j))ˣ :=
  T.residueUnit (AuxiliaryModuli.product K j)
    (fun f => AuxiliaryModuli.product_isCoprime_even_prime K (levelDegree_even k) f j)

omit [DecidableEq K] in
theorem eventually_prefix_tripleSupply :
    ∀ᶠ k in atTop, ∀ u : (AdjoinRoot (AuxiliaryModuli.product K (prefixLength k)))ˣ,
      (Fintype.card K : ℝ) ^ (3 * levelDegree k) /
        (512 * (levelDegree k : ℝ) ^ 3 * Nat.card
          (AdjoinRoot (AuxiliaryModuli.product K (prefixLength k)))ˣ) ≤
      Nat.card {T : PrimeTriple K (levelDegree k) // levelTripleResidue k (prefixLength k) T =
        u} := by
  filter_upwards [AuxiliaryModuli.eventually_prefix_prime_lower (K := K),
    eventually_six_le_prefix_primeSupply (K := K), eventually_prefixDegree_lt_levelDegree]
      with k hprimes hsize hdeg
  intro u
  apply primeTriple_fiber_lower_of_primeSupply _ (AuxiliaryModuli.product_monic K _)
    (lt_of_le_of_lt (Nat.zero_le _) hdeg)
    (fun f => AuxiliaryModuli.product_isCoprime_even_prime K (levelDegree_even k) f _)
  · exact hsize _ (AuxiliaryModuli.product_monic K _) (AuxiliaryModuli.product_natDegree K _)
  · exact hprimes

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/QuotientPrefixes.lean` -/

/-! Uniform extension of a unit residue from a prefix modulus. -/

namespace Elementary.AuxiliaryModuli

open _root_.Polynomial PolynomialCharacters FiniteFiberCounts

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [Fintype K] in
noncomputable instance quotientFinite [Finite K] (k : ℕ) : Finite (AdjoinRoot (product K k)) := by
  exact Finite.of_injective (quotientEquiv K k) (quotientEquiv K k).injective

noncomputable instance quotientUnitsFintype (k : ℕ) : Fintype (AdjoinRoot (product K k))ˣ :=
  Fintype.ofFinite _

noncomputable def prefixVectorMap {h k : ℕ} (hhk : h ≤ k) :
    (∀ i : Fin k, (ResidueField K i)ˣ) →* (∀ i : Fin h, (ResidueField K i)ˣ) where
  toFun v i := v ⟨i.1, lt_of_lt_of_le i.2 hhk⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [DecidableEq K] in
theorem prefixVectorMap_surjective {h k : ℕ} (hhk : h ≤ k) :
    Function.Surjective (prefixVectorMap K hhk) := by
  intro v
  refine ⟨fun j => if hj : j.1 < h then v ⟨j.1, hj⟩ else 1, ?_⟩
  ext i
  simp only [prefixVectorMap, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos i.2]

noncomputable def quotientProjection {h k : ℕ} (hhk : h ≤ k) :
    (AdjoinRoot (product K k))ˣ →* (AdjoinRoot (product K h))ˣ :=
  (quotientUnitsEquiv K h).symm.toMonoidHom.comp
    ((prefixVectorMap K hhk).comp (quotientUnitsEquiv K k).toMonoidHom)

omit [DecidableEq K] in
theorem quotientProjection_coordinates {h k : ℕ} (hhk : h ≤ k)
    (u : (AdjoinRoot (product K k))ˣ) :
    quotientUnitsEquiv K h (quotientProjection K hhk u) =
      prefixVectorMap K hhk (quotientUnitsEquiv K k u) :=
  (quotientUnitsEquiv K h).apply_symm_apply _

omit [DecidableEq K] in
theorem quotientProjection_surjective {h k : ℕ} (hhk : h ≤ k) :
    Function.Surjective (quotientProjection K hhk) := by
  intro u
  obtain ⟨v, hv⟩ := prefixVectorMap_surjective K hhk (quotientUnitsEquiv K h u)
  refine ⟨(quotientUnitsEquiv K k).symm v, ?_⟩
  apply (quotientUnitsEquiv K h).injective
  rw [quotientProjection_coordinates, MulEquiv.apply_symm_apply, hv]

omit [DecidableEq K] in
theorem quotientProjection_levelTripleResidue (l : ℕ) {h k : ℕ} (hhk : h ≤ k)
    (T : PrimeTriple K (levelDegree l)) :
    quotientProjection K hhk (levelTripleResidue l k T) = levelTripleResidue l h T := by
  apply (quotientUnitsEquiv K h).injective
  rw [quotientProjection_coordinates]
  ext i
  change (↑(quotientUnitsEquiv K k (levelTripleResidue l k T)
      ⟨i.1, lt_of_lt_of_le i.2 hhk⟩) : ResidueField K i) =
        ↑(quotientUnitsEquiv K h (levelTripleResidue l h T) i)
  rw [quotientUnitsEquiv_val_apply, quotientUnitsEquiv_val_apply]
  simp only [levelTripleResidue, PrimeTriple.residueUnit_val, quotientEquiv_mk_apply]

omit [DecidableEq K] in
/-- Every prefix class has the same number of full unit-residue extensions. -/
theorem quotientProjection_fiberCard_mul {h k : ℕ} (hhk : h ≤ k)
    (u : (AdjoinRoot (product K h))ˣ) :
    fiberCard (quotientProjection K hhk) u * Nat.card (AdjoinRoot (product K h))ˣ =
      Nat.card (AdjoinRoot (product K k))ˣ := by
  have heq (v : (AdjoinRoot (product K h))ˣ) :
      fiberCard (quotientProjection K hhk) v = fiberCard (quotientProjection K hhk) u :=
    Nat.card_congr (MonoidHom.fiberEquivOfSurjective (quotientProjection_surjective K hhk) v u)
  have hs := sum_fiberCard (quotientProjection K hhk)
  simp only [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  simpa only [Nat.card_eq_fintype_card, mul_comm] using hs

end Elementary.AuxiliaryModuli

/-! ### Upstream module `ErdosProblems/Erdos157/GoodFibers.lean` -/

/-! Many large, disjoint triple-product fibers above every short-prefix class. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters FiniteFiberCounts AuxiliaryModuli _root_.Filter

theorem fiber_mass_comparison (q φ N : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (n m : ℕ) (hn : 0 < n) (hm : m ≤ 3 * n) (hN : N * φ ≤ q ^ m) :
    2 * N * (1 / (1024 * (n : ℝ) ^ 3)) * q ^ (3 * n - m) ≤
      q ^ (3 * n) / (512 * (n : ℝ) ^ 3 * φ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (N * φ) * q ^ (3 * n - m) := by field_simp; ring
    _ ≤ q ^ m * q ^ (3 * n - m) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = q ^ (3 * n) := by rw [← pow_add, Nat.add_sub_of_le hm]

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def fiberThreshold (k : ℕ) : ℝ :=
  (Fintype.card K : ℝ) ^ (3 * levelDegree k - k ^ 2) / (1024 * (levelDegree k : ℝ) ^ 3)

noncomputable def GoodResidue (k : ℕ) (v : (AdjoinRoot (product K k))ˣ) : Prop :=
  fiberThreshold (K := K) k ≤ (fiberCard (levelTripleResidue k k) v : ℝ)

omit [DecidableEq K] in
theorem good_extensions_lower (k h : ℕ) (hhk : h ≤ k) (hn : 0 < levelDegree k)
    (u : (AdjoinRoot (product K h))ˣ)
    (hmass : (Fintype.card K : ℝ) ^ (3 * levelDegree k) /
      (512 * (levelDegree k : ℝ) ^ 3 * Nat.card (AdjoinRoot (product K h))ˣ) ≤
        fiberCard (levelTripleResidue k h) u) :
    (fiberCard (quotientProjection K hhk) u : ℝ) / (1024 * (levelDegree k : ℝ) ^ 3) ≤
      Nat.card {v : {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = u} //
        GoodResidue k v.1} := by
  classical
  let f : PrimeTriple K (levelDegree k) → (AdjoinRoot (product K k))ˣ := levelTripleResidue k k
  let p := quotientProjection K hhk
  let A := {T : PrimeTriple K (levelDegree k) // p (f T) = u}
  let B := {v : (AdjoinRoot (product K k))ˣ // p v = u}
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  let F : A → B := fiberRestriction f p u
  let q : ℝ := Fintype.card K
  let φ : ℝ := Nat.card (AdjoinRoot (product K h))ˣ
  let N : ℝ := Fintype.card B
  let ε : ℝ := 1 / (1024 * (levelDegree k : ℝ) ^ 3)
  let U : ℝ := q ^ (3 * levelDegree k - k ^ 2)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hφ : 0 < φ := by dsimp only [φ]; exact_mod_cast Nat.card_pos
  have hn' : (0 : ℝ) < levelDegree k := by exact_mod_cast hn
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hU : 0 < U := pow_pos hq _
  have hcardA : Fintype.card A = fiberCard (levelTripleResidue k h) u := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro T
    change quotientProjection K hhk (levelTripleResidue k k T) = u ↔ _
    rw [quotientProjection_levelTripleResidue]
  have hN : N * φ ≤ q ^ (k ^ 2) := by
    have hproj := quotientProjection_fiberCard_mul K hhk u
    have hcap := natCard_adjoinRoot_units_le (product K k) (product_monic K k)
    rw [product_natDegree] at hcap
    have hB : Fintype.card B = fiberCard p u := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    have hncard :
        Fintype.card B * Nat.card (AdjoinRoot (product K h))ˣ ≤ Fintype.card K ^ (k ^ 2) := by
      rw [hB]
      exact hproj.trans_le hcap
    dsimp only [N, φ, q]
    exact_mod_cast hncard
  have hmass' : 2 * (Fintype.card B : ℝ) * ε * U ≤ Fintype.card A := by
    calc
      _ ≤ q ^ (3 * levelDegree k) / (512 * (levelDegree k : ℝ) ^ 3 * φ) :=
        fiber_mass_comparison q φ N hq hφ _ _ hn (square_le_triple_levelDegree k) hN
      _ ≤ (fiberCard (levelTripleResidue k h) u : ℝ) := hmass
      _ = _ := by rw [hcardA]
  have hcap : ∀ v : B, (fiberCard F v : ℝ) ≤ U := by
    intro v
    change (fiberCard (fiberRestriction f p u) v : ℝ) ≤ U
    rw [fiberCard_restriction]
    have hb := PrimeTriple.residueUnit_fiber_card_le (product K k) (product_monic K k)
      (by rw [product_natDegree]; exact square_le_triple_levelDegree k)
      (fun f => product_isCoprime_even_prime K (levelDegree_even k) f k) v.1
    rw [product_natDegree] at hb
    dsimp only [fiberCard, f, U, q, levelTripleResidue]
    exact_mod_cast hb
  have hgood := many_large_fibers_fraction F ε U hε hU hmass' hcap
  have hpred (v : B) : ε * U ≤ (fiberCard F v : ℝ) ↔ GoodResidue k v.1 := by
    change ε * U ≤ (fiberCard (fiberRestriction f p u) v : ℝ) ↔ _
    rw [fiberCard_restriction]
    have hthreshold : ε * U = fiberThreshold (K := K) k := by
      dsimp only [ε, U, q, fiberThreshold]
      ring
    rw [hthreshold]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight hpred)] at hgood
  have hB : Fintype.card B = fiberCard p u := by rw [← Nat.card_eq_fintype_card]; rfl
  rw [hB] at hgood
  have hleft : ε * (fiberCard p u : ℝ) =
      (fiberCard p u : ℝ) / (1024 * (levelDegree k : ℝ) ^ 3) := by
    dsimp only [ε]
    ring
  rw [hleft] at hgood
  exact hgood

omit [DecidableEq K] in
theorem eventually_good_extensions :
    ∀ᶠ k in atTop, prefixLength k ≤ k ∧ ∀ (hhk : prefixLength k ≤ k)
      (u : (AdjoinRoot (product K (prefixLength k)))ˣ),
      (fiberCard (quotientProjection K hhk) u : ℝ) / (1024 * (levelDegree k : ℝ) ^ 3) ≤
        Nat.card {v : {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = u} //
          GoodResidue k v.1} := by
  filter_upwards [eventually_prefixLength_le, eventually_prefix_tripleSupply (K := K),
    eventually_prefixDegree_lt_levelDegree] with k hk hmass hdeg
  refine ⟨hk, fun hhk u => ?_⟩
  exact good_extensions_lower k (prefixLength k) hhk (lt_of_le_of_lt (Nat.zero_le _) hdeg) u
    (hmass u)

omit [DecidableEq K] in
theorem levelTripleResidue_fiber_pairwise_disjoint (k : ℕ) (hk : 4 ≤ k)
    (u : (AdjoinRoot (product K k))ˣ) :
    Set.Pairwise {T : PrimeTriple K (levelDegree k) | levelTripleResidue k k T = u}
      (fun U V => Disjoint U.1 V.1) := by
  apply PrimeTriple.residueUnit_fiber_pairwise_disjoint
  rw [product_natDegree]
  exact double_levelDegree_lt_square k hk

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TagFields.lean` -/

/-!
# The characteristic-seven tag fields

Block indices are zero-based: block `i` uses the field with `7^(i+2)`
elements, recorded in `i+2` base-seven coordinates.
-/

namespace Elementary

instance seven_isPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The tag field for block `i`. -/
abbrev TagField (i : ℕ) := GaloisField 7 (i + 2)

noncomputable instance tagFieldFintype (i : ℕ) : Fintype (TagField i) :=
  Fintype.ofFinite _

noncomputable instance tagFieldDecidableEq (i : ℕ) : DecidableEq (TagField i) :=
  Classical.decEq _

theorem card_tagField (i : ℕ) : Fintype.card (TagField i) = 7 ^ (i + 2) := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 7 (i + 2) (by omega)

/-- The base-seven vector representation used by the integer encoding. -/
noncomputable def tagCoordinates (i : ℕ) :
    TagField i ≃ₗ[ZMod 7] (Fin (i + 2) → ZMod 7) :=
  (Module.finBasisOfFinrankEq (ZMod 7) (TagField i)
    (GaloisField.finrank 7 (by omega))).equivFun

/-- Equality of the encoded first and second moments recovers the tag pair. -/
theorem tag_pair_decoding (i : ℕ) (a b c d : TagField i)
    (hsum : ∀ j, tagCoordinates i a j + tagCoordinates i b j =
      tagCoordinates i c j + tagCoordinates i d j)
    (hsq : ∀ j, tagCoordinates i (a ^ 2) j + tagCoordinates i (b ^ 2) j =
      tagCoordinates i (c ^ 2) j + tagCoordinates i (d ^ 2) j) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h2 : (2 : TagField i) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (TagField i) 7 2).mp h
    norm_num at this
  apply Parabola.pair_eq_of_sum_and_sq_sum h2
  · apply (tagCoordinates i).injective
    ext j
    simpa using hsum j
  · apply (tagCoordinates i).injective
    ext j
    simpa using hsq j

/-- Each sufficiently high tag field supplies the required number of trials. -/
theorem tagField_disjoint_trials (i n : ℕ) (hn : 1 ≤ n) (hsize : n ≤ 7 ^ i)
    (u v : TagField i) :
    ∃ T : Fin n → TagField i × TagField i × TagField i,
      (∀ j, Parabola.IsTriple u v (T j)) ∧
      (∀ j, 2 ≤ (Parabola.support (T j)).card) ∧
      Pairwise (fun j k => Disjoint (Parabola.support (T j)) (Parabola.support (T k))) := by
  apply Parabola.exists_disjoint_triples u v n hn
  rw [card_tagField, pow_add]
  norm_num
  nlinarith

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/ResidueLogs.lean` -/

/-! Discrete logarithms and cancellation of the tag-dependent masks. -/

namespace Elementary

namespace CyclicLog

variable {G : Type*} [Group G] [IsCyclic G]

noncomputable def log (u : G) : ZMod (Nat.card G) :=
  Multiplicative.toAdd ((zmodCyclicMulEquiv (G := G) inferInstance).symm u)

noncomputable def ofLog (a : ZMod (Nat.card G)) : G :=
  zmodCyclicMulEquiv (G := G) inferInstance (Multiplicative.ofAdd a)

theorem log_mul (u v : G) : log (u * v) = log u + log v := by
  change Multiplicative.toAdd ((zmodCyclicMulEquiv (G := G) inferInstance).symm (u * v)) = _
  rw [map_mul]
  rfl

theorem log_injective : Function.Injective (log (G := G)) := by
  intro u v h
  apply (zmodCyclicMulEquiv (G := G) inferInstance).symm.injective
  exact h

theorem log_ofLog (a : ZMod (Nat.card G)) : log (ofLog (G := G) a) = a := by
  simp only [log, ofLog, MulEquiv.symm_apply_apply]
  rfl

theorem ofLog_log (u : G) : ofLog (log u) = u := by
  change (zmodCyclicMulEquiv (G := G) inferInstance)
    ((zmodCyclicMulEquiv (G := G) inferInstance).symm u) = u
  exact MulEquiv.apply_symm_apply _ _

noncomputable def equiv : G ≃ ZMod (Nat.card G) where
  toFun := log
  invFun := ofLog
  left_inv := ofLog_log
  right_inv := log_ofLog

end CyclicLog

open AuxiliaryModuli

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

abbrev LogDigit (i : ℕ) := ZMod (Nat.card (ResidueField K i)ˣ)

noncomputable def maskedLog (i : ℕ) (τ : TagField i → LogDigit K i)
    (t : TagField i) (u : (ResidueField K i)ˣ) : LogDigit K i := CyclicLog.log u + τ t

omit [DecidableEq K] in
/-- The two tag moments determine the masks in a pair sum. Hence equality
of the masked logarithm sums recovers the product residue. -/
theorem maskedLog_pair_decoding (i : ℕ) (τ : TagField i → LogDigit K i)
    (t₁ t₂ t₃ t₄ : TagField i) (u₁ u₂ u₃ u₄ : (ResidueField K i)ˣ)
    (htag : ∀ j, tagCoordinates i t₁ j + tagCoordinates i t₂ j =
      tagCoordinates i t₃ j + tagCoordinates i t₄ j)
    (hsquare : ∀ j, tagCoordinates i (t₁ ^ 2) j + tagCoordinates i (t₂ ^ 2) j =
      tagCoordinates i (t₃ ^ 2) j + tagCoordinates i (t₄ ^ 2) j)
    (hlog : maskedLog K i τ t₁ u₁ + maskedLog K i τ t₂ u₂ =
      maskedLog K i τ t₃ u₃ + maskedLog K i τ t₄ u₄) : u₁ * u₂ = u₃ * u₄ := by
  have hmask : τ t₁ + τ t₂ = τ t₃ + τ t₄ := by
    rcases tag_pair_decoding i t₁ t₂ t₃ t₄ htag hsquare with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  apply CyclicLog.log_injective
  rw [CyclicLog.log_mul, CyclicLog.log_mul]
  dsimp only [maskedLog] at hlog
  linear_combination hlog - hmask

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/Masks.lean` -/

/-!
# Independent mask sums

Disjoint nonconstant triple supports induce a surjective homomorphism from
all tag masks to the vector of trial sums. The finite fibers therefore have
equal cardinality. This is the algebraic source of the independent uniform
trials used in the construction.
-/

namespace Elementary.Masks

open Parabola
variable {K G : Type*} [DecidableEq K] [AddCommGroup G]

/-- The mask sum at an ordered tag triple. -/
def maskSum (t : K × K × K) : (K → G) →+ G where
  toFun τ := τ t.1 + τ t.2.1 + τ t.2.2
  map_zero' := by simp
  map_add' τ σ := by simp only [Pi.add_apply]; abel

omit [DecidableEq K] in
theorem maskSum_apply (t : K × K × K) (τ : K → G) :
    maskSum t τ = τ t.1 + τ t.2.1 + τ t.2.2 := rfl

theorem maskSum_single_of_not_mem {t : K × K × K} {a : K}
    (ha : a ∉ support t) (y : G) : maskSum t (Pi.single a y) = 0 := by
  simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp [maskSum_apply, Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2]

/-- Choose one tag that occurs exactly once. -/
theorem exists_single_coordinate {t : K × K × K} (ht : 2 ≤ (support t).card) :
    ∃ a ∈ support t, ∀ y : G, maskSum t (Pi.single a y) = y := by
  rcases singleton_coordinate_of_two_le_card ht with h | h | h
  · refine ⟨t.1, by simp [support], ?_⟩
    intro y
    simp [maskSum_apply, Ne.symm h.1, Ne.symm h.2]
  · refine ⟨t.2.1, by simp [support], ?_⟩
    intro y
    simp [maskSum_apply, Ne.symm h.1, Ne.symm h.2]
  · refine ⟨t.2.2, by simp [support], ?_⟩
    intro y
    simp [maskSum_apply, Ne.symm h.1, Ne.symm h.2]

/-- All trial mask sums at once. -/
def maskSums {ι : Type*} (T : ι → K × K × K) : (K → G) →+ (ι → G) where
  toFun τ i := maskSum (T i) τ
  map_zero' := by ext i; exact map_zero _
  map_add' τ σ := by ext i; exact map_add _ _ _

/-- Each prescribed vector of trial sums can be attained independently. -/
theorem maskSums_surjective {ι : Type*} [Finite ι] (T : ι → K × K × K)
    (hcard : ∀ i, 2 ≤ (support (T i)).card)
    (hdisj : Pairwise (fun i j => Disjoint (support (T i)) (support (T j)))) :
    Function.Surjective (maskSums (G := G) T) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  choose a ha hsingle using fun i => exists_single_coordinate (G := G) (hcard i)
  intro y
  refine ⟨∑ i, Pi.single (a i) (y i), ?_⟩
  ext j
  change maskSum (T j) (∑ i, Pi.single (a i) (y i)) = y j
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · exact hsingle j (y j)
  · intro i _ hij
    apply maskSum_single_of_not_mem
    intro hmem
    exact Finset.disjoint_left.mp (hdisj hij) (ha i) hmem
  · simp

section FiniteCounting

variable {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
  [DecidableEq B]

omit [Fintype B] in
/-- A surjective homomorphism has equal finite fibers. -/
theorem card_hom_fibers_eq (f : A →+ B) (hf : Function.Surjective f) (x y : B) :
    (Finset.univ.filter fun a => f a = x).card =
      (Finset.univ.filter fun a => f a = y).card := by
  classical
  have h := Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective hf x y)
  simpa only [Set.mem_preimage, Set.mem_singleton_iff, Fintype.card_subtype] using h

/-- Exact pullback counting, with no division or nonzero-denominator side conditions. -/
theorem card_hom_preimage_mul (f : A →+ B) (hf : Function.Surjective f) (s : Finset B) :
    (Finset.univ.filter fun a => f a ∈ s).card * Fintype.card B =
      Fintype.card A * s.card := by
  classical
  let c := (Finset.univ.filter fun a => f a = 0).card
  have hfib : ∀ b, (Finset.univ.filter fun a => f a = b).card = c :=
    fun b => card_hom_fibers_eq f hf b 0
  have hall : Fintype.card A = Fintype.card B * c := by
    calc
      _ = ∑ b : B, (Finset.univ.filter fun a => f a = b).card := by
        exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ = _ := by simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hs : (Finset.univ.filter fun a => f a ∈ s).card = s.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ s f]
    simp only [hfib, Finset.sum_const, smul_eq_mul]
  rw [hs, hall]
  ring

end FiniteCounting

end Elementary.Masks

/-! ### Upstream module `ErdosProblems/Erdos157/UniformTrials.lean` -/

/-! Uniform independent trials from a surjective finite additive homomorphism. -/

namespace Elementary.UniformTrials

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]
    [DecidableEq G]

def missed {n : ℕ} (f : A →+ (Fin n → G)) (s : Finset G) : Finset A :=
  Finset.univ.filter (fun a => ∀ j, f a j ∉ s)

theorem missed_card {n : ℕ} (f : A →+ (Fin n → G)) (hf : Function.Surjective f) (s : Finset G) :
    (missed f s).card * Fintype.card G ^ n = Fintype.card A * (Fintype.card G - s.card) ^ n := by
  have h := Masks.card_hom_preimage_mul f hf (Fintype.piFinset (fun _ : Fin n => sᶜ))
  simpa only [Fintype.mem_piFinset, Finset.mem_compl, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_piFinset_const, Finset.card_compl, missed] using h

theorem missed_density {n : ℕ} (f : A →+ (Fin n → G)) (hf : Function.Surjective f) (s : Finset G) :
    ((missed f s).card : ℝ) / Fintype.card A = (1 - (s.card : ℝ) / Fintype.card G) ^ n := by
  have h := missed_card f hf s
  have hsub : s.card ≤ Fintype.card G := Finset.card_le_univ s
  have hr : ((missed f s).card : ℝ) * (Fintype.card G : ℝ) ^ n =
      (Fintype.card A : ℝ) * ((Fintype.card G : ℝ) - s.card) ^ n := by exact_mod_cast h
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hratio : 1 - (s.card : ℝ) / Fintype.card G =
      ((Fintype.card G : ℝ) - s.card) / Fintype.card G := by rw [sub_div, div_self hG.ne']
  rw [hratio, div_pow]
  apply (div_eq_div_iff hA.ne' (pow_ne_zero _ hG.ne')).mpr
  simpa only [mul_comm] using hr

theorem missed_density_le_exp {n : ℕ} (f : A →+ (Fin n → G)) (hf : Function.Surjective f)
  (s : Finset G) :
    ((missed f s).card : ℝ) / Fintype.card A ≤
      Real.exp (-(n : ℝ) * ((s.card : ℝ) / Fintype.card G)) := by
  rw [missed_density f hf s]
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsub : (s.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ s
  have hnonneg : 0 ≤ 1 - (s.card : ℝ) / Fintype.card G := by
    have h := (div_le_one hG).mpr hsub
    linarith
  calc
    _ ≤ (Real.exp (-((s.card : ℝ) / Fintype.card G))) ^ n :=
      pow_le_pow_left₀ hnonneg (Real.one_sub_le_exp_neg _) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

section VaryingCoordinates

variable {I : Type*} {A' G' : I → Type*} [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (G' i)]

def piTrials {n : ℕ} (f : ∀ i, A' i →+ (Fin n → G' i)) :
    (∀ i, A' i) →+ (Fin n → ∀ i, G' i) where
  toFun a j i := f i (a i) j
  map_zero' := by ext j i; exact congrFun (map_zero (f i)) j
  map_add' a b := by ext j i; exact congrFun (map_add (f i) (a i) (b i)) j

theorem piTrials_surjective {n : ℕ} (f : ∀ i, A' i →+ (Fin n → G' i))
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective (piTrials f) := by
  intro y
  choose a ha using (fun i => hf i (fun j => y j i))
  refine ⟨a, ?_⟩
  funext j i
  exact congrFun (ha i) j

variable {T : I → Type*} [∀ i, DecidableEq (T i)]

def varyingMaskSums {n : ℕ} (t : ∀ i, Fin n → T i × T i × T i) :
    (∀ i, T i → G' i) →+ (Fin n → ∀ i, G' i) := piTrials (fun i => Masks.maskSums (t i))

theorem varyingMaskSums_surjective {n : ℕ} (t : ∀ i, Fin n → T i × T i × T i)
    (hcard : ∀ i j, 2 ≤ (Parabola.support (t i j)).card)
    (hdisjoint : ∀ i, Pairwise (fun j k => Disjoint (Parabola.support (t i j))
      (Parabola.support (t i k)))) :
    Function.Surjective (varyingMaskSums (G' := G') t) :=
  piTrials_surjective _ (fun i => Masks.maskSums_surjective (t i) (hcard i) (hdisjoint i))

end VaryingCoordinates
end Elementary.UniformTrials

/-! ### Upstream module `ErdosProblems/Erdos157/FiniteDensity.lean` -/

/-! Uniform densities, change of finite coordinates, and conditioning. -/

namespace Elementary

noncomputable def finiteDensity {A : Type*} (p : A → Prop) : ℝ :=
  (Nat.card {a // p a} : ℝ) / Nat.card A

theorem finiteDensity_equiv {A B : Type*} (e : A ≃ B) (p : B → Prop) :
    finiteDensity (fun a => p (e a)) = finiteDensity p := by
  unfold finiteDensity
  rw [Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)), Nat.card_congr e]

theorem finiteDensity_congr {A : Type*} {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    finiteDensity p = finiteDensity q := by
  unfold finiteDensity
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]

theorem finiteDensity_mono {A : Type*} [Finite A] {p q : A → Prop}
    (h : ∀ a, p a → q a) : finiteDensity p ≤ finiteDensity q := by
  unfold finiteDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun a : {a // p a} => (⟨a.1, h a.1 a.2⟩ : {a // q a}))
    (fun _ _ he => Subtype.ext (congrArg (fun a : {a // q a} => a.1) he))

theorem finiteDensity_finset {A : Type*} [Fintype A] (s : Finset A) :
    finiteDensity (fun a => a ∈ s) = (s.card : ℝ) / Fintype.card A := by
  simp only [finiteDensity, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem finiteDensity_exists_le_sum {A I : Type*} [Finite A] [Fintype I]
    (p : I → A → Prop) :
    finiteDensity (fun a => ∃ i, p i a) ≤ ∑ i, finiteDensity (p i) := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let f : (Σ i, {a // p i a}) → {a // ∃ i, p i a} :=
    fun x => ⟨x.2.1, x.1, x.2.2⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨i, hi⟩ := a.2
    exact ⟨⟨i, a.1, hi⟩, Subtype.ext rfl⟩
  have hc : Fintype.card {a // ∃ i, p i a} ≤ ∑ i, Fintype.card {a // p i a} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_le_of_surjective f hf
  simp only [finiteDensity, Nat.card_eq_fintype_card, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hc

theorem finiteDensity_exists_le {A I : Type*} [Finite A] [Fintype I]
    (p : I → A → Prop) (δ : ℝ) (h : ∀ i, finiteDensity (p i) ≤ δ) :
    finiteDensity (fun a => ∃ i, p i a) ≤ Fintype.card I * δ := by
  calc
    _ ≤ ∑ i, finiteDensity (p i) := finiteDensity_exists_le_sum p
    _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A bound holding after every value of one group of coordinates has been fixed
also holds before conditioning. -/
theorem finiteDensity_prod_le {A B : Type*} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (p : A → B → Prop) (δ : ℝ)
    (h : ∀ a, finiteDensity (p a) ≤ δ) :
    finiteDensity (fun x : A × B => p x.1 x.2) ≤ δ := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hAB : (0 : ℝ) < Fintype.card A * Fintype.card B := by
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α := A)) hB
  have hs (a : A) : (Fintype.card {b // p a b} : ℝ) ≤ δ * Fintype.card B := by
    have ha := h a
    simp only [finiteDensity, Nat.card_eq_fintype_card] at ha
    exact (div_le_iff₀ hB).mp ha
  have hc : Fintype.card {x : A × B // p x.1 x.2} =
      ∑ a : A, Fintype.card {b // p a b} := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Fintype.card_sigma]
  simp only [finiteDensity, Nat.card_eq_fintype_card, hc, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_sum]
  apply (div_le_iff₀ hAB).mpr
  calc
    _ ≤ ∑ _a : A, δ * Fintype.card B := Finset.sum_le_sum (fun a _ => hs a)
    _ = δ * ((Fintype.card A : ℝ) * Fintype.card B) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem finiteDensity_split_le {I : Type*} {X : I → Type*} (p : I → Prop)
    [DecidablePred p] [Finite I] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (bad : (∀ i, X i) → Prop) (δ : ℝ)
    (h : ∀ a : (∀ i : {i // p i}, X i),
      finiteDensity (fun b => bad ((Equiv.piEquivPiSubtypeProd p X).symm (a, b))) ≤ δ) :
    finiteDensity bad ≤ δ := by
  classical
  let A := ∀ i : {i // p i}, X i
  let B := ∀ i : {i // ¬p i}, X i
  let e : (∀ i, X i) ≃ A × B := Equiv.piEquivPiSubtypeProd p X
  have hp : finiteDensity (fun x : A × B => bad (e.symm x)) ≤ δ :=
    finiteDensity_prod_le (A := A) (B := B) (fun a b => bad (e.symm (a, b))) δ h
  rwa [finiteDensity_equiv e.symm bad] at hp

namespace UniformTrials

theorem finiteDensity_missed_le_exp {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [Finite A] [Finite G] {n : ℕ} (f : A →+ (Fin n → G))
    (hf : Function.Surjective f) (p : G → Prop) :
    finiteDensity (fun a => ∀ j, ¬ p (f a j)) ≤ Real.exp (-(n : ℝ) * finiteDensity p) := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  let s := Finset.univ.filter p
  have hp : finiteDensity p = (s.card : ℝ) / Fintype.card G := by
    rw [← finiteDensity_finset s]
    exact finiteDensity_congr (fun a => by simp [s])
  have ha : finiteDensity (fun a => ∀ j, ¬ p (f a j)) =
      ((missed f s).card : ℝ) / Fintype.card A := by
    rw [← finiteDensity_finset (missed f s)]
    exact finiteDensity_congr (fun a => by simp [missed, s])
  rw [ha, hp]
  exact missed_density_le_exp f hf s

end UniformTrials
end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LogFibers.lean` -/

/-! The good-residue estimate in independent logarithmic coordinates. -/

namespace Elementary

open AuxiliaryModuli _root_.Polynomial FiniteFiberCounts

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

abbrev LogVector (k : ℕ) := ∀ i : Fin k, LogDigit K i

noncomputable def unitLogEquiv (k : ℕ) :
    (AdjoinRoot (product K k))ˣ ≃ LogVector K k :=
  (quotientUnitsEquiv K k).toEquiv.trans (Equiv.piCongrRight (fun _ => CyclicLog.equiv))

def logPrefix {h k : ℕ} (hhk : h ≤ k) (v : LogVector K k) : LogVector K h :=
  fun i => v ⟨i.1, lt_of_lt_of_le i.2 hhk⟩

omit [DecidableEq K] in
theorem logPrefix_unitLogEquiv {h k : ℕ} (hhk : h ≤ k)
    (v : (AdjoinRoot (product K k))ˣ) :
    logPrefix K hhk (unitLogEquiv K k v) =
      unitLogEquiv K h (quotientProjection K hhk v) := by
  funext i
  change CyclicLog.log (quotientUnitsEquiv K k v ⟨i.1, lt_of_lt_of_le i.2 hhk⟩) =
    CyclicLog.log (quotientUnitsEquiv K h (quotientProjection K hhk v) i)
  rw [quotientProjection_coordinates]
  rfl

abbrev HighIndex (h k : ℕ) := {i : Fin k // ¬i.1 < h}
abbrev HighLogVector (h k : ℕ) := ∀ i : HighIndex h k, LogDigit K i.1

def joinLogVectors {h k : ℕ} (_hhk : h ≤ k)
    (u : LogVector K h) (v : HighLogVector K h k) : LogVector K k :=
  fun i => if hi : i.1 < h then u ⟨i.1, hi⟩ else v ⟨i, hi⟩

omit [DecidableEq K] in
theorem logPrefix_join {h k : ℕ} (hhk : h ≤ k)
    (u : LogVector K h) (v : HighLogVector K h k) :
    logPrefix K hhk (joinLogVectors K hhk u v) = u := by
  funext i
  simp only [logPrefix, joinLogVectors, dif_pos i.2]

noncomputable def logExtensionEquiv {h k : ℕ} (hhk : h ≤ k)
    (u : (AdjoinRoot (product K h))ˣ) :
    HighLogVector K h k ≃ {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = u} where
  toFun w := ⟨(unitLogEquiv K k).symm (joinLogVectors K hhk (unitLogEquiv K h u) w), by
    apply (unitLogEquiv K h).injective
    rw [← logPrefix_unitLogEquiv, Equiv.apply_symm_apply, logPrefix_join]⟩
  invFun v i := unitLogEquiv K k v.1 i.1
  left_inv w := by
    funext i
    simp only [Equiv.apply_symm_apply, joinLogVectors, dif_neg i.2]
  right_inv v := by
    apply Subtype.ext
    apply (unitLogEquiv K k).injective
    rw [Equiv.apply_symm_apply]
    funext i
    dsimp only [joinLogVectors]
    split_ifs with hi
    · have hp := congrFun (logPrefix_unitLogEquiv K hhk v.1) ⟨i.1, hi⟩
      rw [v.2] at hp
      exact hp.symm
    · rfl

noncomputable def GoodLogVector (k : ℕ) (v : LogVector K k) : Prop :=
  GoodResidue k ((unitLogEquiv K k).symm v)

omit [DecidableEq K] in
theorem good_log_extensions_density {h k : ℕ} (hhk : h ≤ k)
    (hg : ∀ u : (AdjoinRoot (product K h))ˣ,
      (fiberCard (quotientProjection K hhk) u : ℝ) / (1024 * (levelDegree k : ℝ) ^ 3) ≤
        Nat.card {v : {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = u} //
          GoodResidue k v.1}) (u : LogVector K h) :
    1 / (1024 * (levelDegree k : ℝ) ^ 3) ≤
      finiteDensity (fun v => GoodLogVector K k (joinLogVectors K hhk u v)) := by
  let r := (unitLogEquiv K h).symm u
  let e := logExtensionEquiv K hhk r
  have hp : finiteDensity (fun v => GoodLogVector K k (joinLogVectors K hhk u v)) =
      finiteDensity (fun v : {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = r} =>
        GoodResidue k v.1) := by
    rw [← finiteDensity_equiv e]
    apply finiteDensity_congr
    intro v
    change GoodResidue k ((unitLogEquiv K k).symm (joinLogVectors K hhk u v)) ↔
      GoodResidue k ((unitLogEquiv K k).symm
        (joinLogVectors K hhk ((unitLogEquiv K h) ((unitLogEquiv K h).symm u)) v))
    rw [Equiv.apply_symm_apply]
  rw [hp]
  have hc : (0 : ℝ) < fiberCard (quotientProjection K hhk) r := by
    have hn : 0 < Nat.card {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = r} := by
      let ⟨v, hv⟩ := quotientProjection_surjective K hhk r
      let :
          Nonempty {v : (AdjoinRoot (product K k))ˣ // quotientProjection K hhk v = r} := ⟨⟨v, hv⟩⟩
      exact Nat.card_pos
    exact_mod_cast hn
  unfold finiteDensity
  change _ ≤ _ / (fiberCard (quotientProjection K hhk) r : ℝ)
  apply (le_div_iff₀ hc).mpr
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hg r

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/MaskTrialFamilies.lean` -/

/-! Trial tag triples with a fixed low prefix and disjoint high supports. -/

namespace Elementary

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

structure MaskTarget (k : ℕ) where
  logarithm : LogVector K k
  firstMoment : ∀ i : Fin k, TagField i
  secondMoment : ∀ i : Fin k, TagField i

abbrev LevelMasks (k : ℕ) := ∀ i : Fin k, TagField i → LogDigit K i

structure MaskTrialFamily {k : ℕ} (z : MaskTarget K k) (h n : ℕ) where
  triple : ∀ i : Fin k, Fin n → TagField i × TagField i × TagField i
  moments : ∀ i j, Parabola.IsTriple (z.firstMoment i) (z.secondMoment i) (triple i j)
  nonconstant : ∀ i j, 2 ≤ (Parabola.support (triple i j)).card
  low_constant : ∀ i, i.1 < h → ∀ j l, triple i j = triple i l
  high_disjoint : ∀ i, ¬i.1 < h →
    Pairwise (fun j l => Disjoint (Parabola.support (triple i j)) (Parabola.support (triple i l)))

omit [DecidableEq K] in
theorem exists_maskTrialFamily {k h n : ℕ} (z : MaskTarget K k)
    (hn : 1 ≤ n) (hsize : n ≤ 7 ^ h) : Nonempty (MaskTrialFamily K z h n) := by
  classical
  have hex (i : Fin k) : ∃ T : Fin n → TagField i × TagField i × TagField i,
      (∀ j, Parabola.IsTriple (z.firstMoment i) (z.secondMoment i) (T j)) ∧
      (∀ j, 2 ≤ (Parabola.support (T j)).card) ∧
      (i.1 < h → ∀ j l, T j = T l) ∧
      (¬i.1 < h → Pairwise (fun j l => Disjoint (Parabola.support (T j))
        (Parabola.support (T l)))) := by
    by_cases hi : i.1 < h
    · obtain ⟨T, hm, hc, _⟩ := tagField_disjoint_trials i 1 (by decide)
        (Nat.one_le_pow _ _ (by decide)) (z.firstMoment i) (z.secondMoment i)
      exact ⟨fun _ => T 0, fun _ => hm 0, fun _ => hc 0, fun _ _ _ => rfl,
        fun hnot => (hnot hi).elim⟩
    · obtain ⟨T, hm, hc, hd⟩ := tagField_disjoint_trials i n hn
        (hsize.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        (z.firstMoment i) (z.secondMoment i)
      exact ⟨T, hm, hc, fun hyes => (hi hyes).elim, fun _ => hd⟩
  choose T hm hc hl hh using hex
  exact ⟨⟨T, hm, hc, hl, hh⟩⟩

noncomputable def trialLogVector {k h n : ℕ} {z : MaskTarget K k}
    (T : MaskTrialFamily K z h n) (τ : LevelMasks K k) (j : Fin n) : LogVector K k :=
  fun i => z.logarithm i - Masks.maskSum (T.triple i j) (τ i)

noncomputable def MaskTargetHit {k : ℕ} (τ : LevelMasks K k) (z : MaskTarget K k) : Prop :=
  ∃ t : ∀ i : Fin k, TagField i × TagField i × TagField i,
    (∀ i, Parabola.IsTriple (z.firstMoment i) (z.secondMoment i) (t i)) ∧
      GoodLogVector K k (fun i => z.logarithm i - Masks.maskSum (t i) (τ i))

omit [DecidableEq K] in
theorem maskTargetHit_of_trial {k h n : ℕ} {z : MaskTarget K k}
    (T : MaskTrialFamily K z h n) (τ : LevelMasks K k) (j : Fin n)
    (hj : GoodLogVector K k (trialLogVector K T τ j)) : MaskTargetHit K τ z :=
  ⟨fun i => T.triple i j, fun i => T.moments i j, hj⟩

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TaggedBlocks.lean` -/

/-! Packed blocks for the tagged integer encoding. -/

namespace Elementary

namespace PackedDigits

/-- Every digit is strictly below half its radix. Thus two strings add without carries. -/
def HalfValid : List (ℕ × ℕ) → Prop
  | [] => True
  | (b, d) :: xs => 2 ≤ b ∧ 2 * d < b ∧ HalfValid xs

theorem halfValid_append (xs ys : List (ℕ × ℕ)) :
    HalfValid (xs ++ ys) ↔ HalfValid xs ∧ HalfValid ys := by
  induction xs with
  | nil => simp [HalfValid]
  | cons p xs ih => rcases p with ⟨b, d⟩; simp [HalfValid, ih, and_assoc]

theorem halfValid_iff_forall (xs : List (ℕ × ℕ)) :
    HalfValid xs ↔ ∀ p ∈ xs, 2 ≤ p.1 ∧ 2 * p.2 < p.1 := by
  induction xs with
  | nil => simp [HalfValid]
  | cons p xs ih => rcases p with ⟨b, d⟩; simp [HalfValid, ih, and_assoc]

theorem halfValid_ofFn {n : ℕ} (f : Fin n → ℕ × ℕ)
    (hf : ∀ i, 2 ≤ (f i).1 ∧ 2 * (f i).2 < (f i).1) : HalfValid (List.ofFn f) := by
  rw [halfValid_iff_forall]
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact hf i

theorem HalfValid.valid {xs : List (ℕ × ℕ)} (h : HalfValid xs) : MixedRadix.Valid xs := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    rcases p with ⟨b, d⟩
    exact ⟨h.1, by have := h.2.1; omega, ih h.2.2⟩

theorem HalfValid.two_encode_lt_place {xs : List (ℕ × ℕ)} (h : HalfValid xs) :
    2 * MixedRadix.encode xs < MixedRadix.place xs := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨b, d⟩
    have ht := ih h.2.2
    have hb := h.1
    have hd := h.2.1
    have hm := Nat.mul_le_mul_left b
      (show 2 * MixedRadix.encode xs + 1 ≤ MixedRadix.place xs by omega)
    rw [MixedRadix.encode_cons, MixedRadix.place_cons]
    nlinarith

theorem pair_encode_lt_place {xs ys : List (ℕ × ℕ)} (hx : HalfValid xs) (hy : HalfValid ys)
    (hp : MixedRadix.place xs = MixedRadix.place ys) :
    MixedRadix.encode xs + MixedRadix.encode ys < MixedRadix.place xs := by
  have h1 := hx.two_encode_lt_place
  have h2 := hy.two_encode_lt_place
  omega

theorem halfValid_pack (b x : ℕ) (a : AuxiliaryDigit) (hx : x < b) :
    2 ≤ 103 * b ∧ 2 * PairDigits.pack b x a < 103 * b := by
  have h := PairDigits.pack_lt b x a hx
  omega

end PackedDigits

abbrev BlockAuxIndex (i : ℕ) := Unit ⊕ (Fin (i + 2) ⊕ Fin (i + 2))

structure BlockChoice (i : ℕ) where
  tag : TagField i
  auxiliary : BlockAuxIndex i → AuxiliaryDigit

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

open AuxiliaryModuli PackedDigits

noncomputable def blockDigits (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) : List (ℕ × ℕ) :=
  (103 * Nat.card (ResidueField K i)ˣ,
    PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ c.tag u).val
      (c.auxiliary (.inl ()))) ::
    (List.ofFn (fun j : Fin (i + 2) =>
      (103 * 7, PairDigits.pack 7 (tagCoordinates i c.tag j).val (c.auxiliary (.inr (.inl j))))) ++
    List.ofFn (fun j : Fin (i + 2) =>
      (103 * 7, PairDigits.pack 7 (tagCoordinates i (c.tag ^ 2) j).val
        (c.auxiliary (.inr (.inr j))))))

omit [DecidableEq K] in
theorem blockDigits_halfValid (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) : HalfValid (blockDigits K i τ u c) := by
  unfold blockDigits
  have hp := halfValid_pack _ _ (c.auxiliary (.inl ())) (ZMod.val_lt (maskedLog K i τ c.tag u))
  refine ⟨hp.1, hp.2, ?_⟩
  rw [halfValid_append]
  constructor <;> apply halfValid_ofFn <;> intro j <;>
    exact halfValid_pack _ _ _ (ZMod.val_lt _)

omit [DecidableEq K] in
theorem blockDigits_radices_eq (i : ℕ) (τ σ : TagField i → LogDigit K i)
    (u v : (ResidueField K i)ˣ) (c d : BlockChoice i) :
    (blockDigits K i τ u c).map Prod.fst = (blockDigits K i σ v d).map Prod.fst := by
  simp only [blockDigits, List.map_cons, List.map_append, List.map_ofFn, Function.comp_def]

omit [DecidableEq K] in
theorem blockDigits_get_log (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) :
    (blockDigits K i τ u c)[0]? = some (103 * Nat.card (ResidueField K i)ˣ,
      PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ c.tag u).val
        (c.auxiliary (.inl ()))) := rfl

omit [DecidableEq K] in
theorem blockDigits_get_tag (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) (j : Fin (i + 2)) :
    (blockDigits K i τ u c)[j.1 + 1]? = some (721,
      PairDigits.pack 7 (tagCoordinates i c.tag j).val (c.auxiliary (.inr (.inl j)))) := by
  unfold blockDigits
  rw [List.getElem?_cons_succ, List.getElem?_append_left
    (by simpa only [List.length_ofFn] using j.2),
    List.getElem?_ofFn, dif_pos j.2]

omit [DecidableEq K] in
theorem blockDigits_get_square (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) (j : Fin (i + 2)) :
    (blockDigits K i τ u c)[i + 2 + j.1 + 1]? = some (721,
      PairDigits.pack 7 (tagCoordinates i (c.tag ^ 2) j).val (c.auxiliary (.inr (.inr j)))) := by
  unfold blockDigits
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp only [List.length_ofFn]; omega),
    List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, dif_pos j.2]

noncomputable def blockRadix (i : ℕ) : ℕ :=
  (103 * Nat.card (ResidueField K i)ˣ) * 721 ^ (2 * i + 4)

omit [DecidableEq K] in
theorem blockDigits_place (i : ℕ) (τ : TagField i → LogDigit K i)
    (u : (ResidueField K i)ˣ) (c : BlockChoice i) :
    MixedRadix.place (blockDigits K i τ u c) = blockRadix K i := by
  simp only [MixedRadix.place, blockDigits, List.map_cons, List.map_append, List.map_ofFn,
    Function.comp_def, List.prod_cons, List.prod_append, List.ofFn_const, List.prod_replicate]
  change (103 * Nat.card (ResidueField K i)ˣ) * (721 ^ (i + 2) * 721 ^ (i + 2)) = _
  rw [← pow_add]
  congr 2
  omega

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PackedAddition.lean` -/

/-! Carry-free pair addition and decoding of packed digit strings. -/

namespace Elementary.PackedDigits

def pairSum (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.zipWith (fun x y => (x.1, x.2 + y.2)) xs ys

theorem pairSum_radices {xs ys : List (ℕ × ℕ)}
    (hbase : xs.map Prod.fst = ys.map Prod.fst) :
    (pairSum xs ys).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hbase
    | cons y ys =>
      have htail := (List.cons.inj hbase).2
      simpa only [pairSum, List.zipWith_cons_cons, List.map_cons] using
        congrArg (List.cons x.1) (ih htail)

theorem encode_pairSum {xs ys : List (ℕ × ℕ)}
    (hbase : xs.map Prod.fst = ys.map Prod.fst) :
    MixedRadix.encode (pairSum xs ys) = MixedRadix.encode xs + MixedRadix.encode ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hbase
    | cons y ys =>
      rcases x with ⟨b, d⟩
      rcases y with ⟨c, e⟩
      have hhead := (List.cons.inj hbase).1
      have htail := (List.cons.inj hbase).2
      change b = c at hhead
      subst c
      change MixedRadix.encode ((b, d + e) :: pairSum xs ys) = _
      rw [MixedRadix.encode_cons, MixedRadix.encode_cons, MixedRadix.encode_cons, ih htail]
      ring

theorem pairSum_valid {xs ys : List (ℕ × ℕ)} (hx : HalfValid xs) (hy : HalfValid ys)
    (hbase : xs.map Prod.fst = ys.map Prod.fst) : MixedRadix.Valid (pairSum xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairSum, MixedRadix.Valid]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hbase
    | cons y ys =>
      rcases x with ⟨b, d⟩
      rcases y with ⟨c, e⟩
      have hhead := (List.cons.inj hbase).1
      have htail := (List.cons.inj hbase).2
      change b = c at hhead
      subst c
      change 2 ≤ b ∧ d + e < b ∧ MixedRadix.Valid (pairSum xs ys)
      exact ⟨hx.1, by have := hx.2.1; have := hy.2.1; omega, ih hx.2.2 hy.2.2 htail⟩

theorem pairSum_eq_of_encode_add_eq {x₁ x₂ x₃ x₄ : List (ℕ × ℕ)}
    (h₁ : HalfValid x₁) (h₂ : HalfValid x₂) (h₃ : HalfValid x₃) (h₄ : HalfValid x₄)
    (h₁₂ : x₁.map Prod.fst = x₂.map Prod.fst) (h₁₃ : x₁.map Prod.fst = x₃.map Prod.fst)
    (h₃₄ : x₃.map Prod.fst = x₄.map Prod.fst)
    (heq : MixedRadix.encode x₁ + MixedRadix.encode x₂ =
      MixedRadix.encode x₃ + MixedRadix.encode x₄) : pairSum x₁ x₂ = pairSum x₃ x₄ := by
  apply MixedRadix.encode_injective_of_valid (pairSum_valid h₁ h₂ h₁₂) (pairSum_valid h₃ h₄ h₃₄)
  · rw [pairSum_radices h₁₂, pairSum_radices h₃₄]
    exact h₁₃
  · rw [encode_pairSum h₁₂, encode_pairSum h₃₄]
    exact heq

/-- Higher blocks cannot affect a common lower packed prefix of a pair sum. -/
theorem prefix_pair_encode_eq {x₁ x₂ x₃ x₄ : List (ℕ × ℕ)}
    (h₁ : HalfValid x₁) (h₂ : HalfValid x₂) (h₃ : HalfValid x₃) (h₄ : HalfValid x₄)
    (B : ℕ) (hB₁ : MixedRadix.place x₁ = B) (hB₂ : MixedRadix.place x₂ = B)
    (hB₃ : MixedRadix.place x₃ = B) (hB₄ : MixedRadix.place x₄ = B)
    (t₁ t₂ t₃ t₄ : ℕ)
    (heq : (MixedRadix.encode x₁ + B * t₁) + (MixedRadix.encode x₂ + B * t₂) =
      (MixedRadix.encode x₃ + B * t₃) + (MixedRadix.encode x₄ + B * t₄)) :
    MixedRadix.encode x₁ + MixedRadix.encode x₂ = MixedRadix.encode x₃ + MixedRadix.encode x₄ := by
  have hl : MixedRadix.encode x₁ + MixedRadix.encode x₂ < B := by
    rw [← hB₁]
    exact pair_encode_lt_place h₁ h₂ (hB₁.trans hB₂.symm)
  have hr : MixedRadix.encode x₃ + MixedRadix.encode x₄ < B := by
    rw [← hB₃]
    exact pair_encode_lt_place h₃ h₄ (hB₃.trans hB₄.symm)
  have heq' : (MixedRadix.encode x₁ + MixedRadix.encode x₂) + B * (t₁ + t₂) =
      (MixedRadix.encode x₃ + MixedRadix.encode x₄) + B * (t₃ + t₄) := by nlinarith
  have hm := congrArg (fun n => n % B) heq'
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using hm

theorem pair_digit_eq_of_pairSum_eq {x₁ x₂ x₃ x₄ : List (ℕ × ℕ)} (j b d₁ d₂ d₃ d₄ : ℕ)
    (h₁ : x₁[j]? = some (b, d₁)) (h₂ : x₂[j]? = some (b, d₂))
    (h₃ : x₃[j]? = some (b, d₃)) (h₄ : x₄[j]? = some (b, d₄))
    (heq : pairSum x₁ x₂ = pairSum x₃ x₄) : d₁ + d₂ = d₃ + d₄ := by
  have h := congrArg (fun xs : List (ℕ × ℕ) => xs[j]?) heq
  simpa only [pairSum, List.getElem?_zipWith, h₁, h₂, h₃, h₄, Option.some.injEq,
    Prod.mk.injEq, true_and] using h

end Elementary.PackedDigits

/-! ### Upstream module `ErdosProblems/Erdos157/BlockDecoding.lean` -/

/-! Equality of two packed-block pair sums recovers the product residue. -/

namespace Elementary

open AuxiliaryModuli PackedDigits

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem packed_digit_eq_of_lists_eq {xs ys : List (ℕ × ℕ)} (j b d e : ℕ)
    (hx : xs[j]? = some (b, d)) (hy : ys[j]? = some (b, e)) (h : xs = ys) : d = e := by
  have he := congrArg (fun ls : List (ℕ × ℕ) => ls[j]?) h
  simpa only [hx, hy, Option.some.injEq, Prod.mk.injEq, true_and] using he

omit [DecidableEq K] in
theorem block_residue_eq_of_encode_eq (i : ℕ) (τ : TagField i → LogDigit K i)
    (u v : (ResidueField K i)ˣ) (c d : BlockChoice i)
    (heq : MixedRadix.encode (blockDigits K i τ u c) = MixedRadix.encode (blockDigits K i τ v d)) :
    u = v := by
  have hlist := MixedRadix.encode_injective_of_valid (blockDigits_halfValid K i τ u c).valid
    (blockDigits_halfValid K i τ v d).valid (blockDigits_radices_eq K i τ τ u v c d) heq
  have htag : c.tag = d.tag := by
    apply (tagCoordinates i).injective
    ext j
    apply PairDigits.zmod_eq_of_pack_eq 7 _ _ (c.auxiliary (.inr (.inl j)))
      (d.auxiliary (.inr (.inl j)))
    exact packed_digit_eq_of_lists_eq (j.1 + 1) 721 _ _
      (blockDigits_get_tag K i τ u c j) (blockDigits_get_tag K i τ v d j) hlist
  have hlog : maskedLog K i τ c.tag u = maskedLog K i τ d.tag v := by
    apply PairDigits.zmod_eq_of_pack_eq (Nat.card (ResidueField K i)ˣ) _ _
      (c.auxiliary (.inl ())) (d.auxiliary (.inl ()))
    exact packed_digit_eq_of_lists_eq 0 _ _ _ (blockDigits_get_log K i τ u c)
      (blockDigits_get_log K i τ v d) hlist
  apply CyclicLog.log_injective
  dsimp only [maskedLog] at hlog
  rw [htag] at hlog
  exact add_right_cancel hlog

omit [DecidableEq K] in
theorem block_encode_ne_pair_encode (i : ℕ) (τ : TagField i → LogDigit K i)
    (u v w : (ResidueField K i)ˣ) (c d e : BlockChoice i) :
    MixedRadix.encode (blockDigits K i τ u c) ≠
      MixedRadix.encode (blockDigits K i τ v d) + MixedRadix.encode (blockDigits K i τ w e) := by
  intro heq
  have hbase := blockDigits_radices_eq K i τ τ v w d e
  have hlist : blockDigits K i τ u c = pairSum (blockDigits K i τ v d) (blockDigits K i τ w e) := by
    apply MixedRadix.encode_injective_of_valid (blockDigits_halfValid K i τ u c).valid
      (pairSum_valid (blockDigits_halfValid K i τ v d) (blockDigits_halfValid K i τ w e) hbase)
    · rw [pairSum_radices hbase]
      exact blockDigits_radices_eq K i τ τ u v c d
    · rw [encode_pairSum hbase]
      exact heq
  have hhead := congrArg (fun ls : List (ℕ × ℕ) => ls[0]?) hlist
  have hp : PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ c.tag u).val
      (c.auxiliary (.inl ())) =
    PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ d.tag v).val
      (d.auxiliary (.inl ())) +
      PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ e.tag w).val
        (e.auxiliary (.inl ())) := by
    simpa only [pairSum, List.getElem?_zipWith, blockDigits_get_log, Option.some.injEq,
      Prod.mk.injEq, true_and] using hhead
  exact PairDigits.single_ne_pair _ _ _ _ 0 (c.auxiliary (.inl ())) (d.auxiliary (.inl ()))
    (e.auxiliary (.inl ())) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (by decide)
    (by simpa only [Nat.add_zero] using hp)

omit [DecidableEq K] in
theorem block_product_eq_of_encode_pair_eq (i : ℕ) (τ : TagField i → LogDigit K i)
    (u₁ u₂ u₃ u₄ : (ResidueField K i)ˣ) (c₁ c₂ c₃ c₄ : BlockChoice i)
    (heq : MixedRadix.encode (blockDigits K i τ u₁ c₁) + MixedRadix.encode
      (blockDigits K i τ u₂ c₂) =
      MixedRadix.encode (blockDigits K i τ u₃ c₃) + MixedRadix.encode (blockDigits K i τ u₄ c₄)) :
    u₁ * u₂ = u₃ * u₄ := by
  have hsum := pairSum_eq_of_encode_add_eq (blockDigits_halfValid K i τ u₁ c₁)
    (blockDigits_halfValid K i τ u₂ c₂) (blockDigits_halfValid K i τ u₃ c₃)
    (blockDigits_halfValid K i τ u₄ c₄)
    (blockDigits_radices_eq K i τ τ u₁ u₂ c₁ c₂)
    (blockDigits_radices_eq K i τ τ u₁ u₃ c₁ c₃)
    (blockDigits_radices_eq K i τ τ u₃ u₄ c₃ c₄) heq
  apply maskedLog_pair_decoding K i τ c₁.tag c₂.tag c₃.tag c₄.tag u₁ u₂ u₃ u₄
  · intro j
    apply PairDigits.zmod_pair_eq_of_pack_pair_eq 7
      (tagCoordinates i c₁.tag j) (tagCoordinates i c₂.tag j)
      (tagCoordinates i c₃.tag j) (tagCoordinates i c₄.tag j)
      (c₁.auxiliary (.inr (.inl j))) (c₂.auxiliary (.inr (.inl j)))
      (c₃.auxiliary (.inr (.inl j))) (c₄.auxiliary (.inr (.inl j)))
    exact pair_digit_eq_of_pairSum_eq (j.1 + 1) 721 _ _ _ _
      (blockDigits_get_tag K i τ u₁ c₁ j) (blockDigits_get_tag K i τ u₂ c₂ j)
      (blockDigits_get_tag K i τ u₃ c₃ j) (blockDigits_get_tag K i τ u₄ c₄ j) hsum
  · intro j
    apply PairDigits.zmod_pair_eq_of_pack_pair_eq 7
      (tagCoordinates i (c₁.tag ^ 2) j) (tagCoordinates i (c₂.tag ^ 2) j)
      (tagCoordinates i (c₃.tag ^ 2) j) (tagCoordinates i (c₄.tag ^ 2) j)
      (c₁.auxiliary (.inr (.inr j))) (c₂.auxiliary (.inr (.inr j)))
      (c₃.auxiliary (.inr (.inr j))) (c₄.auxiliary (.inr (.inr j)))
    exact pair_digit_eq_of_pairSum_eq (i + 2 + j.1 + 1) 721 _ _ _ _
      (blockDigits_get_square K i τ u₁ c₁ j) (blockDigits_get_square K i τ u₂ c₂ j)
      (blockDigits_get_square K i τ u₃ c₃ j) (blockDigits_get_square K i τ u₄ c₄ j) hsum
  · apply PairDigits.zmod_pair_eq_of_pack_pair_eq (Nat.card (ResidueField K i)ˣ)
      (maskedLog K i τ c₁.tag u₁) (maskedLog K i τ c₂.tag u₂)
      (maskedLog K i τ c₃.tag u₃) (maskedLog K i τ c₄.tag u₄)
      (c₁.auxiliary (.inl ())) (c₂.auxiliary (.inl ()))
      (c₃.auxiliary (.inl ())) (c₄.auxiliary (.inl ()))
    exact pair_digit_eq_of_pairSum_eq 0 (103 * Nat.card (ResidueField K i)ˣ) _ _ _ _
      (blockDigits_get_log K i τ u₁ c₁) (blockDigits_get_log K i τ u₂ c₂)
      (blockDigits_get_log K i τ u₃ c₃) (blockDigits_get_log K i τ u₄ c₄) hsum

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LevelLabels.lean` -/

/-! Prime-polynomial labels with an unambiguous construction level. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters

theorem levelDegree_strictMonoOn : StrictMonoOn levelDegree (Set.Ici 3) := by
  intro a ha b hb hab
  have hnext := levelDegree_lt_next_window a ha
  have hlower := levelDegree_lower b
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hsq : ((a : ℝ) + 1) ^ 2 ≤ (b : ℝ) ^ 2 := by gcongr
  have hd : (levelDegree a : ℝ) < levelDegree b := by linarith
  exact_mod_cast hd

abbrev LevelLabel (K : Type*) [Field K] (k : ℕ) := PrimeDegree K (levelDegree k)

/-- The initial cutoff is only for the deterministic level-comparison inequalities. -/
abbrev Label (K : Type*) [Field K] := Σ k : {k : ℕ // 400 ≤ k}, LevelLabel K k.1

namespace Label

variable {K : Type*} [Field K]

def level (f : Label K) : ℕ := f.1.1

def polynomial (f : Label K) : K[X] := f.2.1.1

theorem level_ge (f : Label K) : 400 ≤ f.level := f.1.2

theorem monic (f : Label K) : f.polynomial.Monic := f.2.1.monic

theorem irreducible (f : Label K) : Irreducible f.polynomial := f.2.2

theorem natDegree (f : Label K) : f.polynomial.natDegree = levelDegree f.level := f.2.1.natDegree

theorem polynomial_injective : Function.Injective (polynomial (K := K)) := by
  rintro ⟨⟨k, hk⟩, f⟩ ⟨⟨l, hl⟩, g⟩ h
  have hdeg := congrArg Polynomial.natDegree h
  change f.1.1.natDegree = g.1.1.natDegree at hdeg
  rw [f.1.natDegree, g.1.natDegree] at hdeg
  have hkl : k = l := levelDegree_strictMonoOn.injOn (by change 3 ≤ k; omega)
    (by change 3 ≤ l; omega) hdeg
  subst l
  have hfg : f = g := Subtype.ext (Subtype.ext h)
  subst g
  rfl

end Label
end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/CandidateEncoding.lean` -/

/-! The actual tagged mixed-radix integers, for arbitrary choices of tags and digits. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters AuxiliaryModuli PackedDigits

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

abbrev MaskChoice := ∀ i : ℕ, TagField i → LogDigit K i

structure IntegerParameters where
  block : Label K → ∀ i : ℕ, BlockChoice i
  top : ∀ f : Label K, Fin (Fintype.card K ^ (3 * f.level))

noncomputable def labelResidue (f : Label K) (i : ℕ) : (ResidueField K i)ˣ :=
  (isUnit_mk_of_isCoprime (factor K i) f.polynomial
    ((factor_irreducible K i).coprime_iff_not_dvd.mpr
      (factor_not_dvd_even_prime K (levelDegree_even f.level) f.2 i))).unit

omit [DecidableEq K] in
theorem labelResidue_val (f : Label K) (i : ℕ) :
    ↑(labelResidue K f i) = AdjoinRoot.mk (factor K i) f.polynomial := IsUnit.unit_spec _

noncomputable def digitBlocks (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) :
    ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | i, n + 1 => blockDigits K i (τ i) (labelResidue K f i) (ω.block f i) ++
      digitBlocks τ ω f (i + 1) n

noncomputable def blockPlace : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, n + 1 => blockRadix K i * blockPlace (i + 1) n

omit [DecidableEq K] in
theorem digitBlocks_halfValid (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i n : ℕ) :
    HalfValid (digitBlocks K τ ω f i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [digitBlocks, halfValid_append]
    exact ⟨blockDigits_halfValid K _ _ _ _, ih (i + 1)⟩

theorem place_append (xs ys : List (ℕ × ℕ)) :
    MixedRadix.place (xs ++ ys) = MixedRadix.place xs * MixedRadix.place ys := by
  simp only [MixedRadix.place, List.map_append, List.prod_append]

omit [DecidableEq K] in
theorem digitBlocks_place (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i n : ℕ) :
    MixedRadix.place (digitBlocks K τ ω f i n) = blockPlace K i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [digitBlocks, place_append, blockDigits_place, ih, blockPlace]

omit [DecidableEq K] in
theorem digitBlocks_add (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i m n : ℕ) :
    digitBlocks K τ ω f i (m + n) =
      digitBlocks K τ ω f i m ++ digitBlocks K τ ω f (i + m) n := by
  induction m generalizing i with
  | zero => simp [digitBlocks]
  | succ m ih =>
    rw [Nat.succ_add, digitBlocks, digitBlocks, ih]
    have hidx : i + 1 + m = i + (m + 1) := by omega
    rw [hidx, List.append_assoc]

omit [DecidableEq K] in
theorem blockPlace_add (i m n : ℕ) :
    blockPlace K i (m + n) = blockPlace K i m * blockPlace K (i + m) n := by
  induction m generalizing i with
  | zero => simp [blockPlace]
  | succ m ih =>
    rw [Nat.succ_add, blockPlace, blockPlace, ih]
    have hidx : i + 1 + m = i + (m + 1) := by omega
    rw [hidx]
    ring

omit [DecidableEq K] in
theorem blockRadix_pos (i : ℕ) : 0 < blockRadix K i := by
  unfold blockRadix
  exact Nat.mul_pos (Nat.mul_pos (by decide) Nat.card_pos) (by positivity)

omit [DecidableEq K] in
theorem blockPlace_pos (i n : ℕ) : 0 < blockPlace K i n := by
  induction n generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (blockRadix_pos K i) (ih (i + 1))

noncomputable def encoded (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) : ℕ :=
  MixedRadix.encode (digitBlocks K τ ω f 0 f.level) +
    blockPlace K 0 f.level * (1 + (ω.top f).val)

omit [DecidableEq K] in
theorem encoded_ge_place (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) :
    blockPlace K 0 f.level ≤ encoded K τ ω f := by
  unfold encoded
  nlinarith

omit [DecidableEq K] in
theorem encoded_lt_top_bound (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) :
    encoded K τ ω f < (Fintype.card K ^ (3 * f.level) + 1) * blockPlace K 0 f.level := by
  have hl := MixedRadix.encode_lt_place (digitBlocks_halfValid K τ ω f 0 f.level).valid
  rw [digitBlocks_place] at hl
  have ht : 1 + (ω.top f).val ≤ Fintype.card K ^ (3 * f.level) := by have := (ω.top f).isLt; omega
  have hm := Nat.mul_le_mul_left (blockPlace K 0 f.level) ht
  unfold encoded
  nlinarith

omit [DecidableEq K] in
/-- A common prefix is followed by a nonnegative integral tail. -/
theorem encoded_prefix_decomposition (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K)
    (m : ℕ) (hm : m ≤ f.level) :
    ∃ t : ℕ, encoded K τ ω f = MixedRadix.encode (digitBlocks K τ ω f 0 m) +
      blockPlace K 0 m * t := by
  have hsplit : digitBlocks K τ ω f 0 f.level =
      digitBlocks K τ ω f 0 m ++ digitBlocks K τ ω f m (f.level - m) := by
    have h := digitBlocks_add K τ ω f 0 m (f.level - m)
    simpa only [Nat.add_sub_of_le hm, zero_add] using h
  have hplace : blockPlace K 0 f.level = blockPlace K 0 m * blockPlace K m (f.level - m) := by
    have h := blockPlace_add K 0 m (f.level - m)
    simpa only [Nat.add_sub_of_le hm, zero_add] using h
  refine ⟨MixedRadix.encode (digitBlocks K τ ω f m (f.level - m)) +
    blockPlace K m (f.level - m) * (1 + (ω.top f).val), ?_⟩
  rw [encoded, hsplit, MixedRadix.encode_append, digitBlocks_place, hplace]
  ring

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/EncodingGrowth.lean` -/

/-! Elementary growth bounds for the packed radices and their place values. -/

namespace Elementary

open AuxiliaryModuli

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem blockRadix_ge_fieldPower (i : ℕ) : Fintype.card K ^ (2 * i + 1) ≤ blockRadix K i := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hp : 2 ≤ Fintype.card K ^ (2 * i + 1) := hq.trans (Nat.le_pow (by omega))
  rw [blockRadix, residueField_units_natCard, Nat.card_eq_fintype_card]
  have h103 : Fintype.card K ^ (2 * i + 1) ≤ 103 * (Fintype.card K ^ (2 * i + 1) - 1) := by omega
  exact h103.trans (Nat.le_mul_of_pos_right _ (by positivity))

omit [DecidableEq K] in
theorem blockPlace_ge_fieldPower (i n : ℕ) :
    Fintype.card K ^ (n * (2 * i + n)) ≤ blockPlace K i n := by
  induction n generalizing i with
  | zero => simp [blockPlace]
  | succ n ih =>
    have hexp : (n + 1) * (2 * i + (n + 1)) = (2 * i + 1) + n * (2 * (i + 1) + n) := by ring
    rw [hexp, pow_add, blockPlace]
    exact Nat.mul_le_mul (blockRadix_ge_fieldPower K i) (ih (i + 1))

omit [DecidableEq K] in
theorem initialPlace_ge_fieldPower (k : ℕ) : Fintype.card K ^ (k ^ 2) ≤ blockPlace K 0 k := by
  simpa only [mul_zero, zero_add, pow_two] using blockPlace_ge_fieldPower K 0 k

omit [DecidableEq K] in
theorem blockPlace_mono (i : ℕ) : Monotone (blockPlace K i) := by
  intro m n hmn
  have h := blockPlace_add K i m (n - m)
  rw [Nat.add_sub_of_le hmn] at h
  rw [h]
  exact Nat.le_mul_of_pos_right _ (blockPlace_pos K _ _)

omit [DecidableEq K] in
theorem topRange_lt_two_next_blocks (k : ℕ) :
    4 * Fintype.card K ^ (3 * k) < blockPlace K k 2 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h16 : 4 < Fintype.card K ^ 4 := by
    have h := Nat.pow_le_pow_left hq 4
    norm_num at h
    omega
  have hpow : 4 < Fintype.card K ^ (k + 4) :=
    h16.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hpos : 0 < Fintype.card K ^ (3 * k) := by positivity
  calc
    _ < Fintype.card K ^ (k + 4) * Fintype.card K ^ (3 * k) :=
      Nat.mul_lt_mul_of_pos_right hpow hpos
    _ = Fintype.card K ^ (2 * (2 * k + 2)) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := blockPlace_ge_fieldPower K k 2

omit [DecidableEq K] in
theorem two_encoded_lt_place_add_two (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) :
    2 * encoded K τ ω f < blockPlace K 0 (f.level + 2) := by
  have he := encoded_lt_top_bound K τ ω f
  have hp := topRange_lt_two_next_blocks K f.level
  have hq : 1 ≤ Fintype.card K ^ (3 * f.level) := Nat.one_le_pow _ _ Fintype.card_pos
  have hB := blockPlace_pos K 0 f.level
  rw [blockPlace_add, Nat.zero_add]
  have hm := Nat.mul_lt_mul_of_pos_left hp hB
  nlinarith

omit [DecidableEq K] in
theorem encoded_pair_lt_place_add_two (τ : MaskChoice K) (ω : IntegerParameters K)
    (f g : Label K) (k : ℕ) (hf : f.level ≤ k) (hg : g.level ≤ k) :
    encoded K τ ω f + encoded K τ ω g < blockPlace K 0 (k + 2) := by
  have h1 := two_encoded_lt_place_add_two K τ ω f
  have h2 := two_encoded_lt_place_add_two K τ ω g
  have hpf := blockPlace_mono K 0 (Nat.add_le_add_right hf 2)
  have hpg := blockPlace_mono K 0 (Nat.add_le_add_right hg 2)
  omega

omit [DecidableEq K] in
theorem level_le_max_add_one_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (k : ℕ) (h₃ : f₃.level ≤ k) (h₄ : f₄.level ≤ k)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    f₁.level ≤ k + 1 := by
  by_contra h
  have hlarge : k + 2 ≤ f₁.level := by omega
  have hp := blockPlace_mono K 0 hlarge
  have hlo := encoded_ge_place K τ ω f₁
  have hhi := encoded_pair_lt_place_add_two K τ ω f₃ f₄ k h₃ h₄
  omega

omit [DecidableEq K] in
theorem maximal_levels_close_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (h₁₂ : f₂.level ≤ f₁.level) (h₃₄ : f₄.level ≤ f₃.level)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    f₁.level ≤ f₃.level + 1 ∧ f₃.level ≤ f₁.level + 1 := by
  exact ⟨level_le_max_add_one_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ f₃.level le_rfl h₃₄ heq,
    level_le_max_add_one_of_encoded_pair_eq K τ ω f₃ f₄ f₁ f₂ f₁.level le_rfl h₁₂ heq.symm⟩

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TargetBlocks.lean` -/

/-! Carry-compatible target digits organized into the actual tagged blocks. -/

namespace Elementary

open AuxiliaryModuli

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def blockDataBases (i : ℕ) : List ℕ :=
  Nat.card (ResidueField K i)ˣ :: (List.replicate (i + 2) 7 ++ List.replicate (i + 2) 7)

abbrev BlockTarget (i : ℕ) := PairedTargets.Digit (Nat.card (ResidueField K i)ˣ) ×
  (Fin (i + 2) → PairedTargets.Digit 7) × (Fin (i + 2) → PairedTargets.Digit 7)

noncomputable def blockTargetEquiv (i : ℕ) :
    PairedTargets.Digits (blockDataBases K i) ≃ BlockTarget K i :=
  Equiv.prodCongr (Equiv.refl _) ((PairedTargets.appendEquiv _ _).symm.trans
    (Equiv.prodCongr (PairedTargets.replicateEquiv 7 (i + 2))
      (PairedTargets.replicateEquiv 7 (i + 2))))

omit [DecidableEq K] in
theorem blockDataBases_pos (i : ℕ) : ∀ b ∈ blockDataBases K i, 0 < b := by
  intro b hb
  simp only [blockDataBases, List.mem_cons, List.mem_append, List.mem_replicate] at hb
  rcases hb with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Nat.card_pos
  · decide
  · decide

omit [DecidableEq K] in
theorem place_blockDataBases (i : ℕ) :
    PairedTargets.place (blockDataBases K i) = blockRadix K i := by
  simp only [PairedTargets.place, blockDataBases, List.map_cons, List.map_append,
    List.map_replicate, List.prod_cons, List.prod_append, List.prod_replicate]
  change (103 * Nat.card (ResidueField K i)ˣ) * (721 ^ (i + 2) * 721 ^ (i + 2)) = _
  rw [← pow_add, show i + 2 + (i + 2) = 2 * i + 4 by omega]
  rfl

noncomputable def levelDataBases : ℕ → List ℕ
  | 0 => []
  | k + 1 => levelDataBases k ++ blockDataBases K k

omit [DecidableEq K] in
theorem levelDataBases_pos (k : ℕ) : ∀ b ∈ levelDataBases K k, 0 < b := by
  induction k with
  | zero => simp [levelDataBases]
  | succ k ih =>
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ih b h
    · exact blockDataBases_pos K k b h

omit [DecidableEq K] in
theorem blockPlace_snoc (k : ℕ) : blockPlace K 0 (k + 1) = blockPlace K 0 k * blockRadix K k := by
  rw [blockPlace_add]
  simp only [zero_add, blockPlace, mul_one]

omit [DecidableEq K] in
theorem place_levelDataBases (k : ℕ) :
    PairedTargets.place (levelDataBases K k) = blockPlace K 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levelDataBases, PairedTargets.place_append, ih, place_blockDataBases, blockPlace_snoc]

noncomputable def levelTargetEquiv : (k : ℕ) →
    PairedTargets.Digits (levelDataBases K k) ≃ (∀ i : Fin k, BlockTarget K i)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | k + 1 =>
    (PairedTargets.appendEquiv _ _).symm.trans
      ((Equiv.prodCongr (levelTargetEquiv k) (blockTargetEquiv K k)).trans
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i => BlockTarget K i))))

noncomputable def blockTargetDigits (i : ℕ) (d : BlockTarget K i) : List (ℕ × ℕ) :=
  (103 * Nat.card (ResidueField K i)ˣ, d.1.value) ::
    (List.ofFn (fun j => (721, (d.2.1 j).value)) ++
      List.ofFn (fun j => (721, (d.2.2 j).value)))

omit [DecidableEq K] in
theorem digitList_blockTarget (i : ℕ) (d : BlockTarget K i) :
    PairedTargets.digitList ((blockTargetEquiv K i).symm d) = blockTargetDigits K i d := by
  change (103 * Nat.card (ResidueField K i)ˣ, d.1.value) ::
    PairedTargets.digitList (PairedTargets.appendEquiv _ _
      ((PairedTargets.replicateEquiv 7 (i + 2)).symm d.2.1,
        (PairedTargets.replicateEquiv 7 (i + 2)).symm d.2.2)) = _
  rw [PairedTargets.digitList_append, PairedTargets.digitList_replicate,
    PairedTargets.digitList_replicate, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

noncomputable def levelTargetValue {k : ℕ} (d : ∀ i : Fin k, BlockTarget K i) : ℕ :=
  PairedTargets.value ((levelTargetEquiv K k).symm d)

noncomputable def targetMoments {k : ℕ} (d : ∀ i : Fin k, BlockTarget K i) : MaskTarget K k where
  logarithm i := ((d i).1.data.val : LogDigit K i)
  firstMoment i := (tagCoordinates i).symm (fun j => ((d i).2.1 j).data.val)
  secondMoment i := (tagCoordinates i).symm (fun j => ((d i).2.2 j).data.val)

omit [DecidableEq K] in
theorem exists_level_target_expansion (k m : ℕ) (hm : 6 * blockPlace K 0 k ≤ m + 2) :
    ∃ d : (∀ i : Fin k, BlockTarget K i), ∃ z : ℕ,
      m = levelTargetValue K d + blockPlace K 0 k * z ∧ 4 ≤ z := by
  obtain ⟨d, z, he, hz⟩ := PairedTargets.exists_expansion (levelDataBases K k)
    (levelDataBases_pos K k) m (by rwa [place_levelDataBases])
  refine ⟨levelTargetEquiv K k d, z, ?_, hz⟩
  simpa only [levelTargetValue, Equiv.symm_apply_apply, place_levelDataBases] using he

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LocalEncoding.lean` -/

/-! Finite choices at one polynomial level and their local encoded values. -/

namespace Elementary

open AuxiliaryModuli _root_.Polynomial PolynomialCharacters

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

abbrev LocalChoice (k : ℕ) := (∀ i : Fin k, BlockChoice i) × Fin (Fintype.card K ^ (3 * k))

noncomputable def primeAtLevelResidue (k : ℕ) (f : LevelLabel K k) (i : ℕ) : (ResidueField K i)ˣ :=
  (isUnit_mk_of_isCoprime (factor K i) f.1.1
    ((factor_irreducible K i).coprime_iff_not_dvd.mpr
      (factor_not_dvd_even_prime K (levelDegree_even k) f i))).unit

noncomputable def localValue (τ : MaskChoice K) (k : ℕ) (f : LevelLabel K k)
  (c : LocalChoice K k) : ℕ :=
  MixedRadix.encode ((List.ofFn (fun i : Fin k =>
    blockDigits K i (τ i) (primeAtLevelResidue K k f i) (c.1 i))).flatten) +
      blockPlace K 0 k * (1 + c.2.val)

omit [DecidableEq K] in
theorem digitBlocks_eq_flatten (τ : MaskChoice K) (ω : IntegerParameters K)
    (f : Label K) (i n : ℕ) :
    digitBlocks K τ ω f i n =
      (List.ofFn (fun j : Fin n => blockDigits K (i + j) (τ (i + j))
        (labelResidue K f (i + j)) (ω.block f (i + j)))).flatten := by
  induction n generalizing i with
  | zero => simp [digitBlocks]
  | succ n ih =>
    rw [digitBlocks, List.ofFn_succ, List.flatten_cons, ih]
    simp only [Fin.val_zero, Fin.val_succ]
    congr 3
    funext j
    rw [show i + 1 + (j : ℕ) = i + ((j : ℕ) + 1) by omega]

omit [DecidableEq K] in
theorem localValue_eq_encoded (τ : MaskChoice K) (ω : IntegerParameters K)
    (f : Label K) (c : LocalChoice K f.level)
    (hc : ∀ i : Fin f.level, ω.block f i = c.1 i) (ht : ω.top f = c.2) :
    localValue K τ f.level f.2 c = encoded K τ ω f := by
  rw [encoded, digitBlocks_eq_flatten, ht]
  dsimp only [localValue]
  apply congrArg (fun a => a + blockPlace K 0 f.level * (1 + c.2.val))
  apply congrArg MixedRadix.encode
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [Nat.zero_add, hc i]
  rfl

omit [DecidableEq K] in
theorem digitList_levelTarget (k : ℕ) (d : ∀ i : Fin k, BlockTarget K i) :
    PairedTargets.digitList ((levelTargetEquiv K k).symm d) =
      (List.ofFn (fun i => blockTargetDigits K i (d i))).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PairedTargets.digitList (PairedTargets.appendEquiv _ _
      ((levelTargetEquiv K k).symm (fun i => d i.castSucc),
        (blockTargetEquiv K k).symm (d (Fin.last k)))) = _
    rw [PairedTargets.digitList_append, ih, digitList_blockTarget,
      List.ofFn_succ', List.concat_eq_append, List.flatten_concat]
    rfl

omit [DecidableEq K] in
theorem levelTargetValue_eq_encode (k : ℕ) (d : ∀ i : Fin k, BlockTarget K i) :
    levelTargetValue K d =
      MixedRadix.encode ((List.ofFn (fun i => blockTargetDigits K i (d i))).flatten) := by
  rw [levelTargetValue, ← PairedTargets.encode_digitList, digitList_levelTarget]

omit [DecidableEq K] in
theorem blockTargetDigits_place (i : ℕ) (d : BlockTarget K i) :
    MixedRadix.place (blockTargetDigits K i d) = blockRadix K i := by
  rw [← digitList_blockTarget, PairedTargets.place_digitList, place_blockDataBases]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeTripleEnumeration.lean` -/

/-! Ordered enumerations of unordered prime triples, and their logarithmic products. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters AuxiliaryModuli

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def primeTripleEquiv {k : ℕ} (T : PrimeTriple K (levelDegree k)) : Fin 3 ≃ T.1 :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using T.2)).symm

noncomputable def primeTripleEntry {k : ℕ} (T : PrimeTriple K (levelDegree k)) (j : Fin 3) :
    LevelLabel K k := (primeTripleEquiv K T j).val

omit [CharP K 2] [DecidableEq K] [Fintype K] in
theorem primeTripleEntry_mem {k : ℕ} (T : PrimeTriple K (levelDegree k)) (j : Fin 3) :
    primeTripleEntry K T j ∈ T.1 := (primeTripleEquiv K T j).property

omit [CharP K 2] [DecidableEq K] [Fintype K] in
theorem primeTripleEntry_injective {k : ℕ} (T : PrimeTriple K (levelDegree k)) :
    Function.Injective (primeTripleEntry K T) :=
  Subtype.val_injective.comp (primeTripleEquiv K T).injective

omit [CharP K 2] [DecidableEq K] [Fintype K] in
theorem primeTripleEntry_prod {k : ℕ} (T : PrimeTriple K (levelDegree k))
    {G : Type*} [CommMonoid G] (f : LevelLabel K k → G) :
    (∏ j : Fin 3, f (primeTripleEntry K T j)) = ∏ a ∈ T.1, f a := by
  have he := Fintype.prod_equiv (primeTripleEquiv K T)
    (fun j => f (primeTripleEntry K T j)) (fun a => f a.1) (fun _ => rfl)
  simpa only [Finset.prod_coe_sort] using he

omit [DecidableEq K] in
theorem primeAtLevelResidue_val (k : ℕ) (f : LevelLabel K k) (i : ℕ) :
    (primeAtLevelResidue K k f i).val = AdjoinRoot.mk (factor K i) f.1.1 := IsUnit.unit_spec _

omit [DecidableEq K] in
theorem levelTripleResidue_coordinate (k : ℕ) (T : PrimeTriple K (levelDegree k)) (i : Fin k) :
    quotientUnitsEquiv K k (levelTripleResidue k k T) i =
      ∏ a ∈ T.1, primeAtLevelResidue K k a i := by
  apply Units.ext
  rw [quotientUnitsEquiv_val_apply]
  simp only [levelTripleResidue, PrimeTriple.residueUnit_val,
    PrimeTriple.product, primeSetProduct, map_prod, Units.coe_prod, primeAtLevelResidue_val]
  simp only [Finset.prod_apply, quotientEquiv_mk_apply]

omit [DecidableEq K] in
theorem levelTripleResidue_log (k : ℕ) (T : PrimeTriple K (levelDegree k)) (i : Fin k) :
    unitLogEquiv K k (levelTripleResidue k k T) i =
      CyclicLog.log (primeAtLevelResidue K k (primeTripleEntry K T 0) i) +
        CyclicLog.log (primeAtLevelResidue K k (primeTripleEntry K T 1) i) +
        CyclicLog.log (primeAtLevelResidue K k (primeTripleEntry K T 2) i) := by
  change CyclicLog.log (quotientUnitsEquiv K k (levelTripleResidue k k T) i) = _
  rw [levelTripleResidue_coordinate, ← primeTripleEntry_prod K T,
    Fin.prod_univ_three, CyclicLog.log_mul, CyclicLog.log_mul]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TripleDigits.lean` -/

/-! Absorbing the carry from a sum of three data digits. -/

namespace Elementary

theorem PairedTargets.Digit.realize {b : ℕ} [NeZero b] (d : PairedTargets.Digit b)
    (x y z : ZMod b) (hsum : x + y + z = (d.data.val : ZMod b)) :
    ∃ a c e : AuxiliaryDigit,
      PairDigits.pack b x.val a + PairDigits.pack b y.val c + PairDigits.pack b z.val e =
        d.value := by
  have hb : 0 < b := NeZero.pos b
  let κ := (x.val + y.val + z.val) / b
  have hκ : κ ≤ 2 := by
    simpa only [add_zero] using MixedRadix.three_digit_carry_le_two hb
      (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt z) (Nat.zero_le 2)
  have hcast : ((x.val + y.val + z.val : ℕ) : ZMod b) = (d.data.val : ZMod b) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hsum
  have hmod : (x.val + y.val + z.val) % b = d.data.val := by
    have hv := congrArg ZMod.val hcast
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt d.data.isLt] using hv
  have hdecomp : x.val + y.val + z.val = d.data.val + b * κ := by
    have hn := Nat.mod_add_div (x.val + y.val + z.val) b
    rw [hmod] at hn
    exact hn.symm
  obtain ⟨a, ha, c, hc, e, he, haux⟩ := d.aux_carryCovered κ hκ
  refine ⟨⟨a, ha⟩, ⟨c, hc⟩, ⟨e, he⟩, ?_⟩
  dsimp only [PairDigits.pack, PairedTargets.Digit.value]
  nlinarith

theorem encode_ofFn_triple_sum {n : ℕ} (b x y z : Fin n → ℕ) :
    MixedRadix.encode (List.ofFn (fun i => (b i, x i + y i + z i))) =
      MixedRadix.encode (List.ofFn (fun i => (b i, x i))) +
      MixedRadix.encode (List.ofFn (fun i => (b i, y i))) +
      MixedRadix.encode (List.ofFn (fun i => (b i, z i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, MixedRadix.encode_cons]
    rw [ih (fun i => b i.succ) (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)]
    ring

theorem encode_ofFn_triple_eq {n : ℕ} (b x y z w : Fin n → ℕ)
    (h : ∀ i, x i + y i + z i = w i) :
    MixedRadix.encode (List.ofFn (fun i => (b i, x i))) +
      MixedRadix.encode (List.ofFn (fun i => (b i, y i))) +
      MixedRadix.encode (List.ofFn (fun i => (b i, z i))) =
      MixedRadix.encode (List.ofFn (fun i => (b i, w i))) := by
  rw [← encode_ofFn_triple_sum]
  simp only [h]

theorem three_top_digits {Q z : ℕ} (hQ : 0 < Q) (hzlo : 3 ≤ z) (hzhi : z ≤ 3 * Q) :
    ∃ t₁ t₂ t₃ : Fin Q, (1 + t₁.val) + (1 + t₂.val) + (1 + t₃.val) = z := by
  let a := min (z - 3) (Q - 1)
  let b := min (z - 3 - a) (Q - 1)
  let c := z - 3 - a - b
  have ha : a < Q := by dsimp only [a]; omega
  have hb : b < Q := by dsimp only [b]; omega
  have hc : c < Q := by dsimp only [c, b, a]; omega
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_⟩
  dsimp only [a, b, c]
  omega

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/BlockRealization.lean` -/

/-! Exact realization of a tagged target block by a compatible residue triple. -/

namespace Elementary

open AuxiliaryModuli

theorem encode_packed_block {n : ℕ} (b x : ℕ) (y z : Fin n → ℕ) :
    MixedRadix.encode ((103 * b, x) ::
      (List.ofFn (fun j => (721, y j)) ++ List.ofFn (fun j => (721, z j)))) =
      x + 103 * b * (MixedRadix.encode (List.ofFn (fun j => (721, y j))) +
        721 ^ n * MixedRadix.encode (List.ofFn (fun j => (721, z j)))) := by
  rw [MixedRadix.encode_cons, MixedRadix.encode_append]
  have hp : MixedRadix.place (List.ofFn (fun j => (721, y j))) = 721 ^ n := by
    simp only [MixedRadix.place, List.map_ofFn, Function.comp_def, List.ofFn_const,
      List.prod_replicate]
  rw [hp]

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem realize_blockTarget (i : ℕ) (τ : TagField i → LogDigit K i)
    (d : BlockTarget K i) (u₁ u₂ u₃ : (ResidueField K i)ˣ)
    (t₁ t₂ t₃ : TagField i)
    (hlog : maskedLog K i τ t₁ u₁ + maskedLog K i τ t₂ u₂ + maskedLog K i τ t₃ u₃ = d.1.data.val)
    (hfirst : ∀ j, tagCoordinates i t₁ j + tagCoordinates i t₂ j + tagCoordinates i t₃ j =
      ((d.2.1 j).data.val : ZMod 7))
    (hsecond : ∀ j, tagCoordinates i (t₁ ^ 2) j + tagCoordinates i (t₂ ^ 2) j +
      tagCoordinates i (t₃ ^ 2) j = ((d.2.2 j).data.val : ZMod 7)) :
    ∃ a₁ a₂ a₃ : BlockAuxIndex i → AuxiliaryDigit,
      MixedRadix.encode (blockDigits K i τ u₁ ⟨t₁, a₁⟩) +
        MixedRadix.encode (blockDigits K i τ u₂ ⟨t₂, a₂⟩) +
        MixedRadix.encode (blockDigits K i τ u₃ ⟨t₃, a₃⟩) =
        MixedRadix.encode (blockTargetDigits K i d) := by
  classical
  obtain ⟨l₁, l₂, l₃, hl⟩ := d.1.realize (maskedLog K i τ t₁ u₁)
    (maskedLog K i τ t₂ u₂) (maskedLog K i τ t₃ u₃) hlog
  choose f₁ f₂ f₃ hf using (fun j => (d.2.1 j).realize
    (tagCoordinates i t₁ j) (tagCoordinates i t₂ j) (tagCoordinates i t₃ j) (hfirst j))
  choose s₁ s₂ s₃ hs using (fun j => (d.2.2 j).realize
    (tagCoordinates i (t₁ ^ 2) j) (tagCoordinates i (t₂ ^ 2) j)
      (tagCoordinates i (t₃ ^ 2) j) (hsecond j))
  let a₁ : BlockAuxIndex i → AuxiliaryDigit := Sum.elim (fun _ => l₁) (Sum.elim f₁ s₁)
  let a₂ : BlockAuxIndex i → AuxiliaryDigit := Sum.elim (fun _ => l₂) (Sum.elim f₂ s₂)
  let a₃ : BlockAuxIndex i → AuxiliaryDigit := Sum.elim (fun _ => l₃) (Sum.elim f₃ s₃)
  refine ⟨a₁, a₂, a₃, ?_⟩
  let x₁ := PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ t₁ u₁).val l₁
  let x₂ := PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ t₂ u₂).val l₂
  let x₃ := PairDigits.pack (Nat.card (ResidueField K i)ˣ) (maskedLog K i τ t₃ u₃).val l₃
  let y₁ := fun j => PairDigits.pack 7 (tagCoordinates i t₁ j).val (f₁ j)
  let y₂ := fun j => PairDigits.pack 7 (tagCoordinates i t₂ j).val (f₂ j)
  let y₃ := fun j => PairDigits.pack 7 (tagCoordinates i t₃ j).val (f₃ j)
  let z₁ := fun j => PairDigits.pack 7 (tagCoordinates i (t₁ ^ 2) j).val (s₁ j)
  let z₂ := fun j => PairDigits.pack 7 (tagCoordinates i (t₂ ^ 2) j).val (s₂ j)
  let z₃ := fun j => PairDigits.pack 7 (tagCoordinates i (t₃ ^ 2) j).val (s₃ j)
  let E (v : Fin (i + 2) → ℕ) := MixedRadix.encode (List.ofFn (fun j => (721, v j)))
  have hfy : E y₁ + E y₂ + E y₃ = E (fun j => (d.2.1 j).value) :=
    encode_ofFn_triple_eq (fun _ => 721) y₁ y₂ y₃ _ hf
  have hsz : E z₁ + E z₂ + E z₃ = E (fun j => (d.2.2 j).value) :=
    encode_ofFn_triple_eq (fun _ => 721) z₁ z₂ z₃ _ hs
  change MixedRadix.encode ((103 * Nat.card (ResidueField K i)ˣ, x₁) ::
      (List.ofFn (fun j => (721, y₁ j)) ++ List.ofFn (fun j => (721, z₁ j)))) +
    MixedRadix.encode ((103 * Nat.card (ResidueField K i)ˣ, x₂) ::
      (List.ofFn (fun j => (721, y₂ j)) ++ List.ofFn (fun j => (721, z₂ j)))) +
    MixedRadix.encode ((103 * Nat.card (ResidueField K i)ˣ, x₃) ::
      (List.ofFn (fun j => (721, y₃ j)) ++ List.ofFn (fun j => (721, z₃ j)))) = _
  rw [encode_packed_block, encode_packed_block, encode_packed_block]
  change (x₁ + 103 * Nat.card (ResidueField K i)ˣ * (E y₁ + 721 ^ (i + 2) * E z₁)) +
    (x₂ + 103 * Nat.card (ResidueField K i)ˣ * (E y₂ + 721 ^ (i + 2) * E z₂)) +
    (x₃ + 103 * Nat.card (ResidueField K i)ˣ * (E y₃ + 721 ^ (i + 2) * E z₃)) = _
  calc
    _ = (x₁ + x₂ + x₃) + 103 * Nat.card (ResidueField K i)ˣ *
        ((E y₁ + E y₂ + E y₃) + 721 ^ (i + 2) * (E z₁ + E z₂ + E z₃)) := by ring
    _ = d.1.value + 103 * Nat.card (ResidueField K i)ˣ *
        (E (fun j => (d.2.1 j).value) + 721 ^ (i + 2) * E (fun j => (d.2.2 j).value)) := by
      rw [hl, hfy, hsz]
    _ = _ := (encode_packed_block _ _ _ _).symm

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TripleBlockLists.lean` -/

/-! Concatenation preserves a blockwise three-summand identity. -/

namespace Elementary

theorem encode_flatten_triple_eq {n : ℕ}
    (x y z w : Fin n → List (ℕ × ℕ))
    (hxy : ∀ i, MixedRadix.place (x i) = MixedRadix.place (y i))
    (hxz : ∀ i, MixedRadix.place (x i) = MixedRadix.place (z i))
    (hxw : ∀ i, MixedRadix.place (x i) = MixedRadix.place (w i))
    (he : ∀ i, MixedRadix.encode (x i) + MixedRadix.encode (y i) +
      MixedRadix.encode (z i) = MixedRadix.encode (w i)) :
    MixedRadix.encode (List.ofFn x).flatten + MixedRadix.encode (List.ofFn y).flatten +
      MixedRadix.encode (List.ofFn z).flatten = MixedRadix.encode (List.ofFn w).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ) (fun i => w i.succ)
      (fun i => hxy i.succ) (fun i => hxz i.succ) (fun i => hxw i.succ) (fun i => he i.succ)
    simp only [List.ofFn_succ, List.flatten_cons, MixedRadix.encode_append]
    rw [← hxy 0, ← hxz 0, ← hxw 0]
    nlinarith [he 0]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LevelRealization.lean` -/

/-! Exact three-summand representations from compatible logarithms and tags. -/

namespace Elementary

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem realize_levelTarget (τ : MaskChoice K) (k : ℕ) (f₁ f₂ f₃ : LevelLabel K k)
    (d : ∀ i : Fin k, BlockTarget K i) (t : ∀ i : Fin k, TagField i × TagField i × TagField i)
    (hmom : ∀ i, Parabola.IsTriple ((targetMoments K d).firstMoment i)
      ((targetMoments K d).secondMoment i) (t i))
    (hlog : ∀ i : Fin k, maskedLog K i (τ i) (t i).1 (primeAtLevelResidue K k f₁ i) +
      maskedLog K i (τ i) (t i).2.1 (primeAtLevelResidue K k f₂ i) +
      maskedLog K i (τ i) (t i).2.2 (primeAtLevelResidue K k f₃ i) = (d i).1.data.val)
    (z : ℕ) (hzlo : 3 ≤ z) (hzhi : z ≤ 3 * Fintype.card K ^ (3 * k)) :
    ∃ c₁ c₂ c₃ : LocalChoice K k,
      localValue K τ k f₁ c₁ + localValue K τ k f₂ c₂ + localValue K τ k f₃ c₃ =
        levelTargetValue K d + blockPlace K 0 k * z := by
  classical
  have hfirst (i : Fin k) (j : Fin (i.1 + 2)) :
      tagCoordinates i (t i).1 j + tagCoordinates i (t i).2.1 j + tagCoordinates i (t i).2.2 j =
        (((d i).2.1 j).data.val : ZMod 7) := by
    have hs := congrArg (fun a => tagCoordinates i a j) (hmom i).1
    simpa only [map_add, Pi.add_apply, targetMoments, LinearEquiv.apply_symm_apply] using hs
  have hsecond (i : Fin k) (j : Fin (i.1 + 2)) :
      tagCoordinates i ((t i).1 ^ 2) j + tagCoordinates i ((t i).2.1 ^ 2) j +
        tagCoordinates i ((t i).2.2 ^ 2) j = (((d i).2.2 j).data.val : ZMod 7) := by
    have hs := congrArg (fun a => tagCoordinates i a j) (hmom i).2
    simpa only [map_add, Pi.add_apply, targetMoments, LinearEquiv.apply_symm_apply] using hs
  choose a₁ a₂ a₃ ha using (fun i : Fin k => realize_blockTarget K i (τ i) (d i)
    (primeAtLevelResidue K k f₁ i) (primeAtLevelResidue K k f₂ i) (primeAtLevelResidue K k f₃ i)
    (t i).1 (t i).2.1 (t i).2.2 (hlog i) (hfirst i) (hsecond i))
  obtain ⟨r₁, r₂, r₃, hr⟩ := three_top_digits
    (by positivity : 0 < Fintype.card K ^ (3 * k)) hzlo hzhi
  let c₁ : LocalChoice K k := (fun i => ⟨(t i).1, a₁ i⟩, r₁)
  let c₂ : LocalChoice K k := (fun i => ⟨(t i).2.1, a₂ i⟩, r₂)
  let c₃ : LocalChoice K k := (fun i => ⟨(t i).2.2, a₃ i⟩, r₃)
  let x₁ := fun i : Fin k => blockDigits K i (τ i) (primeAtLevelResidue K k f₁ i) (c₁.1 i)
  let x₂ := fun i : Fin k => blockDigits K i (τ i) (primeAtLevelResidue K k f₂ i) (c₂.1 i)
  let x₃ := fun i : Fin k => blockDigits K i (τ i) (primeAtLevelResidue K k f₃ i) (c₃.1 i)
  let w := fun i : Fin k => blockTargetDigits K i (d i)
  have hplace₁ (i : Fin k) : MixedRadix.place (x₁ i) = blockRadix K i := blockDigits_place K _ _ _ _
  have hplace₂ (i : Fin k) : MixedRadix.place (x₂ i) = blockRadix K i := blockDigits_place K _ _ _ _
  have hplace₃ (i : Fin k) : MixedRadix.place (x₃ i) = blockRadix K i := blockDigits_place K _ _ _ _
  have hplacew (i : Fin k) :
      MixedRadix.place (w i) = blockRadix K i := blockTargetDigits_place K _ _
  have hsum := encode_flatten_triple_eq x₁ x₂ x₃ w
    (fun i => (hplace₁ i).trans (hplace₂ i).symm)
    (fun i => (hplace₁ i).trans (hplace₃ i).symm)
    (fun i => (hplace₁ i).trans (hplacew i).symm) ha
  refine ⟨c₁, c₂, c₃, ?_⟩
  rw [levelTargetValue_eq_encode]
  change (MixedRadix.encode (List.ofFn x₁).flatten + blockPlace K 0 k * (1 + r₁.val)) +
    (MixedRadix.encode (List.ofFn x₂).flatten + blockPlace K 0 k * (1 + r₂.val)) +
    (MixedRadix.encode (List.ofFn x₃).flatten + blockPlace K 0 k * (1 + r₃.val)) =
    MixedRadix.encode (List.ofFn w).flatten + blockPlace K 0 k * z
  nlinarith

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrimeTripleRealization.lean` -/

/-! Every triple in the mask-selected fiber admits an exact target assignment. -/

namespace Elementary

open AuxiliaryModuli _root_.Polynomial PolynomialCharacters

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem realize_primeTriple (τ : MaskChoice K) (k : ℕ)
    (d : ∀ i : Fin k, BlockTarget K i) (t : ∀ i : Fin k, TagField i × TagField i × TagField i)
    (hmom : ∀ i, Parabola.IsTriple ((targetMoments K d).firstMoment i)
      ((targetMoments K d).secondMoment i) (t i))
    (T : PrimeTriple K (levelDegree k))
    (hT : levelTripleResidue k k T = (unitLogEquiv K k).symm
      (fun i => (targetMoments K d).logarithm i - Masks.maskSum (t i) (τ i)))
    (z : ℕ) (hzlo : 3 ≤ z) (hzhi : z ≤ 3 * Fintype.card K ^ (3 * k)) :
    ∃ c : Fin 3 → LocalChoice K k,
      localValue K τ k (primeTripleEntry K T 0) (c 0) +
        localValue K τ k (primeTripleEntry K T 1) (c 1) +
        localValue K τ k (primeTripleEntry K T 2) (c 2) =
        levelTargetValue K d + blockPlace K 0 k * z := by
  have hlog (i : Fin k) :
      maskedLog K i (τ i) (t i).1 (primeAtLevelResidue K k (primeTripleEntry K T 0) i) +
        maskedLog K i (τ i) (t i).2.1 (primeAtLevelResidue K k (primeTripleEntry K T 1) i) +
        maskedLog K i (τ i) (t i).2.2 (primeAtLevelResidue K k (primeTripleEntry K T 2) i) =
        (d i).1.data.val := by
    have hr := levelTripleResidue_log K k T i
    rw [hT, Equiv.apply_symm_apply] at hr
    change (d i).1.data.val - Masks.maskSum (t i) (τ i) = _ at hr
    dsimp only [maskedLog, Masks.maskSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hr ⊢
    linear_combination -hr
  obtain ⟨c₁, c₂, c₃, hc⟩ := realize_levelTarget K τ k
    (primeTripleEntry K T 0) (primeTripleEntry K T 1) (primeTripleEntry K T 2)
    d t hmom hlog z hzlo hzhi
  exact ⟨![c₁, c₂, c₃], hc⟩

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/IndependentAssignments.lean` -/

/-! Disjoint prescribed assignments are independent under finite uniform choices. -/

namespace Elementary

namespace UniformTrials

theorem finiteDensity_missed_points_le_exp {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [Finite A] [Fintype G] {n : ℕ} (f : A →+ (Fin n → G))
    (hf : Function.Surjective f) (w : Fin n → G) :
    finiteDensity (fun a => ∀ j, f a j ≠ w j) ≤ Real.exp (-(n : ℝ) / Fintype.card G) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hf w
  let e : A ≃ A :=
    { toFun := fun a => a + a₀
      invFun := fun a => a - a₀
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _ }
  have hshift : finiteDensity (fun a => ∀ j, f a j ≠ w j) =
      finiteDensity (fun a => ∀ j, f a j ≠ 0) := by
    rw [← finiteDensity_equiv e]
    apply finiteDensity_congr
    intro a
    change (∀ j, f (a + a₀) j ≠ w j) ↔ _
    simp only [map_add, Pi.add_apply, ha₀]
    apply forall_congr'
    intro j
    apply not_congr
    constructor
    · intro h
      exact add_right_cancel (h.trans (zero_add (w j)).symm)
    · intro h
      rw [h, zero_add]
  have hz : finiteDensity (fun g : G => g = 0) = 1 / Fintype.card G := by
    have h := finiteDensity_finset ({0} : Finset G)
    simpa only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one] using h
  rw [hshift]
  have hb := finiteDensity_missed_le_exp f hf (fun g => g = 0)
  rw [hz] at hb
  convert hb using 1; ring_nf

def assignmentTrials {I J G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin n → J → I) : (I → G) →+ (Fin n → J → G) where
  toFun a j s := a (f j s)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem assignmentTrials_surjective {I J G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin n → J → I) (hf : Function.Injective (Function.uncurry f)) :
    Function.Surjective (assignmentTrials (G := G) f) := by
  classical
  intro w
  refine ⟨Function.extend (Function.uncurry f) (Function.uncurry w) (fun _ => 0), ?_⟩
  funext j s
  exact hf.extend_apply (Function.uncurry w) (fun _ => 0) (j, s)

end UniformTrials

theorem finiteDensity_disjoint_assignments {I J X : Type*}
    [Finite I] [Fintype J] [Fintype X] [Nonempty X] {n : ℕ}
    (f : Fin n → J → I) (hf : Function.Injective (Function.uncurry f)) (v : Fin n → J → X) :
    finiteDensity (fun a : I → X => ∀ j, ¬ ∀ s, a (f j s) = v j s) ≤
      Real.exp (-(n : ℝ) / (Fintype.card X : ℝ) ^ Fintype.card J) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  let D := Fintype.card X
  let : NeZero D := ⟨(Fintype.card_pos (α := X)).ne'⟩
  let e : X ≃ ZMod D := (Fintype.equivFin X).trans (ZMod.finEquiv D).toEquiv
  let E : (I → ZMod D) ≃ (I → X) := Equiv.piCongrRight (fun _ => e.symm)
  rw [← finiteDensity_equiv E]
  have heq : finiteDensity (fun a : I → ZMod D => ∀ j, ¬ ∀ s, E a (f j s) = v j s) =
      finiteDensity (fun a : I → ZMod D => ∀ j,
        UniformTrials.assignmentTrials f a j ≠ (fun s => e (v j s))) := by
    apply finiteDensity_congr
    intro a
    apply forall_congr'
    intro j
    apply not_congr
    rw [funext_iff]
    apply forall_congr'
    intro s
    change e.symm (a (f j s)) = v j s ↔ a (f j s) = e (v j s)
    exact e.symm_apply_eq
  rw [heq]
  have hb := UniformTrials.finiteDensity_missed_points_le_exp
    (UniformTrials.assignmentTrials (G := ZMod D) f)
    (UniformTrials.assignmentTrials_surjective f hf) (fun j s => e (v j s))
  simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using hb

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/MaskFailure.lean` -/

/-! A uniform failure bound for one prescribed logarithm and pair of tag moments. -/

namespace Elementary

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem trial_failure_density_le {k h n : ℕ} {z : MaskTarget K k}
    (T : MaskTrialFamily K z h n) (hhk : h ≤ k) (hn : 0 < n) (ε : ℝ)
    (hd : ∀ u : LogVector K h,
      ε ≤ finiteDensity (fun v => GoodLogVector K k (joinLogVectors K hhk u v))) :
    finiteDensity (fun τ : LevelMasks K k => ∀ j, ¬ GoodLogVector K k (trialLogVector K T τ j)) ≤
      Real.exp (-(n : ℝ) * ε) := by
  classical
  let X (i : Fin k) := TagField i → LogDigit K i
  let p (i : Fin k) := i.1 < h
  let e := Equiv.piEquivPiSubtypeProd p X
  apply finiteDensity_split_le p
  intro a
  let j₀ : Fin n := ⟨0, hn⟩
  let u : LogVector K h := fun i =>
    z.logarithm ⟨i.1, lt_of_lt_of_le i.2 hhk⟩ -
      Masks.maskSum (T.triple ⟨i.1, lt_of_lt_of_le i.2 hhk⟩ j₀)
        (a ⟨⟨i.1, lt_of_lt_of_le i.2 hhk⟩, i.2⟩)
  let c : HighLogVector K h k := fun i => z.logarithm i.1
  let f : (∀ i : HighIndex h k, TagField i.1 → LogDigit K i.1) →+
      (Fin n → HighLogVector K h k) :=
    UniformTrials.varyingMaskSums (fun i : HighIndex h k => T.triple i.1)
  have hf : Function.Surjective f := UniformTrials.varyingMaskSums_surjective
    (fun i : HighIndex h k => T.triple i.1)
    (fun i j => T.nonconstant i.1 j) (fun i => T.high_disjoint i.1 i.2)
  let reflect : HighLogVector K h k ≃ HighLogVector K h k :=
    { toFun := fun w => c - w
      invFun := fun w => c - w
      left_inv := fun w => sub_sub_cancel c w
      right_inv := fun w => sub_sub_cancel c w }
  let good (w : HighLogVector K h k) := GoodLogVector K k (joinLogVectors K hhk u (c - w))
  have hg : ε ≤ finiteDensity good := by
    have heq := finiteDensity_equiv reflect
      (fun v => GoodLogVector K k (joinLogVectors K hhk u v))
    exact (hd u).trans_eq heq.symm
  have hv (b : ∀ i : HighIndex h k, TagField i.1 → LogDigit K i.1) (j : Fin n) :
      trialLogVector K T (e.symm (a, b)) j = joinLogVectors K hhk u (c - f b j) := by
    funext i
    by_cases hi : i.1 < h
    · change z.logarithm i - Masks.maskSum (T.triple i j)
          ((if hi' : p i then a ⟨i, hi'⟩ else b ⟨i, hi'⟩)) =
        (if hi' : i.1 < h then u ⟨i.1, hi'⟩ else (c - f b j) ⟨i, hi'⟩)
      rw [dif_pos hi, dif_pos hi]
      dsimp only [u]
      rw [T.low_constant i hi j j₀]
    · change z.logarithm i - Masks.maskSum (T.triple i j)
          ((if hi' : p i then a ⟨i, hi'⟩ else b ⟨i, hi'⟩)) =
        (if hi' : i.1 < h then u ⟨i.1, hi'⟩ else (c - f b j) ⟨i, hi'⟩)
      rw [dif_neg hi, dif_neg hi]
      rfl
  have heq : finiteDensity (fun b => ∀ j, ¬ GoodLogVector K k
      (trialLogVector K T (e.symm (a, b)) j)) =
      finiteDensity (fun b => ∀ j, ¬ good (f b j)) := by
    apply finiteDensity_congr
    intro b
    simp only [hv, good]
  change finiteDensity (fun b => ∀ j, ¬ GoodLogVector K k
    (trialLogVector K T (e.symm (a, b)) j)) ≤ _
  rw [heq]
  calc
    _ ≤ Real.exp (-(n : ℝ) * finiteDensity good) :=
      UniformTrials.finiteDensity_missed_le_exp f hf good
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr (Nat.cast_nonneg n)))

omit [DecidableEq K] in
theorem maskTarget_failure_density_le {k h n : ℕ} (z : MaskTarget K k)
    (hhk : h ≤ k) (hn : 1 ≤ n) (hsize : n ≤ 7 ^ h) (ε : ℝ)
    (hd : ∀ u : LogVector K h,
      ε ≤ finiteDensity (fun v => GoodLogVector K k (joinLogVectors K hhk u v))) :
    finiteDensity (fun τ : LevelMasks K k => ¬ MaskTargetHit K τ z) ≤
      Real.exp (-(n : ℝ) * ε) := by
  classical
  obtain ⟨T⟩ := exists_maskTrialFamily K z hn hsize
  calc
    _ ≤ finiteDensity (fun τ : LevelMasks K k => ∀ j, ¬ GoodLogVector K k
      (trialLogVector K T τ j)) :=
      finiteDensity_mono (fun τ hτ j hj => hτ (maskTargetHit_of_trial K T τ j hj))
    _ ≤ _ := trial_failure_density_le K T hhk hn ε hd

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/MaskTargetCounts.lean` -/

/-! Counting all simultaneous logarithm and tag-moment targets at one level. -/

namespace Elementary

open AuxiliaryModuli PolynomialCharacters

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def maskTargetEquiv (k : ℕ) : MaskTarget K k ≃
    LogVector K k × (∀ i : Fin k, TagField i) × (∀ i : Fin k, TagField i) where
  toFun z := (z.logarithm, z.firstMoment, z.secondMoment)
  invFun z := ⟨z.1, z.2.1, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance maskTargetFintype (k : ℕ) : Fintype (MaskTarget K k) :=
  Fintype.ofEquiv _ (maskTargetEquiv K k).symm

omit [DecidableEq K] in
theorem card_logVector_le (k : ℕ) : Fintype.card (LogVector K k) ≤ Fintype.card K ^ (k ^ 2) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (unitLogEquiv K k)]
  have hb := natCard_adjoinRoot_units_le (product K k) (product_monic K k)
  rwa [product_natDegree] at hb

theorem card_tagVector_le (k : ℕ) :
    Fintype.card (∀ i : Fin k, TagField i) ≤ 7 ^ (k * (k + 2)) := by
  classical
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : Fin k, 7 ^ (k + 2) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => by
      rw [card_tagField]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

omit [DecidableEq K] in
theorem card_maskTarget_le (k : ℕ) : Fintype.card (MaskTarget K k) ≤
    Fintype.card K ^ (k ^ 2) * 7 ^ (2 * k * (k + 2)) := by
  rw [Fintype.card_congr (maskTargetEquiv K k), Fintype.card_prod, Fintype.card_prod]
  calc
    _ ≤ Fintype.card K ^ (k ^ 2) *
        (7 ^ (k * (k + 2)) * 7 ^ (k * (k + 2))) :=
      Nat.mul_le_mul (card_logVector_le K k)
        (Nat.mul_le_mul (card_tagVector_le k) (card_tagVector_le k))
    _ = _ := by rw [← pow_add]; congr 2; ring

omit [DecidableEq K] in
theorem card_maskTarget_le_exp (k : ℕ) (hk : 1 ≤ k) :
    (Fintype.card (MaskTarget K k) : ℝ) ≤
      Real.exp ((Real.log (Fintype.card K) + 6 * Real.log 7) * (k : ℝ) ^ 2) := by
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hb : (Fintype.card (MaskTarget K k) : ℝ) ≤
      (Fintype.card K : ℝ) ^ (k ^ 2) * (7 : ℝ) ^ (2 * k * (k + 2)) := by
    exact_mod_cast card_maskTarget_le K k
  calc
    _ ≤ _ := hb
    _ = Real.exp ((k : ℝ) ^ 2 * Real.log (Fintype.card K) +
        (2 * (k : ℝ) * (k + 2)) * Real.log 7) := by
      rw [Real.exp_add]
      congr 1
      · rw [show (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul, Real.exp_log hq]
      · rw [show 2 * (k : ℝ) * (k + 2) = ((2 * k * (k + 2) : ℕ) : ℝ) by push_cast; rfl,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 7)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn : 2 * (k : ℝ) * (k + 2) ≤ 6 * (k : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hn h7]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LocalChoiceCounts.lean` -/

/-! Finite counts for one polynomial's random tags, auxiliary digits, and top digit. -/

namespace Elementary

def blockChoiceEquiv (i : ℕ) : BlockChoice i ≃ TagField i × (BlockAuxIndex i → AuxiliaryDigit) where
  toFun c := (c.tag, c.auxiliary)
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance blockChoiceFintype (i : ℕ) : Fintype (BlockChoice i) :=
  Fintype.ofEquiv _ (blockChoiceEquiv i).symm

instance blockChoiceNonempty (i : ℕ) : Nonempty (BlockChoice i) :=
  ⟨⟨0, fun _ => ⟨10, by decide⟩⟩⟩

theorem card_blockAuxIndex (i : ℕ) : Fintype.card (BlockAuxIndex i) = 2 * i + 5 := by
  simp only [BlockAuxIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

theorem card_blockChoice (i : ℕ) :
    Fintype.card (BlockChoice i) = Fintype.card (TagField i) * 15 ^ (2 * i + 5) := by
  rw [Fintype.card_congr (blockChoiceEquiv i), Fintype.card_prod, Fintype.card_fun,
    auxiliaryDigit_card, card_blockAuxIndex]

theorem sum_blockAuxIndex (k : ℕ) : (∑ i : Fin k, (2 * i.1 + 5)) = k ^ 2 + 4 * k := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * i + 5) k]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [CharP K 2] [DecidableEq K] [Field K] in
theorem card_localChoice_le (k : ℕ) :
    Fintype.card (LocalChoice K k) ≤
      (7 ^ (k * (k + 2)) * 15 ^ (k ^ 2 + 4 * k)) * Fintype.card K ^ (3 * k) := by
  classical
  change Fintype.card ((∀ i : Fin k, BlockChoice i) × Fin (Fintype.card K ^ (3 * k))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  simp_rw [card_blockChoice]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_blockAuxIndex]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_pi] using card_tagVector_le k

theorem card_localChoice_coefficientField_le (k : ℕ) :
    Fintype.card (LocalChoice CoefficientField k) ≤ 2 ^ (7 * k ^ 2 + 3094 * k) := by
  calc
    _ ≤ (7 ^ (k * (k + 2)) * 15 ^ (k ^ 2 + 4 * k)) *
        Fintype.card CoefficientField ^ (3 * k) := card_localChoice_le CoefficientField k
    _ ≤ ((2 ^ 3) ^ (k * (k + 2)) * (2 ^ 4) ^ (k ^ 2 + 4 * k)) *
        Fintype.card CoefficientField ^ (3 * k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [card_coefficientField, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/CoverageMass.lean` -/

/-! The large coefficient field makes the supply of trials exceed the cost of all choices. -/

namespace Elementary

theorem level_excess_dyadic_lower (k : ℕ) :
    50 * k ^ 2 ≤ 1024 * (3 * levelDegree k - k ^ 2) := by
  have hreal := levelDegree_lower k
  have hr : (7 : ℝ) * (k : ℝ) ^ 2 ≤ 20 * (levelDegree k : ℝ) := by linarith
  have hn : 7 * k ^ 2 ≤ 20 * levelDegree k := by exact_mod_cast hr
  have hs := Nat.sub_add_cancel (square_le_triple_levelDegree k)
  nlinarith

theorem coverage_mass_nat (k : ℕ) (hk : 400 ≤ k) :
    1024 * levelDegree k ^ 3 * Fintype.card (LocalChoice CoefficientField k) ^ 3 * 2 ^ (k ^ 2) ≤
      Fintype.card CoefficientField ^ (3 * levelDegree k - k ^ 2) := by
  have hd : levelDegree k ≤ k ^ 2 := by have := double_levelDegree_lt_square k (by omega); omega
  have hdpow : levelDegree k ^ 3 ≤ 2 ^ (6 * k) := by
    calc
      _ ≤ (k ^ 2) ^ 3 := Nat.pow_le_pow_left hd _
      _ = k ^ 6 := by rw [← pow_mul]
      _ ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul, mul_comm k 6]
  have hchoice :
      Fintype.card (LocalChoice CoefficientField k) ^ 3 ≤ 2 ^ (21 * k ^ 2 + 9282 * k) := by
    calc
      _ ≤ (2 ^ (7 * k ^ 2 + 3094 * k)) ^ 3 := Nat.pow_le_pow_left
        (card_localChoice_coefficientField_le k) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  calc
    _ ≤ (2 ^ 10 * 2 ^ (6 * k)) * 2 ^ (21 * k ^ 2 + 9282 * k) * 2 ^ (k ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hdpow) hchoice)
    _ = 2 ^ (22 * k ^ 2 + 9288 * k + 10) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (50 * k ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ 2 ^ (1024 * (3 * levelDegree k - k ^ 2)) :=
      Nat.pow_le_pow_right (by decide) (level_excess_dyadic_lower k)
    _ = _ := by rw [card_coefficientField, pow_mul]

theorem coverage_trial_mass (k : ℕ) (hk : 400 ≤ k) :
    (2 : ℝ) ^ (k ^ 2) ≤ fiberThreshold (K := CoefficientField) k /
      (Fintype.card (LocalChoice CoefficientField k) : ℝ) ^ 3 := by
  have hdpos : (0 : ℝ) < levelDegree k := by
    have h := levelDegree_lower k
    have hk' : (400 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hcpos : (0 : ℝ) < Fintype.card (LocalChoice CoefficientField k) := by
    exact_mod_cast Fintype.card_pos (α := LocalChoice CoefficientField k)
  have hn := coverage_mass_nat k hk
  have hr : (1024 : ℝ) * (levelDegree k : ℝ) ^ 3 *
      (Fintype.card (LocalChoice CoefficientField k) : ℝ) ^ 3 * (2 : ℝ) ^ (k ^ 2) ≤
        (Fintype.card CoefficientField : ℝ) ^ (3 * levelDegree k - k ^ 2) := by exact_mod_cast hn
  unfold fiberThreshold
  apply (le_div_iff₀ (pow_pos hcpos 3)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (1024 : ℝ) * (levelDegree k : ℝ) ^ 3 *
        (Fintype.card (LocalChoice CoefficientField k) : ℝ) ^ 3 * (2 : ℝ) ^ (k ^ 2) := by ring
    _ ≤ _ := hr

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TargetFailure.lean` -/

/-! A failure bound for one target integer, using disjoint prime triples. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters AuxiliaryModuli FiniteFiberCounts

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

abbrev LevelParameters (k : ℕ) := LevelLabel K k → LocalChoice K k

noncomputable def LocallyRepresented (τ : MaskChoice K) (k : ℕ) (ω : LevelParameters K k)
  (m : ℕ) : Prop :=
  ∃ f₁ f₂ f₃ : LevelLabel K k,
    localValue K τ k f₁ (ω f₁) + localValue K τ k f₂ (ω f₂) + localValue K τ k f₃ (ω f₃) = m

omit [DecidableEq K] in
theorem fiberEntries_injective (k : ℕ) (hk : 4 ≤ k) (v : (AdjoinRoot (product K k))ˣ)
    {n : ℕ} (e : Fin n ≃ {T : PrimeTriple K (levelDegree k) // levelTripleResidue k k T = v}) :
    Function.Injective (Function.uncurry (fun j s => primeTripleEntry K (e j).1 s)) := by
  rintro ⟨j, s⟩ ⟨l, t⟩ heq
  change primeTripleEntry K (e j).1 s = primeTripleEntry K (e l).1 t at heq
  by_cases hj : j = l
  · subst l
    have hs := primeTripleEntry_injective K (e j).1 heq
    exact Prod.ext rfl hs
  · have hne : (e j).1 ≠ (e l).1 := by
      intro h
      exact hj (e.injective (Subtype.ext h))
    have hd := levelTripleResidue_fiber_pairwise_disjoint k hk v (e j).2 (e l).2 hne
    exact (Finset.disjoint_left.mp hd (primeTripleEntry_mem K (e j).1 s)
      (heq.symm ▸ primeTripleEntry_mem K (e l).1 t)).elim

omit [DecidableEq K] in
theorem target_failure_density (τ : MaskChoice K) (k : ℕ) (hk : 4 ≤ k)
    (d : ∀ i : Fin k, BlockTarget K i)
    (hhit : MaskTargetHit K (fun i => τ i) (targetMoments K d))
    (z : ℕ) (hzlo : 3 ≤ z) (hzhi : z ≤ 3 * Fintype.card K ^ (3 * k)) :
    finiteDensity (fun ω : LevelParameters K k =>
      ¬ LocallyRepresented K τ k ω (levelTargetValue K d + blockPlace K 0 k * z)) ≤
        Real.exp (-fiberThreshold (K := K) k / (Fintype.card (LocalChoice K k) : ℝ) ^ 3) := by
  classical
  obtain ⟨t, hmom, hgood⟩ := hhit
  let v := (unitLogEquiv K k).symm
    (fun i => (targetMoments K d).logarithm i - Masks.maskSum (t i) (τ i))
  let I := {T : PrimeTriple K (levelDegree k) // levelTripleResidue k k T = v}
  let : Fintype I := Fintype.ofFinite _
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let f := fun j s => primeTripleEntry K (e j).1 s
  have hf : Function.Injective (Function.uncurry f) := fiberEntries_injective K k hk v e
  choose c hc using (fun j : Fin n => realize_primeTriple K τ k d t hmom (e j).1
    (e j).2 z hzlo hzhi)
  have hmono : finiteDensity (fun ω : LevelParameters K k =>
      ¬ LocallyRepresented K τ k ω (levelTargetValue K d + blockPlace K 0 k * z)) ≤
      finiteDensity (fun ω : LevelParameters K k => ∀ j, ¬ ∀ s, ω (f j s) = c j s) := by
    apply finiteDensity_mono
    intro ω hω j hj
    apply hω
    refine ⟨f j 0, f j 1, f j 2, ?_⟩
    rw [hj 0, hj 1, hj 2]
    exact hc j
  have hsupply : fiberThreshold (K := K) k ≤ (n : ℝ) := by
    change fiberThreshold (K := K) k ≤ (Nat.card I : ℝ) at hgood
    simpa only [Nat.card_eq_fintype_card] using hgood
  have hmass : fiberThreshold (K := K) k / (Fintype.card (LocalChoice K k) : ℝ) ^ 3 ≤
      (n : ℝ) / (Fintype.card (LocalChoice K k) : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right hsupply (by positivity)
  calc
    _ ≤ _ := hmono
    _ ≤ Real.exp (-(n : ℝ) / (Fintype.card (LocalChoice K k) : ℝ) ^ 3) := by
      simpa only [Fintype.card_fin] using finiteDensity_disjoint_assignments f hf c
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hmass)

theorem target_failure_coefficientField (τ : MaskChoice CoefficientField) (k : ℕ) (hk : 400 ≤ k)
    (d : ∀ i : Fin k, BlockTarget CoefficientField i)
    (hhit : MaskTargetHit CoefficientField (fun i => τ i) (targetMoments CoefficientField d))
    (z : ℕ) (hzlo : 3 ≤ z) (hzhi : z ≤ 3 * Fintype.card CoefficientField ^ (3 * k)) :
    finiteDensity (fun ω : LevelParameters CoefficientField k =>
      ¬ LocallyRepresented CoefficientField τ k ω
        (levelTargetValue CoefficientField d + blockPlace CoefficientField 0 k * z)) ≤
        Real.exp (-(2 : ℝ) ^ (k ^ 2)) := by
  calc
    _ ≤ _ := target_failure_density CoefficientField τ k (by omega) d hhit z hzlo hzhi
    _ ≤ _ := Real.exp_le_exp.mpr (by
      simpa only [neg_div] using neg_le_neg (coverage_trial_mass k hk))

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/TargetWindows.lean` -/

/-! Choosing a level for each large integer, with a controlled top digit. -/

namespace Elementary

open AuxiliaryModuli _root_.Filter

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem level_le_initialPlace (k : ℕ) : k ≤ blockPlace K 0 k := by
  calc
    k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    _ ≤ Fintype.card K ^ k := Nat.pow_le_pow_left Fintype.one_lt_card _
    _ ≤ Fintype.card K ^ (k ^ 2) := Nat.pow_le_pow_right Fintype.card_pos (by nlinarith)
    _ ≤ _ := initialPlace_ge_fieldPower K k

noncomputable def targetLevel (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 6 * blockPlace K 0 k ≤ m) m

omit [DecidableEq K] in
theorem targetLevel_window (m : ℕ) (hm : 6 ≤ m) :
    6 * blockPlace K 0 (targetLevel K m) ≤ m ∧
      m < 6 * blockPlace K 0 (targetLevel K m + 1) := by
  classical
  have hlo : 6 * blockPlace K 0 (targetLevel K m) ≤ m :=
    Nat.findGreatest_spec (P := fun k => 6 * blockPlace K 0 k ≤ m)
      (Nat.zero_le m) (by simpa [blockPlace] using hm)
  refine ⟨hlo, ?_⟩
  by_contra h
  have hp : 6 * blockPlace K 0 (targetLevel K m + 1) ≤ m := by omega
  have hidx := level_le_initialPlace K (targetLevel K m + 1)
  have hmidx : targetLevel K m + 1 ≤ m := by omega
  have hle : targetLevel K m + 1 ≤ targetLevel K m := Nat.le_findGreatest hmidx hp
  omega

omit [DecidableEq K] in
theorem tendsto_targetLevel : Tendsto (targetLevel K) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (6 * blockPlace K 0 k)] with m hm
  have hk := level_le_initialPlace K k
  exact Nat.le_findGreatest (by omega) hm

omit [DecidableEq K] in
theorem two_blockRadix_le_topCapacity (hq : 721 ^ 8 ≤ Fintype.card K) (k : ℕ) (hk : 3 ≤ k) :
    2 * blockRadix K k ≤ Fintype.card K ^ (3 * k) := by
  have hqpos : 0 < Fintype.card K := Fintype.card_pos
  have hsub : Nat.card (ResidueField K k)ˣ ≤ Fintype.card K ^ (2 * k + 1) := by
    rw [residueField_units_natCard, Nat.card_eq_fintype_card]
    exact Nat.sub_le _ _
  have hsmall : 721 ^ (2 * k + 5) ≤ Fintype.card K ^ (k - 1) := by
    calc
      _ ≤ 721 ^ (8 * (k - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (721 ^ 8) ^ (k - 1) := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hq _
  calc
    _ ≤ Fintype.card K ^ (2 * k + 1) * 721 ^ (2 * k + 5) := by
      rw [show 2 * k + 5 = (2 * k + 4) + 1 by omega, pow_succ 721 (2 * k + 4)]
      unfold blockRadix
      have hm := Nat.mul_le_mul_right (721 ^ (2 * k + 4)) hsub
      calc
        _ = 206 * (Nat.card (ResidueField K k)ˣ * 721 ^ (2 * k + 4)) := by ring
        _ ≤ 721 * (Fintype.card K ^ (2 * k + 1) * 721 ^ (2 * k + 4)) :=
          Nat.mul_le_mul (by decide) hm
        _ = _ := by ring
    _ ≤ Fintype.card K ^ (2 * k + 1) * Fintype.card K ^ (k - 1) :=
      Nat.mul_le_mul_left _ hsmall
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem coefficientField_topCapacity (k : ℕ) (hk : 3 ≤ k) :
    2 * blockRadix CoefficientField k ≤ Fintype.card CoefficientField ^ (3 * k) := by
  apply two_blockRadix_le_topCapacity CoefficientField _ k hk
  rw [card_coefficientField]
  have hsmall : 721 ^ 8 ≤ (2 : ℕ) ^ 80 := by
    calc
      721 ^ 8 ≤ (2 ^ 10) ^ 8 := Nat.pow_le_pow_left (by decide) 8
      _ = 2 ^ 80 := by rw [← pow_mul]
  have hlarge (n : ℕ) (hn : 80 ≤ n) : 721 ^ 8 ≤ 2 ^ n :=
    hsmall.trans (Nat.pow_le_pow_right (by decide) hn)
  exact hlarge 1024 (by decide)

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/MaskDecay.lean` -/

/-! Summable failure probabilities for all mask targets simultaneously. -/

namespace Elementary

open _root_.Filter
theorem sixth_div_le_trial_exponent (x d : ℝ) (_hx : 0 ≤ x) (hd : 0 < d)
    (hupper : d ≤ x ^ 2) : x ^ 6 / 1024 ≤ x ^ 12 / (1024 * d ^ 3) := by
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have hp : x ^ 6 * d ^ 3 ≤ x ^ 12 := by
    calc
      _ ≤ x ^ 6 * (x ^ 2) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd.le hupper 3) (by positivity)
      _ = _ := by ring
  nlinarith

theorem eventually_quadratic_sub_sixth_le_neg (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ 2 - (k : ℝ) ^ 6 / 1024 ≤ -(k : ℝ) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1024 * (C + 1))),
    eventually_ge_atTop 1] with k hk h1
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg (k : ℝ))
  have he : (k : ℝ) ^ 4 * (k : ℝ) ^ 2 = (k : ℝ) ^ 6 := by ring
  rw [he] at hm
  nlinarith

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def MaskLevelFailure (k : ℕ) (τ : LevelMasks K k) : Prop :=
  ∃ z : MaskTarget K k, ¬ MaskTargetHit K τ z

omit [DecidableEq K] in
theorem eventually_maskLevelFailure_density :
    ∀ᶠ k in atTop, finiteDensity (MaskLevelFailure K k) ≤ Real.exp (-(k : ℝ)) := by
  classical
  let C : ℝ := Real.log (Fintype.card K) + 6 * Real.log 7
  filter_upwards [eventually_good_extensions (K := K), eventually_ge_atTop 4,
    eventually_quadratic_sub_sixth_le_neg C] with k hg hk hdecay
  let h := prefixLength k
  let ε : ℝ := 1 / (1024 * (levelDegree k : ℝ) ^ 3)
  have hn : 1 ≤ k ^ 12 := Nat.one_le_pow _ _ (by omega)
  have htarget (z : MaskTarget K k) :
      finiteDensity (fun τ : LevelMasks K k => ¬ MaskTargetHit K τ z) ≤
        Real.exp (-((k ^ 12 : ℕ) : ℝ) * ε) :=
    maskTarget_failure_density_le K z hg.1 hn (trialCount_le_pow_prefixLength k) ε
      (good_log_extensions_density K hg.1 (hg.2 hg.1))
  have hdpos : (0 : ℝ) < levelDegree k := by
    have hl := levelDegree_lower k
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hdle : (levelDegree k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hb := double_levelDegree_lt_square k hk
    have hnle : levelDegree k ≤ k ^ 2 := by omega
    exact_mod_cast hnle
  have hratio := sixth_div_le_trial_exponent (k : ℝ) (levelDegree k)
    (Nat.cast_nonneg _) hdpos hdle
  have hexp : Real.exp (-((k ^ 12 : ℕ) : ℝ) * ε) ≤ Real.exp (-(k : ℝ) ^ 6 / 1024) := by
    apply Real.exp_le_exp.mpr
    dsimp only [ε]
    push_cast
    calc
      _ = -((k : ℝ) ^ 12 / (1024 * (levelDegree k : ℝ) ^ 3)) := by ring
      _ ≤ -((k : ℝ) ^ 6 / 1024) := neg_le_neg hratio
      _ = _ := by ring
  calc
    _ ≤ (Fintype.card (MaskTarget K k) : ℝ) * Real.exp (-((k ^ 12 : ℕ) : ℝ) * ε) :=
      finiteDensity_exists_le _ _ htarget
    _ ≤ Real.exp (C * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ) ^ 6 / 1024) :=
      mul_le_mul (card_maskTarget_le_exp K k (by omega)) hexp (by positivity) (by positivity)
    _ = Real.exp (C * (k : ℝ) ^ 2 - (k : ℝ) ^ 6 / 1024) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr hdecay

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/CoverageDecay.lean` -/

/-! A coarse summable bound after counting every target integer in a level window. -/

namespace Elementary

open AuxiliaryModuli _root_.Filter

theorem coefficientField_blockRadix_dyadic (i : ℕ) :
    blockRadix CoefficientField i ≤ 2 ^ (2068 * i + 1071) := by
  have hunit : Nat.card (ResidueField CoefficientField i)ˣ ≤
      Fintype.card CoefficientField ^ (2 * i + 1) := by
    rw [residueField_units_natCard, Nat.card_eq_fintype_card]
    exact Nat.sub_le _ _
  calc
    _ ≤ (2 ^ 7 * Fintype.card CoefficientField ^ (2 * i + 1)) *
        (2 ^ 10) ^ (2 * i + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) hunit) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      rw [card_coefficientField, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem coefficientField_initialPlace_dyadic (k : ℕ) :
    blockPlace CoefficientField 0 k ≤ 2 ^ (1034 * k ^ 2 + 37 * k) := by
  induction k with
  | zero => simp [blockPlace]
  | succ k ih =>
    rw [blockPlace_snoc]
    calc
      _ ≤ 2 ^ (1034 * k ^ 2 + 37 * k) * 2 ^ (2068 * k + 1071) :=
        Nat.mul_le_mul ih (coefficientField_blockRadix_dyadic k)
      _ = _ := by rw [← pow_add]; congr 1; ring

theorem coefficientField_windowCount_dyadic (k : ℕ) (hk : 1 ≤ k) :
    6 * blockPlace CoefficientField 0 (k + 1) ≤ 2 ^ (5000 * k ^ 2) := by
  calc
    _ ≤ 2 ^ 3 * 2 ^ (1034 * (k + 1) ^ 2 + 37 * (k + 1)) :=
      Nat.mul_le_mul (by decide) (coefficientField_initialPlace_dyadic (k + 1))
    _ = 2 ^ (3 + (1034 * (k + 1) ^ 2 + 37 * (k + 1))) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem sixth_le_two_pow_square (k : ℕ) (hk : 6 ≤ k) : k ^ 6 ≤ 2 ^ (k ^ 2) := by
  calc
    _ ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (6 * k) := by rw [← pow_mul, mul_comm k 6]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem eventually_window_failure_decay :
    ∀ᶠ k in atTop,
      (6 * blockPlace CoefficientField 0 (k + 1) : ℝ) * Real.exp (-(2 : ℝ) ^ (k ^ 2)) ≤
        Real.exp (-(k : ℝ)) := by
  let C := 5000 * Real.log 2
  filter_upwards [eventually_quadratic_sub_sixth_le_neg C, eventually_ge_atTop 6] with k hdec hk
  have hcount : (6 * blockPlace CoefficientField 0 (k + 1) : ℝ) ≤
      (2 : ℝ) ^ (5000 * k ^ 2) := by exact_mod_cast coefficientField_windowCount_dyadic k (by omega)
  have hpow : (k : ℝ) ^ 6 ≤ (2 : ℝ) ^ (k ^ 2) := by exact_mod_cast sixth_le_two_pow_square k hk
  have hcount' : (6 * blockPlace CoefficientField 0 (k + 1) : ℝ) ≤ Real.exp (C * (k : ℝ) ^ 2) := by
    have he : (2 : ℝ) ^ (5000 * k ^ 2) = Real.exp (C * (k : ℝ) ^ 2) := by
      rw [show C * (k : ℝ) ^ 2 = ((5000 * k ^ 2 : ℕ) : ℝ) * Real.log 2 by
        dsimp only [C]; push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hcount.trans_eq he
  calc
    _ ≤ Real.exp (C * (k : ℝ) ^ 2) * Real.exp (-(2 : ℝ) ^ (k ^ 2)) :=
      mul_le_mul_of_nonneg_right hcount' (Real.exp_pos _).le
    _ = Real.exp (C * (k : ℝ) ^ 2 - (2 : ℝ) ^ (k ^ 2)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 6])

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/WindowFailure.lean` -/

/-! Simultaneous integer coverage throughout one level window. -/

namespace Elementary

open AuxiliaryModuli _root_.Filter

noncomputable def WindowFailure (τ : MaskChoice CoefficientField) (k : ℕ)
    (ω : LevelParameters CoefficientField k) : Prop :=
  ∃ m : Fin (6 * blockPlace CoefficientField 0 (k + 1)),
    6 * blockPlace CoefficientField 0 k ≤ m.1 ∧ ¬ LocallyRepresented CoefficientField τ k ω m.1

theorem window_target_failure (τ : MaskChoice CoefficientField) (k : ℕ) (hk : 400 ≤ k)
    (hhit : ∀ z : MaskTarget CoefficientField k, MaskTargetHit CoefficientField (fun i => τ i) z)
    (m : ℕ) (hmlo : 6 * blockPlace CoefficientField 0 k ≤ m)
    (hmhi : m < 6 * blockPlace CoefficientField 0 (k + 1)) :
    finiteDensity (fun ω : LevelParameters CoefficientField k =>
      ¬ LocallyRepresented CoefficientField τ k ω m) ≤ Real.exp (-(2 : ℝ) ^ (k ^ 2)) := by
  obtain ⟨d, z, he, hzlo⟩ := exists_level_target_expansion CoefficientField k m (by omega)
  have hB := blockPlace_pos CoefficientField 0 k
  have hcap := coefficientField_topCapacity k (by omega)
  rw [blockPlace_snoc] at hmhi
  have hzhi : z ≤ 3 * Fintype.card CoefficientField ^ (3 * k) := by
    have hzR : z < 6 * blockRadix CoefficientField k := by nlinarith
    omega
  rw [he]
  exact target_failure_coefficientField τ k hk d (hhit _) z (by omega) hzhi

theorem window_failure_density (τ : MaskChoice CoefficientField) (k : ℕ) (hk : 400 ≤ k)
    (hhit : ∀ z : MaskTarget CoefficientField k, MaskTargetHit CoefficientField (fun i => τ i) z) :
    finiteDensity (WindowFailure τ k) ≤
      (6 * blockPlace CoefficientField 0 (k + 1) : ℝ) * Real.exp (-(2 : ℝ) ^ (k ^ 2)) := by
  classical
  have hbound (m : Fin (6 * blockPlace CoefficientField 0 (k + 1))) :
      finiteDensity (fun ω : LevelParameters CoefficientField k =>
        6 * blockPlace CoefficientField 0 k ≤ m.1 ∧
          ¬ LocallyRepresented CoefficientField τ k ω m.1) ≤
        Real.exp (-(2 : ℝ) ^ (k ^ 2)) := by
    by_cases hm : 6 * blockPlace CoefficientField 0 k ≤ m.1
    · exact (finiteDensity_mono (fun _ h => h.2)).trans
        (window_target_failure τ k hk hhit m.1 hm m.2)
    · have heq : finiteDensity (fun ω : LevelParameters CoefficientField k =>
        6 * blockPlace CoefficientField 0 k ≤ m.1 ∧
          ¬ LocallyRepresented CoefficientField τ k ω m.1) = 0 := by
        let : IsEmpty {ω : LevelParameters CoefficientField k //
            6 * blockPlace CoefficientField 0 k ≤ m.1 ∧
              ¬ LocallyRepresented CoefficientField τ k ω m.1} :=
          ⟨fun ω => hm ω.2.1⟩
        unfold finiteDensity
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, zero_div]
      rw [heq]
      exact (Real.exp_pos _).le
  have hb := finiteDensity_exists_le _ (Real.exp (-(2 : ℝ) ^ (k ^ 2))) hbound
  change finiteDensity (fun ω : LevelParameters CoefficientField k =>
    ∃ m : Fin (6 * blockPlace CoefficientField 0 (k + 1)),
      6 * blockPlace CoefficientField 0 k ≤ m.1 ∧ ¬ LocallyRepresented CoefficientField τ k ω m.1)
        ≤ _
  simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hb

theorem eventually_window_failure_density (τ : MaskChoice CoefficientField)
    (hτ : ∀ᶠ k in atTop, ∀ z : MaskTarget CoefficientField k,
      MaskTargetHit CoefficientField (fun i => τ i) z) :
    ∀ᶠ k in atTop, finiteDensity (WindowFailure τ k) ≤ Real.exp (-(k : ℝ)) := by
  filter_upwards [hτ, eventually_ge_atTop 400, eventually_window_failure_decay] with k hk hk400 hdec
  exact (window_failure_density τ k hk400 hk).trans hdec

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/UniformProducts.lean` -/

/-! Uniform finite-coordinate cylinders and the countable avoidance principle. -/

namespace Elementary
namespace UniformProducts

open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal

variable {I : Type*} [DecidableEq I] (X : I → Type*)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]

noncomputable def coordinateMeasure (i : I) : Measure (X i) := uniformOn Set.univ

omit [∀ i, Fintype (X i)] in
instance coordinateMeasure_isProbability [∀ i, Finite (X i)] (i : I) :
    IsProbabilityMeasure (coordinateMeasure X i) := by
  unfold coordinateMeasure
  infer_instance

noncomputable def productMeasure : Measure (∀ i, X i) := Measure.infinitePi (coordinateMeasure X)

omit [∀ i, Fintype (X i)] in
instance productMeasure_isProbability [∀ i, Finite (X i)] :
    IsProbabilityMeasure (productMeasure X) := by
  unfold productMeasure
  infer_instance

omit [DecidableEq I] [∀ i, Fintype (X i)] in
theorem finite_pi_uniform [∀ i, Finite (X i)] [Fintype I] :
    Measure.pi (coordinateMeasure X) = uniformOn (Set.univ : Set (∀ i, X i)) := by
  classical
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton]
  simp only [coordinateMeasure, uniformOn_univ, Measure.count_singleton, one_div,
    Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib (by
    intro i _ j _ _
    exact Or.inr (ENNReal.natCast_ne_top _))]

theorem cylinder_measure (s : Finset I) (B : Finset (∀ i : s, X i)) :
    productMeasure X {x | s.restrict x ∈ B} =
      (B.card : ℝ≥0∞) / Fintype.card (∀ i : s, X i) := by
  have hm : MeasurableSet (B : Set (∀ i : s, X i)) := B.measurableSet
  change productMeasure X (s.restrict ⁻¹' (B : Set (∀ i : s, X i))) = _
  rw [← Measure.map_apply (Finset.measurable_restrict s) hm]
  change (Measure.infinitePi (coordinateMeasure X)).map s.restrict _ = _
  rw [Measure.infinitePi_map_restrict]
  change (Measure.pi (coordinateMeasure (fun i : s => X i))) (B : Set (∀ i : s, X i)) = _
  rw [finite_pi_uniform, uniformOn_univ, Measure.count_apply_finset]

theorem cylinder_measure_real (s : Finset I) (B : Finset (∀ i : s, X i)) :
    (productMeasure X).real {x | s.restrict x ∈ B} =
      (B.card : ℝ) / Fintype.card (∀ i : s, X i) := by
  rw [measureReal_def, cylinder_measure]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]

omit [DecidableEq I] [∀ i, Fintype (X i)] in
theorem cylinder_density [∀ i, Finite (X i)] (s : Finset I) (p : (∀ i : s, X i) → Prop) :
    (productMeasure X).real {x | p (s.restrict x)} = finiteDensity p := by
  classical
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  let B := Finset.univ.filter p
  have he : {x | p (s.restrict x)} = {x | s.restrict x ∈ B} := by ext x; simp [B]
  rw [he, cylinder_measure_real, ← finiteDensity_finset B]
  exact finiteDensity_congr (fun x => by simp [B])

theorem prefix_density (Y : ℕ → Type*) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSingletonClass (Y i)]
    (k : ℕ) (p : (∀ i : Fin k, Y i) → Prop) :
    (productMeasure Y).real {x | p (fun i => x i)} = finiteDensity p := by
  classical
  let e : (∀ i : (Finset.range k), Y i) ≃ (∀ i : Fin k, Y i) :=
    { toFun := fun a i => a ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun a i => a ⟨i.1, Finset.mem_range.mp i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := cylinder_density Y (Finset.range k) (fun x => p (e x))
  rw [finiteDensity_equiv e p] at hc
  exact hc

omit [DecidableEq I] [∀ i, Fintype (X i)] in
theorem coordinate_density [∀ i, Finite (X i)] (i : I) (p : X i → Prop) :
    (productMeasure X).real {x | p (x i)} = finiteDensity p := by
  classical
  let : ∀ i, Fintype (X i) := fun _ => Fintype.ofFinite _
  let B : Finset (X i) := Finset.univ.filter p
  have he : {x : ∀ j, X j | p (x i)} = (fun x => x i) ⁻¹' (B : Set (X i)) := by ext x; simp [B]
  have hm : productMeasure X {x | p (x i)} = (B.card : ℝ≥0∞) / Fintype.card (X i) := by
    rw [he, ← Measure.map_apply (measurable_pi_apply i) B.measurableSet]
    change ((Measure.infinitePi (coordinateMeasure X)).map (fun x => x i)) _ = _
    rw [Measure.infinitePi_map_eval, coordinateMeasure, uniformOn_univ, Measure.count_apply_finset]
  rw [measureReal_def, hm, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← finiteDensity_finset B]
  exact finiteDensity_congr (fun x => by simp [B])

end UniformProducts

open _root_.MeasureTheory
/-- Summable eventual failure bounds leave a realization with only finitely many
failures. The initial events need no quantitative bound. -/
theorem exists_eventually_avoiding_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) (ε : ℕ → ℝ)
    (hsum : Summable ε)
    (hbad : ∀ᶠ n in Filter.atTop, μ.real (bad n) ≤ ε n) :
    ∃ x, ∀ᶠ n in Filter.atTop, x ∉ bad n := by
  have hs : Summable (fun n => μ.real (bad n)) :=
    hsum.of_norm_bounded_eventually_nat (hbad.mono (fun n hn => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg : 0 ≤ μ.real (bad n))] using
        hn))
  have he (n : ℕ) : μ (bad n) = ENNReal.ofReal (μ.real (bad n)) := by
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have ht : (∑' n, μ (bad n)) ≠ ⊤ := by
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem ht).exists

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/MaskSelection.lean` -/

/-! One infinite choice of masks works for every sufficiently large level. -/

namespace Elementary

open _root_.Filter

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem exists_eventually_good_masks :
    ∃ τ : MaskChoice K, ∀ᶠ k in atTop,
      ∀ z : MaskTarget K k, MaskTargetHit K (fun i => τ i) z := by
  classical
  let X (i : ℕ) := TagField i → LogDigit K i
  let (i : ℕ) : MeasurableSpace (X i) := ⊤
  let (i : ℕ) : DiscreteMeasurableSpace (X i) := ⟨fun _ => trivial⟩
  let μ := UniformProducts.productMeasure X
  let bad (k : ℕ) : Set (∀ i, X i) := {τ | MaskLevelFailure K k (fun i => τ i)}
  have hbad : ∀ᶠ k in atTop, μ.real (bad k) ≤ Real.exp (-(k : ℝ)) := by
    filter_upwards [eventually_maskLevelFailure_density K] with k hk
    have heq := UniformProducts.prefix_density X k (MaskLevelFailure K k)
    exact heq.trans_le hk
  obtain ⟨τ, hτ⟩ := exists_eventually_avoiding_events μ bad (fun k => Real.exp (-(k : ℝ)))
    Real.summable_exp_neg_nat hbad
  refine ⟨τ, hτ.mono ?_⟩
  intro k hk z
  by_contra hz
  exact hk ⟨z, hz⟩

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/BlockTraces.lean` -/

/-! Reading complete blocks from sums, beyond the shorter summand's top digit. -/

namespace Elementary

open AuxiliaryModuli PackedDigits

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def blockValue (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i : ℕ) :
    ℕ :=
  MixedRadix.encode (blockDigits K i (τ i) (labelResidue K f i) (ω.block f i))

noncomputable def blockTrace (n i : ℕ) : ℕ := n / blockPlace K 0 i % blockRadix K i

omit [DecidableEq K] in
theorem two_blockValue_lt (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i : ℕ) :
    2 * blockValue K τ ω f i < blockRadix K i := by
  have h := (blockDigits_halfValid K i (τ i) (labelResidue K f i) (ω.block f i)).two_encode_lt_place
  rwa [blockDigits_place] at h

omit [DecidableEq K] in
theorem blockValue_lt (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K) (i : ℕ) :
    blockValue K τ ω f i < blockRadix K i := by
  have h := two_blockValue_lt K τ ω f i
  omega

omit [DecidableEq K] in
theorem encoded_block_decomposition (τ : MaskChoice K) (ω : IntegerParameters K) (f : Label K)
    (i : ℕ) (hi : i < f.level) :
    ∃ lower upper : ℕ, 2 * lower < blockPlace K 0 i ∧
      encoded K τ ω f = lower + blockPlace K 0 i *
        (blockValue K τ ω f i + blockRadix K i * upper) := by
  obtain ⟨t, ht⟩ := encoded_prefix_decomposition K τ ω f (i + 1) (by omega)
  have hone :
      digitBlocks K τ ω f i 1 = blockDigits K i (τ i) (labelResidue K f i) (ω.block f i) := by
    rw [digitBlocks, digitBlocks, List.append_nil]
  have hprefix : digitBlocks K τ ω f 0 (i + 1) = digitBlocks K τ ω f 0 i ++
      blockDigits K i (τ i) (labelResidue K f i) (ω.block f i) := by
    have h := digitBlocks_add K τ ω f 0 i 1
    rw [Nat.zero_add, hone] at h
    exact h
  have hplace : blockPlace K 0 (i + 1) = blockPlace K 0 i * blockRadix K i := by
    have h := blockPlace_add K 0 i 1
    rw [Nat.zero_add, show blockPlace K i 1 = blockRadix K i by simp [blockPlace]] at h
    exact h
  refine ⟨MixedRadix.encode (digitBlocks K τ ω f 0 i), t, ?_, ?_⟩
  · have h := (digitBlocks_halfValid K τ ω f 0 i).two_encode_lt_place
    rwa [digitBlocks_place] at h
  · rw [ht, hprefix, MixedRadix.encode_append, digitBlocks_place, hplace]
    unfold blockValue
    ring

omit [DecidableEq K] in
theorem blockTrace_pair (τ : MaskChoice K) (ω : IntegerParameters K) (f g : Label K)
    (i : ℕ) (hf : i < f.level) (hg : i < g.level) :
    blockTrace K (encoded K τ ω f + encoded K τ ω g) i = blockValue K τ ω f i +
      blockValue K τ ω g i := by
  obtain ⟨lf, uf, hlf, hef⟩ := encoded_block_decomposition K τ ω f i hf
  obtain ⟨lg, ug, hlg, heg⟩ := encoded_block_decomposition K τ ω g i hg
  have hl : lf + lg < blockPlace K 0 i := by omega
  have hv : blockValue K τ ω f i + blockValue K τ ω g i < blockRadix K i := by
    have h1 := two_blockValue_lt K τ ω f i
    have h2 := two_blockValue_lt K τ ω g i
    omega
  have he : encoded K τ ω f + encoded K τ ω g = (lf + lg) + blockPlace K 0 i *
      ((blockValue K τ ω f i + blockValue K τ ω g i) + blockRadix K i * (uf + ug)) := by
    rw [hef, heg]
    ring
  rw [blockTrace, he, Nat.add_mul_div_left _ _ (blockPlace_pos K 0 i), Nat.div_eq_of_lt hl,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

omit [DecidableEq K] in
/-- Two whole blocks are enough to absorb the shorter candidate, because
the longer candidate's lower packed prefix occupies less than half the place. -/
theorem blockTrace_long_short (τ : MaskChoice K) (ω : IntegerParameters K) (f g : Label K)
    (i : ℕ) (hf : i < f.level) (hg : g.level + 2 ≤ i) :
    blockTrace K (encoded K τ ω f + encoded K τ ω g) i = blockValue K τ ω f i := by
  obtain ⟨lower, upper, hl, he⟩ := encoded_block_decomposition K τ ω f i hf
  have hsmall := two_encoded_lt_place_add_two K τ ω g
  have hplaces := blockPlace_mono K 0 hg
  have hlo : lower + encoded K τ ω g < blockPlace K 0 i := by omega
  have he' : encoded K τ ω f + encoded K τ ω g =
      (lower + encoded K τ ω g) + blockPlace K 0 i *
        (blockValue K τ ω f i + blockRadix K i * upper) := by
    rw [he]
    omega
  rw [blockTrace, he', Nat.add_mul_div_left _ _ (blockPlace_pos K 0 i), Nat.div_eq_of_lt hlo,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (blockValue_lt K τ ω f i)]

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/LevelComparisons.lean` -/

/-! Both the larger and the smaller levels of an equal pair sum are close. -/

namespace Elementary

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem shorter_level_le_add_three (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (h₁₂ : f₂.level ≤ f₁.level)
    (hmax : f₁.level ≤ f₃.level + 1)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    f₂.level ≤ f₄.level + 3 := by
  by_contra h
  let i := f₄.level + 2
  have hi₁ : i < f₁.level := by dsimp only [i]; omega
  have hi₂ : i < f₂.level := by dsimp only [i]; omega
  have hi₃ : i < f₃.level := by dsimp only [i]; omega
  have htrace := congrArg (fun n => blockTrace K n i) heq
  rw [blockTrace_pair K τ ω f₁ f₂ i hi₁ hi₂,
    blockTrace_long_short K τ ω f₃ f₄ i hi₃ (by exact le_rfl)] at htrace
  exact block_encode_ne_pair_encode K i (τ i) (labelResidue K f₃ i)
    (labelResidue K f₁ i) (labelResidue K f₂ i) (ω.block f₃ i) (ω.block f₁ i) (ω.block f₂ i)
    htrace.symm

omit [DecidableEq K] in
theorem shorter_levels_close_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (h₁₂ : f₂.level ≤ f₁.level) (h₃₄ : f₄.level ≤ f₃.level)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    f₂.level ≤ f₄.level + 3 ∧ f₄.level ≤ f₂.level + 3 := by
  have hmax := maximal_levels_close_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ h₁₂ h₃₄ heq
  exact ⟨shorter_level_le_add_three K τ ω f₁ f₂ f₃ f₄ h₁₂ hmax.1 heq,
    shorter_level_le_add_three K τ ω f₃ f₄ f₁ f₂ h₃₄ hmax.2 heq.symm⟩

omit [DecidableEq K] in
theorem clean_residue_eq_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (i : ℕ)
    (hi₁ : i < f₁.level) (hi₃ : i < f₃.level)
    (hi₂ : f₂.level + 2 ≤ i) (hi₄ : f₄.level + 2 ≤ i)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    labelResidue K f₁ i = labelResidue K f₃ i := by
  have htrace := congrArg (fun n => blockTrace K n i) heq
  rw [blockTrace_long_short K τ ω f₁ f₂ i hi₁ hi₂,
    blockTrace_long_short K τ ω f₃ f₄ i hi₃ hi₄] at htrace
  exact block_residue_eq_of_encode_eq K i (τ i) _ _ _ _ htrace

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/CleanModuli.lean` -/

/-! Polynomial congruences from the clean single-summand tail. -/

namespace Elementary

open _root_.Polynomial AuxiliaryModuli

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def segmentProduct (s n : ℕ) : K[X] := ∏ j ∈ Finset.range n, factor K (s + j)

omit [DecidableEq K] in
theorem segmentProduct_natDegree (s n : ℕ) :
    (segmentProduct K s n).natDegree = n * (2 * s + n) := by
  have hsum : ∑ j ∈ Finset.range n, (2 * (s + j) + 1) = n * (2 * s + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  unfold segmentProduct
  rw [Polynomial.natDegree_prod_of_monic]
  · simpa only [factor_natDegree] using hsum
  · intro j _; exact factor_monic K _

omit [DecidableEq K] in
theorem segmentProduct_dvd (s n : ℕ) {f : K[X]}
    (hf : ∀ j < n, factor K (s + j) ∣ f) : segmentProduct K s n ∣ f := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply factor_coprime
    omega
  · intro j hj
    exact hf j (Finset.mem_range.mp hj)

omit [DecidableEq K] in
theorem clean_segment_dvd_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    segmentProduct K (max f₂.level f₄.level + 2)
      (min f₁.level f₃.level - (max f₂.level f₄.level + 2)) ∣ f₁.polynomial - f₃.polynomial := by
  apply segmentProduct_dvd
  intro j hj
  have hmin₁ := Nat.min_le_left f₁.level f₃.level
  have hmin₃ := Nat.min_le_right f₁.level f₃.level
  have hmax₂ := Nat.le_max_left f₂.level f₄.level
  have hmax₄ := Nat.le_max_right f₂.level f₄.level
  have hr := clean_residue_eq_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄
    (max f₂.level f₄.level + 2 + j) (by omega) (by omega) (by omega) (by omega) heq
  have hv := congrArg Units.val hr
  simp only [labelResidue_val] at hv
  exact AdjoinRoot.mk_eq_mk.mp hv

omit [DecidableEq K] in
theorem clean_segment_degree_le_of_distinct (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (hne : f₁ ≠ f₃)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    (segmentProduct K (max f₂.level f₄.level + 2)
      (min f₁.level f₃.level - (max f₂.level f₄.level + 2))).natDegree ≤
      max (levelDegree f₁.level) (levelDegree f₃.level) := by
  have hpoly : f₁.polynomial - f₃.polynomial ≠ 0 := by
    intro h
    exact hne (Label.polynomial_injective (sub_eq_zero.mp h))
  have hd := Polynomial.natDegree_le_of_dvd
    (clean_segment_dvd_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ heq) hpoly
  have hs := Polynomial.natDegree_sub_le f₁.polynomial f₃.polynomial
  rw [Label.natDegree, Label.natDegree] at hs
  exact hd.trans hs

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PrefixDecoding.lean` -/

/-! Pair-sum decoding over every common initial sequence of complete blocks. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters AuxiliaryModuli PackedDigits

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem digitBlocks_pair_head_tail (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (i n : ℕ)
    (heq : MixedRadix.encode (digitBlocks K τ ω f₁ i (n + 1)) +
      MixedRadix.encode (digitBlocks K τ ω f₂ i (n + 1)) =
      MixedRadix.encode (digitBlocks K τ ω f₃ i (n + 1)) +
      MixedRadix.encode (digitBlocks K τ ω f₄ i (n + 1))) :
    labelResidue K f₁ i * labelResidue K f₂ i = labelResidue K f₃ i * labelResidue K f₄ i ∧
    MixedRadix.encode (digitBlocks K τ ω f₁ (i + 1) n) +
      MixedRadix.encode (digitBlocks K τ ω f₂ (i + 1) n) =
    MixedRadix.encode (digitBlocks K τ ω f₃ (i + 1) n) +
      MixedRadix.encode (digitBlocks K τ ω f₄ (i + 1) n) := by
  simp only [digitBlocks, MixedRadix.encode_append, blockDigits_place] at heq
  have hfront := prefix_pair_encode_eq
    (blockDigits_halfValid K i (τ i) (labelResidue K f₁ i) (ω.block f₁ i))
    (blockDigits_halfValid K i (τ i) (labelResidue K f₂ i) (ω.block f₂ i))
    (blockDigits_halfValid K i (τ i) (labelResidue K f₃ i) (ω.block f₃ i))
    (blockDigits_halfValid K i (τ i) (labelResidue K f₄ i) (ω.block f₄ i))
    (blockRadix K i) (blockDigits_place K i _ _ _) (blockDigits_place K i _ _ _)
    (blockDigits_place K i _ _ _) (blockDigits_place K i _ _ _) _ _ _ _ heq
  refine ⟨block_product_eq_of_encode_pair_eq K i (τ i) _ _ _ _ _ _ _ _ hfront, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (blockRadix_pos K i)
  nlinarith

omit [DecidableEq K] in
theorem digitBlocks_pair_residues (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (i n : ℕ)
    (heq : MixedRadix.encode (digitBlocks K τ ω f₁ i n) + MixedRadix.encode
      (digitBlocks K τ ω f₂ i n) =
      MixedRadix.encode (digitBlocks K τ ω f₃ i n) + MixedRadix.encode (digitBlocks K τ ω f₄ i n)) :
    ∀ j < n, labelResidue K f₁ (i + j) * labelResidue K f₂ (i + j) =
      labelResidue K f₃ (i + j) * labelResidue K f₄ (i + j) := by
  induction n generalizing i with
  | zero => intro j hj; omega
  | succ n ih =>
    have h := digitBlocks_pair_head_tail K τ ω f₁ f₂ f₃ f₄ i n heq
    intro j hj
    cases j with
    | zero => simpa only [Nat.add_zero] using h.1
    | succ j =>
      have ht := ih (i + 1) h.2 j (by omega)
      have hidx : i + 1 + j = i + (j + 1) := by omega
      rw [hidx] at ht
      exact ht

omit [DecidableEq K] in
theorem encoded_pair_prefix_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (m : ℕ)
    (h₁ : m ≤ f₁.level) (h₂ : m ≤ f₂.level) (h₃ : m ≤ f₃.level) (h₄ : m ≤ f₄.level)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    MixedRadix.encode (digitBlocks K τ ω f₁ 0 m) + MixedRadix.encode (digitBlocks K τ ω f₂ 0 m) =
      MixedRadix.encode (digitBlocks K τ ω f₃ 0 m) + MixedRadix.encode
        (digitBlocks K τ ω f₄ 0 m) := by
  obtain ⟨t₁, ht₁⟩ := encoded_prefix_decomposition K τ ω f₁ m h₁
  obtain ⟨t₂, ht₂⟩ := encoded_prefix_decomposition K τ ω f₂ m h₂
  obtain ⟨t₃, ht₃⟩ := encoded_prefix_decomposition K τ ω f₃ m h₃
  obtain ⟨t₄, ht₄⟩ := encoded_prefix_decomposition K τ ω f₄ m h₄
  rw [ht₁, ht₂, ht₃, ht₄] at heq
  exact prefix_pair_encode_eq (digitBlocks_halfValid K τ ω f₁ 0 m)
    (digitBlocks_halfValid K τ ω f₂ 0 m) (digitBlocks_halfValid K τ ω f₃ 0 m)
    (digitBlocks_halfValid K τ ω f₄ 0 m) (blockPlace K 0 m)
    (digitBlocks_place K τ ω f₁ 0 m) (digitBlocks_place K τ ω f₂ 0 m)
    (digitBlocks_place K τ ω f₃ 0 m) (digitBlocks_place K τ ω f₄ 0 m) t₁ t₂ t₃ t₄ heq

omit [DecidableEq K] in
theorem product_dvd_of_encoded_pair_eq (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (m : ℕ)
    (h₁ : m ≤ f₁.level) (h₂ : m ≤ f₂.level) (h₃ : m ≤ f₃.level) (h₄ : m ≤ f₄.level)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    product K m ∣ f₁.polynomial * f₂.polynomial - f₃.polynomial * f₄.polynomial := by
  have hprefix := encoded_pair_prefix_eq K τ ω f₁ f₂ f₃ f₄ m h₁ h₂ h₃ h₄ heq
  have hres := digitBlocks_pair_residues K τ ω f₁ f₂ f₃ f₄ 0 m hprefix
  apply product_dvd
  intro i hi
  have hri := hres i hi
  rw [Nat.zero_add] at hri
  have hu := congrArg Units.val hri
  simp only [Units.val_mul, labelResidue_val, ← map_mul] at hu
  exact AdjoinRoot.mk_eq_mk.mp hu

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/PairCoincidences.lean` -/

/-! Polynomial coincidences forced by a sufficiently long common prefix. -/

namespace Elementary

open _root_.Polynomial PolynomialCharacters AuxiliaryModuli

theorem unordered_pair_eq_of_monic_irreducible_products {K : Type*} [Field K]
    {f₁ f₂ f₃ f₄ : K[X]} (h₁ : Irreducible f₁) (_h₂ : Irreducible f₂)
    (h₃ : Irreducible f₃) (h₄ : Irreducible f₄)
    (m₁ : f₁.Monic) (_m₂ : f₂.Monic) (m₃ : f₃.Monic) (m₄ : f₄.Monic)
    (heq : f₁ * f₂ = f₃ * f₄) : (f₁ = f₃ ∧ f₂ = f₄) ∨ (f₁ = f₄ ∧ f₂ = f₃) := by
  have hdvd : f₁ ∣ f₃ * f₄ := ⟨f₂, heq.symm⟩
  rcases h₁.prime.dvd_mul.mp hdvd with h13 | h14
  · have e13 := Polynomial.eq_of_monic_of_associated m₁ m₃ (h₁.associated_of_dvd h₃ h13)
    subst f₃
    exact Or.inl ⟨rfl, mul_left_cancel₀ h₁.ne_zero heq⟩
  · have e14 := Polynomial.eq_of_monic_of_associated m₁ m₄ (h₁.associated_of_dvd h₄ h14)
    subst f₄
    exact Or.inr ⟨rfl, mul_left_cancel₀ h₁.ne_zero (by simpa only [mul_comm] using heq)⟩

theorem label_pair_eq_of_polynomial_products {K : Type*} [Field K]
    (f₁ f₂ f₃ f₄ : Label K)
    (heq : f₁.polynomial * f₂.polynomial = f₃.polynomial * f₄.polynomial) :
    (f₁ = f₃ ∧ f₂ = f₄) ∨ (f₁ = f₄ ∧ f₂ = f₃) := by
  rcases unordered_pair_eq_of_monic_irreducible_products f₁.irreducible f₂.irreducible
    f₃.irreducible f₄.irreducible f₁.monic f₂.monic f₃.monic f₄.monic heq with h | h
  · exact Or.inl ⟨Label.polynomial_injective h.1, Label.polynomial_injective h.2⟩
  · exact Or.inr ⟨Label.polynomial_injective h.1, Label.polynomial_injective h.2⟩

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem label_pair_eq_of_encoded_pair_eq_of_degree_bound (τ : MaskChoice K)
  (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (m : ℕ)
    (h₁ : m ≤ f₁.level) (h₂ : m ≤ f₂.level) (h₃ : m ≤ f₃.level) (h₄ : m ≤ f₄.level)
    (hdegree : max (levelDegree f₁.level + levelDegree f₂.level)
      (levelDegree f₃.level + levelDegree f₄.level) < m ^ 2)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    (f₁ = f₃ ∧ f₂ = f₄) ∨ (f₁ = f₄ ∧ f₂ = f₃) := by
  have hdiv := product_dvd_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ m h₁ h₂ h₃ h₄ heq
  apply label_pair_eq_of_polynomial_products
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv
  rw [product_natDegree]
  apply (Polynomial.natDegree_sub_le _ _).trans_lt
  rw [Polynomial.natDegree_mul f₁.irreducible.ne_zero f₂.irreducible.ne_zero,
    Polynomial.natDegree_mul f₃.irreducible.ne_zero f₄.irreducible.ne_zero,
    Label.natDegree, Label.natDegree, Label.natDegree, Label.natDegree]
  exact hdegree

omit [DecidableEq K] in
theorem common_modulus_degree_le_of_nontrivial_pair (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (m : ℕ)
    (h₁ : m ≤ f₁.level) (h₂ : m ≤ f₂.level) (h₃ : m ≤ f₃.level) (h₄ : m ≤ f₄.level)
    (hne : ¬((f₁ = f₃ ∧ f₂ = f₄) ∨ (f₁ = f₄ ∧ f₂ = f₃)))
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    m ^ 2 ≤ max (levelDegree f₁.level + levelDegree f₂.level)
      (levelDegree f₃.level + levelDegree f₄.level) := by
  by_contra h
  exact hne (label_pair_eq_of_encoded_pair_eq_of_degree_bound K τ ω f₁ f₂ f₃ f₄ m
    h₁ h₂ h₃ h₄ (by omega) heq)

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/SidonDegreeBounds.lean` -/

/-! The numerical contradiction for the four construction levels. -/

namespace Elementary

theorem levelDegree_le_shift (n m : ℕ) (hn : 3 ≤ n) (hnm : n + 1 ≤ m) :
    (levelDegree n : ℝ) ≤ (7 / 20 : ℝ) * (m : ℝ) ^ 2 := by
  have h := levelDegree_lt_next_window n hn
  have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
  linarith

theorem four_level_degree_contradiction (a b c d : ℕ)
    (ha : 400 ≤ a) (hb : 400 ≤ b) (hc : 400 ≤ c) (hd : 400 ≤ d) (hba : b ≤ a)
    (hac : a ≤ c + 1) (hca : c ≤ a + 1) (hbd : b ≤ d + 3) (hdb : d ≤ b + 3)
    (hprod : (min b d) ^ 2 ≤ max (levelDegree a + levelDegree b) (levelDegree c + levelDegree d))
    (hsingle : (min a c - (max b d + 2)) *
      (2 * (max b d + 2) + (min a c - (max b d + 2))) ≤ max (levelDegree a) (levelDegree c)) :
    False := by
  have hA := levelDegree_le_shift a (a + 2) (by omega) (by omega)
  have hB := levelDegree_le_shift b (b + 5) (by omega) (by omega)
  have hC := levelDegree_le_shift c (a + 2) (by omega) (by omega)
  have hD := levelDegree_le_shift d (b + 5) (by omega) (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hA hB hC hD
  have ha' : (400 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (400 : ℝ) ≤ b := by exact_mod_cast hb
  have hmin : (b : ℝ) - 4 ≤ (min b d : ℕ) := by
    have hn : b ≤ min b d + 4 := by omega
    have hr : (b : ℝ) ≤ (min b d : ℕ) + 4 := by exact_mod_cast hn
    linarith
  have hminsq : ((b : ℝ) - 4) ^ 2 ≤ ((min b d : ℕ) : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hmin
  have hp : ((min b d : ℕ) : ℝ) ^ 2 ≤
      (7 / 20 : ℝ) * (((a : ℝ) + 2) ^ 2 + ((b : ℝ) + 5) ^ 2) := by
    rcases le_max_iff.mp hprod with hp | hp
    · have hr : ((min b d : ℕ) : ℝ) ^ 2 ≤ (levelDegree a : ℝ) + levelDegree b :=
      by exact_mod_cast hp
      linarith
    · have hr : ((min b d : ℕ) : ℝ) ^ 2 ≤ (levelDegree c : ℝ) + levelDegree d :=
      by exact_mod_cast hp
      linarith
  let s : ℕ := max b d + 2
  let t : ℕ := min a c
  let E : ℕ := (t - s) * (2 * s + (t - s))
  have hE : (E : ℝ) ≤ (7 / 20 : ℝ) * ((a : ℝ) + 2) ^ 2 := by
    change E ≤ max (levelDegree a) (levelDegree c) at hsingle
    rcases le_max_iff.mp hsingle with he | he
    · have hr : (E : ℝ) ≤ levelDegree a := by exact_mod_cast he
      exact hr.trans hA
    · have hr : (E : ℝ) ≤ levelDegree c := by exact_mod_cast he
      exact hr.trans hC
  have ht : (a : ℝ) - 1 ≤ (t : ℝ) := by
    have hn : a ≤ t + 1 := by dsimp only [t]; omega
    have hr : (a : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hs : (s : ℝ) ≤ (b : ℝ) + 7 := by
    have hn : s ≤ b + 7 := by dsimp only [s]; omega
    exact_mod_cast hn
  have ht2 : ((a : ℝ) - 1) ^ 2 ≤ (t : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) ht
  have hs2 : (s : ℝ) ^ 2 ≤ ((b : ℝ) + 7) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hs
  have hdiff : ((a : ℝ) - 1) ^ 2 - ((b : ℝ) + 7) ^ 2 ≤ E := by
    by_cases hst : s ≤ t
    · have hnat : E + s ^ 2 = t ^ 2 := by
        dsimp only [E]
        have h := Nat.sub_add_cancel hst
        nlinarith
      have hr : (E : ℝ) + (s : ℝ) ^ 2 = (t : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    · have hts : (t : ℝ) ≤ s := by exact_mod_cast (show t ≤ s by omega)
      have hts2 : (t : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by gcongr
      have hEpos : (0 : ℝ) ≤ E := Nat.cast_nonneg _
      linarith
  exact scale_contradiction a b ha' (by exact_mod_cast hba) (hminsq.trans hp) (hdiff.trans hE)

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/SidonEncoding.lean` -/

/-! The tagged integer encoding is Sidon for every choice of masks, tags, and digits. -/

namespace Elementary

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [DecidableEq K] in
theorem encoded_pair_unique_ordered (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K) (h₁₂ : f₂.level ≤ f₁.level) (h₃₄ : f₄.level ≤ f₃.level)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    (encoded K τ ω f₁ = encoded K τ ω f₃ ∧ encoded K τ ω f₂ = encoded K τ ω f₄) ∨
      (encoded K τ ω f₁ = encoded K τ ω f₄ ∧ encoded K τ ω f₂ = encoded K τ ω f₃) := by
  by_contra hne
  have hlabels : ¬((f₁ = f₃ ∧ f₂ = f₄) ∨ (f₁ = f₄ ∧ f₂ = f₃)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne (by simp)
  have hsingle : f₁ ≠ f₃ := by
    intro h
    subst f₃
    exact hne (Or.inl ⟨rfl, Nat.add_left_cancel heq⟩)
  have hmax := maximal_levels_close_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ h₁₂ h₃₄ heq
  have hshort := shorter_levels_close_of_encoded_pair_eq K τ ω f₁ f₂ f₃ f₄ h₁₂ h₃₄ heq
  have hprod := common_modulus_degree_le_of_nontrivial_pair K τ ω f₁ f₂ f₃ f₄
    (min f₂.level f₄.level) (by omega) (Nat.min_le_left _ _) (by omega)
      (Nat.min_le_right _ _) hlabels heq
  have hclean := clean_segment_degree_le_of_distinct K τ ω f₁ f₂ f₃ f₄ hsingle heq
  rw [segmentProduct_natDegree] at hclean
  exact four_level_degree_contradiction f₁.level f₂.level f₃.level f₄.level
    f₁.level_ge f₂.level_ge f₃.level_ge f₄.level_ge h₁₂ hmax.1 hmax.2 hshort.1 hshort.2 hprod hclean

omit [DecidableEq K] in
theorem encoded_pair_unique (τ : MaskChoice K) (ω : IntegerParameters K)
    (f₁ f₂ f₃ f₄ : Label K)
    (heq : encoded K τ ω f₁ + encoded K τ ω f₂ = encoded K τ ω f₃ + encoded K τ ω f₄) :
    (encoded K τ ω f₁ = encoded K τ ω f₃ ∧ encoded K τ ω f₂ = encoded K τ ω f₄) ∨
      (encoded K τ ω f₁ = encoded K τ ω f₄ ∧ encoded K τ ω f₂ = encoded K τ ω f₃) := by
  rcases le_total f₂.level f₁.level with h₁₂ | h₂₁
  · rcases le_total f₄.level f₃.level with h₃₄ | h₄₃
    · exact encoded_pair_unique_ordered K τ ω f₁ f₂ f₃ f₄ h₁₂ h₃₄ heq
    · have h := encoded_pair_unique_ordered K τ ω f₁ f₂ f₄ f₃ h₁₂ h₄₃ (by omega)
      tauto
  · rcases le_total f₄.level f₃.level with h₃₄ | h₄₃
    · have h := encoded_pair_unique_ordered K τ ω f₂ f₁ f₃ f₄ h₂₁ h₃₄ (by omega)
      tauto
    · have h := encoded_pair_unique_ordered K τ ω f₂ f₁ f₄ f₃ h₂₁ h₄₃ (by omega)
      tauto

noncomputable def encodedSet (τ : MaskChoice K) (ω : IntegerParameters K) : Set ℕ :=
  Set.range (encoded K τ ω)

omit [DecidableEq K] in
/-- No probability or distribution hypothesis is needed for the Sidon property. -/
theorem encodedSet_isSidon (τ : MaskChoice K) (ω : IntegerParameters K) :
    IsSidon (encodedSet K τ ω) := by
  intro a b c d ha hb hc hd heq
  obtain ⟨f₁, rfl⟩ := ha
  obtain ⟨f₂, rfl⟩ := hb
  obtain ⟨f₃, rfl⟩ := hc
  obtain ⟨f₄, rfl⟩ := hd
  exact encoded_pair_unique K τ ω f₁ f₂ f₃ f₄ heq

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/ParameterSelection.lean` -/

/-! The final countable-product choice and conversion to an asymptotic basis. -/

namespace Elementary

open AuxiliaryModuli _root_.Filter

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def parametersFromLevels (ξ : ∀ k, LevelParameters K k) : IntegerParameters K where
  block f i := if hi : i < f.level then (ξ f.level f.2).1 ⟨i, hi⟩ else Classical.choice
    (blockChoiceNonempty i)
  top f := (ξ f.level f.2).2

omit [DecidableEq K] in
theorem localValue_parametersFromLevels (τ : MaskChoice K) (ξ : ∀ k, LevelParameters K k)
    (k : ℕ) (hk : 400 ≤ k) (f : LevelLabel K k) :
    localValue K τ k f (ξ k f) =
      encoded K τ (parametersFromLevels K ξ) ⟨⟨k, hk⟩, f⟩ := by
  apply localValue_eq_encoded K τ (parametersFromLevels K ξ) ⟨⟨k, hk⟩, f⟩ (ξ k f)
  · intro i
    change Fin k at i
    change (if hi : i.1 < k then (ξ k f).1 ⟨i.1, hi⟩ else Classical.choice
      (blockChoiceNonempty i)) = _
    rw [dif_pos i.2]
  · rfl

omit [DecidableEq K] in
theorem locallyRepresented_mem_tripleSumset (τ : MaskChoice K) (ξ : ∀ k, LevelParameters K k)
    (k m : ℕ) (hk : 400 ≤ k) (hm : LocallyRepresented K τ k (ξ k) m) :
    m ∈ TripleSumset (encodedSet K τ (parametersFromLevels K ξ)) := by
  obtain ⟨f₁, f₂, f₃, he⟩ := hm
  have hmem (f : LevelLabel K k) : localValue K τ k f (ξ k f) ∈
      encodedSet K τ (parametersFromLevels K ξ) :=
    ⟨⟨⟨k, hk⟩, f⟩, (localValue_parametersFromLevels K τ ξ k hk f).symm⟩
  exact ⟨_, hmem f₁, _, hmem f₂, _, hmem f₃, he.symm⟩

omit [DecidableEq K] in
theorem encoded_basis_of_eventual_windows (τ : MaskChoice K) (ξ : ∀ k, LevelParameters K k)
    (hcover : ∀ᶠ k in atTop, ∀ m, 6 * blockPlace K 0 k ≤ m →
      m < 6 * blockPlace K 0 (k + 1) → LocallyRepresented K τ k (ξ k) m) :
    IsAsymptoticBasisOfOrderThree (encodedSet K τ (parametersFromLevels K ξ)) := by
  apply (isAsymptoticBasisOfOrderThree_iff_eventually _).mpr
  have hlevels := (tendsto_targetLevel K).eventually (hcover.and (eventually_ge_atTop 400))
  filter_upwards [hlevels, eventually_ge_atTop 6] with m hm h6
  have hw := targetLevel_window K m h6
  exact locallyRepresented_mem_tripleSumset K τ ξ (targetLevel K m) m hm.2 (hm.1 m hw.1 hw.2)

theorem exists_eventually_covering_levels (τ : MaskChoice CoefficientField)
    (hτ : ∀ᶠ k in atTop, ∀ z : MaskTarget CoefficientField k,
      MaskTargetHit CoefficientField (fun i => τ i) z) :
    ∃ ξ : ∀ k, LevelParameters CoefficientField k,
      ∀ᶠ k in atTop, ∀ m, 6 * blockPlace CoefficientField 0 k ≤ m →
        m < 6 * blockPlace CoefficientField 0 (k + 1) →
        LocallyRepresented CoefficientField τ k (ξ k) m := by
  classical
  let X (k : ℕ) := LevelParameters CoefficientField k
  let (k : ℕ) : MeasurableSpace (X k) := ⊤
  let (k : ℕ) : DiscreteMeasurableSpace (X k) := ⟨fun _ => trivial⟩
  let μ := UniformProducts.productMeasure X
  let bad (k : ℕ) : Set (∀ k, X k) := {ξ | WindowFailure τ k (ξ k)}
  have hbad : ∀ᶠ k in atTop, μ.real (bad k) ≤ Real.exp (-(k : ℝ)) := by
    filter_upwards [eventually_window_failure_density τ hτ] with k hk
    have he := UniformProducts.coordinate_density X k (WindowFailure τ k)
    exact he.trans_le hk
  obtain ⟨ξ, hξ⟩ := exists_eventually_avoiding_events μ bad (fun k => Real.exp (-(k : ℝ)))
    Real.summable_exp_neg_nat hbad
  refine ⟨ξ, hξ.mono ?_⟩
  intro k hk m hlo hhi
  by_contra h
  exact hk ⟨⟨m, hhi⟩, hlo, h⟩

theorem exists_encoded_asymptoticBasis :
    ∃ τ : MaskChoice CoefficientField, ∃ ω : IntegerParameters CoefficientField,
      IsAsymptoticBasisOfOrderThree (encodedSet CoefficientField τ ω) := by
  obtain ⟨τ, hτ⟩ := exists_eventually_good_masks CoefficientField
  obtain ⟨ξ, hξ⟩ := exists_eventually_covering_levels τ hτ
  exact ⟨τ, parametersFromLevels CoefficientField ξ,
    encoded_basis_of_eventual_windows CoefficientField τ ξ hξ⟩

end Elementary

/-! ### Upstream module `ErdosProblems/Erdos157/Unconditional.lean` -/

/-!
# Erdős problem 157

An unconditional elementary construction of an infinite Sidon set that is an
asymptotic basis of order three. The proof uses the standard Lean logical axioms,
with no additional axioms, proof placeholders, or increased computational limits.
-/

section

open Elementary Elementary.AuxiliaryModuli

/-- There exists an infinite Sidon subset of the natural numbers that is an
asymptotic basis of order three. -/
theorem erdos_157 : ∃ S : Set ℕ, S.Infinite ∧ IsSidon S ∧ IsAsymptoticBasisOfOrderThree S := by
  obtain ⟨τ, ω, hbasis⟩ := exists_encoded_asymptoticBasis
  exact ⟨encodedSet CoefficientField τ ω, infinite_of_isAsymptoticBasisOfOrderThree hbasis,
    encodedSet_isSidon CoefficientField τ ω, hbasis⟩

end

#print axioms erdos_157
-- 'Erdos157.erdos_157' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos157
