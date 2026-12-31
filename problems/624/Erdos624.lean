import Mathlib

namespace Erdos624

/-
# Erdős Problem 624

Let $X$ be a finite set of size $n$ and $H(n)$ be such that there is a function $f:\{A : A\subseteq
X\}\to X$ so that for every $Y\subseteq X$ with $\lvert Y\rvert \geq H(n)$ we have
\[\{ f(A) : A\subseteq Y\}=X.\]
Prove that
\[H(n)-\log_2 n \to \infty.\]

This is **false**, as Howe, Huffman, Kohlmeyer and Kruer proved. `erdos_624` shows that $H(n)-\log_2
n$ does not tend to infinity, where $H(n)$ is the least integer with the stated property.

Formalised by Ying Chen in `yingchen066/erdos-624-lean` (`Erdos624/RepairAndMain.lean`); the 5
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed and with the final theorem named `erdos_624` (upstream `not_erdos_624`).
No mathematical content is changed.

Declarations that `erdos_624` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos624/LinearAlgebraCounting.lean` -/

/-!
# Linear-Algebraic and Pure-`ℕ` Counting Lemmas over `ZMod 2`

This module establishes the six general counting lemmas used throughout the disproof of
Erdős Problem 624:

* `exists_not_mem_of_lt_of_lt` (Lemma A1): two proper submodules cannot cover an ambient submodule.
* `card_preimage_mul_eq` (Lemma A2): uniform fibers of surjective `AddMonoidHom`s between finite
  groups.
* `pow_sq_le_four_mul_prod_sub_pow` (Lemma A3): $2^{r^2} \le 4 \prod_{i=0}^{r-1} (2^r - 2^i)$.
* `card_submodules_finrank_eq_le` (Lemma A4): at most $4 \cdot 2^{r(N-r)}$ subspaces of dimension
  $r$ in an $N$-dimensional `ZMod 2`-space.
* `card_linearMap_finrank_range_le` (Lemma A5): rank-deficiency count for linear maps between
  finite `ZMod 2`-spaces.
* `pow_two_mul_pow_pred_lt_pow` (Lemma A6): pure-`ℕ` Bernoulli inequality
  $2^E (M - 1)^N < M^N$ for $M \ge 2$ and $N \ge M(E + 1)$.
-/

/-! ### Lemma A1: Two proper submodules cannot cover a submodule -/

/-- Two strictly smaller submodules `U₁, U₂ < S` cannot cover `S`. -/
theorem exists_not_mem_of_lt_of_lt {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S U₁ U₂ : Submodule R M} (h₁ : U₁ < S) (h₂ : U₂ < S) :
    ∃ x ∈ S, x ∉ U₁ ∧ x ∉ U₂ := by
  have ⟨u, huS, hu₁⟩ : ∃ u ∈ S, u ∉ U₁ := by
    by_contra h
    push Not at h
    exact h₁.not_ge h
  by_cases hu₂ : u ∈ U₂
  · have ⟨v, hvS, hv₂⟩ : ∃ v ∈ S, v ∉ U₂ := by
      by_contra h
      push Not at h
      exact h₂.not_ge h
    by_cases hv₁ : v ∈ U₁
    · refine ⟨u + v, S.add_mem huS hvS, ?_, ?_⟩
      · intro huv
        have : u = (u + v) - v := (add_sub_cancel_right u v).symm
        rw [this] at hu₁
        exact hu₁ (U₁.sub_mem huv hv₁)
      · intro huv
        have : v = (u + v) - u := (add_sub_cancel_left u v).symm
        rw [this] at hv₂
        exact hv₂ (U₂.sub_mem huv hu₂)
    · exact ⟨v, hvS, hv₁, hv₂⟩
  · exact ⟨u, huS, hu₁, hu₂⟩

/-! ### Lemma A2: Uniform fibers of surjective group homomorphisms -/

/-- Every fiber of a surjective `AddMonoidHom` between finite groups has the same cardinality as
the kernel. -/
private theorem card_fiber_eq_card_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (hπ : Function.Surjective π) (b : B) :
    Nat.card {a : A // π a = b} = Nat.card π.ker := by
  obtain ⟨a₀, rfl⟩ := hπ b
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ => ⟨a - a₀, by simp [AddMonoidHom.mem_ker, ha]⟩
      invFun := fun ⟨k, hk⟩ => ⟨k + a₀, by
        rw [AddMonoidHom.mem_ker] at hk
        simp [hk]⟩
      left_inv := fun ⟨a, _⟩ => by ext; exact sub_add_cancel a a₀
      right_inv := fun ⟨k, _⟩ => by ext; exact add_sub_cancel_right k a₀ }

/-- Uniform-fiber counting identity for a surjective `AddMonoidHom` `π : A →+ B`:
`|{a | P (π a)}| · |B| = |A| · |{b | P b}|`. -/
theorem card_preimage_mul_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (π : A →+ B) (hπ : Function.Surjective π) (P : B → Prop) :
    Nat.card {a : A // P (π a)} * Nat.card B = Nat.card A * Nat.card {b : B // P b} := by
  open scoped Classical in
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have hfiber : ∀ b : B, Fintype.card {a : A // π a = b} = Fintype.card π.ker := fun b => by
    simpa [Nat.card_eq_fintype_card] using card_fiber_eq_card_ker π hπ b
  have hS : Nat.card {a : A // P (π a)} = Nat.card {b : B // P b} * Fintype.card π.ker := by
    let e : {a : A // P (π a)} ≃ Σ b : {b : B // P b}, {a : A // π a = b.1} :=
      { toFun := fun ⟨a, ha⟩ => ⟨⟨π a, ha⟩, ⟨a, rfl⟩⟩
        invFun := fun ⟨⟨_, hb⟩, ⟨a, ha⟩⟩ => ⟨a, ha.symm ▸ hb⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ => by
          dsimp at ha ⊢
          cases ha
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [hfiber, Nat.card_eq_fintype_card]
  have hA : Nat.card A = Nat.card B * Fintype.card π.ker := by
    let e : A ≃ Σ b : B, {a : A // π a = b} :=
      { toFun := fun a => ⟨π a, ⟨a, rfl⟩⟩
        invFun := fun ⟨_, ⟨a, _⟩⟩ => a
        left_inv := fun _ => rfl
        right_inv := fun ⟨b, ⟨a, ha⟩⟩ => by
          dsimp at ha ⊢
          cases ha
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [hfiber, Nat.card_eq_fintype_card]
  rw [hS, hA]
  ring

/-- Pulling back a fractional upper bound along a surjective linear map. -/
theorem card_preimage_le_of_surjective {R A B : Type*} [Semiring R]
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] [Finite A] [Finite B]
    (π : A →ₗ[R] B) (hπ : Function.Surjective π) (P : B → Prop) {c d : ℕ}
    (h : Nat.card {b : B // P b} * c ≤ d * Nat.card B) :
    Nat.card {a : A // P (π a)} * c ≤ d * Nat.card A := by
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have heq : Nat.card {a : A // P (π a)} * Nat.card B =
      Nat.card A * Nat.card {b : B // P b} :=
    card_preimage_mul_eq π.toAddMonoidHom hπ P
  have hmul : Nat.card {a : A // P (π a)} * c * Nat.card B ≤ d * Nat.card A * Nat.card B := by
    calc Nat.card {a : A // P (π a)} * c * Nat.card B
        = Nat.card {a : A // P (π a)} * Nat.card B * c := by ring
      _ = Nat.card A * (Nat.card {b : B // P b} * c) := by rw [heq]; ring
      _ ≤ Nat.card A * (d * Nat.card B) := Nat.mul_le_mul_left _ h
      _ = d * Nat.card A * Nat.card B := by ring
  exact Nat.le_of_mul_le_mul_right hmul hBpos

/-! ### Lemma A3: Lower bound on `∏_{i < r} (2^r - 2^i)` -/

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℚ) (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg hx0 hsum0]

private theorem sum_half_pow_Ico (r : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.Ico 3 (r + 1), ((1 / 2 : ℚ) ^ j) = 1 / 4 - (1 / 2 : ℚ) ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr with heq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      norm_num
    · have hm : 2 ≤ m := by omega
      have hIco : Finset.Ico 3 (m + 1 + 1) = insert (m + 1) (Finset.Ico 3 (m + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), ih hm]
      ring

private theorem quarter_le_prod_one_sub_half_pow (r : ℕ) :
    (1 / 4 : ℚ) ≤ ∏ j ∈ Finset.Ico 1 (r + 1), (1 - (1 / 2 : ℚ) ^ j) := by
  match r with
  | 0 => norm_num
  | 1 =>
    have : Finset.Ico 1 2 = {1} := by decide
    rw [this]; norm_num
  | 2 =>
    have : Finset.Ico 1 3 = {1, 2} := by decide
    rw [this]; norm_num
  | r + 3 =>
    have hsplit : Finset.Ico 1 (r + 4) =
        insert 1 (insert 2 (Finset.Ico 3 (r + 4))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : (3 / 4 : ℚ) ≤ ∏ j ∈ Finset.Ico 3 (r + 4), (1 - (1 / 2 : ℚ) ^ j) := by
      have h1 := one_sub_sum_le_prod_one_sub (Finset.Ico 3 (r + 4)) (fun j => (1 / 2 : ℚ) ^ j)
        (fun j _ => by positivity)
        (fun j _ => pow_le_one₀ (by norm_num) (by norm_num))
      rw [sum_half_pow_Ico (r + 3) (by omega)] at h1
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (r + 3) := by positivity
      linarith
    nlinarith

/-- Lower bound on the count of ordered bases of `(ZMod 2)^r`:
`2^(r^2) ≤ 4 * ∏ i : Fin r, (2^r - 2^i)`. -/
theorem pow_sq_le_four_mul_prod_sub_pow (r : ℕ) :
    2 ^ (r ^ 2) ≤ 4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := by
  have hcast : ((2 ^ (r ^ 2) : ℕ) : ℚ) ≤
      ((4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) : ℕ) : ℚ) := by
    have hprod_eq : ((∏ i : Fin r, (2 ^ r - 2 ^ i.val) : ℕ) : ℚ) =
        (2 : ℚ) ^ (r ^ 2) * ∏ j ∈ Finset.Ico 1 (r + 1), (1 - (1 / 2 : ℚ) ^ j) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => 2 ^ r - 2 ^ i), Nat.cast_prod]
      have hterm : ∀ i ∈ Finset.range r,
          ((2 ^ r - 2 ^ i : ℕ) : ℚ) = (2 : ℚ) ^ r * (1 - (1 / 2 : ℚ) ^ (r - i)) := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hle : 2 ^ i ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hir.le
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h2r : (2 : ℚ) ^ r = (2 : ℚ) ^ i * (2 : ℚ) ^ (r - i) := by
          rw [← pow_add, Nat.add_sub_of_le hir.le]
        have hpow : (2 : ℚ) ^ r * (1 / 2 : ℚ) ^ (r - i) = (2 : ℚ) ^ i := by
          rw [h2r, mul_assoc, ← mul_pow]
          norm_num
        linarith
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, ← sq]
      congr 1
      refine Finset.prod_bij (fun i _ => r - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Ico]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        refine ⟨r - j, ?_, by omega⟩
        simp only [Finset.mem_range]
        omega
      · intro _ _; rfl
    rw [Nat.cast_mul, Nat.cast_ofNat, hprod_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hq := quarter_le_prod_one_sub_half_pow r
    have hpow_pos : (0 : ℚ) ≤ (2 : ℚ) ^ (r ^ 2) := by positivity
    nlinarith
  exact_mod_cast hcast

/-! ### Lemma A4: Counting `r`-dimensional subspaces over `ZMod 2` -/

private theorem sigma_ext_sub {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    {U₁ U₂ : {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}}
    {s₁ : {s : Fin r → U₁.1 // LinearIndependent (ZMod 2) s}}
    {s₂ : {s : Fin r → U₂.1 // LinearIndependent (ZMod 2) s}}
    (hU : U₁.1 = U₂.1) (hs : ∀ i, (s₁.1 i : V) = (s₂.1 i : V)) :
    (⟨U₁, s₁⟩ : Σ U : {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r},
      {s : Fin r → U.1 // LinearIndependent (ZMod 2) s}) = ⟨U₂, s₂⟩ := by
  rcases U₁ with ⟨U₁, hU₁⟩
  rcases U₂ with ⟨U₂, hU₂⟩
  dsimp at hU
  subst hU
  congr 1
  ext i
  exact hs i

/-- The number of `r`-dimensional `ZMod 2`-submodules of an `N`-dimensional space `V` is at most
`4 * 2^(r * (N - r))`. -/
theorem card_submodules_finrank_eq_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) V) :
    Nat.card {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r} ≤
      4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
  open scoped Classical in
  have : Fintype V := Fintype.ofFinite V
  let N := Module.finrank (ZMod 2) V
  let SubR := {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}
  have : Finite SubR := Finite.of_injective (fun U : SubR => (U.1 : Set V))
    (fun U₁ U₂ h => Subtype.ext (SetLike.coe_injective h))
  have : Fintype SubR := Fintype.ofFinite SubR
  -- Bijection between linearly independent r-tuples in V and pairs (U, ordered basis of U)
  let e : {s : Fin r → V // LinearIndependent (ZMod 2) s} ≃
      Σ U : SubR, {s : Fin r → U.1 // LinearIndependent (ZMod 2) s} :=
    { toFun := fun ⟨s, hs⟩ =>
        let U : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range s)
        have hU : Module.finrank (ZMod 2) U = r := by
          rw [finrank_span_eq_card hs, Fintype.card_fin]
        let s' : Fin r → U := fun i => ⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩
        have hs' : LinearIndependent (ZMod 2) s' :=
          hs.of_comp U.subtype
        ⟨⟨U, hU⟩, ⟨s', hs'⟩⟩
      invFun := fun ⟨⟨U, _⟩, ⟨s', hs'⟩⟩ =>
        ⟨fun i => (s' i).1, hs'.map' U.subtype U.ker_subtype⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨U, hU⟩, ⟨s', hs'⟩⟩ => by
        have hspan : Submodule.span (ZMod 2) (Set.range (fun i => (s' i).1)) = U := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (s' i).2
          · have hli : LinearIndependent (ZMod 2) (fun i => (s' i).1) :=
              hs'.map' U.subtype U.ker_subtype
            rw [finrank_span_eq_card hli, Fintype.card_fin, hU]
        exact sigma_ext_sub hspan (fun _ => rfl) }
  have hLHS : Nat.card {s : Fin r → V // LinearIndependent (ZMod 2) s} =
      ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by
    simpa [N, ZMod.card] using card_linearIndependent (K := ZMod 2) (V := V) hr
  have hRHS : Nat.card (Σ U : SubR, {s : Fin r → U.1 // LinearIndependent (ZMod 2) s}) =
      Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := by
    have hfiber : ∀ U : SubR,
        Nat.card {s : Fin r → U.1 // LinearIndependent (ZMod 2) s} =
          ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := fun U => by
      have hle : r ≤ Module.finrank (ZMod 2) U.1 := le_of_eq U.2.symm
      simpa [U.2, ZMod.card] using card_linearIndependent (K := ZMod 2) (V := U.1) hle
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    simp_rw [← Nat.card_eq_fintype_card, hfiber]
    simp
  have hcount : Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) =
      ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by
    rw [← hRHS, ← Nat.card_congr e, hLHS]
  have hprod_le : ∏ i : Fin r, (2 ^ N - 2 ^ i.val) ≤ 2 ^ (r * N) := by
    calc ∏ i : Fin r, (2 ^ N - 2 ^ i.val)
        ≤ ∏ _i : Fin r, 2 ^ N :=
          Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
      _ = (2 ^ N) ^ r := by simp
      _ = 2 ^ (r * N) := by rw [← pow_mul, mul_comm]
  have hmul : Nat.card SubR * 2 ^ (r ^ 2) ≤ (4 * 2 ^ (r * (N - r))) * 2 ^ (r ^ 2) := by
    calc Nat.card SubR * 2 ^ (r ^ 2)
        ≤ Nat.card SubR * (4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val)) :=
          Nat.mul_le_mul_left _ (pow_sq_le_four_mul_prod_sub_pow r)
      _ = 4 * (Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val)) := by ring
      _ = 4 * ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by rw [hcount]
      _ ≤ 4 * 2 ^ (r * N) := Nat.mul_le_mul_left 4 hprod_le
      _ = (4 * 2 ^ (r * (N - r))) * 2 ^ (r ^ 2) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          have : r * (N - r) + r ^ 2 = r * N := by
            rw [sq, ← Nat.mul_add, Nat.sub_add_cancel hr]
          exact this.symm
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### Lemma A5: Counting rank-deficient linear maps over `ZMod 2` -/

/-- Any submodule `S` of a finite-dimensional `ZMod 2`-space `V` with `finrank S ≤ r ≤ finrank V`
extends to a submodule `U ≥ S` of exact dimension `r`. -/
theorem exists_submodule_ge_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (S : Submodule (ZMod 2) V) {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S ≤ r) (hr : r ≤ Module.finrank (ZMod 2) V) :
    ∃ U : Submodule (ZMod 2) V, S ≤ U ∧ Module.finrank (ZMod 2) U = r := by
  suffices ∀ d (S : Submodule (ZMod 2) V), Module.finrank (ZMod 2) S + d = r →
      ∃ U : Submodule (ZMod 2) V, S ≤ U ∧ Module.finrank (ZMod 2) U = r from
    this (r - Module.finrank (ZMod 2) S) S (Nat.add_sub_of_le hSr)
  intro d
  induction d with
  | zero =>
    intro S hS
    exact ⟨S, le_rfl, by omega⟩
  | succ d ih =>
    intro S hS
    have hlt : Module.finrank (ZMod 2) S < Module.finrank (ZMod 2) V := by omega
    have hne : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun v _ => h v)
    have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ S.zero_mem)
    let L := Submodule.span (ZMod 2) ({v} : Set V)
    have hL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv0
    have hinf : S ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hc1 : c = 1 := by
          fin_cases c
          · exact absurd rfl hc
          · rfl
        rw [hc1, one_smul] at hx
        exact hv hx.1
    have hdim : Module.finrank (ZMod 2) (S ⊔ L : Submodule (ZMod 2) V) =
        Module.finrank (ZMod 2) S + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S L
      rw [hinf, finrank_bot, hL, add_zero] at h
      exact h
    obtain ⟨U, hSU, hUr⟩ := ih (S ⊔ L) (by omega)
    exact ⟨U, le_trans le_sup_left hSU, hUr⟩

/-- Finite-ness of the space of linear maps between finite modules. -/
theorem finite_linearMap {R W V : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [AddCommMonoid V] [Module R V] [Finite W] [Finite V] : Finite (W →ₗ[R] V) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Cardinality of the space of `ZMod 2`-linear maps `W →ₗ[ZMod 2] V`. -/
theorem card_linearMap_zmod2 (W V : Type*)
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card (W →ₗ[ZMod 2] V) = 2 ^ (Module.finrank (ZMod 2) W * Module.finrank (ZMod 2) V) := by
  have : Finite (W →ₗ[ZMod 2] V) := finite_linearMap
  have : Fintype (W →ₗ[ZMod 2] V) := Fintype.ofFinite (W →ₗ[ZMod 2] V)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Module.finrank_linearMap]

/-- Fraction of `ZMod 2`-linear maps `W →ₗ[ZMod 2] V` of rank `≤ r` (for `r ≤ dim V`):
`|{φ | rank φ ≤ r}| · 2^((N - r)(D - r)) ≤ 4 · |W →ₗ V|`. -/
theorem card_linearMap_finrank_range_le {W V : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) V) :
    Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} *
      2 ^ ((Module.finrank (ZMod 2) V - r) * (Module.finrank (ZMod 2) W - r)) ≤
      4 * Nat.card (W →ₗ[ZMod 2] V) := by
  open scoped Classical in
  have : Finite (W →ₗ[ZMod 2] V) := finite_linearMap
  set D := Module.finrank (ZMod 2) W
  set N := Module.finrank (ZMod 2) V
  by_cases hDr : D < r
  · have hsub : D - r = 0 := Nat.sub_eq_zero_of_le hDr.le
    rw [hsub, mul_zero, pow_zero, mul_one]
    have hle : Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} ≤
        Nat.card (W →ₗ[ZMod 2] V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
  · push Not at hDr
    let SubR := {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}
    have : Finite SubR := Finite.of_injective (fun U : SubR => (U.1 : Set V))
      (fun U₁ U₂ h => Subtype.ext (SetLike.coe_injective h))
    have : Fintype SubR := Fintype.ofFinite SubR
    have : ∀ U : SubR, Finite (W →ₗ[ZMod 2] U.1) := fun _ => finite_linearMap
    have : ∀ U : SubR, Fintype (W →ₗ[ZMod 2] U.1) := fun _ => Fintype.ofFinite _
    -- Surjection from Σ U, (W →ₗ U) onto {φ | rank φ ≤ r}
    let f : (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) →
        {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} :=
      fun ⟨⟨U, hU⟩, ψ⟩ =>
        ⟨U.subtype.comp ψ, by
          calc Module.finrank (ZMod 2) (LinearMap.range (U.subtype.comp ψ))
              ≤ Module.finrank (ZMod 2) U := by
                apply Submodule.finrank_mono
                rintro _ ⟨w, rfl⟩
                exact (ψ w).2
            _ = r := hU⟩
    have hf : Function.Surjective f := by
      rintro ⟨φ, hφ⟩
      obtain ⟨U, hrange, hU⟩ := exists_submodule_ge_finrank_eq (LinearMap.range φ) hφ hr
      refine ⟨⟨⟨U, hU⟩, φ.codRestrict U (fun w => hrange ⟨w, rfl⟩)⟩, ?_⟩
      ext w
      rfl
    have hcard_le : Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} ≤
        Nat.card (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) :=
      Nat.card_le_card_of_surjective f hf
    have hsigma : Nat.card (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) = Nat.card SubR * 2 ^ (D * r) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
      have hterm : ∀ U : SubR, Fintype.card (W →ₗ[ZMod 2] U.1) = 2 ^ (D * r) := fun U => by
        rw [← Nat.card_eq_fintype_card, card_linearMap_zmod2, U.2]
      simp [hterm]
    have hSubR : Nat.card SubR ≤ 4 * 2 ^ (r * (N - r)) :=
      card_submodules_finrank_eq_le hr
    have hexp : r * (N - r) + D * r + (N - r) * (D - r) = D * N := by
      have hz : ((r * (N - r) + D * r + (N - r) * (D - r) : ℕ) : ℤ) = ((D * N : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_sub hDr]
        ring
      exact_mod_cast hz
    calc Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} *
            2 ^ ((N - r) * (D - r))
        ≤ (Nat.card SubR * 2 ^ (D * r)) * 2 ^ ((N - r) * (D - r)) := by
          rw [← hsigma]
          exact Nat.mul_le_mul_right _ hcard_le
      _ ≤ (4 * 2 ^ (r * (N - r)) * 2 ^ (D * r)) * 2 ^ ((N - r) * (D - r)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSubR)
      _ = 4 * 2 ^ (r * (N - r) + D * r + (N - r) * (D - r)) := by
          rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = 4 * 2 ^ (D * N) := by rw [hexp]
      _ = 4 * Nat.card (W →ₗ[ZMod 2] V) := by rw [card_linearMap_zmod2]

/-! ### Lemma A6: Pure-`ℕ` Bernoulli inequality -/

/-- For `M ≥ 2` and `N ≥ M * (E + 1)`, we have `2 ^ E * (M - 1) ^ N < M ^ N`. -/
theorem pow_two_mul_pow_pred_lt_pow {M E N : ℕ} (hM : 2 ≤ M) (hN : M * (E + 1) ≤ N) :
    2 ^ E * (M - 1) ^ N < M ^ N := by
  have hM1_pos : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) := by
    have : 0 < M - 1 := by omega
    exact_mod_cast this
  have hM_pos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hM_sub : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  set q : ℚ := (M : ℚ) / ((M - 1 : ℕ) : ℚ)
  have hinv_nonneg : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
  have hq_ge : 1 + 1 / (M : ℚ) ≤ q := by
    have h1 : 1 / (M : ℚ) ≤ 1 / ((M - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hM1_pos (by linarith [hM_sub])
    have hq_eq : q = 1 + 1 / ((M - 1 : ℕ) : ℚ) := by
      dsimp only [q]
      field_simp
      linarith [hM_sub]
    linarith
  have hq_ge_one : 1 ≤ q := by linarith
  have hpowM : (2 : ℚ) ≤ q ^ M := by
    have hbern : (1 : ℚ) + (M : ℚ) * (1 / (M : ℚ)) ≤ (1 + 1 / (M : ℚ)) ^ M :=
      one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ 1 / (M : ℚ)) M
    have hM_mul : (M : ℚ) * (1 / (M : ℚ)) = 1 := by field_simp
    have hpow_mono : (1 + 1 / (M : ℚ)) ^ M ≤ q ^ M :=
      pow_le_pow_left₀ (by linarith) hq_ge M
    linarith
  have hlt_q : (2 : ℚ) ^ E < q ^ N := by
    calc (2 : ℚ) ^ E
        < (2 : ℚ) ^ (E + 1) := by
          rw [pow_succ]
          have : (0 : ℚ) < (2 : ℚ) ^ E := by positivity
          linarith
      _ ≤ (q ^ M) ^ (E + 1) := pow_le_pow_left₀ (by norm_num) hpowM (E + 1)
      _ = q ^ (M * (E + 1)) := (pow_mul q M (E + 1)).symm
      _ ≤ q ^ N := pow_le_pow_right₀ hq_ge_one hN
  have hlt_rat : ((2 ^ E * (M - 1) ^ N : ℕ) : ℚ) < ((M ^ N : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) ^ N := pow_pos hM1_pos N
    have hmul : (2 : ℚ) ^ E * ((M - 1 : ℕ) : ℚ) ^ N < q ^ N * ((M - 1 : ℕ) : ℚ) ^ N :=
      mul_lt_mul_of_pos_right hlt_q hden_pos
    have hqN : q ^ N * ((M - 1 : ℕ) : ℚ) ^ N = (M : ℚ) ^ N := by
      dsimp only [q]
      rw [div_pow, div_mul_cancel₀ _ hden_pos.ne']
    rw [hqN] at hmul
    simpa [Nat.cast_mul, Nat.cast_pow] using hmul
  exact_mod_cast hlt_rat

/-! ### Upstream module `Erdos624/EvenSubspace.lean` -/

/-!
# Galois Field Ground Set, Even-Cardinality Subspace, and Order Decomposition

For each scale parameter `k ≥ 1`:
* `GF k := GaloisField 2 (4 * k)` is the finite field $\mathbb{F}_{2^{4k}}$ of dimension $4k$
  over $\mathbb{F}_2$.
* `Ground k := GF k × GF k` is the ground set of size $2^{8k}$ and $\mathbb{F}_2$-dimension $8k$,
  equipped with a canonical linear order transferred from `Fin (2^(8*k))`.
* For any finite subset `T`, `evenSubspace T` is the kernel of the coordinate-sum map
  `T → ZMod 2` (of dimension `#T - 1` when `T.Nonempty`), whose elements correspond to
  even-cardinality subsets of `T` via `evenSupp`.
* `evalMap_surjective` (Lemma B1): evaluating linear combinations on `evenSubspace T` gives a
  surjective `ZMod 2`-linear map `(α → M) →ₗ[ZMod 2] (evenSubspace T →ₗ[ZMod 2] M)`.
* Order decomposition of any `A₀ : Finset (Ground k)` of size `baseSize k = 8 * k + 26` into:
  - `prefixSet` (`8` smallest elements),
  - `separator` (`9`-th smallest element),
  - `tailSet` (`8 * k + 17` largest elements),
  with clean recovery of odd subsets `{z} ∪ B` and even subsets `{z, sep} ∪ B`.
-/

section

open _root_.Finset

/-! ### Global Parameters -/

/-- Number of prefix elements `R = 8`. -/
def RParam : ℕ := 8

/-- Tail size `L = 8 * k + 17`. -/
def tailSize (k : ℕ) : ℕ := 8 * k + 17

/-- Base set size `m₀ = 8 * k + 26 = 8 + 1 + (8 * k + 17)`. -/
def baseSize (k : ℕ) : ℕ := 8 * k + 26

/-- Bad-slope threshold `t = 9 * k`. -/
def badThresh (k : ℕ) : ℕ := 9 * k

/-- Missing-color upper bound `M = 81 * k ^ 2`. -/
def repairBound (k : ℕ) : ℕ := 81 * k ^ 2

/-- Repair slack `r = 5`. -/
def repairSlack : ℕ := 5

/-- Target subset size `m = 8 * k + 31 = m₀ + 5`. -/
def targetSize (k : ℕ) : ℕ := 8 * k + 31

/-! ### Galois Field and Ground Set -/

/-- The finite field $\mathbb{F}_{2^{4k}}$. -/
abbrev GF (k : ℕ) : Type := GaloisField 2 (4 * k)

/-- The ground set $X = \mathbb{F}_{2^{4k}} \times \mathbb{F}_{2^{4k}}$ of size $2^{8k}$. -/
abbrev Ground (k : ℕ) : Type := GF k × GF k

/-- Canonical `Fintype` instance on `GF k`. -/
noncomputable instance instFintypeGF (k : ℕ) : Fintype (GF k) :=
  Fintype.ofFinite (GF k)

/-- Canonical `DecidableEq` instance on `GF k`. -/
noncomputable instance instDecidableEqGF (k : ℕ) : DecidableEq (GF k) :=
  Function.Injective.decidableEq (Fintype.equivFin (GF k)).injective

/-- Canonical `LinearOrder` on `Ground k`, with `DecidableEq` matching `Prod`'s instance. -/
noncomputable instance instLinearOrderGround (k : ℕ) : LinearOrder (Ground k) :=
  let lo := LinearOrder.lift' (Fintype.equivFin (Ground k)) (Fintype.equivFin (Ground k)).injective
  { lo with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b => by
      convert lo.compare_eq_compareOfLessAndEq a b }

theorem finrank_gf {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (GF k) = 4 * k :=
  GaloisField.finrank 2 (by omega)

theorem card_gf {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (GF k) = 2 ^ (4 * k) := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (4 * k) (by omega)]

theorem finrank_ground {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (Ground k) = 8 * k := by
  rw [Module.finrank_prod, finrank_gf hk]
  omega

theorem card_ground {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Ground k) = 2 ^ (8 * k) := by
  rw [Fintype.card_prod, card_gf hk, ← pow_add]
  congr 1
  omega

/-- Bijection between `Ground k` and `Fin (2 ^ (8 * k))` for `k ≥ 1`. -/
noncomputable def groundEquiv {k : ℕ} (hk : 1 ≤ k) : Ground k ≃ Fin (2 ^ (8 * k)) :=
  Fintype.equivFinOfCardEq (card_ground hk)

/-! ### Even-Cardinality Subspace `evenSubspace T` -/

section EvenSubspace

variable {α : Type*}

/-- Coordinate-sum functional `c ↦ ∑ x : T, c x` over `ZMod 2`. -/
def paritySum (T : Finset α) : (T → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun c := ∑ x : T, c x
  map_add' c₁ c₂ := Finset.sum_add_distrib
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

/-- The subspace of `T → ZMod 2` consisting of vectors of even Hamming weight. -/
def evenSubspace (T : Finset α) : Submodule (ZMod 2) (T → ZMod 2) :=
  LinearMap.ker (paritySum T)

theorem mem_evenSubspace_iff {T : Finset α} {c : T → ZMod 2} :
    c ∈ evenSubspace T ↔ ∑ x : T, c x = 0 :=
  Iff.rfl

theorem paritySum_surjective [DecidableEq α] {T : Finset α} (hT : T.Nonempty) :
    Function.Surjective (paritySum T) := by
  obtain ⟨t₀, ht₀⟩ := hT
  intro y
  refine ⟨Pi.single ⟨t₀, ht₀⟩ y, ?_⟩
  simp [paritySum]

/-- Dimension of `evenSubspace T` is `#T - 1` whenever `T` is nonempty. -/
theorem finrank_evenSubspace [DecidableEq α] {T : Finset α} (hT : T.Nonempty) :
    Module.finrank (ZMod 2) (evenSubspace T) = #T - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (paritySum T)
  have hrange : LinearMap.range (paritySum T) = ⊤ :=
    LinearMap.range_eq_top.mpr (paritySum_surjective hT)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h1
  change 1 + Module.finrank (ZMod 2) (evenSubspace T) = #T at h1
  omega

/-- The support of a vector `v ∈ evenSubspace T` as a `Finset α` subset of `T`. -/
def evenSupp (T : Finset α) (v : evenSubspace T) : Finset α :=
  (Finset.univ.filter (fun x : T => v.1 x = 1)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem evenSupp_subset {T : Finset α} (v : evenSubspace T) :
    evenSupp T v ⊆ T := by
  intro x hx
  simp only [evenSupp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hx
  obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
  exact hy

/-- Every `v ∈ evenSubspace T` has even support size. -/
theorem even_card_evenSupp {T : Finset α} (v : evenSubspace T) :
    Even #(evenSupp T v) := by
  have hsum : ∑ x : T, v.1 x = (#(evenSupp T v) : ZMod 2) := by
    have hcard : #(evenSupp T v) = #(Finset.univ.filter (fun x : T => v.1 x = 1)) :=
      Finset.card_map _
    rw [hcard, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : T => v.1 x = 1)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), v.1 x =
        (#(Finset.univ.filter (fun x : T => v.1 x = 1)) : ZMod 2) := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)]
      simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : T => ¬ v.1 x = 1), v.1 x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hne : v.1 x ≠ 1 := (Finset.mem_filter.mp hx).2
      generalize hc : v.1 x = c at hne ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hne
    rw [h1, h2, add_zero]
  have hzero : (#(evenSupp T v) : ZMod 2) = 0 := by
    rw [← hsum]
    exact v.2
  have hdvd : 2 ∣ #(evenSupp T v) := (ZMod.natCast_eq_zero_iff _ 2).mp hzero
  exact even_iff_two_dvd.mpr hdvd

/-- Linear combination of `f` against `v ∈ evenSubspace T` equals the subset sum over `evenSupp T v`. -/
theorem sum_evenSupp {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {T : Finset α} (f : α → M) (v : evenSubspace T) :
    ∑ x ∈ evenSupp T v, f x = ∑ x : T, v.1 x • f x.1 := by
  unfold evenSupp
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : T => v.1 x = 1)]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), v.1 x • f x.1 =
      ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), f x.1 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2, one_smul]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : T => ¬ v.1 x = 1), v.1 x • f x.1 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hne : v.1 x ≠ 1 := (Finset.mem_filter.mp hx).2
    have hv0 : v.1 x = 0 := by
      generalize h : v.1 x = c at hne ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hne
    rw [hv0, zero_smul]
  rw [h1, h2, add_zero]

/-! ### Lemma B1: Surjectivity of `evalMap` -/

/-- The `ZMod 2`-linear map sending a valuation `f : α → M` to the linear map
`v ↦ ∑ x : T, v.1 x • f x.1` on `evenSubspace T`. -/
def evalMap (T : Finset α) (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] :
    (α → M) →ₗ[ZMod 2] (evenSubspace T →ₗ[ZMod 2] M) where
  toFun f :=
    { toFun := fun v => ∑ x : T, v.1 x • f x.1
      map_add' := fun v w => by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply,
          ← Finset.smul_sum] }
  map_add' f₁ f₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r f := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_comm _ r, ← Finset.smul_sum]

theorem evalMap_apply_eq_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (T : Finset α) (f : α → M) (v : evenSubspace T) :
    evalMap T M f v = ∑ x ∈ evenSupp T v, f x :=
  (sum_evenSupp f v).symm

/-- Lemma B1: `evalMap T M` is surjective onto `evenSubspace T →ₗ[ZMod 2] M`. -/
theorem evalMap_surjective [DecidableEq α] (T : Finset α) (M : Type*)
    [AddCommGroup M] [Module (ZMod 2) M] :
    Function.Surjective (evalMap T M) := by
  intro φ
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · refine ⟨0, ?_⟩
    ext v
    have hv : v = 0 := by
      ext ⟨x, hx⟩
      exact absurd hx (Finset.notMem_empty x)
    subst hv
    simp
  · let t₀' : T := ⟨t₀, ht₀⟩
    let basisVec : T → evenSubspace T := fun t =>
      ⟨Pi.single t 1 + Pi.single t₀' 1, by
        rw [mem_evenSubspace_iff]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
        simp only [Finset.mem_univ, ↓reduceIte]
        decide⟩
    let f : α → M := fun x =>
      if hx : x ∈ T then φ (basisVec ⟨x, hx⟩) else 0
    refine ⟨f, ?_⟩
    ext v
    have hv_decomp : v = ∑ t : T, v.1 t • basisVec t := by
      ext x
      have hval : (↑(∑ t : T, v.1 t • basisVec t) : T → ZMod 2) x =
          ∑ t : T, v.1 t • (basisVec t).1 x := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [SetLike.val_smul, Pi.smul_apply]
      rw [hval]
      simp only [basisVec, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      have h1 : ∑ t : T, v.1 t • Pi.single (M := fun _ : T => ZMod 2) t (1 : ZMod 2) x = v.1 x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hbx
          simp [Pi.single_eq_of_ne (Ne.symm hbx)]
        · intro hx'
          exact absurd (Finset.mem_univ x) hx'
      have h2 : ∑ t : T, v.1 t • Pi.single (M := fun _ : T => ZMod 2) t₀' (1 : ZMod 2) x = 0 := by
        rw [← Finset.sum_smul]
        have hv0 : ∑ t : T, v.1 t = 0 := v.2
        rw [hv0, zero_smul]
      rw [h1, h2, add_zero]
    conv_rhs => rw [hv_decomp]
    rw [map_sum]
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, f]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [t.2]

end EvenSubspace

/-! ### Order Decomposition of `A₀` of size `baseSize k = 8 * k + 26` -/

section OrderDecomposition

variable {k : ℕ}

/-- The `8` smallest elements of `A₀` (`#A₀ = 8 * k + 26`). -/
noncomputable def prefixSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Finset (Ground k) :=
  Finset.univ.image (fun i : Fin RParam =>
    A₀.orderEmbOfFin hA₀ ⟨i.1, by simp [RParam, baseSize]; omega⟩)

/-- The `9`-th smallest element (index `8`) of `A₀`, separating `prefixSet` and `tailSet`. -/
noncomputable def separator (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) : Ground k :=
  A₀.orderEmbOfFin hA₀ ⟨RParam, by unfold RParam baseSize; omega⟩

/-- The `8 * k + 17` largest elements of `A₀`. -/
noncomputable def tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Finset (Ground k) :=
  Finset.univ.image (fun i : Fin (tailSize k) =>
    A₀.orderEmbOfFin hA₀ ⟨RParam + 1 + i.1, by simp [RParam, tailSize, baseSize]; omega⟩)

theorem card_prefixSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    #(prefixSet A₀ hA₀) = RParam := by
  unfold prefixSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := (A₀.orderEmbOfFin hA₀).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)

theorem card_tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    #(tailSet A₀ hA₀) = tailSize k := by
  unfold tailSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := (A₀.orderEmbOfFin hA₀).injective hij
    have hval : RParam + 1 + i.1 = RParam + 1 + j.1 := by simpa using congrArg Fin.val this
    exact Fin.ext (by omega)

theorem tailSet_nonempty (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    (tailSet A₀ hA₀).Nonempty := by
  rw [← Finset.card_pos, card_tailSet]
  simp [tailSize]

theorem finrank_evenSubspace_tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Module.finrank (ZMod 2) (evenSubspace (tailSet A₀ hA₀)) = 8 * k + 16 := by
  rw [finrank_evenSubspace (tailSet_nonempty A₀ hA₀), card_tailSet]
  simp [tailSize]

theorem prefixSet_subset (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    prefixSet A₀ hA₀ ⊆ A₀ := by
  intro x hx
  simp only [prefixSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem separator_mem (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    separator A₀ hA₀ ∈ A₀ :=
  Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem tailSet_subset (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    tailSet A₀ hA₀ ⊆ A₀ := by
  intro x hx
  simp only [tailSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem prefix_lt_separator (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀) :
    z < separator A₀ hA₀ := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨i, rfl⟩ := hz
  unfold separator
  exact (A₀.orderEmbOfFin hA₀).strictMono (Fin.mk_lt_mk.mpr i.2)

theorem separator_lt_tail (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {b : Ground k} (hb : b ∈ tailSet A₀ hA₀) :
    separator A₀ hA₀ < b := by
  simp only [tailSet, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨i, rfl⟩ := hb
  unfold separator
  exact (A₀.orderEmbOfFin hA₀).strictMono (Fin.mk_lt_mk.mpr (by omega))

theorem prefix_lt_tail (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z b : Ground k} (hz : z ∈ prefixSet A₀ hA₀) (hb : b ∈ tailSet A₀ hA₀) :
    z < b :=
  lt_trans (prefix_lt_separator A₀ hA₀ hz) (separator_lt_tail A₀ hA₀ hb)

/-- Recovery of `z` and `B` from `S = insert z B` when `z ∈ prefixSet` and `B ⊆ tailSet`. -/
theorem oddSubset_props (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀)
    {B : Finset (Ground k)} (hB : B ⊆ tailSet A₀ hA₀) (hBeven : Even #B) :
    let S := insert z B
    S ⊆ A₀ ∧ #S < baseSize k ∧ Odd #S ∧
      ∃ (hS : S.Nonempty), S.min' hS = z ∧ S.erase z = B := by
  intro S
  have hzB : z ∉ B := fun hzB => lt_irrefl z (prefix_lt_tail A₀ hA₀ hz (hB hzB))
  have hcard : #S = #B + 1 := Finset.card_insert_of_notMem hzB
  have hBle : #B ≤ tailSize k := by
    calc #B ≤ #(tailSet A₀ hA₀) := Finset.card_le_card hB
      _ = tailSize k := card_tailSet A₀ hA₀
  have hSsub : S ⊆ A₀ := Finset.insert_subset (prefixSet_subset A₀ hA₀ hz)
    (hB.trans (tailSet_subset A₀ hA₀))
  have hSlt : #S < baseSize k := by
    simp only [tailSize, baseSize] at hBle ⊢
    omega
  have hSodd : Odd #S := by
    rw [hcard]
    exact hBeven.add_one
  have hSne : S.Nonempty := Finset.insert_nonempty z B
  have hmin : S.min' hSne = z := by
    apply le_antisymm
    · exact Finset.min'_le S z (Finset.mem_insert_self z B)
    · rw [Finset.le_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact le_rfl
      · exact (prefix_lt_tail A₀ hA₀ hz (hB hxB)).le
  have herase : S.erase z = B := Finset.erase_insert hzB
  exact ⟨hSsub, hSlt, hSodd, hSne, hmin, herase⟩

/-- Recovery of `z`, `separator`, and `B` from `S = insert z (insert (separator A₀ hA₀) B)`. -/
theorem evenSubset_props (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀)
    {B : Finset (Ground k)} (hB : B ⊆ tailSet A₀ hA₀) (hBeven : Even #B) :
    let sep := separator A₀ hA₀
    let S := insert z (insert sep B)
    S ⊆ A₀ ∧ #S < baseSize k ∧ ¬ Odd #S ∧ 2 ≤ #S ∧
      ∃ (hS : S.Nonempty), S.min' hS = z ∧
        ∃ (hS' : (S.erase z).Nonempty), (S.erase z).min' hS' = sep ∧
          (S.erase z).erase sep = B := by
  intro sep S
  have hsepB : sep ∉ B := fun h => lt_irrefl sep (separator_lt_tail A₀ hA₀ (hB h))
  have hzsep : z ≠ sep := (prefix_lt_separator A₀ hA₀ hz).ne
  have hzB : z ∉ B := fun h => lt_irrefl z (prefix_lt_tail A₀ hA₀ hz (hB h))
  have hz_ins : z ∉ insert sep B := by
    simp [hzsep, hzB]
  have hcard : #S = #B + 2 := by
    rw [Finset.card_insert_of_notMem hz_ins, Finset.card_insert_of_notMem hsepB]
  have hBle : #B ≤ tailSize k := by
    calc #B ≤ #(tailSet A₀ hA₀) := Finset.card_le_card hB
      _ = tailSize k := card_tailSet A₀ hA₀
  have hSsub : S ⊆ A₀ :=
    Finset.insert_subset (prefixSet_subset A₀ hA₀ hz)
      (Finset.insert_subset (separator_mem A₀ hA₀) (hB.trans (tailSet_subset A₀ hA₀)))
  have hSlt : #S < baseSize k := by
    simp only [tailSize, baseSize] at hBle ⊢
    omega
  have hSeven : Even #S := by
    rw [hcard]
    obtain ⟨c, hc⟩ := hBeven
    exact ⟨c + 1, by omega⟩
  have hSnotOdd : ¬ Odd #S := Nat.not_odd_iff_even.mpr hSeven
  have hSge2 : 2 ≤ #S := by omega
  have hSne : S.Nonempty := Finset.insert_nonempty z _
  have hmin1 : S.min' hSne = z := by
    apply le_antisymm
    · exact Finset.min'_le S z (Finset.mem_insert_self z _)
    · rw [Finset.le_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hxB
        · exact (prefix_lt_separator A₀ hA₀ hz).le
        · exact (prefix_lt_tail A₀ hA₀ hz (hB hxB)).le
  have herase1 : S.erase z = insert sep B := Finset.erase_insert hz_ins
  have hS'ne : (S.erase z).Nonempty := by
    rw [herase1]
    exact Finset.insert_nonempty sep B
  have hmin2 : (S.erase z).min' hS'ne = sep := by
    apply le_antisymm
    · exact Finset.min'_le _ sep (by rw [herase1]; exact Finset.mem_insert_self sep B)
    · rw [Finset.le_min'_iff]
      intro x hx
      rw [herase1] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact le_rfl
      · exact (separator_lt_tail A₀ hA₀ (hB hxB)).le
  have herase2 : (S.erase z).erase sep = B := by
    rw [herase1, Finset.erase_insert hsepB]
  exact ⟨hSsub, hSlt, hSnotOdd, hSge2, hSne, hmin1, hS'ne, hmin2, herase2⟩

end OrderDecomposition

end

/-! ### Upstream module `Erdos624/RatioCovering.lean` -/

/-!
# Ratio Covering and Two-Stage Linear-Algebraic Hitting Lemmas

This module defines the ratio coloring map `ratioColor` and proves the deterministic
linear-algebraic covering lemmas:

* `slopeDiff c` and `lineSubmodule c`: the `4*k`-dimensional `ZMod 2`-subspace
  `{(c * y, y) | y : GF k}` of `Ground k = GF k × GF k`.
* `KSub Φ₁ c₁` and `KZero Φ₁`: the preimage of `lineSubmodule c₁` and the kernel of `Φ₁`.
* `ratio_dim_bounds` (Lemma C1): when `finrank (range Φ₁) ≥ 5 * k + 1` on an
  `(8 * k + 16)`-dimensional space `W`, for every `c₁ : GF k`:
  `t₁ ≥ 4 * k + 16`, `k + 1 ≤ t₁ - t₀ ≤ 4 * k`, and `t₀ - (4 * k - (t₁ - t₀)) = t₁ - 4 * k ≥ 16`.
* `EventA` and `EventB`: the two low-rank bad events on `Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k`.
* `exists_hit_of_not_eventA_not_eventB` / `exists_evenSupp_ratioColor_eq` (Lemma C2):
  whenever neither `EventA` nor `EventB` holds for `(Φ₁, c₁, Φ₂)`, every `c₂ : GF k` is hit
  by `ratioColor ω₁ ω₂ z B` for some even-sized `B ⊆ T`.
-/

section

open _root_.Finset

/-! ### Slope Functional and Line Submodule -/

section Lines

variable {k : ℕ}

/-- The `ZMod 2`-linear functional `(x, y) ↦ x - c * y` whose kernel is the line `x = c * y`. -/
noncomputable def slopeDiff (c : GF k) : Ground k →ₗ[ZMod 2] GF k where
  toFun p := p.1 - c * p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, mul_smul_comm]

theorem slopeDiff_surjective (c : GF k) : Function.Surjective (slopeDiff c) := fun x =>
  ⟨(x, 0), by simp [slopeDiff]⟩

/-- The `ZMod 2`-subspace `{(c * y, y) | y : GF k} ≤ Ground k`. -/
noncomputable def lineSubmodule (c : GF k) : Submodule (ZMod 2) (Ground k) :=
  LinearMap.ker (slopeDiff c)

theorem mem_lineSubmodule_iff (c : GF k) (p : Ground k) :
    p ∈ lineSubmodule c ↔ p.1 = c * p.2 := by
  simp [lineSubmodule, slopeDiff, sub_eq_zero]

theorem finrank_lineSubmodule (hk : 1 ≤ k) (c : GF k) :
    Module.finrank (ZMod 2) (lineSubmodule c) = 4 * k := by
  have h := LinearMap.finrank_range_add_finrank_ker (slopeDiff c)
  have hrange : LinearMap.range (slopeDiff c) = ⊤ :=
    LinearMap.range_eq_top.mpr (slopeDiff_surjective c)
  rw [hrange, finrank_top, finrank_gf hk, finrank_ground hk] at h
  change 4 * k + Module.finrank (ZMod 2) (lineSubmodule c) = 8 * k at h
  omega

end Lines

/-! ### Ratio Coloring Function -/

section RatioColor

variable {k : ℕ}

/-- Subset sum under the first-stage hash `ω₁ z`. -/
noncomputable def Hsum (ω₁ : Ground k → Ground k → Ground k) (z : Ground k) (B : Finset (Ground k)) :
    Ground k :=
  ∑ x ∈ B, ω₁ z x

/-- Subset sum under the second-stage hash `ω₂ c₁`. -/
noncomputable def Msum (ω₂ : GF k → Ground k → Ground k) (c₁ : GF k) (B : Finset (Ground k)) :
    Ground k :=
  ∑ x ∈ B, ω₂ c₁ x

/-- Two-stage ratio coloring `g_z(B) = (c₁, c₂)` where `c₁ = H₁(z, B) / H₂(z, B)` and
`c₂ = M₁(c₁, B) / M₂(c₁, B)`. -/
noncomputable def ratioColor
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (B : Finset (Ground k)) : Ground k :=
  let h := Hsum ω₁ z B
  let c₁ := h.1 / h.2
  let m := Msum ω₂ c₁ B
  (c₁, m.1 / m.2)

theorem ratioColor_eq_of_ratios
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (B : Finset (Ground k)) (c₁ c₂ : GF k)
    (hh : (Hsum ω₁ z B).1 = c₁ * (Hsum ω₁ z B).2) (hh2 : (Hsum ω₁ z B).2 ≠ 0)
    (hm : (Msum ω₂ c₁ B).1 = c₂ * (Msum ω₂ c₁ B).2) (hm2 : (Msum ω₂ c₁ B).2 ≠ 0) :
    ratioColor ω₁ ω₂ z B = (c₁, c₂) := by
  unfold ratioColor
  have hc₁ : (Hsum ω₁ z B).1 / (Hsum ω₁ z B).2 = c₁ := by
    rw [hh, mul_div_cancel_right₀ c₁ hh2]
  have hc₂ : (Msum ω₂ c₁ B).1 / (Msum ω₂ c₁ B).2 = c₂ := by
    rw [hm, mul_div_cancel_right₀ c₂ hm2]
  simp only [hc₁, hc₂]

end RatioColor

/-! ### Subspaces `KSub`, `KZero` and Lemma C1 -/

section CoveringLemmas

variable {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Preimage `K(c₁) = {v ∈ W | Φ₁ v ∈ lineSubmodule c₁}`. -/
noncomputable def KSub (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) : Submodule (ZMod 2) W :=
  LinearMap.ker ((slopeDiff c₁).comp Φ₁)

/-- Kernel `K₀ = ker Φ₁`. -/
noncomputable def KZero (Φ₁ : W →ₗ[ZMod 2] Ground k) : Submodule (ZMod 2) W :=
  LinearMap.ker Φ₁

theorem mem_KSub_iff (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) (v : W) :
    v ∈ KSub Φ₁ c₁ ↔ (Φ₁ v).1 = c₁ * (Φ₁ v).2 := by
  simp [KSub, slopeDiff, sub_eq_zero]

theorem KZero_le_KSub (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    KZero Φ₁ ≤ KSub Φ₁ c₁ := by
  intro v hv
  rw [KZero, LinearMap.mem_ker] at hv
  rw [KSub, LinearMap.mem_ker, LinearMap.comp_apply, hv, map_zero]

/-- `K₀` viewed as a submodule of `KSub Φ₁ c₁`. -/
noncomputable def KZeroInK (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    Submodule (ZMod 2) (KSub Φ₁ c₁) :=
  (KZero Φ₁).comap (KSub Φ₁ c₁).subtype

/-- `KZeroInK Φ₁ c₁` is linearly equivalent to `KZero Φ₁`. -/
noncomputable def KZeroInKEquiv (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    KZeroInK Φ₁ c₁ ≃ₗ[ZMod 2] KZero Φ₁ where
  toFun u := ⟨u.1.1, u.2⟩
  invFun u := ⟨⟨u.1, KZero_le_KSub Φ₁ c₁ u.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_KZeroInK (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) = Module.finrank (ZMod 2) (KZero Φ₁) :=
  (KZeroInKEquiv Φ₁ c₁).finrank_eq

/-- Lemma C1: Dimension bounds for `KSub Φ₁ c₁` and `KZero Φ₁` when `rank Φ₁ ≥ 5 * k + 1`
on an `(8 * k + 16)`-dimensional space `W`. -/
theorem ratio_dim_bounds [Finite W] (hk : 1 ≤ k) (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) :
    let t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
    let t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
    4 * k + 16 ≤ t₁ ∧
      t₀ ≤ t₁ ∧
      k + 1 ≤ t₁ - t₀ ∧
      t₁ - t₀ ≤ 4 * k ∧
      t₀ - (4 * k - (t₁ - t₀)) = t₁ - 4 * k ∧
      16 ≤ t₁ - 4 * k := by
  intro t₁ t₀
  -- 1. t₁ ≥ 4 * k + 16 via rank-nullity on (slopeDiff c₁) ∘ Φ₁ : W →ₗ GF k
  have ht₁ : 4 * k + 16 ≤ t₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((slopeDiff c₁).comp Φ₁)
    have hle : Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁)) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁))
          ≤ Module.finrank (ZMod 2) (GF k) := Submodule.finrank_le _
        _ = 4 * k := finrank_gf hk
    change Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁)) + t₁ =
      Module.finrank (ZMod 2) W at h1
    omega
  -- 2. t₀ ≤ t₁ since K₀ ≤ K(c₁)
  have ht₀_le : t₀ ≤ t₁ := Submodule.finrank_mono (KZero_le_KSub Φ₁ c₁)
  -- 3. t₀ ≤ 3 * k + 15 via rank-nullity on Φ₁
  have ht₀_upper : t₀ ≤ 3 * k + 15 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ₁
    change Module.finrank (ZMod 2) (LinearMap.range Φ₁) + t₀ = Module.finrank (ZMod 2) W at h1
    omega
  -- 4. t₁ - t₀ ≤ 4 * k via rank-nullity on Φ₁|_{K(c₁)} whose range lies in lineSubmodule c₁
  have hr₁_le : t₁ - t₀ ≤ 4 * k := by
    let φ := Φ₁.domRestrict (KSub Φ₁ c₁)
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hker : LinearMap.ker φ = KZeroInK Φ₁ c₁ := by
      ext u
      simp [φ, KZeroInK, KZero]
    have hrange_le : LinearMap.range φ ≤ lineSubmodule c₁ := by
      rintro _ ⟨u, rfl⟩
      rw [mem_lineSubmodule_iff]
      exact (mem_KSub_iff Φ₁ c₁ u.1).mp u.2
    have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (lineSubmodule c₁) := Submodule.finrank_mono hrange_le
        _ = 4 * k := finrank_lineSubmodule hk c₁
    rw [hker, finrank_KZeroInK] at h1
    change Module.finrank (ZMod 2) (LinearMap.range φ) + t₀ = t₁ at h1
    omega
  refine ⟨ht₁, ht₀_le, by omega, hr₁_le, by omega, by omega⟩

/-! ### Event A, Event B, and Lemma C2 -/

/-- The composed second-stage slope map `Ψ_{c₂} = (slopeDiff c₂) ∘ Φ₂ : K(c₁) →ₗ GF k`. -/
noncomputable def psiMap {Φ₁ : W →ₗ[ZMod 2] Ground k} {c₁ : GF k}
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) (c₂ : GF k) :
    KSub Φ₁ c₁ →ₗ[ZMod 2] GF k :=
  (slopeDiff c₂).comp Φ₂

/-- Bad Event A: `rank(Φ₂) ≤ 4 * k`. -/
def EventA {Φ₁ : W →ₗ[ZMod 2] Ground k} {c₁ : GF k}
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) : Prop :=
  Module.finrank (ZMod 2) (LinearMap.range Φ₂) ≤ 4 * k

/-- Bad Event B: there exists `c₂ : GF k` with `rank(Ψ_{c₂}|_{K₀}) ≤ 4 * k - r₁`. -/
def EventB (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k)
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) : Prop :=
  ∃ c₂ : GF k,
    Module.finrank (ZMod 2) (LinearMap.range ((psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁))) ≤
      4 * k - (Module.finrank (ZMod 2) (KSub Φ₁ c₁) - Module.finrank (ZMod 2) (KZero Φ₁))

/-- Lemma C2 (linear-algebraic form): if neither `EventA` nor `EventB` holds for `(Φ₁, c₁, Φ₂)`,
then for every `c₂ : GF k`, there exists `v ∈ KSub Φ₁ c₁` hitting both ratios `(c₁, c₂)` with
nonzero denominators. -/
theorem exists_hit_of_not_eventA_not_eventB [Finite W] (hk : 1 ≤ k)
    (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k)
    (hA : ¬ EventA Φ₂) (hB : ¬ EventB Φ₁ c₁ Φ₂) (c₂ : GF k) :
    ∃ v : KSub Φ₁ c₁,
      (Φ₁ v.1).1 = c₁ * (Φ₁ v.1).2 ∧ (Φ₁ v.1).2 ≠ 0 ∧
      (Φ₂ v).1 = c₂ * (Φ₂ v).2 ∧ (Φ₂ v).2 ≠ 0 := by
  have hdims := ratio_dim_bounds hk hW Φ₁ hrank c₁
  set t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
  set t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
  rcases hdims with ⟨ht₁, ht₀_le, _, hr₁_le, _, _⟩
  let S : Submodule (ZMod 2) (KSub Φ₁ c₁) := LinearMap.ker (psiMap Φ₂ c₂)
  let U₁ : Submodule (ZMod 2) (KSub Φ₁ c₁) := S ⊓ KZeroInK Φ₁ c₁
  let U₂ : Submodule (ZMod 2) (KSub Φ₁ c₁) := S ⊓ LinearMap.ker Φ₂
  -- Lower bound on dim S: finrank S ≥ t₁ - 4 * k
  have hS_dim : t₁ - 4 * k ≤ Module.finrank (ZMod 2) S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (psiMap Φ₂ c₂)
    have hle : Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂)) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂))
          ≤ Module.finrank (ZMod 2) (GF k) := Submodule.finrank_le _
        _ = 4 * k := finrank_gf hk
    change Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂)) +
      Module.finrank (ZMod 2) S = t₁ at h1
    omega
  -- Strict inequality U₁ < S from ¬ EventB
  have hU₁_lt : U₁ < S := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have hdim_eq : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) S :=
      congrArg (fun M : Submodule (ZMod 2) (KSub Φ₁ c₁) => Module.finrank (ZMod 2) M) heq
    -- U₁ is linearly equivalent to ker (psiMap Φ₂ c₂ |_{KZeroInK})
    let ψ₀ := (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)
    let e : LinearMap.ker ψ₀ ≃ₗ[ZMod 2] U₁ :=
      { toFun := fun u => ⟨u.1.1, ⟨u.2, u.1.2⟩⟩
        invFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ₀) = Module.finrank (ZMod 2) U₁ :=
      e.finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ₀
    rw [finrank_KZeroInK, hker_dim] at h1
    have hnotB : ¬ Module.finrank (ZMod 2) (LinearMap.range ψ₀) ≤ 4 * k - (t₁ - t₀) :=
      fun hle => hB ⟨c₂, hle⟩
    omega
  -- Strict inequality U₂ < S from ¬ EventA
  have hU₂_lt : U₂ < S := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have hdim_eq : Module.finrank (ZMod 2) U₂ = Module.finrank (ZMod 2) S :=
      congrArg (fun M : Submodule (ZMod 2) (KSub Φ₁ c₁) => Module.finrank (ZMod 2) M) heq
    have hU₂_le : Module.finrank (ZMod 2) U₂ ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ₂) :=
      Submodule.finrank_mono inf_le_right
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ₂
    have hnotA : ¬ Module.finrank (ZMod 2) (LinearMap.range Φ₂) ≤ 4 * k := hA
    change Module.finrank (ZMod 2) (LinearMap.range Φ₂) +
      Module.finrank (ZMod 2) (LinearMap.ker Φ₂) = t₁ at h1
    omega
  -- Apply Lemma A1 to find v ∈ S \ (U₁ ∪ U₂)
  obtain ⟨v, hvS, hvU₁, hvU₂⟩ := exists_not_mem_of_lt_of_lt hU₁_lt hU₂_lt
  have h1 : (Φ₁ v.1).1 = c₁ * (Φ₁ v.1).2 := (mem_KSub_iff Φ₁ c₁ v.1).mp v.2
  have h2 : (Φ₁ v.1).2 ≠ 0 := by
    intro hzero
    have h1zero : (Φ₁ v.1).1 = 0 := by rw [h1, hzero, mul_zero]
    have hΦ₁zero : Φ₁ v.1 = 0 := Prod.ext h1zero hzero
    exact hvU₁ ⟨hvS, hΦ₁zero⟩
  have h3 : (Φ₂ v).1 = c₂ * (Φ₂ v).2 := by
    have hmem : psiMap Φ₂ c₂ v = 0 := hvS
    simpa [psiMap, slopeDiff, sub_eq_zero] using hmem
  have h4 : (Φ₂ v).2 ≠ 0 := by
    intro hzero
    have h3zero : (Φ₂ v).1 = 0 := by rw [h3, hzero, mul_zero]
    have hΦ₂zero : Φ₂ v = 0 := Prod.ext h3zero hzero
    exact hvU₂ ⟨hvS, hΦ₂zero⟩
  exact ⟨v, h1, h2, h3, h4⟩

end CoveringLemmas

/-! ### Specialization to `evenSubspace T` and `ratioColor` -/

/-- Lemma C2 (subset-coloring form): on a tail set `T` of size `8 * k + 17`, if `Φ₁` has rank
`≥ 5 * k + 1` and `(Φ₁, c₁, Φ₂)` avoids both `EventA` and `EventB`, then every `(c₁, c₂)` is
realized as `ratioColor ω₁ ω₂ z B` for some even-sized `B ⊆ T`. -/
theorem exists_evenSupp_ratioColor_eq {k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Ground k)) (hT : #T = tailSize k)
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (c₁ : GF k)
    (hrank : 5 * k + 1 ≤
      Module.finrank (ZMod 2) (LinearMap.range (evalMap T (Ground k) (ω₁ z))))
    (hA : ¬ EventA ((evalMap T (Ground k) (ω₂ c₁)).domRestrict
      (KSub (evalMap T (Ground k) (ω₁ z)) c₁)))
    (hB : ¬ EventB (evalMap T (Ground k) (ω₁ z)) c₁
      ((evalMap T (Ground k) (ω₂ c₁)).domRestrict
        (KSub (evalMap T (Ground k) (ω₁ z)) c₁)))
    (c₂ : GF k) :
    ∃ B : Finset (Ground k), B ⊆ T ∧ Even #B ∧ ratioColor ω₁ ω₂ z B = (c₁, c₂) := by
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hT]
    simp [tailSize]
  have hW : Module.finrank (ZMod 2) (evenSubspace T) = 8 * k + 16 := by
    rw [finrank_evenSubspace hTne, hT]
    simp [tailSize]
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_hit_of_not_eventA_not_eventB hk hW
    (evalMap T (Ground k) (ω₁ z)) hrank c₁
    ((evalMap T (Ground k) (ω₂ c₁)).domRestrict (KSub (evalMap T (Ground k) (ω₁ z)) c₁))
    hA hB c₂
  refine ⟨evenSupp T v.1, evenSupp_subset v.1, even_card_evenSupp v.1, ?_⟩
  apply ratioColor_eq_of_ratios
  · simpa [Hsum, evalMap_apply_eq_sum] using h1
  · simpa [Hsum, evalMap_apply_eq_sum] using h2
  · simpa [Msum, evalMap_apply_eq_sum] using h3
  · simpa [Msum, evalMap_apply_eq_sum] using h4

end

/-! ### Upstream module `Erdos624/BaseColoring.lean` -/

/-!
# Two-Stage Probabilistic Base Coloring

This module executes Steps 1 and 2 of the disproof via pure-`ℕ` counting / union bounds:

* `exists_not_bad_of_union_bound`: general pure-`ℕ` probabilistic existence lemma.
* `exists_stage1`: there exists `ω₁ : Ground k → Ground k → Ground k` such that every
  `baseSize k`-subset `A₀` has some prefix element `z ∈ prefixSet A₀ hA₀` with
  `rank (evalMap (tailSet A₀ hA₀) _ (ω₁ z)) ≥ 5 * k + 1`.
* `exists_stage2`: for `k ≥ 30` and fixed `(ω₁, zStar)`, there exists
  `ω₂ : GF k → Ground k → Ground k` such that every `A₀` has strictly fewer than `9 * k` bad
  slopes `c₁` (those satisfying `EventA ∨ EventB`).
* `exists_base_coloring`: combining `baseColor ω₁ ω₂` on odd subsets (`ratioColor`) and even
  subsets (`Prod.swap ∘ ratioColor`) guarantees that every `A₀` of size `8 * k + 26` misses at
  most `81 * k ^ 2` colors among its subsets of size `< 8 * k + 26`.
-/

section

open _root_.Finset

/-! ### General Pure-`ℕ` Probabilistic & Surjection Helpers -/

/-- Upper bound `Nat.choose n m ≤ n ^ m`. -/
theorem choose_le_pow_self (n m : ℕ) : Nat.choose n m ≤ n ^ m := by
  have h1 : m.factorial * Nat.choose n m = n.descFactorial m :=
    Nat.descFactorial_eq_factorial_mul_choose n m |>.symm
  have h2 : Nat.choose n m ≤ n.descFactorial m := by
    calc Nat.choose n m
        = 1 * Nat.choose n m := (one_mul _).symm
      _ ≤ m.factorial * Nat.choose n m := Nat.mul_le_mul_right _ (Nat.factorial_pos m)
      _ = n.descFactorial m := h1
  exact h2.trans (Nat.descFactorial_le_pow n m)

/-- Product of `Nat.card` over coordinatewise predicates. -/
theorem card_pi_subtype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : ∀ i, α i → Prop) :
    Nat.card {f : ∀ i, α i // ∀ i, P i (f i)} = ∏ i : ι, Nat.card {a : α i // P i a} := by
  open scoped Classical in
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Nat.card_eq_fintype_card]

/-- Product of fractional upper bounds across independent coordinates. -/
theorem card_pi_subtype_le {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : ∀ i, α i → Prop) {c d : ℕ}
    (h : ∀ i : ι, Nat.card {a : α i // P i a} * c ≤ d * Nat.card (α i)) :
    Nat.card {f : ∀ i, α i // ∀ i, P i (f i)} * c ^ (Fintype.card ι) ≤
      d ^ (Fintype.card ι) * Nat.card (∀ i, α i) := by
  open scoped Classical in
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [card_pi_subtype, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card]
  have hprod : ∏ i : ι, (Nat.card {a : α i // P i a} * c) ≤
      ∏ i : ι, (d * Nat.card (α i)) :=
    Finset.prod_le_prod (fun i _ => h i)
  simpa [Finset.prod_mul_distrib, Finset.prod_const] using hprod

/-- Pure-`ℕ` union bound for `Nat.card`. -/
theorem card_exists_le_sum {ι Ω : Type*} [Fintype ι] [Finite Ω] (Bad : ι → Ω → Prop) :
    Nat.card {ω : Ω // ∃ i : ι, Bad i ω} ≤ ∑ i : ι, Nat.card {ω : Ω // Bad i ω} := by
  open scoped Classical in
  have : Fintype Ω := Fintype.ofFinite Ω
  let f : (Σ i : ι, {ω : Ω // Bad i ω}) → {ω : Ω // ∃ i : ι, Bad i ω} :=
    fun ⟨i, ⟨ω, h⟩⟩ => ⟨ω, i, h⟩
  have hf : Function.Surjective f := fun ⟨ω, i, h⟩ => ⟨⟨i, ⟨ω, h⟩⟩, rfl⟩
  calc Nat.card {ω : Ω // ∃ i : ι, Bad i ω}
      ≤ Nat.card (Σ i : ι, {ω : Ω // Bad i ω}) := Nat.card_le_card_of_surjective f hf
    _ = ∑ i : ι, Nat.card {ω : Ω // Bad i ω} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp_rw [Nat.card_eq_fintype_card]

/-- General pure-`ℕ` probabilistic existence via union bound. -/
theorem exists_not_bad_of_union_bound {ι Ω : Type*} [Fintype ι] [Finite Ω] [Nonempty Ω]
    (Bad : ι → Ω → Prop) {c d : ℕ}
    (hbad : ∀ i : ι, Nat.card {ω : Ω // Bad i ω} * c ≤ d * Nat.card Ω)
    (hstrict : Fintype.card ι * d < c) :
    ∃ ω : Ω, ∀ i : ι, ¬ Bad i ω := by
  have hΩpos : 0 < Nat.card Ω := Nat.card_pos
  have hmul : Nat.card {ω : Ω // ∃ i : ι, Bad i ω} * c < Nat.card Ω * c := by
    calc Nat.card {ω : Ω // ∃ i : ι, Bad i ω} * c
        ≤ (∑ i : ι, Nat.card {ω : Ω // Bad i ω}) * c :=
          Nat.mul_le_mul_right c (card_exists_le_sum Bad)
      _ = ∑ i : ι, (Nat.card {ω : Ω // Bad i ω} * c) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : ι, (d * Nat.card Ω) := Finset.sum_le_sum (fun i _ => hbad i)
      _ = (Fintype.card ι * d) * Nat.card Ω := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
      _ < c * Nat.card Ω := Nat.mul_lt_mul_of_pos_right hstrict hΩpos
      _ = Nat.card Ω * c := mul_comm c _
  have hlt : Nat.card {ω : Ω // ∃ i : ι, Bad i ω} < Nat.card Ω :=
    Nat.lt_of_mul_lt_mul_right hmul
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (Subtype.val : {ω : Ω // ∃ i : ι, Bad i ω} → Ω) :=
    fun ω => ⟨⟨ω, hall ω⟩, rfl⟩
  have hge : Nat.card Ω ≤ Nat.card {ω : Ω // ∃ i : ι, Bad i ω} :=
    Nat.card_le_card_of_surjective _ hsurj
  omega

/-- Restriction of a `ZMod 2`-linear map to a submodule is surjective. -/
theorem domRestrict_surjective {W V : Type*}
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup V] [Module (ZMod 2) V]
    (U : Submodule (ZMod 2) W) :
    Function.Surjective (fun φ : W →ₗ[ZMod 2] V => φ.domRestrict U) := by
  intro ψ
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  refine ⟨ψ.comp (U.projectionOnto U' hcompl), ?_⟩
  ext u
  change ψ ((U.projectionOnto U' hcompl) u.1) = ψ u
  rw [Submodule.projectionOnto_apply_left hcompl u]

/-- Coordinatewise product of surjective `ZMod 2`-linear maps indexed by a finset `I ⊆ α`
is surjective from `α → A` onto `∀ i : I, B i`. -/
def coordProductMap {α A : Type*} [DecidableEq α] [AddCommGroup A] [Module (ZMod 2) A]
    (I : Finset α) (B : I → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod 2) (B i)]
    (π : ∀ i : I, A →ₗ[ZMod 2] B i) :
    (α → A) →ₗ[ZMod 2] (∀ i : I, B i) where
  toFun ω i := π i (ω i.1)
  map_add' ω₁ ω₂ := by ext i; simp
  map_smul' r ω := by ext i; simp

theorem coordProductMap_surjective {α A : Type*} [DecidableEq α] [AddCommGroup A]
    [Module (ZMod 2) A] (I : Finset α) (B : I → Type*)
    [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod 2) (B i)]
    (π : ∀ i : I, A →ₗ[ZMod 2] B i) (hπ : ∀ i : I, Function.Surjective (π i)) :
    Function.Surjective (coordProductMap I B π) := by
  intro target
  choose a ha using fun i : I => hπ i (target i)
  refine ⟨fun x => if hx : x ∈ I then a ⟨x, hx⟩ else 0, ?_⟩
  ext i
  simp [coordProductMap, i.2, ha i]

/-- Linear map `φ ↦ φ.domRestrict U`. -/
def domRestrictLinear {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup V] [Module (ZMod 2) V] (U : Submodule (ZMod 2) W) :
    (W →ₗ[ZMod 2] V) →ₗ[ZMod 2] (U →ₗ[ZMod 2] V) where
  toFun φ := φ.domRestrict U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Step 1: Existence of a High-Rank First-Stage Hash `ω₁` -/

/-- Step 1: For every `k ≥ 1`, there exists `ω₁ : Ground k → Ground k → Ground k` such that
every `A₀` of size `baseSize k = 8 * k + 26` has a prefix element `z ∈ prefixSet A₀ hA₀` with
`rank (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z)) ≥ 5 * k + 1`. -/
theorem exists_stage1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ ω₁ : Ground k → Ground k → Ground k,
      ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
        ∃ z ∈ prefixSet A₀ hA₀,
          5 * k + 1 ≤
            Module.finrank (ZMod 2)
              (LinearMap.range (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z))) := by
  let Ω₁ := Ground k → Ground k → Ground k
  let Idx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let Bad : Idx → Ω₁ → Prop := fun A ω₁ =>
    ∀ z ∈ prefixSet A.1 A.2,
      Module.finrank (ZMod 2)
        (LinearMap.range (evalMap (tailSet A.1 A.2) (Ground k) (ω₁ z))) ≤ 5 * k
  have hbad : ∀ A : Idx,
      Nat.card {ω₁ : Ω₁ // Bad A ω₁} * 2 ^ (72 * k ^ 2 + 384 * k) ≤
        2 ^ 16 * Nat.card Ω₁ := by
    intro A
    let T := tailSet A.1 A.2
    let P := prefixSet A.1 A.2
    let W := evenSubspace T
    let MapSpace := W →ₗ[ZMod 2] Ground k
    have : Finite MapSpace := finite_linearMap
    have hW : Module.finrank (ZMod 2) W = 8 * k + 16 := finrank_evenSubspace_tailSet A.1 A.2
    have hV : Module.finrank (ZMod 2) (Ground k) = 8 * k := finrank_ground hk
    -- Single-coordinate rank-deficiency bound via Lemma A5
    have hsingle : Nat.card {φ : MapSpace // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 5 * k} *
        2 ^ (9 * k ^ 2 + 48 * k) ≤ 4 * Nat.card MapSpace := by
      have hA5 := card_linearMap_finrank_range_le (W := W) (V := Ground k) (r := 5 * k) (by omega)
      have hexp : (Module.finrank (ZMod 2) (Ground k) - 5 * k) *
          (Module.finrank (ZMod 2) W - 5 * k) = 9 * k ^ 2 + 48 * k := by
        rw [hV, hW]
        have h1 : 8 * k - 5 * k = 3 * k := by omega
        have h2 : 8 * k + 16 - 5 * k = 3 * k + 16 := by omega
        rw [h1, h2]
        ring
      rwa [hexp] at hA5
    -- Product over R = 8 prefix coordinates
    have hPcard : Fintype.card P = 8 := by
      rw [Fintype.card_coe, card_prefixSet]
      rfl
    have hprod := card_pi_subtype_le (ι := P) (α := fun _ => MapSpace)
      (P := fun _ φ => Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 5 * k)
      (c := 2 ^ (9 * k ^ 2 + 48 * k)) (d := 4) (fun _ => hsingle)
    rw [hPcard] at hprod
    have hc_eq : (2 ^ (9 * k ^ 2 + 48 * k)) ^ 8 = 2 ^ (72 * k ^ 2 + 384 * k) := by
      rw [← pow_mul, show (9 * k ^ 2 + 48 * k) * 8 = 72 * k ^ 2 + 384 * k by ring]
    have hd_eq : (4 : ℕ) ^ 8 = 2 ^ 16 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    rw [hc_eq, hd_eq] at hprod
    -- Pull back along surjective coordinate product map proj₁
    let proj₁ : Ω₁ →ₗ[ZMod 2] (P → MapSpace) :=
      coordProductMap P (fun _ => MapSpace) (fun _ => evalMap T (Ground k))
    have hproj₁ : Function.Surjective proj₁ :=
      coordProductMap_surjective P (fun _ => MapSpace)
        (fun _ => evalMap T (Ground k)) (fun _ => evalMap_surjective T (Ground k))
    have hpull := card_preimage_le_of_surjective proj₁ hproj₁
      (fun f => ∀ z : P, Module.finrank (ZMod 2) (LinearMap.range (f z)) ≤ 5 * k) hprod
    have hcard_eq : Nat.card {ω₁ : Ω₁ // Bad A ω₁} =
        Nat.card {ω₁ : Ω₁ // ∀ z : P, Module.finrank (ZMod 2) (LinearMap.range (proj₁ ω₁ z)) ≤ 5 * k} := by
      refine Nat.card_congr
        { toFun := fun ⟨ω₁, h⟩ => ⟨ω₁, fun ⟨z, hz⟩ => h z hz⟩
          invFun := fun ⟨ω₁, h⟩ => ⟨ω₁, fun z hz => h ⟨z, hz⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [hcard_eq]
  -- Count the number of index sets A₀ of size baseSize k
  have hIdx_card : Fintype.card Idx ≤ 2 ^ (64 * k ^ 2 + 208 * k) := by
    have heq : Fintype.card Idx = #(Finset.powersetCard (baseSize k) (Finset.univ : Finset (Ground k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₀⟩⟩
          invFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, (Finset.mem_powersetCard.mp hA₀).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk]
    calc Nat.choose (2 ^ (8 * k)) (baseSize k)
        ≤ (2 ^ (8 * k)) ^ (baseSize k) := choose_le_pow_self _ _
      _ = 2 ^ (8 * k * baseSize k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (64 * k ^ 2 + 208 * k) := by
          congr 1
          simp only [baseSize]
          ring
  have hstrict : Fintype.card Idx * 2 ^ 16 < 2 ^ (72 * k ^ 2 + 384 * k) := by
    calc Fintype.card Idx * 2 ^ 16
        ≤ 2 ^ (64 * k ^ 2 + 208 * k) * 2 ^ 16 := Nat.mul_le_mul_right _ hIdx_card
      _ = 2 ^ (64 * k ^ 2 + 208 * k + 16) := (pow_add 2 _ _).symm
      _ < 2 ^ (72 * k ^ 2 + 384 * k) := by
          apply Nat.pow_lt_pow_right (by omega)
          nlinarith
  obtain ⟨ω₁, hω₁⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  refine ⟨ω₁, fun A₀ hA₀ => ?_⟩
  have hnot := hω₁ ⟨A₀, hA₀⟩
  simp only [Bad] at hnot
  push Not at hnot
  obtain ⟨z, hz, hlt⟩ := hnot
  exact ⟨z, hz, by omega⟩

/-! ### Step 2: Existence of a Second-Stage Hash `ω₂` with Few Bad Slopes -/

/-- Surjectivity of `Φ₂ ↦ (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)` onto
`KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k`. -/
private noncomputable def psiZeroMap {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ c₂ : GF k) :
    (KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) →ₗ[ZMod 2] (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) where
  toFun Φ₂ := (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)
  map_add' _ _ := by ext u; simp [psiMap]
  map_smul' _ _ := by ext u; simp [psiMap]

private theorem psiZeroMap_surjective {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ c₂ : GF k) :
    Function.Surjective (psiZeroMap Φ₁ c₁ c₂) := by
  intro ψ
  let lift : KZeroInK Φ₁ c₁ →ₗ[ZMod 2] Ground k :=
    (LinearMap.inl (ZMod 2) (GF k) (GF k)).comp ψ
  obtain ⟨Φ₂, hΦ₂⟩ := domRestrict_surjective (KZeroInK Φ₁ c₁) lift
  refine ⟨Φ₂, ?_⟩
  ext u
  have hu : Φ₂ u.1 = (ψ u, 0) := by
    have := LinearMap.congr_fun hΦ₂ u
    simpa [lift] using this
  simp [psiZeroMap, psiMap, hu, slopeDiff]

/-- Per-`c₁` counting bound on `EventA ∨ EventB` over `KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k`. -/
private theorem card_eventA_or_eventB_le {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) :
    Nat.card {Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} *
      2 ^ (12 * k) ≤
      8 * Nat.card (KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) := by
  open scoped Classical in
  let Dom := KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k
  have : Finite Dom := finite_linearMap
  have hdims := ratio_dim_bounds hk hW Φ₁ hrank c₁
  set t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
  set t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
  rcases hdims with ⟨ht₁, ht₀_le, hr₁_ge, hr₁_le, hdiff, ht₁_sub⟩
  -- Bound on EventA
  have hA : Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k) ≤ 4 * Nat.card Dom := by
    have hA5 := card_linearMap_finrank_range_le (W := KSub Φ₁ c₁) (V := Ground k)
      (r := 4 * k) (by rw [finrank_ground hk]; omega)
    have hexp_ge : 12 * k ≤ (Module.finrank (ZMod 2) (Ground k) - 4 * k) * (t₁ - 4 * k) := by
      rw [finrank_ground hk]
      have h1 : 8 * k - 4 * k = 4 * k := by omega
      rw [h1]
      nlinarith
    calc Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k)
        ≤ Nat.card {Φ₂ : Dom // EventA Φ₂} *
            2 ^ ((Module.finrank (ZMod 2) (Ground k) - 4 * k) * (t₁ - 4 * k)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_ge)
      _ ≤ 4 * Nat.card Dom := hA5
  -- Bound on EventB (union over c₂ : GF k)
  have hB : Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) ≤ 4 * Nat.card Dom := by
    let rB := 4 * k - (t₁ - t₀)
    have hrB_le : rB ≤ Module.finrank (ZMod 2) (GF k) := by
      rw [finrank_gf hk]
      omega
    have hsingleB : ∀ c₂ : GF k,
        Nat.card {Φ₂ : Dom //
          Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB} *
          2 ^ (16 * k) ≤ 4 * Nat.card Dom := by
      intro c₂
      have : Finite (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := finite_linearMap
      have hA5 := card_linearMap_finrank_range_le (W := KZeroInK Φ₁ c₁) (V := GF k)
        (r := rB) hrB_le
      have hexp_ge : 16 * k ≤
          (Module.finrank (ZMod 2) (GF k) - rB) *
          (Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) - rB) := by
        rw [finrank_gf hk, finrank_KZeroInK]
        have h1 : 4 * k - rB = t₁ - t₀ := by omega
        have h2 : t₀ - rB = t₁ - 4 * k := hdiff
        rw [h1, h2]
        nlinarith
      have hA5' : Nat.card {ψ : KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k //
          Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ rB} * 2 ^ (16 * k) ≤
          4 * Nat.card (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := by
        calc _ ≤ _ * 2 ^ ((Module.finrank (ZMod 2) (GF k) - rB) *
              (Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) - rB)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_ge)
          _ ≤ 4 * Nat.card (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := hA5
      exact card_preimage_le_of_surjective (psiZeroMap Φ₁ c₁ c₂)
        (psiZeroMap_surjective Φ₁ c₁ c₂)
        (fun ψ => Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ rB) hA5'
    have hmul : Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) * 2 ^ (4 * k) ≤
        4 * Nat.card Dom * 2 ^ (4 * k) := by
      calc Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) * 2 ^ (4 * k)
          = Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (16 * k) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            omega
        _ ≤ (∑ c₂ : GF k, Nat.card {Φ₂ : Dom //
              Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB}) *
            2 ^ (16 * k) :=
            Nat.mul_le_mul_right _ (card_exists_le_sum _)
        _ = ∑ c₂ : GF k, (Nat.card {Φ₂ : Dom //
              Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB} *
            2 ^ (16 * k)) := Finset.sum_mul _ _ _
        _ ≤ ∑ _c₂ : GF k, (4 * Nat.card Dom) := Finset.sum_le_sum (fun c₂ _ => hsingleB c₂)
        _ = Fintype.card (GF k) * (4 * Nat.card Dom) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = 4 * Nat.card Dom * 2 ^ (4 * k) := by
            rw [card_gf hk]
            ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  -- Union of EventA and EventB
  have hunion : Nat.card {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} ≤
      Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} := by
    let f : ({Φ₂ : Dom // EventA Φ₂} ⊕ {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) →
        {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} :=
      Sum.elim (fun ⟨Φ₂, h⟩ => ⟨Φ₂, Or.inl h⟩) (fun ⟨Φ₂, h⟩ => ⟨Φ₂, Or.inr h⟩)
    have hf : Function.Surjective f := by
      rintro ⟨Φ₂, hA' | hB'⟩
      · exact ⟨Sum.inl ⟨Φ₂, hA'⟩, rfl⟩
      · exact ⟨Sum.inr ⟨Φ₂, hB'⟩, rfl⟩
    have hle := Nat.card_le_card_of_surjective f hf
    have hsum : Nat.card ({Φ₂ : Dom // EventA Φ₂} ⊕ {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) =
        Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} := by
      have : Fintype Dom := Fintype.ofFinite Dom
      simp [Nat.card_eq_fintype_card]
    rwa [hsum] at hle
  calc Nat.card {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k)
      ≤ (Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) *
          2 ^ (12 * k) := Nat.mul_le_mul_right _ hunion
    _ = Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k) +
        Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) := Nat.add_mul _ _ _
    _ ≤ 4 * Nat.card Dom + 4 * Nat.card Dom := Nat.add_le_add hA hB
    _ = 8 * Nat.card Dom := by ring

/-- Predicate asserting that slope `c₁` fails either `EventA` or `EventB` for `(A₀, z, ω₁, ω₂)`. -/
def IsBadSlope {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) (z : Ground k) (c₁ : GF k) : Prop :=
  let Φ₁ := evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z)
  let Φ₂ := (evalMap (tailSet A₀ hA₀) (Ground k) (ω₂ c₁)).domRestrict (KSub Φ₁ c₁)
  EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂

/-- Step 2: For `k ≥ 30` and any `(ω₁, zStar)` satisfying the rank guarantee of Step 1, there
exists `ω₂ : GF k → Ground k → Ground k` such that every `baseSize k`-subset `A₀` has fewer than
`badThresh k = 9 * k` bad slopes. -/
theorem exists_stage2 {k : ℕ} (hk : 30 ≤ k)
    (ω₁ : Ground k → Ground k → Ground k)
    (zStar : ∀ (A₀ : Finset (Ground k)), #A₀ = baseSize k → Ground k)
    (hzRank : ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
      5 * k + 1 ≤
        Module.finrank (ZMod 2)
          (LinearMap.range (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ (zStar A₀ hA₀))))) :
    ∃ ω₂ : GF k → Ground k → Ground k,
      ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
        open scoped Classical in
        #(Finset.univ.filter (fun c₁ : GF k => IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) c₁)) <
          badThresh k := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  let Ω₂ := GF k → Ground k → Ground k
  let BaseIdx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let SlopeIdx := {S : Finset (GF k) // #S = badThresh k}
  let Bad : (BaseIdx × SlopeIdx) → Ω₂ → Prop := fun ⟨A, S⟩ ω₂ =>
    ∀ c₁ ∈ S.1, IsBadSlope ω₁ ω₂ A.1 A.2 (zStar A.1 A.2) c₁
  have hbad : ∀ idx : BaseIdx × SlopeIdx,
      Nat.card {ω₂ : Ω₂ // Bad idx ω₂} * 2 ^ (108 * k ^ 2) ≤
        2 ^ (27 * k) * Nat.card Ω₂ := by
    rintro ⟨A, S⟩
    let T := tailSet A.1 A.2
    let z := zStar A.1 A.2
    let Φ₁ := evalMap T (Ground k) (ω₁ z)
    have hW : Module.finrank (ZMod 2) (evenSubspace T) = 8 * k + 16 :=
      finrank_evenSubspace_tailSet A.1 A.2
    have hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁) := hzRank A.1 A.2
    let B : S.1 → Type := fun c₁ => KSub Φ₁ c₁.1 →ₗ[ZMod 2] Ground k
    have : ∀ c₁ : S.1, Finite (B c₁) := fun _ => finite_linearMap
    have hsingle : ∀ c₁ : S.1,
        Nat.card {Φ₂ : B c₁ // EventA Φ₂ ∨ EventB Φ₁ c₁.1 Φ₂} * 2 ^ (12 * k) ≤
          8 * Nat.card (B c₁) := fun c₁ =>
      card_eventA_or_eventB_le hk1 hW Φ₁ hrank c₁.1
    have hprod := card_pi_subtype_le (ι := S.1) (α := B)
      (P := fun c₁ Φ₂ => EventA Φ₂ ∨ EventB Φ₁ c₁.1 Φ₂)
      (c := 2 ^ (12 * k)) (d := 8) hsingle
    have hScard : Fintype.card S.1 = 9 * k := by
      rw [Fintype.card_coe, S.2]
      rfl
    rw [hScard] at hprod
    have hc_eq : (2 ^ (12 * k)) ^ (9 * k) = 2 ^ (108 * k ^ 2) := by
      rw [← pow_mul]
      congr 1
      ring
    have hd_eq : (8 : ℕ) ^ (9 * k) = 2 ^ (27 * k) := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_mul]
      congr 1
      ring
    rw [hc_eq, hd_eq] at hprod
    -- Surjective projection proj₂ : Ω₂ →ₗ (∀ c₁ : S.1, KSub Φ₁ c₁.1 →ₗ Ground k)
    let πc : ∀ c₁ : S.1, (Ground k → Ground k) →ₗ[ZMod 2] B c₁ := fun c₁ =>
      (domRestrictLinear (KSub Φ₁ c₁.1)).comp (evalMap T (Ground k))
    have hπc : ∀ c₁ : S.1, Function.Surjective (πc c₁) := fun c₁ =>
      (domRestrict_surjective (KSub Φ₁ c₁.1)).comp (evalMap_surjective T (Ground k))
    let proj₂ : Ω₂ →ₗ[ZMod 2] (∀ c₁ : S.1, B c₁) := coordProductMap S.1 B πc
    have hproj₂ : Function.Surjective proj₂ := coordProductMap_surjective S.1 B πc hπc
    have hpull := card_preimage_le_of_surjective proj₂ hproj₂
      (fun f => ∀ c₁ : S.1, EventA (f c₁) ∨ EventB Φ₁ c₁.1 (f c₁)) hprod
    have hcard_eq : Nat.card {ω₂ : Ω₂ // Bad (A, S) ω₂} =
        Nat.card {ω₂ : Ω₂ // ∀ c₁ : S.1, EventA (proj₂ ω₂ c₁) ∨ EventB Φ₁ c₁.1 (proj₂ ω₂ c₁)} := by
      refine Nat.card_congr
        { toFun := fun ⟨ω₂, h⟩ => ⟨ω₂, fun ⟨c₁, hc₁⟩ => h c₁ hc₁⟩
          invFun := fun ⟨ω₂, h⟩ => ⟨ω₂, fun c₁ hc₁ => h ⟨c₁, hc₁⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [hcard_eq]
  -- Count index pairs (A₀, S)
  have hBase_card : Fintype.card BaseIdx ≤ 2 ^ (64 * k ^ 2 + 208 * k) := by
    have heq : Fintype.card BaseIdx =
        #(Finset.powersetCard (baseSize k) (Finset.univ : Finset (Ground k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₀⟩⟩
          invFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, (Finset.mem_powersetCard.mp hA₀).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk1]
    calc Nat.choose (2 ^ (8 * k)) (baseSize k)
        ≤ (2 ^ (8 * k)) ^ (baseSize k) := choose_le_pow_self _ _
      _ = 2 ^ (8 * k * baseSize k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (64 * k ^ 2 + 208 * k) := by congr 1; simp only [baseSize]; ring
  have hSlope_card : Fintype.card SlopeIdx ≤ 2 ^ (36 * k ^ 2) := by
    have heq : Fintype.card SlopeIdx =
        #(Finset.powersetCard (badThresh k) (Finset.univ : Finset (GF k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
          invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_gf hk1]
    calc Nat.choose (2 ^ (4 * k)) (badThresh k)
        ≤ (2 ^ (4 * k)) ^ (badThresh k) := choose_le_pow_self _ _
      _ = 2 ^ (4 * k * badThresh k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (36 * k ^ 2) := by congr 1; simp only [badThresh]; ring
  have hstrict : Fintype.card (BaseIdx × SlopeIdx) * 2 ^ (27 * k) < 2 ^ (108 * k ^ 2) := by
    rw [Fintype.card_prod]
    calc Fintype.card BaseIdx * Fintype.card SlopeIdx * 2 ^ (27 * k)
        ≤ 2 ^ (64 * k ^ 2 + 208 * k) * 2 ^ (36 * k ^ 2) * 2 ^ (27 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hBase_card hSlope_card)
      _ = 2 ^ (100 * k ^ 2 + 235 * k) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
      _ < 2 ^ (108 * k ^ 2) := by
          apply Nat.pow_lt_pow_right (by omega)
          nlinarith
  obtain ⟨ω₂, hω₂⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  refine ⟨ω₂, fun A₀ hA₀ => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  have hbadS : Bad (⟨A₀, hA₀⟩, ⟨S, hScard⟩) ω₂ := fun c₁ hc₁ =>
    (Finset.mem_filter.mp (hSsub hc₁)).2
  exact hω₂ (⟨A₀, hA₀⟩, ⟨S, hScard⟩) hbadS

/-! ### Base Coloring and Missing-Color Bound -/

/-- Base coloring `f₀` on subsets `S` of `Ground k`:
* for odd `#S`: `ratioColor ω₁ ω₂ (min S) (S \ {min S})`;
* for even `#S ≥ 2`: `Prod.swap (ratioColor ω₁ ω₂ (min S) (S \ {min S, min₂ S}))`;
* for `S = ∅`: `(0, 0)`. -/
noncomputable def baseColor {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (S : Finset (Ground k)) : Ground k :=
  if hodd : Odd #S then
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]
      obtain ⟨m, hm⟩ := hodd
      omega
    let z := S.min' hSne
    ratioColor ω₁ ω₂ z (S.erase z)
  else if hge2 : 2 ≤ #S then
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let z₁ := S.min' hSne
    have hS'ne : (S.erase z₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem S hSne)]
      omega
    let z₂ := (S.erase z₁).min' hS'ne
    Prod.swap (ratioColor ω₁ ω₂ z₁ ((S.erase z₁).erase z₂))
  else (0, 0)

theorem baseColor_of_odd {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    {S : Finset (Ground k)} (hodd : Odd #S) {hSne : S.Nonempty} {z : Ground k}
    (hmin : S.min' hSne = z) :
    baseColor ω₁ ω₂ S = ratioColor ω₁ ω₂ z (S.erase z) := by
  simp only [baseColor, hodd, ↓reduceDIte]
  have : S.min' (by rw [← Finset.card_pos]; obtain ⟨m, hm⟩ := hodd; omega) = z := hmin
  simp [this]

theorem baseColor_of_even {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    {S : Finset (Ground k)} (hnotOdd : ¬ Odd #S) (hge2 : 2 ≤ #S)
    {hSne : S.Nonempty} {z₁ : Ground k} (hmin1 : S.min' hSne = z₁)
    {hS'ne : (S.erase z₁).Nonempty} {z₂ : Ground k} (hmin2 : (S.erase z₁).min' hS'ne = z₂) :
    baseColor ω₁ ω₂ S = Prod.swap (ratioColor ω₁ ω₂ z₁ ((S.erase z₁).erase z₂)) := by
  simp only [baseColor, hnotOdd, hge2, ↓reduceDIte]
  have h1 : S.min' (Finset.card_pos.mp (by omega)) = z₁ := hmin1
  simp only [h1]
  have h2 : (S.erase z₁).min' (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (h1 ▸ Finset.min'_mem S _)]; omega) = z₂ :=
    hmin2
  simp only [h2]

/-- Combined Steps 1 + 2: for every `k ≥ 30`, there exists a base coloring
`f₀ : Finset (Ground k) → Ground k` such that every subset `A₀` of size `baseSize k = 8 * k + 26`
misses at most `repairBound k = 81 * k ^ 2` colors among its strict subsets of size `< baseSize k`. -/
theorem exists_base_coloring {k : ℕ} (hk : 30 ≤ k) :
    ∃ f₀ : Finset (Ground k) → Ground k,
      ∀ (A₀ : Finset (Ground k)), #A₀ = baseSize k →
        #(Finset.univ \ (A₀.powerset.filter (fun S => #S < baseSize k)).image f₀) ≤
          repairBound k := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ω₁, hω₁⟩ := exists_stage1 hk1
  choose zStar hzMem hzRank using hω₁
  obtain ⟨ω₂, hω₂⟩ := exists_stage2 hk ω₁ zStar hzRank
  refine ⟨baseColor ω₁ ω₂, fun A₀ hA₀ => ?_⟩
  let B₁ : Finset (GF k) :=
    Finset.univ.filter (fun c₁ : GF k => IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) c₁)
  have hB₁_card : #B₁ < badThresh k := hω₂ A₀ hA₀
  let Covered := (A₀.powerset.filter (fun S => #S < baseSize k)).image (baseColor ω₁ ω₂)
  let Missing := Finset.univ \ Covered
  -- Every missing color (x, y) must have BOTH x ∈ B₁ and y ∈ B₁
  have hsub : Missing ⊆ B₁ ×ˢ B₁ := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hnotCov : (x, y) ∉ Covered := (Finset.mem_sdiff.mp hp).2
    rw [Finset.mem_product]
    constructor
    · -- Show x ∈ B₁ (else odd subset covers (x, y))
      by_contra hx
      have hxGood : ¬ IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) x := by
        intro hbad
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbad⟩)
      simp only [IsBadSlope, not_or] at hxGood
      obtain ⟨B, hBsub, hBeven, hBcolor⟩ := exists_evenSupp_ratioColor_eq hk1
        (tailSet A₀ hA₀) (card_tailSet A₀ hA₀) ω₁ ω₂ (zStar A₀ hA₀) x
        (hzRank A₀ hA₀) hxGood.1 hxGood.2 y
      have hodd := oddSubset_props A₀ hA₀ (hzMem A₀ hA₀) hBsub hBeven
      rcases hodd with ⟨hSsub, hSlt, hSodd, hSne, hmin, herase⟩
      let S := insert (zStar A₀ hA₀) B
      have hfS : baseColor ω₁ ω₂ S = (x, y) := by
        rw [baseColor_of_odd ω₁ ω₂ hSodd hmin, herase, hBcolor]
      apply hnotCov
      refine Finset.mem_image.mpr ⟨S, ?_, hfS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSlt⟩
    · -- Show y ∈ B₁ (else even subset covers (x, y))
      by_contra hy
      have hyGood : ¬ IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) y := by
        intro hbad
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hbad⟩)
      simp only [IsBadSlope, not_or] at hyGood
      obtain ⟨B, hBsub, hBeven, hBcolor⟩ := exists_evenSupp_ratioColor_eq hk1
        (tailSet A₀ hA₀) (card_tailSet A₀ hA₀) ω₁ ω₂ (zStar A₀ hA₀) y
        (hzRank A₀ hA₀) hyGood.1 hyGood.2 x
      have heven := evenSubset_props A₀ hA₀ (hzMem A₀ hA₀) hBsub hBeven
      rcases heven with ⟨hSsub, hSlt, hSnotOdd, hSge2, hSne, hmin1, hS'ne, hmin2, herase2⟩
      let S := insert (zStar A₀ hA₀) (insert (separator A₀ hA₀) B)
      have hfS : baseColor ω₁ ω₂ S = (x, y) := by
        rw [baseColor_of_even ω₁ ω₂ hSnotOdd hSge2 hmin1 hmin2, herase2, hBcolor]
        rfl
      apply hnotCov
      refine Finset.mem_image.mpr ⟨S, ?_, hfS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSlt⟩
  calc #Missing
      ≤ #(B₁ ×ˢ B₁) := Finset.card_le_card hsub
    _ = #B₁ * #B₁ := Finset.card_product B₁ B₁
    _ ≤ badThresh k * badThresh k := Nat.mul_le_mul hB₁_card.le hB₁_card.le
    _ = repairBound k := by simp only [badThresh, repairBound]; ring

end

/-! ### Upstream module `Erdos624/RepairAndMain.lean` -/

/-!
# Step 3 Repair Coloring and Disproof of Erdős Problem 624

Starting from the base coloring `f₀` of `Erdos624.BaseColoring` (which leaves at most
`M = 81 * k ^ 2` uncovered colors on every subset `A₀` of size `m₀ = 8 * k + 26`), we choose
independent random repair colors on all `m₀`-subsets and apply Lemma A6 (pure-`ℕ` Bernoulli) to
cover every `(Y, c)` with `#Y = m = 8 * k + 31` for all `k ≥ 30`.

Transporting the resulting coloring across `Ground k ≃ Fin (2 ^ (8 * k))` yields:
* `existsEventuallySurjective_pow_two`: `ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31)`
  for all `k ≥ 30`.
* `H_pow_two_le`: `H (2 ^ (8 * k)) ≤ 8 * k + 31` for all `k ≥ 30`.
* `erdos_624`: `¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop`,
  disproving Erdős Problem 624.
-/

section

open _root_.Filter _root_.Finset

/-! ### Target Definitions (matching `FormalConjectures/ErdosProblems/624.lean` verbatim) -/

/--
The condition that an integer `m` ensures the existence of a function `f` covering `Fin n`
for all large enough subsets `Y`.
The property is invariant under bijection, so we use a representative `Fin n` for a finite set
of size `n`.
-/
def ExistsEventuallySurjective (n m : ℕ) : Prop :=
  ∃ (f : Finset (Fin n) → Fin n),
    ∀ (Y : Finset (Fin n)), #Y ≥ m →
      Y.powerset.image f = Finset.univ

/--
Let $H(n)$ be the minimum integer $m$ such that there is a function $f: \mathcal{P}(X) \to X$
where $X$ is a finite set of size $n$, such that for every subset $Y \subseteq X$ with $|Y| \ge m$,
the set $\{f(A) : A \subseteq Y\}$ covers $X$.
-/
noncomputable def H (n : ℕ) : ℕ :=
  if 0 < n then
    sInf {m : ℕ | ExistsEventuallySurjective n m}
  else 0

/-! ### Step 3: Repair Coloring on `Ground k` -/

private theorem repair_binomial_bound {k : ℕ} (hk : 30 ≤ k) :
    repairBound k * (8 * k * (targetSize k + 1) + 1) ≤
      Nat.choose (targetSize k) repairSlack := by
  have h120 : 120 * Nat.choose (targetSize k) repairSlack =
      (targetSize k).descFactorial 5 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (targetSize k) 5
    have hf : (5 : ℕ).factorial = 120 := by decide
    simpa [repairSlack, hf] using h.symm
  have hdesc : (8 * k) ^ 5 ≤ (targetSize k).descFactorial 5 := by
    have hfac : (targetSize k).descFactorial 5 =
        targetSize k * (targetSize k - 1) * (targetSize k - 2) *
          (targetSize k - 3) * (targetSize k - 4) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    rw [hfac]
    have h0 : 8 * k ≤ targetSize k := by simp [targetSize]
    have h1 : 8 * k ≤ targetSize k - 1 := by simp [targetSize]
    have h2 : 8 * k ≤ targetSize k - 2 := by simp [targetSize]
    have h3 : 8 * k ≤ targetSize k - 3 := by simp [targetSize]
    have h4 : 8 * k ≤ targetSize k - 4 := by simp [targetSize]
    have hm1 := Nat.mul_le_mul h0 h1
    have hm2 := Nat.mul_le_mul hm1 h2
    have hm3 := Nat.mul_le_mul hm2 h3
    have hm4 := Nat.mul_le_mul hm3 h4
    calc (8 * k) ^ 5
        = 8 * k * (8 * k) * (8 * k) * (8 * k) * (8 * k) := by ring
      _ ≤ targetSize k * (targetSize k - 1) * (targetSize k - 2) *
            (targetSize k - 3) * (targetSize k - 4) := hm4
  have hpoly : 120 * (repairBound k * (8 * k * (targetSize k + 1) + 1)) ≤ (8 * k) ^ 5 := by
    simp only [repairBound, targetSize]
    have hE : 8 * k * (8 * k + 31 + 1) + 1 ≤ 74 * k ^ 2 := by nlinarith
    have hmul : 120 * (81 * k ^ 2 * (8 * k * (8 * k + 31 + 1) + 1)) ≤
        120 * (81 * k ^ 2 * (74 * k ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
    have hpow : 120 * (81 * k ^ 2 * (74 * k ^ 2)) ≤ (8 * k) ^ 5 := by
      have h1 : 120 * (81 * k ^ 2 * (74 * k ^ 2)) = 719280 * k ^ 4 := by ring
      have h2 : (8 * k) ^ 5 = 32768 * k * k ^ 4 := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right (k ^ 4) (by omega)
    exact hmul.trans hpow
  have h120_le : 120 * (repairBound k * (8 * k * (targetSize k + 1) + 1)) ≤
      120 * Nat.choose (targetSize k) repairSlack := by
    rw [h120]
    exact hpoly.trans hdesc
  exact Nat.le_of_mul_le_mul_left h120_le (by omega)

/-- Step 3: For every `k ≥ 30`, there exists a coloring `f : Finset (Ground k) → Ground k`
such that every `Y ⊆ Ground k` of size `≥ targetSize k = 8 * k + 31` satisfies
`Y.powerset.image f = Finset.univ`. -/
theorem exists_full_coloring_ground {k : ℕ} (hk : 30 ≤ k) :
    ∃ f : Finset (Ground k) → Ground k,
      ∀ (Y : Finset (Ground k)), #Y ≥ targetSize k →
        Y.powerset.image f = Finset.univ := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  obtain ⟨f₀, hf₀⟩ := exists_base_coloring hk
  let BaseIdx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let Missing : BaseIdx → Finset (Ground k) := fun A =>
    Finset.univ \ (A.1.powerset.filter (fun S => #S < baseSize k)).image f₀
  let L : BaseIdx → Finset (Ground k) := fun A =>
    if (Missing A).Nonempty then Missing A else {(0, 0)}
  have hL_pos : ∀ A : BaseIdx, 1 ≤ #(L A) := by
    intro A
    dsimp only [L]
    split_ifs with hne
    · exact Finset.card_pos.mpr hne
    · simp
  have hL_le : ∀ A : BaseIdx, #(L A) ≤ repairBound k := by
    intro A
    dsimp only [L]
    split_ifs with hne
    · exact hf₀ A.1 A.2
    · simp only [Finset.card_singleton, repairBound]
      nlinarith
  have hMissing_sub : ∀ A : BaseIdx, Missing A ⊆ L A := by
    intro A c hc
    have hne : (Missing A).Nonempty := ⟨c, hc⟩
    simpa [L, hne] using hc
  let Ω_rep := ∀ A : BaseIdx, L A
  have : Nonempty Ω_rep := by
    refine ⟨fun A => ?_⟩
    have hne : (L A).Nonempty := Finset.card_pos.mp (hL_pos A)
    exact ⟨hne.choose, hne.choose_spec⟩
  let TargetIdx := {Y : Finset (Ground k) // #Y = targetSize k} × Ground k
  let Bad : TargetIdx → Ω_rep → Prop := fun ⟨Y, c⟩ ω =>
    c ∉ (Y.1.powerset.filter (fun S => #S < baseSize k)).image f₀ ∧
      ∀ A : BaseIdx, A.1 ⊆ Y.1 → (ω A).1 ≠ c
  set M := repairBound k
  set N := Nat.choose (targetSize k) repairSlack
  have hM2 : 2 ≤ M := by
    dsimp only [M, repairBound]
    nlinarith
  -- Per-(Y, c) repair failure bound
  have hbad : ∀ idx : TargetIdx,
      Nat.card {ω : Ω_rep // Bad idx ω} * M ^ N ≤ (M - 1) ^ N * Nat.card Ω_rep := by
    rintro ⟨Y, c⟩
    by_cases hcov : c ∈ (Y.1.powerset.filter (fun S => #S < baseSize k)).image f₀
    · have hempty : IsEmpty {ω : Ω_rep // Bad (Y, c) ω} :=
        ⟨fun ⟨_, h⟩ => h.1 hcov⟩
      have : Fintype {ω : Ω_rep // Bad (Y, c) ω} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_mul]
      exact Nat.zero_le _
    · -- Every A₀ ⊆ Y of size baseSize k has c ∈ Missing A₀ ⊆ L A₀
      have hc_mem : ∀ A : BaseIdx, A.1 ⊆ Y.1 → c ∈ L A := by
        intro A hAY
        apply hMissing_sub A
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ c, fun hmem => hcov ?_⟩
        obtain ⟨S, hSmem, hSf⟩ := Finset.mem_image.mp hmem
        rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
        exact Finset.mem_image.mpr
          ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSmem.1.trans hAY), hSmem.2⟩, hSf⟩
      let P : ∀ A : BaseIdx, L A → Prop := fun A x => A.1 ⊆ Y.1 → x.1 ≠ c
      have hcard_bad : Nat.card {ω : Ω_rep // Bad (Y, c) ω} =
          ∏ A : BaseIdx, Nat.card {x : L A // P A x} := by
        have heq : Nat.card {ω : Ω_rep // Bad (Y, c) ω} =
            Nat.card {ω : Ω_rep // ∀ A : BaseIdx, P A (ω A)} := by
          refine Nat.card_congr
            { toFun := fun ⟨ω, h⟩ => ⟨ω, h.2⟩
              invFun := fun ⟨ω, h⟩ => ⟨ω, hcov, h⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, card_pi_subtype]
      have hcard_rep : Nat.card Ω_rep = ∏ A : BaseIdx, #(L A) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        simp_rw [Fintype.card_coe]
      let SubY : Finset BaseIdx := Finset.univ.filter (fun A : BaseIdx => A.1 ⊆ Y.1)
      have hSubY_card : #SubY = N := by
        have hbij : #SubY = #(Y.1.powersetCard (baseSize k)) := by
          refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
          · intro A hA
            have hAY : A.1 ⊆ Y.1 := (Finset.mem_filter.mp hA).2
            exact Finset.mem_powersetCard.mpr ⟨hAY, A.2⟩
          · intro A₁ _ A₂ _ heq
            exact Subtype.ext heq
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            exact ⟨⟨S, hS.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1⟩, rfl⟩
        rw [hbij, Finset.card_powersetCard, Y.2]
        have hsymm := Nat.choose_symm (show baseSize k ≤ targetSize k by
          simp [baseSize, targetSize])
        have hsub : targetSize k - baseSize k = repairSlack := by
          simp [baseSize, targetSize, repairSlack]
        rw [hsub] at hsymm
        exact hsymm.symm
      let wc : BaseIdx → ℕ := fun A => if A ∈ SubY then M else 1
      let wd : BaseIdx → ℕ := fun A => if A ∈ SubY then M - 1 else 1
      have hprod_wc : ∏ A : BaseIdx, wc A = M ^ N := by
        simp only [wc, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hSubY_card]
      have hprod_wd : ∏ A : BaseIdx, wd A = (M - 1) ^ N := by
        simp only [wd, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hSubY_card]
      have hcoord : ∀ A : BaseIdx,
          Nat.card {x : L A // P A x} * wc A ≤ wd A * #(L A) := by
        intro A
        by_cases hA : A ∈ SubY
        · have hAY : A.1 ⊆ Y.1 := (Finset.mem_filter.mp hA).2
          have hcLA : c ∈ L A := hc_mem A hAY
          have hcard_erase : Nat.card {x : L A // P A x} = #(L A) - 1 := by
            have heq : Nat.card {x : L A // P A x} = Nat.card ((L A).erase c) := by
              refine Nat.card_congr
                { toFun := fun ⟨⟨x, hx⟩, hne⟩ => ⟨x, Finset.mem_erase.mpr ⟨hne hAY, hx⟩⟩
                  invFun := fun ⟨x, hx⟩ => ⟨⟨x, Finset.mem_of_mem_erase hx⟩,
                    fun _ => (Finset.mem_erase.mp hx).1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_erase_of_mem hcLA]
          simp only [wc, wd, hA, ↓reduceIte, hcard_erase]
          have h1 := hL_pos A
          have h2 := hL_le A
          have hz : (((#(L A) - 1) * M : ℕ) : ℤ) ≤ (((M - 1) * #(L A) : ℕ) : ℤ) := by
            simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
            nlinarith [show (#(L A) : ℤ) ≤ (M : ℤ) from Nat.cast_le.mpr h2]
          exact_mod_cast hz
        · have hnotAY : ¬ A.1 ⊆ Y.1 := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcard_all : Nat.card {x : L A // P A x} = #(L A) := by
            have heq : Nat.card {x : L A // P A x} = Nat.card (L A) := by
              refine Nat.card_congr
                { toFun := fun ⟨x, _⟩ => x
                  invFun := fun x => ⟨x, fun h => absurd h hnotAY⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
          simp only [wc, wd, hA, ↓reduceIte, mul_one, one_mul]
          exact hcard_all.le
      rw [hcard_bad, hcard_rep, ← hprod_wc, ← hprod_wd, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun A _ => hcoord A)
  -- Index count and strict Bernoulli inequality
  set E := 8 * k * (targetSize k + 1)
  have hTarget_card : Fintype.card TargetIdx ≤ 2 ^ E := by
    have hYcard : Fintype.card {Y : Finset (Ground k) // #Y = targetSize k} =
        Nat.choose (2 ^ (8 * k)) (targetSize k) := by
      have heq : Fintype.card {Y : Finset (Ground k) // #Y = targetSize k} =
          #(Finset.powersetCard (targetSize k) (Finset.univ : Finset (Ground k))) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨Y, hY⟩ => ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY⟩⟩
            invFun := fun ⟨Y, hY⟩ => ⟨Y, (Finset.mem_powersetCard.mp hY).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk1]
    rw [Fintype.card_prod, hYcard, card_ground hk1]
    calc Nat.choose (2 ^ (8 * k)) (targetSize k) * 2 ^ (8 * k)
        ≤ (2 ^ (8 * k)) ^ (targetSize k) * 2 ^ (8 * k) :=
          Nat.mul_le_mul_right _ (choose_le_pow_self _ _)
      _ = 2 ^ (8 * k * targetSize k) * 2 ^ (8 * k) := by rw [← pow_mul]
      _ = 2 ^ E := by
          rw [← pow_add, show 8 * k * targetSize k + 8 * k = E by dsimp only [E]; ring]
  have hstrict : Fintype.card TargetIdx * (M - 1) ^ N < M ^ N := by
    calc Fintype.card TargetIdx * (M - 1) ^ N
        ≤ 2 ^ E * (M - 1) ^ N := Nat.mul_le_mul_right _ hTarget_card
      _ < M ^ N := pow_two_mul_pow_pred_lt_pow hM2 (repair_binomial_bound hk)
  obtain ⟨ω_rep, hω_rep⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  -- Assemble the full coloring f on Ground k
  let f : Finset (Ground k) → Ground k := fun S =>
    if #S < baseSize k then f₀ S
    else if heq : #S = baseSize k then (ω_rep ⟨S, heq⟩).1
    else (0, 0)
  refine ⟨f, fun Y hY => ?_⟩
  ext c
  simp only [Finset.mem_univ, iff_true, Finset.mem_image, Finset.mem_powerset]
  obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hY
  by_cases hcov : c ∈ (Y'.powerset.filter (fun S => #S < baseSize k)).image f₀
  · obtain ⟨S, hSmem, hSf⟩ := Finset.mem_image.mp hcov
    rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
    refine ⟨S, hSmem.1.trans hY'sub, ?_⟩
    simp [f, hSmem.2, hSf]
  · have hnotBad := hω_rep (⟨Y', hY'card⟩, c)
    simp only [Bad, not_and, not_forall, not_not] at hnotBad
    obtain ⟨⟨A₀, hA₀⟩, hAY', hAc⟩ := hnotBad hcov
    refine ⟨A₀, hAY'.trans hY'sub, ?_⟩
    simpa [f, hA₀] using hAc

/-! ### Transport to `Fin (2 ^ (8 * k))` and Disproof of Erdős Problem 624 -/

/-- For every `k ≥ 30`, `ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31)`. -/
theorem existsEventuallySurjective_pow_two {k : ℕ} (hk : 30 ≤ k) :
    ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31) := by
  have hk1 : 1 ≤ k := by omega
  let e : Ground k ≃ Fin (2 ^ (8 * k)) := groundEquiv hk1
  obtain ⟨f, hf⟩ := exists_full_coloring_ground hk
  refine ⟨fun S => e (f (S.map e.symm.toEmbedding)), fun Y hY => ?_⟩
  let Y₀ : Finset (Ground k) := Y.map e.symm.toEmbedding
  have hY₀_card : #Y₀ ≥ targetSize k := by
    rw [Finset.card_map]
    exact hY
  have hcov : Y₀.powerset.image f = Finset.univ := hf Y₀ hY₀_card
  ext y
  simp only [Finset.mem_univ, iff_true, Finset.mem_image, Finset.mem_powerset]
  have hmem : e.symm y ∈ Y₀.powerset.image f := by
    rw [hcov]
    exact Finset.mem_univ _
  obtain ⟨S₀, hS₀mem, hS₀f⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_powerset] at hS₀mem
  let S : Finset (Fin (2 ^ (8 * k))) := S₀.map e.toEmbedding
  have hSsub : S ⊆ Y := by
    intro a ha
    obtain ⟨x, hxS₀, rfl⟩ := Finset.mem_map.mp ha
    have hxY₀ : x ∈ Y₀ := hS₀mem hxS₀
    obtain ⟨b, hbY, hbx⟩ := Finset.mem_map.mp hxY₀
    have : e x = b := by
      have : e.symm b = x := hbx
      rw [← this, Equiv.apply_symm_apply]
    simpa [this] using hbY
  have hSmap : S.map e.symm.toEmbedding = S₀ := by
    ext x
    simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      rw [Equiv.symm_apply_apply] at hzx
      exact hzx ▸ hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  refine ⟨S, hSsub, ?_⟩
  rw [hSmap, hS₀f, Equiv.apply_symm_apply]

/-- Explicit upper bound `H (2 ^ (8 * k)) ≤ 8 * k + 31` for all `k ≥ 30`. -/
theorem H_pow_two_le {k : ℕ} (hk : 30 ≤ k) :
    H (2 ^ (8 * k)) ≤ 8 * k + 31 := by
  have hpos : 0 < 2 ^ (8 * k) := by positivity
  simp only [H, hpos, ↓reduceIte]
  exact Nat.sInf_le (existsEventuallySurjective_pow_two hk)

/-- Disproof of Erdős Problem 624: `H(n) - log₂ n` does NOT diverge to `+∞`, because along the
subsequence `n = 2 ^ (8 * k)` (`k ≥ 30`) we have `H(n) - log₂ n ≤ 31`. -/
theorem erdos_624 :
    ¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop := by
  intro htend
  have hev := Filter.tendsto_atTop.mp htend 32
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let k : ℕ := max 30 N
  have hk30 : 30 ≤ k := le_max_left 30 N
  have hkN : N ≤ k := le_max_right 30 N
  have hn_ge : N ≤ 2 ^ (8 * k) := by
    have hlt : 8 * k < 2 ^ (8 * k) := Nat.lt_two_pow_self
    omega
  have h32 : (32 : ℝ) ≤ (H (2 ^ (8 * k)) : ℝ) - Real.logb 2 ((2 ^ (8 * k) : ℕ) : ℝ) :=
    hN (2 ^ (8 * k)) hn_ge
  have hH_le : (H (2 ^ (8 * k)) : ℝ) ≤ ((8 * k + 31 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (H_pow_two_le hk30)
  have hlog : Real.logb 2 ((2 ^ (8 * k) : ℕ) : ℝ) = ((8 * k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog] at h32
  push_cast at hH_le h32
  linarith

end

#print axioms erdos_624
-- 'Erdos624.erdos_624' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos624
