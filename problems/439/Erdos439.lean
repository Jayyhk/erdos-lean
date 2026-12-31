import Mathlib

namespace Erdos439

/-
# Erdős Problem 439

Is it true that, in any finite colouring of the integers, there must be two integers $x\neq y$ of
the same colour such that $x+y$ is a square? What about a $k$th power?

The answer is **yes**, as Khalfalah and Szemerédi proved. `erdos_439` proves it for every $k\geq 1$,
with $x$ and $y$ positive.

Formalised by Gonzalo Olivares Velázquez in `GurdjieffTrader/lean-aportes`
(`LeanAportes/SquareSums/Solution.lean`, a single module). It is reproduced here with the `module`
and `public` keywords removed. The final theorem `erdos_439` combines upstream's `erdos_439` and
`erdos_439.variants.pow`. No mathematical content is changed.

Declarations that `erdos_439` does not depend on have been removed.
-/
/-! ### Upstream module `LeanAportes/SquareSums/Solution.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Gonzalo Olivares Velázquez.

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

section

/-! The statements `erdos_439` and `erdos_439.variants.pow` are copied verbatim from
google-deepmind/formal-conjectures (commit 51d7a0b5e), FormalConjectures/ErdosProblems/439.lean,
without the `@[category]` attributes. The third one is the theorem of the paper, for every
polynomial and for colourings of all the integers.

* [KhSz06] A. Khalfalah and E. Szemerédi, *On the number of monochromatic solutions of
  $x+y=z^2$*, Combin. Probab. Comput. 15 (2006), pp. 213--227.
* [ESS89] P. Erdős, A. Sárközy and V. T. Sós, *On a conjecture of Roth and some related
  problems. I*, Irregularities of Partitions (1989), pp. 47--59.
-/

open _root_.Finset

namespace SumPoly

/-- `e x = exp (2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_int (a : ℤ) : e a = 1 := by
  rw [e, Complex.exp_eq_one_iff]
  exact ⟨a, by push_cast; ring⟩

theorem e_add_int (x : ℝ) (a : ℤ) : e (x + a) = e x := by rw [e_add, e_int, mul_one]

theorem e_eq_one_iff {x : ℝ} : e x = 1 ↔ ∃ a : ℤ, x = a := by
  constructor
  · intro h
    rw [e, Complex.exp_eq_one_iff] at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ?_⟩
    have h1 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
      rw [ha]; push_cast; ring
    have h2 := mul_right_cancel₀ Complex.I_ne_zero h1
    have h3 : 2 * Real.pi * x = 2 * Real.pi * a := by exact_mod_cast h2
    exact mul_left_cancel₀ (by positivity) h3
  · rintro ⟨a, rfl⟩
    exact e_int a

theorem e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring

theorem conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  rw [e, e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  rw [e, mul_comm, h, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 7 * |x| := by
  rw [norm_e_sub_one]
  have h1 : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have h2 := Real.pi_lt_d2
  nlinarith [abs_nonneg x]

theorem norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 7 * |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by rw [mul_sub, ← e_add]; congr 2 <;> ring
  rw [h, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le _

/-- A geometric sum with ratio `e α` is large only if `α` is close to an integer. -/
theorem near_of_geom {α ε : ℝ} {H : ℕ} (hε : 0 < ε) (hH : 0 < H)
    (h : ε * H ≤ ‖∑ s ∈ range H, e (α * s)‖) : ∃ a : ℤ, |α - a| ≤ 1 / (ε * H) := by
  refine ⟨round α, ?_⟩
  set δ := α - round α with hδ
  have hδ2 : |δ| ≤ 1 / 2 := abs_sub_round α
  have h1 : ∑ s ∈ range H, e (α * s) = ∑ s ∈ range H, e δ ^ s := by
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← e_nat_mul, ← e_add_int (s * δ) (s * round α)]
    congr 1
    rw [hδ]; push_cast; ring
  have h2 : ‖∑ s ∈ range H, e δ ^ s‖ * ‖e δ - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc _ ≤ ‖e δ ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  have h3 : 4 * |δ| ≤ ‖e δ - 1‖ := by
    rw [norm_e_sub_one]
    have h4 := Real.mul_abs_le_abs_sin (x := Real.pi * δ) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos] at h4
    have h5 : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp
    linarith
  rw [h1] at h
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  rw [le_div_iff₀ (by positivity)]
  have h6 : ε * H * (4 * |δ|) ≤ 2 := le_trans (mul_le_mul h h3 (by positivity) (norm_nonneg _)) h2
  nlinarith [abs_nonneg δ]

/-- Van der Corput's inequality in its simplest form. -/
theorem vdc (φ : ℕ → ℝ) (H : ℕ) : ‖∑ s ∈ range H, e (φ s)‖ ^ 2 ≤
    2 * ∑ h ∈ range H, ‖∑ s ∈ range (H - h), e (φ (s + h) - φ s)‖ := by
  have h1 : ‖∑ s ∈ range H, e (φ s)‖ ^ 2 ≤
      2 * (∑ m ∈ range H, ∑ h ∈ range (m + 1), e (φ (m - h + h) - φ (m - h))).re := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [sum_range_succ, sum_range_succ _ H, Complex.add_re, Complex.sq_norm, Complex.normSq_add,
        ← Complex.sq_norm, ← Complex.sq_norm, norm_e]
      have h2 : ∑ h ∈ range (H + 1), e (φ (H - h + h) - φ (H - h)) =
          (∑ s ∈ range H, e (φ H - φ s)) + 1 := by
        rw [sum_range_succ', ← sum_range_reflect (fun s ↦ e (φ H - φ s))]
        congr 1
        · refine sum_congr rfl fun j hj ↦ ?_
          have := mem_range.1 hj
          rw [show H - (j + 1) + (j + 1) = H by omega, show H - (j + 1) = H - 1 - j by omega]
        · simp only [Nat.sub_zero, add_zero, sub_self, e_zero]
      have h3 : ((∑ s ∈ range H, e (φ s)) * (starRingEnd ℂ) (e (φ H))).re =
          (∑ s ∈ range H, e (φ H - φ s)).re := by
        rw [sum_mul, Complex.re_sum, Complex.re_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [conj_e, ← e_add, ← Complex.conj_re, conj_e]
        congr 2
        ring
      rw [h2, h3, Complex.add_re, Complex.one_re]
      linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [sum_range_diag_flip H fun h s ↦ e (φ (s + h) - φ s)]
  refine (Complex.re_le_norm _).trans (norm_sum_le _ _)

/-- `Deg d α φ`: the function `φ` is a polynomial of degree at most `d` whose coefficient of degree
`d` is `α / d!`, expressed through differences. -/
def Deg : ℕ → ℝ → (ℕ → ℝ) → Prop
  | 0, α, φ => ∀ s, φ s = α
  | d + 1, α, φ => ∀ h : ℕ, Deg d (h * α) fun s ↦ φ (s + h) - φ s

/-- Two elements of a dense set of integers at a bounded distance. -/
theorem exists_close {S : Finset ℕ} {H g : ℕ} (hS : S ⊆ range H) (hg : 0 < g)
    (h : H < g * (#S - 1)) : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b < a + g := by
  have h1 : #(range (H / g + 1)) < #S := by
    rw [card_range]
    exact Nat.add_lt_of_lt_sub (Nat.div_lt_of_lt_mul h)
  obtain ⟨a, ha, b, hb, hab, h2⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := fun x ↦ x / g) h1
    fun x hx ↦ by
      have := mem_range.1 (hS hx)
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right this.le)))
  have h3 : ∀ x y : ℕ, x / g = y / g → y < x + g := fun x y hxy ↦ by
    have e1 := Nat.div_add_mod x g
    have e2 := Nat.div_add_mod y g
    have e3 := Nat.mod_lt y hg
    rw [hxy] at e1
    omega
  rcases lt_or_gt_of_ne hab with h4 | h4
  · exact ⟨a, ha, b, hb, h4, h3 a b h2⟩
  · exact ⟨b, hb, a, ha, h4, h3 b a h2.symm⟩

/-- Two elements of a dense set of integers that are congruent modulo `q`, far apart, and in the
same interval of length `L`. -/
theorem exists_far {S : Finset ℕ} {H q L M m : ℕ} (hS : S ⊆ range H) (hq : 0 < q) (hL : 0 < L)
    (hM : H ≤ M * L) (h : M * q * (m + 1) < #S) :
    ∃ a ∈ S, ∃ j, m ≤ j ∧ a + q * j ∈ S ∧ q * j < L := by
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun x : ℕ ↦ (x / L, x % q)) (t := range M ×ˢ range q) (s := S) (n := m + 1)
    (fun x hx ↦ by
      have := mem_range.1 (hS hx)
      exact mem_product.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)),
        mem_range.2 (Nat.mod_lt _ hq)⟩)
    (by rwa [card_product, card_range, card_range])
  set T := {x ∈ S | (x / L, x % q) = y} with hT
  have hne : T.Nonempty := card_pos.1 (by omega)
  have ha := T.min'_mem hne
  have hb := T.max'_mem hne
  set a := T.min' hne
  set b := T.max' hne
  have key : ∀ x ∈ T, a + q * ((x - a) / q) = x := fun x hx ↦ by
    have h1 : a ≤ x := T.min'_le x hx
    have h2 : a % q = x % q := by
      have e1 := (mem_filter.1 ha).2
      have e2 := (mem_filter.1 hx).2
      exact (Prod.ext_iff.1 (e1.trans e2.symm)).2
    have h3 : q ∣ x - a := (Nat.modEq_iff_dvd' h1).1 h2
    rw [Nat.mul_div_cancel' h3]
    omega
  refine ⟨a, (mem_filter.1 ha).1, (b - a) / q, ?_, ?_, ?_⟩
  · have h1 : #T ≤ #(range ((b - a) / q + 1)) := by
      refine card_le_card_of_injOn (fun x ↦ (x - a) / q) (fun x hx ↦ ?_) fun x hx z hz hxz ↦ ?_
      · refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
        have := T.le_max' x hx
        omega
      · rw [← key x hx, ← key z hz]
        simp only at hxz
        rw [hxz]
    rw [card_range] at h1
    omega
  · rw [key b hb]
    exact (mem_filter.1 hb).1
  · have h1 := key b hb
    have h2 : a / L = b / L := by
      have e1 := (mem_filter.1 ha).2
      have e2 := (mem_filter.1 hb).2
      exact (Prod.ext_iff.1 (e1.trans e2.symm)).1
    have e1 := Nat.div_add_mod a L
    have e2 := Nat.div_add_mod b L
    have e3 := Nat.mod_lt b hL
    rw [h2] at e1
    omega

theorem vinogradov_aux {β δ : ℝ} {a₁ a₂ b₁ b₂ : ℤ} {u v x q j : ℕ} (hq : v = u + q)
    (h1 : |u * β - a₁| ≤ δ) (h2 : |v * β - a₂| ≤ δ) (h3 : |x * β - b₁| ≤ δ)
    (h4 : |(x + q * j : ℕ) * β - b₂| ≤ δ) (h5 : 2 * δ * (j + 1) < 1) :
    j * |q * β - (a₂ - a₁ : ℤ)| ≤ 2 * δ := by
  have e1 : |q * β - (a₂ - a₁ : ℤ)| ≤ 2 * δ := by
    have h6 : q * β - (a₂ - a₁ : ℤ) = (v * β - a₂) - (u * β - a₁) := by rw [hq]; push_cast; ring
    rw [h6]
    exact (abs_sub _ _).trans (by linarith)
  have e2 : |j * (q * β - (a₂ - a₁ : ℤ)) - (b₂ - b₁ - j * (a₂ - a₁) : ℤ)| ≤ 2 * δ := by
    have h6 : j * (q * β - (a₂ - a₁ : ℤ)) - (b₂ - b₁ - j * (a₂ - a₁) : ℤ) =
        ((x + q * j : ℕ) * β - b₂) - (x * β - b₁) := by push_cast; ring
    rw [h6]
    exact (abs_sub _ _).trans (by linarith)
  have e3 : |j * (q * β - (a₂ - a₁ : ℤ))| ≤ j * (2 * δ) := by
    rw [abs_mul, Nat.abs_cast]; gcongr
  have e4 : b₂ - b₁ - j * (a₂ - a₁) = 0 := by
    have h6 : |((b₂ - b₁ - j * (a₂ - a₁) : ℤ) : ℝ)| < 1 := by
      have h7 := abs_sub_abs_le_abs_sub ((b₂ - b₁ - j * (a₂ - a₁) : ℤ) : ℝ)
        (j * (q * β - (a₂ - a₁ : ℤ)))
      rw [abs_sub_comm] at h7
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rwa [e4, Int.cast_zero, sub_zero, abs_mul, Nat.abs_cast] at e2

/-- If `h * β` is very close to an integer for many `h < H`, then a bounded multiple of `β` is even
closer to an integer. -/
theorem vinogradov {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (K d : ℕ) (hd : 1 ≤ d) : ∃ C : ℕ, ∀ H : ℕ,
    1 ≤ H → ∀ (β : ℝ) (S : Finset ℕ), S ⊆ range H → c * H ≤ #S →
    (∀ h ∈ S, ∃ a : ℤ, |h * β - a| ≤ K / (H : ℝ) ^ d) →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ C ∧ ∃ a : ℤ, |q * β - a| ≤ C / (H : ℝ) ^ (d + 1) := by
  obtain ⟨g, hg3⟩ := exists_nat_ge (3 / c)
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * K + 8 := ⟨_, rfl⟩
  have hg0' : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg3
  have hg0 : 0 < g := by exact_mod_cast hg0'
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hMK : (M : ℝ) = 8 * K + 8 := by rw [hM]; push_cast; ring
  have hM0 : 0 < M := by omega
  have hM0' : (8 : ℝ) ≤ M := by linarith
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  obtain ⟨H₀, hH₀⟩ := exists_nat_ge (4 * M * g / c)
  obtain ⟨C₁, hC₁⟩ := exists_nat_ge (8 * K * M * g / c)
  refine ⟨C₁ + g + H₀ ^ (d + 1) + 1, fun H hH β S hS hcard hnear ↦ ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hC₁0 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  rcases le_total H H₀ with hsmall | hlarge
  · refine ⟨1, le_rfl, by omega, round β, ?_⟩
    have h1 := abs_sub_round β
    have h2 : (H : ℝ) ^ (d + 1) ≤ (H₀ : ℝ) ^ (d + 1) := by gcongr
    have h3 : 1 ≤ ((C₁ + g + H₀ ^ (d + 1) + 1 : ℕ) : ℝ) / (H : ℝ) ^ (d + 1) := by
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith
    rw [Nat.cast_one, one_mul]
    linarith
  have hHl : 4 * M * g / c ≤ H := hH₀.trans (by exact_mod_cast hlarge)
  rw [div_le_iff₀ hc] at hHl
  have hHc : (H : ℝ) * c ≤ H := mul_le_of_le_one_right (by linarith) hc1
  have hHM : 4 * (M : ℝ) ≤ H := by
    have : 4 * (M : ℝ) * 1 ≤ 4 * M * g := by gcongr
    linarith
  have hHg : 4 * (g : ℝ) ≤ H := by
    have : 4 * 1 * (g : ℝ) ≤ 4 * M * g := by gcongr; linarith
    linarith
  -- a small multiplier
  obtain ⟨u, hu, v, hv, huv, hvu⟩ := exists_close (g := g) hS hg0 (by
    have h1 : (3 : ℝ) ≤ g * c := by rwa [div_le_iff₀ hc] at hg3
    have h2 : (3 : ℝ) * H ≤ g * #S := by
      calc (3 : ℝ) * H ≤ g * c * H := by gcongr
        _ = g * (c * H) := by ring
        _ ≤ _ := by gcongr
    have h4 : 3 * H ≤ g * #S := by exact_mod_cast h2
    have h5 : 4 * g ≤ H := by exact_mod_cast hHg
    rw [Nat.mul_sub, mul_one]
    omega)
  obtain ⟨q, rfl⟩ : ∃ q, v = u + q := ⟨v - u, by omega⟩
  have hq0 : 0 < q := by omega
  have hqg : q < g := by omega
  have hMg0 : (0 : ℝ) < M * g := by positivity
  -- a large multiple
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊c * H / (2 * M * g)⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) * (2 * M * g) ≤ c * H := by
    rw [← le_div_iff₀ (by positivity), hm]; exact Nat.floor_le (by positivity)
  have hm3 : c * H / (4 * M * g) ≤ m := by
    have h0 : c * H / (2 * M * g) < m + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
    have h1 : 1 ≤ c * H / (4 * M * g) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : c * H / (2 * M * g) = 2 * (c * H / (4 * M * g)) := by field_simp; norm_num
    linarith
  have hfar : M * q * (m + 1) < #S := by
    have h1 : ((M * q * (m + 1) : ℕ) : ℝ) < #S := by
      have h2 : (q : ℝ) < g := by exact_mod_cast hqg
      push_cast
      calc (M : ℝ) * q * (m + 1) < M * g * (m + 1) := by gcongr
        _ ≤ c * H := by nlinarith only [hm1, hHl, hMg0]
        _ ≤ #S := hcard
    exact_mod_cast h1
  obtain ⟨x, hx, j, hmj, hxj, hjL⟩ := exists_far hS hq0 (Nat.succ_pos (H / M))
    (Nat.lt_mul_div_succ H hM0).le hfar
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = K / (H : ℝ) ^ d := ⟨_, rfl⟩
  rw [← hδ] at hnear
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδH : δ * H ≤ K := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (H : ℝ) ≤ (H : ℝ) ^ d := le_self_pow₀ hH' (by omega)
    gcongr
  obtain ⟨a₁, ha₁⟩ := hnear u hu
  obtain ⟨a₂, ha₂⟩ := hnear _ hv
  obtain ⟨b₁, hb₁⟩ := hnear x hx
  obtain ⟨b₂, hb₂⟩ := hnear _ hxj
  have hjδ : 2 * δ * (j + 1) < 1 := by
    have h1 : (j : ℝ) ≤ H / M + 1 := by
      have h2 : j ≤ H / M + 1 := (Nat.le_mul_of_pos_left j hq0).trans hjL.le
      calc (j : ℝ) ≤ ((H / M + 1 : ℕ) : ℝ) := by exact_mod_cast h2
        _ ≤ H / M + 1 := by push_cast; gcongr; exact Nat.cast_div_le
    have h3 : (H : ℝ) / M * δ ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h4 : δ ≤ 1 / 32 := by
      have h5 : δ * (32 * K) ≤ δ * H := by gcongr; linarith
      have h6 : δ * 32 ≤ δ * H := by gcongr; linarith
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, Nat.cast_zero, zero_div] at hδ
        rw [hδ]; norm_num
      · have h7 : (1 : ℝ) ≤ K := by exact_mod_cast h
        have h8 : δ * 32 * K ≤ 1 * K := by linarith
        linarith [le_of_mul_le_mul_right h8 (by linarith)]
    calc 2 * δ * (j + 1) ≤ 2 * δ * (H / M + 1 + 1) := by gcongr
      _ = 2 * (H / M * δ) + 4 * δ := by ring
      _ < 1 := by linarith
  have hj1 := vinogradov_aux rfl ha₁ ha₂ hb₁ hb₂ hjδ
  refine ⟨q, hq0, by omega, a₂ - a₁, ?_⟩
  generalize |(q : ℝ) * β - (a₂ - a₁ : ℤ)| = τ at hj1 ⊢
  have hjm : c * H / (4 * M * g) ≤ j := hm3.trans (by exact_mod_cast hmj)
  rcases lt_or_ge τ 0 with hτ | hτ
  · exact hτ.le.trans (by positivity)
  have h1 : c * H / (4 * M * g) * τ ≤ 2 * δ := le_trans (by gcongr) hj1
  have h2 : τ * (H : ℝ) ^ (d + 1) ≤ 8 * K * M * g / c := by
    rw [le_div_iff₀ hc]
    have h3 : c * H / (4 * M * g) * τ * (4 * M * g) = c * H * τ := by field_simp
    have h4 : δ * (H : ℝ) ^ d = K := by rw [hδ]; field_simp
    calc τ * (H : ℝ) ^ (d + 1) * c = c * H * τ * (H : ℝ) ^ d := by ring
      _ = c * H / (4 * M * g) * τ * (4 * M * g) * (H : ℝ) ^ d := by rw [h3]
      _ ≤ 2 * δ * (4 * M * g) * (H : ℝ) ^ d := by gcongr
      _ = 8 * M * g * (δ * (H : ℝ) ^ d) := by ring
      _ = _ := by rw [h4]; ring
  rw [le_div_iff₀ (by positivity)]
  push_cast
  have h5 : (0 : ℝ) ≤ (H₀ : ℝ) ^ (d + 1) := by positivity
  linarith

/-- Weyl's inequality, in the inverse form: if the exponential sum of a polynomial of degree at most
`d` is large, then a bounded multiple of its leading coefficient is close to an integer. The
constant depends only on `d` and `ε`. -/
theorem weyl (d : ℕ) : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ (α : ℝ) (φ : ℕ → ℝ),
    Deg (d + 1) α φ → ε * H ≤ ‖∑ s ∈ range H, e (φ s)‖ →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ C ∧ ∃ a : ℤ, |q * α - a| ≤ C / (H : ℝ) ^ (d + 1) := by
  induction d with
  | zero =>
    intro ε hε hε1
    refine ⟨⌈1 / ε⌉₊, fun H hH α φ hφ h ↦ ?_⟩
    have h1 : ∀ s, φ s = φ 0 + α * s := fun s ↦ by
      have := hφ s 0
      simp only [zero_add] at this
      linarith
    have h2 : ‖∑ s ∈ range H, e (φ s)‖ = ‖∑ s ∈ range H, e (α * s)‖ := by
      rw [sum_congr rfl fun s _ ↦ show e (φ s) = e (φ 0) * e (α * s) by rw [h1, e_add],
        ← mul_sum, norm_mul, norm_e, one_mul]
    rw [h2] at h
    obtain ⟨a, ha⟩ := near_of_geom hε hH h
    have h3 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    refine ⟨1, le_rfl, Nat.ceil_pos.2 (by positivity), a, ?_⟩
    rw [Nat.cast_one, one_mul, zero_add, pow_one]
    refine ha.trans ?_
    rw [← div_div]
    gcongr
  | succ d ih =>
    intro ε hε hε1
    set ε' := ε ^ 2 / 4 with hε'
    have hε0 : 0 < ε' := by positivity
    have hε2 : ε' ≤ 1 := by rw [hε']; nlinarith
    obtain ⟨C₁, hC₁⟩ := ih ε' hε0 hε2
    set N := C₁.factorial with hN
    have hN0 : 0 < N := Nat.factorial_pos _
    set K := ⌈N * C₁ / ε' ^ (d + 1)⌉₊ with hK
    have hK' : N * C₁ / ε' ^ (d + 1) ≤ K := Nat.le_ceil _
    obtain ⟨C₂, hC₂⟩ := vinogradov hε0 hε2 K (d + 1) (by omega)
    refine ⟨C₂ * N, fun H hH α φ hφ h ↦ ?_⟩
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    set f : ℕ → ℝ := fun h ↦ ‖∑ s ∈ range (H - h), e (φ (s + h) - φ s)‖ with hf
    have hf1 : ∀ h, f h ≤ ((H - h : ℕ) : ℝ) := fun h ↦ by
      refine (norm_sum_le _ _).trans ?_
      simp
    have h1 : (ε * H) ^ 2 ≤ 2 * ∑ h ∈ range H, f h := le_trans (by gcongr) (vdc φ H)
    set S := {h ∈ range H | ε' * H ≤ f h} with hS
    have h2 : ∑ h ∈ range H, f h ≤ #S * H + H * (ε' * H) := by
      rw [← sum_filter_add_sum_filter_not (range H) fun h ↦ ε' * H ≤ f h]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun h _ ↦ (hf1 h).trans ?_
        exact_mod_cast Nat.sub_le _ _
      · refine (sum_le_card_nsmul _ _ (ε' * H) fun h hh ↦
          (not_le.1 (mem_filter.1 hh).2).le).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact (card_filter_le _ _).trans (card_range H).le
    have h3 : ε' * H ≤ #S := by
      have h4 : (ε * H) ^ 2 = 4 * ε' * H * H := by rw [hε']; ring
      have h5 : ε' * H * H ≤ #S * H := by nlinarith
      exact le_of_mul_le_mul_right h5 (by linarith)
    obtain ⟨q, hq1, hq2, a, ha⟩ := hC₂ H hH (N * α) S (filter_subset _ _) h3 fun h hh ↦ by
      obtain ⟨hh1, hh2⟩ := mem_filter.1 hh
      have h4 : ε' * H ≤ ((H - h : ℕ) : ℝ) := hh2.trans (hf1 h)
      have h5 : 0 < ε' * H := by positivity
      have h6 : 1 ≤ H - h := by
        have := mem_range.1 hh1
        omega
      obtain ⟨q, hq1, hq2, a, ha⟩ := hC₁ (H - h) h6 (h * α) _ (hφ h) (le_trans (by
        gcongr; exact Nat.sub_le _ _) hh2)
      obtain ⟨r, hr⟩ : q ∣ N := Nat.dvd_factorial hq1 hq2
      refine ⟨r * a, ?_⟩
      have h7 : (N : ℝ) = q * r := by exact_mod_cast hr
      have h8 : r ≤ N := Nat.le_of_dvd hN0 ⟨q, by rw [hr, mul_comm]⟩
      have h9 : h * (N * α) - ((r * a : ℤ) : ℝ) = r * (q * (h * α) - a) := by
        rw [h7]; push_cast; ring
      rw [h9, abs_mul, Nat.abs_cast]
      calc (r : ℝ) * |q * (h * α) - a| ≤ N * (C₁ / ((H - h : ℕ) : ℝ) ^ (d + 1)) := by gcongr
        _ ≤ N * (C₁ / (ε' * H) ^ (d + 1)) := by gcongr
        _ = N * C₁ / ε' ^ (d + 1) / (H : ℝ) ^ (d + 1) := by rw [mul_pow]; field_simp
        _ ≤ _ := by gcongr
    refine ⟨q * N, Nat.mul_pos hq1 hN0, Nat.mul_le_mul_right _ hq2, a, ?_⟩
    have h4 : ((q * N : ℕ) : ℝ) * α = q * (N * α) := by push_cast; ring
    rw [h4]
    refine ha.trans ?_
    gcongr
    exact Nat.le_mul_of_pos_right _ hN0

theorem sum_e_eq_zero {θ : ℝ} {T : ℕ} (h1 : e θ ≠ 1) (h2 : e (T * θ) = 1) :
    ∑ j ∈ range T, e (j * θ) = 0 := by
  simp_rw [e_nat_mul]
  rw [geom_sum_eq h1, ← e_nat_mul, h2, sub_self, zero_div]

theorem orth {T x y : ℕ} (hx : x < T) (hy : y < T) :
    ∑ j ∈ range T, e (j * (((x : ℝ) - y) / T)) = if x = y then (T : ℂ) else 0 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_le x).trans_lt hx
  split_ifs with h
  · simp [h, e_zero]
  · refine sum_e_eq_zero ?_ ?_
    · rw [Ne, e_eq_one_iff]
      rintro ⟨a, ha⟩
      rw [div_eq_iff hT.ne'] at ha
      have h1 : (x : ℤ) - y = a * T := by exact_mod_cast ha
      have h2 : |a * (T : ℤ)| < T := by rw [← h1, abs_lt]; omega
      rw [abs_mul, Nat.abs_cast] at h2
      have h3 : |a| < 1 := by
        by_contra hc
        have : (T : ℤ) ≤ |a| * T := le_mul_of_one_le_left (by positivity) (not_lt.1 hc)
        omega
      rw [Int.abs_lt_one_iff.1 h3, zero_mul] at h1
      omega
    · rw [mul_div_cancel₀ _ hT.ne']
      exact_mod_cast e_int ((x : ℤ) - y)

/-- The Fourier transform of a finite set. -/
noncomputable def hat (A : Finset ℕ) (T j : ℕ) : ℂ := ∑ u ∈ A, e (-(j / T * u))

theorem parseval {A : Finset ℕ} {T : ℕ} (hA : ∀ u ∈ A, u < T) :
    ∑ j ∈ range T, ‖hat A T j‖ ^ 2 = T * #A := by
  have h : ∑ j ∈ range T, ((‖hat A T j‖ ^ 2 : ℝ) : ℂ) = (T : ℂ) * #A := by
    calc _ = ∑ j ∈ range T, ∑ u ∈ A, ∑ v ∈ A, e (j * (((v : ℝ) - u) / T)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hat, map_sum, sum_mul_sum]
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
          rw [conj_e, ← e_add]
          congr 1
          ring
      _ = ∑ u ∈ A, ∑ v ∈ A, if v = u then (T : ℂ) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun u hu ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun v hv ↦ orth (hA v hv) (hA u hu)
      _ = _ := by
          rw [sum_congr rfl fun u hu ↦ by rw [sum_ite_eq' A u, ite_eq_left hu], sum_const, nsmul_eq_mul,
            mul_comm]
  exact_mod_cast h

theorem count_eq {ι : Type*} (A : Finset ℕ) (I : Finset ι) (r : ι → ℕ) {T : ℕ}
    (hA : ∀ u ∈ A, ∀ v ∈ A, u + v < T) (hr : ∀ i ∈ I, r i < T) :
    ∑ j ∈ range T, (∑ i ∈ I, e (j / T * r i)) * hat A T j ^ 2 =
      T * ∑ u ∈ A, ∑ v ∈ A, (#{i ∈ I | r i = u + v} : ℂ) := by
  calc _ = ∑ j ∈ range T, ∑ u ∈ A, ∑ v ∈ A, ∑ i ∈ I,
        e (j * (((r i : ℝ) - (u + v : ℕ)) / T)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sq, hat, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← e_add, ← e_add]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun u hu ↦ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v hv ↦ ?_
        rw [sum_comm, sum_congr rfl fun i hi ↦ orth (hr i hi) (hA u hu v hv), ← sum_filter,
          sum_const, nsmul_eq_mul, mul_comm]

/-- If the values of `p`, with weight `W`, have almost the Fourier transform of an interval, then
the number of representations of these values as sums of two elements of `A` is almost what it
would be for the interval. -/
theorem bilinear (A : Finset ℕ) (p : ℕ → ℕ) (H a b : ℕ) (W B : ℝ)
    (hA : ∀ u ∈ A, ∀ v ∈ A, a ≤ u + v ∧ u + v < b)
    (hB : ∀ θ : ℝ, ‖W * ∑ s ∈ range H, e (θ * p s) - ∑ n ∈ Ico a b, e (θ * n)‖ ≤ B) :
    |W * ∑ u ∈ A, ∑ v ∈ A, (#{s ∈ range H | p s = u + v} : ℝ) - #A ^ 2| ≤ B * #A := by
  set T := b + ∑ s ∈ range H, p s + ∑ u ∈ A, u + 1 with hT
  have hT0 : (0 : ℝ) < T := by positivity
  have h1 : ∀ s ∈ range H, p s < T := fun s hs ↦ by
    have := single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) hs
    omega
  have h2 : ∀ u ∈ A, u < T := fun u hu ↦ by
    have := single_le_sum (f := fun u : ℕ ↦ u) (fun _ _ ↦ Nat.zero_le _) hu
    omega
  have h3 : ∀ u ∈ A, ∀ v ∈ A, u + v < T := fun u hu v hv ↦ by have := hA u hu v hv; omega
  have h4 : ∀ n ∈ Ico a b, n < T := fun n hn ↦ by have := mem_Ico.1 hn; omega
  have e1 := count_eq A (range H) p h3 h1
  have e2 := count_eq A (Ico a b) (fun n ↦ n) h3 h4
  have e3 : ∑ u ∈ A, ∑ v ∈ A, (#{n ∈ Ico a b | n = u + v} : ℂ) = (#A : ℂ) ^ 2 := by
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ by
      rw [filter_eq', ite_eq_left (mem_Ico.2 (hA u hu v hv)), card_singleton, Nat.cast_one]]
    simp [sq]
  rw [e3] at e2
  set X : ℝ := W * ∑ u ∈ A, ∑ v ∈ A, (#{s ∈ range H | p s = u + v} : ℝ) - #A ^ 2 with hX
  have e4 : (T : ℂ) * (X : ℂ) = ∑ j ∈ range T, (W * ∑ s ∈ range H, e (j / T * p s) -
      ∑ n ∈ Ico a b, e (j / T * n)) * hat A T j ^ 2 := by
    simp_rw [sub_mul, mul_assoc]
    rw [sum_sub_distrib, ← mul_sum, e1, e2, hX]
    push_cast
    ring
  have e5 : T * |X| ≤ T * (B * #A) := by
    calc T * |X| = ‖(T : ℂ) * (X : ℂ)‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ range T, B * ‖hat A T j‖ ^ 2 := by
          rw [e4]
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, norm_pow]
          gcongr
          exact hB _
      _ = _ := by rw [← mul_sum, parseval h2]; ring
  exact le_of_mul_le_mul_left e5 hT0

/-- A sum over a window is small if the sum over each block of length `N` is small. -/
theorem norm_sum_blocks {f : ℕ → ℂ} (hf : ∀ s, ‖f s‖ ≤ 1) {H N : ℕ} (hN : 0 < N) {δ : ℝ}
    (h : ∀ t, t + N ≤ H → ‖∑ s ∈ range N, f (t + s)‖ ≤ δ) :
    ‖∑ s ∈ range H, f s‖ ≤ (H / N : ℕ) * δ + N := by
  have h1 : ∀ k, N * k ≤ H → ‖∑ s ∈ range (N * k), f s‖ ≤ k * δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [mul_add, mul_one] at hk ⊢
      rw [sum_range_add]
      refine (norm_add_le _ _).trans ?_
      have := ih (by omega)
      have := h (N * k) hk
      push_cast
      linarith
  have h2 : H = N * (H / N) + H % N := (Nat.div_add_mod H N).symm
  conv_lhs => rw [h2, sum_range_add]
  refine (norm_add_le _ _).trans (add_le_add (h1 _ (Nat.mul_div_le H N)) ?_)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun s _ ↦ hf _).trans ?_)
  rw [card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.mod_lt H hN).le

/-- A complete exponential sum over a permutation of the residues modulo `N` vanishes. -/
theorem complete_sum {N : ℕ} (hN : 0 < N) {a : ℤ} (ha : ¬ (N : ℤ) ∣ a) (p : ℕ → ℕ)
    (hp : ∀ s < N, ∀ t < N, (N : ℤ) ∣ p s - p t → s = t) :
    ∑ s ∈ range N, e (a / N * p s) = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (range N).image (fun s ↦ p s % N) = range N := by
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (Nat.mod_lt _ hN)
    · rw [card_image_of_injOn]
      intro s hs t ht hst
      refine hp s (mem_range.1 hs) t (mem_range.1 ht) ?_
      exact Nat.modEq_iff_dvd.1 (Eq.symm hst)
  have h2 : ∀ s, e (a / N * p s) = e ((p s % N : ℕ) * (a / N)) := fun s ↦ by
    rw [← e_add_int ((p s % N : ℕ) * (a / N)) (a * (p s / N : ℕ))]
    congr 1
    have h3 : (p s : ℝ) = N * (p s / N : ℕ) + (p s % N : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (p s) N).symm
    generalize p s / N = k at h3 ⊢
    generalize p s % N = m at h3 ⊢
    rw [h3]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun s _ ↦ h2 s]
  have h4 : Set.InjOn (fun s ↦ p s % N) (range N) := card_image_iff.1 (by rw [h1])
  rw [← sum_image (f := fun x : ℕ ↦ e (x * (a / N))) h4, h1]
  refine sum_e_eq_zero ?_ ?_
  · rw [Ne, e_eq_one_iff]
    rintro ⟨b, hb⟩
    rw [div_eq_iff hN'.ne'] at hb
    exact ha ⟨b, by rw [mul_comm]; exact_mod_cast hb⟩
  · rw [mul_div_cancel₀ _ hN'.ne', e_int]

/-- The main estimate: the values `p 0, ..., p (H - 1)`, with weight `W`, have almost the Fourier
transform of the interval from `p 0` to `p H`. -/
theorem sup_bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C : ℕ, ∀ D : ℕ, 0 < D → ∃ K : ℕ,
    ∀ (p : ℕ → ℕ) (H : ℕ) (W : ℝ), 0 < W → K ≤ H → K * W ≤ (H : ℝ) ^ (d + 1) → 0 < H →
    (∀ θ : ℝ, Deg (d + 1) (D * θ) fun s ↦ θ * p s) →
    (∀ q, 0 < q → q ≤ C → ∀ t, ∀ s < q * D, ∀ s' < q * D,
      ((q * D : ℕ) : ℤ) ∣ p (t + s) - p (t + s') → s = s') →
    (∀ s < H, p s ≤ p (s + 1) ∧ W ≤ (p (s + 1) : ℝ) - p s ∧
      (p (s + 1) : ℝ) - p s ≤ (1 + ε / 2) * W) →
    ∀ θ : ℝ, ‖W * ∑ s ∈ range H, e (θ * p s) - ∑ n ∈ Ico (p 0) (p H), e (θ * n)‖ ≤
      ε * (W * H) := by
  obtain ⟨C, hC⟩ := weyl d (ε / 2) (by positivity) (by linarith)
  refine ⟨C, fun D hD ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (56 * C / ε + 56 * C ^ 2 * D / ε + (4 * C * D / ε + 1) +
    224 / ε ^ 2)
  have hK1 : 56 * C / ε ≤ K := le_trans (by
    have : 0 ≤ 56 * C ^ 2 * D / ε + (4 * C * D / ε + 1) + 224 / ε ^ 2 := by positivity
    linarith) hK
  have hK2 : 56 * C ^ 2 * D / ε ≤ K := le_trans (by
    have : 0 ≤ 56 * C / ε + (4 * C * D / ε + 1) + 224 / ε ^ 2 := by positivity
    linarith) hK
  have hK3 : 4 * C * D / ε + 1 ≤ K := le_trans (by
    have : 0 ≤ 56 * C / ε + 56 * C ^ 2 * D / ε + 224 / ε ^ 2 := by positivity
    linarith) hK
  have hK4 : 224 / ε ^ 2 ≤ K := le_trans (by
    have : 0 ≤ 56 * C / ε + 56 * C ^ 2 * D / ε + (4 * C * D / ε + 1) := by positivity
    linarith) hK
  clear hK
  refine ⟨K, fun p H W hW hKH hKW hH hdeg hinj hgap θ ↦ ?_⟩
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hKH' : (K : ℝ) ≤ H := by exact_mod_cast hKH
  have hmono : ∀ s ≤ H, ∀ t ≤ s, p t ≤ p s := by
    intro s
    induction s with
    | zero => intro _ t ht; rw [Nat.le_zero.1 ht]
    | succ s ih =>
      intro hs t ht
      rcases Nat.le_succ_iff.1 ht with h | h
      · exact (ih (by omega) t h).trans (hgap s (by omega)).1
      · rw [h]
  have hlen : ∀ s t, t + s ≤ H → W * s ≤ (p (t + s) : ℝ) - p t ∧
      (p (t + s) : ℝ) - p t ≤ (1 + ε / 2) * W * s := by
    intro s t
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hgap (t + s) (by omega)
      rw [add_assoc] at h2
      push_cast
      constructor <;> nlinarith [h1.1, h1.2, h2.2.1, h2.2.2]
  have hW2 : (1 + ε / 2) * W ≤ 2 * W := by nlinarith
  by_cases hnear : ∃ a : ℤ, |θ - a| * W ≤ ε / 56
  · -- `θ` is close to an integer: the sum over the interval is a Riemann sum
    obtain ⟨a, ha⟩ := hnear
    set β := θ - a with hβ
    have hper : ∀ n : ℕ, e (θ * n) = e (β * n) := fun n ↦ by
      rw [← e_add_int (β * n) (a * n)]
      congr 1
      rw [hβ]; push_cast; ring
    have h1 : ∀ m ≤ H, W * ∑ s ∈ range m, e (θ * p s) - ∑ n ∈ Ico (p 0) (p m), e (θ * n) =
        ∑ s ∈ range m, (W * e (θ * p s) - ∑ n ∈ Ico (p s) (p (s + 1)), e (θ * n)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [sum_range_succ, sum_range_succ, ← ih (by omega),
          ← sum_Ico_consecutive _ (hmono m (by omega) 0 (by omega)) (hgap m (by omega)).1]
        ring
    rw [h1 H le_rfl]
    have h2 : ∀ s ∈ range H, ‖(W : ℂ) * e (θ * p s) - ∑ n ∈ Ico (p s) (p (s + 1)), e (θ * n)‖ ≤
        ε * W := by
      intro s hs
      obtain ⟨g1, g2, g3⟩ := hgap s (mem_range.1 hs)
      set g : ℝ := (p (s + 1) : ℝ) - p s with hg
      have hcard : ((#(Ico (p s) (p (s + 1))) : ℕ) : ℝ) = g := by
        rw [Nat.card_Ico, Nat.cast_sub g1]
      have hg0 : 0 ≤ g := by linarith
      have h3 : (W : ℂ) * e (θ * p s) - ∑ n ∈ Ico (p s) (p (s + 1)), e (θ * n) =
          ((W - g : ℝ) : ℂ) * e (θ * p s) +
            ∑ n ∈ Ico (p s) (p (s + 1)), (e (θ * p s) - e (θ * n)) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hcard]
        push_cast
        ring
      have h4 : ∀ n ∈ Ico (p s) (p (s + 1)), ‖e (θ * p s) - e (θ * n)‖ ≤ 7 * (|β| * g) := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := mem_Ico.1 hn
        rw [hper, hper]
        refine (norm_e_sub_e_le _ _).trans ?_
        rw [← mul_sub, abs_mul]
        have h5 : |(p s : ℝ) - n| ≤ g := by
          have h6 : (p s : ℝ) ≤ n := by exact_mod_cast hn1
          have h7 : (n : ℝ) ≤ p (s + 1) := by exact_mod_cast hn2.le
          rw [abs_le]
          constructor <;> linarith
        gcongr
      have h5 : ‖∑ n ∈ Ico (p s) (p (s + 1)), (e (θ * p s) - e (θ * n))‖ ≤
          g * (7 * (|β| * g)) := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h4).trans ?_)
        rw [nsmul_eq_mul, hcard]
      have h6 : ‖((W - g : ℝ) : ℂ) * e (θ * p s)‖ ≤ ε / 2 * W := by
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      have h7 : g ≤ 2 * W := g3.trans hW2
      have h8 : g * (7 * (|β| * g)) ≤ 2 * W * (7 * (|β| * (2 * W))) := by gcongr
      have h9 : 2 * W * (7 * (|β| * (2 * W))) = 28 * W * (|β| * W) := by ring
      have h10 : 28 * W * (|β| * W) ≤ 28 * W * (ε / 56) := by gcongr
      linarith
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans ?_)
    rw [card_range, nsmul_eq_mul]
    linarith
  · push Not at hnear
    -- the sum over the interval is small
    have hF : ‖∑ n ∈ Ico (p 0) (p H), e (θ * n)‖ ≤ ε / 2 * (W * H) := by
      by_contra hcon
      push Not at hcon
      have h1 := hlen H 0 (by omega)
      rw [zero_add] at h1
      have h0 : p 0 ≤ p H := hmono H le_rfl 0 (by omega)
      set L := p H - p 0 with hL
      have hL' : (L : ℝ) = (p H : ℝ) - p 0 := by rw [hL, Nat.cast_sub h0]
      have hWH : 0 < W * H := by positivity
      have hLpos : (0 : ℝ) < L := by rw [hL']; linarith
      have h2 : ‖∑ n ∈ Ico (p 0) (p H), e (θ * n)‖ = ‖∑ s ∈ range L, e (θ * s)‖ := by
        rw [sum_Ico_eq_sum_range, sum_congr rfl fun s _ ↦ show e (θ * (p 0 + s : ℕ)) =
          e (θ * p 0) * e (θ * s) by rw [← e_add]; congr 1; push_cast; ring,
          ← mul_sum, norm_mul, norm_e, one_mul]
      rw [h2] at hcon
      have h3 : (L : ℝ) ≤ 2 * (W * H) := by
        rw [hL']
        refine h1.2.trans ?_
        nlinarith
      obtain ⟨a, ha⟩ := near_of_geom (ε := ε / 4) (α := θ) (by positivity)
        (by exact_mod_cast hLpos) (by nlinarith)
      refine absurd (hnear a) (not_lt.2 ?_)
      calc |θ - a| * W ≤ 1 / (ε / 4 * L) * W := by gcongr
        _ ≤ 1 / (ε / 4 * (W * H)) * W := by
            have : W * H ≤ L := by rw [hL']; exact h1.1
            gcongr
        _ = 4 / ε / H := by field_simp
        _ ≤ ε / 56 := by
            rw [div_le_iff₀ hH']
            have h4 : 224 / ε ^ 2 ≤ H := hK4.trans hKH'
            have h5 : ε / 56 * (224 / ε ^ 2) = 4 / ε := by field_simp; norm_num
            rw [← h5]
            gcongr
    have hS : ‖∑ s ∈ range H, e (θ * p s)‖ ≤ ε / 2 * H := by
      by_contra hcon
      push Not at hcon
      obtain ⟨q, hq1, hq2, a, ha⟩ := hC H hH (D * θ) _ (hdeg θ) hcon.le
      set N := q * D with hN
      have hN0 : 0 < N := Nat.mul_pos hq1 hD
      have hN0' : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      set β := θ - a / N with hβ
      have hβ1 : |β| ≤ C / (H : ℝ) ^ (d + 1) := by
        have h1 : N * β = q * (D * θ) - a := by
          rw [hβ, hN]; push_cast; field_simp
        calc |β| ≤ N * |β| := le_mul_of_one_le_left (abs_nonneg _) hN0'
          _ = |N * β| := by rw [abs_mul, Nat.abs_cast]
          _ ≤ _ := by rw [h1]; exact ha
      have hβ2 : |β| * W * K ≤ C := by
        rw [le_div_iff₀ (by positivity)] at hβ1
        calc |β| * W * K = |β| * (K * W) := by ring
          _ ≤ |β| * (H : ℝ) ^ (d + 1) := by gcongr
          _ ≤ C := hβ1
      have hKpos : (0 : ℝ) < K := by
        have : 0 ≤ 4 * C * D / ε := by positivity
        linarith
      by_cases hdiv : (N : ℤ) ∣ a
      · obtain ⟨b, hb⟩ := hdiv
        refine absurd (hnear b) (not_lt.2 ?_)
        have h1 : θ - b = β := by
          rw [hβ, hb]; push_cast; field_simp
        rw [h1]
        have h2 : 56 * C / ε ≤ K := hK1
        rw [div_le_iff₀ hε] at h2
        have h3 : |β| * W * K ≤ ε / 56 * K := by linarith
        exact le_of_mul_le_mul_right h3 hKpos
      · have hNC : (N : ℝ) ≤ C * D := by rw [hN]; push_cast; gcongr
        have h1 : ∀ t, t + N ≤ H → ‖∑ s ∈ range N, e (θ * p (t + s))‖ ≤
            N * (14 * (|β| * W * N)) := by
          intro t ht
          have h2 := complete_sum hN0 hdiv (fun s ↦ p (t + s)) (hinj q hq1 hq2 t)
          have h3 : ∑ s ∈ range N, e (θ * p (t + s)) = ∑ s ∈ range N,
              (e (θ * p (t + s)) - e (β * p t) * e (a / N * p (t + s))) := by
            rw [sum_sub_distrib, ← mul_sum, h2, mul_zero, sub_zero]
          rw [h3]
          refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (14 * (|β| * W * N))
            fun s hs ↦ ?_).trans (by rw [card_range, nsmul_eq_mul]))
          have hs' := mem_range.1 hs
          rw [← e_add]
          refine (norm_e_sub_e_le _ _).trans ?_
          have h4 : θ * p (t + s) - (β * p t + a / N * p (t + s)) = β * (p (t + s) - p t) := by
            rw [hβ]; ring
          rw [h4, abs_mul]
          have h5 := hlen s t (by omega)
          have h6 : |(p (t + s) : ℝ) - p t| ≤ 2 * W * N := by
            rw [abs_of_nonneg (le_trans (by positivity) h5.1)]
            refine h5.2.trans ?_
            gcongr
          calc 7 * (|β| * |(p (t + s) : ℝ) - p t|) ≤ 7 * (|β| * (2 * W * N)) := by gcongr
            _ = _ := by ring
        have h2 := norm_sum_blocks (f := fun s ↦ e (θ * p s)) (fun s ↦ (norm_e _).le) hN0 h1
        have h3 : ((H / N : ℕ) : ℝ) * (N * (14 * (|β| * W * N))) ≤ ε / 4 * H := by
          have h4 : ((H / N : ℕ) : ℝ) * N ≤ H := by exact_mod_cast Nat.div_mul_le_self H N
          have h5 : 14 * (|β| * W * N) ≤ ε / 4 := by
            have h6 : 56 * C ^ 2 * D ≤ K * ε := by rwa [div_le_iff₀ hε] at hK2
            have h7 : |β| * W * N * K ≤ C * (C * D) := by
              calc |β| * W * N * K = |β| * W * K * N := by ring
                _ ≤ C * (C * D) := by gcongr
            refine le_of_mul_le_mul_right ?_ hKpos
            linarith
          calc ((H / N : ℕ) : ℝ) * (N * (14 * (|β| * W * N))) =
              ((H / N : ℕ) : ℝ) * N * (14 * (|β| * W * N)) := by ring
            _ ≤ H * (ε / 4) := by gcongr
            _ = _ := by ring
        have h4 : (N : ℝ) < ε / 4 * H := by
          have h5 : 4 * C * D / ε < H := by linarith
          rw [div_lt_iff₀ hε] at h5
          linarith
        linarith
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW]
    have h1 : W * ‖∑ s ∈ range H, e (θ * p s)‖ ≤ W * (ε / 2 * H) := by gcongr
    linarith

open _root_.Polynomial

theorem Deg.congr {d : ℕ} {α β : ℝ} {φ ψ : ℕ → ℝ} (h : Deg d α φ) (h1 : α = β)
    (h2 : ∀ s, φ s = ψ s) : Deg d β ψ := by
  rw [← h1, ← funext h2]
  exact h

theorem Deg.add {d : ℕ} : ∀ {α β : ℝ} {φ ψ : ℕ → ℝ}, Deg d α φ → Deg d β ψ →
    Deg d (α + β) fun s ↦ φ s + ψ s := by
  induction d with
  | zero => intro α β φ ψ h1 h2 s; exact congrArg₂ _ (h1 s) (h2 s)
  | succ d ih =>
    intro α β φ ψ h1 h2 h
    exact (ih (h1 h) (h2 h)).congr (by ring) fun s ↦ by ring

theorem Deg.const_mul {d : ℕ} (c : ℝ) : ∀ {α : ℝ} {φ : ℕ → ℝ}, Deg d α φ →
    Deg d (c * α) fun s ↦ c * φ s := by
  induction d with
  | zero => intro α φ h1 s; exact congrArg _ (h1 s)
  | succ d ih =>
    intro α φ h1 h
    exact (ih (h1 h)).congr (by ring) fun s ↦ by ring

theorem Deg.shift {d : ℕ} (t : ℕ) : ∀ {α : ℝ} {φ : ℕ → ℝ}, Deg d α φ →
    Deg d α fun s ↦ φ (s + t) := by
  induction d with
  | zero => intro α φ h1 s; exact h1 _
  | succ d ih =>
    intro α φ h1 h
    exact (ih (h1 h)).congr rfl fun s ↦ by rw [add_right_comm]

theorem Deg.const (d : ℕ) (c : ℝ) : Deg (d + 1) 0 fun _ ↦ c := by
  induction d generalizing c with
  | zero => intro h s; simp
  | succ d ih => intro h; exact (ih 0).congr (by simp) fun s ↦ by simp

theorem Deg.id_mul {d : ℕ} : ∀ {α : ℝ} {φ : ℕ → ℝ}, Deg d α φ →
    Deg (d + 1) ((d + 1) * α) fun s ↦ s * φ s := by
  induction d with
  | zero =>
    intro α φ h1 h s
    change ((s + h : ℕ) : ℝ) * φ (s + h) - s * φ s = _
    rw [h1, h1]
    push_cast
    ring
  | succ d ih =>
    intro α φ h1 h
    refine ((ih (h1 h)).add ((h1.shift h).const_mul h)).congr ?_ fun s ↦ ?_
    · push_cast; ring
    · push_cast; ring

/-- The values of a polynomial of degree at most `d`. -/
theorem deg_eval (d : ℕ) : ∀ p : ℝ[X], p.natDegree ≤ d →
    Deg d (d.factorial * p.coeff d) fun s ↦ p.eval (s : ℝ) := by
  induction d with
  | zero =>
    intro p hp s
    change p.eval (s : ℝ) = _
    rw [eq_C_of_natDegree_le_zero hp]
    simp
  | succ d ih =>
    intro p hp
    have h1 := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    refine (h1.id_mul.add (Deg.const d (p.coeff 0))).congr ?_ fun s ↦ ?_
    · rw [coeff_divX, Nat.factorial_succ]
      push_cast
      ring
    · conv_rhs => rw [← divX_mul_X_add p]
      rw [eval_add, eval_mul, eval_X, eval_C, mul_comm]

/-- The ratio `(1 + 1 / M) ^ d` is close to `1` for large `M`. -/
theorem exists_window_ratio (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ (1 + 1 / (M : ℝ)) ^ d ≤ 1 + η := by
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ d) Filter.atTop (nhds ((1 + 0) ^ d)) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow d
  rw [add_zero, one_pow] at h1
  have h2 := h1.eventually (ge_mem_nhds (show 1 < 1 + η by linarith))
  obtain ⟨M, hM1, hM2⟩ := (h2.and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨M, hM2, hM1⟩

/-- A long window in which the gaps between consecutive values of a polynomial are almost
constant. -/
theorem exists_window (P : ℤ[X]) {d : ℕ} (hd : P.natDegree = d + 1) (hP : 0 < P.leadingCoeff)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (K T : ℕ) : ∃ (t₀ H : ℕ) (W : ℝ), 1 / 2 ≤ W ∧ K ≤ H ∧
      0 < H ∧ K * W ≤ (H : ℝ) ^ (d + 1) ∧ (∀ s : ℕ, (T : ℤ) ≤ P.eval ((t₀ + s : ℕ) : ℤ)) ∧ ∀ s < H,
      W ≤ ((P.eval ((t₀ + (s + 1) : ℕ) : ℤ) : ℤ) : ℝ) - ((P.eval ((t₀ + s : ℕ) : ℤ) : ℤ) : ℝ) ∧
      ((P.eval ((t₀ + (s + 1) : ℕ) : ℤ) : ℤ) : ℝ) - ((P.eval ((t₀ + s : ℕ) : ℤ) : ℤ) : ℝ) ≤
        (1 + η) * W := by
  set p : ℝ[X] := P.map (Int.castRingHom ℝ) with hp
  have hpd : p.natDegree = d + 1 := by
    rw [hp, natDegree_map_eq_of_injective (RingHom.injective_int _), hd]
  have hpc : p.coeff (d + 1) = P.leadingCoeff := by
    rw [hp, coeff_map, leadingCoeff, hd]; simp
  have hcast : ∀ n : ℕ, ((P.eval (n : ℤ) : ℤ) : ℝ) = p.eval (n : ℝ) := fun n ↦ by
    rw [hp, eval_natCast_map]; simp
  set l : ℝ := P.leadingCoeff * (d + 1) with hl
  have hA : (1 : ℝ) ≤ P.leadingCoeff := by exact_mod_cast hP
  have hl1 : 1 ≤ l := by rw [hl]; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hdd : (derivative p).natDegree = d := by
    rw [natDegree_derivative, hpd]; rfl
  have hdl : (derivative p).leadingCoeff = l := by
    rw [leadingCoeff, hdd, coeff_derivative, hpc]
  have hd0 : derivative p ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hdl
    linarith
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (derivative p).eval x / x ^ d) Filter.atTop (nhds l) := by
    have h1 := div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P := derivative p)
      (Q := (X ^ d : ℝ[X])) (by
      rw [degree_X_pow, degree_eq_natDegree hd0, hdd])
    simpa [hdl] using h1
  -- constants
  set κ := η / 8 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_window_ratio d (show 0 < η / 4 by positivity)
  have hM0' : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have h1 := hlim.eventually (Ioo_mem_nhds (show (1 - κ) * l < l by nlinarith)
    (show l < (1 + κ) * l by nlinarith))
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h1
  have h2 : Filter.Tendsto (fun x : ℝ ↦ p.eval x) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_leadingCoeff_nonneg (P := p) (natDegree_pos_iff_degree_pos.1 (by omega)) (by
      rw [leadingCoeff, hpd, hpc]; linarith)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (h2.eventually_ge_atTop (T : ℝ))
  obtain ⟨H, hH⟩ := exists_nat_ge (max (max x₀ x₁) (K * l * M ^ d + K + 1))
  have hHx₀ : x₀ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHx₁ : x₁ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHK : K * l * M ^ d + K + 1 ≤ H := le_trans (le_max_right _ _) hH
  have hKl : (0 : ℝ) ≤ K * l * M ^ d := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hH1 : (1 : ℝ) ≤ H := by linarith
  set t₀ := M * H with ht₀
  have ht₀' : (t₀ : ℝ) = M * H := by rw [ht₀]; push_cast; ring
  have hHt : (H : ℝ) ≤ t₀ := by rw [ht₀']; nlinarith
  have ht1 : (1 : ℝ) ≤ t₀ := hH1.trans hHt
  set W := (1 - κ) * l * (t₀ : ℝ) ^ d with hW
  have hκ1 : κ ≤ 1 / 8 := by rw [hκ]; linarith
  have hlow : ∀ x : ℝ, (t₀ : ℝ) ≤ x → W ≤ (derivative p).eval x := fun x hx ↦ by
    have hx0 : 0 < x := by linarith
    have h3 := (hx₀ x (by linarith)).1
    rw [lt_div_iff₀ (by positivity)] at h3
    refine le_trans ?_ h3.le
    rw [hW]
    have : 0 ≤ (1 - κ) * l := mul_nonneg (by linarith) (by linarith)
    gcongr
  have hupp : ∀ x : ℝ, (t₀ : ℝ) ≤ x → x ≤ t₀ + H → (derivative p).eval x ≤ (1 + η) * W :=
    fun x hx hxH ↦ by
      have hx0 : 0 < x := by linarith
      have h3 := (hx₀ x (by linarith)).2
      rw [div_lt_iff₀ (by positivity)] at h3
      have h4 : x ≤ t₀ * (1 + 1 / M) := by
        have : (t₀ : ℝ) * (1 + 1 / M) = t₀ + H := by rw [ht₀']; field_simp
        linarith
      have h5 : x ^ d ≤ (t₀ : ℝ) ^ d * (1 + η / 4) := by
        calc x ^ d ≤ (t₀ * (1 + 1 / M)) ^ d := by gcongr
          _ = (t₀ : ℝ) ^ d * (1 + 1 / M) ^ d := mul_pow _ _ _
          _ ≤ _ := by gcongr
      have h6 : (1 + κ) * (1 + η / 4) ≤ (1 + η) * (1 - κ) := by rw [hκ]; nlinarith
      calc (derivative p).eval x ≤ (1 + κ) * l * x ^ d := h3.le
        _ ≤ (1 + κ) * l * ((t₀ : ℝ) ^ d * (1 + η / 4)) := by gcongr
        _ = (1 + κ) * (1 + η / 4) * (l * (t₀ : ℝ) ^ d) := by ring
        _ ≤ (1 + η) * (1 - κ) * (l * (t₀ : ℝ) ^ d) := by gcongr
        _ = _ := by rw [hW]; ring
  refine ⟨t₀, H, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : (1 : ℝ) ≤ (t₀ : ℝ) ^ d := one_le_pow₀ ht1
    have h4 : 1 / 2 ≤ (1 - κ) * l := by nlinarith
    rw [hW]
    nlinarith
  · have : (K : ℝ) ≤ H := by linarith
    exact_mod_cast this
  · have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  · have h3 : W ≤ l * (t₀ : ℝ) ^ d := by
      rw [hW]
      have : (1 - κ) * l ≤ l := by nlinarith
      gcongr
    calc K * W ≤ K * (l * (t₀ : ℝ) ^ d) := by gcongr
      _ = K * l * M ^ d * (H : ℝ) ^ d := by rw [ht₀', mul_pow]; ring
      _ ≤ H * (H : ℝ) ^ d := by gcongr; linarith
      _ = _ := by ring
  · intro s
    have h3 := hx₁ ((t₀ + s : ℕ) : ℝ) (by
      push_cast
      linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    rw [← hcast] at h3
    exact_mod_cast h3
  · intro s hs
    have hs' : (s : ℝ) + 1 ≤ H := by exact_mod_cast hs
    have hlt : ((t₀ + s : ℕ) : ℝ) < ((t₀ + (s + 1) : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun x ↦ p.eval x)
      (fun x ↦ (derivative p).eval x) hlt p.continuous.continuousOn fun x _ ↦ p.hasDerivAt x
    have h3 : ((t₀ + (s + 1) : ℕ) : ℝ) - ((t₀ + s : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [h3, div_one] at hc'
    rw [hcast, hcast, ← hc']
    obtain ⟨hc1, hc2⟩ := hc
    push_cast at hc1 hc2
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    exact ⟨hlow c (by linarith), hupp c (by linarith) (by linarith)⟩

/-- The model case: polynomials of the form `X + Q * R` with `Q` divisible by many primes. -/
theorem model (d r : ℕ) (hr : 0 < r) : ∃ C : ℕ, ∀ (P R : ℤ[X]) (Q : ℕ),
    P = X + Polynomial.C (Q : ℤ) * R → P.natDegree = d + 1 → 0 < P.leadingCoeff →
    (∀ q, 0 < q → q ≤ C → ∀ l : ℕ, l.Prime →
      l ∣ q * ((d + 1).factorial * P.leadingCoeff.toNat) → l ∣ Q) →
    ∀ c : ℕ → Fin r, ∃ u v s : ℕ, u ≠ v ∧ c u = c v ∧ (u + v : ℤ) = P.eval (s : ℤ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set ε : ℝ := 1 / (4 * r) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; linarith
  obtain ⟨C, hC⟩ := sup_bound d hε0 hε1
  refine ⟨C, fun P R Q hPR hd hP hQ c ↦ ?_⟩
  set A := P.leadingCoeff.toNat with hA
  have hA' : (A : ℤ) = P.leadingCoeff := Int.toNat_of_nonneg hP.le
  have hA0 : 0 < A := by omega
  obtain ⟨K, hK⟩ := hC ((d + 1).factorial * A) (Nat.mul_pos (Nat.factorial_pos _) hA0)
  obtain ⟨t₀, H, W, hW, hKH, hH, hKW, hT, hgap⟩ := exists_window P hd hP
    (show 0 < ε / 2 by positivity) (by linarith) (K + 4 * r + 5) 0
  have hW0 : 0 < W := by linarith
  set p : ℕ → ℕ := fun s ↦ (P.eval ((t₀ + s : ℕ) : ℤ)).toNat with hp
  have hp' : ∀ s, (p s : ℤ) = P.eval ((t₀ + s : ℕ) : ℤ) := fun s ↦
    Int.toNat_of_nonneg (by simpa using hT s)
  have hpR : ∀ s, (p s : ℝ) = ((P.eval ((t₀ + s : ℕ) : ℤ) : ℤ) : ℝ) := fun s ↦ by
    rw [← hp' s]; rfl
  have hgap' : ∀ s < H, W ≤ (p (s + 1) : ℝ) - p s ∧
      (p (s + 1) : ℝ) - p s ≤ (1 + ε / 2) * W := fun s hs ↦ by
    rw [hpR, hpR]; exact hgap s hs
  have hstep : ∀ s < H, p s < p (s + 1) := fun s hs ↦ by
    have h1 := (hgap' s hs).1
    have h2 : (p s : ℝ) < p (s + 1) := by linarith
    exact_mod_cast h2
  have hmono : ∀ t ≤ H, ∀ s < t, p s < p t := by
    intro t
    induction t with
    | zero => intro _ s hs; omega
    | succ t ih =>
      intro ht s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
      · exact (ih (by omega) s h).trans (hstep t (by omega))
      · rw [h]; exact hstep t (by omega)
  -- the Fourier estimate
  have hsup := hK p H W hW0 (by omega) (by
      refine le_trans ?_ hKW
      gcongr
      linarith) hH (by
      intro θ
      set q : ℝ[X] := P.map (Int.castRingHom ℝ) with hq
      have hqd : q.natDegree ≤ d + 1 := natDegree_map_le.trans hd.le
      have hqc : q.coeff (d + 1) = A := by
        rw [hq, coeff_map, ← hd]
        change ((P.leadingCoeff : ℤ) : ℝ) = A
        rw [← hA']; rfl
      refine (((deg_eval (d + 1) q hqd).shift t₀).const_mul θ).congr ?_ fun s ↦ ?_
      · rw [hqc]; push_cast; ring
      · rw [hpR, hq, eval_natCast_map, add_comm s t₀]; simp) (by
      intro q hq1 hq2 t s hs s' hs' hdvd
      set N := q * ((d + 1).factorial * A) with hN
      rw [hp', hp', hPR] at hdvd
      obtain ⟨m, hm⟩ := sub_dvd_eval_sub ((t₀ + (t + s) : ℕ) : ℤ) ((t₀ + (t + s') : ℕ) : ℤ) R
      have h1 : (X + Polynomial.C (Q : ℤ) * R).eval ((t₀ + (t + s) : ℕ) : ℤ) -
          (X + Polynomial.C (Q : ℤ) * R).eval ((t₀ + (t + s') : ℕ) : ℤ) =
          ((s : ℤ) - s') * (1 + Q * m) := by
        have h2 : R.eval ((t₀ + (t + s) : ℕ) : ℤ) - R.eval ((t₀ + (t + s') : ℕ) : ℤ) =
            ((s : ℤ) - s') * m := by rw [hm]; push_cast; ring
        simp only [eval_add, eval_X, eval_mul, eval_C]
        push_cast at h2 ⊢
        linear_combination (Q : ℤ) * h2
      rw [h1] at hdvd
      have hcop : IsCoprime (N : ℤ) (1 + Q * m) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨l, hl, hl2⟩ := Nat.exists_prime_and_dvd hne
        have h3 : (l : ℤ) ∣ N := (Int.natCast_dvd_natCast.2 hl2).trans (Int.gcd_dvd_left _ _)
        have h4 : (l : ℤ) ∣ 1 + Q * m := (Int.natCast_dvd_natCast.2 hl2).trans (Int.gcd_dvd_right _ _)
        have h5 : (l : ℤ) ∣ Q := Int.natCast_dvd_natCast.2
          (hQ q hq1 hq2 l hl (Int.natCast_dvd_natCast.1 h3))
        have h6 : (l : ℤ) ∣ 1 := (dvd_add_left (h5.mul_right m)).1 h4
        have h7 : l ∣ 1 := by exact_mod_cast h6
        exact hl.one_lt.ne' (Nat.dvd_one.1 h7)
      have h3 : (N : ℤ) ∣ (s : ℤ) - s' := hcop.dvd_of_dvd_mul_right hdvd
      have h4 : (s : ℤ) - s' = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd h3 ?_
        rw [abs_lt]
        omega
      omega) fun s hs ↦ ⟨(hstep s hs).le, hgap' s hs⟩
  -- a dense colour class
  set a := p 0 with ha
  set b := p H with hb
  set J := Ico ((a + 1) / 2) ((b + 1) / 2) with hJ
  have hWH : W * H ≤ (b : ℝ) - a := by
    have h1 : ∀ s ≤ H, W * s ≤ (p s : ℝ) - a := by
      intro s
      induction s with
      | zero => simp [ha]
      | succ s ih =>
        intro hs
        have := ih (by omega)
        have := (hgap' s (by omega)).1
        push_cast
        linarith
    exact h1 H le_rfl
  have hJcard : W * H - 1 ≤ 2 * (#J : ℝ) := by
    have h1 : b ≤ a + 1 + 2 * #J := by rw [hJ, Nat.card_Ico]; omega
    have h2 : (b : ℝ) ≤ a + 1 + 2 * #J := by exact_mod_cast h1
    linarith
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := J) (t := (univ : Finset (Fin r))) (f := c) (b := (#J : ℝ) / r)
    (fun _ _ ↦ mem_univ _) ⟨⟨0, hr⟩, mem_univ _⟩ (by
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
  set S := {x ∈ J | c x = y} with hS
  have hS1 : ∀ u ∈ S, ∀ v ∈ S, a ≤ u + v ∧ u + v < b := by
    intro u hu v hv
    have h1 := mem_Ico.1 (mem_filter.1 hu).1
    have h2 := mem_Ico.1 (mem_filter.1 hv).1
    omega
  by_contra hcon
  push Not at hcon
  have hbil := bilinear S p H a b W (ε * (W * H)) hS1 hsup
  have hcount : ∑ u ∈ S, ∑ v ∈ S, (#{s ∈ range H | p s = u + v} : ℝ) ≤ #S := by
    calc _ ≤ ∑ u ∈ S, ∑ v ∈ S, (if u = v then (1 : ℝ) else 0) := by
          refine sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ ?_
          split_ifs with huv
          · have h1 : #{s ∈ range H | p s = u + v} ≤ 1 := by
              refine card_le_one.2 fun s hs t ht ↦ ?_
              obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
              obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
              rw [mem_range] at hs1 ht1
              rcases lt_trichotomy s t with h | h | h
              · have := hmono t ht1.le s h; omega
              · exact h
              · have := hmono s hs1.le t h; omega
            exact_mod_cast h1
          · have h1 : #{s ∈ range H | p s = u + v} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro s _ hs
              refine hcon u v (t₀ + s) huv
                ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm) ?_
              rw [← hp', hs]
              push_cast
              rfl
            rw [h1, Nat.cast_zero]
      _ = _ := by
          rw [sum_congr rfl fun u hu ↦ by rw [sum_ite_eq S u, ite_eq_left hu]]
          simp
  have hKH' : (4 * r + 5 : ℝ) ≤ H := by
    have h1 : 4 * r + 5 ≤ H := by omega
    exact_mod_cast h1
  have hSr : (#J : ℝ) ≤ r * #S := by
    rw [div_le_iff₀ (by positivity)] at hy
    linarith
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hSpos : (0 : ℝ) < #S := by
    by_contra h0
    have h1 : (#S : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [h1, mul_zero] at hSr
    nlinarith
  have h1 : (#S : ℝ) ^ 2 ≤ (W + ε * (W * H)) * #S := by
    have h2 := (abs_le.1 hbil).1
    have h3 : W * ∑ u ∈ S, ∑ v ∈ S, (#{s ∈ range H | p s = u + v} : ℝ) ≤ W * #S := by gcongr
    linarith
  have h2 : (#S : ℝ) ≤ W + ε * (W * H) := by
    rw [sq] at h1
    exact le_of_mul_le_mul_right h1 hSpos
  have h3 : r * (W + ε * (W * H)) = r * W + W * H / 4 := by rw [hε]; field_simp
  have h4 : (r : ℝ) * #S ≤ r * (W + ε * (W * H)) := by gcongr
  have h5 : W * (4 * r + 5) ≤ W * H := by gcongr
  nlinarith

theorem eventually_eval_pos {p : ℝ[X]} (hp : 0 < p.leadingCoeff) :
    ∀ᶠ x in Filter.atTop, 0 < p.eval x := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h] at hp ⊢
    simp only [eval_C]
    rw [leadingCoeff_C] at hp
    exact Filter.Eventually.of_forall fun _ ↦ hp
  · exact (tendsto_atTop_of_leadingCoeff_nonneg (P := p) (natDegree_pos_iff_degree_pos.1 h)
      hp.le).eventually_gt_atTop 0

/-- The theorem of Khalfalah and Szemerédi for colourings of the positive integers and polynomials
with a positive leading coefficient. -/
theorem exists_sum_eq_eval (f : ℤ[X]) (hd : 0 < f.natDegree) (hf : 0 < f.leadingCoeff)
    (heven : ∃ z : ℤ, Even (f.eval z)) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ (x + y : ℤ) = f.eval (z : ℤ) := by
  obtain ⟨d, hd'⟩ : ∃ d, f.natDegree = d + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨C, hC⟩ := model d r (Fin.pos (c 0))
  -- a base point with a positive even value and a positive derivative
  obtain ⟨z₁, m, hm, hm0, hD⟩ : ∃ (z₁ : ℕ) (m : ℕ), f.eval (z₁ : ℤ) = 2 * m ∧ 0 < m ∧
      0 < (derivative f).eval (z₁ : ℤ) := by
    obtain ⟨z₀, hz₀⟩ := heven
    have hinj : Function.Injective (Int.castRingHom ℝ) := RingHom.injective_int _
    have h1 : 0 < (f.map (Int.castRingHom ℝ)).leadingCoeff := by
      rw [leadingCoeff_map_of_injective hinj, eq_intCast]; exact_mod_cast hf
    have h2 : 0 < ((derivative f).map (Int.castRingHom ℝ)).leadingCoeff := by
      rw [leadingCoeff_map_of_injective hinj, eq_intCast]
      have h3 : 0 < (derivative f).leadingCoeff := by
        rw [leadingCoeff, natDegree_derivative, coeff_derivative, hd',
          Nat.add_sub_cancel, ← hd']
        exact mul_pos hf (by positivity)
      exact_mod_cast h3
    obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
      ((eventually_eval_pos h1).and (eventually_eval_pos h2))
    obtain ⟨n, hn⟩ := exists_nat_ge (max x₀ 0)
    set z : ℤ := z₀ + 2 * (n + |z₀|) with hz
    have hzn : (n : ℤ) ≤ z := by
      have := neg_abs_le z₀
      have := abs_nonneg z₀
      omega
    have hz0 : 0 ≤ z := by omega
    have hzx : x₀ ≤ (z : ℝ) := by
      have h3 : (n : ℝ) ≤ z := by exact_mod_cast hzn
      exact (le_max_left _ _).trans (hn.trans h3)
    obtain ⟨h3, h4⟩ := hx₀ _ hzx
    rw [eval_intCast_map, eq_intCast] at h3 h4
    have h3' : 0 < f.eval z := by exact_mod_cast h3
    have h4' : 0 < (derivative f).eval z := by exact_mod_cast h4
    have h5 : Even (f.eval z) := by
      have h6 : (2 : ℤ) ∣ f.eval z - f.eval z₀ :=
        (Dvd.intro _ (by rw [hz]; ring : 2 * (n + |z₀|) = z - z₀)).trans (sub_dvd_eval_sub _ _ _)
      have h7 := (even_iff_two_dvd.2 h6).add hz₀
      rwa [sub_add_cancel] at h7
    obtain ⟨m, hm⟩ := h5
    have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    refine ⟨z.toNat, m.toNat, ?_, by omega, by rw [hz']; exact h4'⟩
    rw [hz', hm, Int.toNat_of_nonneg (by omega)]
    ring
  set D := ((derivative f).eval (z₁ : ℤ)).toNat with hDdef
  have hD' : (D : ℤ) = (derivative f).eval (z₁ : ℤ) := Int.toNat_of_nonneg hD.le
  have hD0 : 0 < D := by omega
  set l := f.leadingCoeff.toNat with hl
  have hl' : (l : ℤ) = f.leadingCoeff := Int.toNat_of_nonneg hf.le
  have hl0 : 0 < l := by omega
  set Q := C.factorial * (d + 1).factorial * D * l with hQ
  have hQ0 : 0 < Q := by positivity
  -- the Taylor expansion at the base point
  set g := f.comp (X + Polynomial.C (z₁ : ℤ)) with hg
  have hgt : g = taylor (z₁ : ℤ) f := (taylor_apply _ _).symm
  obtain ⟨h, hh⟩ : ∃ h : ℤ[X], g = Polynomial.C (2 * m : ℤ) + Polynomial.C (D : ℤ) * X +
      X ^ 2 * h := by
    refine ⟨g.divX.divX, ?_⟩
    have h1 : g.coeff 0 = 2 * m := by rw [hgt, taylor_coeff_zero, hm]
    have h2 : g.divX.coeff 0 = D := by rw [coeff_divX, hgt, zero_add, taylor_coeff_one, hD']
    conv_lhs => rw [← divX_mul_X_add g, ← divX_mul_X_add g.divX, h1, h2]
    ring
  set R : ℤ[X] := X ^ 2 * h.comp (Polynomial.C (D * Q : ℤ) * X) with hR
  set P : ℤ[X] := X + Polynomial.C (Q : ℤ) * R with hP
  have hGP : g.comp (Polynomial.C (D * Q : ℤ) * X) =
      Polynomial.C (2 * m : ℤ) + Polynomial.C (D ^ 2 * Q : ℤ) * P := by
    rw [hh, hP, hR]
    simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp, map_mul, map_pow]
    ring
  have hDQ : (D * Q : ℤ) ≠ 0 := by positivity
  have hgd : g.natDegree = d + 1 := by rw [hg, natDegree_comp, natDegree_X_add_C, mul_one, hd']
  have hgl : g.leadingCoeff = l := by
    rw [hg, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_X_add_C, one_pow, mul_one, hl']
  have hGd : (g.comp (Polynomial.C (D * Q : ℤ) * X)).natDegree = d + 1 := by
    rw [natDegree_comp, natDegree_C_mul_X _ hDQ, mul_one, hgd]
  have hGl : (g.comp (Polynomial.C (D * Q : ℤ) * X)).coeff (d + 1) = l * (D * Q) ^ (d + 1) := by
    have h1 := leadingCoeff_comp (p := g) (q := Polynomial.C (D * Q : ℤ) * X)
      (by rw [natDegree_C_mul_X _ hDQ]; exact one_ne_zero)
    rw [leadingCoeff, hGd, hgl, hgd, leadingCoeff_C_mul_X] at h1
    exact h1
  have hcoef : ∀ n, (g.comp (Polynomial.C (D * Q : ℤ) * X)).coeff (n + 1) =
      D ^ 2 * Q * P.coeff (n + 1) := fun n ↦ by
    rw [hGP, coeff_add, coeff_C_succ, zero_add, coeff_C_mul]
  have hA : (D ^ 2 * Q * P.coeff (d + 1) : ℤ) = l * (D * Q) ^ (d + 1) := by rw [← hcoef, hGl]
  have hApos : 0 < P.coeff (d + 1) := by
    have h1 : (0 : ℤ) < D ^ 2 * Q * P.coeff (d + 1) := by rw [hA]; positivity
    exact pos_of_mul_pos_right h1 (by positivity)
  have hPd : P.natDegree = d + 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hApos.ne'
    refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hcoef k
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hGd]; exact hn)] at h1
    have h2 : (D ^ 2 * Q : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  have hPl : P.leadingCoeff = P.coeff (d + 1) := by rw [leadingCoeff, hPd]
  obtain ⟨u, v, s, huv, hc, hs⟩ := hC P R Q hP hPd (by rw [hPl]; exact hApos) (by
    intro q hq1 hq2 p hp hdvd
    have hDl : ∀ {n : ℕ}, p ∣ n → n ∣ Q → p ∣ Q := fun h1 h2 ↦ h1.trans h2
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · refine hDl ((hp.dvd_factorial).2 ((Nat.le_of_dvd hq1 h1).trans hq2)) ?_
      exact ⟨(d + 1).factorial * D * l, by rw [hQ]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
    · exact hDl h1 ⟨C.factorial * D * l, by rw [hQ]; ring⟩
    · have h2 : D ^ 2 * Q * P.leadingCoeff.toNat = l * (D * Q) ^ (d + 1) := by
        have h3 : ((P.leadingCoeff.toNat : ℕ) : ℤ) = P.coeff (d + 1) := by
          rw [hPl]; exact Int.toNat_of_nonneg hApos.le
        have h4 := hA
        rw [← h3] at h4
        exact_mod_cast h4
      have h3 : p ∣ l * (D * Q) ^ (d + 1) := by rw [← h2]; exact h1.mul_left _
      rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
      · exact hDl h4 ⟨C.factorial * (d + 1).factorial * D, by rw [hQ]; ring⟩
      · rcases (Nat.Prime.dvd_mul hp).1 (hp.dvd_of_dvd_pow h4) with h5 | h5
        · exact hDl h5 ⟨C.factorial * (d + 1).factorial * l, by rw [hQ]; ring⟩
        · exact h5) fun u ↦ c (m + D ^ 2 * Q * u)
  have hK0 : 0 < D ^ 2 * Q := by positivity
  refine ⟨m + D ^ 2 * Q * u, m + D ^ 2 * Q * v, z₁ + D * Q * s, by omega, by omega, ?_, hc, ?_⟩
  · intro h1
    exact huv (Nat.eq_of_mul_eq_mul_left hK0 (Nat.add_left_cancel h1))
  · have h1 := congrArg (eval (s : ℤ)) hGP
    rw [hg, comp_assoc, eval_comp] at h1
    simp only [add_comp, X_comp, C_comp, eval_add, eval_mul, eval_C, eval_X] at h1
    rw [← hs] at h1
    push_cast
    rw [show (z₁ : ℤ) + D * Q * s = D * Q * s + z₁ by ring, h1]
    ring

theorem exists_pow_sum (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (c : ℕ → Fin r) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ x + y = z ^ k := by
  obtain ⟨x, y, z, hx, hy, hxy, hc, h⟩ := exists_sum_eq_eval (X ^ k)
    (by rw [natDegree_X_pow]; exact hk) (by rw [leadingCoeff_X_pow]; exact one_pos)
    ⟨0, by simp [zero_pow (show k ≠ 0 by omega)]⟩ r c
  refine ⟨x, y, z, hx, hy, hxy, hc, ?_⟩
  rw [eval_pow, eval_X] at h
  exact_mod_cast h

end SumPoly

/--
Is it true that, in any finite colouring of the integers, there must be two integers $x\neq y$ of
the same colour such that $x+y$ is a square?

Equivalently, the graph on the positive integers joining $m$ and $n$ when $m+n$ is a square has
infinite chromatic number. Erdős, Sárközy, and Sós [ESS89] proved this for $2$ or $3$ colours.
The answer is yes, as proved by Khalfalah and Szemerédi [KhSz06].

We colour the positive integers, as in [ESS89].
-/
theorem erdos_439_square :
    ∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧
      IsSquare (x + y) := by
  intro r c
  obtain ⟨x, y, z, hx, hy, hxy, hc, h⟩ := SumPoly.exists_pow_sum 2 (by norm_num) r c
  exact ⟨x, y, hx, hy, hxy, hc, z, by rw [h, sq]⟩

/--
What about a $k$th power? In any finite colouring of the positive integers, there are $x\neq y$
of the same colour such that $x+y$ is a $k$th power.

This also follows from Khalfalah and Szemerédi [KhSz06], who prove the result with $x+y=z^2$
replaced by $x+y=f(z)$ for suitable non-constant $f\in\mathbb{Z}[z]$, including $f(z)=z^k$.
-/
theorem erdos_439_pow (k : ℕ) (hk : 1 ≤ k) :
    ∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧
      ∃ z : ℕ, x + y = z ^ k := by
  intro r c
  obtain ⟨x, y, z, hx, hy, hxy, hc, h⟩ := SumPoly.exists_pow_sum k hk r c
  exact ⟨x, y, hx, hy, hxy, hc, z, h⟩

end
end


/-- Erdős Problem 439: in any finite colouring of the positive integers there are `x ≠ y` of the same
colour whose sum is a square, and likewise for `k`th powers for every `k ≥ 1`. -/
theorem erdos_439 :
    (∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ IsSquare (x + y)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ,
      0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ ∃ z : ℕ, x + y = z ^ k :=
  ⟨erdos_439_square, erdos_439_pow⟩

#print axioms erdos_439
-- 'Erdos439.erdos_439' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos439
