import Mathlib

namespace Erdos1199

/-
# Erdős Problem 1199

Is it true that in any $2$-colouring of $\mathbb{N}$ there exists an infinite set $A$ such that all
elements of $A+A$ are the same colour?

The answer is **yes**, as Huang, Lian, Shao, Xiao, Xu and Zhang proved. `erdos_1199` shows that for
every $2$-colouring of $\mathbb{N}$ there is an infinite set $A$ for which all elements of $A+A$,
including the doubles $a+a$, have the same colour.

Formalised by Mira Leung in `miraleung/formal-conjectures-proofs` (`erdos-1199/Solution.lean`); the
2 modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. No mathematical content is changed.

Declarations that `erdos_1199` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos1199/Proof.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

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

open Pointwise _root_.Filter
open scoped _root_.Topology

namespace Erdos1199Proof

/-! ### Part 1: Infinite Ramsey's Theorem for Pairs -/

private lemma ramsey_step {α : Type*} [Finite α] (col : ℕ → ℕ → α)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ x ∈ S, ∃ S' ⊆ S, ∃ c : α, S'.Infinite ∧ ∀ y ∈ S', x < y ∧ col x y = c := by
  obtain ⟨x, hx⟩ := hS.nonempty
  let S₁ : Set ℕ := {y ∈ S | x < y}
  have hS₁ : S₁.Infinite := by
    refine (hS.sdiff (Set.finite_le_nat x)).mono ?_
    intro y ⟨hyS, hynle⟩
    exact ⟨hyS, Nat.lt_of_not_ge hynle⟩
  have : Infinite S₁ := hS₁.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun y : S₁ => col x y.1)
  have hc_inf : ({y : S₁ | col x y.1 = c}).Infinite := Set.infinite_coe_iff.mp hc
  let S' : Set ℕ := Subtype.val '' {y : S₁ | col x y.1 = c}
  refine ⟨x, hx, S', ?_, c, hc_inf.image Subtype.val_injective.injOn, ?_⟩
  · rintro _ ⟨⟨y, hyS, _⟩, _, rfl⟩
    exact hyS
  · rintro _ ⟨⟨y, _, hxy⟩, hyc, rfl⟩
    exact ⟨hxy, hyc⟩

private lemma ramsey_pairs {α : Type*} [Finite α] (col : ℕ → ℕ → α) :
    ∃ (seq : ℕ → ℕ) (c : α), StrictMono seq ∧ ∀ i j, i < j → col (seq i) (seq j) = c := by
  classical
  let State := {t : ℕ × Set ℕ × α // t.2.1.Infinite ∧ ∀ y ∈ t.2.1, t.1 < y ∧ col t.1 y = t.2.2}
  let init : State :=
    let h := ramsey_step col Set.univ Set.infinite_univ
    ⟨(h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2.choose),
      h.choose_spec.2.choose_spec.2.choose_spec⟩
  let next : State → State := fun st =>
    let h := ramsey_step col st.1.2.1 st.2.1
    ⟨(h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2.choose),
      h.choose_spec.2.choose_spec.2.choose_spec⟩
  let st : ℕ → State := Nat.rec init (fun _ prev => next prev)
  have hmem_next : ∀ n, (st (n + 1)).1.1 ∈ (st n).1.2.1 := fun n =>
    (ramsey_step col (st n).1.2.1 (st n).2.1).choose_spec.1
  have hsub_next : ∀ n, (st (n + 1)).1.2.1 ⊆ (st n).1.2.1 := fun n =>
    (ramsey_step col (st n).1.2.1 (st n).2.1).choose_spec.2.choose_spec.1
  have hsub : ∀ {i j}, i ≤ j → (st j).1.2.1 ⊆ (st i).1.2.1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hsub_next _).trans ih
  have hxs_prop : ∀ {i j}, i < j →
      (st i).1.1 < (st j).1.1 ∧ col (st i).1.1 (st j).1.1 = (st i).1.2.2 := by
    intro i j hij
    have hj_mem : (st j).1.1 ∈ (st i).1.2.1 := by
      have hj1 : j = (j - 1) + 1 := by omega
      rw [hj1]
      exact hsub (by omega) (hmem_next (j - 1))
    exact (st i).2.2 _ hj_mem
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun n => (st n).1.2.2)
  let I : Set ℕ := {n | (st n).1.2.2 = c}
  have hI : I.Infinite := Set.infinite_coe_iff.mp hc
  refine ⟨fun k => (st (Nat.nth (· ∈ I) k)).1.1, c, ?_, ?_⟩
  · intro i j hij
    exact (hxs_prop (Nat.nth_strictMono hI hij)).1
  · intro i j hij
    have h1 := (hxs_prop (Nat.nth_strictMono hI hij)).2
    have h2 : (st (Nat.nth (· ∈ I) i)).1.2.2 = c := Nat.nth_mem_of_infinite hI i
    exact h1.trans h2

/-! ### Part 2: Thick-Color Owings Theorem -/

private def HasMonoSumset (c : ℕ → Bool) (j : Bool) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧ ∀ x ∈ B, ∀ y ∈ B, c (x + y) = j

private def IsThick (S : Set ℕ) : Prop :=
  ∀ L N : ℕ, ∃ n ≥ N, ∀ k < L, n + k ∈ S

private def AtMostOne (c : ℕ → Bool) (j : Bool) (K M : ℕ) : Prop :=
  ∀ s₁ < M, ∀ s₂ < M, c (2 * (K + s₁)) = j → c (2 * (K + s₂)) = j → s₁ = s₂

private lemma lem_local (c : ℕ → Bool) (j : Bool) (hno : ¬ HasMonoSumset c j) :
    ∃ C : ℕ, ∀ K M x : ℕ, AtMostOne c (!j) K M →
      C < x → 2 * K < x → x + C < 2 * (K + M) → c (2 * x) = !j := by
  classical
  by_contra h
  push Not at h
  have hstep : ∀ C : ℕ, ∃ K M x : ℕ, AtMostOne c (!j) K M ∧
      C < x ∧ 2 * K < x ∧ x + C < 2 * (K + M) ∧ c (2 * x) = j := by
    intro C
    obtain ⟨K, M, x, hamo, hCx, hKx, hxM, hne⟩ := h C
    refine ⟨K, M, x, hamo, hCx, hKx, hxM, ?_⟩
    cases hc : c (2 * x) <;> cases j <;> simp_all
  let State := {t : ℕ × ℕ × ℕ × ℕ //
    AtMostOne c (!j) t.2.1 t.2.2.1 ∧ t.1 < t.2.2.2 ∧ 2 * t.2.1 < t.2.2.2 ∧
      t.2.2.2 + t.1 < 2 * (t.2.1 + t.2.2.1) ∧ c (2 * t.2.2.2) = j}
  let mkState : ℕ → State := fun C =>
    let e := hstep C
    ⟨(C, e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.choose),
      e.choose_spec.choose_spec.choose_spec⟩
  let seq : ℕ → State := Nat.rec (mkState 0) (fun _ prev => mkState (prev.1.2.2.2 + 1))
  let C : ℕ → ℕ := fun r => (seq r).1.1
  let K : ℕ → ℕ := fun r => (seq r).1.2.1
  let M : ℕ → ℕ := fun r => (seq r).1.2.2.1
  let x : ℕ → ℕ := fun r => (seq r).1.2.2.2
  have hC_succ : ∀ r, C (r + 1) = x r + 1 := fun _ => rfl
  have hC_lt_x : ∀ r, C r < x r := fun r => (seq r).2.2.1
  have hC_strict : StrictMono C := strictMono_nat_of_lt_succ fun r => by
    rw [hC_succ]
    have := hC_lt_x r
    omega
  have hx_lt_C : ∀ {t r}, t < r → x t < C r := by
    intro t r htr
    have htr' : t + 1 ≤ r := by omega
    have hle : C (t + 1) ≤ C r := hC_strict.monotone htr'
    rw [hC_succ] at hle
    omega
  have hx_strict : StrictMono x := fun t r htr => (hx_lt_C htr).trans (hC_lt_x r)
  obtain ⟨par, hpar⟩ := Finite.exists_infinite_fiber
    (fun r => (⟨x r % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
  let P : Set ℕ := {r | (⟨x r % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = par}
  have hP : P.Infinite := Set.infinite_coe_iff.mp hpar
  let sub : ℕ → ℕ := Nat.nth (· ∈ P)
  have hsub_strict : StrictMono sub := Nat.nth_strictMono hP
  have hsub_par : ∀ i, x (sub i) % 2 = par.1 := fun i =>
    congrArg Fin.val (Nat.nth_mem_of_infinite hP i)
  obtain ⟨idx, γ, hidx_strict, hidx_col⟩ := ramsey_pairs (fun i k => c (x (sub i) + x (sub k)))
  by_cases hγ : γ = j
  · apply hno
    refine ⟨Set.range (fun i => x (sub (idx i))),
      Set.infinite_range_of_injective (hx_strict.comp (hsub_strict.comp hidx_strict)).injective, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    rcases lt_trichotomy i k with hik | rfl | hki
    · rw [hidx_col i k hik, hγ]
    · have : x (sub (idx i)) + x (sub (idx i)) = 2 * x (sub (idx i)) := by omega
      rw [this]
      exact (seq (sub (idx i))).2.2.2.2.2
    · rw [Nat.add_comm, hidx_col k i hki, hγ]
  · have hγ' : γ = !j := by cases γ <;> cases j <;> simp_all
    let r₀ := sub (idx 0)
    let r₁ := sub (idx 1)
    let r₂ := sub (idx 2)
    have hr01 : r₀ < r₁ := hsub_strict (hidx_strict (by decide : 0 < 1))
    have hr12 : r₁ < r₂ := hsub_strict (hidx_strict (by decide : 1 < 2))
    have hr02 : r₀ < r₂ := hr01.trans hr12
    have hpar02 : x r₀ % 2 = x r₂ % 2 := (hsub_par (idx 0)).trans (hsub_par (idx 2)).symm
    have hpar12 : x r₁ % 2 = x r₂ % 2 := (hsub_par (idx 1)).trans (hsub_par (idx 2)).symm
    have hcol02 : c (x r₀ + x r₂) = !j := (hidx_col 0 2 (by decide)).trans hγ'
    have hcol12 : c (x r₁ + x r₂) = !j := (hidx_col 1 2 (by decide)).trans hγ'
    have hamo : AtMostOne c (!j) (K r₂) (M r₂) := (seq r₂).2.1
    have hKx2 : 2 * K r₂ < x r₂ := (seq r₂).2.2.2.1
    have hxM2 : x r₂ + C r₂ < 2 * (K r₂ + M r₂) := (seq r₂).2.2.2.2.1
    have hx0_lt_x1 : x r₀ < x r₁ := hx_strict hr01
    have hx0_lt_C2 : x r₀ < C r₂ := hx_lt_C hr02
    have hx1_lt_C2 : x r₁ < C r₂ := hx_lt_C hr12
    let s₀ := (x r₀ + x r₂) / 2 - K r₂
    let s₁ := (x r₁ + x r₂) / 2 - K r₂
    have hs₀_eq : 2 * (K r₂ + s₀) = x r₀ + x r₂ := by omega
    have hs₁_eq : 2 * (K r₂ + s₁) = x r₁ + x r₂ := by omega
    have hs₀_lt : s₀ < M r₂ := by omega
    have hs₁_lt : s₁ < M r₂ := by omega
    have hs_eq : s₀ = s₁ := hamo s₀ hs₀_lt s₁ hs₁_lt (by rw [hs₀_eq]; exact hcol02)
      (by rw [hs₁_eq]; exact hcol12)
    omega

private lemma owings_of_thick (c : ℕ → Bool) (j₀ : Bool)
    (hthick : IsThick {n : ℕ | c n = j₀}) :
    HasMonoSumset c false ∨ HasMonoSumset c true := by
  classical
  by_contra hno
  push Not at hno
  have hno0 : ¬ HasMonoSumset c j₀ := by cases j₀ <;> tauto
  have hno1 : ¬ HasMonoSumset c (!j₀) := by cases j₀ <;> tauto
  obtain ⟨C₀, hC₀⟩ := lem_local c j₀ hno0
  obtain ⟨C₁, hC₁⟩ := lem_local c (!j₀) hno1
  have hC₁' : ∀ K M x : ℕ, AtMostOne c j₀ K M →
      C₁ < x → 2 * K < x → x + C₁ < 2 * (K + M) → c (2 * x) = j₀ := by
    intro K M x hamo h1 h2 h3
    have := hC₁ K M x (by simpa using hamo) h1 h2 h3
    simpa using this
  let L : ℕ := C₁ + 1
  let M : ℕ → ℕ := fun n => n + L + C₀ + 2
  have hexK : ∀ (B Mval : ℕ), ∃ K : ℕ, B ≤ K ∧ ∀ s < Mval, c (2 * (K + s)) = j₀ := by
    intro B Mval
    obtain ⟨m, hmB, hm⟩ := hthick (2 * Mval + 2) (2 * B)
    refine ⟨(m + 1) / 2, by omega, fun s hs => ?_⟩
    have hidx : 2 * ((m + 1) / 2 + s) - m < 2 * Mval + 2 := by omega
    have heq : m + (2 * ((m + 1) / 2 + s) - m) = 2 * ((m + 1) / 2 + s) := by omega
    rw [← heq]
    exact hm _ hidx
  let Kseq : ∀ n, {K : ℕ // ∀ s < M n, c (2 * (K + s)) = j₀} :=
    Nat.rec
      (let e := hexK (C₀ + C₁ + 1) (M 0); ⟨e.choose, e.choose_spec.2⟩)
      (fun n prev =>
        let e := hexK (L + 3 + 2 * prev.1) (M (n + 1)); ⟨e.choose, e.choose_spec.2⟩)
  let K : ℕ → ℕ := fun n => (Kseq n).1
  have hK0 : C₀ + C₁ + 1 ≤ K 0 := (hexK (C₀ + C₁ + 1) (M 0)).choose_spec.1
  have hK_step : ∀ n, L + 3 + 2 * K n ≤ K (n + 1) := fun n =>
    (hexK (L + 3 + 2 * (Kseq n).1) (M (n + 1))).choose_spec.1
  have hK_col : ∀ n, ∀ s < M n, c (2 * (K n + s)) = j₀ := fun n => (Kseq n).2
  have hK_mono : ∀ n, K 0 ≤ K n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := hK_step n; omega
  let Good : ℕ → Prop := fun b => AtMostOne c j₀ b L
  let X : ℕ → ℕ := fun n => 2 * K n + 1
  have hX_good : ∀ n, Good (X n) := by
    intro n s₁ hs₁ s₂ _ hcol1 _
    have hamo_K : AtMostOne c (!j₀) (K n) (M n) := by
      intro t₁ ht₁ _ _ ht1col _
      have h0 := hK_col n t₁ ht₁
      rw [h0] at ht1col
      exact absurd ht1col (by cases j₀ <;> decide)
    have hcol_true : c (2 * (X n + s₁)) = !j₀ := by
      apply hC₀ (K n) (M n) (X n + s₁) hamo_K
      · have := hK_mono n; dsimp [X]; omega
      · dsimp [X]; omega
      · dsimp [X, M, L] at *; omega
    rw [hcol_true] at hcol1
    exact absurd hcol1 (by cases j₀ <;> decide)
  have hSn_nonempty : ∀ n, ((Finset.range (K (n + 1))).filter Good).Nonempty := by
    intro n
    refine ⟨X n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hX_good n⟩⟩
    have := hK_step n
    dsimp [X, L] at *
    omega
  let a : ℕ → ℕ := fun n => ((Finset.range (K (n + 1))).filter Good).max' (hSn_nonempty n)
  have ha_ge_X : ∀ n, X n ≤ a n := fun n =>
    Finset.le_max' _ (X n)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hK_step n; dsimp [X, L] at *; omega),
        hX_good n⟩)
  have ha_mem : ∀ n, a n ∈ (Finset.range (K (n + 1))).filter Good := fun n =>
    Finset.max'_mem _ (hSn_nonempty n)
  have ha_lt_K : ∀ n, a n < K (n + 1) := fun n =>
    Finset.mem_range.mp (Finset.mem_filter.mp (ha_mem n)).1
  have ha_good : ∀ n, Good (a n) := fun n => (Finset.mem_filter.mp (ha_mem n)).2
  have ha_max : ∀ n b, b < K (n + 1) → Good b → b ≤ a n := fun n b hb hgb =>
    Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hgb⟩)
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    have h1 := ha_lt_K n
    have h2 := ha_ge_X (n + 1)
    dsimp [X] at h2
    omega
  let z : ℕ → ℕ := fun n => 2 * a n + 1
  have hz_strict : StrictMono z := fun i k hik => by
    have := ha_strict hik
    dsimp [z]
    omega
  have hz_col : ∀ n, ∀ s < L, c (2 * (z n + s)) = j₀ := by
    intro n s hs
    apply hC₁' (a n) L (z n + s) (ha_good n)
    · have h1 := ha_ge_X n; have h2 := hK_mono n; dsimp [z, X] at *; omega
    · dsimp [z]; omega
    · dsimp [z, L] at *; omega
  obtain ⟨idx, v, hidx_strict, hidx_col⟩ :=
    ramsey_pairs (fun r t => (fun s : Fin L => c ((z r + s.1) + (z t + s.1))))
  by_cases hv : ∃ s : Fin L, v s = j₀
  · obtain ⟨s, hs⟩ := hv
    apply hno0
    refine ⟨Set.range (fun p => z (idx p) + s.1),
      Set.infinite_range_of_injective
        (fun p q hpq => hidx_strict.injective (hz_strict.injective (by omega))), ?_⟩
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have := congrFun (hidx_col p q hpq) s
      exact this.trans hs
    · have heq : (z (idx p) + s.1) + (z (idx p) + s.1) = 2 * (z (idx p) + s.1) := by omega
      rw [heq]
      exact hz_col (idx p) s.1 s.2
    · rw [Nat.add_comm]
      have := congrFun (hidx_col q p hqp) s
      exact this.trans hs
  · push Not at hv
    have hv1 : ∀ s : Fin L, v s = !j₀ := by
      intro s
      have hne := hv s
      cases hvs : v s <;> cases j₀ <;> simp_all
    let n₀ := idx 0
    let k := a n₀ + 1
    let n := idx k
    have hk_pos : 0 < k := by omega
    have hk_le_n : k ≤ n := hidx_strict.id_le k
    let α := a n₀ + a n + 1
    have hα_col : ∀ s < L, c (2 * (α + s)) = !j₀ := by
      intro s hs
      have heq : 2 * (α + s) = (z n₀ + s) + (z n + s) := by dsimp [α, z]; omega
      rw [heq]
      have := congrFun (hidx_col 0 k hk_pos) ⟨s, hs⟩
      exact this.trans (hv1 ⟨s, hs⟩)
    have hα_good : Good α := by
      intro s₁ hs₁ _ _ hcol1 _
      rw [hα_col s₁ hs₁] at hcol1
      exact absurd hcol1 (by cases j₀ <;> decide)
    have hα_ge : K (n + 1) ≤ α := by
      by_contra hlt
      push Not at hlt
      have := ha_max n α hlt hα_good
      dsimp [α] at this
      omega
    have hα_lt : α < K (n + 1) + M (n + 1) := by
      have han := ha_lt_K n
      dsimp [α, M, k] at *
      omega
    have hfalse : c (2 * α) = j₀ := by
      have ht : α - K (n + 1) < M (n + 1) := by omega
      have heq : K (n + 1) + (α - K (n + 1)) = α := by omega
      rw [← heq]
      exact hK_col (n + 1) (α - K (n + 1)) ht
    have htrue : c (2 * α) = !j₀ := by
      simpa using hα_col 0 (by dsimp [L]; omega)
    rw [hfalse] at htrue
    exact absurd htrue (by cases j₀ <;> decide)

/-! ### Part 3: Ultrafilter Semigroup and Affine Shift Space -/

private noncomputable def uadd (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind (fun n => q.map (n + ·))

private noncomputable def uD (p : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.map (2 * ·)

private def Nstar : Set (Ultrafilter ℕ) :=
  {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ cofinite}

private lemma mem_uadd_iff (p q : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ uadd p q ↔ {n : ℕ | {m : ℕ | n + m ∈ A} ∈ q} ∈ p := by
  rfl

private lemma mem_uD_iff (p : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ uD p ↔ {n : ℕ | 2 * n ∈ A} ∈ p := by
  rfl

private lemma uadd_assoc (p q r : Ultrafilter ℕ) :
    uadd (uadd p q) r = uadd p (uadd q r) := by
  ext A
  simp only [mem_uadd_iff]
  refine iff_of_eq (congrArg (· ∈ p) ?_)
  ext n
  change {m : ℕ | {l : ℕ | (n + m) + l ∈ A} ∈ r} ∈ q ↔
    {m : ℕ | {l : ℕ | n + (m + l) ∈ A} ∈ r} ∈ q
  refine iff_of_eq (congrArg (· ∈ q) ?_)
  ext m
  refine iff_of_eq (congrArg (· ∈ r) ?_)
  ext l
  simp [Nat.add_assoc]

private lemma continuous_uadd_left (q : Ultrafilter ℕ) :
    Continuous (fun p : Ultrafilter ℕ => uadd p q) := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic {n : ℕ | {m : ℕ | n + m ∈ A} ∈ q}

private lemma mem_Nstar_iff (p : Ultrafilter ℕ) :
    p ∈ Nstar ↔ ∀ k : ℕ, {k}ᶜ ∈ p := by
  exact le_cofinite_iff_compl_singleton_mem

private lemma Nstar_nonempty : Nstar.Nonempty :=
  ⟨hyperfilter ℕ, hyperfilter_le_cofinite⟩

private lemma Nstar_isClosed : IsClosed Nstar := by
  rw [← isOpen_compl_iff]
  have hEq : Nstarᶜ = ⋃ n : ℕ, {p : Ultrafilter ℕ | ({n} : Set ℕ) ∈ p} := by
    ext p
    simp only [Set.mem_compl_iff, mem_Nstar_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    push Not
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      by_contra hnot
      exact hk (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    · rintro ⟨k, hk⟩
      exact ⟨k, fun hck => (Ultrafilter.compl_mem_iff_notMem.mp hck) hk⟩
  rw [hEq]
  exact isOpen_iUnion fun n => ultrafilter_isOpen_basic {n}

private lemma uadd_mem_Nstar_right (p : Ultrafilter ℕ) {q : Ultrafilter ℕ} (hq : q ∈ Nstar) :
    uadd p q ∈ Nstar := by
  rw [mem_Nstar_iff]
  intro k
  rw [mem_uadd_iff]
  have huniv : {n : ℕ | {m : ℕ | n + m ∈ ({k}ᶜ : Set ℕ)} ∈ q} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hfin : ({m : ℕ | n + m = k}).Finite :=
      (Set.finite_singleton (k - n)).subset fun m hm => by
        change n + m = k at hm
        simp; omega
    have hcof : {m : ℕ | n + m ∈ ({k}ᶜ : Set ℕ)} ∈ cofinite := by
      rw [mem_cofinite]
      convert hfin using 1
      ext m; simp
    exact hq hcof
  rw [huniv]
  exact Filter.univ_mem

private lemma uD_mem_Nstar {p : Ultrafilter ℕ} (hp : p ∈ Nstar) : uD p ∈ Nstar := by
  rw [mem_Nstar_iff]
  intro k
  rw [mem_uD_iff]
  have hcof : {n : ℕ | 2 * n ∈ ({k}ᶜ : Set ℕ)} ∈ cofinite := by
    rw [mem_cofinite]
    refine (Set.finite_singleton (k / 2)).subset fun n hn => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_not] at hn
    simp; omega
  exact hp hcof

private lemma exists_idempotent_of_closed_subsemigroup (S : Set (Ultrafilter ℕ))
    (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSadd : ∀ p ∈ S, ∀ q ∈ S, uadd p q ∈ S) :
    ∃ e ∈ S, uadd e e = e := by
  let F : Set (Set (Ultrafilter ℕ)) :=
    {K | K ⊆ S ∧ K.Nonempty ∧ IsClosed K ∧ ∀ p ∈ K, ∀ q ∈ K, uadd p q ∈ K}
  have hSF : S ∈ F := ⟨Set.Subset.rfl, hSne, hScl, hSadd⟩
  obtain ⟨K₀, hK₀S, hK₀min⟩ := zorn_superset_nonempty F (fun c hcF hcChain hcne => by
    have : Nonempty c := hcne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := fun A hA B hB => by
      rcases hcChain.total hA hB with hAB | hBA
      · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
    have hne : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun U hU => (hcF hU).2.1)
        (fun U hU => (hcF hU).2.2.1.isCompact)
        (fun U hU => (hcF hU).2.2.1)
    refine ⟨⋂₀ c, ⟨?_, hne, isClosed_sInter fun U hU => (hcF hU).2.2.1, ?_⟩,
      fun U hU => Set.sInter_subset_of_mem hU⟩
    · obtain ⟨U, hU⟩ := hcne
      exact (Set.sInter_subset_of_mem hU).trans (hcF hU).1
    · intro p hp q hq U hU
      exact (hcF hU).2.2.2 p (hp U hU) q (hq U hU)) S hSF
  obtain ⟨e, heK⟩ := hK₀min.prop.2.1
  let K₁ : Set (Ultrafilter ℕ) := (fun p => uadd p e) '' K₀
  have hK₁_sub : K₁ ⊆ K₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact hK₀min.prop.2.2.2 p hp e heK
  have hK₁_F : K₁ ∈ F := by
    refine ⟨hK₁_sub.trans hK₀S, ⟨uadd e e, e, heK, rfl⟩,
      (hK₀min.prop.2.2.1.isCompact.image (continuous_uadd_left e)).isClosed, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    refine ⟨uadd (uadd p e) q, hK₀min.prop.2.2.2 _ (hK₀min.prop.2.2.2 p hp e heK) q hq, ?_⟩
    dsimp only
    rw [uadd_assoc]
  have hK₁_eq : K₁ = K₀ := hK₀min.eq_of_subset hK₁_F hK₁_sub
  let K₂ : Set (Ultrafilter ℕ) := {p ∈ K₀ | uadd p e = e}
  have hK₂_sub : K₂ ⊆ K₀ := fun _ hp => hp.1
  have hK₂_ne : K₂.Nonempty := by
    have heK₁ : e ∈ K₁ := hK₁_eq.symm ▸ heK
    obtain ⟨p, hp, hpe⟩ := heK₁
    exact ⟨p, hp, hpe⟩
  have hK₂_cl : IsClosed K₂ :=
    hK₀min.prop.2.2.1.inter (isClosed_eq (continuous_uadd_left e) continuous_const)
  have hK₂_F : K₂ ∈ F := by
    refine ⟨hK₂_sub.trans hK₀S, hK₂_ne, hK₂_cl, ?_⟩
    intro p ⟨hpK, hpe⟩ q ⟨hqK, hqe⟩
    refine ⟨hK₀min.prop.2.2.2 p hpK q hqK, ?_⟩
    rw [uadd_assoc, hqe, hpe]
  have hK₂_eq : K₂ = K₀ := hK₀min.eq_of_subset hK₂_F hK₂_sub
  have heK₂ : e ∈ K₂ := hK₂_eq.symm ▸ heK
  exact ⟨e, hK₀S heK, heK₂.2⟩

private lemma exists_mem_Nstar_of_infinite {B : Set ℕ} (hB : B.Infinite) :
    ∃ p ∈ Nstar, B ∈ p := by
  have hne : (cofinite ⊓ Filter.principal B).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : B ⊆ sᶜ := fun x hx hxs => by
      have : x ∈ s ∩ B := ⟨hxs, hx⟩
      rw [hemp] at this
      exact this
    exact hB ((mem_cofinite.mp hs).subset hsub)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le (cofinite ⊓ Filter.principal B)
  refine ⟨p, hp.trans inf_le_left, ?_⟩
  exact (hp.trans inf_le_right) (Filter.mem_principal_self B)

private lemma lem_diagonal_recursion {A : Set ℕ} {p : Ultrafilter ℕ} (hp : p ∈ Nstar)
    (hadd : A ∈ uadd p p) (hD : A ∈ uD p) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ i j, i ≤ j → v i + v j ∈ A := by
  classical
  let K : Set ℕ := {n : ℕ | {m : ℕ | n + m ∈ A} ∈ p}
  let H : Set ℕ := {n : ℕ | 2 * n ∈ A}
  have hK : K ∈ p := (mem_uadd_iff p p A).mp hadd
  have hH : H ∈ p := (mem_uD_iff p A).mp hD
  have hHK : H ∩ K ∈ p := Filter.inter_mem hH hK
  have hstep : ∀ (prev : List ℕ), (∀ x ∈ prev, x ∈ K) →
      ∃ w : ℕ, w ∈ H ∧ w ∈ K ∧ (∀ x ∈ prev, x < w ∧ x + w ∈ A) := by
    intro prev hprev
    let S₁ : Set ℕ := ⋂ x ∈ prev, {m : ℕ | x + m ∈ A}
    have hS₁ : S₁ ∈ p :=
      (Filter.biInter_mem (prev.finite_toSet)).mpr fun x hx => hprev x hx
    let bound : ℕ := prev.foldr max 0
    have hS₂ : {m : ℕ | bound < m} ∈ p := by
      apply hp
      rw [mem_cofinite]
      convert Set.finite_le_nat bound using 1
      ext m; simp
    have hmem : (H ∩ K) ∩ (S₁ ∩ {m : ℕ | bound < m}) ∈ p :=
      Filter.inter_mem hHK (Filter.inter_mem hS₁ hS₂)
    obtain ⟨w, ⟨hwH, hwK⟩, hwS₁, hwgt⟩ := Ultrafilter.nonempty_of_mem hmem
    change bound < w at hwgt
    refine ⟨w, hwH, hwK, fun x hx => ?_⟩
    have hxle : x ≤ bound := by
      clear hwS₁ hwgt hS₁ hS₂ hmem hprev
      induction prev with
      | nil => simp at hx
      | cons a l ih =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxl
        · exact le_max_left _ _
        · exact (ih hxl).trans (le_max_right _ _)
    have hwA : x + w ∈ A := (Set.mem_iInter₂.mp hwS₁) x hx
    exact ⟨by omega, hwA⟩
  let RecState (n : ℕ) :=
    {v : Fin n → ℕ // (∀ i, v i ∈ K) ∧ (∀ i j, i < j → v i < v j) ∧
      (∀ i j, i ≤ j → v i + v j ∈ A)}
  let recSeq : ∀ n, RecState n :=
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      (fun n prev =>
        let prevList := List.ofFn prev.1
        have hpl : ∀ x ∈ prevList, x ∈ K := by
          intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          exact prev.2.1 i
        let e := hstep prevList hpl
        let w := e.choose
        let hw := e.choose_spec
        ⟨Fin.snoc prev.1 w,
          fun i => Fin.lastCases (by simpa using hw.2.1) (fun j => by simpa using prev.2.1 j) i,
          fun i j hij => by
            revert i hij
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · refine Fin.lastCases (fun hlt => absurd hlt (lt_irrefl _)) (fun i' _ => ?_)
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact (hw.2.2 (prev.1 i') (List.mem_ofFn.mpr ⟨i', rfl⟩)).1
            · refine Fin.lastCases (fun hlt => absurd hlt (not_lt.mpr (Fin.le_last _)))
                (fun i' hlt => ?_)
              simp only [Fin.snoc_castSucc]
              exact prev.2.2.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp hlt),
          fun i j hij => by
            revert i hij
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · refine Fin.lastCases ?_ (fun i' _ => ?_)
              · intro _
                simp only [Fin.snoc_last]
                have : w + w = 2 * w := by omega
                rw [this]
                exact hw.1
              · simp only [Fin.snoc_castSucc, Fin.snoc_last]
                exact (hw.2.2 (prev.1 i') (List.mem_ofFn.mpr ⟨i', rfl⟩)).2
            · refine Fin.lastCases (fun hle => absurd hle (not_le.mpr (Fin.castSucc_lt_last j')))
                (fun i' hle => ?_)
              simp only [Fin.snoc_castSucc]
              exact prev.2.2.2 i' j' (Fin.castSucc_le_castSucc_iff.mp hle)⟩)
  have hcompat : ∀ n (i : Fin n), (recSeq (n + 1)).1 i.castSucc = (recSeq n).1 i := by
    intro n i
    simp [recSeq, Fin.snoc_castSucc]
  have hcompat_le : ∀ {m n} (hmn : m ≤ n) (i : Fin m),
      (recSeq n).1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (recSeq m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | step h ih =>
      intro i
      exact (hcompat _ ⟨i.1, lt_of_lt_of_le i.2 h⟩).trans (ih i)
  refine ⟨fun k => (recSeq (k + 1)).1 (Fin.last k), ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hi : (recSeq (i + 1)).1 (Fin.last i) = (recSeq (j + 1)).1 ⟨i, by omega⟩ :=
      (hcompat_le (by omega : i + 1 ≤ j + 1) (Fin.last i)).symm
    rw [hi]
    exact (recSeq (j + 1)).2.2.1 ⟨i, by omega⟩ (Fin.last j) (by simp [Fin.lt_def, hij])
  · intro i j hij
    dsimp only
    have hi : (recSeq (i + 1)).1 (Fin.last i) = (recSeq (j + 1)).1 ⟨i, by omega⟩ :=
      (hcompat_le (by omega : i + 1 ≤ j + 1) (Fin.last i)).symm
    rw [hi]
    exact (recSeq (j + 1)).2.2.2 ⟨i, by omega⟩ (Fin.last j) (by simp [Fin.le_def, hij])

/-! #### The Affine Shift Space `X` -/

private abbrev Idx := {p : ℕ × ℕ // 0 < p.1 ∧ p.2 < p.1}

private abbrev X := Idx × ℤ → Bool

private def shiftT (x : X) : X := fun ⟨sr, t⟩ => x (sr, t + 1)

private def invJ (x : X) : X := fun i => !(x i)

private def Δ₂ (x : X) : X := fun ⟨⟨⟨s, r⟩, hs, hr⟩, t⟩ =>
  x (⟨(2 * s, s * (t % 2).toNat + r), by omega, by
    have h1 : 0 ≤ t % 2 := Int.emod_nonneg t (by omega)
    have h2 : t % 2 < 2 := Int.emod_lt_of_pos t (by omega)
    have h3 : (t % 2).toNat < 2 := by omega
    nlinarith⟩, t / 2)

private lemma shiftT_iterate (n : ℕ) (x : X) (sr : Idx) (t : ℤ) :
    (shiftT^[n] x) (sr, t) = x (sr, t + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftT]
    congr 1
    exact Prod.ext rfl (by omega)

private lemma continuous_shiftT : Continuous shiftT :=
  continuous_pi fun ⟨sr, t⟩ => continuous_apply (sr, t + 1)

private lemma continuous_invJ : Continuous invJ :=
  continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i)

private lemma continuous_Δ₂ : Continuous Δ₂ :=
  continuous_pi fun ⟨⟨⟨_, _⟩, _, _⟩, _⟩ => continuous_apply _

private lemma invJ_involutive (x : X) : invJ (invJ x) = x := by
  funext i; simp [invJ]

private lemma invJ_ne_self (x : X) : invJ x ≠ x := by
  intro h
  let i₀ : Idx × ℤ := (⟨(1, 0), by decide, by decide⟩, 0)
  have := congrFun h i₀
  simp [invJ] at this

private lemma invJ_shiftT (x : X) : invJ (shiftT x) = shiftT (invJ x) := rfl

private lemma invJ_shiftT_iterate (n : ℕ) (x : X) :
    invJ (shiftT^[n] x) = shiftT^[n] (invJ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

private lemma Δ₂_invJ (x : X) : Δ₂ (invJ x) = invJ (Δ₂ x) := by
  funext ⟨⟨⟨_, _⟩, _, _⟩, _⟩; rfl

private lemma Δ₂_shiftT_iterate (n : ℕ) (x : X) :
    Δ₂ (shiftT^[n] x) = shiftT^[2 * n] (Δ₂ x) := by
  funext ⟨⟨⟨s, r⟩, hs, hr⟩, t⟩
  simp only [Δ₂, shiftT_iterate]
  have hdiv : (t + ↑(2 * n)) / 2 = t / 2 + ↑n := by omega
  congr 1
  refine Prod.ext ?_ hdiv.symm
  apply Subtype.ext
  simp

private noncomputable def uact (p : Ultrafilter ℕ) (x : X) : X :=
  fun i => @decide ({n : ℕ | (shiftT^[n] x) i = true} ∈ p) (Classical.propDecidable _)

private lemma uact_apply_eq_true (p : Ultrafilter ℕ) (x : X) (i : Idx × ℤ) :
    uact p x i = true ↔ {n : ℕ | (shiftT^[n] x) i = true} ∈ p := by
  simp [uact]

private lemma uact_apply_eq_iff (p : Ultrafilter ℕ) (x : X) (i : Idx × ℤ) (γ : Bool) :
    uact p x i = γ ↔ {n : ℕ | (shiftT^[n] x) i = γ} ∈ p := by
  cases γ
  · simp only [Bool.eq_false_iff, ne_eq, uact_apply_eq_true, ← Ultrafilter.compl_mem_iff_notMem]
    refine iff_of_eq (congrArg (· ∈ p) ?_)
    ext n
    simp
  · exact uact_apply_eq_true p x i

private lemma tendsto_uact (p : Ultrafilter ℕ) (x : X) :
    Tendsto (fun n : ℕ => shiftT^[n] x) (p : Filter ℕ) (𝓝 (uact p x)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [nhds_discrete, tendsto_pure]
  exact (uact_apply_eq_iff p x i (uact p x i)).mp rfl

private lemma continuous_uact_left (x : X) : Continuous (fun p : Ultrafilter ℕ => uact p x) := by
  refine continuous_pi fun i => continuous_discrete_rng.mpr fun b => ?_
  have hEq : (fun p : Ultrafilter ℕ => uact p x i) ⁻¹' {b} =
      {p : Ultrafilter ℕ | {n : ℕ | (shiftT^[n] x) i = b} ∈ p} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact uact_apply_eq_iff p x i b
  rw [hEq]
  exact ultrafilter_isOpen_basic _

private lemma uact_pure (k : ℕ) (x : X) : uact (pure k) x = shiftT^[k] x := by
  funext i
  cases h : (shiftT^[k] x) i
  · rw [uact_apply_eq_iff]; simpa using h
  · rw [uact_apply_eq_iff]; simpa using h

private lemma uact_uadd (p q : Ultrafilter ℕ) (x : X) :
    uact (uadd p q) x = uact p (uact q x) := by
  funext ⟨sr, t⟩
  apply Bool.eq_iff_iff.mpr
  rw [uact_apply_eq_true, uact_apply_eq_true, mem_uadd_iff]
  change {n : ℕ | {m : ℕ | (shiftT^[n + m] x) (sr, t) = true} ∈ q} ∈ p ↔
    {n : ℕ | (shiftT^[n] (uact q x)) (sr, t) = true} ∈ p
  refine iff_of_eq (congrArg (· ∈ p) ?_)
  ext n
  change {m : ℕ | (shiftT^[n + m] x) (sr, t) = true} ∈ q ↔
    (shiftT^[n] (uact q x)) (sr, t) = true
  rw [shiftT_iterate, uact_apply_eq_true]
  refine iff_of_eq (congrArg (· ∈ q) ?_)
  ext m
  change (shiftT^[n + m] x) (sr, t) = true ↔ (shiftT^[m] x) (sr, t + n) = true
  rw [shiftT_iterate, shiftT_iterate, Nat.cast_add, add_assoc]

private lemma uact_invJ (p : Ultrafilter ℕ) (x : X) :
    uact p (invJ x) = invJ (uact p x) := by
  funext i
  cases h : uact p x i
  · simp only [invJ, h, Bool.not_false]
    rw [uact_apply_eq_iff] at h ⊢
    convert h using 1
    ext n
    change (shiftT^[n] (invJ x)) i = true ↔ (shiftT^[n] x) i = false
    rw [← invJ_shiftT_iterate]
    simp [invJ]
  · simp only [invJ, h, Bool.not_true]
    rw [uact_apply_eq_iff] at h ⊢
    convert h using 1
    ext n
    change (shiftT^[n] (invJ x)) i = false ↔ (shiftT^[n] x) i = true
    rw [← invJ_shiftT_iterate]
    simp [invJ]

private lemma Δ₂_uact (p : Ultrafilter ℕ) (x : X) :
    Δ₂ (uact p x) = uact (uD p) (Δ₂ x) := by
  have h1 : Tendsto (fun n : ℕ => Δ₂ (shiftT^[n] x)) (p : Filter ℕ) (𝓝 (Δ₂ (uact p x))) :=
    (continuous_Δ₂.tendsto _).comp (tendsto_uact p x)
  have h2 : Tendsto (fun n : ℕ => Δ₂ (shiftT^[n] x)) (p : Filter ℕ) (𝓝 (uact (uD p) (Δ₂ x))) := by
    have hfun : (fun n : ℕ => Δ₂ (shiftT^[n] x)) = (fun m => shiftT^[m] (Δ₂ x)) ∘ (2 * ·) := by
      funext n
      exact Δ₂_shiftT_iterate n x
    rw [hfun]
    exact (tendsto_uact (uD p) (Δ₂ x)).comp Filter.tendsto_map
  exact tendsto_nhds_unique h1 h2

private lemma uact_mem_closed_of_invariant {M : Set X} (hMcl : IsClosed M)
    (hMinv : ∀ y ∈ M, shiftT y ∈ M) (p : Ultrafilter ℕ) {y : X} (hy : y ∈ M) :
    uact p y ∈ M := by
  have hit : ∀ n : ℕ, shiftT^[n] y ∈ M := fun n => by
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hMinv _ ih
  by_contra hnot
  have hmem : {n : ℕ | shiftT^[n] y ∈ Mᶜ} ∈ p :=
    (tendsto_uact p y) (hMcl.isOpen_compl.mem_nhds hnot)
  obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem hmem
  exact hn (hit n)

private lemma uact_mem_clopen_iff {O : Set X} (hO : IsClopen O) (p : Ultrafilter ℕ) (x : X) :
    uact p x ∈ O ↔ {n : ℕ | shiftT^[n] x ∈ O} ∈ p := by
  constructor
  · intro h
    exact (tendsto_uact p x) (hO.isOpen.mem_nhds h)
  · intro h
    by_contra hnot
    have hcomp : {n : ℕ | shiftT^[n] x ∈ Oᶜ} ∈ p :=
      (tendsto_uact p x) (hO.isClosed.isOpen_compl.mem_nhds hnot)
    obtain ⟨n, hnO, hnOc⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h hcomp)
    exact hnOc hnO

/-! #### Encoded Point `encPt` and Section 3 Main Argument -/

private def encPt (b : ℕ → Bool) : X := fun i =>
  if 0 ≤ (i.1.1.1 : ℤ) * i.2 + i.1.1.2 then b ((i.1.1.1 : ℤ) * i.2 + i.1.1.2).toNat else false

private lemma Δ₂_encPt (b : ℕ → Bool) : Δ₂ (encPt b) = encPt b := by
  funext ⟨⟨⟨s, r⟩, hs, hr⟩, t⟩
  dsimp only [Δ₂, encPt]
  have h1 : 0 ≤ t % 2 := Int.emod_nonneg t (by omega)
  have h2 : 2 * (t / 2) + t % 2 = t := by omega
  have hlin : (↑(2 * s) : ℤ) * (t / 2) + ↑(s * (t % 2).toNat + r) = (s : ℤ) * t + r := by
    push_cast
    have hto : ((t % 2).toNat : ℤ) = t % 2 := Int.toNat_of_nonneg h1
    rw [hto]
    nlinarith
  rw [hlin]

private lemma lem_no_shifted_sumset (b : ℕ → Bool)
    (hno : ¬ HasMonoSumset b false ∧ ¬ HasMonoSumset b true)
    (R : ℤ) (n : ℕ → ℕ) (hn : StrictMono n) (γ : Bool)
    (hcol : ∀ i j, i ≤ j → 0 ≤ (n i : ℤ) + n j + R ∧ b (2 * ((n i : ℤ) + n j + R).toNat) = γ) :
    False := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 0 ≤ 2 * (n k₀ : ℤ) + R := by
    use (-R).toNat
    have hle : ((-R).toNat : ℤ) ≤ (n (-R).toNat : ℤ) := by exact_mod_cast hn.id_le (-R).toNat
    omega
  let m : ℕ → ℕ := fun i => (2 * (n (i + k₀) : ℤ) + R).toNat
  have hm_nonneg : ∀ i, 0 ≤ 2 * (n (i + k₀) : ℤ) + R := fun i => by
    have : n k₀ ≤ n (i + k₀) := hn.monotone (by omega)
    omega
  have hm_strict : StrictMono m := fun i j hij => by
    have hlt : n (i + k₀) < n (j + k₀) := hn (by omega)
    have hi := hm_nonneg i
    have hj := hm_nonneg j
    dsimp [m]
    omega
  have hmono : HasMonoSumset b γ := by
    refine ⟨Set.range m, Set.infinite_range_of_injective hm_strict.injective, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hsum : ∀ p q, p ≤ q → b (m p + m q) = γ := by
      intro p q hpq
      have hp := hm_nonneg p
      have hq := hm_nonneg q
      have hc := hcol (p + k₀) (q + k₀) (by omega)
      have heq : m p + m q = 2 * ((n (p + k₀) : ℤ) + n (q + k₀) + R).toNat := by
        dsimp [m]
        omega
      rw [heq]
      exact hc.2
    rcases le_total i j with hij | hji
    · exact hsum i j hij
    · rw [Nat.add_comm]; exact hsum j i hji
  cases γ
  · exact hno.1 hmono
  · exact hno.2 hmono

private lemma prop_key_identity (b : ℕ → Bool)
    (hno : ¬ HasMonoSumset b false ∧ ¬ HasMonoSumset b true)
    {p : Ultrafilter ℕ} (hp : p ∈ Nstar) :
    uact (uadd p p) (encPt (fun n => b (2 * n))) =
      invJ (uact (uD p) (encPt (fun n => b (2 * n)))) := by
  let c : ℕ → Bool := fun n => b (2 * n)
  let cpt : X := encPt c
  by_contra hne
  have hex : ∃ i : Idx × ℤ, uact (uadd p p) cpt i ≠ invJ (uact (uD p) cpt) i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨⟨⟨⟨s, r⟩, hs, hr⟩, t⟩, hdiff⟩ := hex
  let γ : Bool := uact (uadd p p) cpt (⟨(s, r), hs, hr⟩, t)
  have hγD : uact (uD p) cpt (⟨(s, r), hs, hr⟩, t) = γ := by
    dsimp [invJ] at hdiff
    cases h1 : uact (uadd p p) cpt (⟨(s, r), hs, hr⟩, t) <;>
      cases h2 : uact (uD p) cpt (⟨(s, r), hs, hr⟩, t) <;>
      simp_all [γ]
  let A : Set ℕ := {n : ℕ | (shiftT^[n] cpt) (⟨(s, r), hs, hr⟩, t) = γ ∧
    0 ≤ (s : ℤ) * (t + n) + r}
  have hnonneg_cof : {n : ℕ | 0 ≤ (s : ℤ) * (t + n) + r} ∈ cofinite := by
    rw [mem_cofinite]
    refine (Set.finite_le_nat (-t).toNat).subset fun n hn => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
    change n ≤ (-t).toNat
    by_contra hgt
    push Not at hgt
    have htn : 0 ≤ t + (n : ℤ) := by omega
    have : 0 ≤ (s : ℤ) * (t + n) + r := by nlinarith
    omega
  have hA_add : A ∈ uadd p p :=
    Filter.inter_mem ((uact_apply_eq_iff (uadd p p) cpt _ γ).mp rfl)
      ((uadd_mem_Nstar_right p hp) hnonneg_cof)
  have hA_D : A ∈ uD p :=
    Filter.inter_mem ((uact_apply_eq_iff (uD p) cpt _ γ).mp hγD)
      ((uD_mem_Nstar hp) hnonneg_cof)
  obtain ⟨v, hv_strict, hvA⟩ := lem_diagonal_recursion hp hA_add hA_D
  apply lem_no_shifted_sumset b hno ((s : ℤ) * t + r) (fun i => s * v i)
    (fun i j hij => Nat.mul_lt_mul_of_pos_left (hv_strict hij) hs) γ
  intro i j hij
  obtain ⟨hval, hnn⟩ := hvA i j hij
  have hlin : ((s * v i : ℕ) : ℤ) + (s * v j : ℕ) + ((s : ℤ) * t + r) =
      (s : ℤ) * (t + (v i + v j : ℕ)) + r := by push_cast; ring
  refine ⟨by linarith, ?_⟩
  rw [hlin]
  simp only [shiftT_iterate, cpt, encPt, hnn, ↓reduceIte, c] at hval
  exact hval

private lemma exists_clopen_half {M : Set X} (hMcl : IsClosed M) (hdisj : Disjoint M (invJ '' M)) :
    ∃ O : Set X, IsClopen O ∧ M ⊆ O ∧ ∀ x : X, x ∈ O ↔ invJ x ∉ O := by
  have hJMcl : IsClosed (invJ '' M) := (hMcl.isCompact.image continuous_invJ).isClosed
  have hexU0 : ∃ U₀ : Set X, IsClopen U₀ ∧ M ⊆ U₀ ∧ Disjoint U₀ (invJ '' M) := by
    have hloc : ∀ x ∈ M, ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ Disjoint W (invJ '' M) := by
      intro x hx
      have hxnot : x ∈ (invJ '' M)ᶜ := Set.disjoint_left.mp hdisj hx
      obtain ⟨I, u, hu, hpi_sub⟩ := isOpen_pi_iff.mp hJMcl.isOpen_compl x hxnot
      let W : Set X := {y : X | ∀ i ∈ I, y i = x i}
      have hW_clopen : IsClopen W := by
        have hEq : W = ⋂ i ∈ I, (fun y : X => y i) ⁻¹' {x i} := by
          ext y; simp [W]
        rw [hEq]
        refine ⟨isClosed_biInter fun i _ => (isClosed_discrete _).preimage (continuous_apply i),
          isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)⟩
      have hW_sub : W ⊆ (invJ '' M)ᶜ := fun y hy =>
        hpi_sub fun i hi => by
          rw [hy i hi]
          exact (hu i hi).2
      exact ⟨W, hW_clopen, fun _ _ => rfl, Set.disjoint_left.mpr hW_sub⟩
    choose W hW using hloc
    let cov : M → Set X := fun x => W x.1 x.2
    have hcov_open : ∀ x : M, IsOpen (cov x) := fun x => (hW x.1 x.2).1.isOpen
    have hcov_sub : M ⊆ ⋃ x : M, cov x := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hW x hx).2.1⟩
    obtain ⟨t, ht⟩ := hMcl.isCompact.elim_finite_subcover cov hcov_open hcov_sub
    refine ⟨⋃ x ∈ t, cov x, ?_, ht, ?_⟩
    · exact ⟨isClosed_biUnion_finset fun x _ => (hW x.1 x.2).1.isClosed,
        isOpen_biUnion fun x _ => (hW x.1 x.2).1.isOpen⟩
    · rw [Set.disjoint_iUnion_left]
      intro x
      rw [Set.disjoint_iUnion_left]
      intro _
      exact (hW x.1 x.2).2.2
  obtain ⟨U₀, hU₀cl, hMU₀, hU₀disj⟩ := hexU0
  let U : Set X := U₀ \ (invJ ⁻¹' U₀)
  have hUcl : IsClopen U := hU₀cl.diff (hU₀cl.preimage continuous_invJ)
  have hMU : M ⊆ U := fun x hx =>
    ⟨hMU₀ hx, fun hxJ => Set.disjoint_left.mp hU₀disj hxJ ⟨x, hx, rfl⟩⟩
  have hUdisj : ∀ x, x ∈ U → invJ x ∉ U := fun x ⟨hxU₀, _⟩ ⟨_, hJx⟩ => by
    apply hJx
    change invJ (invJ x) ∈ U₀
    rw [invJ_involutive]
    exact hxU₀
  let i₀ : Idx × ℤ := (⟨(1, 0), by decide, by decide⟩, 0)
  let H : Set X := (fun x : X => x i₀) ⁻¹' {true}
  have hHcl : IsClopen H :=
    ⟨(isClosed_discrete _).preimage (continuous_apply i₀),
      (isOpen_discrete _).preimage (continuous_apply i₀)⟩
  have hHflip : ∀ x : X, x ∈ H ↔ invJ x ∉ H := fun x => by
    simp [H, invJ]
  let O : Set X := U ∪ (H \ (U ∪ invJ ⁻¹' U))
  refine ⟨O, hUcl.union (hHcl.diff (hUcl.union (hUcl.preimage continuous_invJ))),
    hMU.trans Set.subset_union_left, fun x => ?_⟩
  by_cases hxU : x ∈ U
  · have hJx : invJ x ∉ O := by
      rintro (h1 | ⟨_, h2⟩)
      · exact hUdisj x hxU h1
      · apply h2
        right
        change invJ (invJ x) ∈ U
        rw [invJ_involutive]
        exact hxU
    simp [O, hxU, hJx]
  · by_cases hJxU : invJ x ∈ U
    · have hxO : x ∉ O := by
        rintro (h1 | ⟨_, h2⟩)
        · exact hxU h1
        · exact h2 (Or.inr hJxU)
      have hJxO : invJ x ∈ O := Or.inl hJxU
      simp [hxO, hJxO]
    · have hxO : x ∈ O ↔ x ∈ H := by
        simp [O, hxU, hJxU]
      have hJxO : invJ x ∈ O ↔ invJ x ∈ H := by
        have hJJ : invJ (invJ x) ∉ U := by rw [invJ_involutive]; exact hxU
        simp [O, hJxU, hJJ]
      rw [hxO, hJxO]
      exact hHflip x

private lemma erdos_1199_bool (b : ℕ → Bool) :
    HasMonoSumset b false ∨ HasMonoSumset b true := by
  by_contra hno
  push Not at hno
  let c : ℕ → Bool := fun n => b (2 * n)
  let cpt : X := encPt c
  let Ω : Set X := (fun p => uact p cpt) '' Nstar
  have hΩ_ne : Ω.Nonempty := Nstar_nonempty.image _
  have hΩ_cl : IsClosed Ω :=
    (Nstar_isClosed.isCompact.image (continuous_uact_left cpt)).isClosed
  have hΩ_inv : ∀ y ∈ Ω, shiftT y ∈ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨uadd (pure 1) p, uadd_mem_Nstar_right (pure 1) hp, ?_⟩
    dsimp only
    rw [uact_uadd, uact_pure]
    rfl
  -- Choose a minimal nonempty closed shiftT-invariant subset M ⊆ Ω
  let SubSys : Set (Set X) :=
    {K | K ⊆ Ω ∧ K.Nonempty ∧ IsClosed K ∧ ∀ y ∈ K, shiftT y ∈ K}
  have hΩ_mem : Ω ∈ SubSys := ⟨Set.Subset.rfl, hΩ_ne, hΩ_cl, hΩ_inv⟩
  obtain ⟨M, hMΩ, hMmin⟩ := zorn_superset_nonempty SubSys (fun ch hch hchain hchne => by
    have : Nonempty ch := hchne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) ch := fun A hA B hB => by
      rcases hchain.total hA hB with hAB | hBA
      · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
    have hne : (⋂₀ ch).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun U hU => (hch hU).2.1)
        (fun U hU => (hch hU).2.2.1.isCompact)
        (fun U hU => (hch hU).2.2.1)
    refine ⟨⋂₀ ch, ⟨?_, hne, isClosed_sInter fun U hU => (hch hU).2.2.1, ?_⟩,
      fun U hU => Set.sInter_subset_of_mem hU⟩
    · obtain ⟨U, hU⟩ := hchne
      exact (Set.sInter_subset_of_mem hU).trans (hch hU).1
    · intro y hy U hU
      exact (hch hU).2.2.2 y (hy U hU)) Ω hΩ_mem
  have hMne : M.Nonempty := hMmin.prop.2.1
  have hMcl : IsClosed M := hMmin.prop.2.2.1
  have hMinv : ∀ y ∈ M, shiftT y ∈ M := hMmin.prop.2.2.2
  -- Show Disjoint M (invJ '' M)
  have hdisj : Disjoint M (invJ '' M) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    have hinter_ne : (M ∩ invJ '' M).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_inter
    have hJM_cl : IsClosed (invJ '' M) := (hMcl.isCompact.image continuous_invJ).isClosed
    have hJM_inv : ∀ y ∈ invJ '' M, shiftT y ∈ invJ '' M := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨shiftT z, hMinv z hz, invJ_shiftT z⟩
    have hinter_sub : M ∩ invJ '' M ∈ SubSys :=
      ⟨Set.inter_subset_left.trans hMΩ, hinter_ne, hMcl.inter hJM_cl,
        fun y ⟨hy1, hy2⟩ => ⟨hMinv y hy1, hJM_inv y hy2⟩⟩
    have hM_eq_inter : M ∩ invJ '' M = M := hMmin.eq_of_subset hinter_sub Set.inter_subset_left
    have hM_sub_JM : M ⊆ invJ '' M := fun y hy => (hM_eq_inter.symm ▸ hy).2
    have hJM_eq_M : invJ '' M = M := by
      apply Set.Subset.antisymm _ hM_sub_JM
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hM_sub_JM hy
      have : invJ y = z := by rw [← hzy, invJ_involutive]
      rw [this]
      exact hz
    let IM : Set (Ultrafilter ℕ) := {p ∈ Nstar | uact p cpt ∈ M}
    have hIM_ne : IM.Nonempty := by
      obtain ⟨y, hy⟩ := hMne
      obtain ⟨p, hp, rfl⟩ := hMΩ hy
      exact ⟨p, hp, hy⟩
    have hIM_cl : IsClosed IM :=
      Nstar_isClosed.inter (hMcl.preimage (continuous_uact_left cpt))
    have hIM_add : ∀ p ∈ IM, ∀ q ∈ IM, uadd p q ∈ IM := by
      intro p ⟨_, _⟩ q ⟨hqN, hqM⟩
      refine ⟨uadd_mem_Nstar_right p hqN, ?_⟩
      rw [uact_uadd]
      exact uact_mem_closed_of_invariant hMcl hMinv p hqM
    obtain ⟨e, ⟨heN, heM⟩, hee⟩ := exists_idempotent_of_closed_subsemigroup IM hIM_ne hIM_cl hIM_add
    let y : X := uact e cpt
    have hyM : y ∈ M := heM
    have hDe : uact (uD e) cpt = invJ y := by
      have h1 : y = invJ (uact (uD e) cpt) := by
        calc y = uact (uadd e e) cpt := by rw [hee]
          _ = invJ (uact (uD e) cpt) := prop_key_identity b hno heN
      rw [h1, invJ_involutive]
    have hΔy : Δ₂ y = invJ y := by
      calc Δ₂ y = uact (uD e) (Δ₂ cpt) := Δ₂_uact e cpt
        _ = uact (uD e) cpt := by rw [Δ₂_encPt]
        _ = invJ y := hDe
    have hΔJy : Δ₂ (invJ y) = y := by
      rw [Δ₂_invJ, hΔy, invJ_involutive]
    let Orb : Set X := Set.range (fun p : Ultrafilter ℕ => uact p y)
    have hOrb_sub : Orb ⊆ M := by
      rintro _ ⟨p, rfl⟩
      exact uact_mem_closed_of_invariant hMcl hMinv p hyM
    have hOrb_cl : IsClosed Orb := by
      simpa [Orb] using (isCompact_univ.image (continuous_uact_left y)).isClosed
    have hOrb_inv : ∀ z ∈ Orb, shiftT z ∈ Orb := by
      rintro _ ⟨p, rfl⟩
      exact ⟨uadd (pure 1) p, by dsimp only; rw [uact_uadd, uact_pure]; rfl⟩
    have hOrb_eq : Orb = M :=
      hMmin.eq_of_subset ⟨hOrb_sub.trans hMΩ, ⟨y, pure 0, uact_pure 0 y⟩, hOrb_cl, hOrb_inv⟩
        hOrb_sub
    have hJyM : invJ y ∈ M := hJM_eq_M ▸ ⟨y, hyM, rfl⟩
    have hJyOrb : invJ y ∈ Orb := hOrb_eq.symm ▸ hJyM
    obtain ⟨s, hs⟩ := hJyOrb
    dsimp only at hs
    let q : Ultrafilter ℕ := uadd s e
    have hqN : q ∈ Nstar := uadd_mem_Nstar_right s heN
    have hqc : uact q cpt = invJ y := by
      rw [uact_uadd]
      exact hs
    have hey : uact e y = y := by
      change uact e (uact e cpt) = uact e cpt
      rw [← uact_uadd, hee]
    have hqqc : uact (uadd q q) cpt = y := by
      rw [uact_uadd, hqc, uact_uadd, uact_invJ, hey, uact_invJ, hs, invJ_involutive]
    have hDqc : uact (uD q) cpt = y := by
      calc uact (uD q) cpt = uact (uD q) (Δ₂ cpt) := by rw [Δ₂_encPt]
        _ = Δ₂ (uact q cpt) := (Δ₂_uact q cpt).symm
        _ = Δ₂ (invJ y) := by rw [hqc]
        _ = y := hΔJy
    have hkey := prop_key_identity b hno hqN
    rw [hqqc, hDqc] at hkey
    exact invJ_ne_self y hkey.symm
  -- Build clopen half-space O with M ⊆ O and ∀ x, x ∈ O ↔ invJ x ∉ O
  obtain ⟨O, hOcl, hMO, hOflip⟩ := exists_clopen_half hMcl hdisj
  let h : ℕ → Bool := fun n => @decide (shiftT^[n] cpt ∈ O) (Classical.propDecidable _)
  have hh_true : ∀ n, h n = true ↔ shiftT^[n] cpt ∈ O := fun n => by simp [h]
  have hh_false : ∀ n, h n = false ↔ shiftT^[n] cpt ∉ O := fun n => by simp [h]
  -- h has thick true-color class
  have hthick : IsThick {n : ℕ | h n = true} := by
    intro L N
    obtain ⟨y, hyM⟩ := hMne
    obtain ⟨p, hpN, rfl⟩ := hMΩ hyM
    let W : Set X := ⋂ k ∈ Finset.range L, (fun x => shiftT^[k] x) ⁻¹' O
    have hWopen : IsOpen W :=
      isOpen_biInter_finset fun k _ => hOcl.isOpen.preimage (continuous_shiftT.iterate k)
    have hyW : uact p cpt ∈ W := by
      simp only [W, Set.mem_iInter, Set.mem_preimage]
      intro k _
      have hit : ∀ m : ℕ, shiftT^[m] (uact p cpt) ∈ M := fun m => by
        induction m with
        | zero => exact hyM
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact hMinv _ ih
      exact hMO (hit k)
    have hWmem : {n : ℕ | shiftT^[n] cpt ∈ W} ∈ p :=
      (tendsto_uact p cpt) (hWopen.mem_nhds hyW)
    have hNmem : {n : ℕ | N ≤ n} ∈ p := by
      apply hpN
      rw [mem_cofinite]
      convert Set.finite_lt_nat N using 1
      ext n; simp
    obtain ⟨n, hnW, hnN⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hWmem hNmem)
    refine ⟨n, hnN, fun k hk => ?_⟩
    rw [Set.mem_ofPred_eq, hh_true]
    have hnk : shiftT^[k] (shiftT^[n] cpt) ∈ O :=
      (Set.mem_iInter₂.mp hnW) k (Finset.mem_range.mpr hk)
    rw [← Function.iterate_add_apply, Nat.add_comm] at hnk
    exact hnk
  -- Yet h cannot have a monochromatic infinite B + B
  have hh_no : ∀ γ : Bool, ¬ HasMonoSumset h γ := by
    intro γ ⟨B, hBinf, hBcol⟩
    obtain ⟨p, hpN, hBp⟩ := exists_mem_Nstar_of_infinite hBinf
    let A : Set ℕ := {n : ℕ | h n = γ}
    have hAD : A ∈ uD p := by
      rw [mem_uD_iff]
      refine Filter.mem_of_superset hBp fun n hn => ?_
      change h (2 * n) = γ
      rw [two_mul]
      exact hBcol n hn n hn
    have hAadd : A ∈ uadd p p := by
      rw [mem_uadd_iff]
      refine Filter.mem_of_superset hBp fun n hn => ?_
      refine Filter.mem_of_superset hBp fun m hm => ?_
      exact hBcol n hn m hm
    have hiff : uact (uadd p p) cpt ∈ O ↔ uact (uD p) cpt ∈ O := by
      cases γ
      · have hEq : A = {n : ℕ | shiftT^[n] cpt ∉ O} := by ext n; exact hh_false n
        rw [hEq] at hAadd hAD
        have h1 : uact (uadd p p) cpt ∉ O := fun hmem => by
          have hm := (uact_mem_clopen_iff hOcl (uadd p p) cpt).mp hmem
          obtain ⟨n, hn1, hn2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hm hAadd)
          exact hn2 hn1
        have h2 : uact (uD p) cpt ∉ O := fun hmem => by
          have hm := (uact_mem_clopen_iff hOcl (uD p) cpt).mp hmem
          obtain ⟨n, hn1, hn2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hm hAD)
          exact hn2 hn1
        simp [h1, h2]
      · have hEq : A = {n : ℕ | shiftT^[n] cpt ∈ O} := by ext n; exact hh_true n
        rw [hEq] at hAadd hAD
        have h1 := (uact_mem_clopen_iff hOcl (uadd p p) cpt).mpr hAadd
        have h2 := (uact_mem_clopen_iff hOcl (uD p) cpt).mpr hAD
        simp [h1, h2]
    have hkey := prop_key_identity b hno hpN
    rw [hkey] at hiff
    have hflip := hOflip (uact (uD p) cpt)
    tauto
  rcases owings_of_thick h true hthick with h0 | h1
  · exact hh_no false h0
  · exact hh_no true h1

theorem erdos_1199_proof :
    ∀ (color : ℕ → Fin 2), ∃ (A : Set ℕ),
    A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), color n = color m := by
  intro color
  let b : ℕ → Bool := fun n => decide (color n = 1)
  have hb_iff : ∀ n m, b n = b m → color n = color m := by
    intro n m h
    dsimp [b] at h
    apply Fin.ext
    have h1 := (color n).2
    have h2 := (color m).2
    by_cases hcn : color n = 1 <;> by_cases hcm : color m = 1
    · rw [hcn, hcm]
    · simp [hcn, hcm] at h
    · simp [hcn, hcm] at h
    · have hcn0 : (color n).1 ≠ 1 := fun hv => hcn (Fin.ext hv)
      have hcm0 : (color m).1 ≠ 1 := fun hv => hcm (Fin.ext hv)
      omega
  rcases erdos_1199_bool b with ⟨A, hAinf, hAcol⟩ | ⟨A, hAinf, hAcol⟩
  · refine ⟨A, hAinf, fun n hn m hm => hb_iff n m ?_⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Set.mem_add.mp hn
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Set.mem_add.mp hm
    rw [hAcol x₁ hx₁ y₁ hy₁, hAcol x₂ hx₂ y₂ hy₂]
  · refine ⟨A, hAinf, fun n hn m hm => hb_iff n m ?_⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Set.mem_add.mp hn
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Set.mem_add.mp hm
    rw [hAcol x₁ hx₁ y₁ hy₁, hAcol x₂ hx₂ y₂ hy₂]

end Erdos1199Proof

end
end

/-! ### Upstream module `Solution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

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

open Pointwise

theorem erdos_1199 :
    ∀ (color : ℕ → Fin 2), ∃ (A : Set ℕ),
    A.Infinite ∧ ∀ n ∈ (A+A), ∀ m ∈ (A+A), color n = color m :=
  Erdos1199Proof.erdos_1199_proof

end
end

#print axioms erdos_1199
-- 'Erdos1199.erdos_1199' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1199
