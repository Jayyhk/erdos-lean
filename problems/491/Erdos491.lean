import Mathlib

namespace Erdos491

/-
# Erdős Problem 491

Let $f:\mathbb{N}\to \mathbb{R}$ be an additive function (i.e. $f(ab)=f(a)+f(b)$ whenever
$(a,b)=1$). If there is a constant $c$ such that $\lvert f(n+1)-f(n)\rvert <c$ for all $n$ then must
there exist some $c'$ such that
\[f(n)=c'\log n+O(1)?\]

The answer is **yes**, by Wirsing: `erdos_491` shows that $f(n) = c\log n + O(1)$ for some constant
$c$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos491.lean`); the 18 modules forming
its import closure are flattened here in dependency order, with the upstream trust-base print lines
and trailing `alias` removed. No mathematical content is changed.
-/
/-! ### Upstream module `ErdosProblems/Erdos491/Mate.lean` -/

section
open scoped BigOperators

namespace Erdos491MateScratch

/-- Additivity on coprime positive integers (the value at zero is irrelevant). -/
def CoprimeAdditive (f : ℕ → ℝ) : Prop :=
  ∀ ⦃a b : ℕ⦄, 1 ≤ a → 1 ≤ b → a.Coprime b → f (a * b) = f a + f b

/-- The geometric sum `1 + n + ... + n^j`, in a recursion convenient for Máté's proof. -/
def geom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => n * geom n j + 1

@[simp] lemma geom_zero (n : ℕ) : geom n 0 = 1 := rfl

@[simp] lemma geom_succ (n j : ℕ) : geom n (j + 1) = n * geom n j + 1 := rfl

lemma geom_pos (n j : ℕ) : 1 ≤ geom n j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [geom_succ]; omega

lemma geom_modEq_succ (n j : ℕ) (hn : 1 ≤ n) :
    geom n j ≡ j + 1 [MOD n - 1] := by
  have hnmod : n ≡ 1 [MOD n - 1] := by
    exact ((Nat.modEq_iff_dvd' hn).2 dvd_rfl).symm
  induction j with
  | zero => exact Nat.ModEq.refl 1
  | succ j ih =>
      simpa [Nat.succ_eq_add_one, add_assoc] using
        (hnmod.mul ih).add (Nat.ModEq.refl 1)

lemma geom_coprime_left (n j : ℕ) : n.Coprime (geom n j) := by
  induction j with
  | zero => simp
  | succ j ih => simp [geom_succ]

lemma geom_mul_pred_add_one_aux (n j : ℕ) (hn : 1 ≤ n) :
    (n - 1) * geom n j + 1 = n ^ (j + 1) := by
  induction j with
  | zero => simp [geom, Nat.sub_add_cancel hn]
  | succ j ih =>
      simp only [geom_succ]
      rw [Nat.pow_succ, ← ih]
      have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc
        (n - 1) * (n * geom n j + 1) + 1 =
            (n - 1) * n * geom n j + ((n - 1) + 1) := by ring
        _ = (n - 1) * n * geom n j + n := by rw [hn']
        _ = ((n - 1) * geom n j + 1) * n := by ring

lemma geom_mul_pred_add_one (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n - 1) * geom n (s - 1) + 1 = n ^ s := by
  simpa [Nat.sub_add_cancel hs] using geom_mul_pred_add_one_aux n (s - 1) hn

lemma geom_pred_mul (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n - 1) * geom n (s - 1) = n ^ s - 1 := by
  have h := geom_mul_pred_add_one n s hn hs
  omega

lemma geom_coprime_pred (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hcop : s.Coprime (n - 1)) : (n - 1).Coprime (geom n (s - 1)) := by
  rw [Nat.Coprime, Nat.gcd_rec]
  have hmod := geom_modEq_succ n (s - 1) hn
  rw [Nat.sub_add_cancel hs] at hmod
  rw [hmod]
  rw [← Nat.gcd_rec]
  exact hcop.symm.gcd_eq_one

variable {f : ℕ → ℝ} {M : ℝ}

lemma value_one (hf : CoprimeAdditive f) : f 1 = 0 := by
  have h := hf (a := 1) (b := 1) (by omega) (by omega) (by simp)
  norm_num at h ⊢
  linarith

lemma gap_telescoping
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (a d : ℕ) (ha : 1 ≤ a) :
    |f (a + d) - f a| ≤ (d : ℝ) * M := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hg := hgap (a + d) (by omega)
      have heq : f (a + (d + 1)) - f a =
          (f (a + d + 1) - f (a + d)) + (f (a + d) - f a) := by ring_nf
      rw [heq]
      calc
        |(f (a + d + 1) - f (a + d)) + (f (a + d) - f a)|
            ≤ |f (a + d + 1) - f (a + d)| + |f (a + d) - f a| := abs_add_le _ _
        _ ≤ M + (d : ℝ) * M := add_le_add hg ih
        _ = ((d + 1 : ℕ) : ℝ) * M := by push_cast; ring

lemma geom_estimate
    (hf : CoprimeAdditive f)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n j : ℕ) (hn : 1 ≤ n) :
    |f (geom n j) - (j : ℝ) * f n| ≤ (j : ℝ) * M := by
  induction j with
  | zero => simp [geom, value_one hf]
  | succ j ih =>
      have hcop := geom_coprime_left n j
      have hadd := hf hn (geom_pos n j) hcop
      have hg := hgap (n * geom n j) (Nat.mul_pos hn (geom_pos n j))
      have heq : f (geom n (j + 1)) - ((j + 1 : ℕ) : ℝ) * f n =
          (f (n * geom n j + 1) - f (n * geom n j)) +
            (f (geom n j) - (j : ℝ) * f n) := by
        rw [geom_succ, hadd]
        push_cast
        ring
      rw [heq]
      calc
        |(f (n * geom n j + 1) - f (n * geom n j)) +
            (f (geom n j) - (j : ℝ) * f n)|
            ≤ |f (n * geom n j + 1) - f (n * geom n j)| +
                |f (geom n j) - (j : ℝ) * f n| := abs_add_le _ _
        _ ≤ M + (j : ℝ) * M := add_le_add hg ih
        _ = ((j + 1 : ℕ) : ℝ) * M := by push_cast; ring

/-- Máté's first elementary estimate. -/
lemma mate1
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hcop : s.Coprime (n - 1)) :
    |f (n ^ s) - (s : ℝ) * f n| ≤ 2 * (s : ℝ) * M := by
  by_cases hn1 : n = 1
  · subst n
    rw [one_pow, value_one hf]
    simp only [mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg s)) hM
  · have hn2 : 2 ≤ n := by omega
    let G := geom n (s - 1)
    have hGpos : 1 ≤ G := geom_pos n (s - 1)
    have hprepos : 1 ≤ n - 1 := by omega
    have hpowpos : 1 ≤ n ^ s - 1 := by
      have : 2 ≤ n ^ s := by
        exact (Nat.one_lt_pow_iff (by omega : s ≠ 0)).2 hn2
      omega
    have hmul : (n - 1) * G = n ^ s - 1 := geom_pred_mul n s hn hs
    have hGcop : (n - 1).Coprime G := geom_coprime_pred n s hn hs hcop
    have hadd : f (n ^ s - 1) = f (n - 1) + f G := by
      rw [← hmul]
      exact hf hprepos hGpos hGcop
    have htop := hgap (n ^ s - 1) hpowpos
    have hbot := hgap (n - 1) hprepos
    have hgeom := geom_estimate hf hgap n (s - 1) hn
    have heq : f (n ^ s) - (s : ℝ) * f n =
        (f (n ^ s) - f (n ^ s - 1)) + (f (n - 1) - f n) +
          (f G - ((s - 1 : ℕ) : ℝ) * f n) := by
      rw [hadd]
      push_cast [Nat.cast_sub hs]
      ring
    rw [heq]
    calc
      |(f (n ^ s) - f (n ^ s - 1)) + (f (n - 1) - f n) +
          (f G - ((s - 1 : ℕ) : ℝ) * f n)|
          ≤ |f (n ^ s) - f (n ^ s - 1)| + |f (n - 1) - f n| +
              |f G - ((s - 1 : ℕ) : ℝ) * f n| := by
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M + M + ((s - 1 : ℕ) : ℝ) * M := by
        have htop' : |f (n ^ s) - f (n ^ s - 1)| ≤ M := by
          have hp : 1 ≤ n ^ s := Nat.pow_pos (by omega)
          rw [Nat.sub_add_cancel hp] at htop
          exact htop
        have hbot' : |f (n - 1) - f n| ≤ M := by
          rw [abs_sub_comm]
          simpa [Nat.sub_add_cancel hn] using hbot
        exact add_le_add (add_le_add htop' hbot') hgeom
      _ ≤ 2 * (s : ℝ) * M := by
        rw [Nat.cast_sub hs]
        push_cast
        nlinarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]

lemma mate2_even
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 1 ≤ n) (heven : Even n) :
    |f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n| ≤
      2 * ((2 ^ k : ℕ) : ℝ) * M := by
  have hodd : Odd (n - 1) := by
    obtain ⟨r, hr⟩ := heven
    have hrpos : 1 ≤ r := by omega
    refine ⟨r - 1, ?_⟩
    omega
  have hcop2 : (2 : ℕ).Coprime (n - 1) := Nat.coprime_two_left.2 hodd
  have hcop : (2 ^ k).Coprime (n - 1) := hcop2.pow_left k
  exact mate1 hf hM hgap n (2 ^ k) hn (Nat.pow_pos (by omega)) hcop

/-- Máté's dyadic estimate. -/
lemma mate2
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 1 ≤ n) :
    |f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n| ≤
      4 * ((2 ^ k : ℕ) : ℝ) * M := by
  by_cases heven : Even n
  · apply (mate2_even hf hM hgap n k hn heven).trans
    have hk0 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
    nlinarith
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hcop : (2 : ℕ).Coprime n := Nat.coprime_two_left.2 hodd
    have hcopPow : (2 ^ (2 ^ k)).Coprime (n ^ (2 ^ k)) := hcop.pow _ _
    have h2n := mate2_even hf hM hgap (2 * n) k (by omega) (by simp)
    have h2 := mate2_even hf hM hgap 2 k (by omega) (by simp)
    have haddBase : f (2 * n) = f 2 + f n := hf (by omega) hn hcop
    have haddPow : f ((2 * n) ^ (2 ^ k)) =
        f (2 ^ (2 ^ k)) + f (n ^ (2 ^ k)) := by
      rw [mul_pow]
      exact hf (Nat.pow_pos (by omega)) (Nat.pow_pos hn) hcopPow
    have heq : f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n =
        (f ((2 * n) ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f (2 * n)) -
          (f (2 ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f 2) := by
      rw [haddBase, haddPow]
      ring
    rw [heq]
    calc
      |(f ((2 * n) ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f (2 * n)) -
          (f (2 ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f 2)|
          ≤ |f ((2 * n) ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f (2 * n)| +
              |f (2 ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f 2| := abs_sub _ _
      _ ≤ (2 * ((2 ^ k : ℕ) : ℝ) * M) + (2 * ((2 ^ k : ℕ) : ℝ) * M) :=
        add_le_add h2n h2
      _ = 4 * ((2 ^ k : ℕ) : ℝ) * M := by ring

lemma power_coprime_pred (n i : ℕ) (hn : 1 ≤ n) (hi : 1 ≤ i) :
    n.Coprime (n ^ i - 1) := by
  have hpow : 1 ≤ n ^ i := Nat.pow_pos hn
  have hadj : (n ^ i).Coprime (n ^ i - 1) := by
    have hadj' : (n ^ i - 1).Coprime (n ^ i) := by
      rw [← Nat.coprime_sub_self_right (m := n ^ i - 1) (n := n ^ i) (Nat.sub_le _ _)]
      simp [Nat.sub_sub_self hpow]
    exact hadj'.symm
  apply hadj.of_dvd_left
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp

lemma value_bound
    (hf : CoprimeAdditive f)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n : ℕ) (hn : 1 ≤ n) :
    |f n| ≤ ((n - 1 : ℕ) : ℝ) * M := by
  have h := gap_telescoping hgap 1 (n - 1) (by omega)
  simpa [Nat.add_sub_of_le hn, value_one hf] using h

lemma power_step
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n i : ℕ) (hn : 2 ≤ n) (hi : 1 ≤ i) :
    |f (n ^ (i + 1)) - f (n ^ i)| ≤ 4 * (n : ℝ) * M := by
  have hnpos : 1 ≤ n := by omega
  have hpowip : 1 ≤ n ^ i - 1 := by
    have : 2 ≤ n ^ i := (Nat.one_lt_pow_iff (by omega : i ≠ 0)).2 hn
    omega
  have hbig : 1 ≤ n ^ (i + 1) - n := by
    have hnle : n ≤ (n ^ i - 1) * n := Nat.le_mul_of_pos_left n hpowip
    have heq : (n ^ i - 1) * n = n ^ (i + 1) - n := by
      rw [Nat.sub_mul, Nat.pow_succ]
      simp
    rw [← heq]
    omega
  have hident : n * (n ^ i - 1) = n ^ (i + 1) - n := by
    rw [Nat.mul_sub, Nat.pow_succ]
    simp [mul_comm]
  have hadd : f (n ^ (i + 1) - n) = f n + f (n ^ i - 1) := by
    rw [← hident]
    exact hf hnpos hpowip (power_coprime_pred n i hnpos hi)
  have htop := gap_telescoping hgap (n ^ (i + 1) - n) n hbig
  have htop' : |f (n ^ (i + 1)) - f (n ^ (i + 1) - n)| ≤ (n : ℝ) * M := by
    have hle : n ≤ n ^ (i + 1) := Nat.le_pow (by omega)
    rw [Nat.sub_add_cancel hle] at htop
    exact htop
  have hbot := hgap (n ^ i - 1) hpowip
  have hbot' : |f (n ^ i - 1) - f (n ^ i)| ≤ M := by
    rw [abs_sub_comm]
    have hp : 1 ≤ n ^ i := Nat.pow_pos hnpos
    rw [Nat.sub_add_cancel hp] at hbot
    exact hbot
  have hnval := value_bound hf hgap n hnpos
  have heq : f (n ^ (i + 1)) - f (n ^ i) =
      (f (n ^ (i + 1)) - f (n ^ (i + 1) - n)) + f n +
        (f (n ^ i - 1) - f (n ^ i)) := by
    rw [hadd]
    ring
  rw [heq]
  calc
    |(f (n ^ (i + 1)) - f (n ^ (i + 1) - n)) + f n +
        (f (n ^ i - 1) - f (n ^ i))|
        ≤ |f (n ^ (i + 1)) - f (n ^ (i + 1) - n)| + |f n| +
            |f (n ^ i - 1) - f (n ^ i)| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (n : ℝ) * M + ((n - 1 : ℕ) : ℝ) * M + M :=
      add_le_add (add_le_add htop' hnval) hbot'
    _ ≤ 4 * (n : ℝ) * M := by
      rw [Nat.cast_sub hnpos]
      push_cast
      nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]

lemma power_telescoping
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n s d : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) :
    |f (n ^ (s + d)) - f (n ^ s)| ≤
      (d : ℝ) * (4 * (n : ℝ) * M) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := power_step hf hM hgap n (s + d) hn (by omega)
      have heq : f (n ^ (s + (d + 1))) - f (n ^ s) =
          (f (n ^ ((s + d) + 1)) - f (n ^ (s + d))) +
            (f (n ^ (s + d)) - f (n ^ s)) := by ring_nf
      rw [heq]
      calc
        |(f (n ^ (s + d + 1)) - f (n ^ (s + d))) +
            (f (n ^ (s + d)) - f (n ^ s))|
            ≤ |f (n ^ (s + d + 1)) - f (n ^ (s + d))| +
                |f (n ^ (s + d)) - f (n ^ s)| := abs_add_le _ _
        _ ≤ 4 * (n : ℝ) * M + (d : ℝ) * (4 * (n : ℝ) * M) :=
          add_le_add hstep ih
        _ = ((d + 1 : ℕ) : ℝ) * (4 * (n : ℝ) * M) := by push_cast; ring

/-- Máté's third elementary estimate. -/
lemma mate3
    (hf : CoprimeAdditive f)
    (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, 1 ≤ n → |f (n + 1) - f n| ≤ M)
    (n s t : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |f (n ^ t) - f (n ^ s)| ≤
      4 * (Nat.dist t s : ℝ) * (n : ℝ) * M := by
  by_cases hn1 : n = 1
  · subst n
    simp only [one_pow, sub_self, abs_zero, Nat.cast_one, mul_one]
    positivity
  · have hn2 : 2 ≤ n := by omega
    rcases le_total s t with hst | hts
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
      have h := power_telescoping hf hM hgap n s d hn2 hs
      rw [Nat.dist_eq_sub_of_le_right (Nat.le_add_right s d), Nat.add_sub_cancel_left]
      convert h using 1
      all_goals ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
      have h := power_telescoping hf hM hgap n t d hn2 ht
      rw [abs_sub_comm]
      rw [Nat.dist_eq_sub_of_le (Nat.le_add_right t d), Nat.add_sub_cancel_left]
      convert h using 1
      all_goals ring

end Erdos491MateScratch

end

/-! ### Upstream module `ErdosProblems/Erdos491/Limit.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Filter _root_.Topology

namespace Erdos491LimitScratch

/-- A quantitative one-sided Cauchy estimate gives a limit, with the same
pointwise tail estimate.  This is the abstract limit step in Máté's
construction, with `C = 4 * M`. -/
theorem tendsto_of_ge_bound (A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ k l : ℕ, k ≤ l → |A l - A k| ≤ C / (2 : ℝ) ^ k) :
    ∃ g : ℝ, Tendsto A atTop (𝓝 g) ∧
      ∀ k : ℕ, |A k - g| ≤ C / (2 : ℝ) ^ k := by
  have hzero : Tendsto (fun k : ℕ => C / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hCauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [Real.dist_eq, abs_sub_comm]
      exact (hA m n hmn).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg hC] using hN m hm)
    · rw [Real.dist_eq]
      exact (hA n m hnm).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg hC] using hN n hn)
  rcases cauchySeq_tendsto_of_complete hCauchy with ⟨g, hg⟩
  refine ⟨g, hg, fun k => ?_⟩
  have hlim : Tendsto (fun l : ℕ => |A l - A k|) atTop (𝓝 |g - A k|) :=
    (hg.sub tendsto_const_nhds).abs
  rw [abs_sub_comm]
  exact le_of_tendsto hlim <|
    Filter.eventually_atTop.2 ⟨k, fun l hl => hA k l hl⟩

/-- Abstract form of the passage from the sparse exponent grids to all
exponents.  At scale `k`, `v k t` is the nearby admissible grid exponent.
The first hypothesis is the normalized local-oscillation estimate, while the
second is the uniform grid estimate. -/
theorem tendsto_of_approximation_grids (F : ℕ → ℝ) (g : ℝ)
    (v : ℕ → ℕ → ℕ) (e : ℕ → ℝ)
    (he0 : Tendsto e atTop (𝓝 0)) (he : ∀ k, 0 ≤ e k)
    (hlocal : ∀ k, Tendsto (fun t => |F t - F (v k t)|) atTop (𝓝 0))
    (hgrid : ∀ k t, |F (v k t) - g| ≤ e k) :
    Tendsto F atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp he0 (ε / 2) (by positivity) with ⟨K, hK⟩
  have heK : e K < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (he K)] using hK K le_rfl
  rcases Metric.tendsto_atTop.mp (hlocal K) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  rw [Real.dist_eq]
  calc
    |F t - g| ≤ |F t - F (v K t)| + |F (v K t) - g| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by
      simpa [Real.dist_eq] using hN t ht) ((hgrid K t).trans_lt heK)
    _ = ε := by ring

/-- The dyadic limits of a coprime-additive function remain
coprime-additive. -/
theorem coprime_additive_of_dyadic_limits (f g : ℕ → ℝ)
    (hf : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
      f (a * b) = f a + f b)
    (hg : ∀ n : ℕ, 0 < n →
      Tendsto (fun k : ℕ => f (n ^ (2 ^ k)) / (2 : ℝ) ^ k) atTop (𝓝 (g n))) :
    ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
      g (a * b) = g a + g b := by
  intro a b ha hb hab
  have hseq : ∀ k : ℕ,
      f ((a * b) ^ (2 ^ k)) / (2 : ℝ) ^ k =
        f (a ^ (2 ^ k)) / (2 : ℝ) ^ k +
          f (b ^ (2 ^ k)) / (2 : ℝ) ^ k := by
    intro k
    rw [mul_pow, hf (pow_pos ha _) (pow_pos hb _) (hab.pow _ _)]
    ring
  have hsum : Tendsto
      (fun k : ℕ => f (a ^ (2 ^ k)) / (2 : ℝ) ^ k +
        f (b ^ (2 ^ k)) / (2 : ℝ) ^ k) atTop (𝓝 (g a + g b)) :=
    (hg a ha).add (hg b hb)
  exact tendsto_nhds_unique (hg (a * b) (mul_pos ha hb))
    (hsum.congr' (Filter.Eventually.of_forall fun k => (hseq k).symm))

/-- If the normalized values along all positive exponents converge, their
limit is homogeneous under positive natural powers. -/
theorem power_homogeneous_of_all_exponent_limits (f g : ℕ → ℝ)
    (hg : ∀ n : ℕ, 0 < n →
      Tendsto (fun t : ℕ => f (n ^ t) / (t : ℝ)) atTop (𝓝 (g n))) :
    ∀ n r : ℕ, 0 < n → 0 < r → g (n ^ r) = (r : ℝ) * g n := by
  intro n r hn hr
  have hmul : Tendsto (fun t : ℕ => r * t) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun a ha => ha.trans ?_⟩
    simpa only [one_mul] using
      Nat.mul_le_mul_right a (Nat.one_le_iff_ne_zero.2 hr.ne')
  have hsub : Tendsto
      (fun t : ℕ => f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)) atTop (𝓝 (g n)) := by
    change Tendsto
      ((fun t : ℕ => f (n ^ t) / (t : ℝ)) ∘ fun t : ℕ => r * t) atTop (𝓝 (g n))
    exact (hg n hn).comp hmul
  have hscaled : Tendsto
      (fun t : ℕ => (r : ℝ) * (f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)))
      atTop (𝓝 ((r : ℝ) * g n)) := tendsto_const_nhds.mul hsub
  have heq : ∀ᶠ t : ℕ in atTop,
      f ((n ^ r) ^ t) / (t : ℝ) =
        (r : ℝ) * (f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun t ht => ht⟩] with t ht
    rw [pow_mul]
    push_cast
    field_simp [Nat.ne_of_gt ht, hr.ne']
  exact tendsto_nhds_unique (hg (n ^ r) (pow_pos hn r))
    (hscaled.congr' (heq.mono fun _ ht => ht.symm))

/-- Coprime additivity together with homogeneity on positive powers implies
complete additivity on the positive natural numbers. -/
theorem completely_additive_of_coprime_and_powers (g : ℕ → ℝ)
    (hcop : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
      g (a * b) = g a + g b)
    (hpow : ∀ n r : ℕ, 0 < n → 0 < r → g (n ^ r) = (r : ℝ) * g n) :
    ∀ {a b : ℕ}, 0 < a → 0 < b → g (a * b) = g a + g b := by
  have hg_one : g 1 = 0 := by
    have h := hcop (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hprod : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ s, Nat.Prime p) →
      g (∏ p ∈ s, p ^ e p) = ∑ p ∈ s, g (p ^ e p) := by
    intro s e hs
    induction s using Finset.induction_on with
    | empty => simp [hg_one]
    | @insert p s hp ih =>
        have hpp : Nat.Prime p := hs p (Finset.mem_insert_self p s)
        have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop_prod : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          apply Nat.Coprime.pow
          exact (Nat.coprime_primes hpp (hsp q hq)).2 fun hpq => hp (hpq ▸ hq)
        rw [Finset.prod_insert hp, Finset.sum_insert hp,
          hcop (pow_pos hpp.pos _) (Finset.prod_pos fun q hq => pow_pos (hsp q hq).pos _)
            hcop_prod, ih hsp]
  have hformula : ∀ n : ℕ, 0 < n →
      g n = n.factorization.sum (fun p e => (e : ℝ) * g p) := by
    intro n hn
    have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := by
      intro p hp
      have hp' : p ∈ n.factorization.support := by
        simpa only [Nat.support_factorization] using hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp')
    calc
      g n = g (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
        congrArg g (Nat.prod_primeFactors_pow_factorization hn.ne')
      _ = ∑ p ∈ n.primeFactors, g (p ^ n.factorization p) :=
        hprod n.primeFactors n.factorization
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
      _ = n.factorization.sum (fun p e => (e : ℝ) * g p) := by
        change (∑ p ∈ n.primeFactors, g (p ^ n.factorization p)) =
          ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * g p
        rw [Nat.support_factorization]
        exact Finset.sum_congr rfl fun p hp =>
          hpow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).pos (hexp p hp)
  intro a b ha hb
  rw [hformula (a * b) (mul_pos ha hb), hformula a ha, hformula b hb,
    Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.sum_add_index' (fun _ => by norm_num) (fun _ _ _ => by push_cast; ring)

end Erdos491LimitScratch

end

/-! ### Upstream module `ErdosProblems/Erdos491/Basic.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 491

Wirsing's affirmative resolution of Problem 491: an arithmetically additive
real-valued function whose consecutive differences are bounded differs from
a constant multiple of `log` by a bounded function.

The detailed mathematical proof and source discussion are in `tex/491.tex`.
-/

open _root_.Filter _root_.Asymptotics
open scoped BigOperators _root_.Topology

section

noncomputable section

/-- Arithmetic additivity on coprime natural numbers. -/
def CoprimeAdditive (f : ℕ → ℝ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime b → f (a * b) = f a + f b

/-- Complete additivity restricted to the positive natural numbers.  The
restriction is essential: imposing this equation at zero would force the
function to vanish. -/
def PosCompletelyAdditive (f : ℕ → ℝ) : Prop :=
  ∀ ⦃a b : ℕ⦄, 0 < a → 0 < b → f (a * b) = f a + f b

/-- The strict bounded-forward-difference hypothesis printed in Problem 491. -/
def HasBoundedForwardDifference (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, |f (n + 1) - f n| < C

/-- The literal `c * log n + O(1)` conclusion of Problem 491. -/
def HasLogarithmicMainTerm (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ,
    (fun n : ℕ ↦ f n - c * Real.log (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))

/-- The exact yes/no assertion posed in Problem 491. -/
def ProblemStatement : Prop :=
  ∀ f : ℕ → ℝ,
    CoprimeAdditive f →
    HasBoundedForwardDifference f →
    HasLogarithmicMainTerm f

lemma CoprimeAdditive.one_eq_zero {f : ℕ → ℝ} (hf : CoprimeAdditive f) :
    f 1 = 0 := by
  have h := hf (a := 1) (b := 1) (by simp)
  simpa using h

lemma PosCompletelyAdditive.one_eq_zero {f : ℕ → ℝ}
    (hf : PosCompletelyAdditive f) : f 1 = 0 := by
  have h := hf (a := 1) (b := 1) (by simp) (by simp)
  simpa using h

/-- A uniform adjacent-difference bound telescopes across any finite interval. -/
lemma abs_sub_le_mul_of_adjacent
    {f : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M) (a d : ℕ) :
    |f (a + d) - f a| ≤ (d : ℝ) * M := by
  induction d with
  | zero => simp
  | succ d ih =>
      calc
        |f (a + (d + 1)) - f a|
            = |(f (a + d + 1) - f (a + d)) + (f (a + d) - f a)| := by
                congr 1
                ring_nf
        _ ≤ |f (a + d + 1) - f (a + d)| + |f (a + d) - f a| :=
              abs_add_le _ _
        _ ≤ M + (d : ℝ) * M := add_le_add (hgap (a + d)) ih
        _ = ((d + 1 : ℕ) : ℝ) * M := by
              push_cast
              ring

/-- The strict hypothesis printed in the problem supplies a nonnegative weak
bound suitable for the quantitative argument. -/
lemma exists_nonneg_adjacent_bound_of_strict
    {f : ℕ → ℝ} (hgap : ∃ C : ℝ, ∀ n : ℕ, |f (n + 1) - f n| < C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |f (n + 1) - f n| ≤ M := by
  obtain ⟨C, hC⟩ := hgap
  have hC0 : 0 ≤ C := le_of_lt (lt_of_le_of_lt (abs_nonneg _) (hC 0))
  exact ⟨C, hC0, fun n ↦ (hC n).le⟩

private lemma toMateCoprimeAdditive {f : ℕ → ℝ}
    (hf : CoprimeAdditive f) :
    Erdos491MateScratch.CoprimeAdditive f := by
  intro a b _ _ hab
  exact hf hab

/-- Máté's first estimate, exposed with the public additivity definition. -/
lemma mate_one
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hcop : s.Coprime (n - 1)) :
    |f (n ^ s) - (s : ℝ) * f n| ≤ 2 * (s : ℝ) * M := by
  exact Erdos491MateScratch.mate1 (toMateCoprimeAdditive hf) hM
    (fun n _ ↦ hgap n) n s hn hs hcop

/-- Máté's dyadic estimate. -/
lemma mate_two
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 1 ≤ n) :
    |f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n| ≤
      4 * ((2 ^ k : ℕ) : ℝ) * M := by
  exact Erdos491MateScratch.mate2 (toMateCoprimeAdditive hf) hM
    (fun n _ ↦ hgap n) n k hn

/-- Máté's power-gap estimate. -/
lemma mate_three
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n s t : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |f (n ^ t) - f (n ^ s)| ≤
      4 * (Nat.dist t s : ℝ) * (n : ℝ) * M := by
  exact Erdos491MateScratch.mate3 (toMateCoprimeAdditive hf) hM
    (fun n _ ↦ hgap n) n s t hn hs ht

/-- A uniform explicit residual bound on positive integers yields the exact
`O(1)` conclusion; the value at zero is irrelevant to `atTop`. -/
lemma hasLogarithmicMainTerm_of_explicit_bound {f : ℕ → ℝ}
    (h : ∃ c B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, 0 < n → |f n - c * Real.log (n : ℝ)| ≤ B) :
    HasLogarithmicMainTerm f := by
  obtain ⟨c, B, _, hbound⟩ := h
  refine ⟨c, ?_⟩
  rw [isBigO_iff]
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using hbound n (by omega)

lemma posCompletelyAdditive_log :
    PosCompletelyAdditive (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro a b ha hb
  dsimp
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma PosCompletelyAdditive.sub_const_mul_log
    {f : ℕ → ℝ} (hf : PosCompletelyAdditive f) (c : ℝ) :
    PosCompletelyAdditive
      (fun n : ℕ ↦ f n - c * Real.log (n : ℝ)) := by
  intro a b ha hb
  dsimp
  rw [hf ha hb, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

/-- Power homogeneity of a completely additive function. -/
lemma PosCompletelyAdditive.pow
    {f : ℕ → ℝ} (hf : PosCompletelyAdditive f)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    f (n ^ k) = (k : ℝ) * f n := by
  induction k with
  | zero => simp [hf.one_eq_zero]
  | succ k ih =>
      rw [pow_succ, hf (pow_pos hn k) hn, ih]
      push_cast
      ring

/-- A bounded completely additive real function is identically zero on the
positive natural numbers. -/
lemma PosCompletelyAdditive.eq_zero_of_bounded
    {f : ℕ → ℝ} (hf : PosCompletelyAdditive f) {B : ℝ}
    (hB : ∀ n : ℕ, 0 < n → |f n| ≤ B) :
    ∀ n : ℕ, 0 < n → f n = 0 := by
  intro n hn
  by_contra hne
  have habs : 0 < |f n| := abs_pos.mpr hne
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (B / |f n|)
  have hkreal : B / |f n| < (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 ≤ (k : ℝ) := by positivity
  have hmul : B < (k : ℝ) * |f n| := by
    exact (div_lt_iff₀ habs).mp hkreal
  have hpow := hB (n ^ k) (pow_pos hn k)
  rw [hf.pow hn k, abs_mul, abs_of_nonneg hkpos] at hpow
  exact (not_lt_of_ge hpow) hmul

/-- A completely additive function that vanishes at every prime vanishes at
every positive integer. -/
lemma PosCompletelyAdditive.eq_zero_of_prime
    {f : ℕ → ℝ} (hf : PosCompletelyAdditive f)
    (hprime : ∀ p : ℕ, p.Prime → f p = 0) :
    ∀ n : ℕ, 0 < n → f n = 0 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      intro _
      rw [hf.pow hp.pos k, hprime p hp, mul_zero]
  | zero => simp
  | one => simpa using hf.one_eq_zero
  | coprime a b ha hb hab hia hib =>
      intro _
      rw [hf (by omega) (by omega), hia (by omega), hib (by omega), add_zero]

/-- Binary recursion gives the elementary logarithmic growth bound used at
the start of the rigidity argument. -/
lemma PosCompletelyAdditive.abs_le_natLog_two_mul
    {f : ℕ → ℝ} (hf : PosCompletelyAdditive f) {K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ K) :
    ∀ n : ℕ, 0 < n →
      |f n| ≤ (Nat.log 2 n : ℝ) * (|f 2| + K) := by
  intro n
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => simp [hf.one_eq_zero]
  | bit b n hn ih =>
      intro _
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hcoeff : 0 ≤ |f 2| + K := add_nonneg (abs_nonneg _) hK
      have hlog : Nat.log 2 (Nat.bit b n) = Nat.log 2 n + 1 :=
        Nat.log_two_bit hn
      cases b with
      | false =>
          simp only [Nat.bit_false_apply] at hlog ⊢
          have hadd := hf (a := 2) (b := n) (by omega) hnpos
          rw [hadd]
          calc
            |f 2 + f n| ≤ |f 2| + |f n| := abs_add_le _ _
            _ ≤ |f 2| + (Nat.log 2 n : ℝ) * (|f 2| + K) :=
              add_le_add le_rfl (ih hnpos)
            _ ≤ ((Nat.log 2 n : ℝ) + 1) * (|f 2| + K) := by
              nlinarith [abs_nonneg (f 2)]
            _ = (Nat.log 2 (2 * n) : ℝ) * (|f 2| + K) := by
              rw [hlog]
              push_cast
              rfl
      | true =>
          simp only [Nat.bit_true_apply] at hlog ⊢
          have hadd := hf (a := 2) (b := n) (by omega) hnpos
          have hstep := hgap (2 * n)
          calc
            |f (2 * n + 1)|
                = |(f (2 * n + 1) - f (2 * n)) + f (2 * n)| := by
                    congr 1
                    ring
            _ ≤ |f (2 * n + 1) - f (2 * n)| + |f (2 * n)| :=
              abs_add_le _ _
            _ ≤ K + |f (2 * n)| :=
              add_le_add hstep le_rfl
            _ = K + |f 2 + f n| := by rw [hadd]
            _ ≤ K + (|f 2| + |f n|) :=
              add_le_add le_rfl (abs_add_le _ _)
            _ ≤ K + (|f 2| + (Nat.log 2 n : ℝ) * (|f 2| + K)) := by
              gcongr
              exact ih hnpos
            _ = ((Nat.log 2 n : ℝ) + 1) * (|f 2| + K) := by ring
            _ = (Nat.log 2 (2 * n + 1) : ℝ) * (|f 2| + K) := by
              rw [hlog]
              push_cast
              rfl

/-- A quantitative one-sided Cauchy estimate gives a limit with the same
pointwise tail estimate.  This is the abstract dyadic-limit step in Máté's
construction. -/
lemma tendsto_of_geometric_tail_bound (A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ k l : ℕ, k ≤ l → |A l - A k| ≤ C / (2 : ℝ) ^ k) :
    ∃ g : ℝ, Tendsto A atTop (𝓝 g) ∧
      ∀ k : ℕ, |A k - g| ≤ C / (2 : ℝ) ^ k := by
  have hzero : Tendsto (fun k : ℕ => C / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hCauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [Real.dist_eq, abs_sub_comm]
      exact (hA m n hmn).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg hC] using hN m hm)
    · rw [Real.dist_eq]
      exact (hA n m hnm).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg hC] using hN n hn)
  rcases cauchySeq_tendsto_of_complete hCauchy with ⟨g, hg⟩
  refine ⟨g, hg, fun k => ?_⟩
  have hlim : Tendsto (fun l : ℕ => |A l - A k|) atTop (𝓝 |g - A k|) :=
    (hg.sub tendsto_const_nhds).abs
  rw [abs_sub_comm]
  exact le_of_tendsto hlim <|
    Filter.eventually_atTop.2 ⟨k, fun l hl => hA k l hl⟩

/-- The normalized dyadic values used in Máté's construction. -/
def dyadicValue (f : ℕ → ℝ) (n k : ℕ) : ℝ :=
  f (n ^ (2 ^ k)) / (2 : ℝ) ^ k

/-- Máté's second estimate gives the quantitative Cauchy bound for the
normalized dyadic values. -/
lemma dyadicValue_tail
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k l : ℕ) (hn : 0 < n) (hkl : k ≤ l) :
    |dyadicValue f n l - dyadicValue f n k| ≤
      4 * M / (2 : ℝ) ^ k := by
  have hpow : (n ^ (2 ^ k)) ^ (2 ^ (l - k)) = n ^ (2 ^ l) := by
    rw [← pow_mul, ← pow_add]
    congr 2
    omega
  have hmate := mate_two hf hM hgap (n ^ (2 ^ k)) (l - k)
    (show 1 ≤ n ^ (2 ^ k) by exact (pow_pos hn _))
  rw [hpow] at hmate
  have htwo : (((2 ^ (l - k) : ℕ) : ℝ)) = (2 : ℝ) ^ (l - k) := by
    norm_num
  rw [htwo] at hmate
  simp only [dyadicValue]
  have hden : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hscale : f (n ^ (2 ^ k)) / (2 : ℝ) ^ k =
      (f (n ^ (2 ^ k)) * (2 : ℝ) ^ (l - k)) / (2 : ℝ) ^ l := by
    have hpowers : (2 : ℝ) ^ l =
        (2 : ℝ) ^ k * (2 : ℝ) ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkl]
    field_simp
    rw [hpowers]
    ring
  rw [hscale, ← sub_div, abs_div]
  rw [abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    |f (n ^ (2 ^ l)) - f (n ^ (2 ^ k)) * (2 : ℝ) ^ (l - k)|
        = |f (n ^ (2 ^ l)) - (2 : ℝ) ^ (l - k) *
            f (n ^ (2 ^ k))| := by ring_nf
    _ ≤ 4 * (2 : ℝ) ^ (l - k) * M := hmate
    _ = (4 * M / (2 : ℝ) ^ k) * (2 : ℝ) ^ l := by
      have hpowers : (2 : ℝ) ^ l =
          (2 : ℝ) ^ k * (2 : ℝ) ^ (l - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkl]
      rw [hpowers]
      field_simp

/-- Every positive base has a dyadic limit, with Máté's uniform tail
estimate. -/
lemma exists_dyadic_limit
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M) (n : ℕ) (hn : 0 < n) :
    ∃ g : ℝ, Tendsto (dyadicValue f n) atTop (𝓝 g) ∧
      ∀ k : ℕ, |dyadicValue f n k - g| ≤ 4 * M / (2 : ℝ) ^ k := by
  exact tendsto_of_geometric_tail_bound (dyadicValue f n) (4 * M)
    (mul_nonneg (by norm_num) hM)
    (fun k l hkl ↦ dyadicValue_tail hf hM hgap n k l hn hkl)

/-- Normalized values at two positive exponents are close when the exponents
are a bounded distance apart.  This is the quantitative local-oscillation
estimate used to pass from Máté's sparse grids to every exponent. -/
lemma normalized_power_sub_le
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n t v : ℕ) (hn : 0 < n) (ht : 0 < t) (hv : 0 < v) :
    |f (n ^ t) / (t : ℝ) - f (n ^ v) / (v : ℝ)| ≤
      (4 * (Nat.dist t v : ℝ) * (n : ℝ) * M +
        (|f n| + 4 * (n : ℝ) * M) * (Nat.dist t v : ℝ)) / (t : ℝ) := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hd := mate_three hf hM hgap n t v hn ht hv
  have hvstep := mate_three hf hM hgap n 1 v hn (by omega) hv
  have hdistOne : (Nat.dist v 1 : ℝ) ≤ (v : ℝ) := by
    rw [Nat.dist_eq_sub_of_le_right (by omega)]
    exact_mod_cast Nat.sub_le v 1
  have hvalue : |f (n ^ v)| ≤
      (v : ℝ) * (|f n| + 4 * (n : ℝ) * M) := by
    calc
      |f (n ^ v)| = |(f (n ^ v) - f n) + f n| := by
        congr 1
        ring
      _ ≤ |f (n ^ v) - f n| + |f n| := abs_add_le _ _
      _ ≤ 4 * (Nat.dist v 1 : ℝ) * (n : ℝ) * M + |f n| :=
        add_le_add (by simpa using hvstep) le_rfl
      _ ≤ 4 * (v : ℝ) * (n : ℝ) * M + |f n| := by
        gcongr
      _ ≤ (v : ℝ) * (|f n| + 4 * (n : ℝ) * M) := by
        have hvone : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
        have habs : 0 ≤ |f n| := abs_nonneg _
        nlinarith
  have hvalueNorm : |f (n ^ v) / (v : ℝ)| ≤
      |f n| + 4 * (n : ℝ) * M := by
    rw [abs_div, abs_of_pos hvR]
    exact (div_le_iff₀ hvR).2 (by simpa [mul_comm] using hvalue)
  have hcastdist : |(v : ℝ) - (t : ℝ)| = (Nat.dist t v : ℝ) := by
    rcases le_total t v with htv | hvt
    · have hcast : (t : ℝ) ≤ (v : ℝ) := by exact_mod_cast htv
      rw [Nat.dist_eq_sub_of_le htv, abs_of_nonneg (sub_nonneg.mpr hcast),
        Nat.cast_sub htv]
    · have hcast : (v : ℝ) ≤ (t : ℝ) := by exact_mod_cast hvt
      rw [Nat.dist_eq_sub_of_le_right hvt, abs_of_nonpos (sub_nonpos.mpr hcast),
        Nat.cast_sub hvt]
      ring
  have hratio : |(v : ℝ) / (t : ℝ) - 1| =
      (Nat.dist t v : ℝ) / (t : ℝ) := by
    have heq : (v : ℝ) / (t : ℝ) - 1 =
        ((v : ℝ) - (t : ℝ)) / (t : ℝ) := by
      field_simp [htR.ne']
    rw [heq, abs_div, abs_of_pos htR, hcastdist]
  have hid : f (n ^ t) / (t : ℝ) - f (n ^ v) / (v : ℝ) =
      (f (n ^ t) - f (n ^ v)) / (t : ℝ) +
        (f (n ^ v) / (v : ℝ)) * ((v : ℝ) / (t : ℝ) - 1) := by
    field_simp
    ring
  rw [hid]
  calc
    |(f (n ^ t) - f (n ^ v)) / (t : ℝ) +
        (f (n ^ v) / (v : ℝ)) * ((v : ℝ) / (t : ℝ) - 1)|
        ≤ |(f (n ^ t) - f (n ^ v)) / (t : ℝ)| +
          |(f (n ^ v) / (v : ℝ)) * ((v : ℝ) / (t : ℝ) - 1)| :=
            abs_add_le _ _
    _ = |f (n ^ t) - f (n ^ v)| / (t : ℝ) +
          |f (n ^ v) / (v : ℝ)| *
            ((Nat.dist t v : ℝ) / (t : ℝ)) := by
      rw [abs_div, abs_of_pos htR, abs_mul, hratio]
    _ ≤ (4 * (Nat.dist t v : ℝ) * (n : ℝ) * M) / (t : ℝ) +
          (|f n| + 4 * (n : ℝ) * M) *
            ((Nat.dist t v : ℝ) / (t : ℝ)) := by
      gcongr
      simpa [abs_sub_comm, Nat.dist_comm] using hd
    _ = (4 * (Nat.dist t v : ℝ) * (n : ℝ) * M +
          (|f n| + 4 * (n : ℝ) * M) * (Nat.dist t v : ℝ)) /
            (t : ℝ) := by ring

/-- The admissible multiplier at dyadic scale `k`.  It is congruent to one
modulo `n^(2^k)-1`, hence is coprime to that modulus. -/
def gridMultiplier (n k t : ℕ) : ℕ :=
  let D := 2 ^ k
  let q := n ^ D - 1
  q * (t / (q * D)) + 1

/-- The nearby exponent on Máté's admissible grid. -/
def gridExponent (n k t : ℕ) : ℕ :=
  gridMultiplier n k t * 2 ^ k

lemma gridMultiplier_pos (n k t : ℕ) : 0 < gridMultiplier n k t := by
  simp [gridMultiplier]

lemma gridMultiplier_coprime (n k t : ℕ) :
    (gridMultiplier n k t).Coprime (n ^ (2 ^ k) - 1) := by
  unfold gridMultiplier
  simp [add_comm]

lemma gridExponent_pos (n k t : ℕ) : 0 < gridExponent n k t := by
  exact mul_pos (gridMultiplier_pos n k t) (pow_pos (by omega) k)

/-- For `n ≥ 2`, the admissible grid exponent stays within one fixed grid
spacing of the target exponent. -/
lemma gridExponent_dist_le (n k t : ℕ) (hn : 2 ≤ n) :
    Nat.dist t (gridExponent n k t) ≤
      (n ^ (2 ^ k) - 1) * 2 ^ k := by
  let D := 2 ^ k
  let q := n ^ D - 1
  let Q := q * D
  let a := t / Q
  let r := t % Q
  have hD : 0 < D := by simp [D]
  have hnD : 2 ≤ n ^ D := by
    exact (show 2 ≤ n ^ D by
      have hDone : 1 ≤ D := by omega
      exact le_trans hn (Nat.le_pow hDone))
  have hq : 0 < q := by simp only [q]; omega
  have hQ : 0 < Q := mul_pos hq hD
  have hDleQ : D ≤ Q := by
    simp only [Q]
    nlinarith
  have hr : r < Q := Nat.mod_lt t hQ
  have htRep : t = a * Q + r := by
    simpa [a, r, mul_comm] using (Nat.div_add_mod t Q).symm
  have hvRep : gridExponent n k t = a * Q + D := by
    simp only [gridExponent, gridMultiplier, D, q, Q, a]
    ring
  have hdist : Nat.dist r D ≤ Q := by
    rcases le_total r D with hrD | hDr
    · rw [Nat.dist_eq_sub_of_le hrD]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hDr]
      omega
  calc
    Nat.dist t (gridExponent n k t) =
        Nat.dist (a * Q + r) (a * Q + D) := by rw [← htRep, ← hvRep]
    _ = Nat.dist r D := Nat.dist_add_add_left (a * Q) r D
    _ ≤ Q := hdist
    _ = (n ^ (2 ^ k) - 1) * 2 ^ k := rfl

/-- At every admissible grid exponent, the normalized power value is within
`6M/2^k` of the dyadic limit. -/
lemma grid_normalized_bound
    {f : ℕ → ℝ} {M g : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k t : ℕ) (hn : 0 < n)
    (htail : ∀ j : ℕ, |dyadicValue f n j - g| ≤ 4 * M / (2 : ℝ) ^ j) :
    |f (n ^ (gridExponent n k t)) / (gridExponent n k t : ℝ) - g| ≤
      6 * M / (2 : ℝ) ^ k := by
  let D := 2 ^ k
  let s := gridMultiplier n k t
  have hD : 0 < D := by simp [D]
  have hs : 0 < s := gridMultiplier_pos n k t
  have hnD : 1 ≤ n ^ D := pow_pos hn D
  have hcop : s.Coprime (n ^ D - 1) := gridMultiplier_coprime n k t
  have hmate := mate_one hf hM hgap (n ^ D) s hnD hs hcop
  have hv : gridExponent n k t = s * D := rfl
  have hpow : (n ^ D) ^ s = n ^ (s * D) := by
    rw [← pow_mul]
    congr 1
    exact Nat.mul_comm D s
  rw [hpow] at hmate
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hnormEq :
      |f (n ^ (s * D)) / ((s * D : ℕ) : ℝ) -
          f (n ^ D) / (D : ℝ)| =
        |f (n ^ (s * D)) - (s : ℝ) * f (n ^ D)| /
          ((s : ℝ) * (D : ℝ)) := by
    push_cast
    have heq :
        f (n ^ (s * D)) / ((s : ℝ) * (D : ℝ)) - f (n ^ D) / (D : ℝ) =
          (f (n ^ (s * D)) - (s : ℝ) * f (n ^ D)) /
            ((s : ℝ) * (D : ℝ)) := by
      field_simp [hsR.ne', hDR.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hsR hDR)]
  have hnorm :
      |f (n ^ (s * D)) / ((s * D : ℕ) : ℝ) -
          f (n ^ D) / (D : ℝ)| ≤ 2 * M / (D : ℝ) := by
    rw [hnormEq]
    apply (div_le_iff₀ (mul_pos hsR hDR)).2
    calc
      |f (n ^ (s * D)) - (s : ℝ) * f (n ^ D)| ≤
          2 * (s : ℝ) * M := hmate
      _ = (2 * M / (D : ℝ)) * ((s : ℝ) * (D : ℝ)) := by
        field_simp [hDR.ne']
  have htailk := htail k
  have hdyadic : dyadicValue f n k = f (n ^ D) / (D : ℝ) := by
    simp [dyadicValue, D]
  rw [hv]
  calc
    |f (n ^ (s * D)) / ((s * D : ℕ) : ℝ) - g| ≤
        |f (n ^ (s * D)) / ((s * D : ℕ) : ℝ) - f (n ^ D) / (D : ℝ)| +
          |f (n ^ D) / (D : ℝ) - g| := abs_sub_le _ _ _
    _ ≤ 2 * M / (D : ℝ) + 4 * M / (D : ℝ) := by
      gcongr
      simpa [hdyadic, D] using htailk
    _ = 6 * M / (2 : ℝ) ^ k := by
      simp only [D]
      norm_num
      ring

/-- Replacing an exponent by its nearby admissible grid exponent changes the
normalized power value by a quantity tending to zero. -/
lemma normalized_power_grid_local_tendsto
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 2 ≤ n) :
    Tendsto
      (fun t : ℕ ↦
        |f (n ^ t) / (t : ℝ) -
          f (n ^ (gridExponent n k t)) / (gridExponent n k t : ℝ)|)
      atTop (𝓝 0) := by
  let B : ℝ := ((n ^ (2 ^ k) - 1) * 2 ^ k : ℕ)
  let A : ℝ := 4 * (n : ℝ) * M + (|f n| + 4 * (n : ℝ) * M)
  let C : ℝ := B * A
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hC : 0 ≤ C := by
    exact mul_nonneg (by positivity) hA
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun t ↦ abs_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : 0 < t := by omega
    have hvpos : 0 < gridExponent n k t := gridExponent_pos n k t
    have hraw := normalized_power_sub_le hf hM hgap n t (gridExponent n k t)
      (by omega) htpos hvpos
    have hdistNat := gridExponent_dist_le n k t hn
    have hdist : (Nat.dist t (gridExponent n k t) : ℝ) ≤ B := by
      dsimp [B]
      exact_mod_cast hdistNat
    have hnum :
        4 * (Nat.dist t (gridExponent n k t) : ℝ) * (n : ℝ) * M +
            (|f n| + 4 * (n : ℝ) * M) *
              (Nat.dist t (gridExponent n k t) : ℝ) ≤ C := by
      have hmul := mul_le_mul_of_nonneg_right hdist hA
      dsimp [C]
      dsimp [A] at hmul
      nlinarith
    exact hraw.trans (div_le_div_of_nonneg_right hnum (by positivity))
  · exact tendsto_const_div_atTop_nhds_zero_nat C

/-- The dyadic limit is also the limit of normalized values along all
positive exponents. -/
lemma tendsto_normalized_powers_of_dyadic_limit
    {f : ℕ → ℝ} {M g : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n : ℕ) (hn : 0 < n)
    (htail : ∀ j : ℕ, |dyadicValue f n j - g| ≤ 4 * M / (2 : ℝ) ^ j) :
    Tendsto (fun t : ℕ ↦ f (n ^ t) / (t : ℝ)) atTop (𝓝 g) := by
  by_cases hn1 : n = 1
  · subst n
    have hf1 : f 1 = 0 := hf.one_eq_zero
    have hg0 : g = 0 := by
      have hMseq : ∀ k : ℕ, |g| ≤ 4 * M / (2 : ℝ) ^ k := by
        intro k
        simpa [dyadicValue, hf1, abs_neg] using htail k
      have hlim : Tendsto (fun k : ℕ ↦ 4 * M / (2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      have : |g| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hMseq)
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp [hf1, hg0]
  · have hn2 : 2 ≤ n := by omega
    let e : ℕ → ℝ := fun k ↦ 6 * M / (2 : ℝ) ^ k
    have he0 : Tendsto e atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    apply Erdos491LimitScratch.tendsto_of_approximation_grids
      (fun t : ℕ ↦ f (n ^ t) / (t : ℝ)) g (gridExponent n) e he0
    · intro k
      exact div_nonneg (mul_nonneg (by norm_num) hM) (by positivity)
    · intro k
      exact normalized_power_grid_local_tendsto hf hM hgap n k hn2
    · intro k t
      exact grid_normalized_bound hf hM hgap n k t hn htail

/-- Máté's decomposition: every additive function with uniformly bounded
adjacent differences is uniformly close to a completely additive function. -/
theorem mate_decomposition
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M) :
    ∃ g : ℕ → ℝ, PosCompletelyAdditive g ∧
      ∀ n : ℕ, 0 < n → |f n - g n| ≤ 4 * M := by
  let chosenLimit (n : ℕ) (hn : 0 < n) : ℝ :=
    Classical.choose (exists_dyadic_limit hf hM hgap n hn)
  let g : ℕ → ℝ := fun n ↦ if hn : 0 < n then chosenLimit n hn else 0
  have hg (n : ℕ) (hn : 0 < n) :
      Tendsto (dyadicValue f n) atTop (𝓝 (g n)) := by
    rw [show g n = chosenLimit n hn by simp [g, hn]]
    exact (Classical.choose_spec (exists_dyadic_limit hf hM hgap n hn)).1
  have htail (n : ℕ) (hn : 0 < n) :
      ∀ k : ℕ, |dyadicValue f n k - g n| ≤ 4 * M / (2 : ℝ) ^ k := by
    rw [show g n = chosenLimit n hn by simp [g, hn]]
    exact (Classical.choose_spec (exists_dyadic_limit hf hM hgap n hn)).2
  have hall (n : ℕ) (hn : 0 < n) :
      Tendsto (fun t : ℕ ↦ f (n ^ t) / (t : ℝ)) atTop (𝓝 (g n)) :=
    tendsto_normalized_powers_of_dyadic_limit hf hM hgap n hn (htail n hn)
  have hcop : ∀ ⦃a b : ℕ⦄, 0 < a → 0 < b → a.Coprime b →
      g (a * b) = g a + g b := by
    intro a b ha hb hab
    exact Erdos491LimitScratch.coprime_additive_of_dyadic_limits f g
      (fun _ _ hcop ↦ hf hcop) hg ha hb hab
  have hpow : ∀ n r : ℕ, 0 < n → 0 < r →
      g (n ^ r) = (r : ℝ) * g n :=
    Erdos491LimitScratch.power_homogeneous_of_all_exponent_limits f g hall
  have hcomplete : PosCompletelyAdditive g := by
    intro a b ha hb
    exact Erdos491LimitScratch.completely_additive_of_coprime_and_powers g
      (fun _ _ hab ↦ hcop (by omega) (by omega) hab) hpow ha hb
  refine ⟨g, hcomplete, fun n hn ↦ ?_⟩
  have h0 := htail n hn 0
  simpa [dyadicValue] using h0

/-- A finite, scale-uniform version of Elliott's logarithmic approximation
theorem.  The constant `B` is independent of the cutoff `X`; the approximating
slope may depend on `X`. -/
def UniformFiniteLogApprox (g : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ X →
      |g n - c * Real.log (n : ℝ)| ≤ B

/-- The genuinely needed quantitative input is weaker than a uniform
Elliott bound.  For each fixed positive `n`, it is enough to approximate the
two powers `n^r` and `2^r` by one logarithmic slope with an error `E r` such
that `E r / r → 0`. -/
def PowerSublinearLogApprox (g : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ E : ℕ → ℝ,
      (∀ r : ℕ, 0 ≤ E r) ∧
      Tendsto (fun r : ℕ ↦ E r / (r : ℝ)) atTop (𝓝 0) ∧
      ∀ r : ℕ, 0 < r →
        ∃ c : ℝ,
          |g (n ^ r) - c * Real.log ((n ^ r : ℕ) : ℝ)| ≤ E r ∧
          |g (2 ^ r) - c * Real.log ((2 ^ r : ℕ) : ℝ)| ≤ E r

/-- A power-sublinear finite logarithmic approximation already kills every
normalized completely additive function.  This is the exact endpoint needed
from the analytic part of Wirsing's argument. -/
lemma PosCompletelyAdditive.eq_zero_of_powerSublinearLogApprox
    {g : ℕ → ℝ} (hg : PosCompletelyAdditive g) (hg2 : g 2 = 0)
    (happrox : PowerSublinearLogApprox g) :
    ∀ n : ℕ, 0 < n → g n = 0 := by
  intro n hn
  obtain ⟨E, hE, hE0, happ⟩ := happrox n hn
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let A : ℝ := 1 + Real.log (n : ℝ) / Real.log 2
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hbound : ∀ᶠ r : ℕ in atTop,
      |g n| ≤ A * (E r / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrpos : 0 < r := by omega
    obtain ⟨c, hnr, h2r⟩ := happ r hrpos
    rw [hg.pow hn r, Nat.cast_pow, Real.log_pow] at hnr
    rw [hg.pow (by omega : 0 < (2 : ℕ)) r, hg2, mul_zero,
      Nat.cast_pow, Real.log_pow] at h2r
    simp only [zero_sub, abs_neg] at h2r
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hratio : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg hlogn hlog2.le
    have hid :
        (r : ℝ) * g n =
          ((r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))) +
            (Real.log (n : ℝ) / Real.log 2) *
              (c * ((r : ℝ) * Real.log 2)) := by
      field_simp [hlog2.ne']
      ring
    have hscaled : (r : ℝ) * |g n| ≤ A * E r := by
      calc
        (r : ℝ) * |g n| = |(r : ℝ) * g n| := by
          rw [abs_mul, abs_of_pos hrR]
        _ = |((r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))) +
              (Real.log (n : ℝ) / Real.log 2) *
                (c * ((r : ℝ) * Real.log 2))| := congrArg abs hid
        _ ≤ |(r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))| +
              |(Real.log (n : ℝ) / Real.log 2) *
                (c * ((r : ℝ) * Real.log 2))| := abs_add_le _ _
        _ = |(r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))| +
              (Real.log (n : ℝ) / Real.log 2) *
                |c * ((r : ℝ) * Real.log 2)| := by
          rw [abs_mul, abs_of_nonneg hratio]
        _ ≤ E r + (Real.log (n : ℝ) / Real.log 2) * E r := by
          exact add_le_add hnr (mul_le_mul_of_nonneg_left h2r hratio)
        _ = A * E r := by dsimp [A]; ring
    calc
      |g n| = ((r : ℝ) * |g n|) / (r : ℝ) := by field_simp
      _ ≤ (A * E r) / (r : ℝ) :=
        div_le_div_of_nonneg_right hscaled hrR.le
      _ = A * (E r / (r : ℝ)) := by ring
  have htend : Tendsto (fun r : ℕ ↦ A * (E r / (r : ℝ)))
      atTop (𝓝 0) := by simpa using hE0.const_mul A
  have hzero : |g n| ≤ 0 := ge_of_tendsto htend hbound
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

/-- The elementary compactness-free payoff from Elliott's uniform finite
approximation.  Simultaneously testing `n^r` and `2^r` makes the varying
slope `O(1/r)`; complete additivity then forces a function normalized by
`g 2 = 0` to vanish. -/
lemma PosCompletelyAdditive.eq_zero_of_uniformFiniteLogApprox
    {g : ℕ → ℝ} (hg : PosCompletelyAdditive g) (hg2 : g 2 = 0)
    {B : ℝ} (hB : 0 ≤ B) (happrox : UniformFiniteLogApprox g B) :
    ∀ n : ℕ, 0 < n → g n = 0 := by
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    exact hg.one_eq_zero
  have hn2 : 2 ≤ n := by omega
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let C : ℝ := B + (Real.log (n : ℝ) / Real.log 2) * B
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpowBound : ∀ r : ℕ, 0 < r → (r : ℝ) * |g n| ≤ C := by
    intro r hr
    let X := max (n ^ r) (2 ^ r)
    have hX2 : 2 ≤ X := by
      exact le_trans (show 2 ≤ 2 ^ r by
        have : 1 ≤ r := by omega
        exact Nat.le_pow this) (Nat.le_max_right _ _)
    obtain ⟨c, hc⟩ := happrox X hX2
    have hnr : 1 ≤ n ^ r := by
      have := pow_pos hn r
      omega
    have h2r : 1 ≤ 2 ^ r := by
      have : 0 < 2 ^ r := pow_pos (by omega) r
      omega
    have hnX : n ^ r ≤ X := Nat.le_max_left _ _
    have h2X : 2 ^ r ≤ X := Nat.le_max_right _ _
    have hnApprox := hc (n ^ r) hnr hnX
    have h2Approx := hc (2 ^ r) h2r h2X
    rw [hg.pow hn r, Nat.cast_pow, Real.log_pow] at hnApprox
    rw [hg.pow (by omega : 0 < (2 : ℕ)) r, hg2, mul_zero,
      Nat.cast_pow, Real.log_pow] at h2Approx
    simp only [zero_sub, abs_neg] at h2Approx
    have hrR : 0 ≤ (r : ℝ) := by positivity
    have hratio : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg hlogn hlog2.le
    have hid :
        (r : ℝ) * g n =
          ((r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))) +
            (Real.log (n : ℝ) / Real.log 2) *
              (c * ((r : ℝ) * Real.log 2)) := by
      field_simp [hlog2.ne']
      ring
    calc
      (r : ℝ) * |g n| = |(r : ℝ) * g n| := by
        rw [abs_mul, abs_of_nonneg hrR]
      _ = |((r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))) +
            (Real.log (n : ℝ) / Real.log 2) *
              (c * ((r : ℝ) * Real.log 2))| := congrArg abs hid
      _ ≤ |(r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))| +
            |(Real.log (n : ℝ) / Real.log 2) *
              (c * ((r : ℝ) * Real.log 2))| := abs_add_le _ _
      _ = |(r : ℝ) * g n - c * ((r : ℝ) * Real.log (n : ℝ))| +
            (Real.log (n : ℝ) / Real.log 2) *
              |c * ((r : ℝ) * Real.log 2)| := by
        rw [abs_mul, abs_of_nonneg hratio]
      _ ≤ B + (Real.log (n : ℝ) / Real.log 2) * B := by
        apply add_le_add hnApprox
        apply mul_le_mul_of_nonneg_left _ hratio
        simpa using h2Approx
      _ = C := rfl
  by_contra hne
  have habs : 0 < |g n| := abs_pos.mpr hne
  obtain ⟨r : ℕ, hr⟩ := exists_nat_gt (C / |g n|)
  have hrpos : 0 < r := by
    have hquot : 0 ≤ C / |g n| := div_nonneg hC habs.le
    exact_mod_cast (lt_of_le_of_lt hquot hr)
  have hrreal : C / |g n| < (r : ℝ) := by exact_mod_cast hr
  have hstrict : C < (r : ℝ) * |g n| :=
    (div_lt_iff₀ habs).mp hrreal
  exact (not_lt_of_ge (hpowBound r hrpos)) hstrict

/-- The exact completely-additive rigidity statement needed after Máté's
decomposition.  Wirsing proved the stronger result with only a one-sided
bound on the adjacent differences. -/
def CompletelyAdditiveBoundedGapRigidity : Prop :=
  ∀ (g : ℕ → ℝ) (K : ℝ),
    PosCompletelyAdditive g → 0 ≤ K →
    (∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ K) →
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → g n = c * Real.log (n : ℝ)

/-- The elementary outer reduction of Problem 491 to Wirsing's rigidity
theorem. -/
theorem problemStatement_of_completelyAdditiveBoundedGapRigidity
    (hW : CompletelyAdditiveBoundedGapRigidity) : ProblemStatement := by
  intro f hf hstrict
  obtain ⟨M, hM, hgap⟩ := exists_nonneg_adjacent_bound_of_strict hstrict
  obtain ⟨g, hgcomplete, hfg⟩ := mate_decomposition hf hM hgap
  have hgapg : ∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ 9 * M := by
    intro n hn
    calc
      |g (n + 1) - g n| =
          |(g (n + 1) - f (n + 1)) + (f (n + 1) - f n) +
            (f n - g n)| := by
              congr 1
              ring
      _ ≤ |g (n + 1) - f (n + 1)| + |f (n + 1) - f n| +
          |f n - g n| := by
            calc
              _ ≤ |(g (n + 1) - f (n + 1)) + (f (n + 1) - f n)| +
                  |f n - g n| := abs_add_le _ _
              _ ≤ (|g (n + 1) - f (n + 1)| + |f (n + 1) - f n|) +
                  |f n - g n| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 4 * M + M + 4 * M := by
        gcongr
        · simpa [abs_sub_comm] using hfg (n + 1) (by omega)
        · exact hgap n
        · exact hfg n hn
      _ = 9 * M := by ring
  obtain ⟨c, hc⟩ :=
    hW g (9 * M) hgcomplete (mul_nonneg (by norm_num) hM) hgapg
  apply hasLogarithmicMainTerm_of_explicit_bound
  exact ⟨c, 4 * M, mul_nonneg (by norm_num) hM,
    fun n hn ↦ by simpa [hc n hn] using hfg n hn⟩

/-- Sparse approximation grids whose errors tend to zero determine the full
limit.  The local-oscillation estimate is kept as a separate interface. -/
lemma tendsto_of_approximation_grids (F : ℕ → ℝ) (g : ℝ)
    (v : ℕ → ℕ → ℕ) (e : ℕ → ℝ)
    (he0 : Tendsto e atTop (𝓝 0)) (he : ∀ k, 0 ≤ e k)
    (hlocal : ∀ k, Tendsto (fun t => |F t - F (v k t)|) atTop (𝓝 0))
    (hgrid : ∀ k t, |F (v k t) - g| ≤ e k) :
    Tendsto F atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp he0 (ε / 2) (by positivity) with ⟨K, hK⟩
  have heK : e K < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (he K)] using hK K le_rfl
  rcases Metric.tendsto_atTop.mp (hlocal K) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  rw [Real.dist_eq]
  calc
    |F t - g| ≤ |F t - F (v K t)| + |F (v K t) - g| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by
      simpa [Real.dist_eq] using hN t ht) ((hgrid K t).trans_lt heK)
    _ = ε := by ring

/-- Pointwise dyadic limits preserve coprime additivity on positive inputs. -/
lemma coprimeAdditive_of_dyadic_limits (f g : ℕ → ℝ)
    (hf : CoprimeAdditive f)
    (hg : ∀ n : ℕ, 0 < n →
      Tendsto (fun k : ℕ => f (n ^ (2 ^ k)) / (2 : ℝ) ^ k) atTop (𝓝 (g n))) :
    ∀ ⦃a b : ℕ⦄, 0 < a → 0 < b → a.Coprime b →
      g (a * b) = g a + g b := by
  intro a b ha hb hab
  have hseq : ∀ k : ℕ,
      f ((a * b) ^ (2 ^ k)) / (2 : ℝ) ^ k =
        f (a ^ (2 ^ k)) / (2 : ℝ) ^ k +
          f (b ^ (2 ^ k)) / (2 : ℝ) ^ k := by
    intro k
    rw [mul_pow, hf (hab.pow _ _)]
    ring
  have hsum : Tendsto
      (fun k : ℕ => f (a ^ (2 ^ k)) / (2 : ℝ) ^ k +
        f (b ^ (2 ^ k)) / (2 : ℝ) ^ k) atTop (𝓝 (g a + g b)) :=
    (hg a ha).add (hg b hb)
  exact tendsto_nhds_unique (hg (a * b) (mul_pos ha hb))
    (hsum.congr' (Filter.Eventually.of_forall fun k => (hseq k).symm))

/-- If normalized values along all positive exponents converge, their limit
is homogeneous under positive natural powers. -/
lemma power_homogeneous_of_all_exponent_limits (f g : ℕ → ℝ)
    (hg : ∀ n : ℕ, 0 < n →
      Tendsto (fun t : ℕ => f (n ^ t) / (t : ℝ)) atTop (𝓝 (g n))) :
    ∀ n r : ℕ, 0 < n → 0 < r → g (n ^ r) = (r : ℝ) * g n := by
  intro n r hn hr
  have hmul : Tendsto (fun t : ℕ => r * t) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun a ha => ha.trans ?_⟩
    simpa only [one_mul] using
      Nat.mul_le_mul_right a (Nat.one_le_iff_ne_zero.2 hr.ne')
  have hsub : Tendsto
      (fun t : ℕ => f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)) atTop (𝓝 (g n)) := by
    change Tendsto
      ((fun s : ℕ => f (n ^ s) / (s : ℝ)) ∘ (fun t : ℕ => r * t))
      atTop (𝓝 (g n))
    exact (hg n hn).comp hmul
  have hscaled : Tendsto
      (fun t : ℕ => (r : ℝ) * (f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)))
      atTop (𝓝 ((r : ℝ) * g n)) := tendsto_const_nhds.mul hsub
  have heq : ∀ᶠ t : ℕ in atTop,
      f ((n ^ r) ^ t) / (t : ℝ) =
        (r : ℝ) * (f (n ^ (r * t)) / ((r * t : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun t ht => ht⟩] with t ht
    rw [pow_mul]
    push_cast
    field_simp [Nat.ne_of_gt ht, hr.ne']
  have heq' :
      (fun t : ℕ => (r : ℝ) * (f (n ^ (r * t)) / ((r * t : ℕ) : ℝ))) =ᶠ[atTop]
        (fun t : ℕ => f ((n ^ r) ^ t) / (t : ℝ)) := by
    filter_upwards [heq] with t ht
    exact ht.symm
  exact tendsto_nhds_unique (hg (n ^ r) (pow_pos hn r))
    (hscaled.congr' heq')

/-- A bounded perturbation of a function with bounded adjacent differences
again has bounded adjacent differences. -/
lemma adjacent_bound_of_uniform_approximation
    {f g : ℕ → ℝ} {M B : ℝ}
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (happrox : ∀ n : ℕ, |f n - g n| ≤ B) (n : ℕ) :
    |g (n + 1) - g n| ≤ M + 2 * B := by
  calc
    |g (n + 1) - g n| =
        |(g (n + 1) - f (n + 1)) + (f (n + 1) - f n) +
          (f n - g n)| := by
            congr 1
            ring
    _ ≤ |(g (n + 1) - f (n + 1)) + (f (n + 1) - f n)| +
          |f n - g n| := abs_add_le _ _
    _ ≤ (|g (n + 1) - f (n + 1)| + |f (n + 1) - f n|) +
          |f n - g n| :=
            add_le_add (abs_add_le _ _) le_rfl
    _ ≤ B + M + B := by
          gcongr
          · simpa [abs_sub_comm] using happrox (n + 1)
          · exact hgap n
          · exact happrox n
    _ = M + 2 * B := by ring

/-- Transfer an exact logarithmic description across a uniform approximation. -/
lemma log_bound_of_uniform_approximation
    {f g : ℕ → ℝ} {c B : ℝ}
    (happrox : ∀ n : ℕ, 0 < n → |f n - g n| ≤ B)
    (hg : ∀ n : ℕ, 0 < n → g n = c * Real.log (n : ℝ)) :
    ∀ n : ℕ, 0 < n → |f n - c * Real.log (n : ℝ)| ≤ B := by
  intro n hn
  simpa [hg n hn] using happrox n hn

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/Homogenization.lean` -/

section
/-!
# The uniform `2M` reduction

Keeping the additive constant in the geometric-sum estimate sharp improves
the existing completely additive approximation from `4M` to `2M`.
-/

open _root_.Filter
open scoped _root_.Topology

section

lemma geometric_power_error
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hcop : s.Coprime (n - 1)) :
    |f (n ^ s) - (s : ℝ) * f n| ≤ ((s : ℝ) + 1) * M := by
  have hf' : Erdos491MateScratch.CoprimeAdditive f :=
    fun _ _ _ _ hab ↦ hf hab
  by_cases hn1 : n = 1
  · subst n
    simp only [one_pow, hf.one_eq_zero, mul_zero, sub_self, abs_zero]
    positivity
  have hn2 : 2 ≤ n := by omega
  let G := Erdos491MateScratch.geom n (s - 1)
  have hmul : (n - 1) * G = n ^ s - 1 :=
    Erdos491MateScratch.geom_pred_mul n s hn hs
  have hGcop : (n - 1).Coprime G :=
    Erdos491MateScratch.geom_coprime_pred n s hn hs hcop
  have hadd : f (n ^ s - 1) = f (n - 1) + f G := by
    rw [← hmul]
    exact hf hGcop
  have hgeom := Erdos491MateScratch.geom_estimate hf'
    (fun n _ ↦ hgap n) n (s - 1) hn
  have heq : f (n ^ s) - (s : ℝ) * f n =
      (f (n ^ s) - f (n ^ s - 1)) + (f (n - 1) - f n) +
        (f G - ((s - 1 : ℕ) : ℝ) * f n) := by
    rw [hadd]
    push_cast [Nat.cast_sub hs]
    ring
  rw [heq]
  calc
    |(f (n ^ s) - f (n ^ s - 1)) + (f (n - 1) - f n) +
        (f G - ((s - 1 : ℕ) : ℝ) * f n)|
        ≤ |f (n ^ s) - f (n ^ s - 1)| + |f (n - 1) - f n| +
            |f G - ((s - 1 : ℕ) : ℝ) * f n| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M + M + ((s - 1 : ℕ) : ℝ) * M := by
      have htop : |f (n ^ s) - f (n ^ s - 1)| ≤ M := by
        simpa only [Nat.sub_add_cancel (Nat.pow_pos hn)] using hgap (n ^ s - 1)
      have hbot : |f (n - 1) - f n| ≤ M := by
        rw [abs_sub_comm]
        simpa only [Nat.sub_add_cancel hn] using hgap (n - 1)
      exact add_le_add (add_le_add htop hbot) hgeom
    _ = ((s : ℝ) + 1) * M := by
      rw [Nat.cast_sub hs]
      push_cast
      ring

lemma dyadic_power_error_even
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 1 ≤ n) (heven : Even n) :
    |f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n| ≤
      (((2 ^ k : ℕ) : ℝ) + 1) * M := by
  have hodd : Odd (n - 1) := by
    obtain ⟨r, hr⟩ := heven
    refine ⟨r - 1, ?_⟩
    omega
  exact geometric_power_error hf hM hgap n (2 ^ k) hn
    (Nat.pow_pos (by omega)) ((Nat.coprime_two_left.2 hodd).pow_left k)

lemma dyadic_power_error
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (n k : ℕ) (hn : 1 ≤ n) :
    |f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n| ≤
      2 * (((2 ^ k : ℕ) : ℝ) + 1) * M := by
  by_cases heven : Even n
  · apply (dyadic_power_error_even hf hM hgap n k hn heven).trans
    nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) by positivity]
  have hcop : (2 : ℕ).Coprime n :=
    Nat.coprime_two_left.2 (Nat.not_even_iff_odd.mp heven)
  have h2n := dyadic_power_error_even hf hM hgap (2 * n) k (by omega) (by simp)
  have h2 := dyadic_power_error_even hf hM hgap 2 k (by omega) (by simp)
  have haddBase : f (2 * n) = f 2 + f n := hf hcop
  have haddPow : f ((2 * n) ^ (2 ^ k)) =
      f (2 ^ (2 ^ k)) + f (n ^ (2 ^ k)) := by
    rw [mul_pow]
    exact hf (hcop.pow _ _)
  have heq : f (n ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f n =
      (f ((2 * n) ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f (2 * n)) -
        (f (2 ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f 2) := by
    rw [haddBase, haddPow]
    ring
  rw [heq]
  calc
    _ ≤ |f ((2 * n) ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f (2 * n)| +
        |f (2 ^ (2 ^ k)) - ((2 ^ k : ℕ) : ℝ) * f 2| := abs_sub _ _
    _ ≤ ((((2 ^ k : ℕ) : ℝ) + 1) * M) +
        ((((2 ^ k : ℕ) : ℝ) + 1) * M) := add_le_add h2n h2
    _ = _ := by ring

/-- Complete additivity and any uniform approximation bound improve that
bound to `2M` by amplification along dyadic powers. -/
theorem uniform_approximation_le_two_mul
    {f g : ℕ → ℝ} {M B : ℝ} (hf : CoprimeAdditive f)
    (hg : PosCompletelyAdditive g) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M)
    (hbound : ∀ n : ℕ, 0 < n → |f n - g n| ≤ B)
    (n : ℕ) (hn : 0 < n) : |f n - g n| ≤ 2 * M := by
  have hb (k : ℕ) :
      |f n - g n| ≤ 2 * M + (2 * M + B) / (2 : ℝ) ^ k := by
    have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have herr := dyadic_power_error hf hM hgap n k hn
    have happ := hbound (n ^ (2 ^ k)) (pow_pos hn _)
    rw [hg.pow hn] at happ
    push_cast at herr happ
    have htri : (2 : ℝ) ^ k * |f n - g n| ≤
        |f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * f n| +
          |f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * g n| := by
      calc
        _ = |(f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * g n) -
            (f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * f n)| := by
              rw [show (f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * g n) -
                (f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * f n) =
                (2 : ℝ) ^ k * (f n - g n) by ring,
                abs_mul, abs_of_pos hk]
        _ ≤ _ := (abs_sub _ _).trans_eq (add_comm _ _)
    rw [mul_comm ((2 : ℝ) ^ k)] at htri
    have htri' := (le_div_iff₀ hk).2 htri
    have hsum : |f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * f n| +
        |f (n ^ (2 ^ k)) - (2 : ℝ) ^ k * g n| ≤
        2 * ((2 : ℝ) ^ k + 1) * M + B := add_le_add herr happ
    calc
      |f n - g n| ≤ _ := htri'
      _ ≤ (2 * ((2 : ℝ) ^ k + 1) * M + B) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hsum hk.le
      _ = 2 * M + (2 * M + B) / (2 : ℝ) ^ k := by
        field_simp
        ring
  have ht : Tendsto (fun k : ℕ ↦ 2 * M + (2 * M + B) / (2 : ℝ) ^ k)
      atTop (𝓝 (2 * M)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  exact ge_of_tendsto ht (Filter.Eventually.of_forall hb)

/-- The original, only coprime-additive function admits a completely additive
approximation with a uniform `2M` error on all positive integers. -/
theorem homogenization
    {f : ℕ → ℝ} {M : ℝ} (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M) :
    ∃ g : ℕ → ℝ, PosCompletelyAdditive g ∧
      (∀ n : ℕ, 0 < n → |f n - g n| ≤ 2 * M) ∧
      (∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ 5 * M) := by
  obtain ⟨g, hg, hbound⟩ := mate_decomposition hf hM hgap
  have hsharp := uniform_approximation_le_two_mul hf hg hM hgap hbound
  refine ⟨g, hg, hsharp, fun n hn ↦ ?_⟩
  have htri : |g (n + 1) - g n| ≤
      |f (n + 1) - g (n + 1)| + |f (n + 1) - f n| + |f n - g n| := by
    calc
      _ = |-(f (n + 1) - g (n + 1)) + (f (n + 1) - f n) +
          (f n - g n)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_neg] using
          (abs_add_le (-(f (n + 1) - g (n + 1)) + (f (n + 1) - f n))
            (f n - g n)).trans
            (add_le_add (abs_add_le _ _) le_rfl)
  linarith [hsharp (n + 1) (by omega), hsharp n hn, hgap n]

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/Growth.lean` -/

section
/-! # Logarithmic growth and positivity for completely additive functions -/

section

lemma PosCompletelyAdditive.exists_log_bound
    {g : ℕ → ℝ} (hg : PosCompletelyAdditive g) {K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |g n| ≤ C * Real.log (n : ℝ) := by
  let K₀ := K + |g 1 - g 0|
  have hK₀ : 0 ≤ K₀ := add_nonneg hK (abs_nonneg _)
  have hgap₀ (n : ℕ) : |g (n + 1) - g n| ≤ K₀ := by
    cases n with
    | zero => dsimp [K₀]; linarith
    | succ n => exact (hgap (n + 1) (by omega)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let D := (|g 2| + K₀) / Real.log (2 : ℝ)
  have hD : 0 ≤ D := div_nonneg (add_nonneg (abs_nonneg _) hK₀) hlog2.le
  refine ⟨D + 1, by linarith, fun n hn ↦ ?_⟩
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  calc
    |g n| ≤ (Nat.log 2 n : ℝ) * (|g 2| + K₀) :=
      hg.abs_le_natLog_two_mul hK₀ hgap₀ n hn
    _ ≤ Real.logb 2 (n : ℝ) * (|g 2| + K₀) :=
      mul_le_mul_of_nonneg_right (Real.natLog_le_logb n 2)
        (add_nonneg (abs_nonneg _) hK₀)
    _ = D * Real.log (n : ℝ) := by dsimp [D, Real.logb]; ring
    _ ≤ (D + 1) * Real.log (n : ℝ) := by nlinarith

lemma PosCompletelyAdditive.nonneg_of_prime
    {g : ℕ → ℝ} (hg : PosCompletelyAdditive g)
    (hp : ∀ p : ℕ, p.Prime → 0 ≤ g p) :
    ∀ n : ℕ, 0 < n → 0 ≤ g n := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hprime =>
      intro _
      rw [hg.pow hprime.pos]
      exact mul_nonneg (Nat.cast_nonneg _) (hp p hprime)
  | coprime a b ha hb _ hia hib =>
      intro _
      rw [hg (by omega) (by omega)]
      exact add_nonneg (hia (by omega)) (hib (by omega))

lemma PosCompletelyAdditive.le_of_dvd
    {g : ℕ → ℝ} (hg : PosCompletelyAdditive g)
    (hnonneg : ∀ n : ℕ, 0 < n → 0 ≤ g n)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) : g a ≤ g b := by
  obtain ⟨d, rfl⟩ := hab
  have hd : 0 < d := Nat.pos_of_mul_pos_left hb
  rw [hg ha hd]
  exact le_add_of_nonneg_right (hnonneg d hd)

lemma log_forward_difference_bound (n : ℕ) (hn : 0 < n) :
    |Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)| ≤ Real.log 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    apply sub_nonneg.mpr
    exact Real.log_le_log hnR (by norm_num)
  rw [abs_of_nonneg hpos]
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := Real.log_le_log (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hle
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne'] at h
  linarith

lemma sub_log_forward_difference_bound
    {g : ℕ → ℝ} {K : ℝ}
    (hgap : ∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ K) (c : ℝ)
    (n : ℕ) (hn : 0 < n) :
    |(g (n + 1) - c * Real.log ((n + 1 : ℕ) : ℝ)) -
        (g n - c * Real.log (n : ℝ))| ≤ K + |c| * Real.log 2 := by
  calc
    _ = |(g (n + 1) - g n) -
        c * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| := by congr 1; ring
    _ ≤ |g (n + 1) - g n| +
        |c * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| := abs_sub _ _
    _ ≤ K + |c| * Real.log 2 := by
      rw [abs_mul]
      exact add_le_add (hgap n hn)
        (mul_le_mul_of_nonneg_left (log_forward_difference_bound n hn) (abs_nonneg c))

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/AffineValuations.lean` -/

section
/-! # Finite affine valuation counts -/

open scoped BigOperators

section

noncomputable section

private def affineResidue (a d : ℕ) : ℕ :=
  (-(a : ZMod d)⁻¹ * (a + 1)).val

private lemma affine_dvd_modEq (a d t : ℕ) (hd : d ≠ 0) (h : a.Coprime d) :
    d ∣ a * (t + 1) + 1 ↔ t ≡ affineResidue a d [MOD d] := by
  let _ : NeZero d := ⟨hd⟩
  rw [← Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, affineResidue,
    ZMod.natCast_zmod_val]
  have hunit : (a : ZMod d)⁻¹ * (a : ZMod d) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one a h
  constructor
  · intro ht
    have ht' : (t : ZMod d) + 1 + (a : ZMod d)⁻¹ = 0 := by
      calc
        _ = (a : ZMod d)⁻¹ * ((a : ZMod d) * (t + 1) + 1) := by
          rw [mul_add, ← mul_assoc, hunit, one_mul, mul_one]
        _ = 0 := by rw [ht]; simp
    calc
      (t : ZMod d) = -1 - (a : ZMod d)⁻¹ := by linear_combination ht'
      _ = -((a : ZMod d)⁻¹ * (a : ZMod d)) - (a : ZMod d)⁻¹ := by rw [hunit]
      _ = -(a : ZMod d)⁻¹ * ((a : ZMod d) + 1) := by ring
  · intro ht
    rw [ht]
    simp only [Nat.cast_zero]
    calc
      _ = -((a : ZMod d)⁻¹ * (a : ZMod d)) * ((a : ZMod d) + 1) +
          (a : ZMod d) + 1 := by ring
      _ = (0 : ZMod d) := by rw [hunit]; ring

def affineCount (a d N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun m ↦ d ∣ a * m + 1)).card

private lemma affineCount_eq_count (a d N : ℕ) (hd : d ≠ 0)
    (h : a.Coprime d) :
    affineCount a d N = N.count (fun t ↦ t ≡ affineResidue a d [MOD d]) := by
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun m _hm ↦ m - 1)
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hmI := Finset.mem_Icc.mp hm.1
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [← affine_dvd_modEq a d (m - 1) hd h]
    simpa [Nat.sub_add_cancel hmI.1] using hm.2
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
    omega
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨t + 1, ?_, by omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp ht.1
      omega⟩, ?_⟩
    rw [affine_dvd_modEq a d t hd h]
    exact ht.2

/-- The affine count differs from the ordinary multiples count by at most
one, without an asymptotic limit or a geometric-tail estimate. -/
lemma affineCount_sub_div_bound (a d N : ℕ) (hd : 0 < d)
    (h : a.Coprime d) :
    |(affineCount a d N : ℝ) - ((N / d : ℕ) : ℝ)| ≤ 1 := by
  rw [affineCount_eq_count a d N hd.ne' h, Nat.count_modEq_card N hd]
  split_ifs <;> push_cast <;> norm_num

lemma affineCount_le_one (a d N : ℕ) (hd : 0 < d)
    (h : a.Coprime d) (hNd : N < d) : affineCount a d N ≤ 1 := by
  rw [affineCount_eq_count a d N hd.ne' h, Nat.count_modEq_card N hd,
    Nat.div_eq_of_lt hNd]
  split_ifs <;> omega

lemma coprime_affine (a m : ℕ) : a.Coprime (a * m + 1) := by
  rw [mul_comm a m, add_comm]
  simp

lemma affineCount_eq_zero (a d N : ℕ) (h : ¬ a.Coprime d) :
    affineCount a d N = 0 := by
  rw [affineCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hdvd
  exact h ((coprime_affine a m).coprime_dvd_right hdvd)

lemma factorization_sum_layers {p n Y : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hnY : n ≤ Y) :
    (n.factorization p : ℝ) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p Y), if p ^ j ∣ n then (1 : ℝ) else 0 := by
  have hf : n.factorization p ≤ Nat.log p Y := by
    apply Nat.le_log_of_pow_le hp.one_lt
    exact (Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans hnY
  have heq : (Finset.Icc 1 (Nat.log p Y)).filter (fun j ↦ p ^ j ∣ n) =
      Finset.Icc 1 (n.factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [← Finset.sum_filter, heq]
  simp

lemma sum_affine_factorization {a p N Y : ℕ} (hp : p.Prime)
    (hY : a * N + 1 ≤ Y) :
    (∑ m ∈ Finset.Icc 1 N, ((a * m + 1).factorization p : ℝ)) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p Y), (affineCount a (p ^ j) N : ℝ) := by
  calc
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (Nat.log p Y),
        if p ^ j ∣ a * m + 1 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      apply factorization_sum_layers hp (by omega)
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hm).2) 1).trans hY
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, affineCount]

lemma sum_factorization {p N Y : ℕ} (hp : p.Prime) (hY : N ≤ Y) :
    (∑ m ∈ Finset.Icc 1 N, (m.factorization p : ℝ)) =
      ∑ j ∈ Finset.Icc 1 (Nat.log p Y), ((N / p ^ j : ℕ) : ℝ) := by
  calc
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (Nat.log p Y),
        if p ^ j ∣ m then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      exact factorization_sum_layers hp (Finset.mem_Icc.mp hm).1
        ((Finset.mem_Icc.mp hm).2.trans hY)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have heq : (Finset.Icc 1 N).filter (fun m ↦ p ^ j ∣ m) =
          (Finset.range (N + 1)).filter (fun m ↦ p ^ j ∣ m ∧ m ≠ 0) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        omega
      rw [← Finset.sum_filter, Finset.sum_const, heq]
      simp only [nsmul_eq_mul, mul_one]
      congr 1
      simpa [and_comm] using Nat.card_multiples' N (p ^ j)

lemma sum_affine_factorization_sub_bound {a p N Y : ℕ} (hp : p.Prime)
    (hcop : a.Coprime p) (haY : a * N + 1 ≤ Y) (hNY : N ≤ Y) :
    |∑ m ∈ Finset.Icc 1 N,
        (((a * m + 1).factorization p : ℝ) - (m.factorization p : ℝ))| ≤
      (Nat.log p Y : ℝ) := by
  rw [Finset.sum_sub_distrib, sum_affine_factorization hp haY,
    sum_factorization hp hNY, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p Y),
        |(affineCount a (p ^ j) N : ℝ) - ((N / p ^ j : ℕ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 (Nat.log p Y), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact affineCount_sub_div_bound a (p ^ j) N (pow_pos hp.pos _) (hcop.pow_right _)
    _ = _ := by simp

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/SmallPrimes.lean` -/

section
/-! # Uniform control of the small-prime part of an affine average -/

open _root_.Filter
open scoped BigOperators _root_.Topology

section

noncomputable def primePart (u : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, u p * (n.factorization p : ℝ)

lemma PosCompletelyAdditive.map_prod {ι : Type*} {u : ℕ → ℝ}
    (hu : PosCompletelyAdditive u) (S : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < a i) :
    u (∏ i ∈ S, a i) = ∑ i ∈ S, u (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hu.one_eq_zero]
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        hu (hpos i (Finset.mem_insert_self _ _))
          (Finset.prod_pos (fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj))]

lemma PosCompletelyAdditive.eq_primePart {u : ℕ → ℝ}
    (hu : PosCompletelyAdditive u) {n Y : ℕ} (hn : 0 < n) (hnY : n ≤ Y) :
    u n = primePart u (Nat.primesLE Y) n := by
  classical
  have hfac : u n = ∑ p ∈ n.factorization.support, u p * (n.factorization p : ℝ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Finsupp.prod, hu.map_prod]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [hu.pow (Nat.prime_of_mem_primeFactors hp).pos, mul_comm]
    · intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  rw [hfac, primePart]
  apply Finset.sum_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hnY, Nat.prime_of_mem_primeFactors hp⟩
  · intro p _ hp
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

lemma primePart_union (u : ℕ → ℝ) (S U : Finset ℕ) (hdis : Disjoint S U) (n : ℕ) :
    primePart u (S ∪ U) n = primePart u S n + primePart u U n := by
  classical
  exact Finset.sum_union hdis

lemma primePart_sum_difference (u : ℕ → ℝ) (S : Finset ℕ) (a N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (primePart u S (a * m + 1) - primePart u S m)) =
      ∑ p ∈ S, u p * (∑ m ∈ Finset.Icc 1 N,
        (((a * m + 1).factorization p : ℝ) - (m.factorization p : ℝ))) := by
  simp only [primePart, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

lemma prime_factorization_affine_pow_zero {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (m : ℕ) : (p ^ r * m + 1).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  apply hp.coprime_iff_not_dvd.mp
  exact (coprime_affine (p ^ r) m).of_dvd_left (dvd_pow_self p hr.ne')

lemma log_mul_natLog_le (p Y : ℕ) (hp : 1 < p) :
    Real.log (p : ℝ) * (Nat.log p Y : ℝ) ≤ Real.log (Y : ℝ) := by
  have hpR : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have h := Real.natLog_le_logb Y p
  rw [Real.logb, le_div_iff₀ hpR] at h
  simpa only [mul_comm] using h

/-- The error is independent of the exponent `r`. The prime dividing the
affine multiplier contributes with the favorable sign. -/
theorem small_prime_affine_error_le (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ p : ℕ, p.Prime → |u p| ≤ C * Real.log (p : ℝ))
    {p r N Y : ℕ} (hp : p.Prime) (hr : 0 < r) (hup : 0 ≤ u p)
    (haY : p ^ r * N + 1 ≤ Y) (hNY : N ≤ Y) :
    (∑ m ∈ Finset.Icc 1 N,
      (primePart u (Nat.primesLE N) (p ^ r * m + 1) -
        primePart u (Nat.primesLE N) m)) ≤
      C * Real.log (Y : ℝ) * (Nat.primesLE N).card := by
  classical
  have hYpos : 0 < Y := by omega
  have hlogY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hYpos)
  rw [primePart_sum_difference]
  calc
    _ ≤ ∑ _q ∈ Nat.primesLE N, C * Real.log (Y : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hprime := Nat.prime_of_mem_primesLE hq
      by_cases heq : q = p
      · subst q
        have hsum : (∑ m ∈ Finset.Icc 1 N,
            (((p ^ r * m + 1).factorization p : ℝ) - (m.factorization p : ℝ))) ≤ 0 := by
          apply Finset.sum_nonpos
          intro m _
          rw [prime_factorization_affine_pow_zero hp hr m, Nat.cast_zero, zero_sub]
          exact neg_nonpos.mpr (Nat.cast_nonneg _)
        exact (mul_nonpos_of_nonneg_of_nonpos hup hsum).trans (mul_nonneg hC hlogY)
      · have hcop : (p ^ r).Coprime q :=
          ((Nat.coprime_primes hp hprime).mpr (Ne.symm heq)).pow_left _
        have herr := sum_affine_factorization_sub_bound hprime hcop haY hNY
        calc
          _ ≤ |u q| * |∑ m ∈ Finset.Icc 1 N,
              (((p ^ r * m + 1).factorization q : ℝ) - (m.factorization q : ℝ))| := by
            simpa only [abs_mul] using le_abs_self
              (u q * (∑ m ∈ Finset.Icc 1 N,
                (((p ^ r * m + 1).factorization q : ℝ) - (m.factorization q : ℝ))))
          _ ≤ (C * Real.log (q : ℝ)) * (Nat.log q Y : ℝ) :=
            mul_le_mul (hgrowth q hprime) herr (abs_nonneg _)
              (mul_nonneg hC (Real.log_nonneg (by exact_mod_cast hprime.one_le)))
          _ = C * (Real.log (q : ℝ) * (Nat.log q Y : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (log_mul_natLog_le q Y hprime.one_lt) hC
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma eventually_prime_count_log_bound :
    ∀ᶠ N : ℕ in atTop,
      ((Nat.primesLE N).card : ℝ) * Real.log (N : ℝ) ≤
        (Real.log 4 + 1) * N := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  rw [Nat.floor_natCast] at hN
  rw [Nat.primesLE_card_eq_primeCounting]
  exact (le_div_iff₀ hlog).mp hN

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/LargePrimes.lean` -/

section
/-! # Large primes in a short affine progression -/

open scoped BigOperators

section

lemma PosCompletelyAdditive.sub_primePart {u : ℕ → ℝ}
    (hu : PosCompletelyAdditive u) {n N Y : ℕ} (hn : 0 < n)
    (hnY : n ≤ Y) (hNY : N ≤ Y) :
    u n - primePart u (Nat.primesLE N) n =
      primePart u (Nat.primesLE Y \ Nat.primesLE N) n := by
  classical
  rw [hu.eq_primePart hn hnY]
  unfold primePart
  have h := Finset.sum_sdiff (f := fun p ↦ u p * (n.factorization p : ℝ))
    (Nat.primesLE_mono hNY)
  linarith

lemma factorization_zero_one {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hlt : n < p ^ 2) : n.factorization p = if p ∣ n then 1 else 0 := by
  have hfac : n.factorization p < 2 := by
    by_contra h
    have hd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    have := (hp.dvd_iff_one_le_factorization hn.ne').mp hd
    omega
  · rw [if_neg hd]
    exact Nat.factorization_eq_zero_of_not_dvd hd

lemma sum_large_prime_factorization_le_one {a N Y q : ℕ}
    (ha : 0 < a) (haN : a < N) (hNY : a * N + 1 ≤ Y)
    (hY : Y < N ^ 2) (hq : q.Prime) (hNq : N < q) :
    (∑ m ∈ Finset.Icc 1 N, ((a * m + 1).factorization q : ℝ)) ≤ 1 := by
  have hcount : (∑ m ∈ Finset.Icc 1 N, ((a * m + 1).factorization q : ℝ)) =
      (affineCount a q N : ℝ) := by
    calc
      _ = ∑ m ∈ Finset.Icc 1 N, if q ∣ a * m + 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        have hlt : a * m + 1 < q ^ 2 := by
          have hmN := (Finset.mem_Icc.mp hm).2
          have hle := Nat.mul_le_mul_left a hmN
          have hsq : N ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hNq.le 2
          omega
        rw [factorization_zero_one hq (by omega) hlt]
        split_ifs <;> norm_num
      _ = _ := by simp only [← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, affineCount]
  rw [hcount]
  exact_mod_cast affineCount_le_one a q N hq.pos
    (Nat.coprime_of_lt_prime ha.ne' (haN.trans hNq) hq).symm hNq

theorem large_prime_affine_sum_le (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ p : ℕ, p.Prime → |u p| ≤ C * Real.log (p : ℝ))
    {a N Y : ℕ} (ha : 0 < a) (haN : a < N) (haY : a * N + 1 ≤ Y)
    (hY : Y < N ^ 2) :
    (∑ m ∈ Finset.Icc 1 N,
      primePart u (Nat.primesLE Y \ Nat.primesLE N) (a * m + 1)) ≤
      ((Nat.primesLE Y \ Nat.primesLE N).filter (fun q ↦ 0 < u q)).card *
        (C * Real.log (Y : ℝ)) := by
  classical
  have heq : (∑ m ∈ Finset.Icc 1 N,
      primePart u (Nat.primesLE Y \ Nat.primesLE N) (a * m + 1)) =
      ∑ q ∈ Nat.primesLE Y \ Nat.primesLE N,
        u q * ∑ m ∈ Finset.Icc 1 N, ((a * m + 1).factorization q : ℝ) := by
    unfold primePart
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [heq]
  calc
    _ ≤ ∑ q ∈ Nat.primesLE Y \ Nat.primesLE N,
        if 0 < u q then C * Real.log (Y : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqY, hqN⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqle, hprime⟩ := Nat.mem_primesLE.mp hqY
      have hNq : N < q := by
        by_contra h
        exact hqN (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
      have hsum := sum_large_prime_factorization_le_one ha haN haY hY hprime hNq
      have hnonneg : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N,
          ((a * m + 1).factorization q : ℝ) :=
        Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
      split_ifs with huq
      · calc
          _ ≤ u q * 1 := mul_le_mul_of_nonneg_left hsum huq.le
          _ = u q := mul_one _
          _ ≤ C * Real.log (q : ℝ) := (le_abs_self _).trans (hgrowth q hprime)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hqle)) hC
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt huq) hnonneg
    _ = _ := by rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul]

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/PrimeDensity.lean` -/

section
/-! # A positive prime coefficient forces positive prime density -/

open _root_.Filter
open scoped BigOperators

section

noncomputable def positivePrimesBetween (u : ℕ → ℝ) (N Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y \ Nat.primesLE N).filter (fun q ↦ 0 < u q)

lemma mem_positivePrimesBetween (u : ℕ → ℝ) (N Y p : ℕ) :
    p ∈ positivePrimesBetween u N Y ↔ p.Prime ∧ N < p ∧ p ≤ Y ∧ 0 < u p := by
  classical
  simp only [positivePrimesBetween, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
  grind

lemma positivePrimesBetween_mono (u : ℕ → ℝ) (N : ℕ) {Y Z : ℕ} (hYZ : Y ≤ Z) :
    positivePrimesBetween u N Y ⊆ positivePrimesBetween u N Z := by
  classical
  exact Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff (Nat.primesLE_mono hYZ) le_rfl)

lemma affine_total_lower {u : ℕ → ℝ} (hu : PosCompletelyAdditive u) {K : ℝ}
    (hgap : ∀ n : ℕ, 0 < n → |u (n + 1) - u n| ≤ K)
    (a N : ℕ) (ha : 0 < a) :
    (N : ℝ) * (u a - K) ≤ ∑ m ∈ Finset.Icc 1 N, (u (a * m + 1) - u m) := by
  calc
    _ = ∑ _m ∈ Finset.Icc 1 N, (u a - K) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      have h := (abs_le.mp (hgap (a * m) (Nat.mul_pos ha hmpos))).1
      rw [hu ha hmpos] at h
      linarith

lemma affine_large_sum_identity {u : ℕ → ℝ} (hu : PosCompletelyAdditive u)
    {a N Y : ℕ} (haY : a * N + 1 ≤ Y) (hNY : N ≤ Y) :
    (∑ m ∈ Finset.Icc 1 N, primePart u (Nat.primesLE Y \ Nat.primesLE N) (a * m + 1)) =
      (∑ m ∈ Finset.Icc 1 N, (u (a * m + 1) - u m)) -
        ∑ m ∈ Finset.Icc 1 N,
          (primePart u (Nat.primesLE N) (a * m + 1) - primePart u (Nat.primesLE N) m) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmI := Finset.mem_Icc.mp hm
  have hamY : a * m + 1 ≤ Y :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left a hmI.2) 1).trans haY
  rw [← hu.sub_primePart (by omega : 0 < a * m + 1) hamY hNY,
    hu.eq_primePart hmI.1 hmI.2]
  ring

lemma affine_range_bounds {a N : ℕ} (ha : 1 ≤ a) (hN : a + 2 ≤ N) :
    N ≤ a * N + 1 ∧ a * N + 1 < N ^ 2 ∧ a * N + 1 ≤ (a + 1) * N := by
  have hNpos : 0 < N := by omega
  have hmul := Nat.mul_le_mul_right N ha
  constructor
  · simpa using hmul.trans (Nat.le_succ (a * N))
  constructor <;> nlinarith

lemma log_affine_le_two_log {a N : ℕ} (ha : 1 ≤ a) (hN : a + 2 ≤ N) :
    Real.log ((a * N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h := (affine_range_bounds ha hN).2.1.le
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((a * N + 1 : ℕ) : ℝ))
    (show ((a * N + 1 : ℕ) : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) by exact_mod_cast h)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hl

/-- All constants are chosen before `N` tends to infinity. In particular,
the valuation error used to choose `r` is independent of `r`. -/
theorem positive_prime_density {u : ℕ → ℝ} (hu : PosCompletelyAdditive u)
    {K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ n : ℕ, 0 < n → |u (n + 1) - u n| ≤ K)
    {p : ℕ} (hp : p.Prime) (hup : 0 < u p) :
    ∃ L : ℕ, 1 < L ∧ ∃ d : ℝ, 0 < d ∧
      ∀ᶠ N : ℕ in atTop,
        d * N ≤ ((positivePrimesBetween u N (L * N)).card : ℝ) * Real.log (N : ℝ) := by
  classical
  obtain ⟨C, hC, hgrowth⟩ := hu.exists_log_bound hK hgap
  let D : ℝ := 2 * C * (Real.log 4 + 1)
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  obtain ⟨r : ℕ, hr⟩ := exists_nat_gt ((K + D + 1) / u p)
  have hrval : K + D + 1 < ((r + 1 : ℕ) : ℝ) * u p := by
    have h := (div_lt_iff₀ hup).mp hr
    push_cast
    nlinarith
  let a := p ^ (r + 1)
  have ha : 1 ≤ a := Nat.one_le_pow _ _ hp.one_le
  have huaval : K + D + 1 < u a := by
    dsimp [a]
    rwa [hu.pow hp.pos]
  refine ⟨a + 1, by omega, 1 / (2 * C), by positivity, ?_⟩
  filter_upwards [eventually_prime_count_log_bound, eventually_ge_atTop (a + 2)] with N hpi hN
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
  obtain ⟨hNY, hYsq, hYL⟩ := affine_range_bounds ha hN
  have hlogY := log_affine_le_two_log ha hN
  let small := ∑ m ∈ Finset.Icc 1 N,
    (primePart u (Nat.primesLE N) (a * m + 1) - primePart u (Nat.primesLE N) m)
  let large := ∑ m ∈ Finset.Icc 1 N,
    primePart u (Nat.primesLE (a * N + 1) \ Nat.primesLE N) (a * m + 1)
  have hsmall : small ≤ D * N := by
    have hsmall₀ := small_prime_affine_error_le u hC.le
      (fun q hq ↦ hgrowth q hq.pos) hp (by omega : 0 < r + 1) hup.le
      (le_refl (a * N + 1)) hNY
    calc
      small ≤ C * Real.log ((a * N + 1 : ℕ) : ℝ) * (Nat.primesLE N).card := hsmall₀
      _ ≤ C * (2 * Real.log (N : ℝ)) * (Nat.primesLE N).card := by
        gcongr
      _ = 2 * C * (((Nat.primesLE N).card : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 2 * C * ((Real.log 4 + 1) * N) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = D * N := by dsimp [D]; ring
  have hlargeLower : (N : ℝ) ≤ large := by
    have hfull := affine_total_lower hu hgap a N ha
    have heq := affine_large_sum_identity hu (le_refl (a * N + 1)) hNY
    change large = _ - small at heq
    nlinarith
  have hlargeUpper : large ≤
      ((positivePrimesBetween u N ((a + 1) * N)).card : ℝ) * (2 * C * Real.log (N : ℝ)) := by
    have hlarge₀ := large_prime_affine_sum_le u hC.le
      (fun q hq ↦ hgrowth q hq.pos) ha (by omega : a < N) (le_refl (a * N + 1)) hYsq
    have hcard : ((positivePrimesBetween u N (a * N + 1)).card : ℝ) ≤
        ((positivePrimesBetween u N ((a + 1) * N)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (positivePrimesBetween_mono u N hYL)
    calc
      large ≤ ((positivePrimesBetween u N (a * N + 1)).card : ℝ) *
          (C * Real.log ((a * N + 1 : ℕ) : ℝ)) := hlarge₀
      _ ≤ ((positivePrimesBetween u N ((a + 1) * N)).card : ℝ) *
          (C * (2 * Real.log (N : ℝ))) := by
        apply mul_le_mul hcard (mul_le_mul_of_nonneg_left hlogY hC.le)
        · exact mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a * N + 1 by omega)))
        · exact Nat.cast_nonneg _
      _ = _ := by ring
  calc
    (1 / (2 * C)) * N = (N : ℝ) / (2 * C) := by ring
    _ ≤ ((positivePrimesBetween u N ((a + 1) * N)).card : ℝ) * Real.log (N : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
      nlinarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/PeriodicSieve.lean` -/

section
/-!
# Finite periodic second moments

Only complete-period cancellation, the Chinese remainder theorem, and
bounding the final incomplete period are used here.
-/

open scoped BigOperators

section

lemma sum_range_periodic_mul (f : ℕ → ℝ) (q k : ℕ)
    (hf : Function.Periodic f q) :
    (∑ n ∈ Finset.range (k * q), f n) = (k : ℝ) * ∑ n ∈ Finset.range q, f n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have heq : (∑ n ∈ Finset.range q, f (k * q + n)) =
          ∑ n ∈ Finset.range q, f n := by
        apply Finset.sum_congr rfl
        intro n _
        simpa only [Nat.cast_id, add_comm] using hf.nat_mul k n
      rw [heq]
      push_cast
      ring

lemma sum_range_periodic (f : ℕ → ℝ) (q T : ℕ)
    (hf : Function.Periodic f q) :
    (∑ n ∈ Finset.range T, f n) =
      ((T / q : ℕ) : ℝ) * (∑ n ∈ Finset.range q, f n) +
        ∑ n ∈ Finset.range (T % q), f n := by
  conv_lhs => rw [← Nat.div_add_mod T q, Nat.mul_comm q]
  rw [Finset.sum_range_add, sum_range_periodic_mul f q (T / q) hf]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simpa only [Nat.cast_id, add_comm] using hf.nat_mul (T / q) n

lemma abs_sum_range_periodic_zero (f : ℕ → ℝ) (q T : ℕ) (hq : 0 < q)
    (hf : Function.Periodic f q) (hzero : ∑ n ∈ Finset.range q, f n = 0)
    (hbound : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ Finset.range T, f n| ≤ q := by
  rw [sum_range_periodic f q T hf, hzero, mul_zero, zero_add]
  calc
    _ ≤ ∑ n ∈ Finset.range (T % q), |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (T % q), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ hbound n
    _ = (T % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt T hq).le

lemma sum_range_periodic_le (f : ℕ → ℝ) (q T : ℕ) (hq : 0 < q)
    (hf : Function.Periodic f q) {D : ℝ} (hD : 0 ≤ D)
    (hmean : ∑ n ∈ Finset.range q, f n ≤ D)
    (hbound : ∀ n, f n ≤ 1) :
    (∑ n ∈ Finset.range T, f n) ≤ (T : ℝ) / q * D + q := by
  rw [sum_range_periodic f q T hf]
  have hrem : (∑ n ∈ Finset.range (T % q), f n) ≤ q := by
    calc
      _ ≤ ∑ _n ∈ Finset.range (T % q), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ hbound n
      _ = (T % q : ℕ) := by simp
      _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt T hq).le
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right Nat.cast_div_le hD)) hrem

lemma sum_range_zmod {q : ℕ} [NeZero q] (F : ZMod q → ℝ) :
    (∑ n ∈ Finset.range q, F n) = ∑ z : ZMod q, F z := by
  classical
  apply Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ZMod q))
  · simp
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using h
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · simp

noncomputable def centeredResidue {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (z : ZMod q) : ℝ :=
  (if z ∈ A then 1 else 0) - (A.card : ℝ) / q

lemma centeredResidue_mean_zero {q : ℕ} [NeZero q] (A : Finset (ZMod q)) :
    ∑ z : ZMod q, centeredResidue A z = 0 := by
  classical
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [centeredResidue, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma abs_centeredResidue_le_one {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (z : ZMod q) : |centeredResidue A z| ≤ 1 := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hcard : (A.card : ℝ) ≤ q := by
    exact_mod_cast (show A.card ≤ q by simpa using A.card_le_univ)
  have hnonneg : 0 ≤ (A.card : ℝ) / q := by positivity
  have hle : (A.card : ℝ) / q ≤ 1 := (div_le_one hq).mpr hcard
  unfold centeredResidue
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma centeredResidue_square_sum {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) :
    (∑ z : ZMod q, centeredResidue A z ^ 2) ≤ A.card := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have heq (z : ZMod q) : centeredResidue A z ^ 2 =
      (if z ∈ A then (1 : ℝ) else 0) * (1 - 2 * (A.card : ℝ) / q) +
        ((A.card : ℝ) / q) ^ 2 := by
    unfold centeredResidue
    split_ifs <;> ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hnonneg : 0 ≤ (A.card : ℝ) ^ 2 / q := div_nonneg (sq_nonneg _) hq.le
  calc
    _ = (A.card : ℝ) - (A.card : ℝ) ^ 2 / q := by field_simp; ring
    _ ≤ _ := sub_le_self _ hnonneg

lemma periodic_natCast {q : ℕ} (F : ZMod q → ℝ) :
    Function.Periodic (fun n : ℕ ↦ F n) q := by
  intro n
  simp

lemma sum_range_mul_of_coprime {q r : ℕ} [NeZero q] [NeZero r]
    (hcop : q.Coprime r) (F : ZMod q → ℝ) (G : ZMod r → ℝ) :
    (∑ n ∈ Finset.range (q * r), F n * G n) =
      (∑ x : ZMod q, F x) * ∑ y : ZMod r, G y := by
  classical
  let e := ZMod.chineseRemainder hcop
  have he (n : ℕ) : e (n : ZMod (q * r)) = ((n : ZMod q), (n : ZMod r)) := by
    rw [map_natCast]
    rfl
  calc
    _ = ∑ n ∈ Finset.range (q * r), F (e (n : ZMod (q * r))).1 *
        G (e (n : ZMod (q * r))).2 := by simp only [he]
    _ = ∑ z : ZMod (q * r), F (e z).1 * G (e z).2 :=
      sum_range_zmod (fun z : ZMod (q * r) ↦ F (e z).1 * G (e z).2)
    _ = ∑ z : ZMod q × ZMod r, F z.1 * G z.2 :=
      e.toEquiv.sum_comp (fun z : ZMod q × ZMod r ↦ F z.1 * G z.2)
    _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

lemma centeredResidue_covariance {q r : ℕ} [NeZero q] [NeZero r]
    (hcop : q.Coprime r) (A : Finset (ZMod q)) (B : Finset (ZMod r)) (T : ℕ) :
    |∑ n ∈ Finset.range T, centeredResidue A n * centeredResidue B n| ≤
      (q : ℝ) * r := by
  have hper : Function.Periodic
      (fun n : ℕ ↦ centeredResidue A n * centeredResidue B n) (q * r) := by
    intro n
    simp [Nat.cast_add, Nat.cast_mul]
  have hzero : (∑ n ∈ Finset.range (q * r),
      centeredResidue A n * centeredResidue B n) = 0 := by
    rw [sum_range_mul_of_coprime hcop, centeredResidue_mean_zero, zero_mul]
  have hbound (n : ℕ) : |centeredResidue A n * centeredResidue B n| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_centeredResidue_le_one A n)
      (abs_centeredResidue_le_one B n) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [Nat.cast_mul] using abs_sum_range_periodic_zero _ (q * r) T
    (Nat.mul_pos (NeZero.pos q) (NeZero.pos r)) hper hzero hbound

lemma centeredResidue_diagonal {q : ℕ} [NeZero q]
    (A : Finset (ZMod q)) (T : ℕ) :
    (∑ n ∈ Finset.range T, centeredResidue A n ^ 2) ≤
      (T : ℝ) / q * A.card + q := by
  apply sum_range_periodic_le _ q T (NeZero.pos q)
    (periodic_natCast (fun z ↦ centeredResidue A z ^ 2)) (Nat.cast_nonneg _)
  · rw [sum_range_zmod (fun z ↦ centeredResidue A z ^ 2)]
    exact centeredResidue_square_sum A
  · intro n
    have h := (abs_le.mp (abs_centeredResidue_le_one A n))
    nlinarith [sq_nonneg (centeredResidue A n - 1),
      mul_nonneg (by linarith : 0 ≤ 1 - centeredResidue A n)
        (by linarith : 0 ≤ 1 + centeredResidue A n)]

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/ResidueSieve.lean` -/

section
/-! # A finite bound for integers avoiding prescribed residue classes -/

open scoped BigOperators

section

lemma finite_gram_upper {ι κ : Type*}
    (S : Finset ι) (J : Finset κ) (phi : κ → ι → ℝ) (diag weight : κ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ weight i)
    (hdiag : ∀ i ∈ J, (∑ n ∈ S, phi i n ^ 2) ≤ diag i)
    (hoff : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      |∑ n ∈ S, phi i n * phi j n| ≤ weight i * weight j) :
    (∑ n ∈ S, (∑ i ∈ J, phi i n) ^ 2) ≤
      (∑ i ∈ J, diag i) + (∑ i ∈ J, weight i) ^ 2 := by
  classical
  have hterm : ∀ i ∈ J, ∀ j ∈ J,
      (∑ n ∈ S, phi i n * phi j n) ≤
        (if i = j then diag i else 0) + weight i * weight j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simpa only [pow_two] using (hdiag i hi).trans
        (le_add_of_nonneg_right (mul_nonneg (hw i hi) (hw i hi)))
    · rw [if_neg hij, zero_add]
      exact (le_abs_self _).trans (hoff i hi j hj hij)
  have hexp : (∑ n ∈ S, (∑ i ∈ J, phi i n) ^ 2) =
      ∑ i ∈ J, ∑ j ∈ J, ∑ n ∈ S, phi i n * phi j n := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [hexp]
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J,
        ((if i = j then diag i else 0) + weight i * weight j) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = (∑ i ∈ J, diag i) + (∑ i ∈ J, weight i) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      · rw [sq]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]

theorem residue_second_moment {ι : Type*}
    (Q : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (A : ∀ i, Finset (ZMod (q i))) (T : ℕ)
    (hcop : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (q i).Coprime (q j)) :
    (∑ n ∈ Finset.range T, (∑ i ∈ Q, centeredResidue (A i) n) ^ 2) ≤
      (T : ℝ) * (∑ i ∈ Q, ((A i).card : ℝ) / q i) +
        (∑ i ∈ Q, (q i : ℝ)) + (∑ i ∈ Q, (q i : ℝ)) ^ 2 := by
  classical
  have h := finite_gram_upper (Finset.range T) Q
    (fun i n ↦ centeredResidue (A i) n)
    (fun i ↦ (T : ℝ) / q i * (A i).card + q i) (fun i ↦ (q i : ℝ))
    (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ centeredResidue_diagonal (A i) T)
    (fun i hi j hj hij ↦ centeredResidue_covariance (hcop i hi j hj hij) (A i) (A j) T)
  convert h using 1
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every member of `P` misses every prescribed residue set. Its contribution
to the second moment is therefore the square of the total excluded density. -/
theorem residue_avoidance_bound {ι : Type*}
    (Q : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (A : ∀ i, Finset (ZMod (q i))) (T : ℕ) (P : Finset ℕ)
    (hP : P ⊆ Finset.range T)
    (hcop : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (q i).Coprime (q j))
    (havoid : ∀ n ∈ P, ∀ i ∈ Q, (n : ZMod (q i)) ∉ A i) :
    (P.card : ℝ) * (∑ i ∈ Q, ((A i).card : ℝ) / q i) ^ 2 ≤
      (T : ℝ) * (∑ i ∈ Q, ((A i).card : ℝ) / q i) +
        (∑ i ∈ Q, (q i : ℝ)) + (∑ i ∈ Q, (q i : ℝ)) ^ 2 := by
  classical
  have hval (n : ℕ) (hn : n ∈ P) :
      (∑ i ∈ Q, centeredResidue (A i) n) =
        -(∑ i ∈ Q, ((A i).card : ℝ) / q i) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [centeredResidue, if_neg (havoid n hn i hi), zero_sub]
  calc
    _ = ∑ n ∈ P, (∑ i ∈ Q, centeredResidue (A i) n) ^ 2 := by
      symm
      calc
        _ = ∑ _n ∈ P, (∑ i ∈ Q, ((A i).card : ℝ) / q i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hval n hn, neg_sq]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range T, (∑ i ∈ Q, centeredResidue (A i) n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := residue_second_moment Q q A T hcop

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/AffineSieve.lean` -/

section
/-! # Residues excluded by small affine cofactors -/

open scoped BigOperators

section

noncomputable def inverseResidues (q H : ℕ) : Finset (ZMod q) :=
  (Finset.Icc 1 H).image (fun u : ℕ ↦ -(u : ZMod q)⁻¹)

lemma inverseResidues_card {q H : ℕ} (hq : q.Prime) (hH : H < q) :
    (inverseResidues q H).card = H := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  rw [inverseResidues, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb heq
    have hab : (a : ZMod q) = b := inv_injective (neg_injective heq)
    have hv := congrArg ZMod.val hab
    have ha' : a < q := (Finset.mem_Icc.mp ha).2.trans_lt hH
    have hb' : b < q := (Finset.mem_Icc.mp hb).2.trans_lt hH
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hv

lemma mem_inverseResidues_iff {q H n : ℕ} (hq : q.Prime) (hH : H < q) :
    (n : ZMod q) ∈ inverseResidues q H ↔
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ H ∧ q ∣ n * u + 1 := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  have hiff (u : ℕ) (hu1 : 1 ≤ u) (huH : u ≤ H) :
      -(u : ZMod q)⁻¹ = (n : ZMod q) ↔ q ∣ n * u + 1 := by
    have huq : u < q := huH.trans_lt hH
    have hu0 : (u : ZMod q) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt huq, ZMod.val_zero] at hv
      omega
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro hn
      rw [← hn]
      field_simp
      ring
    · intro hn
      apply (mul_right_cancel₀ hu0)
      field_simp
      linear_combination -hn
  simp only [inverseResidues, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu1, huH⟩, heq⟩
    exact ⟨u, hu1, huH, (hiff u hu1 huH).mp heq⟩
  · rintro ⟨u, hu1, huH, hdvd⟩
    exact ⟨u, ⟨hu1, huH⟩, (hiff u hu1 huH).mpr hdvd⟩

theorem affine_avoidance_second_moment (Q P : Finset ℕ) (H T : ℕ)
    (hprime : ∀ q ∈ Q, q.Prime) (hH : ∀ q ∈ Q, H < q)
    (hP : P ⊆ Finset.range T)
    (havoid : ∀ n ∈ P, ∀ q ∈ Q, ∀ u : ℕ, 1 ≤ u → u ≤ H → ¬ q ∣ n * u + 1) :
    (P.card : ℝ) * (∑ q ∈ Q, (H : ℝ) / q) ^ 2 ≤
      (T : ℝ) * (∑ q ∈ Q, (H : ℝ) / q) +
        (∑ q ∈ Q, (q : ℝ)) + (∑ q ∈ Q, (q : ℝ)) ^ 2 := by
  classical
  let q : {q // q ∈ Q} → ℕ := Subtype.val
  let _ : ∀ i : {q // q ∈ Q}, NeZero (q i) :=
    fun i ↦ ⟨(hprime i i.property).ne_zero⟩
  let A (i : {q // q ∈ Q}) := inverseResidues (q i) H
  have hcard (i : {q // q ∈ Q}) : (A i).card = H :=
    inverseResidues_card (hprime i i.property) (hH i i.property)
  have hcop : ∀ i ∈ Q.attach, ∀ j ∈ Q.attach, i ≠ j → (q i).Coprime (q j) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hprime i i.property) (hprime j j.property)).mpr
      (fun heq ↦ hij (Subtype.ext heq))
  have ha : ∀ n ∈ P, ∀ i ∈ Q.attach, (n : ZMod (q i)) ∉ A i := by
    intro n hn i _ hi
    obtain ⟨u, hu1, huH, hdvd⟩ :=
      (mem_inverseResidues_iff (hprime i i.property) (hH i i.property)).mp hi
    exact havoid n hn i i.property u hu1 huH hdvd
  have h := residue_avoidance_bound Q.attach q A T P hP hcop ha
  have hsum : (∑ i ∈ Q.attach, (H : ℝ) / (i.val : ℝ)) =
      ∑ q ∈ Q, (H : ℝ) / q := Finset.sum_attach Q (fun q : ℕ ↦ (H : ℝ) / q)
  simpa only [hcard, q, hsum, Finset.sum_attach] using h

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/SieveBounds.lean` -/

section
/-! # Numerical consequences of the finite affine sieve -/

open scoped BigOperators

section

lemma affine_density_positive (Q : Finset ℕ) {H : ℕ}
    (hQ : Q.Nonempty) (hprime : ∀ q ∈ Q, q.Prime) (hH : 0 < H) :
    0 < ∑ q ∈ Q, (H : ℝ) / q := by
  apply Finset.sum_pos
  · intro q hq
    exact div_pos (Nat.cast_pos.mpr hH) (Nat.cast_pos.mpr (hprime q hq).pos)
  · exact hQ

lemma affine_density_linear_bound (Q : Finset ℕ) (H : ℕ) {R : ℝ}
    (hprime : ∀ q ∈ Q, q.Prime) (hR : ∀ q ∈ Q, (q : ℝ) ≤ R) :
    (H : ℝ) * Q.card ≤ R * ∑ q ∈ Q, (H : ℝ) / q := by
  calc
    _ = ∑ q ∈ Q, (q : ℝ) * ((H : ℝ) / q) := by
      have hterm (q : ℕ) (hq : q ∈ Q) : (q : ℝ) * ((H : ℝ) / q) = H := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime q hq).ne_zero
        field_simp
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ q ∈ Q, R * ((H : ℝ) / q) := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_right (hR q hq) (by positivity)
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma sieve_scalar_bound {P T S μ R H : ℝ}
    (hμ : 0 < μ) (hH : 0 < H) (hS : 1 ≤ S)
    (hlinear : S * H ≤ R ^ 2 * μ)
    (hvar : P * μ ^ 2 ≤ T * μ + S + S ^ 2) :
    P ≤ T / μ + 2 * R ^ 4 / H ^ 2 := by
  have hratio : S / μ ≤ R ^ 2 / H := (div_le_div_iff₀ hμ hH).mpr hlinear
  have hratio0 : 0 ≤ S / μ := div_nonneg (by linarith) hμ.le
  have hsq : (S / μ) ^ 2 ≤ (R ^ 2 / H) ^ 2 :=
    pow_le_pow_left₀ hratio0 hratio 2
  have hSsq : S ≤ S ^ 2 := by nlinarith
  have hvar' : P * μ ^ 2 ≤ T * μ + 2 * S ^ 2 := by linarith
  calc
    P ≤ (T * μ + 2 * S ^ 2) / μ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hμ)).mpr hvar'
    _ = T / μ + 2 * (S / μ) ^ 2 := by field_simp
    _ ≤ T / μ + 2 * (R ^ 2 / H) ^ 2 := by linarith
    _ = T / μ + 2 * R ^ 4 / H ^ 2 := by ring

theorem affine_avoidance_card_bound (Q P : Finset ℕ) {H T : ℕ} {R : ℝ}
    (hQ : Q.Nonempty) (hprime : ∀ q ∈ Q, q.Prime)
    (hH : 0 < H) (hHq : ∀ q ∈ Q, H < q) (hR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (hP : P ⊆ Finset.range T)
    (havoid : ∀ n ∈ P, ∀ q ∈ Q, ∀ u : ℕ, 1 ≤ u → u ≤ H → ¬ q ∣ n * u + 1) :
    (P.card : ℝ) ≤ (T : ℝ) / (∑ q ∈ Q, (H : ℝ) / q) + 2 * R ^ 4 / (H : ℝ) ^ 2 := by
  have hμ := affine_density_positive Q hQ hprime hH
  have hlin := affine_density_linear_bound Q H hprime hR
  have hsum : (∑ q ∈ Q, (q : ℝ)) ≤ R * Q.card := by
    calc
      _ ≤ ∑ _q ∈ Q, R := Finset.sum_le_sum fun q hq ↦ hR q hq
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨q₀, hq₀⟩ := hQ
  have hS : (1 : ℝ) ≤ ∑ q ∈ Q, (q : ℝ) := by
    have hsingle : (q₀ : ℝ) ≤ ∑ q ∈ Q, (q : ℝ) :=
      Finset.single_le_sum (fun q _ ↦ Nat.cast_nonneg q) hq₀
    have hq1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast (hprime q₀ hq₀).one_le
    exact hq1.trans hsingle
  have hR0 : 0 ≤ R := (Nat.cast_nonneg q₀).trans (hR q₀ hq₀)
  apply sieve_scalar_bound hμ (Nat.cast_pos.mpr hH) hS
  · calc
      (∑ q ∈ Q, (q : ℝ)) * H ≤ (R * Q.card) * H :=
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg H)
      _ = R * ((H : ℝ) * Q.card) := by ring
      _ ≤ R * (R * ∑ q ∈ Q, (H : ℝ) / q) := mul_le_mul_of_nonneg_left hlin hR0
      _ = _ := by ring
  · exact affine_avoidance_second_moment Q P H T hprime hHq hP havoid

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/DensityContradiction.lean` -/

section
/-! # Dense sets cannot avoid all small affine cofactors -/

open _root_.Filter
open scoped BigOperators _root_.Topology

section

lemma sieve_density_comparison {P Q T μ x X l A L dP dQ : ℝ}
    (hx : 0 < x) (hX : 0 < X) (hl : 0 ≤ l) (hμ : 0 < μ)
    (hA : 0 ≤ A) (hdQ : 0 < dQ)
    (hT : T ≤ A * x ^ 4) (hP : dP * x ^ 4 ≤ P * l) (hQ : dQ * x ≤ Q * l)
    (hlinear : X * Q ≤ L * x * μ)
    (hcard : P ≤ T / μ + 2 * (L * x) ^ 4 / X ^ 2) :
    dP ≤ (A * L / dQ) * (l ^ 2 / X) + 2 * L ^ 4 * (l / X ^ 2) := by
  have hcancel : x * (dQ * X) ≤ x * (L * l * μ) := by
    calc
      _ = X * (dQ * x) := by ring
      _ ≤ X * (Q * l) := mul_le_mul_of_nonneg_left hQ hX.le
      _ = (X * Q) * l := by ring
      _ ≤ (L * x * μ) * l := mul_le_mul_of_nonneg_right hlinear hl
      _ = _ := by ring
  have hinv : 1 / μ ≤ (L * l) / (dQ * X) := by
    apply (div_le_div_iff₀ hμ (mul_pos hdQ hX)).mpr
    simpa only [one_mul] using (mul_le_mul_iff_right₀ hx).mp hcancel
  have hupper : P ≤ (A * x ^ 4) * ((L * l) / (dQ * X)) +
      2 * (L * x) ^ 4 / X ^ 2 := by
    calc
      P ≤ T / μ + 2 * (L * x) ^ 4 / X ^ 2 := hcard
      _ ≤ (A * x ^ 4) / μ + 2 * (L * x) ^ 4 / X ^ 2 := by
        exact add_le_add (div_le_div_of_nonneg_right hT hμ.le) le_rfl
      _ = (A * x ^ 4) * (1 / μ) + 2 * (L * x) ^ 4 / X ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hinv
        (mul_nonneg hA (pow_nonneg hx.le _))) le_rfl
  have hfinal : x ^ 4 * dP ≤ x ^ 4 *
      ((A * L / dQ) * (l ^ 2 / X) + 2 * L ^ 4 * (l / X ^ 2)) := by
    calc
      _ = dP * x ^ 4 := by ring
      _ ≤ P * l := hP
      _ ≤ ((A * x ^ 4) * ((L * l) / (dQ * X)) +
          2 * (L * x) ^ 4 / X ^ 2) * l := mul_le_mul_of_nonneg_right hupper hl
      _ = _ := by field_simp
  exact (mul_le_mul_iff_right₀ (pow_pos hx 4)).mp hfinal

lemma tendsto_log_sq_div_nat :
    Tendsto (fun X : ℕ ↦ Real.log (X : ℝ) ^ 2 / (X : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using h
  exact h'.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_div_nat_sq :
    Tendsto (fun X : ℕ ↦ Real.log (X : ℝ) / (X : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using h
  exact h'.comp tendsto_natCast_atTop_atTop

/-- The low set lives at the fourth power of the high-prime scale. Cofactors
run from `1` through `X`; the fixed integer `k` may be arbitrarily large. -/
theorem not_dense_affine_avoidance (k L₁ L₂ : ℕ) {dP dQ : ℝ}
    (hdP : 0 < dP) (hdQ : 0 < dQ) :
    ¬ (∀ᶠ X : ℕ in atTop, ∃ P Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ X < q ∧ q ≤ L₂ * X ^ k) ∧
      (P ⊆ Finset.range (L₁ * (X ^ k) ^ 4 + 1)) ∧
      (dP * ((X ^ k : ℕ) : ℝ) ^ 4 ≤ (P.card : ℝ) * Real.log (X : ℝ)) ∧
      (dQ * ((X ^ k : ℕ) : ℝ) ≤ (Q.card : ℝ) * Real.log (X : ℝ)) ∧
      (∀ n ∈ P, ∀ q ∈ Q, ∀ u : ℕ, 1 ≤ u → u ≤ X → ¬ q ∣ n * u + 1)) := by
  intro h
  have hineq : ∀ᶠ X : ℕ in atTop,
      dP ≤ (((L₁ : ℝ) + 1) * L₂ / dQ) * (Real.log (X : ℝ) ^ 2 / X) +
        2 * (L₂ : ℝ) ^ 4 * (Real.log (X : ℝ) / (X : ℝ) ^ 2) := by
    filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with X hXdata hX2
    obtain ⟨P, Q, hprime, hP, hPdense, hQdense, havoid⟩ := hXdata
    have hX : 0 < X := by omega
    have hx : (0 : ℝ) < ((X ^ k : ℕ) : ℝ) := by positivity
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hQ : Q.Nonempty := by
      by_contra he
      have heq : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      rw [heq, Finset.card_empty, Nat.cast_zero, zero_mul] at hQdense
      exact (not_le_of_gt (mul_pos hdQ hx)) hQdense
    have hpr : ∀ q ∈ Q, q.Prime := fun q hq ↦ (hprime q hq).1
    have hR : ∀ q ∈ Q, (q : ℝ) ≤ (L₂ : ℝ) * ((X ^ k : ℕ) : ℝ) := by
      intro q hq
      exact_mod_cast (hprime q hq).2.2
    have hcard := affine_avoidance_card_bound Q P hQ hpr hX
      (fun q hq ↦ (hprime q hq).2.1) hR hP havoid
    have hμ := affine_density_positive Q hQ hpr hX
    have hlinear := affine_density_linear_bound Q X hpr hR
    have hx1 : (1 : ℝ) ≤ ((X ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow k X (by omega : 1 ≤ X)
    have hT : ((L₁ * (X ^ k) ^ 4 + 1 : ℕ) : ℝ) ≤
        ((L₁ : ℝ) + 1) * ((X ^ k : ℕ) : ℝ) ^ 4 := by
      push_cast
      have hx4 : (1 : ℝ) ≤ ((X ^ k : ℕ) : ℝ) ^ 4 := one_le_pow₀ hx1
      push_cast at hx4
      nlinarith
    exact sieve_density_comparison hx (Nat.cast_pos.mpr hX) hlog hμ
      (by positivity) hdQ hT hPdense hQdense hlinear hcard
  have ht : Tendsto (fun X : ℕ ↦
      (((L₁ : ℝ) + 1) * L₂ / dQ) * (Real.log (X : ℝ) ^ 2 / X) +
        2 * (L₂ : ℝ) ^ 4 * (Real.log (X : ℝ) / (X : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_log_sq_div_nat.const_mul (((L₁ : ℝ) + 1) * L₂ / dQ)).add
        (tendsto_log_div_nat_sq.const_mul (2 * (L₂ : ℝ) ^ 4))
  exact (not_le_of_gt hdP) (ge_of_tendsto ht hineq)

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/Normalization.lean` -/

section
/-! # Normalization by the infimum of prime slopes -/

section

lemma PosCompletelyAdditive.neg {g : ℕ → ℝ} (hg : PosCompletelyAdditive g) :
    PosCompletelyAdditive (fun n ↦ -g n) := by
  intro a b ha hb
  dsimp
  rw [hg ha hb]
  ring

lemma PosCompletelyAdditive.const_log_sub {g : ℕ → ℝ}
    (hg : PosCompletelyAdditive g) (c : ℝ) :
    PosCompletelyAdditive (fun n ↦ c * Real.log (n : ℝ) - g n) := by
  have h := (hg.sub_const_mul_log c).neg
  simpa only [neg_sub] using h

lemma const_log_sub_gap_bound {g : ℕ → ℝ} {K : ℝ}
    (hgap : ∀ n : ℕ, 0 < n → |g (n + 1) - g n| ≤ K) (c : ℝ)
    (n : ℕ) (hn : 0 < n) :
    |(c * Real.log ((n + 1 : ℕ) : ℝ) - g (n + 1)) -
        (c * Real.log (n : ℝ) - g n)| ≤ K + |c| * Real.log 2 := by
  have h := sub_log_forward_difference_bound hgap c n hn
  convert h using 1
  rw [show (c * Real.log ((n + 1 : ℕ) : ℝ) - g (n + 1)) -
    (c * Real.log (n : ℝ) - g n) =
    -((g (n + 1) - c * Real.log ((n + 1 : ℕ) : ℝ)) -
      (g n - c * Real.log (n : ℝ))) by ring, abs_neg]

/-- The infimum normalization is nonnegative on every positive integer and
has prime slopes arbitrarily close to zero from above. -/
theorem exists_prime_slope_normalization {g : ℕ → ℝ}
    (hg : PosCompletelyAdditive g) {C : ℝ}
    (hbound : ∀ n : ℕ, 0 < n → |g n| ≤ C * Real.log (n : ℝ)) :
    ∃ c : ℝ,
      (∀ n : ℕ, 0 < n → 0 ≤ g n - c * Real.log (n : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ p : ℕ, p.Prime ∧
        g p - c * Real.log (p : ℝ) < ε * Real.log (p : ℝ)) := by
  let S : Set ℝ := {x | ∃ p : ℕ, p.Prime ∧ x = g p / Real.log (p : ℝ)}
  have hS : S.Nonempty := ⟨g 2 / Real.log 2, 2, Nat.prime_two, rfl⟩
  have hb : BddBelow S := by
    refine ⟨-C, ?_⟩
    rintro x ⟨p, hp, rfl⟩
    apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt))).mpr
    have h := (abs_le.mp (hbound p hp.pos)).1
    nlinarith
  let c := sInf S
  have hprime (p : ℕ) (hp : p.Prime) : 0 ≤ g p - c * Real.log (p : ℝ) := by
    have h := csInf_le hb (show g p / Real.log (p : ℝ) ∈ S from ⟨p, hp, rfl⟩)
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hmul := (le_div_iff₀ hlog).mp h
    change c * Real.log (p : ℝ) ≤ g p at hmul
    linarith
  refine ⟨c, (hg.sub_const_mul_log c).nonneg_of_prime hprime, ?_⟩
  intro ε hε
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt hS (show sInf S < c + ε by dsimp [c]; linarith)
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨p, hp, ?_⟩
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmul := (div_lt_iff₀ hlog).mp hlt
  nlinarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/Exclusion.lean` -/

section
/-! # Low-slope primes exclude high-slope affine divisors -/

section

theorem exclude_affine_divisor {h : ℕ → ℝ} (hh : PosCompletelyAdditive h)
    (hnonneg : ∀ n : ℕ, 0 < n → 0 ≤ h n)
    {K C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hgap : ∀ n : ℕ, 0 < n → |h (n + 1) - h n| ≤ K)
    (hgrowth : ∀ n : ℕ, 0 < n → |h n| ≤ C * Real.log (n : ℝ))
    {k L X p q u : ℕ} (hL : 0 < L) (hX : 2 ≤ X)
    (hCk : C < b * k / 4)
    (hbig : b / 8 * Real.log (L : ℝ) + K < b * k / 4 * Real.log (X : ℝ))
    (hp : 0 < p) (hpL : p ≤ L * (X ^ k) ^ 4)
    (hplow : h p < b / 8 * Real.log (p : ℝ))
    (hq : 0 < q) (hqX : X ^ k ≤ q) (hqhigh : b * Real.log (q : ℝ) < h q)
    (hu : 0 < u) (huX : u ≤ X) : ¬ q ∣ p * u + 1 := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hlogp : Real.log (p : ℝ) ≤
      Real.log (L : ℝ) + 4 * (k : ℝ) * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hp)
      (show (p : ℝ) ≤ ((L * (X ^ k) ^ 4 : ℕ) : ℝ) by exact_mod_cast hpL)
    push_cast at h
    rw [Real.log_mul (by exact_mod_cast hL.ne') (by positivity), Real.log_pow,
      Real.log_pow] at h
    norm_num at h
    nlinarith
  have hlogu : Real.log (u : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huX)
  have hlogq : (k : ℝ) * Real.log (X : ℝ) ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((X ^ k : ℕ) : ℝ))
      (show ((X ^ k : ℕ) : ℝ) ≤ (q : ℝ) by exact_mod_cast hqX)
    simpa only [Nat.cast_pow, Real.log_pow] using h
  have hstep := (abs_le.mp (hgap (p * u) (Nat.mul_pos hp hu))).2
  rw [hh hp hu] at hstep
  have huval : h u ≤ C * Real.log (X : ℝ) :=
    ((le_abs_self _).trans (hgrowth u hu)).trans (mul_le_mul_of_nonneg_left hlogu hC)
  have hpval : h p ≤ b / 8 *
      (Real.log (L : ℝ) + 4 * (k : ℝ) * Real.log (X : ℝ)) :=
    hplow.le.trans (mul_le_mul_of_nonneg_left hlogp (by positivity))
  have hCmul := mul_lt_mul_of_pos_right hCk hlogX
  have hsmall : h (p * u + 1) < b * ((k : ℝ) * Real.log (X : ℝ)) := by
    nlinarith
  have hhigh : b * ((k : ℝ) * Real.log (X : ℝ)) < h q :=
    (mul_le_mul_of_nonneg_left hlogq hb.le).trans_lt hqhigh
  intro hdvd
  have hdiv := hh.le_of_dvd hnonneg hq (by omega : 0 < p * u + 1) hdvd
  linarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos491/Rigidity.lean` -/

section
/-! # Unconditional logarithmic rigidity -/

open _root_.Filter
open scoped BigOperators _root_.Topology

section

theorem normalized_completely_additive_eq_zero {h : ℕ → ℝ}
    (hh : PosCompletelyAdditive h) {K : ℝ} (hK : 0 ≤ K)
    (hgap : ∀ n : ℕ, 0 < n → |h (n + 1) - h n| ≤ K)
    (hnonneg : ∀ n : ℕ, 0 < n → 0 ≤ h n)
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, p.Prime ∧ h p < ε * Real.log (p : ℝ)) :
    ∀ n : ℕ, 0 < n → h n = 0 := by
  classical
  apply hh.eq_zero_of_prime
  intro p₀ hp₀
  by_contra hne
  have hp₀val : 0 < h p₀ := lt_of_le_of_ne (hnonneg p₀ hp₀.pos) (Ne.symm hne)
  have hlogp₀ : 0 < Real.log (p₀ : ℝ) := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  let b : ℝ := h p₀ / (2 * Real.log (p₀ : ℝ))
  have hb : 0 < b := div_pos hp₀val (mul_pos (by norm_num) hlogp₀)
  have hbval : 0 < h p₀ - b * Real.log (p₀ : ℝ) := by
    have heq : h p₀ - b * Real.log (p₀ : ℝ) = h p₀ / 2 := by
      dsimp [b]
      field_simp
      ring
    rw [heq]
    positivity
  let ε : ℝ := b / 8
  have hε : 0 < ε := div_pos hb (by norm_num)
  let v : ℕ → ℝ := fun n ↦ h n - b * Real.log (n : ℝ)
  let w : ℕ → ℝ := fun n ↦ ε * Real.log (n : ℝ) - h n
  have hv : PosCompletelyAdditive v := hh.sub_const_mul_log b
  have hw : PosCompletelyAdditive w := hh.const_log_sub ε
  have hKv : 0 ≤ K + |b| * Real.log 2 := by positivity
  have hKw : 0 ≤ K + |ε| * Real.log 2 := by positivity
  obtain ⟨p₁, hp₁, hp₁low⟩ := hlow ε hε
  have hp₁val : 0 < w p₁ := by dsimp [w]; linarith
  obtain ⟨L₁, hL₁, d₁, hd₁, hdenseP⟩ :=
    positive_prime_density hw hKw (const_log_sub_gap_bound hgap ε) hp₁ hp₁val
  obtain ⟨L₂, hL₂, d₂, hd₂, hdenseQ⟩ :=
    positive_prime_density hv hKv (sub_log_forward_difference_bound hgap b) hp₀ hbval
  obtain ⟨C, hC, hgrowth⟩ := hh.exists_log_bound hK hgap
  obtain ⟨r : ℕ, hr⟩ := exists_nat_gt (4 * C / b)
  let k := r + 2
  have hk : 0 < k := by dsimp [k]; omega
  have hCk : C < b * (k : ℝ) / 4 := by
    have h := (div_lt_iff₀ hb).mp hr
    dsimp [k]
    push_cast
    nlinarith
  have hPk : ∀ᶠ X : ℕ in atTop,
      d₁ * (((X ^ k) ^ 4 : ℕ) : ℝ) ≤
        ((positivePrimesBetween w ((X ^ k) ^ 4) (L₁ * (X ^ k) ^ 4)).card : ℝ) *
          Real.log (((X ^ k) ^ 4 : ℕ) : ℝ) :=
    ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      (tendsto_pow_atTop hk.ne')).eventually hdenseP
  have hQk : ∀ᶠ X : ℕ in atTop,
      d₂ * ((X ^ k : ℕ) : ℝ) ≤
        ((positivePrimesBetween v (X ^ k) (L₂ * X ^ k)).card : ℝ) *
          Real.log ((X ^ k : ℕ) : ℝ) :=
    (tendsto_pow_atTop hk.ne').eventually hdenseQ
  have hbig : ∀ᶠ X : ℕ in atTop,
      b / 8 * Real.log (L₁ : ℝ) + K < b * (k : ℝ) / 4 * Real.log (X : ℝ) := by
    have ht : Tendsto (fun X : ℕ ↦ b * (k : ℝ) / 4 * Real.log (X : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : 0 < b * (k : ℝ) / 4)
    exact ht.eventually_gt_atTop _
  apply not_dense_affine_avoidance k L₁ L₂
    (dP := d₁ / (4 * (k : ℝ))) (dQ := d₂ / (k : ℝ)) (by positivity) (by positivity)
  filter_upwards [hPk, hQk, hbig, eventually_ge_atTop (2 : ℕ)] with X hPd hQd hbigX hX
  let P := positivePrimesBetween w ((X ^ k) ^ 4) (L₁ * (X ^ k) ^ 4)
  let Q := positivePrimesBetween v (X ^ k) (L₂ * X ^ k)
  have hPmem (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ (X ^ k) ^ 4 < p ∧ p ≤ L₁ * (X ^ k) ^ 4 ∧
        h p < b / 8 * Real.log (p : ℝ) := by
    have h := (mem_positivePrimesBetween w ((X ^ k) ^ 4) (L₁ * (X ^ k) ^ 4) p).mp hp
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have hh := h.2.2.2
    change 0 < ε * Real.log (p : ℝ) - _ at hh
    dsimp [ε] at hh
    linarith
  have hQmem (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ X ^ k < q ∧ q ≤ L₂ * X ^ k ∧ b * Real.log (q : ℝ) < h q := by
    have h := (mem_positivePrimesBetween v (X ^ k) (L₂ * X ^ k) q).mp hq
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have hh := h.2.2.2
    change 0 < _ - b * Real.log (q : ℝ) at hh
    linarith
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hqm := hQmem q hq
    refine ⟨hqm.1, ?_, hqm.2.2.1⟩
    have hXXk : X ≤ X ^ k := le_self_pow (by omega : 1 ≤ X) hk.ne'
    exact hXXk.trans_lt hqm.2.1
  · intro p hp
    exact Finset.mem_range.mpr (by have := (hPmem p hp).2.2.1; omega)
  · change d₁ * (((X ^ k) ^ 4 : ℕ) : ℝ) ≤
        (P.card : ℝ) * Real.log (((X ^ k) ^ 4 : ℕ) : ℝ) at hPd
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hPd
    calc
      (d₁ / (4 * (k : ℝ))) * ((X ^ k : ℕ) : ℝ) ^ 4 =
          (d₁ * ((X ^ k : ℕ) : ℝ) ^ 4) / (4 * (k : ℝ)) := by ring
      _ ≤ (P.card : ℝ) * Real.log (X : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
        push_cast
        nlinarith
  · change d₂ * ((X ^ k : ℕ) : ℝ) ≤
        (Q.card : ℝ) * Real.log ((X ^ k : ℕ) : ℝ) at hQd
    simp only [Nat.cast_pow, Real.log_pow] at hQd
    calc
      (d₂ / (k : ℝ)) * ((X ^ k : ℕ) : ℝ) =
          (d₂ * ((X ^ k : ℕ) : ℝ)) / (k : ℝ) := by ring
      _ ≤ (Q.card : ℝ) * Real.log (X : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mpr
        push_cast
        nlinarith
  · intro p hp q hq u hu huX
    have hpm := hPmem p hp
    have hqm := hQmem q hq
    exact exclude_affine_divisor hh hnonneg hC.le hb hgap hgrowth
      (by omega : 0 < L₁) hX hCk hbigX hpm.1.pos hpm.2.2.1 hpm.2.2.2
      hqm.1.pos hqm.2.1.le hqm.2.2.2 hu huX

theorem completely_additive_bounded_gap_rigidity :
    CompletelyAdditiveBoundedGapRigidity := by
  intro g K hg hK hgap
  obtain ⟨C, _hC, hgrowth⟩ := hg.exists_log_bound hK hgap
  obtain ⟨c, hnonneg, hlow⟩ := exists_prime_slope_normalization hg hgrowth
  have hK' : 0 ≤ K + |c| * Real.log 2 := by positivity
  have hz := normalized_completely_additive_eq_zero (hg.sub_const_mul_log c) hK'
    (sub_log_forward_difference_bound hgap c) hnonneg hlow
  refine ⟨c, fun n hn ↦ ?_⟩
  exact sub_eq_zero.mp (hz n hn)

end

end

/-! ### Upstream module `ErdosProblems/Erdos491.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 491

The proof uses dyadic homogenization, finite affine valuation averages, and a
Chinese-remainder second-moment estimate. The original function need only be
additive on coprime arguments, and the residual bound is uniform in `n`.
-/

open _root_.Filter _root_.Asymptotics

section

/-- A quantitative form of the conclusion, including every positive integer
and allowing arbitrary values at prime powers in the original function. -/
theorem logarithmic_uniform_bound {f : ℕ → ℝ} {M : ℝ}
    (hf : CoprimeAdditive f) (hM : 0 ≤ M)
    (hgap : ∀ n : ℕ, |f (n + 1) - f n| ≤ M) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → |f n - c * Real.log (n : ℝ)| ≤ 2 * M := by
  obtain ⟨g, hg, happrox, hggap⟩ := homogenization hf hM hgap
  obtain ⟨c, hc⟩ := completely_additive_bounded_gap_rigidity g (5 * M) hg
    (by positivity) hggap
  refine ⟨c, fun n hn ↦ ?_⟩
  simpa only [hc n hn] using happrox n hn

end

/-- Erdős Problem 491: bounded consecutive differences force a logarithmic
main term with a bounded residual. No rigidity or approximation assumption
is left as a hypothesis. -/
theorem erdos_491 (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a + f b)
    (hgap : ∃ C : ℝ, ∀ n : ℕ, |f (n + 1) - f n| < C) :
    ∃ c : ℝ,
      (fun n : ℕ ↦ f n - c * Real.log (n : ℝ)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨M, hM, hbound⟩ := Erdos491.exists_nonneg_adjacent_bound_of_strict hgap
  have hf' : Erdos491.CoprimeAdditive f := by
    intro a b hab
    exact hf a b hab
  obtain ⟨c, hc⟩ := Erdos491.logarithmic_uniform_bound hf' hM hbound
  exact Erdos491.hasLogarithmicMainTerm_of_explicit_bound
    ⟨c, 2 * M, by positivity, hc⟩

end

#print axioms erdos_491
-- 'Erdos491.erdos_491' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos491
