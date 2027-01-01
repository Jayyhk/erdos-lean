import Mathlib

namespace Erdos708

/-
# Erdős Problem 708

Let $g(n)$ be minimal such that for any $A\subseteq [2,\infty)\cap \mathbb{N}$ with $\lvert A\rvert
=n$ and any set $I$ of $\max(A)$ consecutive integers there exists some $B\subseteq I$ with $\lvert
B\rvert=g(n)$ such that
\[\prod_{a\in A} a \mid \prod_{b\in B}b.\]
Is it true that
\[g(n) \leq (2+o(1))n?\]
Or perhaps even $g(n)\leq 2n$?

The answer to both is **yes**. `erdos_708` proves $g(n)\leq 2n$, with $\lvert B\rvert \leq 2n$ in
place of a fixed size.

Formalised by Ali Romman in `aliromman/math` (`conjectures/ErdosSuranyi708/Proof.lean`); the 29
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. The final theorem `erdos_708` is upstream's `pointwise_resolution` with
its statement written out. A few spaces were added so that it parses with all of Mathlib imported.
No mathematical content is changed.

Declarations that `erdos_708` does not depend on have been removed.
-/
/-! ### Upstream module `conjectures/ErdosSuranyi708/Statement.lean` -/

section
set_option warningAsError true
/-! The statements of Problem 708: the interval bound, the 1992 form, and the pointwise bound. -/

namespace ErdosSuranyi708

def window (x M : ℕ) : Finset ℕ := Finset.Ioc x (x + M)

def Covers (A B : Finset ℕ) : Prop := (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

/-- A set of distinct inputs with maximum M can be covered in every run of M
consecutive integers with at most twice as many selections. -/
def PointwiseIntervalBound (lower : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (hA : A.Nonempty), (∀ a ∈ A, lower ≤ a) → ∀ x : ℤ,
    ∃ B ⊆ Finset.Ioc x (x + (A.max' hA : ℤ)), B.card ≤ 2 * A.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

/-- The pointwise question in Erdős Problem 708. -/
def PointwiseConjecture : Prop := PointwiseIntervalBound 2

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/SieveCore.lean` -/

section
set_option warningAsError true
/-! The weight of an integer and the mass of an interval. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

/-- Each occurrence of an active prime contributes a factor of one half. -/
noncomputable def weight (S : Finset ℕ) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (∑ p ∈ S, t.factorization p)

noncomputable def mass (f : ℕ → ℝ) (x L : ℕ) : ℝ := ∑ t ∈ window x L, f t

def smooth (y t : ℕ) : Prop := ∀ r ∈ t.primeFactors, r ≤ y

instance (y t : ℕ) : Decidable (smooth y t) :=
  inferInstanceAs (Decidable (∀ r ∈ t.primeFactors, r ≤ y))

noncomputable def reserve (S : Finset ℕ) (y L : ℕ) : ℝ :=
  mass (fun t ↦ if smooth y t then weight S t else 0) 0 L

theorem weight_nonneg (S : Finset ℕ) (t : ℕ) : 0 ≤ weight S t := by
  unfold weight
  positivity

theorem weight_le_one (S : Finset ℕ) (t : ℕ) : weight S t ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

@[simp] theorem weight_empty (t : ℕ) : weight ∅ t = 1 := by simp [weight]
@[simp] theorem weight_one (S : Finset ℕ) : weight S 1 = 1 := by simp [weight]

theorem weight_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight S (a*b) = weight S a * weight S b := by
  simp [weight, Nat.factorization_mul ha hb, Finset.sum_add_distrib, pow_add]

theorem weight_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (i : ℕ) :
    weight S (p^i) = if p ∈ S then (1/2:ℝ)^i else 1 := by
  classical
  simp [weight, hp.factorization_pow, Finsupp.single_apply, Finset.sum_ite_eq]

theorem weight_insert {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    weight (insert p S) t = (1/2:ℝ)^(t.factorization p) * weight S t := by
  simp [weight, Finset.sum_insert hn, pow_add]

theorem mass_nonneg {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) (x L : ℕ) : 0 ≤ mass f x L :=
  Finset.sum_nonneg fun t _ ↦ hf t

@[simp] theorem mass_zero (f : ℕ → ℝ) (x : ℕ) : mass f x 0 = 0 := by simp [mass, window]

theorem mass_add_one (f : ℕ → ℝ) (x L : ℕ) :
    mass f x (L+1) = mass f x L + f (x+L+1) := by
  simp [mass, window, ← Nat.add_assoc, ← insert_Ioc_right_eq_Ioc_add_one, add_comm (f _)]

theorem mass_quotients (f : ℕ → ℝ) (x L : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ t ∈ window x L, if p ∣ t then f (t/p) else 0) =
      mass f (x/p) ((x+L)/p-x/p) := by
  classical
  have hx : x/p ≤ (x+L)/p := Nat.div_le_div_right (by omega)
  have hend : x / p + ((x+L)/p - x/p) = (x+L)/p := by omega
  rw [← sum_filter, mass]
  apply sum_bij' (fun t _ ↦ t/p) (fun j _ ↦ p*j)
  · intro t ht
    obtain ⟨hw, hd⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hw
    have e := Nat.div_mul_cancel hd
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [e]), ?_⟩
    rw [hend]
    exact Nat.div_le_div_right h₂
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
    rw [hend] at h₂
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right ..⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp h₁
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp h₂
  · intro t ht
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (mem_filter.mp ht).2
  · intro j _
    simp [hp.ne']
  · intro _ _
    rfl

/-- At a quotient t this is the weight lost when p*t acquires its p-factor. -/
noncomputable def loss (S : Finset ℕ) (p t : ℕ) : ℝ :=
  weight S t - weight (insert p S) t / 2

theorem weight_insert_le {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    weight (insert p S) t ≤ weight S t := by
  rw [weight_insert hn]
  exact mul_le_of_le_one_left (weight_nonneg _ _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem loss_bounds {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) (t : ℕ) :
    0 ≤ loss S p t ∧ loss S p t ≤ 1 := by
  have h₀ := weight_nonneg S t
  have h₁ := weight_nonneg (insert p S) t
  have h₂ := weight_insert_le hn t
  have h₃ := weight_le_one S t
  unfold loss
  constructor <;> linarith

private theorem new_point {S : Finset ℕ} {p t : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (ht : 0 < t) :
    weight (insert p S) t = weight S t - (if p ∣ t then loss S p (t/p) else 0) := by
  by_cases hd : p ∣ t
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := by aesop
    have h₁ : weight S p = 1 := by
      simpa [hn] using (weight_prime_pow (S := S) hp 1)
    have h₂ : weight (insert p S) p = 1/2 := by
      simpa using (weight_prime_pow (S := insert p S) hp 1)
    simp [weight_mul _ hp.ne_zero hm, loss, h₁, h₂, hp.pos]
    ring
  · simp [hd, weight_insert hn, Nat.factorization_eq_zero_of_not_dvd hd]

/-- Adding p changes only its multiples. -/
theorem mass_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (x L : ℕ) :
    mass (weight (insert p S)) x L = mass (weight S) x L -
      mass (loss S p) (x/p) ((x+L)/p-x/p) := by
  rw [← mass_quotients _ _ _ hp.pos, mass, mass, ← sum_sub_distrib]
  exact sum_congr rfl fun t ht ↦ new_point hp hn (by have := (mem_Ioc.mp ht).1; omega)

/-- The loss itself satisfies a one-step dilation recurrence. -/
theorem mass_loss {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (x L : ℕ) :
    mass (loss S p) x L = (mass (weight S) x L +
      mass (loss S p) (x/p) ((x+L)/p-x/p)) / 2 := by
  have he : mass (loss S p) x L =
      mass (weight S) x L - mass (weight (insert p S)) x L / 2 := by
    simp [loss, mass, sum_sub_distrib, div_eq_mul_inv, sum_mul]
  rw [he, mass_insert hp hn]
  ring

theorem smooth_mul_prime {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    smooth p (p*t) ↔ smooth p t := by
  simp [smooth, Nat.primeFactors_mul hp.ne_zero ht, hp.primeFactors]

private theorem smooth_prev {p t : ℕ} (hd : ¬p ∣ t) :
    smooth p t ↔ smooth (p-1) t := by
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ (h q hq).trans (Nat.sub_le ..)⟩
  have hne : q ≠ p := fun eq ↦ hd (eq ▸ Nat.dvd_of_mem_primeFactors hq)
  have := h q hq
  omega

/-- Every new smooth input is p times a smooth quotient, including the further powers of p. -/
theorem reserve_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (L : ℕ) :
    reserve (insert p S) p L = reserve S (p-1) L + reserve (insert p S) p (L/p) / 2 := by
  let f := fun t ↦ if smooth p t then weight (insert p S) t else 0
  have he := mass_quotients f 0 L hp.pos
  simp only [Nat.zero_div, zero_add, tsub_zero] at he
  change mass f 0 L = _ + mass f 0 (L/p) / 2
  rw [← he, div_eq_mul_inv, sum_mul, mass, reserve, mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have htpos := (mem_Ioc.mp ht).1
  by_cases hd : p ∣ t
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := by aesop
    have h₁ : ¬smooth (p-1) (p*m) := by
      intro h
      have h' := h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right .., htpos.ne'⟩)
      have := hp.pos
      omega
    have h₂ : weight (insert p S) p = 1/2 := by
      simpa using (weight_prime_pow (S := insert p S) hp 1)
    by_cases hs : smooth p m <;>
      simp [f, smooth_mul_prime hp hm, hs, h₁, weight_mul _ hp.ne_zero hm, h₂, hp.pos]; ring
  · simp [f, smooth_prev hd, hd, weight_insert hn, Nat.factorization_eq_zero_of_not_dvd hd]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Crossing.lean` -/

section
set_option warningAsError true
/-! The hinge of a score above one, and the length crossed by a second score. -/

namespace ErdosSuranyi708

/-- The contribution of a score above one. -/
def hinge (x : ℝ) : ℝ := max (x - 1) 0

/-- The change in the hinge on adding one score. -/
def increment (x a : ℝ) : ℝ := hinge (x + a) - hinge x

/-- The length of the interval crossed by the second score. -/
def crossingLength (x a b : ℝ) : ℝ := increment (x + b) a - increment x a

lemma increment_mono {x y a : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) :
    increment x a ≤ increment y a := by
  unfold increment hinge
  grind

lemma crossingLength_nonneg {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ crossingLength x a b := sub_nonneg.mpr (increment_mono (by linarith) ha)

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/FairMean.lean` -/

section
set_option warningAsError true
/-! Means of a concave score, compressed onto a shorter support. -/

namespace ErdosSuranyi708.FairEnvelope
open _root_.Finset
variable {α : Type*} [DecidableEq α]

noncomputable def mean (T : Finset α) (w : α → ℝ) (f : ℝ → ℝ) : ℝ :=
  (1/2:ℝ)^T.card * ∑ V ∈ T.powerset, f (∑ i ∈ V, w i)

omit [DecidableEq α] in
@[simp] theorem mean_empty (w : α → ℝ) (f : ℝ → ℝ) : mean ∅ w f = f 0 := by simp [mean]

theorem mean_insert {T : Finset α} {p : α} (hp : p ∉ T) (w : α → ℝ) (f : ℝ → ℝ) :
    mean (insert p T) w f = (mean T w f + mean T w (fun x ↦ f (x+w p)))/2 := by
  rw [mean,mean,mean,card_insert_of_notMem hp,sum_powerset_insert hp,pow_succ]
  have he : (∑ V ∈ T.powerset, f (∑ i ∈ insert p V, w i)) =
      ∑ V ∈ T.powerset, f ((∑ i ∈ V, w i)+w p) :=
    sum_congr rfl fun V hV ↦ by rw [sum_insert (fun h ↦ hp (mem_powerset.mp hV h)),add_comm]
  rw [he]
  ring

theorem mean_affine (T : Finset α) (w : α → ℝ) (c : ℝ) :
    mean T w (fun x ↦ x+c) = (∑ p ∈ T, w p)/2+c := by
  induction T using Finset.induction_on generalizing c with
  | empty => simp
  | insert p T hp ih =>
    rw [mean_insert hp, ih, show (fun x ↦ x+w p+c) = (fun x ↦ x+(w p+c)) by
      funext x; ring, ih, sum_insert hp]
    ring

omit [DecidableEq α] in
theorem mean_mono (T : Finset α) (w : α → ℝ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    mean T w f ≤ mean T w g := mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ h _) (by positivity)

omit [DecidableEq α] in
theorem mean_add (T : Finset α) (w : α → ℝ) (f g : ℝ → ℝ) :
    mean T w (fun x ↦ f x+g x) = mean T w f + mean T w g := by
  simp [mean, sum_add_distrib,mul_add]

omit [DecidableEq α] in
theorem mean_sub (T : Finset α) (w : α → ℝ) (f g : ℝ → ℝ) :
    mean T w (fun x ↦ f x-g x) = mean T w f - mean T w g := by
  simp [mean, sum_sub_distrib,mul_sub]

omit [DecidableEq α] in
theorem mean_mul (T : Finset α) (w : α → ℝ) (f : ℝ → ℝ) (c : ℝ) :
    mean T w (fun x ↦ f x*c) = mean T w f * c := by simp [mean, ←sum_mul,mul_assoc]

omit [DecidableEq α] in
theorem mean_local (T : Finset α) {w v : α → ℝ} (he : ∀ i ∈ T, w i = v i) (f : ℝ → ℝ) :
    mean T w f = mean T v f := by
  unfold mean
  congr 1
  exact sum_congr rfl fun U hU ↦ congrArg f (sum_congr rfl fun i hi ↦ he i (mem_powerset.mp hU hi))

theorem mean_union (A B : Finset α) (h : Disjoint A B) (w : α → ℝ) (f : ℝ → ℝ) :
    mean (A∪B) w f = mean A w (fun y ↦ mean B w (fun z ↦ f (z+y))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | insert p A hp ih =>
    obtain ⟨hpB,hAB⟩ := disjoint_insert_left.mp h
    rw [insert_union,mean_insert (by simp [hp,hpB]),mean_insert hp,ih hAB,ih hAB]
    simp only [add_assoc]

theorem mean_lower_two (T : Finset α) (w : α → ℝ) {p q : α}
    (hp : p ∉ insert q T) (hq : q ∉ T) :
    (∑ v ∈ insert p (insert q T), w v) - 2 ≤
      2 * mean (insert p (insert q T)) w hinge -
      (1/2) * mean T w (fun x ↦ crossingLength x (w p) (w q)) := by
  have h (x : ℝ) :
      (x+((w p+w q)/2-1))*4 ≤ hinge x + hinge (x+w q) + hinge (x+w p) +
          hinge (x+w q+w p) - crossingLength x (w p) (w q) := by
    unfold crossingLength increment hinge
    grind
  have hm := mean_mono T w h
  rw [mean_mul, mean_affine, mean_sub, mean_add, mean_add, mean_add] at hm
  rw [sum_insert hp, sum_insert hq, mean_insert hp, mean_insert hq, mean_insert hq]
  linarith

private lemma compress {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hB : b ≤ 1) (x : ℝ) :
    hinge (x+a) + hinge (x+b) ≤
      hinge (x+max (a+b-1) 0) + hinge (x+min 1 (a+b)) := by
  unfold hinge
  grind

private lemma mean_compress (T : Finset α) (w : α → ℝ) {p q : α} (hp : p ∈ T)
    (hq : q ∈ T) (hpq : p ≠ q) (hw₀ : 0 ≤ w p) (hw₁ : w p ≤ w q) (hw₂ : w q ≤ 1) :
    let v i := if i=p then max (w p+w q-1) 0 else if i=q then min 1 (w p+w q) else w i
    mean T w hinge ≤ mean T v hinge := by
  dsimp only
  let v i := if i=p then max (w p+w q-1) 0 else if i=q then min 1 (w p+w q) else w i
  let U := (T.erase p).erase q
  have hq' : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm,hq⟩
  have hpn : p ∉ insert q U := by simp [U,hpq]
  have hqn : q ∉ U := by simp [U]
  have he : insert p (insert q U) = T := by rw [show insert q U = T.erase p by
    exact insert_erase hq',insert_erase hp]
  have eq (f : ℝ → ℝ) : mean U v f = mean U w f := mean_local _ (fun i hi ↦ by
    have hi' := mem_erase.mp hi
    simp [v,hi'.1,(mem_erase.mp hi'.2).1]) _
  change mean T w hinge ≤ mean T v hinge
  rw [←he,mean_insert hpn,mean_insert hpn,mean_insert hqn,mean_insert hqn,mean_insert hqn,mean_insert hqn]
  simp only [eq]
  have hvp : v p = max (w p+w q-1) 0 := by simp [v]
  have hvq : v q = min 1 (w p+w q) := by simp [v,hpq.symm]
  have hs : v p + v q = w p + w q := by rw [hvp,hvq]; grind
  have corr := mean_mono U w (fun x ↦ compress hw₀ hw₁ hw₂ x)
  rw [mean_add,mean_add,←hvp,←hvq] at corr
  have he₂ : (fun x : ℝ ↦ hinge (x+v q+v p)) =
      (fun x ↦ hinge (x+w q+w p)) := by
    funext x
    congr 1
    linarith
  rw [he₂]
  linarith

private lemma unit_case (T : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) (hs : (∑ i ∈ T, w i) ≤ 2)
    (hsmall : ((T.filter fun i ↦ 0 < w i ∧ w i < 1).card) ≤ 1) :
    4 * mean T w hinge ≤ hinge (∑ i ∈ T, w i) := by
  classical
  let pos := T.filter (fun i ↦ 0 < w i)
  have hsub : pos ⊆ T := filter_subset ..
  have hsum : (∑ i ∈ T, w i) = ∑ i ∈ pos, w i :=
    (sum_subset hsub (fun p hp hnot ↦ by
      have := hw p hp
      have h := fun hpos : 0 < w p ↦ hnot (mem_filter.mpr ⟨hp,hpos⟩)
      exact le_antisymm (le_of_not_gt h) this.1)).symm
  have hzero (p) (hp : p ∈ T \ pos) : w p = 0 := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have := hw p ht
    have h := fun hpos : 0 < w p ↦ hn (mem_filter.mpr ⟨ht,hpos⟩)
    exact le_antisymm (le_of_not_gt h) this.1
  have delete_zero (U : Finset α) (hU : ∀ p ∈ U, w p = 0) (f : ℝ → ℝ) :
      mean U w f = f 0 := by
    induction U using Finset.induction_on generalizing f with
    | empty => simp
    | insert p U hp ih =>
      have hz := hU p (mem_insert_self ..)
      have ht : ∀ i ∈ U, w i = 0 := fun _ hi ↦ hU _ (mem_insert_of_mem hi)
      rw [mean_insert hp, hz, ih ht, ih ht]
      simp
  have hm : mean T w hinge = mean pos w hinge := by
    have hu : pos ∪ (T \ pos) = T := union_sdiff_of_subset hsub
    rw [←hu,mean_union pos _ disjoint_sdiff]
    simp only [delete_zero _ hzero,zero_add]
  have pc : pos.card ≤ 2 := by
    let S := T.filter fun i ↦ 0 < w i ∧ w i < 1
    have hST : S ⊆ pos := fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
    have ones (p) (hp : p ∈ pos \ S) : w p = 1 := by
      obtain ⟨hpos,hn⟩ := mem_sdiff.mp hp
      obtain ⟨ht,hh⟩ := mem_filter.mp hpos
      have hh' := hw p ht
      have h := fun hw' : w p < 1 ↦ hn (mem_filter.mpr ⟨ht,hh,hw'⟩)
      exact le_antisymm hh'.2 (le_of_not_gt h)
    have e : (∑ p ∈ pos \ S, w p) = ((pos \ S).card : ℝ) := by
      calc _ = ∑ _p ∈ pos \ S, (1:ℝ) := sum_congr rfl fun p hp ↦ ones p hp
           _ = _ := by simp
    have ha := sum_sdiff hST (f := w)
    rw [e,←hsum] at ha
    by_contra! bad
    have hsc : S.card ≤ 1 := hsmall
    have hcard := card_sdiff_of_subset hST
    have hcard' : 2 ≤ (pos \ S).card := by omega
    have hlo : (2:ℝ) ≤ (pos \ S).card := by exact_mod_cast hcard'
    have hsumpos : 0 ≤ ∑ p ∈ S, w p := sum_nonneg fun p hp ↦ (hw p (mem_filter.mp hp).1).1
    have hc : (pos \ S).card = 2 := by
      have : ((pos \ S).card : ℝ) ≤ 2 := by linarith
      exact_mod_cast le_antisymm this hlo
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hstrict : 0 < ∑ p ∈ S, w p := sum_pos (fun p hp ↦ (mem_filter.mp hp).2.1) hne
    linarith
  rw [hsum,hm]
  rcases (by omega : pos.card = 0 ∨ pos.card = 1 ∨ pos.card = 2) with h | h | h
  · rw [card_eq_zero.mp h]
    norm_num [hinge]
  · obtain ⟨p,he⟩ := card_eq_one.mp h
    have hh := (hw p (hsub (he ▸ mem_singleton_self p))).2
    rw [he,show ({p}:Finset α) = insert p ∅ by rfl, mean_insert (notMem_empty _)]
    simp [hinge,max_eq_right (by linarith : w p-1 ≤ 0)]
  · obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp h
    have pp := (hw p (hsub (he ▸ mem_insert_self ..))).2
    have qq := (hw q (hsub (he ▸ mem_insert_of_mem (mem_singleton_self ..)))).2
    rw [he,mean_insert (by simp [hpq]),show ({q}:Finset α) = insert q ∅ by rfl,
      mean_insert (notMem_empty _),mean_insert (notMem_empty _)]
    simp only [mean_empty,zero_add,add_comm (w q)]
    have hz : hinge 0 = 0 := by norm_num [hinge]
    rw [hz,show hinge (w p) = 0 by simp [hinge,max_eq_right (by linarith : w p-1 ≤ 0)],
      show hinge (w q) = 0 by simp [hinge,max_eq_right (by linarith : w q-1 ≤ 0)]]
    ring_nf
    simp [hpq]

theorem mean_small (T : Finset α) (w : α → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1)
    (hs : (∑ i ∈ T, w i) ≤ 2) : 4 * mean T w hinge ≤ hinge (∑ i ∈ T, w i) := by
  classical
  let interior (w : α → ℝ) := T.filter (fun i ↦ 0 < w i ∧ w i < 1)
  suffices H : ∀ k, ∀ v : α → ℝ, (∀ i ∈ T, 0 ≤ v i ∧ v i ≤ 1) → (∑ i ∈ T, v i) ≤ 2 →
      (interior v).card = k → 4 * mean T v hinge ≤ hinge (∑ i ∈ T, v i) by
    exact H _ w hw hs rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hs hc
    by_cases hsmall : (interior v).card ≤ 1
    · exact unit_case T v hv hs hsmall
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (Nat.lt_of_not_ge hsmall)
    have pair : ∃ p ∈ interior v, ∃ q ∈ interior v, p ≠ q ∧ v p ≤ v q := by
      rcases le_total (v a) (v b) with h|h
      · exact ⟨a,ha,b,hb,hab,h⟩
      · exact ⟨b,hb,a,ha,hab.symm,h⟩
    obtain ⟨p,hp,q,hq,hpq,hvpq⟩ := pair
    obtain ⟨hpT,hp0,hp1⟩ := mem_filter.mp hp
    obtain ⟨hqT,hq0,hq1⟩ := mem_filter.mp hq
    let u (i : α) := if i=p then max (v p+v q-1) 0 else if i=q then min 1 (v p+v q) else v i
    have up : u p = max (v p+v q-1) 0 := by simp [u]
    have uq : u q = min 1 (v p+v q) := by simp [u,hpq.symm]
    have hu : ∀ i ∈ T, 0 ≤ u i ∧ u i ≤ 1 := by
      intro i hi
      by_cases h : i=p
      · rw [h,up]
        grind
      by_cases h' : i=q
      · rw [h',uq]
        grind
      simpa [u,h,h'] using hv i hi
    have hsub : interior u ⊆ interior v := by
      intro i hi
      rcases eq_or_ne i p with rfl | hh
      · exact hp
      rcases eq_or_ne i q with rfl | hh'
      · exact hq
      simpa [interior,u,hh,hh'] using hi
    have hneq : interior u ≠ interior v := by
      intro eq
      have ha' := (mem_filter.mp (eq.symm ▸ hp : p ∈ interior u)).2.1
      have hb' := (mem_filter.mp (eq.symm ▸ hq : q ∈ interior u)).2.2
      rw [up] at ha'
      rw [uq] at hb'
      grind
    have smaller := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    have sum_eq : (∑ i ∈ T, u i) = ∑ i ∈ T, v i := by
      let U := (T.erase p).erase q
      have hq' : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm,hqT⟩
      have hpn : p ∉ insert q U := by simp [U,hpq]
      have hqn : q ∉ U := by simp [U]
      have he : insert p (insert q U) = T := by rw [show insert q U = T.erase p by
        exact insert_erase hq',insert_erase hpT]
      have rest : (∑ i ∈ U, u i) = ∑ i ∈ U, v i := sum_congr rfl fun i hi ↦ by
        obtain ⟨hn,hi'⟩ := mem_erase.mp hi
        simp [u,hn,(mem_erase.mp hi').1]
      rw [←he,sum_insert hpn,sum_insert hpn,sum_insert hqn,sum_insert hqn,rest,up,uq]
      grind
    have growth := mean_compress T v hpT hqT hpq hp0.le hvpq hq1.le
    have bound := ih _ (hc ▸ smaller) u hu (sum_eq ▸ hs) rfl
    rw [sum_eq] at bound
    change mean T v hinge ≤ mean T u hinge at growth
    linarith

/-- The loss from retaining independent fair levels with weights at most one. -/
theorem sharp_chord (T : Finset α) (w : α → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) :
    min 1 (hinge (∑ i ∈ T, w i)) ≤
      2 * (hinge (∑ i ∈ T, w i) - 2 * mean T w hinge) := by
  by_cases hs : (∑ i ∈ T, w i) ≤ 2
  · have h := mean_small T w hw hs
    exact (min_le_right ..).trans (by linarith)
  set W := ∑ i ∈ T, w i
  have hW : 2 < W := lt_of_not_ge hs
  let c := 2/W
  have hc : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hu : c ≤ 1 := (div_le_one (by linarith)).mpr hW.le
  have hcW : c*W=2 := div_mul_cancel₀ _ (by linarith : W ≠ 0)
  have hp (i) (hi : i ∈ T) : 0 ≤ c*w i ∧ c*w i ≤ 1 :=
    ⟨mul_nonneg hc (hw i hi).1,(mul_le_mul_of_nonneg_right hu (hw i hi).1).trans (by simpa using (hw i hi).2)⟩
  have hsum : (∑ i ∈ T, c*w i) = 2 := by simpa only [←mul_sum] using hcW
  have hsmall := mean_small T (fun i ↦ c*w i) hp hsum.le
  rw [hsum,show hinge 2 = 1 by norm_num [hinge]] at hsmall
  have comp (V : Finset α) (hV : V ⊆ T) :
      hinge (∑ i ∈ V, w i) ≤ hinge (∑ i ∈ V, c*w i) + (1-c)*(∑ i ∈ V, w i) := by
    rw [←mul_sum]
    have hnon : 0 ≤ ∑ i ∈ V, w i := sum_nonneg fun i hi ↦ (hw i (hV hi)).1
    have diff := mul_nonneg (sub_nonneg.mpr hu) hnon
    unfold hinge
    grind
  have hm : mean T w hinge ≤ mean T (fun i ↦ c*w i) hinge + (1-c)*(W/2) := by
    have ma := mean_affine T w 0
    simp only [add_zero] at ma
    rw [show W/2 = mean T w id by exact ma.symm]
    unfold mean
    rw [show (1-c)*((1/2:ℝ)^T.card * ∑ V ∈ T.powerset, id (∑ i ∈ V, w i)) =
        (1/2:ℝ)^T.card * ∑ V ∈ T.powerset, (1-c) * ∑ i ∈ V, w i by
      simp only [id_eq,←mul_sum]; ring, ←mul_add, ←sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun V hV ↦ comp V (mem_powerset.mp hV)) (by positivity)
  have hz : hinge W = W-1 := max_eq_left (by linarith)
  rw [hz,min_eq_left (by linarith)]
  nlinarith only [hm,hsmall,hcW]

end ErdosSuranyi708.FairEnvelope

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/SeedArithmetic.lean` -/

section
set_option warningAsError true
/-! The product of a prescribed set of prime powers, and its factorization. -/

namespace ErdosSuranyi708
open _root_.Finset

/-- The product of the prescribed prime powers. -/
def bucketDivisor (A : Finset ℕ) (j : ℕ → ℕ) : ℕ := ∏ r ∈ A, r ^ (j r)

lemma bucketDivisor_pos {A : Finset ℕ} (j : ℕ → ℕ) (hA : ∀ p ∈ A, p.Prime) :
    0 < bucketDivisor A j := prod_pos fun i hi => pow_pos (hA i hi).pos _

lemma bucketDivisor_factorization {A : Finset ℕ} (j : ℕ → ℕ) (hA : ∀ p ∈ A, p.Prime) (p : ℕ) :
    (bucketDivisor A j).factorization p = if p ∈ A then j p else 0 := by
  unfold bucketDivisor
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hA r hr).ne_zero)]
  calc
    _ = ∑ r ∈ A, if r = p then j r else 0 := by
      apply sum_congr rfl
      intro r hr
      rw [(hA r hr).factorization_pow]
      by_cases h : r = p <;> simp [h]
    _ = _ := by simp

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/ValuationPairs.lean` -/

section
set_option warningAsError true
/-! Pairing valuation levels so that each repair is paid for. -/

namespace ErdosSuranyi708.ValuationEnvelope
open _root_.Finset FairEnvelope

abbrev Label := ℕ ×ₗ ℕ
def base (i : Label) : ℕ := (ofLex i).1
def level (i : Label) : ℕ := (ofLex i).2
def labelsBelow (T : Finset Label) (i : Label) := T.filter (fun j ↦ j < i)
def lowerBases (T : Finset Label) (i : Label) := T.filter (fun j ↦ base j < base i)
def sameBelow (T : Finset Label) (i : Label) := T.filter (fun j ↦ base j = base i ∧ level j < level i)
def context (T : Finset Label) (i j : Label) := labelsBelow T j ∪ sameBelow T i

theorem lex_iff (i j : Label) : i < j ↔
    base i < base j ∨ base i = base j ∧ level i < level j := Prod.Lex.toLex_lt_toLex

theorem below_split (T : Finset Label) (i : Label) :
    labelsBelow T i = lowerBases T i ∪ sameBelow T i := by
  ext j
  simp only [labelsBelow,lowerBases,sameBelow,mem_filter,mem_union,lex_iff]
  tauto

theorem below_disjoint (T : Finset Label) (i : Label) :
    Disjoint (lowerBases T i) (sameBelow T i) := by
  refine disjoint_left.mpr fun j hj h' ↦ ?_
  obtain ⟨_,h⟩ := mem_filter.mp hj
  exact h.ne (mem_filter.mp h').2.1

theorem context_disjoint (T : Finset Label) {i j : Label} (h : base j < base i) :
    Disjoint (labelsBelow T j) (sameBelow T i) := by
  refine disjoint_left.mpr fun k hk h' ↦ ?_
  have hl := (lex_iff k j).mp (mem_filter.mp hk).2
  have hb := (mem_filter.mp h').2.1
  omega

private lemma below_lowerBases (T : Finset Label) {i j : Label} (h : base j < base i) :
    labelsBelow (lowerBases T i) j = labelsBelow T j := by
  ext k
  simp only [labelsBelow,lowerBases,mem_filter]
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun ⟨ht,hl⟩ ↦ ⟨⟨ht,?_⟩,hl⟩⟩
  have he := (lex_iff k j).mp hl
  omega

private lemma telescoping (T : Finset Label) (w : Label → ℝ) (f : ℝ → ℝ) :
    mean T w f = f 0 + (1/2) * ∑ i ∈ T,
      mean (labelsBelow T i) w (fun x ↦ f (x+w i)-f x) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert p T hp ih =>
    have hn : p ∉ T := fun h ↦ (lt_irrefl p) (hp p h)
    have htop : labelsBelow (insert p T) p = T := by
      ext i
      simp only [labelsBelow,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hi,hl⟩
        · exact (lt_irrefl _ hl).elim
        · exact hi
      · intro h
        exact ⟨Or.inr h,hp i h⟩
    have hrest (j) (hj : j ∈ T) : labelsBelow (insert p T) j = labelsBelow T j := by
      ext i
      simp only [labelsBelow,mem_filter,mem_insert]
      have hh := hp j hj
      grind
    rw [mean_insert hn,sum_insert hn,htop,mean_sub]
    have he := sum_congr rfl fun j hj ↦ congrArg
      (fun U ↦ mean U w (fun x ↦ f (x+w j)-f x)) (hrest j hj)
    rw [he]
    linarith

noncomputable def pair (T : Finset Label) (w : Label → ℝ) (i j : Label) : ℝ :=
  (1/2) * mean (context T i j) w (fun x ↦ crossingLength x (w i) (w j))

theorem pair_nonneg (T : Finset Label) (w : Label → ℝ) {i j : Label}
    (hi : 0 ≤ w i) (hj : 0 ≤ w j) : 0 ≤ pair T w i j := by
  unfold pair mean
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ crossingLength_nonneg hi hj))

/-- Expand the fair mean into transfers with heads at two distinct prime bases. -/
theorem expand_pairs (T : Finset Label) (w : Label → ℝ)
    (hn : ∀ i ∈ T, 0 ≤ w i)
    (hw : ∀ i ∈ T, (∑ k ∈ T.filter (fun k ↦ base k = base i), w k) ≤ 1) :
    2 * mean T w hinge = ∑ i ∈ T, ∑ j ∈ lowerBases T i, pair T w i j := by
  have zero : hinge 0 = 0 := by norm_num [hinge]
  rw [telescoping,zero,zero_add]
  ring_nf
  refine sum_congr rfl fun i hi ↦ ?_
  change mean (labelsBelow T i) w (fun x ↦ increment x (w i)) = _
  rw [below_split, mean_union _ _ (below_disjoint ..),telescoping]
  have fzero : mean (sameBelow T i) w (fun z ↦ increment (z+0) (w i)) = 0 := by
    unfold mean
    rw [sum_eq_zero, mul_zero]
    intro V hV
    have sub : V ⊆ sameBelow T i := mem_powerset.mp hV
    have hnot : i ∉ V := fun hh ↦ (Nat.lt_irrefl _) (mem_filter.mp (sub hh)).2.2
    have hinc : insert i V ⊆ T.filter (fun k ↦ base k = base i) :=
      insert_subset (mem_filter.mpr ⟨hi,rfl⟩) (fun k hk ↦
        mem_filter.mpr ⟨(mem_filter.mp (sub hk)).1,(mem_filter.mp (sub hk)).2.1⟩)
    have hlo := (sum_le_sum_of_subset_of_nonneg hinc (fun k hk _ ↦ hn k (mem_filter.mp hk).1)).trans
      (hw i hi)
    rw [sum_insert hnot] at hlo
    have hp := hn i hi
    simp [increment,hinge,max_eq_right (by linarith : (∑ k ∈ V, w k) + w i - 1 ≤ 0),
      max_eq_right (by linarith : (∑ k ∈ V, w k) - 1 ≤ 0)]
  rw [fzero,zero_add,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hbase := (mem_filter.mp hj).2
  rw [below_lowerBases T hbase,pair,context,mean_union _ _ (context_disjoint T hbase)]
  congr 1
  apply congrArg (mean (labelsBelow T j) w)
  funext x
  rw [← mean_sub]
  congr 1
  funext z
  simp only [crossingLength,add_assoc]

def survives (T : Finset Label) (i j : Label) : Prop :=
  ¬ T ⊆ insert i (insert j (context T i j))

instance (T : Finset Label) (i j : Label) : Decidable (survives T i j) :=
  inferInstanceAs (Decidable (¬ T ⊆ insert i (insert j (context T i j))))

noncomputable def retained (T : Finset Label) (w : Label → ℝ) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ lowerBases T i, if survives T i j then pair T w i j else 0

private lemma tops {T : Finset Label} {i j : Label} (hj : j ∈ lowerBases T i)
    (bad : ¬ survives T i j) :
    (∀ k ∈ T, k ≤ i) ∧ (∀ k ∈ lowerBases T i, k ≤ j) := by
  have sub : T ⊆ insert i (insert j (context T i j)) := not_not.mp bad
  have hji := (mem_filter.mp hj).2
  have bound (k) (hk : k ∈ context T i j) :
      k < j ∨ (base k = base i ∧ level k < level i) := by
    rcases mem_union.mp hk with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  constructor
  · intro k hk
    rcases mem_insert.mp (sub hk) with rfl | hk'
    · rfl
    rcases mem_insert.mp hk' with rfl | hk'
    · exact ((lex_iff _ _).mpr (Or.inl hji)).le
    rcases bound k hk' with h | h
    · exact (h.trans ((lex_iff _ _).mpr (Or.inl hji))).le
    · exact ((lex_iff _ _).mpr (Or.inr h)).le
  · intro k hk
    obtain ⟨ht,hki⟩ := mem_filter.mp hk
    rcases mem_insert.mp (sub ht) with rfl | hk'
    · omega
    rcases mem_insert.mp hk' with rfl | hk'
    · rfl
    rcases bound k hk' with h | h
    · exact h.le
    · omega

private lemma unique_loss {T : Finset Label} {i j p q : Label} (hi : i ∈ T)
    (hj : j ∈ lowerBases T i) (hp : p ∈ T) (hq : q ∈ lowerBases T p)
    (ha : ¬ survives T i j) (hb : ¬ survives T p q) : i = p ∧ j = q := by
  obtain ⟨a,b⟩ := tops hj ha
  obtain ⟨c,d⟩ := tops hq hb
  obtain rfl := le_antisymm (c i hi) (a p hp)
  exact ⟨rfl,le_antisymm (d j hj) (b q hq)⟩

/-- It suffices to transport all terms with a spare upper prime level. -/
theorem retained_lower (T : Finset Label) (w : Label → ℝ) (hn : ∀ i ∈ T, 0 ≤ w i)
    (hw : ∀ i ∈ T, (∑ k ∈ T.filter (fun k ↦ base k = base i), w k) ≤ 1) :
    max ((∑ k ∈ T, w k)-2) 0 ≤ retained T w := by
  classical
  have nonneg : 0 ≤ retained T w := by
    apply sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ ?_
    split
    · exact pair_nonneg T w (hn i hi) (hn j (mem_filter.mp hj).1)
    · rfl
  apply max_le _ nonneg
  have whole := expand_pairs T w hn hw
  by_cases loss : ∃ i ∈ T, ∃ j ∈ lowerBases T i, ¬ survives T i j
  · obtain ⟨p,hp,q,hq,hbad⟩ := loss
    have hqp := (mem_filter.mp hq).2
    have all : insert p (insert q (context T p q)) = T := by
      apply Subset.antisymm _ (not_not.mp hbad)
      exact insert_subset hp (insert_subset (mem_filter.mp hq).1
        (union_subset (filter_subset ..) (filter_subset ..)))
    have hq' : q ∉ context T p q := by
      intro h
      rcases mem_union.mp h with h | h
      · exact (lt_irrefl q) (mem_filter.mp h).2
      · exact hqp.ne (mem_filter.mp h).2.1
    have hp' : p ∉ insert q (context T p q) := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · omega
      rcases mem_union.mp h with h | h
      · have hl := (lex_iff p q).mp (mem_filter.mp h).2
        omega
      · exact (Nat.lt_irrefl _) (mem_filter.mp h).2.2
    have one (i) (hi : i ∈ T) (j) (hj : j ∈ lowerBases T i) : pair T w i j =
        (if survives T i j then pair T w i j else 0) +
        (if i=p then (if j=q then pair T w p q else 0) else 0) := by
      by_cases hs : survives T i j
      · by_cases hi' : i=p
        · subst i
          have hj' : j ≠ q := fun e ↦ hbad (e ▸ hs)
          simp [hs,hj']
        · simp [hs,hi']
      · obtain ⟨rfl,rfl⟩ := unique_loss hi hj hp hq hs hbad
        simp [hs]
    have counted := sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ one i hi j hj
    simp_rw [sum_add_distrib] at counted
    have total : 2 * mean T w hinge = retained T w + pair T w p q := by
      rw [whole]
      simpa [retained,hp,hq] using counted
    have bound := mean_lower_two (context T p q) w hp' hq'
    rw [all] at bound
    change _ ≤ 2*mean T w hinge - pair T w p q at bound
    linarith
  · have all (i) (hi : i ∈ T) (j) (hj : j ∈ lowerBases T i) : survives T i j :=
      not_not.mp fun h ↦ loss ⟨i,hi,j,hj,h⟩
    have total : 2*mean T w hinge = retained T w := whole.trans
      (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ (ite_eq_left (all i hi j hj)).symm)
    have lower := mean_mono T w (f := fun x : ℝ ↦ x+(-1)) (g := hinge)
      (fun x ↦ by unfold hinge; grind)
    rw [mean_affine] at lower
    linarith

end ErdosSuranyi708.ValuationEnvelope

namespace ErdosSuranyi708.ValuationEnvelope
open _root_.Finset FairEnvelope

def mkLevel (p j : ℕ) : Label := toLex (p,j)

@[simp] theorem base_mk (p j : ℕ) : base (mkLevel p j) = p := rfl
@[simp] theorem level_mk (p j : ℕ) : level (mkLevel p j) = j := rfl
@[simp] theorem mk_base_level (i : Label) : mkLevel (base i) (level i) = i := rfl

private theorem level_inj (p : ℕ) : Function.Injective (mkLevel p) :=
  fun _ _ h ↦ congrArg level h

def levels (P : Finset ℕ) (e : ℕ → ℕ) : Finset Label :=
  P.biUnion fun p ↦ (Icc 1 (e p)).image (mkLevel p)

@[simp] theorem mem_levels {P : Finset ℕ} {e : ℕ → ℕ} {i : Label} :
    i ∈ levels P e ↔ base i ∈ P ∧ 0 < level i ∧ level i ≤ e (base i) := by
  constructor
  · intro hi
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hi
    obtain ⟨j,hI,rfl⟩ := mem_image.mp hj
    exact ⟨hp,(mem_Icc.mp hI).1,(mem_Icc.mp hI).2⟩
  · rintro ⟨hp,hj,he⟩
    exact mem_biUnion.mpr ⟨base i,hp,mem_image.mpr ⟨level i,mem_Icc.mpr ⟨hj,he⟩,rfl⟩⟩

theorem sum_levels {β : Type*} [AddCommMonoid β] (P : Finset ℕ) (e : ℕ → ℕ) (v : Label → β) :
    (∑ i ∈ levels P e, v i) = ∑ p ∈ P, ∑ j ∈ Icc 1 (e p), v (mkLevel p j) := by
  unfold levels
  rw [sum_biUnion]
  · exact sum_congr rfl fun p _ ↦ sum_image (level_inj p).injOn
  · intro p _ q _ hpq
    refine disjoint_left.mpr ?_
    intro i hp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    obtain ⟨k,_,eq⟩ := mem_image.mp hq
    exact hpq (congrArg base eq).symm

theorem card_levels (P : Finset ℕ) (e : ℕ → ℕ) :
    (levels P e).card = ∑ p ∈ P, e p := by
  simpa using sum_levels P e (fun _ ↦ (1:ℕ))

private theorem same_set (P : Finset ℕ) (e : ℕ → ℕ) {i : Label} (hi : i ∈ levels P e) :
    sameBelow (levels P e) i = (Icc 1 (level i-1)).image (mkLevel (base i)) := by
  obtain ⟨hp,hj,he⟩ := mem_levels.mp hi
  ext k
  constructor
  · intro hk
    obtain ⟨hk,eq,hl⟩ := mem_filter.mp hk
    refine mem_image.mpr ⟨level k, mem_Icc.mpr ⟨(mem_levels.mp hk).2.1,by omega⟩,?_⟩
    rw [←eq,mk_base_level]
  · intro hk
    obtain ⟨j,h,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_levels.mpr ⟨hp,h1,by simp; omega⟩,rfl,by simp; omega⟩

theorem card_context (P : Finset ℕ) (e : ℕ → ℕ) {i j : Label}
    (hi : i ∈ levels P e) (hj : j ∈ lowerBases (levels P e) i) :
    (context (levels P e) i j).card = (∑ r ∈ P.filter (· < base j), e r) +
      (level j-1) + (level i-1) := by
  obtain ⟨hj',hji⟩ := mem_filter.mp hj
  have he : lowerBases (levels P e) j = levels (P.filter (· < base j)) e := by
    ext k
    simp only [lowerBases,mem_filter,mem_levels]
    tauto
  have hs (a) (ha : a ∈ levels P e) : (sameBelow (levels P e) a).card = level a-1 := by
    rw [same_set P e ha,card_image_of_injective _ (level_inj _)]
    simp
  unfold context
  rw [card_union_of_disjoint (context_disjoint _ hji), below_split (levels P e) j,
    card_union_of_disjoint (below_disjoint ..),he,card_levels,hs _ hi,hs _ hj']

noncomputable def capped (w : ℕ → ℝ) (p j : ℕ) : ℝ := min 1 ((j:ℝ)*w p)
noncomputable def price (w : ℕ → ℝ) (i : Label) : ℝ :=
  capped w (base i) (level i) - capped w (base i) (level i-1)

theorem telescope_price (w : ℕ → ℝ) (p n : ℕ) :
    (∑ j ∈ Icc 1 n, price w (mkLevel p j)) = capped w p n := by
  induction n with
  | zero => norm_num [capped]
  | succ n ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),ih]
    simp [price]

theorem sum_prices (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ levels P e, price w i) = ∑ p ∈ P, capped w p (e p) := by
  rw [sum_levels]
  exact sum_congr rfl fun p _ ↦ telescope_price w p _

theorem price_bounds (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    {i : Label} (hi : i ∈ levels P e) : 0 ≤ price w i ∧ price w i ≤ 1 := by
  have hp := hw _ (mem_levels.mp hi).1
  have le : ((level i-1:ℕ):ℝ)*w (base i) ≤ (level i:ℝ)*w (base i) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (level i) 1) hp
  unfold price capped
  exact ⟨sub_nonneg.mpr (min_le_min_left _ le),by
    have hn : 0 ≤ ((level i-1:ℕ):ℝ)*w (base i) := mul_nonneg (Nat.cast_nonneg _) hp
    grind⟩

theorem base_prices (P : Finset ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) {i : Label}
    (hi : i ∈ levels P e) :
    (∑ k ∈ (levels P e).filter (fun k ↦ base k = base i), price w k) ≤ 1 := by
  have he : (levels P e).filter (fun k ↦ base k = base i) = levels {base i} e := by
    ext k
    simp only [mem_filter,mem_levels,mem_singleton]
    have hp := (mem_levels.mp hi).1
    constructor
    · rintro ⟨⟨_,l,u⟩,b⟩
      exact ⟨b,l,u⟩
    · rintro ⟨b,l,u⟩
      exact ⟨⟨b ▸ hp,l,u⟩,b⟩
  rw [he,sum_prices,sum_singleton]
  exact min_le_left ..

def required (i j : Label) (V : Finset Label) := insert i (insert j V)
def needed (R : Finset Label) (p : ℕ) := R.sup (fun l ↦ if base l=p then level l else 0)
def dividesAt (R : Finset Label) (t : ℕ) : Prop := ∀ l ∈ R, level l ≤ t.factorization (base l)
theorem required_dvd (P : Finset ℕ) (R : Finset Label) {t : ℕ}
    (hp : ∀ r ∈ P, r.Prime) (hR : ∀ l ∈ R, base l ∈ P) (ht : 0 < t) :
    dividesAt R t ↔ bucketDivisor P (needed R) ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (bucketDivisor_pos _ hp).ne' ht.ne']
  constructor
  · intro h p
    rw [bucketDivisor_factorization _ hp]
    split
    · apply Finset.sup_le
      intro l hl
      split
      · rename_i e
        exact e ▸ h l hl
      · omega
    · omega
  · intro h l hl
    have hh := h (base l)
    rw [bucketDivisor_factorization _ hp,ite_eq_left (hR l hl)] at hh
    exact (show level l ≤ needed R (base l) by
      simpa [needed] using le_sup (f := fun k ↦ if base k=base l then level k else 0) hl).trans hh

end ErdosSuranyi708.ValuationEnvelope

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Reduction.lean` -/

section
set_option warningAsError true
/-! How many multiples of a fixed integer lie in an interval of a given length. -/

namespace ErdosSuranyi708
open _root_.Finset

/-- Every interval of `M` positive integers contains at least `⌊M / d⌋` multiples of `d`. -/
theorem window_multiples_lower (x M d : ℕ) :
    M / d ≤ ((window x M).filter (d ∣ ·)).card := by
  have eq : (window x M).filter (d ∣ ·) =
      ((Ioc 0 (x + M)).filter (d ∣ ·)) \ ((Ioc 0 x).filter (d ∣ ·)) := by
    ext n
    simp only [window, mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [eq, card_sdiff_of_subset, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]
  · have := Nat.div_add_div_le_add_div (x := x) (y := M) (z := d)
    omega
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn ⊢
    omega

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Scores.lean` -/

section
set_option warningAsError true
/-! Valuation scores, and the transport of the excess of a score above one. -/

namespace ErdosSuranyi708
open _root_.Finset

def valuationScore (P : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ P, w p * (a.factorization p : ℝ)

def cappedScore (P : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ P, min 1 (w p * (a.factorization p : ℝ))

/-- For one prime, match every source to a distinct site of at least the same
valuation. This is the nested-family case of Hall's theorem, as used by Chen. -/
theorem valuation_transport {A : Finset ℕ} {x M p : ℕ}
    (hA : A ⊆ window 0 M) (hp : p.Prime) (g : ℕ → ℝ)
    (hg : Monotone g) (h0 : ∀ j, 0 ≤ g j) :
    ∑ a ∈ A, g (a.factorization p) ≤ ∑ b ∈ window x M, g (b.factorization p) := by
  classical
  let t (a : A) := (window x M).filter (p ^ (a.val.factorization p) ∣ ·)
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun a : A ↦ a.val.factorization p) hs
      let q := p ^ (a.val.factorization p)
      have hi : s.image Subtype.val ⊆ (window 0 M).filter (q ∣ ·) := by
        intro b hb
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
        have hn := (mem_Ioc.mp (hA j.property)).1
        exact mem_filter.mpr ⟨hA j.property,
          (hp.pow_dvd_iff_le_factorization hn.ne').mpr (hmin j hj)⟩
      calc
        s.card = (s.image Subtype.val).card := (card_image_of_injective s Subtype.val_injective).symm
        _ ≤ ((window 0 M).filter (q ∣ ·)).card := card_le_card hi
        _ = M / q := by simp [window, Nat.Ioc_filter_dvd_card_eq_div]
        _ ≤ ((window x M).filter (q ∣ ·)).card := window_multiples_lower x M q
        _ ≤ (s.biUnion t).card := card_le_card fun b hb ↦ mem_biUnion.mpr ⟨a, ha, hb⟩
    · simp [not_nonempty_iff_eq_empty.mp hs])
  have hpair (a : A) := mem_filter.mp (hmem a)
  rw [← sum_coe_sort A (fun a : ℕ ↦ g (a.factorization p))]
  calc
    _ ≤ ∑ a : A, g ((f a).factorization p) := sum_le_sum fun a _ ↦ hg
      ((hp.pow_dvd_iff_le_factorization (by have := (mem_Ioc.mp (hpair a).1).1; omega)).mp (hpair a).2)
    _ = ∑ b ∈ univ.image f, g (b.factorization p) := by rw [sum_image hf.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro b hb; obtain ⟨a, _, rfl⟩ := mem_image.mp hb; exact (hpair a).1) (fun b _ _ ↦ h0 _)

private lemma cap_hinge (P : Finset ℕ) (v : ℕ → ℝ) (hn : ∀ p ∈ P, 0 ≤ v p) :
    max ((∑ p ∈ P, v p) - 1) 0 =
    (∑ p ∈ P, max (v p - 1) 0) + max ((∑ p ∈ P, min 1 (v p)) - 1) 0 := by
  have hsplit : ∑ p ∈ P, v p = (∑ p ∈ P, max (v p - 1) 0) + ∑ p ∈ P, min 1 (v p) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by rcases le_total 1 (v p) with h|h <;> simp [h]
  by_cases hbig : ∃ p ∈ P, 1 ≤ v p
  · obtain ⟨p, hp, hv⟩ := hbig
    have h1 : 1 ≤ ∑ p ∈ P, min 1 (v p) :=
      by simpa only [min_eq_left hv] using
        (single_le_sum (fun j hj ↦ le_min zero_le_one (hn j hj)) hp)
    have h2 : 0 ≤ ∑ p ∈ P, max (v p - 1) 0 := sum_nonneg fun _ _ ↦ le_max_right _ _
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · have hzero : (∑ p ∈ P, max (v p - 1) 0) = 0 :=
      sum_eq_zero fun p hp ↦ max_eq_right (by have := not_exists.mp hbig p; grind)
    rw [hzero, zero_add] at hsplit ⊢
    rw [hsplit]

/-- Cap each prime's score at one. All excess is transported prime by prime. -/
theorem cap_transfer {A P : Finset ℕ} {x M : ℕ} (hA : A ⊆ window 0 M)
    (hp : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ a ∈ A, valuationScore P w a) - ∑ b ∈ window x M, max (valuationScore P w b - 1) 0 ≤
    (∑ a ∈ A, cappedScore P w a) - ∑ b ∈ window x M, max (cappedScore P w b - 1) 0 := by
  let excess (p a : ℕ) := max (w p * (a.factorization p : ℝ) - 1) 0
  have cancel : (∑ a ∈ A, ∑ p ∈ P, excess p a) ≤ ∑ b ∈ window x M, ∑ p ∈ P, excess p b := by
    rw [sum_comm, sum_comm (s := window x M)]
    apply sum_le_sum
    intro p h
    exact valuation_transport hA (hp p h) (fun j ↦ max (w p * j - 1) 0)
      (fun i j hij ↦ max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hij) (hw p h)) _) le_rfl) (fun _ ↦ le_max_right _ _)
  have hsource (a : ℕ) : valuationScore P w a = cappedScore P w a + ∑ p ∈ P, excess p a := by
    unfold valuationScore cappedScore excess
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    grind
  have htarget (b : ℕ) : max (valuationScore P w b - 1) 0 =
      (∑ p ∈ P, excess p b) + max (cappedScore P w b - 1) 0 :=
    cap_hinge P _ fun p h ↦ mul_nonneg (hw p h) (Nat.cast_nonneg _)
  simp_rw [htarget, hsource, sum_add_distrib]
  linarith

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Envelope.lean` -/

section
set_option warningAsError true
/-! Comparing a translated interval with the initial segment. -/

namespace ErdosSuranyi708.ValuationEnvelope
open _root_.Finset

def GeometricTransfer : Prop :=
  ∀ (S : Finset ℕ) (y x L : ℕ), (∀ p ∈ S, p.Prime ∧ p ≤ y) → 0 < L →
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y), GeometricSieve.weight S t) ≤
      ∑ t ∈ window x L, GeometricSieve.weight S t

theorem weighted_multiples (geo : GeometricTransfer) (S : Finset ℕ) (y x M d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ y) (keep : ℕ → Prop) [DecidablePred keep]
    (hk : ∀ t ∈ window 0 M, keep t → d ∣ t → ¬∀ p ∈ (t/d).primeFactors, p ≤ y) :
    (∑ t ∈ window 0 M, if keep t then (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) ≤
      ∑ t ∈ window x M, if d ∣ t then GeometricSieve.weight S (t/d) else 0 := by
  let rough (j : ℕ) : Prop := ¬∀ p ∈ j.primeFactors, p ≤ y
  let : DecidablePred rough := fun j ↦ inferInstanceAs (Decidable (¬∀ p ∈ j.primeFactors, p ≤ y))
  have source : (∑ t ∈ window 0 M, if keep t then (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) ≤
      ∑ t ∈ window 0 M, if d ∣ t then (if rough (t/d) then GeometricSieve.weight S (t/d) else 0) else 0 := by
    refine sum_le_sum fun t ht ↦ ?_
    by_cases h : keep t
    · by_cases hdt : d ∣ t
      · have hr : rough (t/d) := hk t ht h hdt
        simp only [h,hdt,hr,ite_true,le_refl]
      · simp [h,hdt]
    · by_cases hdt : d ∣ t <;> simp [h,hdt]
      split <;> first | exact pow_nonneg (by norm_num) _ | rfl
  rw [GeometricSieve.mass_quotients (fun t ↦ if rough t then GeometricSieve.weight S t else 0) _ _ hd] at source
  simp only [Nat.zero_div,zero_add,tsub_zero] at source
  rw [GeometricSieve.mass_quotients (GeometricSieve.weight S) x M hd]
  refine source.trans ?_
  have hL : M/d ≤ (x+M)/d-x/d := by
    have := Nat.div_add_div_le_add_div (x := x) (y := M) (z := d)
    omega
  have hsub : window (x/d) (M/d) ⊆ window (x/d) ((x+M)/d-x/d) := fun j hj ↦
    mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans (Nat.add_le_add_left hL _)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ pow_nonneg (by norm_num) _))
  unfold GeometricSieve.mass
  rw [←sum_filter]
  by_cases h : 0 < M/d
  · exact geo S y (x/d) (M/d) hs h
  · simp [Nat.eq_zero_of_not_pos h,window]

end ErdosSuranyi708.ValuationEnvelope

namespace ErdosSuranyi708.ValuationEnvelope
open _root_.Finset FairEnvelope

private lemma level_ext {i j : Label} (h : base i = base j) (l : level i = level j) : i = j := by
  rw [← mk_base_level i, ← mk_base_level j,h,l]

private lemma rough_quotient (P : Finset ℕ) (H : ℕ → ℕ) (t : ℕ)
    (hp : ∀ r ∈ P, r.Prime) (ht : 0 < t)
    {i j : Label} {V : Finset Label} (hi : i ∈ levels P H)
    (hj : j ∈ lowerBases (levels P H) i) (hV : V ⊆ context (levels P H) i j)
    (hdt : bucketDivisor P (needed (required i j V)) ∣ t)
    (hk : survives (levels P t.factorization) i j) :
    ¬∀ r ∈ (t / bucketDivisor P (needed (required i j V))).primeFactors, r ≤ base j - 1 := by
  set R := required i j V
  set d := bucketDivisor P (needed R)
  have hd : 0 < d := bucketDivisor_pos _ hp
  obtain ⟨k,hkT,hn⟩ := not_subset.mp hk
  have hKi : k ≠ i := fun h ↦ hn (mem_insert.mpr (Or.inl h))
  have hKj : k ≠ j := fun h ↦ hn (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h))))
  have hnc : k ∉ context (levels P t.factorization) i j := fun h ↦
    hn (mem_insert_of_mem (mem_insert_of_mem h))
  have hkl : ¬ k < j := fun h ↦ hnc (mem_union_left _ (mem_filter.mpr ⟨hkT,h⟩))
  have hks : ¬ (base k = base i ∧ level k < level i) := fun h ↦
    hnc (mem_union_right _ (mem_filter.mpr ⟨hkT,h⟩))
  have hji := (mem_filter.mp hj).2
  have hJ : base j ≤ base k := le_of_not_gt (fun h ↦ hkl ((lex_iff _ _).mpr (Or.inl h)))
  have hIrank (be : base k = base i) : level i < level k := by
    have hne : level k ≠ level i := fun e ↦ hKi (level_ext be e)
    have h' : ¬ level k < level i := fun h ↦ hks ⟨be,h⟩
    omega
  have hJrank (be : base k = base j) : level j < level k := by
    have hne : level k ≠ level j := fun e ↦ hKj (level_ext be e)
    have h' : ¬level k < level j := fun h ↦ hkl ((lex_iff _ _).mpr (Or.inr ⟨be,h⟩))
    omega
  have hR (l) (hl : l ∈ R) (hb : base l = base k) : level l < level k := by
    rcases mem_insert.mp hl with rfl | hl
    · exact hIrank hb.symm
    rcases mem_insert.mp hl with rfl | hl
    · exact hJrank hb.symm
    rcases mem_union.mp (hV hl) with h | h
    · have bl := (lex_iff l j).mp (mem_filter.mp h).2
      have be : base k = base j := by omega
      have bound := hJrank be
      omega
    · obtain ⟨be,bl⟩ := (mem_filter.mp h).2
      exact bl.trans (hIrank (hb.symm.trans be))
  obtain ⟨hkp,hkpos,hkt⟩ := mem_levels.mp hkT
  have hdlev : needed R (base k) ≤ level k-1 := by
    apply Finset.sup_le
    intro l hl
    split
    · rename_i hb
      exact Nat.le_sub_one_of_lt (hR l hl hb)
    · omega
  have hdiv : 0 < t/d := Nat.div_pos (Nat.le_of_dvd ht hdt) hd
  have he : t.factorization (base k) = d.factorization (base k) + (t/d).factorization (base k) := by
    conv_lhs => rw [←Nat.mul_div_cancel' hdt]
    rw [Nat.factorization_mul hd.ne' hdiv.ne', Finsupp.add_apply]
  have hdv : d.factorization (base k) = needed R (base k) := by
    rw [bucketDivisor_factorization _ hp,ite_eq_left hkp]
  have hpos : 0 < (t/d).factorization (base k) := by omega
  have hmem : base k ∈ (t/d).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact hpos.ne'
  have hbase : 0 < base j := (hp _ (mem_levels.mp (mem_filter.mp hj).1).1).pos
  intro smooth
  have := smooth (base k) hmem
  omega

private noncomputable def seedSum (U : Finset Label) (f : Label → Label → Finset Label → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ lowerBases U i, ∑ V ∈ (context U i j).powerset, f i j V

private lemma commute (U : Finset Label) (I : Finset ℕ) (f : ℕ → Label → Label → Finset Label → ℝ) :
    (∑ t ∈ I, seedSum U (f t)) = seedSum U (fun i j V ↦ ∑ t ∈ I, f t i j V) := by
  unfold seedSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_comm

private lemma context_mem {T U : Finset Label} (hs : T ⊆ U) (i j l : Label) :
    l ∈ context T i j ↔ l ∈ context U i j ∧ l ∈ T := by
  simp only [context,labelsBelow,sameBelow,mem_filter,mem_union]
  tauto

private lemma project (T U : Finset Label) (hs : T ⊆ U) (f : Label → Label → Finset Label → ℝ) :
    seedSum U (fun i j V ↦ if required i j V ⊆ T then f i j V else 0) = seedSum T f := by
  classical
  unfold seedSum
  symm
  refine sum_subset_zero_on_sdiff hs ?_ ?_
  · intro i hi
    obtain ⟨_,hn⟩ := mem_sdiff.mp hi
    exact sum_eq_zero fun j _ ↦ sum_eq_zero fun V _ ↦ by
      simp [required,insert_subset_iff,hn]
  · intro i hi
    have sub : lowerBases T i ⊆ lowerBases U i := fun j hj ↦
      mem_filter.mpr ⟨hs (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    refine sum_subset_zero_on_sdiff sub ?_ ?_
    · intro j hj
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
      have hjT : j ∉ T := fun h ↦ hn (mem_filter.mpr ⟨h,(mem_filter.mp hu).2⟩)
      exact sum_eq_zero fun V _ ↦ by simp [required,insert_subset_iff,hjT]
    · intro j hj
      have hjT := (mem_filter.mp hj).1
      have subV : (context T i j).powerset ⊆ (context U i j).powerset :=
        powerset_mono.mpr fun l hl ↦ ((context_mem hs i j l).mp hl).1
      refine sum_subset_zero_on_sdiff subV ?_ ?_
      · intro V hV
        obtain ⟨hU,hT⟩ := mem_sdiff.mp hV
        have hn : ¬ required i j V ⊆ T := by
          intro h
          apply hT
          refine mem_powerset.mpr fun l hl ↦ (context_mem hs i j l).mpr
            ⟨mem_powerset.mp hU hl,h (mem_insert_of_mem (mem_insert_of_mem hl))⟩
        simp [hn]
      · intro V hV
        have hv : V ⊆ T := fun l hl ↦ ((context_mem hs i j l).mp (mem_powerset.mp hV hl)).2
        simp [required,insert_subset_iff,hi,hjT,hv]

private noncomputable def raw (P : Finset ℕ) (w : Label → ℝ) (t : ℕ) (i j : Label) (V : Finset Label) : ℝ :=
  if required i j V ⊆ levels P t.factorization then
    ((1/2:ℝ) * (1/2:ℝ)^(context (levels P t.factorization) i j).card) *
      crossingLength (∑ l ∈ V, w l) (w i) (w j) else 0

private lemma at_site (P : Finset ℕ) (w : Label → ℝ) (t : ℕ) (U : Finset Label)
    (hs : levels P t.factorization ⊆ U) (c : Label → Label → ℝ) :
    seedSum U (fun i j V ↦ c i j * raw P w t i j V) =
      ∑ i ∈ levels P t.factorization, ∑ j ∈ lowerBases (levels P t.factorization) i,
        c i j * pair (levels P t.factorization) w i j := by
  simp only [raw,mul_ite,mul_zero]
  rw [project _ _ hs]
  unfold seedSum
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold pair mean
  simp only [mul_assoc,mul_sum]

private theorem seed_le (geo : GeometricTransfer) (P : Finset ℕ) (H : ℕ → ℕ) (w : Label → ℝ)
    (hp : ∀ r ∈ P, r.Prime) (hw : ∀ l ∈ levels P H, 0 ≤ w l) (x M : ℕ)
    {i j : Label} {V : Finset Label} (hi : i ∈ levels P H) (hj : j ∈ lowerBases (levels P H) i)
    (hV : V ∈ (context (levels P H) i j).powerset) :
    (∑ t ∈ window 0 M, if survives (levels P t.factorization) i j then raw P w t i j V else 0) ≤
      ∑ t ∈ window x M, raw P w t i j V := by
  let R := required i j V
  let S := P.filter (· < base j)
  let d := bucketDivisor P (needed R)
  have hd : 0 < d := bucketDivisor_pos _ hp
  have jT := (mem_filter.mp hj).1
  have hji := (mem_filter.mp hj).2
  have hVS := mem_powerset.mp hV
  have hRT : R ⊆ levels P H := insert_subset hi (insert_subset jT
    (hVS.trans (union_subset (filter_subset ..) (filter_subset ..))))
  have hRP : ∀ l ∈ R, base l ∈ P := fun l hl ↦ (mem_levels.mp (hRT hl)).1
  have present (t : ℕ) (ht : 0 < t) : R ⊆ levels P t.factorization ↔ d ∣ t := by
    rw [← required_dvd P R hp hRP ht]
    exact ⟨fun h l hl ↦ (mem_levels.mp (h hl)).2.2,fun h l hl ↦
      mem_levels.mpr ⟨hRP l hl,(mem_levels.mp (hRT hl)).2.1,h l hl⟩⟩
  let A := (∑ r ∈ S, d.factorization r)+(level j-1)+(level i-1)
  let c := ((1/2:ℝ)*(1/2:ℝ)^A)*crossingLength (∑ l ∈ V, w l) (w i) (w j)
  have cn : 0 ≤ c := mul_nonneg (by positivity) (crossingLength_nonneg (hw i hi) (hw j jT))
  have weight_at (t : ℕ) (ht : 0 < t) :
      raw P w t i j V = c * (if d ∣ t then GeometricSieve.weight S (t/d) else 0) := by
    change (if R ⊆ levels P t.factorization then _ else 0) = _
    by_cases hdt : d ∣ t
    · have hsub := (present t ht).mpr hdt
      simp only [hdt,hsub,ite_true]
      have hiT := hsub (mem_insert_self ..)
      have hjT := hsub (mem_insert_of_mem (mem_insert_self ..))
      have hdiv : 0 < t/d := Nat.div_pos (Nat.le_of_dvd ht hdt) hd
      have split_sum : (∑ r ∈ S, t.factorization r) =
          (∑ r ∈ S, d.factorization r) + ∑ r ∈ S, (t/d).factorization r := by
        rw [←sum_add_distrib]
        refine sum_congr rfl fun r _ ↦ ?_
        conv_lhs => rw [←Nat.mul_div_cancel' hdt]
        rw [Nat.factorization_mul hd.ne' hdiv.ne', Finsupp.add_apply]
      have hcard : (context (levels P t.factorization) i j).card =
          A + ∑ r ∈ S, (t/d).factorization r := by
        have he := card_context P t.factorization hiT (mem_filter.mpr ⟨hjT,hji⟩)
        change _ = (∑ r ∈ S, t.factorization r) + _ + _ at he
        dsimp only [A]
        omega
      rw [hcard,pow_add]
      unfold GeometricSieve.weight
      dsimp only [c]
      ring
    · have hn := (present t ht).not.mpr hdt
      simp [hdt,hn]
  have he := weighted_multiples geo S (base j-1) x M d hd (fun r hr ↦
    ⟨hp r (mem_filter.mp hr).1,Nat.le_sub_one_of_lt (mem_filter.mp hr).2⟩)
    (fun t ↦ survives (levels P t.factorization) i j) (fun t ht hsp hdt ↦
      rough_quotient P H t hp (mem_Ioc.mp ht).1 hi hj hVS hdt hsp)
  have scaled := mul_le_mul_of_nonneg_left he cn
  rw [mul_sum,mul_sum] at scaled
  have source (t) (ht : t ∈ window 0 M) :
      (if survives (levels P t.factorization) i j then raw P w t i j V else 0) =
        c * (if survives (levels P t.factorization) i j then
            (if d ∣ t then GeometricSieve.weight S (t/d) else 0) else 0) := by
    by_cases h : survives (levels P t.factorization) i j <;> simp [h,weight_at t (mem_Ioc.mp ht).1]
  rwa [sum_congr rfl source,sum_congr rfl (fun t (ht : t ∈ window x M) ↦
    weight_at t (by have := (mem_Ioc.mp ht).1; omega))]

noncomputable def retainedValue (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  2 * mean (levels P t.factorization) (price w) hinge

private theorem score_eq (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ levels P t.factorization, price w i) = cappedScore P w t := by
  simp [sum_prices,capped,cappedScore,mul_comm]

theorem score_transfer (geo : GeometricTransfer) (P : Finset ℕ) (w : ℕ → ℝ)
    (x M : ℕ) (hp : ∀ r ∈ P, r.Prime) (hw : ∀ r ∈ P, 0 ≤ w r) :
    (∑ t ∈ window 0 M, max (cappedScore P w t-2) 0) ≤
      ∑ t ∈ window x M, retainedValue P w t := by
  let I := window 0 M ∪ window x M
  let H (r : ℕ) := I.sup fun t ↦ t.factorization r
  let U := levels P H
  let T (t : ℕ) := levels P t.factorization
  have sub (t) (ht : t ∈ I) : T t ⊆ U := by
    intro i hi
    obtain ⟨hr,hp',h'⟩ := mem_levels.mp hi
    exact mem_levels.mpr ⟨hr,hp',h'.trans (le_sup (f := fun t : ℕ ↦ t.factorization (base i)) ht)⟩
  have source (t) (ht : t ∈ window 0 M) : retained (T t) (price w) = seedSum U
      (fun i j V ↦ if survives (T t) i j then raw P (price w) t i j V else 0) := by
    have h := at_site P (price w) t U (sub t (mem_union_left _ ht))
      (fun i j ↦ if survives (T t) i j then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at h
    exact h.symm
  have target (t) (ht : t ∈ window x M) : retainedValue P w t =
      seedSum U (fun i j V ↦ raw P (price w) t i j V) := by
    have h := at_site P (price w) t U (sub t (mem_union_right _ ht)) (fun _ _ ↦ 1)
    simp only [one_mul] at h
    exact (expand_pairs (T t) (price w) (fun i hi ↦ (price_bounds P _ w hw hi).1)
      (fun _ hi ↦ base_prices P _ w hi)).trans h.symm
  have source_le (t) : max (cappedScore P w t-2) 0 ≤ retained (T t) (price w) := by
    rw [←score_eq]
    exact retained_lower (T t) (price w) (fun i hi ↦ (price_bounds P _ w hw hi).1)
      (fun _ hi ↦ base_prices P _ w hi)
  refine (sum_le_sum fun t (_ : t ∈ window 0 M) ↦ source_le t).trans ?_
  rw [sum_congr rfl source,sum_congr rfl target,commute,commute]
  exact sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ sum_le_sum fun V hV ↦
    seed_le geo P H (price w) hp (fun l hl ↦ (price_bounds P H w hw hl).1) x M hi hj hV

theorem target_bonus (P : Finset ℕ) (w : ℕ → ℝ) (t : ℕ) (hw : ∀ r ∈ P, 0 ≤ w r) :
    min 1 (hinge (cappedScore P w t)) ≤
      2 * (hinge (cappedScore P w t) - retainedValue P w t) := by
  rw [←score_eq]
  exact sharp_chord _ _ (fun i hi ↦ price_bounds P _ w hw hi)

theorem sharpened_hinge_of_sieve (geo : GeometricTransfer) (P : Finset ℕ) (w : ℕ → ℝ)
    (x M : ℕ) (hp : ∀ r ∈ P, r.Prime) (hw : ∀ r ∈ P, 0 ≤ w r) :
    (∑ t ∈ window 0 M, max (cappedScore P w t-2) 0) ≤
      ∑ t ∈ window x M, (hinge (cappedScore P w t) - min 1 (hinge (cappedScore P w t))/2) := by
  refine (score_transfer geo P w x M hp hw).trans (sum_le_sum fun t _ ↦ ?_)
  linarith [target_bonus P w t hw]

end ErdosSuranyi708.ValuationEnvelope

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Factorial.lean` -/

section
set_option warningAsError true
/-! Integral bounds for the logarithm of a factorial. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private theorem adjacent_log {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * (log (n+1) - log n) ≤ 1 ∧
      1 ≤ ((n:ℝ)+1) * (log (n+1) - log n) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (0:ℝ) < n+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos h' h)
  have h₂ := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h'.ne' h.ne'] at h₁
  rw [log_div h.ne' h'.ne'] at h₂
  constructor
  · have := (mul_le_mul_of_nonneg_right h₁ h.le)
    field_simp [h.ne'] at this
    linarith
  · have := (mul_le_mul_of_nonneg_right h₂ h'.le)
    field_simp [h'.ne'] at this
    linarith

/-- Integral bounds for the logarithm of a factorial. -/
theorem log_factorial_bounds (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*log n-n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n:ℝ)*log n-n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨lo,hi⟩ := adjacent_log hn
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) (by positivity)]
    constructor <;> nlinarith [ih.1, ih.2]

/-- Replacing a quotient by its integer part costs at most one logarithm. -/
theorem log_factorial_div_bounds (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    let t := (n:ℝ)/d
    |log ((n/d).factorial : ℝ) - (t*log t-t)| ≤ 1+log n := by
  let m := n/d
  let t := (n:ℝ)/d
  have hm : 0 < m := Nat.div_pos hn hd
  have hr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < n := hd.trans_le hn
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := div_pos (by exact_mod_cast hn0) hd0
  have hlow : (m:ℝ) ≤ t := by
    apply (le_div_iff₀ hd0).2
    exact_mod_cast Nat.div_mul_le_self n d
  have hupp : t < m+1 := by
    apply (div_lt_iff₀ hd0).2
    exact_mod_cast (show n < (m+1)*d by simpa [m, Nat.mul_comm] using Nat.lt_mul_div_succ n hd)
  have htn : t ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have lm := log_le_log hr hlow
  have ln := log_le_log ht htn
  have hp : 0 ≤ log t := log_nonneg (le_trans (by exact_mod_cast hm) hlow)
  have hp' : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast hm)
  have hl := log_le_sub_one_of_pos (div_pos ht hr)
  rw [log_div ht.ne' hr.ne'] at hl
  have hb := mul_le_mul_of_nonneg_right hl hr.le
  field_simp [hr.ne'] at hb
  have hl' := log_le_sub_one_of_pos (div_pos hr ht)
  rw [log_div hr.ne' ht.ne'] at hl'
  have hb' := mul_le_mul_of_nonneg_right hl' ht.le
  field_simp [ht.ne'] at hb'
  have hsum := log_factorial_bounds m hm
  change |log (m.factorial : ℝ) - (t*log t-t)| ≤ 1+log n
  rw [abs_le]
  constructor
  · nlinarith only [hsum.1, hb, mul_nonneg (sub_nonneg.mpr hupp.le) hp, ln]
  · nlinarith only [hsum.2, lm, ln, hb', mul_nonneg (sub_nonneg.mpr hlow) hp']

/-- Expand a factorial into its prime-power logarithms. -/
theorem log_factorial_floor (n N : ℕ) (hn : n ≤ N) :
    (∑ d ∈ Icc 1 N, ((n/d : ℕ):ℝ)*ArithmeticFunction.vonMangoldt d) =
    log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n h =>
    have hj : n ≤ N := by omega
    have he : (Icc 1 N).filter (· ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      refine ⟨fun h ↦ ⟨h.2, by omega⟩, fun h ↦ ⟨?_, h.1⟩⟩
      exact ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hn⟩
    simp only [Nat.succ_div, Nat.cast_add, add_mul, sum_add_distrib, h hj]
    have ha : (∑ d ∈ Icc 1 N, ((if d ∣ n+1 then 1 else 0 : ℕ):ℝ) *
        ArithmeticFunction.vonMangoldt d) = log (n+1 : ℕ) := by
      rw [← ArithmeticFunction.vonMangoldt_sum, ← he, sum_filter]
      apply sum_congr rfl
      intro d _
      split <;> simp_all
    rw [ha, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/PrimeMoment.lean` -/

section
set_option warningAsError true
/-! An explicit bound on the sum of reciprocal primes. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

noncomputable def primeLogMoment (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, log p / ((p:ℝ)-1)

theorem factorial_digit_error {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    (n:ℝ) / (p-1) * log p ≤ n.factorial.factorization p * log p + log p + log n := by
  have hdigs : ∀ l : List ℕ, (∀ z∈l, z<p) → l.sum ≤ (p-1) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro h
      have hz := h z (by simp)
      have hh := ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have hd := hdigs (p.digits n) (fun z hz ↦ Nat.digits_lt_base hp.one_lt hz)
  rw [Nat.length_digits p n hp.one_lt hn.ne'] at hd
  have hf := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have he : n ≤ (p-1)*n.factorial.factorization p + (p-1)*(Nat.log p n + 1) := by omega
  have hp' : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have he' : (n:ℝ) ≤ ((p:ℝ)-1)*n.factorial.factorization p + ((p:ℝ)-1)*((Nat.log p n:ℝ)+1) := by
    have hr : (n:ℝ) ≤ ((p-1:ℕ):ℝ)*n.factorial.factorization p +
        ((p-1:ℕ):ℝ)*((Nat.log p n:ℝ)+1) := by exact_mod_cast he
    simpa [Nat.cast_sub hp.one_lt.le] using hr
  have he'' : (n:ℝ)/((p:ℝ)-1) ≤ n.factorial.factorization p + ((Nat.log p n:ℝ)+1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [he']
  have hpow : (p:ℝ)^(Nat.log p n) ≤ n := by exact_mod_cast Nat.pow_log_le_self p hn.ne'
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow] at hlog
  have hl := mul_le_mul_of_nonneg_right he'' (log_natCast_nonneg p)
  linarith only [hl,hlog]

private lemma large_error {p n : ℕ} (hp : p.Prime) (hpn : p≤n) :
    (n:ℝ)/(p-1)*log p ≤ n.factorial.factorization p*log p + log p +
      ((n:ℝ)*log n) * (1/((p:ℝ)*((p:ℝ)-1))) := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℝ)<p := by linarith
  have hp₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₁ : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n+2 by omega)]
    have h := single_le_sum (s:=Ico 1 (Nat.log p n+2)) (f:=fun i ↦ n/p^i)
      (fun i _ ↦ Nat.zero_le _) (show 1∈Ico 1 (Nat.log p n+2) from mem_Ico.mpr ⟨by decide,by omega⟩)
    simpa using h
  have h₂ : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hp₀).mpr
    exact_mod_cast (show n≤(n/p+1)*p by have := Nat.lt_mul_div_succ n hp.pos; simpa [Nat.mul_comm] using this.le)
  have h₁' : ((n/p:ℕ):ℝ) ≤ n.factorial.factorization p := by exact_mod_cast h₁
  have hbase : (n:ℝ)/((p:ℝ)-1) = (n:ℝ)/p + (n:ℝ)/((p:ℝ)*(p-1)) := by field_simp; ring
  have hl : log (p:ℝ) ≤ log n := log_le_log hp₀ (by exact_mod_cast hpn)
  have he := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ) / ((p:ℝ)*(p-1)))
  have hb := mul_le_mul_of_nonneg_right (h₂.trans (by linarith only [h₁'] : ((n/p:ℕ):ℝ)+1≤n.factorial.factorization p+1)) (log_natCast_nonneg p)
  rw [hbase]
  simp only [div_eq_mul_inv,one_mul] at he hb ⊢
  linarith only [he,hb]

theorem factorial_log_sum (n : ℕ) :
    ∑ p∈n.primesLE, (n.factorial.factorization p : ℝ)*log p = log (n.factorial:ℝ) := by
  have hh : n.primesLE = n.factorial.primeFactors := by
    ext p
    simp only [Nat.mem_primesLE,Nat.mem_primeFactors]
    refine ⟨fun ⟨hl,hp⟩ ↦ ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩, ?_⟩
    exact fun ⟨hp,hd,_⟩ ↦ ⟨hp.dvd_factorial.mp hd,hp⟩
  rw [hh,log_nat_eq_sum_factorization]
  rfl

private lemma reciprocal_tail {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (∑ j∈Ioc k n, 1/((j:ℝ)*(j-1))) = (1:ℝ)/k-1/n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega),sum_insert (by simp),ih]
    push_cast
    have hn : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have hn' : (n:ℝ)+1≠0 := by positivity
    have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    rw [add_sub_cancel_right]
    field_simp [hn,hn',hk']
    ring

private lemma prime_errors {k n : ℕ} (hk : 0<k) (hkn : k≤n) :
    (n:ℝ)*primeLogMoment n ≤ log (n.factorial:ℝ) + Chebyshev.theta n +
      k*log n + (n:ℝ)*log n/k := by
  let P := n.primesLE
  let c := fun p : ℕ ↦ (1:ℝ)/((p:ℝ)*(p-1))
  let A := P.filter (·≤k)
  let D := P.filter (k<·)
  have hA : A ⊆ Ioc 0 k := fun p hp ↦ mem_Ioc.mpr
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos,(mem_filter.mp hp).2⟩
  have hD : D ⊆ Ioc k n := fun p hp ↦ mem_Ioc.mpr
    ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  have ha : (A.card:ℝ) ≤ k := by exact_mod_cast (by simpa using card_le_card hA : A.card≤k)
  have hd := sum_le_sum_of_subset_of_nonneg (f:=c) hD (fun p hp _ ↦ by
    have h : 1<(p:ℝ) := by exact_mod_cast (show 1<p from lt_of_le_of_lt hk (mem_Ioc.mp hp).1)
    dsimp [c]
    positivity)
  have he : (∑ p∈D, c p) ≤ (1:ℝ)/k := by
    have hh : (∑ p∈Ioc k n, c p) = (1:ℝ)/k-1/n := reciprocal_tail hk hkn
    linarith [show (0:ℝ)≤1/n by positivity]
  have hw : (∑ p∈P, if p≤k then log n else ((n:ℝ)*log n)*c p) ≤
      (k:ℝ)*log n + (n:ℝ)*log n/k := by
    have heq : (∑ p∈P, if p≤k then log n else ((n:ℝ)*log n)*c p) =
        (∑ _p∈A, log n)+(∑ p∈D, ((n:ℝ)*log n)*c p) := by
      dsimp only [A,D]
      rw [sum_filter,sum_filter,←sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p≤k <;> simp [hp,show (k<p) ↔ ¬p≤k by omega]
    rw [heq,sum_const,nsmul_eq_mul,←mul_sum]
    have hneg : 0 ≤ (n:ℝ)*log n := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left he hneg
    simp only [div_eq_mul_inv,one_mul] at h₂ ⊢
    linarith only [h₁,h₂]
  have hpt (p : ℕ) (hp : p∈P) : (n:ℝ)*(log p/(p-1)) ≤
      ((n.factorial.factorization p:ℝ)*log p + log p) +
      (if p≤k then log n else ((n:ℝ)*log n)*c p) := by
    obtain ⟨hpn,hp'⟩ := Nat.mem_primesLE.mp hp
    by_cases hh : p≤k
    · simp only [hh,ite_true]
      have hx := factorial_digit_error hp' (hk.trans_le hkn)
      simp only [div_eq_mul_inv,mul_assoc,mul_comm] at hx ⊢
      exact hx
    · simp only [hh,ite_false,c]
      have hx := large_error hp' hpn
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] at hx ⊢
      exact hx
  have hsum := sum_le_sum hpt
  rw [←mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  have hf : (∑ p∈P, (n.factorial.factorization p:ℝ)*log p) = log (n.factorial:ℝ) := factorial_log_sum n
  have ht : (∑ p∈P, log (p:ℝ)) = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
  rw [hf,ht] at hsum
  change (n:ℝ)*primeLogMoment n ≤ _ at hsum
  linarith

private lemma sqrt_log_bound {n : ℕ} (hn : 65536≤n) : log (n:ℝ) ≤ (n.sqrt:ℝ)/20 := by
  let k := n.sqrt
  have hk : 256 ≤ k := Nat.le_sqrt.mpr (by simpa [k] using hn)
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hsq : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl := log_le_log hn₀ hsq
  rw [log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hh := log_le_sub_one_of_pos (by positivity : 0<((k:ℝ)+1)/256)
  rw [log_div (by positivity) (by norm_num), show log (256:ℝ)=8*log 2 by
    rw [show (256:ℝ)=2^8 by norm_num,log_pow]; norm_num] at hh
  change log (n:ℝ) ≤ (k:ℝ)/20
  linarith only [hk',hl,hh,Real.log_two_lt_d9]

/-- An explicit logarithmic prime moment above the elementary cutoff. -/
theorem primeLogMoment_le {n : ℕ} (hn : 65536≤n) :
    primeLogMoment n ≤ log (n:ℝ) + 1/2 := by
  let k := n.sqrt
  have hk : 256 ≤ k := Nat.le_sqrt.mpr (by simpa [k] using hn)
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : (0:ℝ)<k := by linarith
  have hn₀ : (0:ℝ)<n := by linarith
  have hsq : (k:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hkL : (k:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
  have he := prime_errors (k:=k) (n:=n) (by omega) (Nat.sqrt_le_self n)
  have hlog : log (n:ℝ) ≤ (k:ℝ)/20 := sqrt_log_bound hn
  have hl := mul_le_mul_of_nonneg_left hlog hk₀.le
  have hl' := mul_le_mul_of_nonneg_left hlog hn₀.le
  have hnlog : (n:ℝ)*log n/k ≤ (n:ℝ)/20 := (div_le_iff₀ hk₀).mpr (by linarith only [hl'])
  have hfac := (log_factorial_bounds n (by omega)).2
  have htheta := Chebyshev.theta_le_log4_mul_x hn₀.le
  have hconst : log (4:ℝ) ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    linarith [Real.log_two_lt_d9]
  have hsmall : 1+log (n:ℝ) ≤ (n:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_left hk' hk₀.le
    nlinarith only [hsq,hh,hlog,hk']
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ hn₀
  linarith only [he,hfac,htheta,mul_le_mul_of_nonneg_right hconst hn₀.le,
    hl,hsq,hnlog,hsmall]

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private def scale := 100000000
private def modulus := 4014476939333036189094441199026045136645885247730
private theorem modulus_eq : modulus = primorial 127 := by decide +kernel
private def numerator (n : ℕ) := 1024 - (n^64).log2
private def term (n : ℕ) := numerator n * scale / (1024 * (n-1)) + 1
private def upper (n : ℕ) : ℕ :=
  if n ≤ 127 then (if n.Prime then term n else 0)
  else if n.Coprime modulus then term n else 0

private def block (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => f b
  | k+1 => block f b k + block f (b+2^k) k

private theorem block_sum (f : ℕ → ℕ) (b k : ℕ) :
    block f b k = ∑ j ∈ range (2^k), f (b+j) := by
  induction k generalizing b with
  | zero => simp [block]
  | succ k ih => simp [block, pow_succ, Nat.mul_two, sum_range_add, ih, Nat.add_assoc]

private def roughSet (w n : ℕ) := (Ioc 0 n).filter (Nat.Coprime · w)

private theorem roughSet_mono (w : ℕ) : Monotone (roughSet w) :=
  fun _ _ h ↦ filter_subset_filter _ (Ioc_subset_Ioc_right h)

private lemma roughSet_step {p w : ℕ} (hp : p.Prime) (hw : p.Coprime w) (n : ℕ) :
    (roughSet (p*w) n).card = (roughSet w n).card - (roughSet w (n/p)).card := by
  let D := (roughSet w n).filter (p ∣ ·)
  have hd : D = (roughSet w (n/p)).image (p*·) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hs,j,rfl⟩ := mem_filter.mp ht
      obtain ⟨hi,hj⟩ := mem_filter.mp hs
      have h := mem_Ioc.mp hi
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,
        (Nat.coprime_mul_iff_left.mp hj).2⟩,rfl⟩
      · by_contra! e; simp [Nat.eq_zero_of_le_zero e] at h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using h.2)
    · intro ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨hj,hn⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hn⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hw,hc⟩⟩,dvd_mul_right ..⟩
  have he : roughSet (p*w) n = roughSet w n \ D := by
    ext t
    simp only [roughSet,D,mem_filter,mem_sdiff,Nat.coprime_mul_iff_right,
      show t.Coprime p ↔ ¬p∣t from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  rw [he,card_sdiff_of_subset (show D ⊆ roughSet w n from filter_subset ..)]
  rw [hd,card_image_of_injective]
  exact fun _ _ h ↦ Nat.mul_left_cancel hp.pos h

/-- Count the integers at most n that survive the listed prime divisors. -/
def sift : List ℕ → ℕ → ℕ
  | [], n => n
  | p::ps,n => if n<p then sift ps n else sift ps n - sift ps (n/p)

private theorem sift_zero (ps : List ℕ) : sift ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sift,ih]

theorem sift_cons (p n : ℕ) (ps : List ℕ) : sift (p::ps) n = sift ps n-sift ps (n/p) := by
  by_cases h : n<p
  · simp [sift,h,Nat.div_eq_of_lt h,sift_zero]
  · simp [sift,h]

def admissible : List ℕ → Bool
  | [] => true
  | p::ps => decide p.Prime && decide (p.Coprime ps.prod) && admissible ps

private lemma sift_eq (ps : List ℕ) (h : admissible ps) (n : ℕ) :
    sift ps n = (roughSet ps.prod n).card := by
  induction ps generalizing n with
  | nil => simp [sift,roughSet]
  | cons p ps ih =>
    obtain ⟨⟨hp,hc⟩,ht⟩ := (by simpa only [admissible,Bool.and_eq_true,decide_eq_true_eq] using h :
      (p.Prime ∧ p.Coprime ps.prod) ∧ admissible ps)
    simp only [sift_cons,List.prod_cons,roughSet_step hp hc,ih ht]

/-- Every prime above the sieve divisors survives in the interval count. -/
theorem prime_diff_le_sift {ps : List ℕ} (h : admissible ps) {a b : ℕ}
    (hsmall : ∀ q∈ps, 0<q ∧ q≤a) (hab : a≤b) :
    b.primeCounting-a.primeCounting ≤ sift ps b-sift ps a := by
  rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,
    ←card_sdiff_of_subset (Nat.primesLE_mono hab),sift_eq _ h,sift_eq _ h,
    ←card_sdiff_of_subset (roughSet_mono _ hab)]
  apply card_le_card
  intro p hp
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hl,pp⟩ := Nat.mem_primesLE.mp hq
  have hg : a<p := by by_contra! e; exact hn (Nat.mem_primesLE.mpr ⟨e,pp⟩)
  have hc : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq ↦
    pp.coprime_iff_not_dvd.mpr (fun hd ↦ (hg.not_ge ((Nat.le_of_dvd (hsmall q hq).1 hd).trans (hsmall q hq).2)))
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,hl⟩,hc⟩,
    fun ht ↦ hg.not_ge (mem_Ioc.mp (mem_filter.mp ht).1).2⟩

private def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

private lemma sift_interval {a b : ℕ} (ha : 31≤a) (hb : a≤b) :
    (b.primesLE \ a.primesLE).card ≤ sift trialPrimes b - sift trialPrimes a := by
  rw [card_sdiff_of_subset (Nat.primesLE_mono hb),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]
  apply prime_diff_le_sift (by decide +kernel : admissible trialPrimes = true) _ hb
  have ht : ∀ q∈trialPrimes, 0<q ∧ q≤31 := by decide
  exact fun q hq ↦ ⟨(ht q hq).1,(ht q hq).2.trans ha⟩

private lemma term_antitone {u v : ℕ} (hu : 2≤u) (hv : u≤v) : term v ≤ term u := by
  have hp : u^64 ≤ v^64 := Nat.pow_le_pow_left hv _
  have hlog : (u^64).log2 ≤ (v^64).log2 := by
    have h₁ : 2^((u^64).log2) ≤ u^64 := (Nat.le_log2 (pow_ne_zero 64 (by omega : u≠0))).mp le_rfl
    exact (Nat.le_log2 (pow_ne_zero 64 (by omega : v≠0))).mpr (h₁.trans hp)
  unfold term numerator
  exact Nat.add_le_add_right (Nat.div_le_div (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hlog _))
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hv _)) (by omega)) _

private lemma block_charge (a : ℕ) (ha : 31≤a) :
    ∑ p∈(a+1024).primesLE \ a.primesLE, term p ≤
      (sift trialPrimes (a+1024)-sift trialPrimes a)*term (a+1) := by
  have h := sum_le_sum (s:=(a+1024).primesLE \ a.primesLE) (g:=fun _ ↦ term (a+1)) fun p hp ↦ by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hp
    have hgt : a<p := by by_contra! h; exact hn (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE hl⟩)
    exact term_antitone (by omega) hgt
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (sift_interval ha (Nat.le_add_right ..)))

private def tailBudget (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let b := a+1024*k
           tailBudget a k + (sift trialPrimes (b+1024)-sift trialPrimes b)*term (b+1)

private theorem tail_correct (a k : ℕ) (ha : 31≤a) :
    ∑p∈(a+1024*k).primesLE, term p ≤ (∑p∈a.primesLE,term p)+tailBudget a k := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,tailBudget,le_refl]
  | succ k ih =>
    let b := a+1024*k
    have h := sum_sdiff (Nat.primesLE_mono (Nat.le_add_right b 1024)) (f:=term)
    have hh := block_charge b (ha.trans (Nat.le_add_right ..))
    have he : a+1024*(k+1) = b+1024 := by dsimp [b]; omega
    rw [he]
    calc
      _ = _ := h.symm
      _ ≤ _ := Nat.add_le_add hh ih
      _ = _ := (Nat.add_comm _ (_ + _)).trans (Nat.add_assoc _ _ _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem certificate : block upper 1 13 + tailBudget 8192 56 ≤ 250600000 := by decide +kernel

private theorem base_log : log (65536:ℝ) = 16*log 2 := by
  rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
  norm_num

private theorem upper_prime (p : ℕ) (hp : p.Prime) : upper p = term p := by
  by_cases h : p ≤ 127
  · simp [upper,h,hp]
  · have hc : p.Coprime modulus := hp.coprime_iff_not_dvd.mpr (by rwa [modulus_eq, hp.dvd_primorial_iff])
    simp [upper,h,hc]

private theorem base_term (p : ℕ) (hp : p.Prime) (hle : p ≤ 65536) :
    (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1) ≤ (term p:ℝ)/scale := by
  rw [base_log]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpm : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hl₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  let j := (p^64).log2
  have hlow : (2:ℕ)^j ≤ p^64 := (Nat.le_log2 (pow_ne_zero 64 hp.ne_zero)).mp le_rfl
  have hpow : (2:ℝ)^j ≤ (p:ℝ)^64 := by exact_mod_cast hlow
  have hj := log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hj
  norm_num1 at hj
  have hpmax := log_le_log hp0 (by exact_mod_cast hle : (p:ℝ) ≤ 65536)
  rw [base_log] at hpmax
  have hjle : j ≤ 1024 := by
    exact_mod_cast (show (j:ℝ) ≤ 1024 from (le_of_mul_le_mul_right (a := log (2:ℝ))
      (by linarith only [hj,hpmax]) hl₂))
  have hn : (numerator p : ℝ) = 1024-j := by
    change ((1024-j:ℕ):ℝ) = _
    rw [Nat.cast_sub hjle]
    norm_num
  have hr : numerator p*scale ≤ term p*(1024*(p-1)) := by
    have hh := Nat.lt_mul_div_succ (numerator p*scale) (show 0 < 1024*(p-1) by positivity)
    unfold term
    simpa [Nat.mul_comm] using hh.le
  have hr' : (numerator p : ℝ)*scale ≤ (term p:ℝ)*(1024*((p:ℝ)-1)) := by
    have hc : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub hp.one_le]; norm_num
    simpa only [Nat.cast_mul, hc, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hr : ((numerator p*scale : ℕ):ℝ) ≤ ((term p*(1024*(p-1)):ℕ):ℝ))
  have hratio : (1-log (p:ℝ)/(16*log 2))*1024 ≤ numerator p := by
    rw [hn]
    field_simp [hl₂.ne']
    linarith only [hj]
  have hscale : (0:ℝ) < scale := by norm_num [scale]
  rw [div_le_div_iff₀ hpm hscale]
  nlinarith only [hr', mul_le_mul_of_nonneg_right hratio hscale.le]

/-- An explicit upper bound for the first value in partial summation. -/
theorem reciprocal_base :
    (∑ p ∈ Nat.primesLE 65536, (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1)) ≤ 2506/1000 := by
  have hs := sum_le_sum (s := Nat.primesLE 65536) (fun p hp ↦
    base_term p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp))
  rw [← sum_div] at hs
  have hsub : Nat.primesLE 8192 ⊆ Ico 1 8193 := by
    intro p hp
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)⟩
  have hsmall : (∑p∈(8192:ℕ).primesLE,term p) ≤ block upper 1 13 := by
    rw [sum_congr rfl (fun p hp ↦ (upper_prime p (Nat.prime_of_mem_primesLE hp)).symm)]
    apply (sum_le_sum_of_subset (f:=upper) hsub).trans_eq
    simp [block_sum, sum_Ico_eq_sum_range, Nat.add_comm]
  have hnum : (∑p∈(65536:ℕ).primesLE,term p) ≤ 250600000 :=
    (tail_correct 8192 56 (by decide)).trans ((Nat.add_le_add_right hsmall _).trans certificate)
  have hreal : (∑ p ∈ Nat.primesLE 65536, (term p:ℝ)) ≤ 250600000 := by exact_mod_cast hnum
  exact hs.trans (by norm_num [scale]; linarith only [hreal])

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private noncomputable def H (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, 1/((p:ℝ)-1)

private theorem potential_mono {u v m : ℝ} (hu : 0 < u) (huv : u ≤ v) (hm : m ≤ u+1/2) :
    log u+(m-1/2)/u ≤ log v+(m-1/2)/v := by
  have hv := hu.trans_le huv
  have hlog := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at hlog
  have hpos : 0 ≤ 1/u-1/v := sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
  have hmul := mul_le_mul_of_nonneg_right (show m-1/2 ≤ u by linarith) hpos
  have he : u*(1/u-1/v) = 1-u/v := by field_simp
  rw [he] at hmul
  linarith only [hlog, show (m-1/2)/u-(m-1/2)/v ≤ 1-u/v by
    convert hmul using 1; ring]

private theorem initial_log : 11 ≤ log (65536:ℝ) ∧ 2402/1000 ≤ log (log (65536:ℝ)) := by
  have hb : log (65536:ℝ) = 16*log 2 := by
    rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
    norm_num
  have hnu : (277:ℝ)/25 ≤ log 65536 := by rw [hb]; linarith [Real.log_two_gt_d9]
  have hp : (2:ℝ)^52 ≤ (277/25)^15 := by norm_num
  have hl := Real.log_le_log (by positivity) hp
  rw [log_pow, log_pow] at hl
  norm_num1 at hl
  have hv := Real.log_le_log (by norm_num) hnu
  constructor <;> linarith [Real.log_two_gt_d9]

private theorem base_potential : H 65536 ≤ log (log (65536:ℝ))+
    (primeLogMoment 65536-1/2)/log 65536+0.15 := by
  have he : H 65536 - primeLogMoment 65536/log 65536 =
      ∑ p ∈ Nat.primesLE 65536, (1-log (p:ℝ)/log (65536:ℝ))/((p:ℝ)-1) := by
    rw [H, primeLogMoment, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hr := reciprocal_base
  rw [← he] at hr
  have hlog := initial_log
  have hh : (1/2:ℝ)/log 65536 ≤ 1/22 := (div_le_iff₀ (by linarith : 0 < log (65536:ℝ))).2
    (by linarith)
  rw [sub_div]
  linarith

private theorem potential {n : ℕ} (hn : 65536 ≤ n) :
    H n ≤ log (log (n:ℝ)) + (primeLogMoment n-1/2)/log n + 0.15 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_potential
  | succ n hn ih =>
    have hn0 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hl := log_pos hn0
    have hlt : log (n:ℝ) ≤ log ((n+1:ℕ):ℝ) := Real.log_le_log (by linarith) (by simp)
    have hm := potential_mono hl hlt (primeLogMoment_le hn)
    have hh : H n ≤ log (log ((n+1:ℕ):ℝ)) + (primeLogMoment n-1/2)/log ((n+1:ℕ):ℝ) + 0.15 :=
      by linarith only [ih, hm]
    have hv : log ((n+1:ℕ):ℝ) ≠ 0 := (hl.trans_le hlt).ne'
    by_cases hp : (n+1).Prime
    · have hH : H (n+1) = 1/(((n+1:ℕ):ℝ)-1) + H n := by
        simp [H, Nat.primesLE_succ, hp, Nat.notMem_primesLE]
      have hA : primeLogMoment (n+1) = log ((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)-1) + primeLogMoment n := by
        simp [primeLogMoment, Nat.primesLE_succ, hp, Nat.notMem_primesLE]
      rw [hH, hA, add_sub_assoc, add_div, div_right_comm (log ((n+1:ℕ):ℝ)), div_self hv]
      linarith only [hh]
    · simpa only [H, primeLogMoment, Nat.primesLE_succ, ite_eq_right hp] using hh

/-- The reciprocal sum needed when the cutoff exceeds one third of the length. -/
theorem prime_recip_sum_le {n : ℕ} (hn : 3000000 ≤ n) :
    (∑ p ∈ Nat.primesLE n, 1/((p:ℝ)-1)) ≤ log (log (n:ℝ))+1.15 := by
  have hb : 65536 ≤ n := by omega
  have hpot := potential hb
  have hA := primeLogMoment_le hb
  have hlog : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hdiv : (primeLogMoment n-1/2)/log n ≤ 1 := (div_le_iff₀ hlog).2 (by linarith)
  change H n ≤ _
  linarith

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/PrimeCounts.lean` -/

section
set_option warningAsError true
/-! A modulus-180 bound on primes in a short interval. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

/-- A Chebyshev estimate for the prime count in the last cofactor range. -/
theorem small_prime_count {L : ℕ} (h : 9000000 ≤ L) :
    (Nat.primeCounting (L/3) : ℝ) ≤ (45/1000)*(L:ℝ) := by
  let y := L/3
  let z := y/40
  have hz : 65536 ≤ z := by dsimp [z,y]; omega
  have hzy : z ≤ y := Nat.div_le_self ..
  have lo := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) (by decide) (z-6)
  rw [show 6+(z-6)=z by omega,show Nat.primeCounting 6=3 by decide +kernel,
    show Nat.totient 6=2 by decide +kernel] at lo
  have small : 3*z.primeCounting ≤ z+9 := by omega
  let T := y.primesLE \ z.primesLE
  have sub : z.primesLE ⊆ y.primesLE := Nat.primesLE_mono hzy
  have hc : T.card + z.primeCounting = y.primeCounting := by
    change (y.primesLE \ z.primesLE).card + _ = _
    rw [card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    exact Nat.sub_add_cancel (Nat.monotone_primeCounting hzy)
  have log_bound (p : ℕ) (hp : p ∈ T) : 16*log 2 ≤ log p := by
    obtain ⟨hP,hn⟩ := mem_sdiff.mp hp
    have hp' := Nat.prime_of_mem_primesLE hP
    have hlarge : z < p := lt_of_not_ge (fun hh ↦ hn (Nat.mem_primesLE.mpr ⟨hh,hp'⟩))
    have pbig : (2:ℝ)^16 ≤ p := by exact_mod_cast (by omega : 65536 ≤ p)
    have hl := log_le_log (by norm_num : (0:ℝ) < 2^16) pbig
    simpa using hl
  have hh : (T.card : ℝ) * (16*log 2) ≤ log 4 * y := by
    calc
      _ = ∑ _p ∈ T, 16*log 2 := by simp
      _ ≤ ∑ p ∈ T, log p := sum_le_sum log_bound
      _ ≤ ∑ p ∈ y.primesLE, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p hp _ ↦ log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      _ = Chebyshev.theta y := (Chebyshev.theta_eq_sum_primesLE_log y).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
  have hlog : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^(2:ℕ) by norm_num, log_pow]; norm_num
  rw [hlog] at hh
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : 8*(T.card:ℝ) ≤ y := by
    apply le_of_not_gt
    intro contra
    have strict := mul_lt_mul_of_pos_right contra h2
    linarith
  have hnat : 8*T.card ≤ y := by exact_mod_cast hl
  have total : 200*y.primeCounting ≤ 9*L := by
    dsimp only [y,z] at *
    omega
  exact (by exact_mod_cast total : (200:ℝ)*y.primeCounting ≤ 9*L) |> fun bound ↦ by
    change (y.primeCounting : ℝ) ≤ _
    linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private def den : Fin 16 → ℕ := ![1,2,3,4,5,6,9,10,12,15,18,20,30,36,60,180]
private def coeff : Fin 16 → ℤ := ![2,-1,-5,-1,-2,4,1,1,-1,2,-2,1,-1,1,-2,-2]

private theorem den_spec : ∀ i, 0 < den i ∧ den i ∣ 180 := by decide

private def kernel (u : ℕ) : ℤ := ∑ i, coeff i * ((u / den i : ℕ) : ℤ)

private theorem kernel_mod (n : ℕ) : kernel n = kernel (n%180) := by
  have h (i) : n / den i = n % 180 / den i + (180 / den i) * (n / 180) := by
    conv_lhs => rw [← Nat.mod_add_div n 180]
    rw [show 180 * (n/180) = den i * ((180/den i)*(n/180)) by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (den_spec i).2]]
    exact Nat.add_mul_div_left _ _ (den_spec i).1
  unfold kernel
  simp only [h, Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  have hz : (∑ i, coeff i * ((180/den i : ℕ):ℤ)) = 0 := by decide
  rw [hz, zero_mul, add_zero]

set_option maxRecDepth 16000 in
private theorem kernel_nonneg (n : ℕ) : 0 ≤ kernel n := by
  have hf : ∀ i : Fin 180, 0 ≤ kernel i := by decide +kernel
  rw [kernel_mod]
  exact hf ⟨n%180, Nat.mod_lt _ (by decide)⟩

private theorem kernel_one : kernel 1 = 2 := by decide
private theorem kernel_two : kernel 2 = 3 := by decide

private theorem kernel_factorial (n : ℕ) :
    (∑ q ∈ Icc 1 n, (kernel (n/q) : ℝ)*ArithmeticFunction.vonMangoldt q) =
      ∑ i, (coeff i : ℝ)*log ((n/den i).factorial : ℝ) := by
  simp only [kernel, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← log_factorial_floor (n/den i) n (Nat.div_le_self ..), mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q (den i), ← Nat.div_div_eq_div_mul]
  ring

private def twos : Fin 16 → ℕ := ![0,1,0,2,0,1,0,1,2,0,1,2,1,2,2,2]
private def threes : Fin 16 → ℕ := ![0,0,1,0,0,1,2,0,1,1,2,0,1,2,1,2]
private def fives : Fin 16 → ℕ := ![0,0,0,0,1,0,0,1,0,1,0,1,1,0,1,1]

private theorem den_log (i : Fin 16) : log (den i) = twos i * log 2 +
    threes i * log 3 + fives i * log 5 := by
  have factor : ∀ j, den j = 2 ^ twos j * 3 ^ threes j * 5 ^ fives j := by decide
  rw [factor i]
  simp [Nat.cast_mul, Nat.cast_pow, Real.log_mul, Real.log_pow]

private theorem entropy_bounds :
    (∑ i, (coeff i : ℝ)/den i) = 0 ∧
    (∑ i, -((coeff i : ℝ)/den i) * log (den i)) ≤ 173/100 := by
  have hz : (∑ i, (coeff i : ℝ)/den i) = 0 := by norm_num [Fin.sum_univ_succ, coeff, den]
  refine ⟨hz, ?_⟩
  have e₂ : (∑ i, -((coeff i : ℝ)/den i)*twos i) = 43/90 := by
    norm_num [Fin.sum_univ_succ, coeff, den, twos]
  have e₃ : (∑ i, -((coeff i : ℝ)/den i)*threes i) = 59/60 := by
    norm_num [Fin.sum_univ_succ, coeff, den, threes]
  have e₅ : (∑ i, -((coeff i : ℝ)/den i)*fives i) = 7/36 := by
    norm_num [Fin.sum_univ_succ, coeff, den, fives]
  have p₃ : (3:ℝ)^200 ≤ 2^317 := by exact_mod_cast (show (3:ℕ)^200 ≤ 2^317 by decide +kernel)
  have p₅ : (5:ℝ)^90 ≤ 2^209 := by exact_mod_cast (show (5:ℕ)^90 ≤ 2^209 by decide +kernel)
  have l₃ := Real.log_le_log (by positivity) p₃
  have l₅ := Real.log_le_log (by positivity) p₅
  rw [Real.log_pow, Real.log_pow] at l₃ l₅
  simp only [den_log, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, e₂, e₃, e₅]
  norm_num1 at l₃ l₅
  linarith [Real.log_two_lt_d9]

private theorem kernel_bound {n : ℕ} (hn : 180 ≤ n) :
    (∑ q ∈ Icc 1 n, (kernel (n/q) : ℝ)*ArithmeticFunction.vonMangoldt q) ≤
      173/100*n + 29*(1+log n) := by
  let t (i : Fin 16) := (n:ℝ)/den i
  let model (i : Fin 16) := t i*log (t i)-t i
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have herr (i : Fin 16) : (coeff i : ℝ)*(log ((n/den i).factorial : ℝ)-model i) ≤
      |(coeff i : ℝ)| * (1+log n) := by
    have hi := log_factorial_div_bounds n (den i) (den_spec i).1
      ((Nat.le_of_dvd (by decide) (den_spec i).2).trans hn)
    calc _ ≤ |(coeff i : ℝ)*(log ((n/den i).factorial : ℝ)-model i)| := le_abs_self _
         _ = _ := abs_mul _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have habs : (∑ i, |(coeff i : ℝ)|) = 29 := by norm_num [coeff, Fin.sum_univ_succ]
  have he : (∑ i, (coeff i : ℝ)*model i) =
      ((n:ℝ)*(log n-1))*(∑ i, (coeff i:ℝ)/den i) +
      n*(∑ i, -((coeff i:ℝ)/den i)*log (den i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hd : (den i : ℝ) ≠ 0 := by exact_mod_cast (den_spec i).1.ne'
    simp only [model, t, log_div hpos.ne' hd]
    ring
  rw [entropy_bounds.1, mul_zero, zero_add] at he
  have hs := sum_le_sum (s := (univ : Finset (Fin 16))) (fun i _ ↦ herr i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, habs, he] at hs
  rw [kernel_factorial]
  linarith only [hs, mul_le_mul_of_nonneg_left entropy_bounds.2 hpos.le]

/-- A factorial ratio bounds the primes between L/3 and L.
Primes at most L/2 receive the additional half unit. -/
theorem weighted_large_primes {L : ℕ} (h : 180 ≤ L) :
    (∑ q ∈ (Nat.primesLE L).filter (L/3 < ·),
      (if q ≤ L/2 then (3:ℝ)/2 else 1)*log (q:ℝ)) ≤
    (173/200)*(L:ℝ) + (29/2)*(1+log L) := by
  let S := (Nat.primesLE L).filter (L/3 < ·)
  have hsub : S ⊆ Icc 1 L := by
    intro q hq
    obtain ⟨hm,_⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hm).one_le, Nat.le_of_mem_primesLE hm⟩
  have he (q : ℕ) (hq : q ∈ S) :
      (kernel (L/q) : ℝ)*ArithmeticFunction.vonMangoldt q =
      2*((if q ≤ L/2 then (3:ℝ)/2 else 1)*log (q:ℝ)) := by
    obtain ⟨hp,hs⟩ := mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl := Nat.le_of_mem_primesLE hp
    have small : L < q*3 := (Nat.div_lt_iff_lt_mul (by decide)).mp hs
    have hlo : 1 ≤ L/q := (Nat.one_le_div_iff hprime.pos).2 hl
    have hhi : L/q < 3 := (Nat.div_lt_iff_lt_mul hprime.pos).2 (by simpa [Nat.mul_comm] using small)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
    split_ifs with hhalf
    · have htwo : L/q = 2 := by
        have hm := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp hhalf
        have : 2 ≤ L/q := (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa [Nat.mul_comm] using hm)
        omega
      rw [htwo, kernel_two]
      push_cast
      ring
    · have hone : L/q = 1 := by
        have hm := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mp (Nat.lt_of_not_ge hhalf)
        have : L/q < 2 := (Nat.div_lt_iff_lt_mul hprime.pos).2 (by simpa [Nat.mul_comm] using hm)
        omega
      rw [hone, kernel_one]
      push_cast
      ring
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun q ↦ (kernel (L/q) : ℝ)*
    ArithmeticFunction.vonMangoldt q) hsub (fun q _ _ ↦ mul_nonneg
      (by exact_mod_cast kernel_nonneg (L/q)) ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_congr rfl he, ← mul_sum] at hle
  change (∑ q ∈ S, _) ≤ _
  linarith only [hle, kernel_bound h]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Profiles.lean` -/

section
set_option warningAsError true
/-! The primes and twice-primes that survive a cutoff, and the valuations they carry. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

def oddUnits (L y : ℕ) : ℕ :=
  ∑ p ∈ y.primesLE.erase 2, L.factorial.factorization p

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

private lemma count_window_upper (x L d : ℕ) :
    ((window x L).filter (d ∣ ·)).card ≤ L/d+1 := by
  have eq : (window x L).filter (d ∣ ·) =
      ((Ioc 0 (x + L)).filter (d ∣ ·)) \ ((Ioc 0 x).filter (d ∣ ·)) := by
    ext n
    simp only [window, mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [eq, card_sdiff_of_subset, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  · have := Nat.add_div_le_div_add_div_add_one x L d
    generalize (x+L)/d = b at this ⊢
    generalize x/d = a at this ⊢
    generalize L/d = r at this ⊢
    omega
  · intro t ht
    simp only [mem_filter, mem_Ioc] at ht ⊢
    omega

/-- Removing a site of greatest valuation at each prime bounds all surviving prime-power counts. -/
theorem exists_bounded_levels (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (x L : ℕ) (hL : 0 < L) :
    ∃ T ⊆ window x L, L-P.card ≤ T.card ∧
      ∀ p ∈ P, ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j := by
  classical
  let I := window x L
  have hI : I.Nonempty := ⟨x+1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  choose a ha hmax using fun p : ℕ ↦ I.exists_max_image (fun t ↦ t.factorization p) hI
  let T := I \ P.image a
  have hT : T ⊆ I := sdiff_subset
  refine ⟨T,hT,?_, ?_⟩
  · have h := le_card_sdiff (P.image a) I
    have hh := card_image_le (f:=a) (s:=P)
    have hi : I.card = L := by simp [I,window]
    change L-P.card ≤ (I \ P.image a).card
    rw [hi] at h
    omega
  · intro p hp j
    have hk := count_window_upper x L (p^j)
    by_cases hem : (T.filter (p^j ∣ ·)).Nonempty
    · obtain ⟨b,hb⟩ := hem
      obtain ⟨hbT,hbd⟩ := mem_filter.mp hb
      have hbpos : b ≠ 0 := by
        have := (mem_Ioc.mp (hT hbT)).1
        omega
      have hapos : a p ≠ 0 := by have := (mem_Ioc.mp (ha p)).1; omega
      have had := ((hP p hp).pow_dvd_iff_le_factorization hapos).mpr
        (((hP p hp).pow_dvd_iff_le_factorization hbpos).mp hbd |>.trans (hmax p b (hT hbT)))
      have hh : insert (a p) (T.filter (p^j ∣ ·)) ⊆ I.filter (p^j ∣ ·) := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht'
        · exact mem_filter.mpr ⟨ha p,had⟩
        · obtain ⟨hm,hd⟩ := mem_filter.mp ht'
          exact mem_filter.mpr ⟨hT hm,hd⟩
      have hn : a p ∉ T.filter (p^j ∣ ·) := fun h ↦
        (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_image_of_mem a hp)
      have hc := card_le_card hh
      rw [card_insert_of_notMem hn] at hc
      change (I.filter (p^j ∣ ·)).card ≤ L/p^j+1 at hk
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]
      simp

/-- The surviving exponents have a uniform upper bound. -/
theorem valuation_le_log {T : Finset ℕ} {L p t : ℕ} (hp : p.Prime) (ht : t ∈ T)
    (htpos : t ≠ 0) (hc : ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j) :
    t.factorization p ≤ Nat.log p L := by
  let j := t.factorization p
  have hd : p^j ∣ t := (hp.pow_dvd_iff_le_factorization htpos).mpr le_rfl
  have hh : 0 < (T.filter (p^j ∣ ·)).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hd⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt ((Nat.one_le_div_iff (pow_pos hp.pos j)).mp (hh.trans_le (hc j)))

/-- Counting the units at each level also allows a separate weight on that level. -/
theorem sum_levels {R : Type*} [AddCommMonoid R] (f : ℕ → R) (T : Finset ℕ) {p K : ℕ}
    (hp : p.Prime) (hpos : ∀ t ∈ T, t ≠ 0) (hb : ∀ t ∈ T, t.factorization p ≤ K) :
    (∑ t ∈ T, ∑ j ∈ Icc 1 (t.factorization p), f j) =
      ∑ j ∈ Icc 1 K, (T.filter (p^j ∣ ·)).card • f j := by
  classical
  calc
    _ = ∑ t ∈ T, ∑ j ∈ Icc 1 K, if p^j ∣ t then f j else 0 := by
      refine sum_congr rfl fun t ht ↦ ?_
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (hpos t ht)]
      have := hb t ht
      omega
    _ = ∑ j ∈ Icc 1 K, ∑ t ∈ T, if p^j ∣ t then f j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [←sum_filter,sum_const]

/-- The total valuation of the survivors does not exceed the valuation of L!. -/
theorem valuation_sum_le_factorial {T : Finset ℕ} {L p : ℕ} (hp : p.Prime)
    (hpos : ∀ t ∈ T, t ≠ 0) (hc : ∀ j, (T.filter (p^j ∣ ·)).card ≤ L / p^j) :
    ∑ t ∈ T, t.factorization p ≤ L.factorial.factorization p := by
  have he := sum_levels (fun _ ↦ (1:ℕ)) T hp hpos
    (fun t ht ↦ valuation_le_log hp ht (hpos t ht) hc)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at he
  simp only [Nat.add_sub_cancel] at he
  rw [he, Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p L)), show Ico 1 (Nat.log p L).succ = Icc 1 (Nat.log p L) by ext j; simp]
  exact sum_le_sum fun j _ ↦ hc j

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

private def primesAfter (y L : ℕ) := Nat.primesLE L \ Nat.primesLE y

private theorem mem_after {q y L : ℕ} : q ∈ primesAfter y L ↔ q.Prime ∧ y < q ∧ q ≤ L := by
  simp only [primesAfter,mem_sdiff,Nat.mem_primesLE]
  by_cases h : q.Prime
  · simp [h]; omega
  · simp [h]

private theorem count_after (y L : ℕ) : (primesAfter y L).card = L.primeCounting-y.primeCounting := by
  rcases le_total y L with h | h
  · rw [primesAfter,card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · simp [primesAfter,sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h),
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]

private theorem exponent_at_prime (S : Finset ℕ) {q : ℕ} (hq : q.Prime) :
    (∑ p ∈ S, q.factorization p) = if q ∈ S then 1 else 0 := by
  rw [hq.factorization]
  simp [Finsupp.single_apply]

private theorem large_weight (S : Finset ℕ) {q y : ℕ} (hs : ∀ r ∈ S, r ≤ y)
    (hq : q.Prime) (h : y < q) : weight S q = 1 := by
  have hn : q ∉ S := fun hh ↦ h.not_ge (hs _ hh)
  simp [weight,exponent_at_prime _ hq,hn]

private theorem double_weight (S : Finset ℕ) {q y : ℕ} (hs : ∀ r ∈ S, r ≤ y)
    (hq : q.Prime) (h : y < q) : weight S (2*q) = if 2 ∈ S then 1/2 else 1 := by
  have hn : q ∉ S := fun hh ↦ h.not_ge (hs _ hh)
  simp only [weight,Nat.factorization_mul (by decide : 2 ≠ 0) hq.ne_zero,Finsupp.add_apply,
    sum_add_distrib,exponent_at_prime _ hq,hn,ite_false,add_zero,exponent_at_prime _ Nat.prime_two]
  split <;> simp

/-- Only a prime itself and its double can exceed the last prime cutoff below L. -/
theorem rough_sum (S : Finset ℕ) (y L : ℕ) (hy : 2 ≤ y) (hL : L < 3*y)
    (hs : ∀ p ∈ S, p ≤ y) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y), weight S t) =
      ((L.primeCounting-y.primeCounting : ℕ) : ℝ) +
        (if 2 ∈ S then (((L/2).primeCounting-y.primeCounting : ℕ):ℝ)/2
         else ((L/2).primeCounting-y.primeCounting : ℕ)) := by
  let A := primesAfter y L
  let B := primesAfter y (L/2)
  let C := B.image (fun q ↦ 2*q)
  have eq : (window 0 L).filter (fun t ↦ ¬∀ p ∈ t.primeFactors, p ≤ y) = A ∪ C := by
    ext t
    constructor
    · intro ht
      obtain ⟨hwin,hr⟩ := mem_filter.mp ht
      obtain ⟨hpos,hmax⟩ := mem_Ioc.mp hwin
      simp only [zero_add] at hmax
      push Not at hr
      obtain ⟨q,hq',hlarge⟩ := hr
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq'
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≤ 2 := by
        by_contra! h
        have he := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
        omega
      have hkn : k ≠ 0 := by rintro rfl; simp at hpos
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact mem_union_left _ (mem_after.mpr ⟨by simpa using hq,by simpa using hlarge,hmax⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨q,mem_after.mpr ⟨hq,hlarge,by omega⟩,Nat.mul_comm ..⟩)
    · intro ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨hq,hlarge,hbound⟩ := mem_after.mp h
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,by simpa⟩,fun hsm ↦ hlarge.not_ge
          (hsm t (Nat.mem_primeFactors.mpr ⟨hq,dvd_rfl,hq.ne_zero⟩))⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨hp,hlarge,hbound⟩ := mem_after.mp hq
        have hpos : 0 < 2*q := by omega
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,by omega⟩,fun hsm ↦ hlarge.not_ge
          (hsm q (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left ..,hpos.ne'⟩))⟩
  have dj : Disjoint A C := by
    refine disjoint_left.mpr ?_
    intro t hA hC
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hC
    obtain ⟨hprime,hlarge,_⟩ := mem_after.mp hA
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp (dvd_mul_right 2 q)
    omega
  have prime_sum : (∑ q ∈ A, weight S q) = (A.card : ℝ) := by
    calc _ = ∑ _q ∈ A, (1:ℝ) := sum_congr rfl fun q hq ↦
           large_weight S hs (mem_after.mp hq).1 (mem_after.mp hq).2.1
         _ = _ := by simp
  have double_sum : (∑ t ∈ C, weight S t) = (B.card : ℝ)*(if 2 ∈ S then (1/2:ℝ) else 1) := by
    rw [show C = B.image (fun q ↦ 2*q) by rfl,sum_image (by intro a _ b _ h; change 2*a=2*b at h; omega)]
    calc _ = ∑ _q ∈ B, (if 2 ∈ S then (1/2:ℝ) else 1) :=
           sum_congr rfl fun q hq ↦ double_weight S hs (mem_after.mp hq).1 (mem_after.mp hq).2.1
         _ = _ := by simp
  rw [eq,sum_union dj,prime_sum,double_sum]
  change ((primesAfter y L).card : ℝ) + ((primesAfter y (L/2)).card : ℝ) * _ = _
  rw [count_after,count_after]
  split <;> ring

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/LargeEndpoint.lean` -/

section
set_option warningAsError true
/-! The last cofactor comparison for lengths at least 9,000,000. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Real

private theorem log_lower {x : ℝ} (r k : ℕ) (hk : 0 < k)
    (he : (2.719 : ℝ)^r ≤ x^k) : (r:ℝ)/k ≤ log x := by
  have hp := (pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 2.719)) r).trans he
  have hh := log_le_log (pow_pos (exp_pos 1) r) hp
  rw [log_pow,log_exp,log_pow] at hh
  apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr
  linarith

theorem large_log_floor {L : ℕ} (hL : 9000000 ≤ L) :
    2.70 ≤ log (log ((L/3 : ℕ) : ℝ)) := by
  have hn : (3000000:ℝ) ≤ ((L/3:ℕ):ℝ) := by exact_mod_cast (by omega : 3000000 ≤ L/3)
  have h₁ := log_lower (x := 3000000) 149 10 (by decide) (by norm_num)
  have h₂ := log_lower (x := 14.9) 27 10 (by decide) (by norm_num)
  norm_num at h₁ h₂
  have hlog := log_le_log (by norm_num : (0:ℝ)<3000000) hn
  linarith only [h₂.trans (log_le_log (by norm_num) (h₁.trans hlog))]

theorem entropy_error {L : ℕ} (hL : 9000000 ≤ L) :
    (173/200)*(L:ℝ)+(29/2)*(1+log L) ≤ 0.866*L := by
  have hl : (9000000:ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0:ℝ)<L := lt_of_lt_of_le (by norm_num) hl
  have hb := log_le_log (by norm_num : (0:ℝ)<9000000) (show (9000000:ℝ) ≤ 2^24 by norm_num)
  rw [log_pow] at hb
  norm_num at hb
  have hh := log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0:ℝ)<9000000))
  rw [log_div hpos.ne' (by norm_num)] at hh
  linarith [log_two_lt_d9]

noncomputable def density : ℝ := 191/200
noncomputable def supportPoint (z e : ℝ) : ℝ := (log z+1.15-e)/density

theorem support_size {z e : ℝ} (hz : 2.70 ≤ log z) (he : e ≤ 1) :
    5/2 ≤ supportPoint z e := by unfold supportPoint density; linarith

theorem support_cost {u : ℝ} (hu : 5/2 ≤ u) :
    exp (-log 2*u) * (1+(u+3)*log 2) ≤ 1 := by
  have hk : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h := add_one_le_exp (log 2*(u-2))
  have hid : exp (log 2*u) = 4*exp (log 2*(u-2)) := by
    rw [show log 2*u = (log 2+log 2)+log 2*(u-2) by ring,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have hb : 1+(u+3)*log 2 ≤ exp (log 2*u) := by
    rw [hid]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hk,log_two_lt_d9]
  rw [neg_mul,exp_neg]
  simpa [div_eq_inv_mul] using (div_le_iff₀ (exp_pos (log 2*u))).mpr (by simpa using hb)

/-- This estimate holds for both choices of the prime 2. -/
theorem support_mass {z e : ℝ} (hz : 0 < z) (hz' : 2.70 ≤ log z) (he : 0 ≤ e) :
    0.866*(1+e/3) ≤ density*z*exp (-log 2*supportPoint z e) := by
  have hk' : log 2 ≤ 0.6932 := log_two_lt_d9.le.trans (by norm_num)
  have hbase : -0.095 ≤ log z-log 2*supportPoint z 0 := by
    unfold supportPoint density
    have hh := mul_le_mul_of_nonneg_right hk' (show 0 ≤ log z+1.15 by linarith)
    linarith
  have hneg : 0.866 ≤ density * exp (log z-log 2*supportPoint z 0) := by
    have hpair : exp (-0.095 : ℝ) = exp (-0.0475 : ℝ)^2 := by
      rw [show (-0.095:ℝ) = -0.0475 + -0.0475 by norm_num,exp_add,pow_two]
    have hhalf := add_one_le_exp (-0.0475 : ℝ)
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤ -0.0475+1) hhalf 2
    have hmon := exp_le_exp.mpr hbase
    rw [hpair] at hmon
    unfold density
    nlinarith
  have heq : density*z*exp (-log 2*supportPoint z e) =
      (density*exp (log z-log 2*supportPoint z 0))*(exp (log 2*e/density)) := by
    have hx : log z + (-log 2*supportPoint z e) =
        (log z-log 2*supportPoint z 0) + log 2*e/density := by unfold supportPoint density; ring
    calc
      _ = density*(exp (log z)*exp (-log 2*supportPoint z e)) := by rw [exp_log hz,mul_assoc]
      _ = _ := by rw [←exp_add,hx,exp_add,mul_assoc]
  rw [heq]
  have hc : 1+e/3 ≤ exp (log 2*e/density) := by
    have hh := add_one_le_exp (log 2*e/density)
    have hl : 1/3 ≤ log 2 / density := by unfold density; linarith [log_two_gt_d9]
    calc
      1+e/3 = 1+(1/3)*e := by ring
      _ ≤ 1+(log 2/density)*e := add_le_add_right (mul_le_mul_of_nonneg_right hl he) 1
      _ = log 2*e/density+1 := by ring
      _ ≤ _ := hh
  exact mul_le_mul hneg hc (by linarith) (mul_nonneg (by norm_num [density]) (exp_pos _).le)

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Real _root_.Finset

private theorem upper_count {n m : ℕ} (hm : m ≤ n) :
    (n.primesLE.filter (m < ·)).card = n.primeCounting-m.primeCounting := by
  have he : n.primesLE.filter (m < ·) = n.primesLE \ m.primesLE := by
    ext q
    simp only [mem_filter,mem_sdiff,Nat.mem_primesLE]
    by_cases h : q.Prime <;> simp [h]
  rw [he,card_sdiff_of_subset (Nat.primesLE_mono hm),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem source_kernel {L : ℕ} (hL : 180 ≤ L) :
    ((((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) +
     (((L/2).primeCounting-(L/3).primeCounting:ℕ):ℝ)/2) *
      log ((L/3:ℕ):ℝ)) ≤ (173/200)*(L:ℝ)+(29/2)*(1+log L) := by
  let n := L/3
  let A := L.primesLE.filter (n<·)
  let z := log (n:ℝ)
  let f (p : ℕ) : ℝ := if p≤L/2 then 3/2 else 1
  have he (p) : f p = 1 + (if p ≤ L/2 then (1/2:ℝ) else 0) := by
    unfold f; split <;> norm_num
  have hB : A.filter (·≤L/2) = (L/2).primesLE.filter (n<·) := by
    ext p
    simp only [A,mem_filter,Nat.mem_primesLE]
    by_cases h : p.Prime <;> simp [h]
    omega
  have es : (∑ p∈A, f p) =
      ((L.primeCounting-n.primeCounting:ℕ):ℝ) + (((L/2).primeCounting-n.primeCounting:ℕ):ℝ)/2 := by
    simp_rw [he, sum_add_distrib, ←sum_filter]
    rw [sum_const,sum_const,hB,upper_count (by dsimp [n]; omega)]
    rw [upper_count (show n ≤ L/2 by dsimp [n]; omega)]
    simp [nsmul_eq_mul]
    ring
  have hlog (p : ℕ) (hp : p ∈ A) : z ≤ log (p:ℝ) :=
    log_le_log (by dsimp [n]; exact_mod_cast (by omega : 0<L/3))
      (by exact_mod_cast (mem_filter.mp hp).2.le)
  have hweight (p : ℕ) : 0 ≤ f p := by dsimp [f]; split <;> norm_num
  change (((L.primeCounting-n.primeCounting:ℕ):ℝ) + _/2)*z ≤ _
  calc
    _ = ∑ p∈A, f p*z := by rw [←sum_mul,es]
    _ ≤ ∑ p∈A, f p*log p := sum_le_sum fun p h ↦
      mul_le_mul_of_nonneg_left (hlog p h) (hweight p)
    _ ≤ _ := weighted_large_primes hL

/-- Removing each prime between the two cutoffs decreases the rough source
by at least one. The factor for the prime 2 is exact. -/
theorem source_and_primes {L y : ℕ} (hL : 9000000 ≤ L) (hy : y ≤ L) (hy' : L/3 ≤ y)
    (S : Finset ℕ) :
    ((((L.primeCounting-y.primeCounting:ℕ):ℝ) +
      (if 2 ∈ S then (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else
        (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))) +
        ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)) * log ((L/3:ℕ):ℝ) ≤
    0.866*(1 + (if 2 ∈ S then (0:ℝ) else 1)/3)*L := by
  let n := L/3
  let z := log (n:ℝ)
  have hz : 0 ≤ z := log_nonneg (by dsimp [n]; exact_mod_cast (by omega : 1≤L/3))
  have pe := Nat.monotone_primeCounting hy'
  have py := Nat.monotone_primeCounting hy
  have he : ((L.primeCounting-y.primeCounting:ℕ):ℝ) + ((y.primeCounting-n.primeCounting:ℕ):ℝ) =
      ((L.primeCounting-n.primeCounting:ℕ):ℝ) := by
    exact_mod_cast (by dsimp only [n]; omega :
      L.primeCounting-y.primeCounting+(y.primeCounting-n.primeCounting)=L.primeCounting-n.primeCounting)
  have hb : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ (((L/2).primeCounting-n.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left pe _)
  have hab : (((L/2).primeCounting-n.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-n.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
  have hh := (source_kernel (L:=L) (by omega)).trans (entropy_error hL)
  change (((L.primeCounting-n.primeCounting:ℕ):ℝ)+_/2)*z ≤ _ at hh
  by_cases hs : 2∈S
  · simp only [hs,ite_true,zero_div,add_zero,mul_one]
    apply le_trans (mul_le_mul_of_nonneg_right _ hz) hh
    linarith only [he,hb]
  · simp only [hs,ite_false]
    have he' : (0.866:ℝ)*(1+1/3)*L = (4/3)*(0.866*L) := by ring
    rw [he']
    have hsum : ((L.primeCounting-y.primeCounting:ℕ):ℝ) +
          (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) + ((y.primeCounting-n.primeCounting:ℕ):ℝ) ≤
          (4/3) * (((L.primeCounting-n.primeCounting:ℕ):ℝ) +
            (((L/2).primeCounting-n.primeCounting:ℕ):ℝ)/2) := by linarith only [he,hb,hab]
    refine (mul_le_mul_of_nonneg_right hsum hz).trans ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4/3)

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

theorem valuation_budget_le {p : ℕ} (hp : p.Prime) (L : ℕ) :
    (L.factorial.factorization p : ℝ) ≤ L * (1/((p:ℝ)-1)) := by
  have h₁ := Nat.factorization_factorial_le_div_pred hp L
  have h₂ := Nat.div_mul_le_self L (p-1)
  have h₃ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hle : (L.factorial.factorization p : ℝ)*((p:ℝ)-1) ≤ L := by
    rw [← Nat.cast_one (R:=ℝ), ←Nat.cast_sub hp.one_lt.le, ← Nat.cast_mul]
    exact_mod_cast (Nat.mul_le_mul_right (p-1) h₁).trans h₂
  simpa [div_eq_mul_inv] using (le_div_iff₀ h₃).mpr hle

/-- The extra primes above L/3 can each add at most three valuation units. -/
theorem large_budget {L y : ℕ} (hL : 9000000 ≤ L) (hy : L/3 ≤ y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y)
    (T : Finset ℕ) (hpos : ∀ t ∈ T, t ≠ 0)
    (hc : ∀ p ∈ y.primesLE, ∀ j, (T.filter (p^j ∣ ·)).card ≤ L/p^j) :
    (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤
      L*((∑ p ∈ (L/3).primesLE, 1/((p:ℝ)-1)) - (if 2 ∈ S then 0 else 1)) +
      3*((y.primeCounting-(L/3).primeCounting:ℕ):ℝ) := by
  classical
  let P := (L/3).primesLE
  let A := S.filter (·∈P)
  let D := S.filter (·∉P)
  let f := fun p : ℕ ↦ (L.factorial.factorization p : ℝ)
  let z := fun p : ℕ ↦ 1/((p:ℝ)-1)
  have hsum : (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤ ∑ p∈S, f p := by
    push_cast
    rw [sum_comm]
    refine sum_le_sum fun p hp ↦ ?_
    rw [←Nat.cast_sum]
    dsimp only [f]
    exact_mod_cast valuation_sum_le_factorial (hS p hp).1 hpos
      (hc p (Nat.mem_primesLE.mpr ⟨(hS p hp).2,(hS p hp).1⟩))
  have hsplit : (∑p∈S, f p) = (∑p∈A, f p)+(∑p∈D, f p) :=
    (sum_filter_add_sum_filter_not S (fun p ↦ p∈P) f).symm
  have hA : A ⊆ P := fun p hp ↦ (mem_filter.mp hp).2
  have hz {p : ℕ} (hp : p∈P) : 0 ≤ z p := by
    have h' : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    dsimp [z]
    positivity
  have hcost : (∑p∈A, f p) ≤ (L:ℝ) * ∑p∈A, z p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp ↦ valuation_budget_le (hS p (mem_filter.mp hp).1).1 L
  have hsmall : (∑p∈A, z p) ≤ (∑p∈P, z p) - (if 2∈S then 0 else 1) := by
    by_cases h₂ : 2∈S
    · simp only [h₂,ite_true,sub_zero]
      exact sum_le_sum_of_subset_of_nonneg hA (fun p hp _ ↦ hz hp)
    · simp only [h₂,ite_false]
      have h₂P : 2∈P := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
      have hs : A ⊆ P.erase 2 := by
        intro p hp
        exact mem_erase.mpr ⟨fun he ↦ h₂ (he ▸ (mem_filter.mp hp).1), hA hp⟩
      have he := sum_le_sum_of_subset_of_nonneg (f:=z) hs (fun p hp _ ↦ hz (mem_of_mem_erase hp))
      have hadd := sum_erase_add P z h₂P
      have hz₂ : z 2=1 := by norm_num [z]
      linarith
  have hd (p : ℕ) (hp : p∈D) : f p ≤ 3 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpy⟩ := hS p hs
    have hgt : L/3<p := lt_of_not_ge (fun h ↦ hn (Nat.mem_primesLE.mpr ⟨h,hpp⟩))
    have hx : L/(p-1)<4 := (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr (by omega)
    dsimp only [f]
    exact_mod_cast (Nat.factorization_factorial_le_div_pred hpp L).trans (show L/(p-1)≤3 by omega)
  have hD : D ⊆ y.primesLE \ P := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(hS p hs).2,(hS p hs).1⟩,hn⟩
  have hcard := card_le_card hD
  rw [card_sdiff_of_subset (Nat.primesLE_mono hy),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard' : (D.card:ℝ) ≤ ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ) := by exact_mod_cast hcard
  have hterms := sum_le_sum hd
  simp only [sum_const,nsmul_eq_mul] at hterms
  have hsmall' := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) L)
  rw [hsplit] at hsum
  change (∑ t ∈ T, ((∑ p ∈ S, t.factorization p : ℕ) : ℝ)) ≤
    L*((∑ p∈P, z p)-(if 2∈S then 0 else 1)) + 3*((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)
  linarith only [hsum,hcost,hsmall',hterms,hcard']

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private theorem tangent_sum (S T : Finset ℕ) (u : ℝ) :
    exp (-log 2*u) * ((1+log 2*u)*T.card -
      log 2*∑ t∈T, ((∑ p ∈ S, t.factorization p : ℕ):ℝ)) ≤
    ∑ t∈T, weight S t := by
  have site (t : ℕ) : exp (-log 2*u) *
      (1+log 2*u-log 2*((∑ p∈S, t.factorization p:ℕ):ℝ)) ≤ weight S t := by
    let j := ∑ p∈S, t.factorization p
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (log 2*(u-(j:ℝ))))
      (exp_pos (-log 2*u)).le
    rw [←exp_add,show -log 2*u+log 2*(u-(j:ℝ)) = (j:ℝ)*(-log 2) by ring,
      exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ)<2)] at he
    change _ ≤ (1/2:ℝ)^j
    simpa only [one_div] using
      (show exp (-log 2*u)*(1+log 2*u-log 2*(j:ℝ)) ≤ (2:ℝ)⁻¹^j by linarith only [he])
  have hs := sum_le_sum (s:=T) (fun t _ ↦ site t)
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,mul_comm (T.card:ℝ)] at hs
  exact hs

private theorem affine_lower {L u N Q D W : ℝ} (hN : density*L ≤ N+D)
    (hQ : Q ≤ density*L*u+3*D) (hD : 0 ≤ D) (hu : 5/2 ≤ u)
    (hT : exp (-log 2*u) * ((1+log 2*u)*N-log 2*Q) ≤ W) :
    density*L*exp (-log 2*u) ≤ W + D := by
  let k := log 2
  let E := exp (-log 2*u)
  have hk : 0 ≤ k := log_nonneg (by norm_num)
  have hE : 0 ≤ E := (exp_pos _).le
  have hs : 0 ≤ 1+k*u := by nlinarith [mul_nonneg hk (show 0≤u by linarith)]
  have hN' := mul_le_mul_of_nonneg_left hN hs
  have hQ' := mul_le_mul_of_nonneg_left hQ hk
  have hbase : density*L ≤ ((1+k*u)*N - k*Q) + (1+(u+3)*k)*D := by
    nlinarith only [hN',hQ']
  have hc := mul_le_mul_of_nonneg_right (support_cost hu) hD
  change E * (1+(u+3)*k)*D ≤ 1*D at hc
  have hh := mul_le_mul_of_nonneg_left hbase hE
  change E * ((1+k*u)*N-k*Q) ≤ W at hT
  change density*L*E ≤ _
  linarith only [hh,hc,hT]

/-- The reciprocal sum and the weighted count of large primes close the last cofactor case. -/
theorem large_window
    (recip : ∀ {n : ℕ}, 3000000 ≤ n →
      (∑ p∈n.primesLE, 1/((p:ℝ)-1)) ≤ log (log (n:ℝ)) + 1.15)
    (S : Finset ℕ) (y x L : ℕ) (hS : ∀p∈S, p.Prime ∧ p≤y) (hp : y.Prime)
    (hy : y≤L) (h₃ : L<3*y) (hL : 9000000 ≤ L) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  classical
  let n := L/3
  let z := log (n:ℝ)
  let e : ℝ := if 2∈S then 0 else 1
  let u := supportPoint z e
  let D : ℝ := ((y.primeCounting-n.primeCounting : ℕ):ℝ)
  let src : ℝ := ((L.primeCounting-y.primeCounting:ℕ):ℝ) +
      (if 2∈S then (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else
        (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))
  have hn : 3000000 ≤ n := by dsimp [n]; omega
  have hny : n ≤ y := by dsimp [n]; omega
  have hpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0<L)
  have hz : 0<z := log_pos (by exact_mod_cast (by omega : 1<n))
  have hz' : 2.70 ≤ log z := large_log_floor hL
  have he : 0 ≤ e ∧ e ≤ 1 := by dsimp [e]; split <;> norm_num
  have hu : 5/2 ≤ u := support_size hz' he.2
  have hsource : src+D ≤ density*L*exp (-log 2*u) := by
    have h₁ := source_and_primes hL hy hny S
    change (src+D)*z ≤ 0.866*(1+e/3)*L at h₁
    have h₂ := mul_le_mul_of_nonneg_right (support_mass hz hz' he.1) hpos.le
    apply le_of_mul_le_mul_right (a := z) _ hz
    linarith only [h₁,h₂]
  obtain ⟨T,hT,hcard,hlevels⟩ := exists_bounded_levels y.primesLE
    (fun p h ↦ (Nat.mem_primesLE.mp h).2) x L (by omega)
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have hN : density*L ≤ (T.card:ℝ)+D := by
    have h := small_prime_count hL
    have hnat : L ≤ T.card + (y.primeCounting-n.primeCounting) + n.primeCounting := by
      have := Nat.monotone_primeCounting hny
      omega
    have hr : (L:ℝ) ≤ T.card + D + n.primeCounting := by dsimp only [D]; exact_mod_cast hnat
    dsimp only [n] at hr
    unfold density
    linarith
  have hQ := large_budget hL hny S hS T (fun t ht ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp (hT ht)).1).ne') hlevels
  let Q : ℝ := ∑ t∈T, ((∑ p∈S, t.factorization p:ℕ):ℝ)
  change Q ≤ (L:ℝ)*((∑ p∈n.primesLE, 1/((p:ℝ)-1))-e)+3*D at hQ
  have hsmall := mul_le_mul_of_nonneg_left (sub_le_sub_right (recip hn) e) hpos.le
  have hB : Q ≤ density*L*u+3*D := by
    dsimp only [u,supportPoint,z]
    unfold density at *
    linarith only [hQ,hsmall]
  have hJ := affine_lower hN hB (show 0≤D by dsimp [D]; positivity) hu (tangent_sum S T u)
  have hfull : ∑ t∈T, weight S t ≤ mass (weight S) x L :=
    sum_le_sum_of_subset_of_nonneg hT (fun t _ _ ↦ weight_nonneg S t)
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = src from
    rough_sum S y L hp.two_le h₃ (fun p hp ↦ (hS p hp).2)]
  linarith only [hJ,hsource,hfull]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/MiddleBudget.lean` -/

section
set_option warningAsError true
/-! Explicit prime-power budgets on the middle range of lengths. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private noncomputable def d : ℝ := 12 * log 2
private def gapUnits (p : ℕ) := 384 - (p^32).log2
private noncomputable def defect (p : ℕ) : ℝ := gapUnits p / 384
private def units (p : ℕ) := gapUnits p * 100000 / (p-1) + 1

def calibrationCandidate (p : ℕ) : Bool :=
  if p≤64 then decide p.Prime else decide (p.Coprime (Nat.factorial 64))

private theorem candidate_prime {p : ℕ} (hp : p.Prime) : calibrationCandidate p := by
  by_cases h : p≤64
  · simp [calibrationCandidate,h,hp]
  · simp only [calibrationCandidate,h,ite_false,decide_eq_true_eq]
    exact hp.coprime_factorial_of_lt (by omega)

def calibrationBlock (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => if calibrationCandidate a then f a else 0
  | j+1 => calibrationBlock f a j + calibrationBlock f (a+2^j) j

private theorem block_eq (f : ℕ → ℕ) (a j : ℕ) :
    calibrationBlock f a j = ∑ i ∈ range (2^j), if calibrationCandidate (a+i) then f (a+i) else 0 := by
  induction j generalizing a with
  | zero => simp [calibrationBlock]
  | succ j ih => simp [calibrationBlock,pow_succ,Nat.mul_two,sum_range_add,ih,Nat.add_assoc]

private theorem calibrated (f : ℕ → ℕ) : (∑p∈(4096:ℕ).primesLE, f p) ≤ calibrationBlock f 0 12 := by
  rw [block_eq]
  simp only [Nat.zero_add,←sum_filter]
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  have hn : p≠4096 := by
    rintro rfl
    exact (by decide : (2:ℕ)≠4096) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),candidate_prime hp⟩

private theorem calibration :
    (∑ p ∈ (4096:ℕ).primesLE, gapUnits p) ≤ 31104 ∧
    (∑ p ∈ (4096:ℕ).primesLE.erase 2, units p) ≤ 50304000 := by
  have he : (∑p∈(4096:ℕ).primesLE.erase 2,units p) =
      ∑p∈(4096:ℕ).primesLE, if p≠2 then units p else 0 := by
    rw [←sum_filter, filter_ne']
  rw [he]
  refine ⟨(calibrated gapUnits).trans ?_, (calibrated _).trans ?_⟩ <;>
    set_option maxRecDepth 8192 in
    set_option maxHeartbeats 0 in
    decide +kernel

private theorem d_bounds : 8.317 ≤ d ∧ d ≤ 8.318 := by
  unfold d
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

private theorem defect_cost {p : ℕ} (hp : 0<p) : d ≤ log p + d*defect p := by
  let j := (p^32).log2
  have hl : (2:ℕ)^j ≤ p^32 := (Nat.le_log2 (pow_ne_zero 32 hp.ne')).mp le_rfl
  have hh := log_le_log (by positivity : (0:ℝ)<2^j) (show (2:ℝ)^j ≤ (p:ℝ)^32 by exact_mod_cast hl)
  rw [log_pow,log_pow] at hh
  have hj : (384:ℝ) ≤ gapUnits p + (j:ℝ) := by
    exact_mod_cast (show 384 ≤ gapUnits p + j by dsimp [gapUnits,j]; omega)
  have hc := mul_le_mul_of_nonneg_left hj (log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold d defect
  norm_num1 at hh
  linarith only [hc,hh]

private theorem defect_zero {p : ℕ} (hp : 4096 ≤ p) : defect p = 0 := by
  have hh : (2:ℕ)^384 ≤ p^32 := by
    calc
      _ = 4096^32 := by rw [show (384:ℕ)=12*32 by decide,pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left hp _
  have hl := (Nat.le_log2 (n:=p^32) (by positivity)).mpr hh
  simp [defect,gapUnits,Nat.sub_eq_zero_of_le hl]

private theorem count_calibration (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) :
    ∑ p∈P, defect p ≤ 81 := by
  let T := P.filter (· ≤ 4096)
  have he : (∑p∈T,defect p) = ∑p∈P,defect p := sum_subset (filter_subset ..)
    (fun p hp hn ↦ defect_zero (by have : ¬p≤4096 := fun h ↦ hn (mem_filter.mpr ⟨hp,h⟩); omega))
  have hs : T ⊆ (4096:ℕ).primesLE := fun p hp ↦ Nat.mem_primesLE.mpr
    ⟨(mem_filter.mp hp).2,hP _ (mem_filter.mp hp).1⟩
  have hn := (sum_le_sum_of_subset (f:=gapUnits) hs).trans calibration.1
  rw [←he]
  simp only [defect,←sum_div,←Nat.cast_sum]
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hn)

private theorem moment_calibration (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ p≠2) :
    ∑ p∈P, defect p/((p:ℝ)-1) ≤ 1.31 := by
  let T := P.filter (· ≤ 4096)
  have he : (∑p∈T,defect p/((p:ℝ)-1)) = ∑p∈P,defect p/((p:ℝ)-1) :=
    sum_subset (filter_subset ..) fun p hp hn ↦ by
      rw [defect_zero (show 4096≤p by have : ¬p≤4096 := fun h ↦ hn (mem_filter.mpr ⟨hp,h⟩); omega),zero_div]
  have hs : T ⊆ (4096:ℕ).primesLE.erase 2 := by
    intro p hp
    obtain ⟨hpP,hl⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨(hP _ hpP).2,Nat.mem_primesLE.mpr ⟨hl,(hP _ hpP).1⟩⟩
  have hn := (sum_le_sum_of_subset (f:=units) hs).trans calibration.2
  have term (p : ℕ) (hp : p∈T) : defect p/((p:ℝ)-1) ≤ (units p:ℝ)/38400000 := by
    have h := ((hP _ (mem_filter.mp hp).1).1).one_lt
    have hpos : (1:ℝ)<p := by exact_mod_cast h
    have hu : gapUnits p * 100000 ≤ units p * (p-1) := by
      simpa [units,Nat.mul_comm] using (Nat.lt_mul_div_succ (gapUnits p*100000) (show 0<p-1 by omega)).le
    have hu' : (gapUnits p:ℝ)*100000 ≤ (units p:ℝ)*((p:ℝ)-1) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h.le, Nat.cast_one] using
        (Nat.cast_le.mpr hu : ((gapUnits p*100000:ℕ):ℝ)≤((units p*(p-1):ℕ):ℝ))
    unfold defect
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith only [hu']
  have hh := sum_le_sum term
  rw [←sum_div,←Nat.cast_sum] at hh
  rw [←he]
  apply hh.trans
  apply (div_le_iff₀ (by norm_num)).mpr
  norm_num1
  exact_mod_cast hn

theorem count_from_theta (m : ℕ) : (m.primeCounting:ℝ) ≤ (m:ℝ)/6+81 := by
  have h := sum_le_sum (s:=m.primesLE) fun p hp ↦ defect_cost (Nat.prime_of_mem_primesLE hp).pos
  rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
    ←Chebyshev.theta_eq_sum_primesLE_log] at h
  have hT := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) m)
  have he : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  rw [he] at hT
  have hd : 0 < d := by linarith [d_bounds.1]
  have hc := mul_le_mul_of_nonneg_left (count_calibration m.primesLE (fun _ ↦ Nat.prime_of_mem_primesLE)) hd.le
  apply le_of_mul_le_mul_left (a:=d) _ hd
  unfold d at *
  linarith only [h,hT,hc]

noncomputable def roughBase (L : ℕ) : ℝ :=
  ((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) +
    (((L/2).primeCounting-(L/3).primeCounting:ℕ):ℝ)/2

/-- The same factorial pays for odd valuations below the cutoff and prime logarithms above it. -/
private theorem coupled_budget {L : ℕ} (hL : 9216≤L) :
    d*(oddUnits L (L/3):ℝ) + (2/3)*log ((L/3:ℕ):ℝ)*roughBase L ≤
      (1.31*d-log 2)*(L:ℝ) + L*log L-L+1+2*log L+log 2 := by
  let m := L/3
  let O := m.primesLE.erase 2
  let E := L.primesLE \ m.primesLE
  let F := L.factorial.factorization
  let g (p : ℕ) := (F p:ℝ)*log p
  have hd : 0≤d := by linarith [d_bounds.1]
  have hO (p : ℕ) (hp : p∈O) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primesLE (mem_of_mem_erase hp),(mem_erase.mp hp).1⟩
  have cost (p : ℕ) (hp : p∈O) : d*(F p:ℝ) ≤ g p + (d*L)*(defect p/((p:ℝ)-1)) := by
    have pp := (hO p hp).1
    have hh := mul_le_mul_of_nonneg_right (defect_cost pp.pos) (Nat.cast_nonneg (α:=ℝ) (F p))
    have hr := mul_le_mul_of_nonneg_left (valuation_budget_le pp L)
      (mul_nonneg hd (by dsimp [defect]; positivity : 0≤defect p))
    dsimp only [g,F]
    dsimp only [F] at hh
    simp only [div_eq_mul_inv, one_mul] at hr ⊢
    linarith only [hh,hr]
  have hs := sum_le_sum cost
  rw [←mul_sum,sum_add_distrib,←mul_sum, ←Nat.cast_sum] at hs
  have hc := mul_le_mul_of_nonneg_left (moment_calibration O hO)
    (mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) L))
  have hsub : m.primesLE ⊆ L.primesLE := Nat.primesLE_mono (Nat.div_le_self ..)
  have h₂ : 2∈m.primesLE := Nat.mem_primesLE.mpr ⟨by dsimp [m]; omega,Nat.prime_two⟩
  have hf := sum_sdiff hsub (f:=g)
  have htwo := sum_erase_add m.primesLE g h₂
  have htotal : (∑p∈O,g p) + g 2 + ∑p∈E,g p = log (L.factorial:ℝ) := by
    dsimp [O,E]
    rw [htwo,add_comm,hf]
    exact factorial_log_sum L
  have hlog : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast (show 1≤ m by dsimp [m]; omega))
  have hE := sum_le_sum (s:=E) (f:=fun _ ↦ log (m:ℝ)) (g:=g) fun p hp ↦ by
    obtain ⟨hpL,hpm⟩ := mem_sdiff.mp hp
    have pp := Nat.prime_of_mem_primesLE hpL
    have hlt : m<p := by by_contra! h; exact hpm (Nat.mem_primesLE.mpr ⟨h,pp⟩)
    have hF : 1 ≤ F p := (pp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
      (by simpa using pp.dvd_factorial.mpr (Nat.le_of_mem_primesLE hpL))
    have hl := log_le_log (by exact_mod_cast (show 0< m by omega)) (by exact_mod_cast hlt.le : (m:ℝ)≤p)
    exact hl.trans (le_mul_of_one_le_left (log_natCast_nonneg p) (by exact_mod_cast hF))
  rw [sum_const,nsmul_eq_mul,show E.card=L.primeCounting-m.primeCounting by
    simp [E,card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting]] at hE
  have har : (2/3)*roughBase L ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) := by
    have hh : (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
    unfold roughBase
    dsimp only [m] at *
    linarith
  have hh := mul_le_mul_of_nonneg_right har hlog
  have hv := factorial_digit_error Nat.prime_two (show 0<L by omega)
  norm_num only [Nat.cast_ofNat, sub_self, Nat.cast_one, show (2:ℝ)-1=1 by norm_num,div_one] at hv
  have upper := (log_factorial_bounds L (by omega)).2
  change d*(oddUnits L m:ℝ) ≤ _ at hs
  change _ + (F 2:ℝ)*log 2 + _ = _ at htotal
  dsimp only [F,m] at *
  linarith only [hs,hc,htotal,hE,hh,hv,upper]

/-- The logarithmic budget has constant coefficients throughout the middle range. -/
theorem normalized_budget {L : ℕ} (hl : 9216≤L) (hu : L≤9000000) :
    let z := log ((L/3:ℕ):ℝ)
    (oddUnits L (L/3):ℝ)+0.08*z*roughBase L ≤ (1.241+0.121*z)*L := by
  let m := L/3
  let z := log (m:ℝ)
  have hm : 3072≤ m := by dsimp [m]; omega
  have hz : 0≤z := log_nonneg (by exact_mod_cast (show 1≤ m by omega))
  have hL : (9216:ℝ)≤L := by exact_mod_cast hl
  have hpos : (0:ℝ)<L := by linarith
  have hlog := log_le_log hpos (show (L:ℝ)≤2^24 by exact_mod_cast (show L≤2^24 by omega))
  rw [log_pow] at hlog
  norm_num1 at hlog
  have hb : log (L:ℝ) ≤ 17 := by linarith [log_two_lt_d9]
  have hr : (L:ℝ) ≤ (193/64)*(m:ℝ) := by
    have hh : 64*L ≤ 193*m := by dsimp [m]; omega
    have hh' : (64:ℝ)*L ≤ 193*m := by exact_mod_cast hh
    linarith
  have hlog' := log_le_log hpos hr
  rw [log_mul (by norm_num) (by exact_mod_cast (show m≠0 by omega))] at hlog'
  have ht := log_le_log (by norm_num : (0:ℝ)<(193/64)^5)
    (by norm_num : (193/64:ℝ)^5 ≤ 2^8)
  rw [log_pow,log_pow] at ht
  norm_num1 at ht
  have hlz : log (L:ℝ) ≤ z+1.11 := by dsimp only [z]; linarith [log_two_lt_d9]
  have hrL := mul_le_mul_of_nonneg_right hlz hpos.le
  have htot := coupled_budget hl
  change d*_+(2/3)*z*_ ≤ _ at htot
  have hdc : d*0.121 ≥ 1 := by linarith [d_bounds.1]
  have hdd : d*0.08 ≤ 2/3 := by linarith [d_bounds.2]
  have hconst : (1.31*d-log 2)+0.114 ≤ d*1.241 := by linarith [d_bounds.2,log_two_gt_d9]
  have hzc := mul_le_mul_of_nonneg_right hdc (mul_nonneg hz hpos.le)
  have hcc := mul_le_mul_of_nonneg_right hconst hpos.le
  have hv : 0≤roughBase L := by dsimp [roughBase]; positivity
  have hvc := mul_le_mul_of_nonneg_right hdd (mul_nonneg hz hv)
  apply le_of_mul_le_mul_left (a:=d) _ (by linarith [d_bounds.1])
  change d*((oddUnits L m:ℝ)+0.08*z*roughBase L) ≤ d*((1.241+0.121*z)*L)
  dsimp only [m] at *
  linarith only [htot,hrL,hzc,hvc,hcc,hb,hL,log_two_lt_d9]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/SieveBounds.lean` -/

section
set_option warningAsError true
/-! Discrepancies and reserves for the weighted sieve. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

/-- The upper discrepancy saves more mass after the first two primes. -/
noncomputable def gap (y L : ℕ) : ℝ :=
  if 3 ≤ y ∧ 8 ≤ L then 2 else if 2 ≤ y ∧ 2 ≤ L then 3/2 else 1

noncomputable def discrepancy (S : Finset ℕ) (x L : ℕ) : ℝ :=
  mass (weight S) x L - mass (weight S) 0 L

def Bounds (S : Finset ℕ) (y : ℕ) : Prop := ∀ x L, 0 < L →
  -reserve S y L ≤ discrepancy S x L ∧ discrepancy S x L ≤ reserve S y L - gap y L

private lemma gap_ge_one (y L : ℕ) : 1 ≤ gap y L := by
  unfold gap
  split_ifs <;> norm_num

noncomputable def excess (p y r : ℕ) : ℝ :=
  if r = 0 then 1 else if 3 ≤ y ∧ 8 ≤ r ∨ 2 ≤ y ∧ 2 ≤ r ∧ p ≤ r then 0 else 1/2

private lemma excess_le_one (p y r : ℕ) : excess p y r ≤ 1 := by
  unfold excess
  split_ifs <;> norm_num

private lemma excess_le_half (p y : ℕ) {r : ℕ} (hr : 0 < r) : excess p y r ≤ 1/2 := by
  simp only [excess, ne_of_gt hr, ite_false]
  split <;> norm_num

private lemma excess_step (p y r : ℕ) (hr : 0 < r) (hp : 0 < p) :
    (1 - gap y r + excess p y (r/p))/2 ≤ excess p y r := by
  have hu := excess_le_one p y (r/p)
  have hg := gap_ge_one y r
  by_cases hd : 3 ≤ y ∧ 8 ≤ r ∨ 2 ≤ y ∧ 2 ≤ r ∧ p ≤ r
  · rw [show excess p y r = 0 by simp [excess,hr.ne',hd]]
    rcases hd with h | ⟨hy,hr',hp'⟩
    · rw [show gap y r = 2 by simp [gap,h]]
      linarith
    · have hq := excess_le_half p y (Nat.div_pos hp' hp)
      have hg' : 3/2 ≤ gap y r := by
        simp only [gap,hy,hr',and_self,ite_true]
        split <;> norm_num
      linarith
  · rw [show excess p y r = 1/2 by simp [excess,hr.ne',hd]]
    linarith

/-- The quotients of an interval of r or r+1 sites again have one of two lengths. -/
lemma quotient_lengths (a r l : ℕ) {p : ℕ} (hp : 0 < p) (hl : l=r ∨ l=r+1) :
    (a+l)/p-a/p = r/p ∨ (a+l)/p-a/p = r/p+1 := by
  have hle : a/p+r/p ≤ (a+l)/p :=
    (Nat.div_add_div_le_add_div (x:=a) (y:=r) (z:=p)).trans (Nat.div_le_div_right (by omega))
  have ha : a < (a/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hr : r < (r/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have htot : a+l < (a/p+r/p+2)*p := by
    have he : (a/p+r/p+2)*p=(a/p+1)*p+(r/p+1)*p := by ring
    omega
  have hhi := (Nat.div_lt_iff_lt_mul hp).mpr htot
  clear htot ha hr hl
  generalize (a+l)/p = b at hle hhi ⊢
  generalize a/p = u at hle hhi ⊢
  generalize r/p = v at hle hhi ⊢
  omega

private lemma mass_with_endpoint {S : Finset ℕ} {a r l : ℕ} (hl : l=r ∨ l=r+1) :
    mass (weight S) a r ≤ mass (weight S) a l ∧
      mass (weight S) a l ≤ mass (weight S) a r + 1 := by
  obtain rfl | rfl := hl
  · exact ⟨le_rfl, by linarith⟩
  · rw [mass_add_one]
    have h₀ := weight_nonneg S (a+r+1)
    have h₁ := weight_le_one S (a+r+1)
    constructor <;> linarith

/-- Resolve every deeper p-power at once, retaining a possible final endpoint. -/
theorem loss_envelope {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (hOld : Bounds S (p-1)) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    let E := mass (loss S p) a l - mass (loss S p) 0 r;
    -(reserve (insert p S) p r)/2 ≤ E ∧
      E ≤ reserve (insert p S) p r / 2 + excess p (p-1) r := by
  dsimp only
  induction r using Nat.strong_induction_on generalizing a l with
  | ind r ih =>
    by_cases hr : r=0
    · subst r
      rcases hl with rfl | rfl
      · simp [reserve, excess]
      · rw [mass_add_one, mass_zero, mass_zero]
        simp only [add_zero, zero_add, sub_zero, reserve, mass_zero, neg_zero, zero_div, excess,
          ite_true]
        exact loss_bounds hn _
    · have hrpos := Nat.pos_of_ne_zero hr
      have hlt := Nat.div_lt_self hrpos hp.one_lt
      obtain ⟨hlo,hhi⟩ := ih (r/p) hlt (a/p) ((a+l)/p-a/p) (quotient_lengths a r l hp.pos hl)
      obtain ⟨h₁,h₂⟩ := mass_with_endpoint (S:=S) (a:=a) hl
      obtain ⟨h₃,h₄⟩ := hOld a r hrpos
      unfold discrepancy at h₃ h₄
      have h₅ := excess_step p (p-1) r hrpos hp.pos
      rw [mass_loss hp hn a l, mass_loss hp hn 0 r, reserve_insert hp hn]
      simp only [Nat.zero_div, zero_add, tsub_zero]
      constructor <;> linarith

theorem loss_lower_credit {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ S)
    (hOld : Bounds S (p-1)) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    (reserve S (p-1) r + discrepancy S a r)/2 - reserve (insert p S) p r / 2 ≤
      mass (loss S p) a l - mass (loss S p) 0 r := by
  have hh := (loss_envelope hp hn hOld (r/p) (a/p) ((a+l)/p-a/p)
    (quotient_lengths a r l hp.pos hl)).1
  have hle := (mass_with_endpoint (S:=S) (a:=a) hl).1
  rw [mass_loss hp hn a l, mass_loss hp hn 0 r, reserve_insert hp hn]
  simp only [Nat.zero_div, zero_add, tsub_zero, discrepancy]
  linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

lemma reserve_one_le (S : Finset ℕ) (y : ℕ) {L : ℕ} (hL : 0<L) : 1 ≤ reserve S y L := by
  have he := single_le_sum (s:=window 0 L) (f:=fun t ↦ if smooth y t then weight S t else 0)
    (fun t _ ↦ by split <;> first | exact weight_nonneg _ _ | rfl)
    (show 1 ∈ window 0 L from mem_Ioc.mpr ⟨by decide,by omega⟩)
  simpa [smooth,reserve,mass] using he

lemma reserve_mono (S : Finset ℕ) {y z : ℕ} (hy : y ≤ z) (L : ℕ) :
    reserve S y L ≤ reserve S z L := by
  unfold reserve mass
  refine sum_le_sum fun t _ ↦ ?_
  by_cases h : smooth y t
  · have hh : smooth z t := fun p hp ↦ (h p hp).trans hy
    simp [h,hh]
  · simp only [h,ite_false]
    split <;> first | exact weight_nonneg _ _ | rfl

lemma reserve_inactive {S : Finset ℕ} {p L : ℕ} (hp : p.Prime) (hn : p ∉ S) (hL : p≤L) :
    reserve S (p-1) L + 1 ≤ reserve S p L := by
  let f := fun t ↦ (if smooth p t then weight S t else 0) -
    (if smooth (p-1) t then weight S t else 0)
  have hn₀ (t : ℕ) : 0 ≤ f t := by
    by_cases h : smooth (p-1) t
    · have hh : smooth p t := fun q hq ↦ (h q hq).trans (Nat.sub_le ..)
      simp [f,h,hh]
    · simp only [f,h,ite_false,sub_zero]
      split <;> first | exact weight_nonneg _ _ | rfl
  have hnot : ¬smooth (p-1) p := by
    intro h
    have h' := h p (by simp [hp.primeFactors])
    have := hp.pos
    omega
  have h₁ : weight S p = 1 := by simpa [hn] using (weight_prime_pow (S:=S) hp 1)
  have he := single_le_sum (s:=window 0 L) (f:=f) (fun t _ ↦ hn₀ t)
    (show p∈window 0 L from mem_Ioc.mpr ⟨hp.pos,by omega⟩)
  have hp' : smooth p p := by simp [smooth,hp.primeFactors]
  simp only [f,hp',hnot,ite_true,ite_false,sub_zero,h₁,sum_sub_distrib] at he
  unfold reserve mass
  linarith

@[simp] lemma discrepancy_empty (x L : ℕ) : discrepancy ∅ x L = 0 := by
  simp [discrepancy,mass,window]

private lemma empty_loss_discrepancy (p : ℕ) (hp : p.Prime) (r a l : ℕ) (hl : l=r ∨ l=r+1) :
    0 ≤ mass (loss ∅ p) a l - mass (loss ∅ p) 0 r ∧
      mass (loss ∅ p) a l - mass (loss ∅ p) 0 r ≤ 1 := by
  induction r using Nat.strong_induction_on generalizing a l with
  | ind r ih =>
    by_cases hr : r=0
    · subst r
      rcases hl with rfl | rfl
      · simp
      · rw [mass_add_one,mass_zero,mass_zero]
        simpa using loss_bounds (S:=∅) (p:=p) (by simp) (a+1)
    · obtain ⟨h₁,h₂⟩ := ih (r/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hr) hp.one_lt)
        (a/p) ((a+l)/p-a/p) (quotient_lengths a r l hp.pos hl)
      rw [mass_loss hp (by simp) a l, mass_loss hp (by simp) 0 r]
      simp only [Nat.zero_div,zero_add,tsub_zero]
      have hh (u v : ℕ) : mass (weight ∅) u v = v := by simp [mass,window]
      rw [hh,hh]
      rcases hl with rfl | rfl <;> push_cast <;> constructor <;> linarith

lemma discrepancy_singleton {p : ℕ} (hp : p.Prime) (x L : ℕ) :
    -1 ≤ discrepancy {p} x L ∧ discrepancy {p} x L ≤ 0 := by
  have he := empty_loss_discrepancy p hp (L/p) (x/p) ((x+L)/p-x/p)
    (quotient_lengths x L L hp.pos (Or.inl rfl))
  have hh : mass (weight ∅) x L = mass (weight ∅) 0 L := by simp [mass,window]
  unfold discrepancy
  rw [show ({p}:Finset ℕ) = insert p ∅ by rfl, mass_insert hp (by simp),mass_insert hp (by simp)]
  simp only [Nat.zero_div,zero_add,tsub_zero,hh]
  constructor <;> linarith

lemma set_at_two {S : Finset ℕ} (hS : ∀ q∈S, q.Prime ∧ q≤2) : S=∅ ∨ S={2} := by
  by_cases h : 2∈S
  · right
    exact Subset.antisymm (fun p hp ↦ mem_singleton.mpr (by have hh := hS p hp; have := hh.1.two_le; omega))
      (singleton_subset_iff.mpr h)
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hp,hle⟩ := hS q hq
    exact h ((le_antisymm hle hp.two_le) ▸ hq)

lemma two_discrepancy {S : Finset ℕ} (hS : ∀ q∈S, q.Prime ∧ q≤2) (a L : ℕ) :
    -1 ≤ discrepancy S a L ∧ discrepancy S a L ≤ 0 := by
  rcases set_at_two hS with rfl | rfl
  · simp
  · exact discrepancy_singleton Nat.prime_two a L

/-- The first powers of two give an explicit lower bound for the smooth reserve. -/
private lemma two_powers (S : Finset ℕ) (k L : ℕ) (hL : 2^k ≤ L) :
    (∑ j ∈ range (k+1), (1/2:ℝ)^j) ≤ reserve S 2 L := by
  let f := fun t ↦ if smooth 2 t then weight S t else 0
  let T := (range (k+1)).image (fun j ↦ 2^j)
  have hT : T ⊆ window 0 L := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    refine mem_Ioc.mpr ⟨by positivity, ?_⟩
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    simpa using (Nat.pow_le_pow_right (by decide:0<2) hl).trans hL
  have hh : (∑ t ∈ T, f t) ≤ reserve S 2 L :=
    sum_le_sum_of_subset_of_nonneg hT (fun t _ _ ↦ by dsimp only [f]; split <;> first | exact weight_nonneg _ _ | rfl)
  change (∑ t ∈ (range (k+1)).image (fun j ↦ 2^j), f t) ≤ _ at hh
  rw [sum_image (by intro i _ j _ hij; exact Nat.pow_right_injective (by decide : 1 < 2) hij)] at hh
  refine le_trans (sum_le_sum fun j _ ↦ ?_) hh
  have hs : smooth 2 (2^j) := by
    intro p hp
    by_cases hj : j=0
    · simp [hj] at hp
    · simp [Nat.primeFactors_pow _ hj, Nat.prime_two.primeFactors] at hp
      omega
  simp only [f,hs,ite_true,weight_prime_pow Nat.prime_two]
  split <;> first | rfl | exact pow_le_one₀ (by norm_num) (by norm_num)

lemma reserve_two (S : Finset ℕ) {L : ℕ} (hL : 2≤L) : 3/2 ≤ reserve S 2 L := by
  have h := two_powers S 1 L (by simpa using hL)
  norm_num [sum_range_succ] at h ⊢
  exact h

lemma reserve_eight (S : Finset ℕ) {L : ℕ} (hL : 8≤L) : 15/8 ≤ reserve S 2 L := by
  have h := two_powers S 3 L (by simpa using hL)
  norm_num [sum_range_succ] at h ⊢
  exact h

lemma initial_bounds {S : Finset ℕ} {y : ℕ} (hy : y≤2) (hS : ∀ q∈S, q.Prime ∧ q≤y) : Bounds S y := by
  intro a L hL
  obtain ⟨h₁,h₂⟩ := two_discrepancy (fun q hq ↦ ⟨(hS q hq).1,(hS q hq).2.trans hy⟩) a L
  have h₃ := reserve_one_le S y hL
  refine ⟨by linarith, ?_⟩
  by_cases hh : 2 ≤ y ∧ 2 ≤ L
  · have eh : y = 2 := by omega
    subst y
    have hr := reserve_two S hh.2
    have hg : gap 2 L = 3/2 := by simp [gap,hh]
    rw [hg]
    linarith
  · have hg : gap y L = 1 := by simp [gap,hh,show ¬ (3 ≤ y ∧ 8 ≤ L) by omega]
    rw [hg]
    linarith

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Sieve.lean` -/

section
set_option warningAsError true
/-! Moving a weighted count from the initial segment to every interval of the same length. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

private def small : Finset ℕ := {2,3,5,7}
private def expo (T : Finset ℕ) (n : ℕ) := ∑ p ∈ T, (n.gcd 420).factorization p
private def scaled (T : Finset ℕ) (n : ℕ) := 2^(5-expo T n)
private def total (T : Finset ℕ) (a k : ℕ) := ∑ j ∈ range k, scaled T (a+j+1)

private lemma small_eq : (420:ℕ).primeFactors = small := by decide +kernel

private lemma exponent_small (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.gcd 420).factorization p) = expo (S ∩ small) n := by
  symm
  apply sum_subset inter_subset_left
  intro p hp hn
  have hout : p ∉ small := fun h ↦ hn (mem_inter.mpr ⟨hp,h⟩)
  apply not_ne_iff.mp
  intro h
  have hm : p ∈ (n.gcd 420).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact h
  apply hout
  rw [←small_eq]
  exact Nat.primeFactors_mono (Nat.gcd_dvd_right n 420) (by decide) hm

private lemma exponent_bound (S : Finset ℕ) (n : ℕ) : expo (S ∩ small) n ≤ 5 := by
  have hpos : 0 < n.gcd 420 := Nat.gcd_pos_of_pos_right _ (by decide)
  calc
    _ ≤ ∑ p ∈ S ∩ small, (420:ℕ).factorization p :=
      sum_le_sum fun p _ ↦ (Nat.factorization_le_iff_dvd hpos.ne' (by decide)).mpr
        (Nat.gcd_dvd_right n 420) p
    _ ≤ ∑ p ∈ small, (420:ℕ).factorization p := sum_le_sum_of_subset inter_subset_right
    _ = 5 := by decide +kernel

private lemma cast_scaled (S : Finset ℕ) (n : ℕ) :
    (scaled (S ∩ small) n : ℝ) = 32 * weight S (n.gcd 420) := by
  have he := exponent_bound S n
  rw [weight,exponent_small]
  unfold scaled
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hplus : (5-expo (S ∩ small) n) + expo (S ∩ small) n = 5 := by omega
  have hh := congrArg (fun e : ℕ ↦ (2:ℝ)^e) hplus
  rw [pow_add] at hh
  rw [one_div,inv_pow,←div_eq_mul_inv]
  apply (eq_div_iff (by positivity)).mpr
  norm_num at hh
  exact hh

private lemma upper_scaled (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    32 * weight S n ≤ (scaled (S ∩ small) n : ℝ) := by
  rw [cast_scaled]
  have hg : 0 < n.gcd 420 := Nat.gcd_pos_of_pos_right _ (by decide)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (sum_le_sum fun p (_ : p ∈ S) ↦
    (Nat.factorization_le_iff_dvd hg.ne' hn.ne').mpr (Nat.gcd_dvd_left n 420) p)

private lemma small_exact (S : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 7) :
    (scaled (S ∩ small) n : ℝ) = 32*weight S n := by
  have hd : n ∣ 420 := by interval_cases n <;> decide
  rw [cast_scaled,Nat.gcd_eq_left hd]

private lemma periodic_scaled (T : Finset ℕ) (a j : ℕ) :
    scaled T (a%420+j+1) = scaled T (a+j+1) := by
  have e : Nat.ModEq 420 (a%420+j+1) (a+j+1) :=
    ((Nat.mod_modEq a 420).add_right j).add_right 1
  unfold scaled expo
  rw [e.gcd_eq]

private lemma window_sum (f : ℕ→ℝ) (a k : ℕ) :
    (∑ j ∈ range k, f (a+j+1)) = mass f a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,mass_add_one]

private theorem short_table :
    ∀ a ∈ range 420, ∀ T ∈ small.powerset, ∀ k ∈ Icc 3 7,
      total T a (k+1) + 32 ≤ 2*total T 0 k := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem short_mass (S : Finset ℕ) (a K : ℕ) (hlo : 3 ≤ K) (hhi : K ≤ 7) :
    mass (weight S) a (K+1)+1 ≤ 2*mass (weight S) 0 K := by
  let T := S ∩ small
  have he := short_table (a%420) (mem_range.mpr (Nat.mod_lt _ (by decide))) T
    (mem_powerset.mpr inter_subset_right) K (mem_Icc.mpr ⟨hlo,hhi⟩)
  have hu : 32 * mass (weight S) a (K+1) ≤ (total T (a%420) (K+1) : ℝ) := by
    rw [←window_sum, mul_sum, total, Nat.cast_sum]
    exact sum_le_sum fun j _ ↦ (periodic_scaled T a j).symm ▸ upper_scaled S (by omega)
  have hl : (total T 0 K : ℝ) = 32*mass (weight S) 0 K := by
    rw [←window_sum,mul_sum,total,Nat.cast_sum]
    exact sum_congr rfl fun j hj ↦ small_exact S (by omega) (by have := mem_range.mp hj; omega)
  have hf : (total T (a%420) (K+1) : ℝ) + 32 ≤ 2*(total T 0 K : ℝ) := by exact_mod_cast he
  linarith

end ErdosSuranyi708.GeometricSieve

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

/-- For large cutoffs the initial nonsmooth inputs are primes and twice primes. -/
def LastCase : Prop := ∀ (S : Finset ℕ) (y x L : ℕ), (∀ q ∈ S, q.Prime ∧ q ≤ y) →
  y.Prime → y ≤ L → L < 3*y →
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬ smooth y t), weight S t) ≤ mass (weight S) x L

private lemma nonsmooth_iff (S : Finset ℕ) (y x L : ℕ) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬ smooth y t), weight S t) ≤ mass (weight S) x L ↔
      -reserve S y L ≤ discrepancy S x L := by
  have he : (∑ t ∈ (window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) +
      reserve S y L = mass (weight S) 0 L := by
    rw [sum_filter, reserve, mass, ← sum_add_distrib, mass]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases h : smooth y t <;> simp [h]
  unfold discrepancy
  constructor <;> intro h <;> linarith

private lemma reserve_full (S : Finset ℕ) {y L : ℕ} (hL : L≤y) :
    reserve S y L = mass (weight S) 0 L := by
  unfold reserve mass
  apply sum_congr rfl
  intro t ht
  have hm := mem_Ioc.mp ht
  have hs : smooth y t := fun p hp ↦ (Nat.le_of_dvd hm.1 (Nat.dvd_of_mem_primeFactors hp)).trans (by omega)
  simp [hs]

private lemma initial_same {S : Finset ℕ} {p L : ℕ} (hn : p∉S) (hL : L<p) :
    mass (weight (insert p S)) 0 L = mass (weight S) 0 L := by
  apply sum_congr rfl
  intro t ht
  have hm := (mem_Ioc.mp ht).2
  simp [weight_insert hn, Nat.factorization_eq_zero_of_lt (show t<p by omega)]

private lemma discrepancy_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p∉S) (x L : ℕ) :
    discrepancy (insert p S) x L = discrepancy S x L -
      (mass (loss S p) (x/p) ((x+L)/p-x/p) - mass (loss S p) 0 (L/p)) := by
  simp only [discrepancy, mass_insert hp hn, Nat.zero_div, zero_add, tsub_zero]
  ring

private lemma short_loss {S : Finset ℕ} {p a K l : ℕ} (hp : p.Prime) (hn : p∉S)
    (hlo : 3≤K) (hhi : K≤7) (hK : K<p) (hl : l=K ∨ l=K+1) :
    mass (loss S p) a l - mass (loss S p) 0 K ≤ reserve (insert p S) p K/2 := by
  obtain ⟨h₁,h₂⟩ := loss_bounds hn (a/p+1)
  have he := quotient_lengths a K l hp.pos hl
  rw [Nat.div_eq_of_lt hK] at he
  have h₂' : mass (loss S p) (a/p) ((a+l)/p-a/p) ≤ 1 := by
    rcases he with h | h
    · simp [h]
    · rw [h, mass_add_one, mass_zero]
      simpa using h₂
  have hm : mass (weight S) a l ≤ mass (weight S) a (K+1) := by
    rcases hl with h | h
    · rw [h,mass_add_one]
      linarith [weight_nonneg S (a+K+1)]
    · rw [h]
  have ht := short_mass S a K hlo hhi
  rw [mass_loss hp hn a l, mass_loss hp hn 0 K, reserve_full _ hK.le, initial_same hn hK]
  simp only [Nat.zero_div,zero_add,tsub_zero,Nat.div_eq_of_lt hK,mass_zero,add_zero]
  linarith

private lemma gap_eq_prev {p L : ℕ} (hp : 3≤p) (h : ¬(p=3 ∧ 8≤L)) : gap p L = gap (p-1) L := by
  unfold gap
  split_ifs <;> first | rfl | omega

private theorem bounds_active (terminal : LastCase) {S : Finset ℕ} {p : ℕ}
    (hP : ∀q∈S, q.Prime ∧ q ≤ p-1) (h₃ : 3≤p) (hp : p.Prime) (hn : p∉S)
    (hOld : Bounds S (p-1)) : Bounds (insert p S) p := by
  intro x L hL
  let K := L/p
  let a := x/p
  let l := (x+L)/p-x/p
  have hl : l=K ∨ l=K+1 := quotient_lengths x L L hp.pos (Or.inl rfl)
  obtain ⟨holdL,holdU⟩ := hOld x L hL
  obtain ⟨hlossL,hlossU⟩ := loss_envelope hp hn hOld K a l hl
  have hD : discrepancy (insert p S) x L = discrepancy S x L -
      (mass (loss S p) a l - mass (loss S p) 0 K) := discrepancy_insert hp hn x L
  have hR : reserve (insert p S) p L = reserve S (p-1) L + reserve (insert p S) p K/2 :=
    reserve_insert hp hn L
  constructor
  · by_cases hfit : L<p
    · rw [reserve_full _ hfit.le,discrepancy]
      linarith [mass_nonneg (weight_nonneg (insert p S)) x L]
    by_cases hterminal : K≤2
    · apply (nonsmooth_iff _ _ _ _).mp
      apply terminal _ _ _ _ _ hp (by omega)
      · have he : L/p < 3 := by omega
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp.pos).mp he
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq'
        · exact ⟨hp, le_rfl⟩
        · exact ⟨(hP q hq').1,(hP q hq').2.trans (Nat.sub_le ..)⟩
    by_cases hs : K≤7 ∧ K<p
    · have hbound := short_loss (a:=a) hp hn (by omega : 3≤K) hs.1 hs.2 hl
      linarith
    · have he : excess p (p-1) K = 0 := by
        by_cases ht : 8≤K
        · by_cases hq : 3≤p-1
          · simp [excess,show K≠0 by omega,hq,ht]
          · simp [excess,show K≠0 by omega,show 2≤p-1 by omega,show 2≤K by omega,show p≤K by omega]
        · simp [excess,show K≠0 by omega,show 2≤p-1 by omega,show 2≤K by omega,show p≤K by omega]
      rw [he] at hlossU
      linarith
  · by_cases hspec : p=3 ∧ 8≤L
    · obtain ⟨rfl,h8⟩ := hspec
      have hK : 2≤K := (Nat.le_div_iff_mul_le (by decide:0<3)).mpr (by omega)
      have hr := reserve_eight S h8
      have hk := reserve_two S hK
      have h₂ := two_discrepancy hP a K
      have h₂' := two_discrepancy hP x L
      have hcredit := loss_lower_credit hp hn hOld K a l hl
      have hg : gap 3 L = 2 := by simp [gap,h8]
      norm_num at hR hcredit
      rw [hg]
      linarith
    · rw [gap_eq_prev h₃ hspec]
      linarith

private theorem bounds_inactive {S : Finset ℕ} {p : ℕ} (h₃ : 3≤p) (hn : p∉S)
    (hOld : Bounds S (p-1)) : Bounds S p := by
  intro x L hL
  obtain ⟨hd₁,hd₂⟩ := hOld x L hL
  have hr := reserve_mono S (Nat.sub_le p 1) L
  refine ⟨by linarith, ?_⟩
  by_cases hh : p=3 ∧ 8≤L
  · obtain ⟨rfl,h₈⟩ := hh
    have hi := reserve_inactive Nat.prime_three hn (by omega : 3≤L)
    have h₁ : gap 3 L = 2 := by simp [gap,h₈]
    have h₂ : gap (3-1) L = 3/2 := by simp [gap,show 2≤L by omega]
    rw [h₁]
    rw [h₂] at hd₂
    linarith
  · rw [gap_eq_prev h₃ hh]
    linarith

theorem bounds_of_lastCase (terminal : LastCase) (y : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q≤y) : Bounds S y := by
  induction y generalizing S with
  | zero => exact initial_bounds (by decide) hS
  | succ y ih =>
    by_cases hy : y+1≤2
    · exact initial_bounds hy hS
    · by_cases hnew : y+1∈S
      · have hold (q : ℕ) (hq : q∈S.erase (y+1)) : q.Prime ∧ q≤y := by
          obtain ⟨hn,hm⟩ := mem_erase.mp hq
          obtain ⟨hp,hq'⟩ := hS q hm
          exact ⟨hp,by omega⟩
        have hh := bounds_active terminal (S:=S.erase (y+1)) (p:=y+1) (by simpa using hold)
          (by omega) (hS _ hnew).1 (by simp) (by simpa using ih _ hold)
        simpa [insert_erase hnew] using hh
      · have hold (q : ℕ) (hq : q∈S) : q.Prime ∧ q≤y := by
          obtain ⟨hp,hle⟩ := hS q hq
          have hn : q≠y+1 := fun e ↦ hnew (e ▸ hq)
          exact ⟨hp,by omega⟩
        exact bounds_inactive (by omega) hnew (by simpa using ih _ hold)

theorem nonsmooth_le_of_lastCase (terminal : LastCase) (S : Finset ℕ) (y x L : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hL : 0 < L) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬∀ q ∈ t.primeFactors, q ≤ y), weight S t) ≤
      ∑ t ∈ window x L, weight S t :=
  (nonsmooth_iff S y x L).mpr ((bounds_of_lastCase terminal y S hS x L hL).1)

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Parity.lean` -/

section
set_option warningAsError true
/-! The 2-adic weight of an interval lies above a clipped supporting line. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset

theorem odd_weight (n : ℕ) : weight {2} (2*n+1) = 1 := by
  have hd : ¬2 ∣ 2*n+1 := by omega
  simp [weight, Nat.factorization_eq_zero_of_not_dvd hd]

theorem even_mass (n : ℕ) :
    mass (weight {2}) 0 (2*n) = n + mass (weight {2}) 0 n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, mass_add_one, mass_add_one, ih, mass_add_one (weight {2}) 0 n]
    simp only [zero_add, odd_weight, Nat.cast_succ]
    rw [show 2*n+1+1 = 2*(n+1) by omega, weight_mul _ (by decide) (by omega)]
    have h : weight {2} 2 = 1/2 := by simp [weight, Nat.prime_two.factorization]
    rw [h]
    ring

theorem initial_parity (n : ℕ) :
    2/3*(n:ℝ) ≤ mass (weight {2}) 0 n ∧ mass (weight {2}) 0 n ≤ 2/3*((n:ℝ)+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · subst n; norm_num
    obtain ⟨hl,hu⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
    · generalize n/2 = k at *
      rw [hn, even_mass]
      push_cast
      constructor <;> linarith
    · generalize n/2 = k at *
      rw [hn, mass_add_one, zero_add, odd_weight, even_mass]
      push_cast
      constructor <;> linarith

private theorem parity_mass (B : Finset ℕ) (hB : B=∅ ∨ B={2}) (x L : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    c*(L-2) ≤ mass (weight B) x L ∧ mass (weight B) x L ≤ c*(L+1) := by
  rcases hB with rfl | rfl
  · simp [mass,window]
  · obtain ⟨ha,hb⟩ := discrepancy_singleton Nat.prime_two x L
    obtain ⟨hc,hd⟩ := initial_parity L
    simp only [mem_singleton, ite_true, discrepancy] at *
    constructor <;> linarith

/-- Powers above the supporting line can be cut off at each prime. -/
private lemma clipped_line (P : Finset ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (k+1:ℕ) ≤ (2:ℝ)^k * (1/2:ℝ)^(∑ p ∈ P, v p) + ∑ p ∈ P, (min (k+1) (v p) : ℕ) := by
  by_cases h : ∀ p∈P, v p ≤ k+1
  · have he : (∑ p∈P, (min (k+1) (v p) : ℕ)) = ∑ p∈P,v p :=
      sum_congr rfl fun p hp ↦ min_eq_right (h p hp)
    rw [he]
    let j := ∑ p∈P, v p
    by_cases hj : j ≤ k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hpow : (d:ℝ)+1 ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d))
      change ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k*(1/2:ℝ)^j+j
      rw [hd,pow_add,mul_right_comm,mul_comm ((2:ℝ)^j),←mul_pow]
      norm_num
      linarith
    · change ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k*(1/2:ℝ)^j+j
      have hh : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1≤j by omega)
      push_cast
      linarith [show 0 ≤ (2:ℝ)^k*(1/2:ℝ)^j by positivity]
  · push Not at h
    obtain ⟨p,hp,hv⟩ := h
    have hs := single_le_sum (s:=P) (f:=fun q ↦ (min (k+1) (v q) : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hp
    rw [min_eq_left hv.le] at hs
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hs)

private theorem levels_clip {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) (K : ℕ) :
    ((Icc 1 K).filter (fun j ↦ p^j ∣ t)).card = min K (t.factorization p) := by
  have he : (Icc 1 K).filter (fun j ↦ p^j ∣ t) = Icc 1 (min K (t.factorization p)) := by
    ext j
    simp [hp.pow_dvd_iff_le_factorization ht, and_assoc]
  simp [he]

theorem level_mass (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L j : ℕ) :
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) =
      mass (weight B) (x/p^j) ((x+L)/p^j-x/p^j) := by
  rw [←mass_quotients _ _ _ (pow_pos hp.pos j)]
  apply sum_congr rfl
  intro t ht
  split_ifs with hd
  · have hn : p∉B := by rcases hB with rfl | rfl <;> simp [hne]
    obtain ⟨u,rfl⟩ := hd
    have hu : u≠0 := by intro e; simp [e,window] at ht
    rw [weight_mul _ (pow_ne_zero _ hp.ne_zero) hu,weight_prime_pow hp,ite_eq_right hn,
      one_mul,Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
  · rfl

private theorem level_cost (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L j : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) ≤ c*((L/p^j:ℕ)+2) ∧
    (∑ t ∈ window x L, if p^j ∣ t then weight B t else 0) ≤ (L/p^j:ℕ)+1 := by
  rw [level_mass B hB hp hne]
  let l := (x+L)/p^j-x/p^j
  let c : ℝ := if 2∈B then 2/3 else 1
  have hl : (l:ℝ) ≤ (L/p^j:ℕ)+1 := by
    have h := quotient_lengths x L L (pow_pos hp.pos j) (Or.inl rfl)
    exact_mod_cast (show l ≤ L/p^j+1 by rcases h with h | h <;> dsimp [l] <;> omega)
  have h₁ := (parity_mass B hB (x/p^j) l).2
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have h₂ : mass (weight B) (x/p^j) l ≤ l := by
    calc
      _ ≤ ∑ _t ∈ window (x/p^j) l, (1:ℝ) := sum_le_sum fun t _ ↦ weight_le_one B t
      _ = _ := by simp [window]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hc),h₂.trans hl⟩

private theorem truncated_factorial (L K : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ j ∈ Icc 1 K, L/p^j ≤ L.factorial.factorization p := by
  let b := max K (Nat.log p L)
  rw [Nat.factorization_factorial hp (show Nat.log p L < b+1 by dsimp [b]; omega)]
  exact sum_le_sum_of_subset (fun j h ↦ mem_Ico.mpr
    ⟨(mem_Icc.mp h).1,by have := (mem_Icc.mp h).2; dsimp [b]; omega⟩)

private theorem prime_cost (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ} (hp : p.Prime)
    (hne : p≠2) (x L K : ℕ) :
    let c : ℝ := if 2∈B then 2/3 else 1
    let Z := ∑ j ∈ Icc 1 K, ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
    Z ≤ c*(L.factorial.factorization p+2*(K:ℝ)) ∧ Z ≤ L.factorial.factorization p+(K:ℝ) := by
  let c : ℝ := if 2∈B then 2/3 else 1
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have h₁ := sum_le_sum (s:=Icc 1 K) fun j _ ↦ (level_cost B hB hp hne x L j).1
  have h₂ := sum_le_sum (s:=Icc 1 K) fun j _ ↦ (level_cost B hB hp hne x L j).2
  have hF : (∑ j ∈ Icc 1 K, ((L/p^j:ℕ):ℝ)) ≤ L.factorial.factorization p := by
    exact_mod_cast truncated_factorial L K hp
  simp only [←mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hc), h₂.trans (by linarith)⟩

private theorem site_line (B O : Finset ℕ) (k : ℕ) {t : ℕ} (ht : t ≠ 0)
    (hO : ∀ p∈O, p.Prime) :
    ((k:ℝ)+1)*weight B t ≤ (2:ℝ)^k*(weight B t*weight O t) +
      ∑ p∈O, ∑ j ∈ Icc 1 (k+1), if p^j ∣ t then weight B t else 0 := by
  have h := mul_le_mul_of_nonneg_right (clipped_line O (t.factorization ·) k) (weight_nonneg B t)
  have he (p : ℕ) (hp : p∈O) : (∑ j ∈ Icc 1 (k+1), if p^j ∣ t then weight B t else 0)
      = (min (k+1) (t.factorization p):ℕ)*weight B t := by
    rw [←sum_filter, sum_const, nsmul_eq_mul, levels_clip (hO p hp) ht]
  rw [sum_congr rfl he, ←sum_mul, ←Nat.cast_sum]
  dsimp [weight] at h ⊢
  push_cast at h ⊢
  linarith only [h]

theorem parity_line (S : Finset ℕ) (x L k : ℕ) (hS : ∀p∈S, p.Prime) :
    let B : Finset ℕ := if 2∈S then {2} else ∅
    ((k:ℝ)+1)*mass (weight B) x L ≤ (2:ℝ)^k*mass (weight S) x L +
      ∑ p∈S.erase 2, ∑ j ∈ Icc 1 (k+1), ∑ t∈window x L, if p^j ∣ t then weight B t else 0 := by
  classical
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let O := S.erase 2
  have hO (p : ℕ) (hp : p∈O) := hS _ (mem_of_mem_erase hp)
  have hs (t : ℕ) : weight B t*weight O t = weight S t := by
    by_cases h : 2∈S
    · rw [show B={2} by simp [B,h]]
      have he : weight S t = (1/2:ℝ)^(t.factorization 2)*weight O t := by
        conv_lhs => rw [←insert_erase h,weight_insert (notMem_erase 2 S)]
      rw [he]
      simp [weight]
    · simp [B,O,h]
  have hline := sum_le_sum (s:=window x L) fun t ht ↦ site_line B O k
    (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1).ne' hO
  let Z (p : ℕ) := ∑ j ∈ Icc 1 (k+1), ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
  have flip : (∑ t ∈ window x L, ∑ p∈O, ∑ j ∈ Icc 1 (k+1),
      if p^j ∣ t then weight B t else 0) = ∑ p∈O, Z p := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_comm
  simp only [hs, sum_add_distrib, ←mul_sum] at hline
  rw [flip] at hline
  exact hline

/-- The binary weight changes the cost of every odd prime level by the same mean factor. -/
theorem parity_budget (S : Finset ℕ) (x L y k : ℕ) (hm : L/3 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ p≤y) (hL : 12≤L) :
    let c : ℝ := if 2∈S then 2/3 else 1
    let D : ℝ := ((y.primeCounting-(L/3).primeCounting:ℕ):ℝ)
    c*((k+1:ℕ)*(L-2)-oddUnits L (L/3)-2*(k+1:ℕ)*(L/3).primeCounting) ≤
      (2:ℝ)^k*mass (weight S) x L + ((k:ℝ)+4)*D := by
  classical
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let O := S.erase 2
  let m := L/3
  let K := k+1
  let c : ℝ := if 2∈S then 2/3 else 1
  have hB : B=∅ ∨ B={2} := by dsimp [B]; split <;> simp
  have h₂ : 2∈B ↔ 2∈S := by dsimp [B]; split <;> simp_all
  have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
  have hO (p : ℕ) (hp : p∈O) := (hS p (mem_of_mem_erase hp)).1
  let Z (p : ℕ) := ∑ j ∈ Icc 1 K, ∑ t ∈ window x L, if p^j ∣ t then weight B t else 0
  have hline := parity_line S x L k (fun p hp ↦ (hS p hp).1)
  have hbase := (parity_mass B hB x L).1
  simp only [h₂] at hbase
  have hbase' := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (k:ℝ)+1)
  let A := O.filter (· ≤ m)
  let E := O.filter (fun p ↦ ¬p≤ m)
  have hAE : (∑p∈O,Z p) = (∑p∈A,Z p)+(∑p∈E,Z p) := (sum_filter_add_sum_filter_not ..).symm
  have small : A ⊆ m.primesLE.erase 2 := fun p hp ↦ mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hp).1).1,Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,hO _ (mem_filter.mp hp).1⟩⟩
  have big : E ⊆ y.primesLE \ m.primesLE := by
    intro p hp
    obtain ⟨ho,hm'⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(hS _ (mem_of_mem_erase ho)).2,hO _ ho⟩,
      fun h ↦ hm' (Nat.le_of_mem_primesLE h)⟩
  let F := L.factorial.factorization
  have hQ : (∑p∈A, (F p:ℝ)) ≤ oddUnits L m := by exact_mod_cast sum_le_sum_of_subset (f:=F) small
  have hN : (A.card:ℝ) ≤ m.primeCounting := by
    exact_mod_cast (card_le_card (small.trans (erase_subset ..))).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  have hD := card_le_card big
  rw [card_sdiff_of_subset (Nat.primesLE_mono hm), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hD
  have hA := sum_le_sum (s:=A) fun p hp ↦
    (prime_cost B hB (hO _ (mem_filter.mp hp).1) (mem_erase.mp (mem_filter.mp hp).1).1 x L K).1
  simp only [h₂, ←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hA
  have hE := sum_le_sum (s:=E) (g:=fun _ ↦ (K:ℝ)+3) fun p hp ↦ by
    obtain ⟨ho,hm'⟩ := mem_filter.mp hp
    have hdiv : L/(p-1) < 4 := (Nat.div_lt_iff_lt_mul (by dsimp [m] at hm'; omega)).mpr
      (by dsimp [m] at hm'; omega)
    have hf : (F p:ℝ) ≤ 3 := by exact_mod_cast
      (Nat.factorization_factorial_le_div_pred (hO p ho) L).trans (show L/(p-1)≤3 by omega)
    exact (prime_cost B hB (hO p ho) (mem_erase.mp ho).1 x L K).2.trans (by dsimp [F] at hf; linarith)
  simp only [sum_const,nsmul_eq_mul] at hE
  have hcQ := mul_le_mul_of_nonneg_left hQ hc
  have hcN := mul_le_mul_of_nonneg_right hN (by positivity : 0≤c*(2*(K:ℝ)))
  have hED := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD : (E.card:ℝ) ≤
    ((y.primeCounting-m.primeCounting:ℕ):ℝ)) (by positivity : 0≤(K:ℝ)+3)
  change ((k:ℝ)+1)*mass (weight B) x L ≤ (2:ℝ)^k * mass (weight S) x L + ∑ p∈O, Z p at hline
  rw [hAE] at hline
  change ∑p∈A,Z p ≤ c*(_ + _) at hA
  change ∑p∈E,Z p ≤ _ at hE
  change ((k:ℝ)+1)*(c*((L:ℝ)-2)) ≤ ((k:ℝ)+1)*mass (weight B) x L at hbase'
  dsimp only [K, F, m, c] at *
  push_cast at *
  linarith only [hline,hbase',hA,hE,hcQ,hcN,hED]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/MiddleEndpoint.lean` -/

section
set_option warningAsError true
/-! The last cofactor comparison for lengths from 9216 up to 9,000,000. -/

namespace ErdosSuranyi708.GeometricSieve
open _root_.Finset _root_.Real

private theorem scalar_band {L k : ℕ} {z U N : ℝ} (hz : 0<z) (hN : 0<N) (hL : N≤L)
    (hQ : (oddUnits L (L/3):ℝ)+0.08*z*roughBase L ≤ (1.241+0.121*z)*L)
    (hV : roughBase L*z ≤ U*L) (hcoeff : 0≤(3/2)*(2:ℝ)^k-0.08*z)
    (hpoly : ((3/2)*(2:ℝ)^k-0.08*z)*U ≤
      z*(((k:ℝ)+1)*(8/9-164/N)-1.241-0.121*z)) :
    (3/2)*(2:ℝ)^k*roughBase L+(oddUnits L (L/3):ℝ)+
      2*((k:ℝ)+1)*((L/3).primeCounting+1) ≤ ((k:ℝ)+1)*L := by
  have hP := count_from_theta (L/3)
  have hM : ((L/3:ℕ):ℝ)*3 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 3
  have hr : 164 ≤ (164/N)*L := by
    have h := mul_le_mul_of_nonneg_left hL (by positivity : 0≤164/N)
    rwa [div_mul_cancel₀ _ hN.ne'] at h
  have hpi : 2*(((L/3).primeCounting:ℝ)+1) ≤ (1/9+164/N)*L := by linarith only [hP,hM,hr]
  have hc := mul_le_mul_of_nonneg_left hV hcoeff
  have hp := mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg (α:=ℝ) L)
  have hq := mul_le_mul_of_nonneg_left hQ hz.le
  have hpp := mul_le_mul_of_nonneg_right hpi (show 0≤((k:ℝ)+1)*z by positivity)
  apply le_of_mul_le_mul_left (a:=z) _ hz
  linarith only [hc,hp,hq,hpp]

private theorem middle_scalar {L : ℕ} (hl : 9216≤L) (hu : L<9000000) :
    ∃ k ∈ ({3,4}:Finset ℕ), (3/2)*(2:ℝ)^k*roughBase L+(oddUnits L (L/3):ℝ)+
      2*((k:ℝ)+1)*((L/3).primeCounting+1) ≤ ((k:ℝ)+1)*L := by
  let m := L/3
  let z := log (m:ℝ)
  have hp : (0:ℝ)< m := by exact_mod_cast (show 0< m by dsimp [m]; omega)
  have hlp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hloglo (a : ℕ) (h : 2^a ≤ m) : (a:ℝ)*log 2 ≤ z := by
    have hi := log_le_log (by positivity : (0:ℝ)<2^a) (show (2:ℝ)^a ≤ m by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hloghi (a : ℕ) (h : m≤2^a) : z ≤ (a:ℝ)*log 2 := by
    have hi := log_le_log hp (show (m:ℝ) ≤ 2^a by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hlen (a : ℕ) (h : L≤2^a) : log (L:ℝ) ≤ (a:ℝ)*log 2 := by
    have hi := log_le_log hlp (show (L:ℝ) ≤ 2^a by exact_mod_cast h)
    simpa only [log_pow] using hi
  have hv := source_kernel (L:=L) (by omega)
  change roughBase L*z ≤ _ at hv
  have hQ := normalized_budget hl hu.le
  change _+0.08*z*_ ≤ _ at hQ
  by_cases low : L<49152
  · refine ⟨3,by decide,?_⟩
    have hzl : 8 ≤ z := by
      have h₁ : (2:ℝ)^231 ≤ (m:ℝ)^20 := by
        exact_mod_cast (show (2:ℕ)^231 ≤ m^20 from (by decide : (2:ℕ)^231 ≤ 3072^20).trans
          (Nat.pow_le_pow_left (show 3072≤ m by dsimp [m]; omega) _))
      have h₂ := log_le_log (by positivity) h₁
      rw [log_pow,log_pow] at h₂
      norm_num1 at h₂
      dsimp only [z]
      linarith [log_two_gt_d9]
    have hzh := hloghi 14 (by dsimp [m]; omega)
    have hlog := hlen 16 (by omega)
    norm_num1 at hzh hlog
    have hz' : z≤9.71 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤11.1 := by linarith [log_two_lt_d9]
    have hR : (9216:ℝ)≤L := by exact_mod_cast hl
    apply scalar_band (N:=9216) (U:=0.885) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-8 by linarith) (show 0≤9.71-z by linarith),hzl,hz']
  by_cases mid : L<786432
  · refine ⟨3,by decide,?_⟩
    have hlo := hloglo 14 (by dsimp [m]; omega)
    have hhi := hloghi 18 (by dsimp [m]; omega)
    have hlog := hlen 20 (by omega)
    norm_num1 at hlo hhi hlog
    have hz₁ : 9.70 ≤ z := by linarith [log_two_gt_d9]
    have hz₂ : z ≤ 12.48 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤14 := by linarith [log_two_lt_d9]
    have hR : (49152:ℝ)≤L := by exact_mod_cast (by omega : 49152≤L)
    apply scalar_band (N:=49152) (U:=0.870) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-9.70 by linarith) (show 0≤12.48-z by linarith),hz₁,hz₂]
  · refine ⟨4,by decide,?_⟩
    have hlo := hloglo 18 (by dsimp [m]; omega)
    have hhi := hloghi 22 (by dsimp [m]; omega)
    have hlog := hlen 24 (by omega)
    norm_num1 at hlo hhi hlog
    have hz₁ : 12.47≤z := by linarith [log_two_gt_d9]
    have hz₂ : z≤15.26 := by linarith [log_two_lt_d9]
    have hlog' : log (L:ℝ)≤17 := by linarith [log_two_lt_d9]
    have hR : (786432:ℝ)≤L := by exact_mod_cast (by omega : 786432≤L)
    apply scalar_band (N:=786432) (U:=0.866) (by linarith) (by norm_num) hR hQ
    · linarith only [hv,hlog',hR]
    · norm_num; linarith
    · norm_num
      nlinarith only [mul_nonneg (show 0≤z-12.47 by linarith) (show 0≤15.26-z by linarith),hz₁,hz₂]

/-- The integer supporting lines at three and four suffice throughout the middle range. -/
theorem middle_window (S : Finset ℕ) (y x L : ℕ)
    (hS : ∀ p∈S, p.Prime ∧ p≤y) (hp : y.Prime) (hy : y≤L) (h₃ : L<3*y)
    (hl : 9216≤L) (hu : L<9000000) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  let m := L/3
  let D : ℝ := ((y.primeCounting-m.primeCounting:ℕ):ℝ)
  let V : ℝ := ((L.primeCounting-y.primeCounting:ℕ):ℝ) + (if 2∈S then
    (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)/2 else (((L/2).primeCounting-y.primeCounting:ℕ):ℝ))
  have hmy : m≤y := by dsimp [m]; omega
  have he : ((L.primeCounting-y.primeCounting:ℕ):ℝ)+D =
      ((L.primeCounting-m.primeCounting:ℕ):ℝ) := by
    have ha := Nat.monotone_primeCounting hy
    have hb := Nat.monotone_primeCounting hmy
    dsimp only [D]
    exact_mod_cast (show L.primeCounting-y.primeCounting+(y.primeCounting-m.primeCounting)=
      L.primeCounting-m.primeCounting by omega)
  have hb : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.monotone_primeCounting hmy) _)
  have ha : (((L/2).primeCounting-m.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-m.primeCounting:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self ..)) _)
  let c : ℝ := if 2∈S then 2/3 else 1
  have hV : V+D ≤ c*(3/2)*roughBase L := by
    dsimp only [c,V,roughBase,m] at *
    split <;> linarith only [he,hb,ha,show (0:ℝ)≤((L.primeCounting-(L/3).primeCounting:ℕ):ℝ) by positivity]
  obtain ⟨k,hk,hscalar⟩ := middle_scalar hl hu
  have hkc : (k:ℝ)+4 ≤ (2:ℝ)^k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num
  have hD : 0≤D := by dsimp [D]; positivity
  have hP := parity_budget S x L y k hmy hS (by omega)
  change c*_ ≤ _ + _*D at hP
  push_cast at hP
  have hcost := mul_le_mul_of_nonneg_right hkc hD
  have hpaid := mul_le_mul_of_nonneg_left hscalar (show 0≤c by dsimp [c]; split <;> norm_num)
  have htarget := mul_le_mul_of_nonneg_left hV (by positivity : 0≤(2:ℝ)^k)
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = V from
    rough_sum S y L hp.two_le h₃ (fun p h ↦ (hS p h).2)]
  change V ≤ _
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^k) _ (by positivity)
  linarith only [hcost,hpaid,htarget,hP]

end ErdosSuranyi708.GeometricSieve

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Matching.lean` -/

section
set_option warningAsError true
/-! Anchors for matched inputs, and at most one repair for each. -/

namespace ErdosSuranyi708
namespace Anchor
open _root_.Finset

private def upper (w : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun a ↦ j < w a

private theorem upper_mono (w : ℕ → ℕ) {S T : Finset ℕ} (hst : S ⊆ T) (j : ℕ) :
    upper w S j ⊆ upper w T j :=
  filter_subset_filter _ hst

/-- One new site can repair all the valuation thresholds for one new input. -/
private theorem repair_one (w : ℕ → ℕ) {S B I : Finset ℕ} {a : ℕ} (hB : B ⊆ I)
    (hold : ∀ j, (upper w S j).card ≤ (upper w B j).card)
    (hfull : ∀ j, (upper w (insert a S) j).card ≤ (upper w I j).card) :
    ∃ T ⊆ I, B ⊆ T ∧ T.card ≤ B.card + 1 ∧
      ∀ j, (upper w (insert a S) j).card ≤ (upper w T j).card := by
  classical
  let E := (range (w a)).filter fun j ↦ (upper w B j).card < (upper w (insert a S) j).card
  have memE {j : ℕ} (hj : (upper w B j).card < (upper w (insert a S) j).card) : j ∈ E := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hj⟩
    by_contra h
    have heq : upper w (insert a S) j = upper w S j := by simp [upper, filter_insert, h]
    rw [heq] at hj
    exact (hold j).not_gt hj
  by_cases hE : E.Nonempty
  · let m := E.max' hE
    have hm : m ∈ E := max'_mem E hE
    have hd := (mem_filter.mp hm).2
    obtain ⟨b, hb, hnew⟩ := exists_mem_notMem_of_card_lt_card (hd.trans_le (hfull m))
    obtain ⟨hbI, hbm⟩ := mem_filter.mp hb
    have hbB : b ∉ B := fun h ↦ hnew (mem_filter.mpr ⟨h, hbm⟩)
    refine ⟨insert b B, insert_subset hbI hB, subset_insert _ _, (card_insert_le ..), ?_⟩
    intro j
    by_cases hj : (upper w B j).card < (upper w (insert a S) j).card
    · have hjb : j < w b := (E.le_max' j (memE hj)).trans_lt hbm
      have hja := mem_range.mp (mem_filter.mp (memE hj)).1
      have hstep : (upper w (insert a S) j).card ≤ (upper w S j).card + 1 := by
        simpa [upper, filter_insert, hja] using (card_insert_le a (upper w S j))
      have hcard : (upper w (insert b B) j).card = (upper w B j).card + 1 := by
        simp [upper, filter_insert, hjb, hbB]
      rw [hcard]
      exact hstep.trans (Nat.succ_le_succ (hold j))
    · exact (le_of_not_gt hj).trans (card_le_card (upper_mono w (subset_insert _ _) j))
  · refine ⟨B, hB, Subset.rfl, by omega, ?_⟩
    intro j
    exact le_of_not_gt fun hj ↦ hE ⟨j, memE hj⟩

private theorem repair_many (w : ℕ → ℕ) (R : Finset ℕ) {S B I : Finset ℕ} (hB : B ⊆ I)
    (hold : ∀ j, (upper w S j).card ≤ (upper w B j).card)
    (hfull : ∀ j, (upper w (S ∪ R) j).card ≤ (upper w I j).card) :
    ∃ T ⊆ I, B ⊆ T ∧ T.card ≤ B.card + R.card ∧
      ∀ j, (upper w (S ∪ R) j).card ≤ (upper w T j).card := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨B, hB, Subset.rfl, by simp, by simpa using hold⟩
  | @insert r R hr ih =>
    have heq : S ∪ insert r R = insert r (S ∪ R) := by ext; simp
    rw [heq] at hfull ⊢
    obtain ⟨T, hT, hBT, hc, hcover⟩ := ih fun j ↦
      (card_le_card (upper_mono w (subset_insert r (S ∪ R)) j)).trans (hfull j)
    obtain ⟨U, hU, hTU, hu, hk⟩ := repair_one w hT hcover hfull
    refine ⟨U, hU, hBT.trans hTU, ?_, hk⟩
    rw [card_insert_of_notMem hr]
    omega

private theorem count_levels (k v : ℕ) :
    (∑ j ∈ range k, if j < v then 1 else 0) = min k v := by
  rw [sum_boole]
  have h : (range k).filter (· < v) = range (min k v) := by ext; simp
  rw [h, card_range, Nat.cast_id]

private theorem sum_le_of_upper (w : ℕ → ℕ) {S T : Finset ℕ}
    (h : ∀ j, (upper w S j).card ≤ (upper w T j).card) :
    ∑ a ∈ S, w a ≤ ∑ b ∈ T, w b := by
  classical
  let k := S.sup w
  have layers (U : Finset ℕ) :
      ∑ a ∈ U, min k (w a) = ∑ j ∈ range k, (upper w U j).card := by
    simp_rw [← count_levels]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [upper, sum_boole]
  calc
    ∑ a ∈ S, w a = ∑ a ∈ S, min k (w a) := sum_congr rfl fun a ha ↦
      (min_eq_right (le_sup (f := w) ha)).symm
    _ = _ := layers S
    _ ≤ ∑ j ∈ range k, (upper w T j).card := sum_le_sum fun j _ ↦ h j
    _ = _ := (layers T).symm
    _ ≤ _ := sum_le_sum fun _ _ ↦ min_le_right ..

private theorem interval_capacity {A : Finset ℕ} {x M p : ℕ} (hp : p.Prime)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (j : ℕ) :
    (upper (fun a ↦ a.factorization p) A j).card ≤
      (upper (fun b ↦ b.factorization p) (window x M) j).card := by
  let q := p ^ (j + 1)
  have hd {a : ℕ} (h : 0 < a) : j < a.factorization p ↔ q ∣ a :=
    (hp.pow_dvd_iff_le_factorization h.ne').symm
  have hs : upper (fun a ↦ a.factorization p) A j ⊆ (Ioc 0 M).filter (q ∣ ·) := by
    intro a h
    obtain ⟨hA, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr (ha a hA), (hd (ha a hA).1).mp he⟩
  have ht : (window x M).filter (q ∣ ·) = upper (fun a ↦ a.factorization p) (window x M) j := by
    ext b
    simp only [upper, mem_filter, and_congr_right_iff]
    intro hb
    exact (hd (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1)).symm
  calc
    _ ≤ _ := card_le_card hs
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div M q
    _ ≤ _ := window_multiples_lower x M q
    _ = _ := congrArg Finset.card ht

theorem repair_prime {A H : Finset ℕ} {x M p : ℕ} (hp : p.Prime)
    (f : ℕ → ℕ) (D : ℕ → Finset ℕ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (hf : ∀ a ∈ H, f a ∈ window x M)
    (hi : Set.InjOn f ↑(A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ D a))
    (hc : ∀ a ∈ A, p ∈ a.primeFactors → p ∉ D a →
      a ∈ H ∧ a.factorization p ≤ (f a).factorization p) :
    ∃ E ⊆ window x M, E.card ≤ (A.filter fun a ↦ p ∈ D a).card ∧
      ∑ a ∈ A, a.factorization p ≤ ∑ b ∈ H.image f ∪ E, b.factorization p := by
  classical
  let w (a : ℕ) := a.factorization p
  let S := A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ D a
  let R := A.filter fun a ↦ p ∈ D a
  have hSR : S ∪ R ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have hB : H.image f ⊆ window x M := by
    intro b hb
    obtain ⟨a, h, rfl⟩ := mem_image.mp hb
    exact hf a h
  have hold (j : ℕ) : (upper w S j).card ≤ (upper w (H.image f) j).card := by
    apply card_le_card_of_injOn f
    · intro a h
      obtain ⟨haS, hj⟩ := mem_filter.mp h
      obtain ⟨haA, hfact, hdebt⟩ := mem_filter.mp haS
      obtain ⟨haH, hle⟩ := hc a haA hfact hdebt
      exact mem_filter.mpr ⟨mem_image_of_mem f haH, hj.trans_le hle⟩
    · exact hi.mono fun _ h ↦ (mem_filter.mp h).1
  obtain ⟨T, ht, hT, hcard, hlevels⟩ := repair_many w R hB hold fun j ↦
    (card_le_card (upper_mono w hSR j)).trans (interval_capacity hp ha j)
  refine ⟨T \ H.image f, (sdiff_subset).trans ht, ?_, ?_⟩
  · rw [card_sdiff_of_subset hT]
    change T.card - (H.image f).card ≤ R.card
    omega
  · rw [union_sdiff_of_subset hT]
    have hsum : ∑ a ∈ S ∪ R, w a = ∑ a ∈ A, w a := by
      apply sum_subset hSR
      intro a haA hnot
      by_contra hne
      have hpA : p ∈ a.primeFactors := Finsupp.mem_support_iff.mpr hne
      by_cases hd : p ∈ D a
      · exact hnot (mem_union_right _ (mem_filter.mpr ⟨haA, hd⟩))
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨haA, hpA, hd⟩))
    exact hsum ▸ sum_le_of_upper w hlevels

end ErdosSuranyi708.Anchor

namespace ErdosSuranyi708.IntegralMatching
open _root_.Finset

structure Data (A : Finset ℕ) (x M : ℕ) where
  rows : Finset ℕ
  unpriced : Finset ℕ
  repairs : Finset ℕ
  defer : ℕ → ℕ
  owner : ℕ → ℕ
  anchor : ℕ → ℕ
  rows_sub : rows ⊆ A
  unpriced_sub : unpriced ⊆ A.biUnion Nat.primeFactors
  defer_inj : Set.InjOn defer ↑rows
  defer_mem : ∀ a ∈ rows, defer a ∈ unpriced ∧ defer a ∈ a.primeFactors
  owner_inj : Set.InjOn owner ↑(A.biUnion Nat.primeFactors \ unpriced)
  owner_mem : ∀ p ∈ A.biUnion Nat.primeFactors \ unpriced,
    owner p ∈ A \ rows ∧ p ∈ (owner p).primeFactors
  anchor_inj : Set.InjOn anchor ↑rows
  anchor_mem : ∀ a ∈ rows, anchor a ∈ window x M
  anchor_dvd : ∀ a ∈ rows, a / (defer a) ^ a.factorization (defer a) ∣ anchor a
  repairs_sub : repairs ⊆ window x M
  repairs_card : repairs.card ≤ rows.card
  cover : ∀ p ∈ unpriced,
    (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ rows.image anchor ∪ repairs, b.factorization p

private theorem finite_hall (s : Finset ℕ) (f : ℕ → Finset ℕ)
    (h : ∀ t ⊆ s, t.card ≤ (t.biUnion f).card) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑s ∧ ∀ a ∈ s, g a ∈ f a := by
  classical
  have hall (t : Finset s) : t.card ≤ (t.biUnion fun a ↦ f a.val).card := by
    have hi : t.image Subtype.val ⊆ s := by
      rintro _ hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.property
    have hc := h (t.image Subtype.val) hi
    rw [card_image_of_injective _ Subtype.val_injective] at hc
    apply hc.trans (card_le_card ?_)
    intro b hb
    obtain ⟨a, ha, hb⟩ := mem_biUnion.mp hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨v, hv, hb⟩
  obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : s ↦ f a.val)).mp hall
  let e (a : ℕ) := if h : a ∈ s then g ⟨a,h⟩ else 0
  have he (a : ℕ) (h : a ∈ s) : e a = g ⟨a,h⟩ := by simp [e,h]
  refine ⟨e, ?_, fun a ha ↦ (he a ha) ▸ hm ⟨a,ha⟩⟩
  intro a ha b hb eq
  rw [he a ha, he b hb] at eq
  exact congrArg Subtype.val (hg eq)

private theorem hall_side (X Y V U : Finset ℕ) (e : ℕ → ℕ → Prop)
    [DecidableRel e] (hv : V ⊆ X) (hu : U ⊆ Y)
    (hfree : ∀ a ∈ V, ∀ p ∈ U, ¬ e a p)
    (hmax : ∀ v ⊆ X, ∀ u ⊆ Y, (∀ a ∈ v, ∀ p ∈ u, ¬e a p) →
      v.card + u.card ≤ V.card + U.card) :
    ∃ g : ℕ → ℕ, Set.InjOn g ↑(X \ V) ∧
      ∀ a ∈ X \ V, g a ∈ U ∧ e a (g a) := by
  classical
  let opts := fun a ↦ U.filter (e a)
  obtain ⟨g, hg, hm⟩ := finite_hall (X \ V) opts (by
    intro S hs
    let T := S.biUnion opts
    have ht : T ⊆ U := by
      intro p hp
      obtain ⟨a, _, h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    have hdis : Disjoint V S := disjoint_left.mpr fun a ha hS ↦ (mem_sdiff.mp (hs hS)).2 ha
    have hXY : V ∪ S ⊆ X := union_subset hv (hs.trans sdiff_subset)
    have h := hmax (V ∪ S) hXY (U \ T) (sdiff_subset.trans hu) (by
      intro a ha p hp hap
      obtain ⟨hU, hn⟩ := mem_sdiff.mp hp
      rcases mem_union.mp ha with ha | ha
      · exact hfree a ha p hU hap
      · exact hn (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hU, hap⟩⟩))
    rw [card_union_of_disjoint hdis, card_sdiff_of_subset ht] at h
    have := card_le_card ht
    change S.card ≤ T.card
    omega)
  exact ⟨g,hg,fun a ha ↦ mem_filter.mp (hm a ha)⟩

private theorem partition (A P : Finset ℕ) (e : ℕ → ℕ → Prop) [DecidableRel e] :
    ∃ R ⊆ A, ∃ U ⊆ P, (∀ a ∈ A, ∀ p ∈ U, e a p → a ∈ R) ∧
      (∃ d : ℕ → ℕ, Set.InjOn d ↑R ∧ ∀ a ∈ R, d a ∈ U ∧ e a (d a)) ∧
      ∃ j : ℕ → ℕ, Set.InjOn j ↑(P \ U) ∧ ∀ p ∈ P \ U, j p ∈ A \ R ∧ e (j p) p := by
  classical
  let free (u : Finset ℕ) := A.filter fun a ↦ ∀ p ∈ u, ¬ e a p
  obtain ⟨U, hU, hbest⟩ := P.powerset.exists_max_image (fun u ↦ (free u).card + u.card)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hu := mem_powerset.mp hU
  let V := free U
  have hv : V ⊆ A := filter_subset ..
  have hfree : ∀ a ∈ V, ∀ p ∈ U, ¬e a p := fun _ h ↦ (mem_filter.mp h).2
  have hmax (v : Finset ℕ) (hv' : v ⊆ A) (u : Finset ℕ) (hu' : u ⊆ P)
      (hf : ∀ a ∈ v, ∀ p ∈ u, ¬e a p) : v.card + u.card ≤ V.card + U.card := by
    have hvu : v ⊆ free u := fun a ha ↦ mem_filter.mpr ⟨hv' ha,hf a ha⟩
    exact (Nat.add_le_add_right (card_le_card hvu) _).trans (hbest u (mem_powerset.mpr hu'))
  have hd := hall_side A P V U e hv hu hfree hmax
  have hj := hall_side P A U V (fun p a ↦ e a p) hu hv (fun p hp a ha ↦ hfree a ha p hp)
    (fun u hu' v hv' hf ↦ by
      simpa [Nat.add_comm] using hmax v hv' u hu' (fun a ha p hp ↦ hf p hp a ha))
  have heq : A \ (A \ V) = V := by
    ext a
    constructor
    · intro h
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, hn⟩)
    · intro h
      exact mem_sdiff.mpr ⟨hv h, fun hn ↦ (mem_sdiff.mp hn).2 h⟩
  refine ⟨A \ V, sdiff_subset, U, hu, ?_, hd, ?_⟩
  · intro a ha p hp hap
    exact mem_sdiff.mpr ⟨ha, fun h ↦ hfree a h p hp hap⟩
  · rwa [heq]

private theorem cofactor_anchors {A R : Finset ℕ} {x M : ℕ} (hR : R ⊆ A)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (d : ℕ → ℕ) (hi : Set.InjOn d ↑R)
    (hd : ∀ a ∈ R, d a ∈ a.primeFactors) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑R ∧ ∀ a ∈ R,
      f a ∈ window x M ∧ a / (d a) ^ a.factorization (d a) ∣ f a := by
  classical
  let co (a : ℕ) := a / (d a) ^ a.factorization (d a)
  let opts (a : ℕ) := (window x M).filter (co a ∣ ·)
  obtain ⟨f, hf, hm⟩ := finite_hall R opts (by
    intro S hS
    let u := S.biUnion opts
    have maps : S.image d ⊆ Ioc 0 u.card := by
      intro p hp
      obtain ⟨a, h, rfl⟩ := mem_image.mp hp
      obtain ⟨hapos, ham⟩ := ha a (hR (hS h))
      have he := hd a (hS h)
      have hep : a.factorization (d a) ≠ 0 := Finsupp.mem_support_iff.mp he
      have hc : 0 < co a := Nat.div_pos (Nat.ordProj_le _ hapos.ne') (Nat.ordProj_pos ..)
      have hprod : co a * (d a) ^ a.factorization (d a) = a :=
        Nat.div_mul_cancel (Nat.ordProj_dvd a (d a))
      have hq : (d a) ^ a.factorization (d a) ≤ M / co a :=
        (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm, hprod]; exact ham)
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors he).pos,
        (Nat.le_self_pow hep _).trans (hq.trans ((window_multiples_lower x M _).trans
          (card_le_card (subset_biUnion_of_mem opts h))))⟩
    have hc := card_le_card maps
    rw [card_image_of_injOn (hi.mono hS)] at hc
    simpa [u] using hc)
  exact ⟨f,hf,fun a h ↦ mem_filter.mp (hm a h)⟩

theorem exists_data (A : Finset ℕ) (x M : ℕ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    Nonempty (Data A x M) := by
  classical
  let P := A.biUnion Nat.primeFactors
  obtain ⟨R,hR,U,hU,hclose,⟨d,hd,hdmem⟩,j,hj,hjmem⟩ :=
    partition A P (fun a p ↦ p ∈ a.primeFactors)
  obtain ⟨f,hf,hfm⟩ := cofactor_anchors (x := x) hR ha d hd (fun a h ↦ (hdmem a h).2)
  let debt (a : ℕ) : Finset ℕ := if a ∈ R then {d a} else ∅
  have debt_eq (a p : ℕ) : p ∈ debt a ↔ a ∈ R ∧ d a = p := by
    by_cases h : a ∈ R <;> simp [debt,h,eq_comm]
  have repair (p : ℕ) (hp : p ∈ U) :
      ∃ Z ⊆ window x M, Z.card ≤ (R.filter (fun a ↦ d a = p)).card ∧
        (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ R.image f ∪ Z, b.factorization p := by
    have hprime : p.Prime := by
      obtain ⟨a,_,ha'⟩ := mem_biUnion.mp (hU hp)
      exact Nat.prime_of_mem_primeFactors ha'
    have hs : Set.InjOn f ↑(A.filter fun a ↦ p ∈ a.primeFactors ∧ p ∉ debt a) := by
      apply hf.mono
      intro a h
      have h' := mem_filter.mp h
      exact hclose a h'.1 p hp h'.2.1
    have hc (a : ℕ) (hA : a ∈ A) (hpa : p ∈ a.primeFactors) (hn : p ∉ debt a) :
        a ∈ R ∧ a.factorization p ≤ (f a).factorization p := by
      have hr := hclose a hA p hp hpa
      have hne : p ≠ d a := fun eq ↦ hn ((debt_eq a p).mpr ⟨hr,eq.symm⟩)
      have hfa : f a ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp (hfm a hr).1).1).ne'
      have hv := (Nat.factorization_le_iff_dvd
        (Nat.ordCompl_pos (d a) (ha a hA).1.ne').ne' hfa).mpr (hfm a hr).2
      rw [Nat.factorization_ordCompl] at hv
      exact ⟨hr, by simpa [Finsupp.erase_ne hne] using hv p⟩
    have eq : (A.filter fun a ↦ p ∈ debt a) = R.filter (fun a ↦ d a = p) := by
      ext a
      simp only [mem_filter,debt_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR h.1,h⟩⟩
    simpa [eq] using Anchor.repair_prime (A := A) hprime f debt ha
      (fun a h ↦ (hfm a h).1) hs hc
  choose! E hE hs hsum using repair
  refine ⟨⟨R,U,U.biUnion E,d,j,f,hR,hU,hd,hdmem,hj,hjmem,hf,
    (fun a h ↦ (hfm a h).1),(fun a h ↦ (hfm a h).2),?_,?_,?_⟩⟩
  · intro b hb
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hb
    exact hE p hp h
  · calc
      (U.biUnion E).card ≤ ∑ p ∈ U, (E p).card := card_biUnion_le
      _ ≤ ∑ p ∈ U, (R.filter fun a ↦ d a = p).card := sum_le_sum hs
      _ = R.card := (card_eq_sum_card_fiberwise (fun a h ↦ (hdmem a h).1)).symm
  · intro p hp
    exact (hsum p hp).trans (sum_le_sum_of_subset
      (union_subset_union_right (subset_biUnion_of_mem E hp)))

theorem Data.anchor_factor {A : Finset ℕ} {x M a p : ℕ} (D : Data A x M)
    (ha : a ≠ 0) (hr : a ∈ D.rows) (hp : p ∉ D.unpriced) :
    a.factorization p ≤ (D.anchor a).factorization p := by
  have hn : p ≠ D.defer a := fun eq ↦ hp (eq ▸ (D.defer_mem a hr).1)
  have hb := (Nat.zero_lt_of_lt (mem_Ioc.mp (D.anchor_mem a hr)).1).ne'
  have h := (Nat.factorization_le_iff_dvd (Nat.ordCompl_pos (D.defer a) ha).ne' hb).mpr
    (D.anchor_dvd a hr)
  rw [Nat.factorization_ordCompl] at h
  simpa [Finsupp.erase_ne hn] using h p

end ErdosSuranyi708.IntegralMatching

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Payment.lean` -/

section
set_option warningAsError true
/-! Turning anchors and repairs into a budget of 2n + 1/2. -/

namespace ErdosSuranyi708.PointwiseCharge
open _root_.Finset

def lost (x : ℝ) : ℝ := max (1-x) 0
def slack (x : ℝ) : ℝ := max (2-x) 0
def bonus (x : ℝ) : ℝ := min 1 (max (x-1) 0)

private def code (p : ℕ) (i : Bool) : ℕ :=
  if p = 2 then (if i then 1 else 0) else if i then p else p-1

private lemma code_le (p : ℕ) (i : Bool) : code p i ≤ p := by
  by_cases h : p = 2 <;> cases i <;> simp [code,h]

private lemma code_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i j : Bool}
    (he : code p i = code q j) : p = q ∧ i = j := by
  by_cases hp' : p = 2 <;> by_cases hq' : q = 2
  · subst p; subst q
    cases i <;> cases j <;> simp_all [code]
  · obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq'
    have := hq.two_le
    cases i <;> cases j <;> simp_all [code]
    omega
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp'
    have := hp.two_le
    cases i <;> cases j <;> simp_all [code]
  · obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp'
    obtain ⟨l,hl⟩ := hq.odd_of_ne_two hq'
    have := hq.two_le
    have := hp.two_le
    cases i <;> cases j <;> simp_all [code] <;> omega

/-- Two representatives per distinct prime suffice after adding one extra point. -/
theorem coupons {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (I : Finset ℕ) (hzero : 0 ∉ I)
    (L : ι → Finset ℕ) (hL : ∀ i, L i ⊆ I) (hc : ∀ i, p i ≤ (L i).card)
    (c : ι → ℝ) (t : ℕ → ℝ) (hc1 : ∀ i, c i ≤ 1)
    (ht : ∀ b ∈ I, 0 ≤ t b) (hpay : ∀ i b, b ∈ L i → c i ≤ t b) :
    2 * ∑ i, c i ≤ 1 + ∑ b ∈ I, t b := by
  classical
  let labels (j : ι × Bool) := insert 0 (L j.1)
  let fcode (j : ι × Bool) := code (p j.1) j.2
  have hcode : Function.Injective fcode := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := code_inj (hp i.1) (hp j.1) he
    exact Prod.ext (hinj h₁) h₂
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' labels).mp (by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun j : ι × Bool ↦ p j.1) hS
      have hle : S.image fcode ⊆ range (p m.1+1) := by
        intro n hn
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (Nat.lt_succ_of_le ((code_le ..).trans (hmax j hj)))
      have hn : 0 ∉ L m.1 := fun he ↦ hzero (hL _ he)
      calc
        S.card = (S.image fcode).card := (card_image_of_injective _ hcode).symm
        _ ≤ (range (p m.1+1)).card := card_le_card hle
        _ ≤ (labels m).card := by simpa [labels, hn] using hc m.1
        _ ≤ (S.biUnion labels).card := card_le_card (subset_biUnion_of_mem labels hm)
    · simp [not_nonempty_iff_eq_empty.mp hS])
  let v (b : ℕ) := if b = 0 then (1:ℝ) else t b
  have hpt (j : ι × Bool) : c j.1 ≤ v (f j) := by
    rcases mem_insert.mp (hmem j) with he | he
    · simpa [v, he] using hc1 j.1
    · have hn : f j ≠ 0 := fun eq ↦ hzero (eq ▸ hL _ he)
      simpa [v, hn] using hpay j.1 (f j) he
  have hsub : univ.image f ⊆ insert 0 I := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact insert_subset_insert 0 (hL _) (hmem j)
  calc
    2 * ∑ i, c i = ∑ j : ι × Bool, c j.1 := by
      simp [Fintype.sum_prod_type, two_mul, sum_add_distrib]
    _ ≤ ∑ j : ι × Bool, v (f j) := sum_le_sum fun j _ ↦ hpt j
    _ = ∑ b ∈ univ.image f, v b := by rw [sum_image hf.injOn]
    _ ≤ ∑ b ∈ insert 0 I, v b := sum_le_sum_of_subset_of_nonneg hsub (by
      intro b hb _
      rcases mem_insert.mp hb with hb|hb
      · simp [v, hb]
      · simpa [v, show b ≠ 0 from fun e ↦ hzero (e ▸ hb)] using ht b hb)
    _ = 1 + ∑ b ∈ I, t b := by
      rw [sum_insert hzero]
      simp only [v, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun b hb ↦ ite_eq_right (fun (e : b = 0) ↦ hzero (e ▸ hb))

theorem capped_mono_dvd {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ H, 0 ≤ w p)
    {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : cappedScore H w a ≤ cappedScore H w b := by
  apply sum_le_sum
  intro p hp
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast ((Nat.factorization_le_iff_dvd (show a ≠ 0 by rintro rfl; simp_all) hb).mpr hd p))
    (hw p hp))

theorem capped_le_val {H : Finset ℕ} {w : ℕ → ℝ} (a : ℕ) :
    cappedScore H w a ≤ valuationScore H w a := by
  exact sum_le_sum fun _ _ ↦ min_le_right _ _

theorem capped_remove {H : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ H, 0 ≤ w p)
    {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hd : p ∣ a) :
    cappedScore H w a ≤ cappedScore H w (a/p) + (if p ∈ H then w p else 0) := by
  obtain ⟨j,rfl⟩ := hd
  have hj : j ≠ 0 := by aesop
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have hpoint (r : ℕ) (hr : r ∈ H) :
      min 1 (w r * ((p*j).factorization r : ℝ)) ≤
      min 1 (w r * (j.factorization r : ℝ)) + (if r = p then w r else 0) := by
    rw [Nat.factorization_mul hp.ne_zero hj, Finsupp.add_apply, Nat.cast_add,
      hp.factorization]
    by_cases he : r = p
    · subst r
      simp only [Finsupp.single_eq_same, Nat.cast_one, ite_true, mul_add, mul_one]
      by_cases h : w p * (j.factorization p : ℝ) ≤ 1
      · rw [min_eq_right h]
        exact (min_le_right ..).trans (by linarith)
      · rw [min_eq_left (le_of_not_ge h)]
        exact (min_le_left ..).trans (by linarith [hw p hr])
    · simp [he]
  have h := sum_le_sum hpoint
  simpa [cappedScore, sum_add_distrib] using h

theorem witness_bound (s v w : ℝ) (hsv : s ≤ v+w) (hw : 0 ≤ w) :
    1-w ≤ slack s + bonus v := by
  unfold slack bonus
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem anchor_bound (z : ℝ) : 1+lost z ≤ slack z + bonus z := by
  unfold lost slack bonus
  simp only [max_def, min_def]
  split_ifs <;> linarith

end ErdosSuranyi708.PointwiseCharge

namespace ErdosSuranyi708.PointwiseCharge
open _root_.Finset

private theorem bonus_mono : Monotone bonus := fun _ _ h ↦
  min_le_min le_rfl (max_le_max (sub_le_sub_right h 1) le_rfl)

private theorem lost_anti : Antitone lost := fun _ _ h ↦
  max_le_max (sub_le_sub_left h 1) le_rfl

private theorem fixed_cost {A : Finset ℕ} {x M : ℕ} (D : IntegralMatching.Data A x M)
    (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (∑ b ∈ D.rows.image D.anchor ∪ D.repairs, lost (V b)) ≤
      ∑ a ∈ D.rows, (1 + lost (V (D.anchor a))) := by
  classical
  have hcap : (∑ b ∈ D.repairs, lost (V b)) ≤ (D.repairs.card : ℝ) := by
    calc
      (∑ b ∈ D.repairs, lost (V b)) ≤ ∑ _b ∈ D.repairs, (1:ℝ) := by
        apply sum_le_sum
        intro b _
        exact max_le (sub_le_self _ (hV b)) zero_le_one
      _ = _ := by simp
  have hi : 0 ≤ ∑ b ∈ D.rows.image D.anchor ∩ D.repairs, lost (V b) :=
    sum_nonneg fun _ _ ↦ le_max_right ..
  have hu := sum_union_inter (s₁ := D.rows.image D.anchor) (s₂ := D.repairs)
    (f := fun b ↦ lost (V b))
  rw [sum_image D.anchor_inj] at hu
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have hcard : (D.repairs.card : ℝ) ≤ D.rows.card := by exact_mod_cast D.repairs_card
  linarith

theorem payment {A : Finset ℕ} {x M : ℕ} (D : IntegralMatching.Data A x M)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (w : ℕ → ℝ)
    (hw : ∀ p ∈ A.biUnion Nat.primeFactors \ D.unpriced, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ b ∈ D.rows.image D.anchor ∪ D.repairs,
      lost (valuationScore (A.biUnion Nat.primeFactors \ D.unpriced) w b)) +
    (∑ p ∈ A.biUnion Nat.primeFactors \ D.unpriced, (1-w p)) ≤
    (∑ a ∈ A, slack (cappedScore (A.biUnion Nat.primeFactors \ D.unpriced) w a)) + 1/2 +
      (1/2) * ∑ b ∈ window x M, bonus (cappedScore (A.biUnion Nat.primeFactors \ D.unpriced) w b) := by
  classical
  let H := A.biUnion Nat.primeFactors \ D.unpriced
  let Z := cappedScore H w
  let V := valuationScore H w
  let J := D.rows ⊕ H
  let row : J → ℕ := Sum.elim Subtype.val (fun p ↦ D.owner p.val)
  let key : J → ℕ := Sum.elim (fun a ↦ D.defer a.val) Subtype.val
  let cost : J → ℝ := Sum.elim (fun a ↦ 1+lost (V (D.anchor a.val))) (fun p ↦ 1-w p.val)
  let co (j : J) := row j / key j
  let L (j : J) := (window x M).filter (co j ∣ ·)
  have hn (p : ℕ) (hp : p ∈ H) : 0 ≤ w p := (hw p hp).1
  have hrow (j : J) : row j ∈ A := by
    cases j with
    | inl a => exact D.rows_sub a.property
    | inr p => exact (mem_sdiff.mp (D.owner_mem _ p.property).1).1
  have hkey (j : J) : key j ∈ (row j).primeFactors := by
    cases j with
    | inl a => exact (D.defer_mem _ a.property).2
    | inr p => exact (D.owner_mem _ p.property).2
  have hkeyInj : Function.Injective key := by
    intro i j he
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext (D.defer_inj a.property b.property he))
      | inr p =>
        change D.defer a.val = p.val at he
        exact False.elim ((mem_sdiff.mp p.property).2
          (he ▸ (D.defer_mem _ a.property).1 : p.val ∈ D.unpriced))
    | inr p =>
      cases j with
      | inl a =>
        change p.val = D.defer a.val at he
        exact False.elim ((mem_sdiff.mp p.property).2
          (he.symm ▸ (D.defer_mem _ a.property).1 : p.val ∈ D.unpriced))
      | inr q => exact congrArg Sum.inr (Subtype.ext he)
  have hrowInj : Function.Injective row := by
    intro i j he
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr p =>
        change a.val = D.owner p.val at he
        exact False.elim ((mem_sdiff.mp (D.owner_mem _ p.property).1).2
          (he ▸ a.property : D.owner p.val ∈ D.rows))
    | inr p =>
      cases j with
      | inl a =>
        change D.owner p.val = a.val at he
        exact False.elim ((mem_sdiff.mp (D.owner_mem _ p.property).1).2
          (he.symm ▸ a.property : D.owner p.val ∈ D.rows))
      | inr q => exact congrArg Sum.inr (Subtype.ext (D.owner_inj p.property q.property he))
  have hcapacity (j : J) : key j ≤ (L j).card := by
    have hp := Nat.prime_of_mem_primeFactors (hkey j)
    have hd := Nat.dvd_of_mem_primeFactors (hkey j)
    obtain ⟨hpos,hle⟩ := ha _ (hrow j)
    have hc : 0 < co j := Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos
    exact ((Nat.le_div_iff_mul_le hc).2 ((Nat.mul_div_cancel' hd).le.trans hle)).trans
      (window_multiples_lower x M (co j))
  have hpay := coupons key (fun j ↦ Nat.prime_of_mem_primeFactors (hkey j)) hkeyInj
    (window x M) (by intro h; have := (mem_Ioc.mp h).1; omega) L (fun _ ↦ filter_subset ..)
    hcapacity (fun j ↦ bonus (Z (co j))) (fun b ↦ bonus (Z b)) (fun _ ↦ min_le_left ..)
    (fun _ _ ↦ le_min zero_le_one (le_max_right ..)) (fun j b hb ↦ bonus_mono
      (capped_mono_dvd hn (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hb).1).1).ne'
        (mem_filter.mp hb).2))
  have hpoint (j : J) : cost j ≤ slack (Z (row j)) + bonus (Z (co j)) := by
    have hfull := capped_remove hn (ha _ (hrow j)).1.ne'
      (Nat.prime_of_mem_primeFactors (hkey j)) (Nat.dvd_of_mem_primeFactors (hkey j))
    cases j with
    | inl a =>
      have hnot : D.defer a.val ∉ H := fun h ↦ (mem_sdiff.mp h).2 (D.defer_mem _ a.property).1
      have hco : Z a.val ≤ Z (co (.inl a)) := by simpa [Z, co, key, row, hnot] using hfull
      have hva : Z a.val ≤ V (D.anchor a.val) := by
        apply le_trans _ (capped_le_val _)
        apply sum_le_sum
        intro p hp
        have hval := D.anchor_factor (p := p) (ha _ (D.rows_sub a.property)).1.ne'
          a.property (mem_sdiff.mp hp).2
        exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hval) (hn _ hp))
      change 1 + lost (V (D.anchor a)) ≤ slack (Z a) + bonus (Z (co (.inl a)))
      linarith only [lost_anti hva, anchor_bound (Z a), bonus_mono hco]
    | inr p =>
      apply witness_bound _ _ _ _ (hn _ p.property)
      simpa [Z, co, row, key, p.property] using hfull
  have hs : (∑ j : J, slack (Z (row j))) ≤ ∑ a ∈ A, slack (Z a) := by
    rw [← sum_image (s := (univ : Finset J)) (g := row)
      (f := fun a ↦ slack (Z a)) hrowInj.injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro a h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hrow j
    · exact fun _ _ _ ↦ le_max_right ..
  have hsum := sum_le_sum (s := (univ : Finset J)) (fun j _ ↦ hpoint j)
  rw [sum_add_distrib] at hsum
  have hactual := fixed_cost D V (fun b ↦ sum_nonneg fun p hp ↦
    mul_nonneg (hn p hp) (Nat.cast_nonneg _))
  have hfee : (∑ j : J, cost j) =
      (∑ a ∈ D.rows, (1+lost (V (D.anchor a)))) + ∑ p ∈ H, (1-w p) := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) (sum_coe_sort D.rows (fun a ↦ 1+lost (V (D.anchor a))))
      (sum_coe_sort H (fun p ↦ 1-w p))
  rw [hfee] at hsum
  change _ + (∑ p ∈ H, (1-w p)) ≤ (∑ a ∈ A, slack (Z a)) + 1/2 +
    (1/2) * ∑ b ∈ window x M, bonus (Z b)
  change (∑ b ∈ D.rows.image D.anchor ∪ D.repairs, lost (V b)) + _ ≤ _
  linarith

end ErdosSuranyi708.PointwiseCharge

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/FiniteLP.lean` -/

section
set_option warningAsError true
/-!
The separation and rounding arguments are adapted from Chen's CC0 formalization
of interval divisor covers, revision `dc150fd723184cc4e6f367aac6e7a8c9c7890f34`,
from `Chain/LP.lean` and `Chain/Proofs/Rounding.lean`.
-/

namespace ErdosSuranyi708
open _root_.Finset
open scoped Pointwise

lemma functional_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) (u : ι → ℝ) :
    f u = ∑ i, f (Pi.single i 1) * u i := by
  have heq : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [heq, map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_smul, smul_eq_mul]
  ring

/-- Strict finite-dimensional LP separation, with nonnegative dual multipliers. -/
lemma separating_dual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (b : κ → ℝ) (r : ℝ)
    (hfeas : ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ p, b p ≤ ∑ i, M p i * y i)
    (hr : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
      (∀ p, b p ≤ ∑ i, M p i * y i) → r < ∑ i, y i) :
    ∃ z : κ → ℝ, (∀ p, 0 ≤ z p) ∧
      r < (∑ p, z p * b p) - ∑ i, max ((∑ p, z p * M p i) - 1) 0 := by
  classical
  let F : (ι → ℝ) → (Option κ → ℝ) := fun y i => match i with
    | none => ∑ j, y j
    | some p => b p - ∑ j, M p j * y j
  let K : Set (ι → ℝ) := Set.Icc 0 1
  let C : Set (Option κ → ℝ) := F '' K + Set.Ici 0
  let v : Option κ → ℝ := Pi.single none r
  have hFcont : Continuous F := by
    apply continuous_pi
    intro i
    cases i <;> dsimp [F] <;> fun_prop
  have hKcomp : IsCompact K := isCompact_Icc
  have hFconv : Convex ℝ (F '' K) := by
    intro u hu v hv a c ha hc hac
    obtain ⟨y, hy, rfl⟩ := hu
    obtain ⟨z, hz, rfl⟩ := hv
    refine ⟨a • y + c • z, (convex_Icc (0 : ι → ℝ) 1) hy hz ha hc hac, ?_⟩
    ext i
    cases i with
    | none => simp [F, sum_add_distrib, ← mul_sum]
    | some p =>
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
      simp_rw [mul_left_comm (M p _)]
      rw [← mul_sum, ← mul_sum]
      have hh : (a+c)*b p = b p := by rw [hac, one_mul]
      nlinarith [hh]
  have hCclosed : IsClosed C := isClosed_Ici.add_left_of_isCompact (hKcomp.image hFcont)
  have hCconv : Convex ℝ C := hFconv.add (convex_Ici 0)
  have hvnot : v ∉ C := by
    rintro ⟨fy, ⟨y, hy, rfl⟩, u, hu, hsum⟩
    have hcover : ∀ p, b p ≤ ∑ i, M p i * y i := by
      intro p
      have hh := congrFun hsum (some p)
      have hu0 : 0 ≤ u (some p) := hu (some p)
      simp only [F, v, Pi.single_eq_of_ne (Option.some_ne_none p), Pi.add_apply] at hh
      linarith
    have hy' : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i => ⟨hy.1 i, hy.2 i⟩
    have hcost := hr y hy' hcover
    have hh := congrFun hsum none
    have hu0 : 0 ≤ u none := hu none
    simp only [F, v, Pi.single_eq_same, Pi.add_apply] at hh
    linarith
  obtain ⟨l, u, hlu, hul⟩ := geometric_hahn_banach_point_closed hCconv hCclosed hvnot
  have hsep : ∀ c ∈ C, l v < l c := fun c hc => hlu.trans (hul c hc)
  let coeff : Option κ → ℝ := fun i => l (Pi.single i 1)
  have heval (w : Option κ → ℝ) : l w = ∑ i, coeff i * w i := functional_coordinates l w
  have hbase : F 0 ∈ C := by
    exact ⟨F 0, ⟨0, ⟨le_rfl, by intro i; norm_num⟩, rfl⟩, 0, by simp, add_zero _⟩
  have hcoeff : ∀ i, 0 ≤ coeff i := by
    intro i
    by_contra hi
    have hi' : coeff i < 0 := lt_of_not_ge hi
    have hgap : 0 < l (F 0) - l v + 1 := by have := hsep _ hbase; linarith
    let t := (l (F 0) - l v + 1) / (-coeff i)
    have ht : 0 < t := div_pos hgap (neg_pos.mpr hi')
    have hmem : F 0 + t • Pi.single i 1 ∈ C := by
      refine ⟨F 0, ⟨0, ⟨le_rfl, by intro j; norm_num⟩, rfl⟩, t • Pi.single i 1, ?_, rfl⟩
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> positivity
    have hs := hsep _ hmem
    rw [map_add, map_smul] at hs
    change l v < l (F 0) + t * coeff i at hs
    have hid : t * (-coeff i) = l (F 0) - l v + 1 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hi'))
    nlinarith
  have hcostpos : 0 < coeff none := by
    have hnon := hcoeff none
    by_contra hn
    have hz : coeff none = 0 := by linarith
    obtain ⟨y, hy, hcover⟩ := hfeas
    let w : Option κ → ℝ := Pi.single none (∑ i, y i)
    have hw : w ∈ C := by
      refine ⟨F y, ⟨y, ⟨fun i => (hy i).1, fun i => (hy i).2⟩, rfl⟩, w - F y, ?_, ?_⟩
      · intro i
        cases i with
        | none => simp [w, F]
        | some p => simpa [w, F] using sub_nonneg.mpr (hcover p)
      · abel_nf
    have hs := hsep w hw
    rw [heval w, heval v] at hs
    simp [w, v, hz] at hs
  let z : κ → ℝ := fun p => coeff (some p) / coeff none
  have hz : ∀ p, 0 ≤ z p := fun p => div_nonneg (hcoeff _) hcostpos.le
  let y : ι → ℝ := fun i => if 1 < ∑ p, z p * M p i then 1 else 0
  have hy : y ∈ K := by constructor <;> intro i <;> dsimp [y] <;> split_ifs <;> norm_num
  have hFy : F y ∈ C := ⟨F y, ⟨y,hy,rfl⟩, 0, by simp, add_zero _⟩
  have hs := hsep _ hFy
  have hc (p : κ) : coeff (some p) = coeff none * z p := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (ne_of_gt hcostpos)]
  have hdouble : (∑ p, z p * ∑ i, M p i * y i) = ∑ i, (∑ p, z p * M p i) * y i := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    ring
  have hmin : ∀ i, y i * (1 - ∑ p, z p * M p i) = -max ((∑ p, z p * M p i) - 1) 0 := by
    intro i
    dsimp [y]
    split_ifs with hi
    · rw [one_mul, max_eq_left (by linarith)]
      ring
    · rw [zero_mul, max_eq_right (by linarith), neg_zero]
  have hid : (∑ i, y i) + ∑ p, z p * (b p - ∑ i, M p i * y i) =
      (∑ p, z p * b p) - ∑ i, max ((∑ p, z p * M p i) - 1) 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [hdouble]
    have h := congrArg (fun g : ι → ℝ => ∑ i, g i) (funext hmin)
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_neg_distrib] at h
    have heq : (∑ i, y i * ∑ p, z p * M p i) = ∑ i, (∑ p, z p * M p i) * y i := by
      apply sum_congr rfl
      intro i hi
      ring
    rw [heq] at h
    linarith
  have hlv : l v = coeff none * r := by rw [heval]; simp [v]
  have hlF : l (F y) = coeff none * ((∑ i, y i) + ∑ p, z p * (b p - ∑ i, M p i * y i)) := by
    rw [heval, Fintype.sum_option]
    simp only [F, hc]
    rw [mul_add]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  refine ⟨z, hz, ?_⟩
  rw [hlv, hlF, hid] at hs
  nlinarith

/-- A dependent collection of columns has a nonzero direction preserving every row. -/
lemma kernel_direction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ v : ι → ℝ, (∀ p, ∑ i, M p i * v i = 0) ∧ (∃ i, v i ≠ 0) ∧ ∑ i, v i ≤ 0 := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i p => M p i) := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hh
    omega
  obtain ⟨v, hv, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hrow : ∀ p, ∑ i, M p i * v i = 0 := by
    intro p
    have h := congrFun hv p
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using h
  by_cases hcost : ∑ i, v i ≤ 0
  · exact ⟨v, hrow, hne, hcost⟩
  · refine ⟨fun i => -v i, ?_, ?_, ?_⟩
    · intro p
      simp only [mul_neg, sum_neg_distrib, hrow, neg_zero]
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i, neg_ne_zero.mpr hi⟩
    · rw [sum_neg_distrib]
      linarith

/-- Move inside a finite cube until a coordinate reaches its boundary. -/
lemma cube_step {ι : Type*} [Fintype ι] (y v : ι → ℝ)
    (hy : ∀ i, 0 < y i ∧ y i < 1) (hv : ∃ i, v i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ y i + t * v i ∧ y i + t * v i ≤ 1) ∧
      ∃ i, y i + t * v i = 0 ∨ y i + t * v i = 1 := by
  classical
  let s : Finset ι := univ.filter (fun i => v i ≠ 0)
  let bound : ι → ℝ := fun i => if 0 < v i then (1-y i) / v i else -y i / v i
  have hs : s.Nonempty := by obtain ⟨i, hi⟩ := hv; exact ⟨i, by simp [s, hi]⟩
  have hbpos : ∀ i ∈ s, 0 < bound i := by
    intro i hi
    have hvi : v i ≠ 0 := (mem_filter.mp hi).2
    dsimp [bound]
    split_ifs with h
    · exact div_pos (by have := (hy i).2; linarith) h
    · exact div_pos_of_neg_of_neg (by have := (hy i).1; linarith) (lt_of_le_of_ne (le_of_not_gt h) hvi)
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image bound hs
  refine ⟨bound j, hbpos j hj, ?_, j, ?_⟩
  · intro i
    by_cases hi : v i = 0
    · simp only [hi, mul_zero, add_zero]
      exact ⟨(hy i).1.le, (hy i).2.le⟩
    have hji := hmin i (by simp [s, hi])
    have ht := (hbpos j hj).le
    by_cases hvi : 0 < v i
    · have hbound : bound j * v i ≤ 1-y i := (le_div_iff₀ hvi).mp (by simpa [bound, hvi] using hji)
      constructor
      · nlinarith [(hy i).1, mul_nonneg ht hvi.le]
      · linarith
    · have hneg : v i < 0 := lt_of_le_of_ne (le_of_not_gt hvi) hi
      have hbound : -y i ≤ bound j * v i := (le_div_iff_of_neg hneg).mp (by simpa [bound, hvi] using hji)
      constructor
      · linarith
      · nlinarith [(hy i).2, mul_nonpos_of_nonneg_of_nonpos ht hneg.le]
  · have hjv : v j ≠ 0 := (mem_filter.mp hj).2
    dsimp [bound]
    split_ifs with h
    · right
      rw [div_mul_cancel₀ _ hjv]
      ring
    · left
      rw [div_mul_cancel₀ _ hjv]
      ring

noncomputable def fractionalIndices {ι : Type*} [Fintype ι] (y : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i => 0 < y i ∧ y i < 1) (Classical.decPred _) univ

lemma cube_reduce {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hcard : Fintype.card κ < (fractionalIndices y).card) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∀ p, ∑ i, M p i * z i = ∑ i, M p i * y i) ∧
      (∑ i, z i) ≤ ∑ i, y i ∧ (fractionalIndices z).card < (fractionalIndices y).card := by
  classical
  let F := fractionalIndices y
  have hF (i : ι) : i ∈ F ↔ 0 < y i ∧ y i < 1 := by simp [F, fractionalIndices]
  obtain ⟨v, hvrow, hvne, hvcost⟩ := kernel_direction (fun p (i : F) => M p i.val)
    (by simpa only [Fintype.card_coe] using hcard)
  obtain ⟨t, ht, hcube, j, hj⟩ := cube_step (fun i : F => y i.val) v
    (fun i => (hF i.val).mp i.property) hvne
  let v₀ : ι → ℝ := fun i => if h : i ∈ F then v ⟨i,h⟩ else 0
  let z : ι → ℝ := fun i => y i + t * v₀ i
  have hsum (c : ι → ℝ) : (∑ i, c i * v₀ i) = ∑ i : F, c i.val * v i := by
    simp only [v₀, mul_dite, mul_zero]
    exact (sum_attach_eq_sum_dite F (fun i => c i.val * v i)).symm
  have hrow : ∀ p, ∑ i, M p i * v₀ i = 0 := fun p => (hsum (M p)).trans (hvrow p)
  have hcost : ∑ i, v₀ i ≤ 0 := by
    have hh := hsum (fun _ => 1)
    simp only [one_mul] at hh
    exact hh ▸ hvcost
  have hzcube : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [z, v₀, dite_eq_left hi] using hcube ⟨i,hi⟩
    · simpa only [z, v₀, dite_eq_right hi, mul_zero, add_zero] using hy i
  have hsub : fractionalIndices z ⊆ F := by
    intro i hi
    by_contra hn
    have hz : z i = y i := by simp [z, v₀, hn]
    have hzi : 0 < z i ∧ z i < 1 := by simpa [fractionalIndices] using hi
    exact hn ((hF i).mpr (hz ▸ hzi))
  have hjnot : j.val ∉ fractionalIndices z := by
    intro hjmem
    have hzj : 0 < y j.val + t * v j ∧ y j.val + t * v j < 1 := by
      simpa [fractionalIndices, z, v₀, j.property] using hjmem
    rcases hj with hj | hj <;> linarith
  refine ⟨z, hzcube, ?_, ?_, ?_⟩
  · intro p
    calc
      (∑ i, M p i * z i) = (∑ i, M p i * y i) + t * ∑ i, M p i * v₀ i := by
        simp only [z, mul_add, sum_add_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, M p i * y i := by rw [hrow, mul_zero, add_zero]
  · dsimp only [z]
    rw [sum_add_distrib, ← mul_sum]
    nlinarith
  · apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hjnot (h.symm ▸ j.property)⟩

lemma cube_round {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → ι → ℝ) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∀ p, ∑ i, M p i * z i = ∑ i, M p i * y i) ∧
      (∑ i, z i) ≤ ∑ i, y i ∧ (fractionalIndices z).card ≤ Fintype.card κ := by
  classical
  generalize hn : (fractionalIndices y).card = n
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases hsmall : (fractionalIndices y).card ≤ Fintype.card κ
    · exact ⟨y, hy, fun _ => rfl, le_rfl, hsmall⟩
    · obtain ⟨z, hz, hrow, hcost, hlt⟩ := cube_reduce M y hy (lt_of_not_ge hsmall)
      obtain ⟨w, hw, hwrow, hwcost, hwcard⟩ := ih (fractionalIndices z).card (by omega) z hz rfl
      exact ⟨w, hw, fun p => (hwrow p).trans (hrow p), hwcost.trans hcost, hwcard⟩

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Selection.lean` -/

section
set_option warningAsError true
/-! A selection of sites from a boxed dual bound, after clipping weights and rounding. -/

namespace ErdosSuranyi708
open _root_.Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def matrixScore (a : κ → ι → ℕ) (w : κ → ℝ) (i : ι) : ℝ :=
  ∑ p, w p * a p i

omit [Fintype ι] in
private lemma clip_site (a : κ → ι → ℕ) (w : κ → ℝ) (hw : ∀ p, 0 ≤ w p) (i : ι) :
    max (matrixScore a w i - 1) 0 = max (matrixScore a (fun p => min (w p) 1) i - 1) 0 +
      (matrixScore a w i - matrixScore a (fun p => min (w p) 1) i) := by
  classical
  let c := matrixScore a (fun p => min (w p) 1) i
  have hle : c ≤ matrixScore a w i :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  change max (_ - 1) 0 = max (c - 1) 0 + (_ - c)
  by_cases hc : 1 ≤ c
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have heq : matrixScore a w i = c := by
      apply sum_congr rfl
      intro p hp
      by_cases h : a p i = 0
      · simp [h]
      have hone : (1 : ℝ) ≤ a p i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have ht : min (w p) 1 * (a p i : ℝ) ≤ c := single_le_sum
        (fun j _ => mul_nonneg (le_min (hw j) zero_le_one) (Nat.cast_nonneg (a j i))) hp
      have hwp : w p ≤ 1 := by
        by_contra! hh
        rw [min_eq_right hh.le, one_mul] at ht
        linarith
      simp [min_eq_left hwp]
    rw [heq, sub_self, add_zero]

private lemma clip_objective (a : κ → ι → ℕ) (d w : κ → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, d p ≤ ∑ i, (a p i : ℝ)) :
    (∑ p, w p * d p) - ∑ i, max (matrixScore a w i - 1) 0 ≤
    (∑ p, min (w p) 1 * d p) - ∑ i, max (matrixScore a (fun p => min (w p) 1) i - 1) 0 := by
  let v := fun p => w p - min (w p) 1
  have hmain : (∑ p, v p * d p) ≤ ∑ i, matrixScore a v i := by
    calc
      _ ≤ ∑ p, v p * ∑ i, (a p i : ℝ) := sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (hcap p) (sub_nonneg.mpr (min_le_left _ _))
      _ = _ := by simp only [matrixScore, mul_sum]; rw [sum_comm]
  simp only [v, matrixScore, sub_mul, sum_sub_distrib] at hmain
  simp_rw [clip_site a w hw, sum_add_distrib, sum_sub_distrib]
  unfold matrixScore
  linarith

/-- A common upper bound for the boxed dual gives a selection of sites. Rounding
one fractional site for each row suffices. -/
theorem select_of_dual (a : κ → ι → ℕ) (d : κ → ℝ) (C : ℝ)
    (hcap : ∀ p, d p ≤ ∑ i, (a p i : ℝ))
    (hdual : ∀ w : κ → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) →
      (∑ p, w p * d p) - ∑ i, max ((∑ p, w p * a p i) - 1) 0 ≤ C) :
    ∃ B : Finset ι, (B.card : ℝ) ≤ C + Fintype.card κ ∧
      ∀ p, d p ≤ ∑ i ∈ B, (a p i : ℝ) := by
  classical
  have hfrac : ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ p, d p ≤ ∑ i, (a p i : ℝ) * y i) ∧ ∑ i, y i ≤ C := by
    by_contra hnon
    have hr (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
        (hy' : ∀ p, d p ≤ ∑ i, (a p i : ℝ) * y i) : C < ∑ i, y i :=
      lt_of_not_ge fun hc => hnon ⟨y, hy, hy', hc⟩
    obtain ⟨w, hw, hgt⟩ := separating_dual (fun p i => (a p i : ℝ)) d C
      ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using hcap⟩ hr
    exact (not_le_of_gt hgt) ((clip_objective a d w hw hcap).trans
      (hdual _ fun p => ⟨le_min (hw p) zero_le_one, min_le_right _ _⟩))
  obtain ⟨y, hy, hrows, hcost⟩ := hfrac
  obtain ⟨z, hz, hsame, hsum, hcount⟩ := cube_round (fun p i => (a p i : ℝ)) y hy
  let B := univ.filter (fun i => 0 < z i)
  refine ⟨B, ?_, ?_⟩
  · have hb : (B.card : ℝ) ≤ (∑ i, z i) + (fractionalIndices z).card := by
      simp only [B, fractionalIndices, ← sum_boole, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have hi := hz i
      split_ifs <;> simp_all
    exact hb.trans (add_le_add (hsum.trans hcost) (by exact_mod_cast hcount))
  · intro p
    apply (hrows p).trans
    rw [← hsame p]
    simp only [B, sum_filter]
    apply sum_le_sum
    intro i _
    by_cases h : 0 < z i
    · rw [ite_eq_left h]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hz i).2
    · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (hz i).1, mul_zero]

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Signed.lean` -/

section
set_option warningAsError true
/-! Passage between a natural interval and an arbitrary integer interval. -/

namespace ErdosSuranyi708
open _root_.Finset

/-- Extend a selection bound from positive intervals to every integer interval.
An interval containing zero is covered by selecting zero. A wholly negative
interval is the reflection of a positive one. -/
theorem lift_signed {A : Finset ℕ} {x : ℤ} {M : ℕ} {C : ℝ}
    (hc : 1 ≤ C)
    (h : ∀ y : ℕ, ∃ S ⊆ window y M, Covers A S ∧ (S.card : ℝ) ≤ C) :
    ∃ B ⊆ Ioc x (x + (M : ℤ)),
      (B.card : ℝ) ≤ C ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
  classical
  by_cases hx : 0 ≤ x
  · obtain ⟨S, hS, hy, hcard⟩ := h x.toNat
    let f : ℕ ↪ ℤ := ⟨Nat.cast, Int.ofNat_injective⟩
    refine ⟨S.map f, ?_, by simpa using hcard, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      obtain ⟨h1, h2⟩ := mem_Ioc.mp (hS ha)
      apply mem_Ioc.mpr
      change x < (a : ℤ) ∧ (a : ℤ) ≤ x + M
      omega
    · change (∏ a ∈ A, a) ∣ (∏ b ∈ S, b) at hy
      have hh := Int.natCast_dvd_natCast.mpr hy
      simpa [f, Nat.cast_prod] using hh
  by_cases hz : 0 ≤ x + M
  · exact ⟨{0}, singleton_subset_iff.mpr (mem_Ioc.mpr ⟨by omega, hz⟩), by simpa using hc, by simp⟩
  let y := (-(x + M) - 1).toNat
  obtain ⟨S, hS, hy, hcard⟩ := h y
  let f : ℕ ↪ ℤ := ⟨fun a ↦ -(a : ℤ), fun a b hh ↦ Int.ofNat_injective (neg_injective hh)⟩
  refine ⟨S.map f, ?_, by simpa using hcard, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hS ha)
    apply mem_Ioc.mpr
    change x < -(a : ℤ) ∧ -(a : ℤ) ≤ x + M
    dsimp [y] at h1 h2
    omega
  · rw [prod_map]
    change (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ S, -(b : ℤ)
    rw [prod_neg]
    apply dvd_mul_of_dvd_right
    change (∏ a ∈ A, a) ∣ (∏ b ∈ S, b) at hy
    simpa [Nat.cast_prod] using Int.natCast_dvd_natCast.mpr hy

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Rounding.lean` -/

section
set_option warningAsError true
/-! Rounding the fractional selection down to an integer of size at most 2n. -/

namespace ErdosSuranyi708.PointwiseCharge
open _root_.Finset

private lemma demand_score (A H : Finset ℕ) (u : H → ℝ) (w : ℕ → ℝ)
    (hu : ∀ p : H, u p = w p) :
    ∑ p : H, u p * ∑ a ∈ A, (a.factorization p.val : ℝ) = ∑ a ∈ A, valuationScore H w a := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [valuationScore, ← sum_coe_sort H (fun p : ℕ ↦ w p * (a.factorization p : ℝ))]
  simp only [hu]

/-- Paying for the remaining prime rows gives an integral selection.
The small positive margin recovers the original integer demands. -/
theorem residual_selection {A H U : Finset ℕ} {x M : ℕ}
    (ha : A ⊆ window 0 M) (hU : U ⊆ window x M)
    (hp : ∀ p ∈ H, p.Prime)
    (hu : ∀ p ∈ A.biUnion Nat.primeFactors, p ∉ H →
      (∑ a ∈ A, a.factorization p) ≤ ∑ b ∈ U, b.factorization p)
    (hd : ∀ w : ℕ → ℝ, (∀ p ∈ H, 0 ≤ w p ∧ w p ≤ 1) →
      (∑ a ∈ A, valuationScore H w a) - (∑ b ∈ window x M, max (valuationScore H w b - 1) 0) +
        (∑ b ∈ U, lost (valuationScore H w b)) + (∑ p ∈ H, (1 - w p)) ≤ 2 * A.card + 1/2) :
    ∃ B ⊆ window x M, Covers A B ∧ B.card ≤ 2 * A.card := by
  classical
  let J := window x M \ U
  let v (p : H) (b : J) := b.val.factorization p.val
  let δ : ℝ := 1 / (4 * ((H.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδcap : δ * ((H.card : ℝ) + 1) = 1/4 := by
    dsimp [δ]
    field_simp
  have hδsmall : δ ≤ 1 := by
    have h := mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) H.card)
    linarith
  let d (p : H) : ℝ := (∑ a ∈ A, (a.factorization p.val : ℝ)) -
    (∑ b ∈ U, (b.factorization p.val : ℝ)) - 1 + δ
  let C : ℝ := 2 * A.card + 3/4 - U.card - H.card
  have hcap (p : H) : d p ≤ ∑ b, (v p b : ℝ) := by
    have h := valuation_transport (x := x) ha (hp p p.property) (fun k ↦ (k : ℝ))
      (fun _ _ he ↦ Nat.cast_le.mpr he) Nat.cast_nonneg
    have hs := sum_sdiff hU (f := fun b : ℕ ↦ (b.factorization p.val : ℝ))
    rw [sum_coe_sort J (fun b : ℕ ↦ (b.factorization p.val : ℝ))]
    dsimp only [d]
    linarith
  obtain ⟨S,hs,hrows⟩ := select_of_dual v d C hcap (by
    intro u hwu
    let w (p : ℕ) : ℝ := if h : p ∈ H then u ⟨p,h⟩ else 0
    have uw (p : H) : u p = w p := by simp [w, p.property]
    have hw (p : ℕ) (h : p ∈ H) : 0 ≤ w p ∧ w p ≤ 1 := by
      simpa only [w, dite_eq_left h] using hwu ⟨p,h⟩
    have h := hd w hw
    have e (b : ℕ) : (∑ p : H, u p * (b.factorization p.val : ℝ)) = valuationScore H w b := by
      rw [valuationScore, ← sum_coe_sort H (fun p : ℕ ↦ w p * (b.factorization p : ℝ))]
      simp only [uw]
    have heps : (∑ p : H, u p) * δ ≤ 1/4 := by
      have hle : (∑ p : H, u p) ≤ (H.card : ℝ) := by
        simpa using sum_le_sum (s := univ) (fun (p : H) _ ↦ (hwu p).2)
      linarith [mul_le_mul_of_nonneg_right hle hδ.le]
    have huc : (∑ p ∈ H, (1-w p)) = (H.card : ℝ) - ∑ p : H, u p := by
      rw [sum_sub_distrib, ← sum_coe_sort H w]
      simp [uw]
    have hcomp (z : ℝ) : max (z-1) 0 + 1-z = lost z := by
      unfold lost
      rcases le_total z 1 with hz|hz
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hUe := sum_congr (s₁ := U) rfl (fun b _ ↦ hcomp (valuationScore H w b))
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hUe
    have hj := sum_sdiff hU (f := fun b : ℕ ↦ max (valuationScore H w b - 1) 0)
    simp only [d, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      demand_score _ _ u w uw, v, e]
    rw [sum_coe_sort J (fun b : ℕ ↦ max (valuationScore H w b - 1) 0)]
    dsimp only [C,J]
    linarith)
  let B := S.map (Function.Embedding.subtype fun b ↦ b ∈ J)
  have hb : B ⊆ J := by
    intro b h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    exact j.property
  have hdis : Disjoint B U := disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp (hb h)).2)
  have hB : B ∪ U ⊆ window x M := union_subset (hb.trans sdiff_subset) hU
  refine ⟨B ∪ U, hB, ?_, ?_⟩
  · have hA0 (a : ℕ) (h : a ∈ A) : a ≠ 0 := (mem_Ioc.mp (ha h)).1.ne'
    have hB0 (b : ℕ) (h : b ∈ B ∪ U) : b ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp (hB h)).1).ne'
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hA0) (prod_ne_zero_iff.mpr hB0)).mp
    intro p
    rw [Nat.factorization_prod_apply hA0, Nat.factorization_prod_apply hB0]
    by_cases h : p ∈ H
    · have hr := hrows ⟨p,h⟩
      have hr' : ((∑ a ∈ A, a.factorization p : ℕ) : ℝ) <
          (∑ b ∈ B ∪ U, (b.factorization p : ℝ)) + 1 := by
        rw [sum_union hdis]
        simp only [B, sum_map, Function.Embedding.subtype_apply, Nat.cast_sum]
        dsimp only [d,v] at hr
        linarith
      have hn : (∑ a ∈ A, a.factorization p) < (∑ b ∈ B ∪ U, b.factorization p) + 1 := by
        exact_mod_cast hr'
      omega
    · by_cases hP : p ∈ A.biUnion Nat.primeFactors
      · exact (hu p hP h).trans (sum_le_sum_of_subset (subset_union_right (s₁ := B) (s₂ := U)))
      · have hz (a : ℕ) (hh : a ∈ A) : a.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp fun hf ↦ hP (mem_biUnion.mpr ⟨a, hh, hf⟩)
        rw [sum_eq_zero hz]; exact Nat.zero_le _
  · have hcost : (B.card : ℝ) ≤ C + H.card := by simpa [B] using hs
    have hn : (B.card + U.card) < 2 * A.card + 1 := by
      have hh : (B.card : ℝ) + U.card < 2*(A.card : ℝ) + 1 := by dsimp [C] at hcost; linarith
      exact_mod_cast hh
    rw [card_union_of_disjoint hdis]
    omega

end ErdosSuranyi708.PointwiseCharge

namespace ErdosSuranyi708.PointwiseCharge
open _root_.Finset

/-- The exact estimate for the capped prime-valuation score on a translated interval. -/
def CappedEnvelope : Prop :=
  ∀ (H : Finset ℕ) (w : ℕ → ℝ) (x M : ℕ), (∀ p ∈ H, p.Prime) →
    (∀ p ∈ H, 0 ≤ w p ∧ w p ≤ 1) →
    (∑ a ∈ window 0 M, max (cappedScore H w a-2) 0) +
      (1/2) * ∑ b ∈ window x M, bonus (cappedScore H w b) ≤
    ∑ b ∈ window x M, max (cappedScore H w b - 1) 0

theorem positive_of_envelope (env : CappedEnvelope) {A : Finset ℕ} {x M : ℕ}
    (ha : A ⊆ window 0 M) : ∃ B ⊆ window x M, Covers A B ∧ B.card ≤ 2 * A.card := by
  classical
  have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ a ≤ M := by simpa [window] using ha h
  obtain ⟨D⟩ := IntegralMatching.exists_data A x M hA
  let H := A.biUnion Nat.primeFactors \ D.unpriced
  let U := D.rows.image D.anchor ∪ D.repairs
  have hu : U ⊆ window x M := union_subset (by
    rintro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact D.anchor_mem a h) D.repairs_sub
  have hp (p : ℕ) (h : p ∈ H) : p.Prime := by
    obtain ⟨a, _, h'⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    exact Nat.prime_of_mem_primeFactors h'
  apply residual_selection (H := H) ha hu hp (fun p h hn ↦ D.cover p (by
    by_contra hc
    exact hn (mem_sdiff.mpr ⟨h,hc⟩)))
  intro w hw
  have pay := payment D hA w hw
  have transfer := cap_transfer (x := x) ha hp w (fun p h ↦ (hw p h).1)
  have analytic := env H w x M hp hw
  let Z := cappedScore H w
  have hin : (∑ a ∈ A, max (Z a-2) 0) ≤ ∑ a ∈ window 0 M, max (Z a-2) 0 :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ ↦ le_max_right _ _)
  have heq (z : ℝ) : z + slack z = 2 + max (z-2) 0 := by
    unfold slack
    rcases le_total z 2 with h|h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hsum := sum_congr (s₁ := A) rfl (fun a _ ↦ heq (Z a))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  change (∑ b ∈ U, lost (valuationScore H w b)) + _ ≤
    (∑ a ∈ A, slack (Z a)) + 1/2 + (1/2) * ∑ b ∈ window x M, bonus (Z b) at pay
  dsimp only [Z] at *
  linarith

theorem signed_of_envelope (env : CappedEnvelope) {lower : ℕ} (hl : 0 < lower) :
    PointwiseIntervalBound lower := by
  intro A hA hmin x
  have hC : (1 : ℝ) ≤ 2 * (A.card : ℝ) := by
    have hh : (1 : ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr hA
    linarith
  obtain ⟨B,hb,hcard,hdvd⟩ := lift_signed (x := x) hC (fun y ↦ by
    have hsub : A ⊆ window 0 (A.max' hA) := by
      intro a ha
      exact mem_Ioc.mpr ⟨by have := hmin a ha; omega, by simpa using le_max' A a ha⟩
    obtain ⟨S,hs,hc,hbound⟩ := positive_of_envelope (x := y) env hsub
    exact ⟨S,hs,hc,by exact_mod_cast hbound⟩)
  exact ⟨B,hb,by exact_mod_cast hcard,hdvd⟩

end ErdosSuranyi708.PointwiseCharge

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/ShortBudget.lean` -/

section
set_option warningAsError true
/-! The 2-adic mass of an initial segment, and the price of a short interval. -/

namespace ErdosSuranyi708.GeometricSieve.Short
open _root_.Finset

/-- Extend a bound for the binary weight by one binary digit at each step. -/
def digits (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,n => f n
  | h+1,n => (3*2^(h+1))*(n/2+n%2) + digits f h (n/2)

abbrev upper := digits (fun n ↦ min (3*n) (2*(n+1)))
abbrev lower := digits (2*·)

private theorem binary_step (n : ℕ) :
    mass (weight {2}) 0 n = (n/2:ℕ) + mass (weight {2}) 0 (n/2)/2 + (n%2:ℕ) := by
  have hd : n=2*(n/2)+n%2 := by omega
  have hr : n%2<2 := Nat.mod_lt _ (by decide)
  generalize n/2=q, n%2=r at *
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simp [hd,even_mass]
  · rw [hd,mass_add_one,zero_add,odd_weight,even_mass]; push_cast; ring

private theorem even_window (x q : ℕ) :
    mass (weight {2}) x (2*q) = q+mass (weight {2}) (x/2) q/2 := by
  have even (a : ℕ) : weight {2} (2*(a+1)) = weight {2} (a+1)/2 := by
    rw [weight_mul _ (by decide) (by omega)]
    simp [weight,Nat.prime_two.factorization]; ring
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,mass_add_one,mass_add_one,ih,mass_add_one (weight {2}) (x/2) q]
    by_cases h : x%2=0
    · rw [show x+(2*q+1)+1=2*(x/2+q+1) by omega,
        show x+2*q+1=2*(x/2+q)+1 by omega,even,odd_weight]
      push_cast; ring
    · rw [show x+(2*q+1)+1=2*(x/2+q+1)+1 by omega,
        show x+2*q+1=2*(x/2+q+1) by omega,even,odd_weight]
      push_cast; ring

/-- Every interval of length L contains at least the initial binary mass of length L−1. -/
theorem preceding_mass (x L : ℕ) :
    mass (weight {2}) 0 (L-1) ≤ mass (weight {2}) x L := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    by_cases ho : L%2=1
    · have hd : L=2*(L/2)+1 := by omega
      have hs := (discrepancy_singleton Nat.prime_two x L).1
      unfold discrepancy at hs
      rw [hd,mass_add_one (weight {2}) 0,zero_add,odd_weight] at hs
      rw [show L-1=2*(L/2) by omega]
      nth_rw 2 [hd]
      linarith
    by_cases hz : L=0
    · simp [hz]
    let q := L/2-1
    have hd : L=2*(q+1) := by dsimp [q]; omega
    have hh := ih (q+1) (by dsimp [q]; omega) (x/2)
    rw [Nat.add_one_sub_one] at hh
    rw [hd,show 2*(q+1)-1=2*q+1 by omega,mass_add_one,zero_add,odd_weight,
      even_mass,even_window]
    push_cast
    linarith

private theorem digit_bounds (h n : ℕ) :
    lower h n ≤ (3*2^h:ℝ)*mass (weight {2}) 0 n ∧
    (3*2^h:ℝ)*mass (weight {2}) 0 n ≤ upper h n := by
  induction h generalizing n with
  | zero =>
    obtain ⟨hl,hu⟩ := initial_parity n
    have ht : mass (weight {2}) 0 n ≤ n := by
      calc
        _ ≤ ∑ _t∈window 0 n, (1:ℝ) := sum_le_sum fun t _ ↦ weight_le_one _ _
        _ = _ := by simp [window]
    simp only [upper,lower,digits,pow_zero,mul_one,Nat.cast_min,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  | succ h ih =>
    obtain ⟨hl,hu⟩ := ih (n/2)
    simp only [upper,lower,digits] at hl hu ⊢
    rw [binary_step n]
    push_cast
    rw [pow_succ]
    constructor <;> linarith only [hl,hu]

/-- The clipped cost of one odd prime. -/
def cost (L k p : ℕ) := ∑ j∈Icc 1 (k+1), upper 3 ((L-1)/p^j+1)

def total (L k z : ℕ) := ∑ p∈z.primesLE.erase 2, cost L k p

private theorem level_upper (B : Finset ℕ) (hB : B=∅ ∨ B={2}) {p : ℕ}
    (hp : p.Prime) (hne : p≠2) (x L j : ℕ) :
    (if 2∈B then (24:ℝ) else 16)*
      (∑ t∈window x L, if p^j ∣ t then weight B t else 0) ≤ upper 3 ((L-1)/p^j+1) := by
  rw [level_mass B hB hp hne]
  let l := (x+L)/p^j-x/p^j
  let n := (L-1)/p^j+1
  have hl : l≤n := by
    by_cases h₀ : L=0
    · simp [l,n,h₀]
    have h := quotient_lengths x (L-1) L (pow_pos hp.pos j) (Or.inr (by omega))
    rcases h with h|h <;> dsimp [l,n] <;> omega
  have hu := (digit_bounds 3 n).2
  norm_num1 at hu
  rcases hB with rfl|rfl
  · simp only [notMem_empty,ite_false,mass,weight,Finset.sum_empty,pow_zero,sum_const,
      window,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
    have hm := (initial_parity n).1
    change 16*(l:ℝ) ≤ upper 3 n
    linarith [show (l:ℝ)≤n by exact_mod_cast hl]
  · simp only [mem_singleton,ite_true]
    have hshift := (discrepancy_singleton Nat.prime_two (x/p^j) l).2
    have hm : mass (weight {2}) 0 l ≤ mass (weight {2}) 0 n :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.add_le_add_left hl 0))
        (fun t _ _ ↦ weight_nonneg _ t)
    unfold discrepancy at hshift
    change 24*mass (weight {2}) (x/p^j) l ≤ upper 3 n
    linarith only [hm,hshift,hu]

private theorem scaled_line (S : Finset ℕ) (x L y k : ℕ) (hS : ∀p∈S, p.Prime ∧ p≤y) :
    ((k:ℝ)+1)*(lower 3 (L-1):ℝ) ≤
      (if 2∈S then (24:ℝ) else 16)*(2:ℝ)^k*mass (weight S) x L + total L k y := by
  let B : Finset ℕ := if 2∈S then {2} else ∅
  let c : ℝ := if 2∈S then 24 else 16
  have hB : B=∅ ∨ B={2} := by dsimp [B]; split <;> simp
  have hc : 0≤c := by dsimp [c]; split <;> norm_num
  have hb : 2∈B ↔ 2∈S := by dsimp [B]; split <;> simp_all
  have hbL := (digit_bounds 3 (L-1)).1
  norm_num1 at hbL
  have hbase : (lower 3 (L-1):ℝ) ≤ c*mass (weight B) x L := by
    by_cases h : 2∈S
    · have hs := preceding_mass x L
      simp only [c,B,h,ite_true]
      linarith only [hs,hbL]
    · simp only [c,B,h,ite_false,mass,weight,sum_empty,pow_zero,sum_const,window,Nat.card_Ioc,
        Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
      by_cases hz : L=0
      · simp [hz,lower,digits]
      have he : ((L-1:ℕ):ℝ)+1=L := by exact_mod_cast (show L-1+1=L by omega)
      linarith only [hbL,(initial_parity (L-1)).2,he]
  have hline := mul_le_mul_of_nonneg_left (parity_line S x L k (fun p hp ↦ (hS p hp).1)) hc
  change c*(_*mass (weight B) x L) ≤ c*(_*mass (weight S) x L+_) at hline
  have hcost {p : ℕ} (hp : p∈S.erase 2) :
      ∑ j∈Icc 1 (k+1), c*(∑ t∈window x L, if p^j∣t then weight B t else 0) ≤ cost L k p := by
    simp only [cost,Nat.cast_sum]
    apply sum_le_sum
    intro j _
    simpa only [hb,c] using level_upper B hB (hS p (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1 x L j
  have hagg := sum_le_sum (fun p hp ↦ hcost (p:=p) hp)
  simp only [←mul_sum] at hagg
  have hsub : S.erase 2 ⊆ y.primesLE.erase 2 := erase_subset_erase _ (fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(hS p hp).2,(hS p hp).1⟩)
  have ht : (∑ p∈S.erase 2, (cost L k p:ℝ)) ≤ total L k y := by
    exact_mod_cast sum_le_sum_of_subset (f:=cost L k) hsub
  have hk := mul_le_mul_of_nonneg_left hbase (by positivity : (0:ℝ)≤k+1)
  change _ ≤ c*(2:ℝ)^k*mass (weight S) x L+_
  linarith only [hline,hagg,ht,hk]

/-- Twice the rough source mass, with the prime 2 active. -/
def rough (L y : ℕ) := 2*(L.primeCounting-y.primeCounting)+((L/2).primeCounting-y.primeCounting)

/-- The lowest cutoff at which a prime still leaves at most two quotients. -/
def anchor (L : ℕ) := max 2 (L / 3)

theorem anchor_le {L y : ℕ} (hy : 2 ≤ y) (h : L < 3 * y) : anchor L ≤ y :=
  max_le hy (by omega)

/-- The price includes every odd prime up to the cutoff and every rough source past it. -/
def price (L k y : ℕ) := 12*2^k*rough L y + total L k y

private theorem crossed_cost {L p : ℕ} (k : ℕ) (h₂ : 3≤p) (h₃ : L<3*p) :
    cost L k p = upper 3 ((L-1)/p+1)+24*k := by
  have hsq : L<p^2 := lt_of_lt_of_le h₃ (by nlinarith only [h₂])
  have hI : 1∈Icc 1 (k+1) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h := (sum_erase_add (Icc 1 (k+1)) (fun j ↦ upper 3 ((L-1)/p^j+1)) hI).symm
  rw [cost,h,pow_one]
  have hh : (∑ j∈(Icc 1 (k+1)).erase 1,upper 3 ((L-1)/p^j+1)) =
      ∑ _j∈(Icc 1 (k+1)).erase 1,24 := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hd := hsq.trans_le (Nat.pow_le_pow_right (by omega : 0<p)
      (by have := (mem_Icc.mp hj).1; omega : 2≤j))
    rw [Nat.div_eq_of_lt ((Nat.sub_le L 1).trans_lt hd)]
    rfl
  rw [hh,sum_const,nsmul_eq_mul,card_erase_of_mem hI,Nat.card_Icc]
  simp only [Nat.cast_id,Nat.succ_sub_one]
  omega

private theorem price_step {L z : ℕ} (hz : 2 ≤ z) (h₃ : L < 3 * (z + 1)) (hL : z + 1 ≤ L) :
    price L 2 (z + 1) ≤ price L 2 z := by
  have hset := Nat.primesLE_succ z
  by_cases hp : (z+1).Prime
  · rw [ite_eq_left hp] at hset
    have hn : z+1∉z.primesLE := fun h ↦ (Nat.not_succ_le_self z) (Nat.le_of_mem_primesLE h)
    have hc : (z+1).primeCounting = z.primeCounting+1 := by
      simp only [←Nat.primesLE_card_eq_primeCounting,hset,card_insert_of_notMem hn]
    have ht (k : ℕ) : total L k (z+1) = cost L k (z+1)+total L k z := by
      simp [total,hset,erase_insert_of_ne (show z+1≠2 by omega),hn]
    have hg := crossed_cost (L:=L) (p:=z+1) (h₂:=by omega) (h₃:=h₃)
    have hπ := Nat.monotone_primeCounting hL
    rw [hc] at hπ
    let q := (L-1)/(z+1)
    have hq : q<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<z+1)).mpr ((Nat.sub_le L 1).trans_lt h₃)
    have hu : upper 3 (q+1)≤60 := by interval_cases q <;> decide
    by_cases half : z + 1 ≤ L / 2
    · have hh := Nat.monotone_primeCounting half
      rw [hc] at hh
      simp only [price, rough, ht, hg, hc]
      dsimp only [q] at hu
      norm_num1
      omega
    · have hq' : q < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < z + 1)).mpr (by omega)
      have hu' : upper 3 (q + 1) ≤ 36 := by interval_cases q <;> decide
      simp only [price, rough, ht, hg, hc]
      dsimp only [q] at hu'
      norm_num1
      omega
  · rw [ite_eq_right hp] at hset
    simp [price, rough, total, ← Nat.primesLE_card_eq_primeCounting, hset]

/-- Past one third of the length, raising the cutoff only lowers the price. -/
theorem price_antitone {L z y : ℕ} (hz : 2 ≤ z) (h₃ : L < 3 * (z + 1)) (hzy : z ≤ y)
    (hy : y ≤ L) : price L 2 y ≤ price L 2 z := by
  induction y, hzy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _h ih => exact (price_step (by omega) (by omega) hy).trans (ih (by omega))

theorem window_of_price {S : Finset ℕ} {x L y k : ℕ} (hS : ∀p∈S, p.Prime ∧ p≤y)
    (hp : y.Prime) (h3 : L<3*y) (h : price L k y ≤ (k+1)*lower 3 (L-1)) :
    (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  rw [show (∑ t∈(window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) = _ from
    rough_sum S y L hp.two_le h3 (fun p hp ↦ (hS p hp).2)]
  have H := scaled_line S x L y k hS
  have ha := Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_self L 2)) y.primeCounting
  have ha' : (((L/2).primeCounting-y.primeCounting:ℕ):ℝ) ≤ ((L.primeCounting-y.primeCounting:ℕ):ℝ) := by exact_mod_cast ha
  have hR : (12:ℝ)*(2:ℝ)^k*(2*((L.primeCounting-y.primeCounting:ℕ):ℝ)+
      (((L/2).primeCounting-y.primeCounting:ℕ):ℝ)) + total L k y ≤
      ((k:ℝ)+1)*lower 3 (L-1) := by
    dsimp [price,rough] at h
    exact_mod_cast h
  by_cases hmem : 2∈S <;> simp only [hmem,ite_true,ite_false] at H ⊢
  · apply le_of_mul_le_mul_left (a:=24*(2:ℝ)^k) _ (by positivity)
    linarith only [H,hR]
  · apply le_of_mul_le_mul_left (a:=16*(2:ℝ)^k) _ (by positivity)
    have hb := mul_le_mul_of_nonneg_left ha' (by positivity : 0≤(2:ℝ)^k)
    linarith only [H,hR,hb,show 0 ≤ (2:ℝ)^k*((L.primeCounting-y.primeCounting:ℕ):ℝ) by positivity]

end ErdosSuranyi708.GeometricSieve.Short

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/ShortEndpoint.lean` -/

section
set_option warningAsError true
namespace ErdosSuranyi708.GeometricSieve.Short
open _root_.Finset _root_.Nat

/-!
Every interval of length `L` has 2-adic weight at least the weight of `1, …, L−1`.
Capping odd exponents at 3, or at 2 when `L = 7`, makes the last-cofactor comparison
one inequality at the cutoff `max(2, ⌊L/3⌋)`.
-/

private theorem primeCounting_succ (n : ℕ) :
    (n + 1).primeCounting = n.primeCounting + if (n + 1).Prime then 1 else 0 := by
  simpa [primeCounting, primeCounting'] using count_succ (p := Nat.Prime) (n + 1)

private theorem upperBase_mono : Monotone fun n => min (3 * n) (2 * (n + 1)) := by
  intro a b hab
  exact le_min ((min_le_left _ _).trans (Nat.mul_le_mul_left _ hab))
    ((min_le_right _ _).trans (by omega))

private theorem digits_mono {f : ℕ → ℕ} (hf : Monotone f) (h : ℕ) : Monotone (digits f h) := by
  induction h with
  | zero => simpa [digits] using hf
  | succ h ih =>
    intro a b hab
    simp only [digits]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (ih (Nat.div_le_div_right hab))

private theorem upper_mono (h : ℕ) : Monotone (upper h) :=
  digits_mono upperBase_mono h

/-- Odd powers still charged when exponents above 3 are discarded. -/
private def clip (L p : ℕ) : ℕ :=
  upper 3 ((L - 1) / p + 1) + upper 3 ((L - 1) / p ^ 2 + 1) + upper 3 ((L - 1) / p ^ 3 + 1)

private theorem sum_Icc_three (f : ℕ → ℕ) : ∑ j ∈ Icc 1 3, f j = f 1 + f 2 + f 3 := by
  have h3 : Icc 1 3 = insert 3 (Icc 1 2) := by ext j; simp; omega
  have h2 : Icc 1 2 = insert 2 {1} := by ext j; simp; omega
  simp [h3, h2, sum_insert]
  omega

private theorem clip_cost (L p : ℕ) : clip L p = cost L 2 p := by
  rw [clip, cost, sum_Icc_three]
  simp [pow_one, pow_two]

private theorem clip_mono (L p : ℕ) : clip L p ≤ clip (L + 1) p := by
  unfold clip
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
    exact upper_mono 3 (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _)

private def rise (L p : ℕ) : ℕ := clip (L + 1) p - clip L p

private theorem div_pred {m p : ℕ} (hd : ¬p ∣ m) : m / p = (m - 1) / p := by
  cases m with
  | zero => rfl
  | succ m => simpa using succ_div_of_not_dvd hd

private theorem rise_zero {L p : ℕ} (_hp : p.Prime) (hd : ¬p ∣ L) : rise L p = 0 := by
  have hpow {j : ℕ} (hj : 0 < j) : ¬p ^ j ∣ L := fun h =>
    hd (dvd_trans (dvd_pow_self p (Nat.ne_of_gt hj)) h)
  have h1 := div_pred hd
  have h2 := div_pred (hpow (by decide : 0 < 2))
  have h3 := div_pred (hpow (by decide : 0 < 3))
  simp [rise, clip, h1, h2, h3]

private def divAll (n p : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if 0 < p ∧ n % p = 0 then divAll (n / p) p fuel else n

private theorem divAll_mul {n p fuel : ℕ} (hp : 1 < p) (hn : 0 < n) (hf : n < p ^ fuel) :
    ∃ k ≤ fuel, divAll n p fuel * p ^ k = n ∧ ¬p ∣ divAll n p fuel := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at hf
    omega
  | succ fuel ih =>
    unfold divAll
    split_ifs with hcond
    · obtain ⟨_, hmod⟩ := hcond
      have hd : p ∣ n := dvd_of_mod_eq_zero hmod
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hf' : n / p < p ^ fuel := by
        by_contra hle
        have hmul : p * p ^ fuel ≤ p * (n / p) := Nat.mul_le_mul_left _ (not_lt.mp hle)
        have hle' : p * p ^ fuel ≤ n := hmul.trans (Nat.mul_div_le n p)
        have hlt : n < p * p ^ fuel := by simpa [pow_succ, Nat.mul_comm] using hf
        exact absurd hle' (not_le.mpr hlt)
      obtain ⟨k, hk, hmul, hnd⟩ := ih hpos hf'
      refine ⟨k + 1, by omega, ?_, hnd⟩
      calc
        divAll (n / p) p fuel * p ^ (k + 1) = divAll (n / p) p fuel * p ^ k * p := by
          rw [pow_succ, Nat.mul_assoc]
        _ = n / p * p := by rw [hmul]
        _ = n := Nat.div_mul_cancel hd
    · have hd : ¬p ∣ n := fun hd => hcond ⟨by omega, (dvd_iff_mod_eq_zero).mp hd⟩
      exact ⟨0, by omega, by simp, hd⟩

/-- The odd primes through 97. Every composite below `97²` has a factor in this list. -/
private def odds : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private theorem odds_set : odds.toFinset = (range 98).filter fun p => p.Prime ∧ 2 < p := by
  decide +kernel

private theorem odds_nodup : odds.Nodup := by
  decide

private theorem odds_prime {p : ℕ} (hp : p ∈ odds) : p.Prime ∧ 2 < p ∧ p < 98 := by
  have hmem : p ∈ odds.toFinset := List.mem_toFinset.mpr hp
  rw [odds_set] at hmem
  obtain ⟨hr, hP, h2⟩ := mem_filter.mp hmem
  exact ⟨hP, h2, mem_range.mp hr⟩

private def divideOut (n : ℕ) : List ℕ → ℕ
  | [] => n
  | p :: ps => divideOut (if n % p = 0 then divAll n p 9 else n) ps

private def tally (L a n : ℕ) : List ℕ → ℕ
  | [] => if 1 < n ∧ n ≤ a then rise L n else 0
  | p :: ps =>
    if n % p = 0 then
      (if p ≤ a then rise L p else 0) + tally L a (divAll n p 9) ps
    else tally L a n ps

private theorem below_pow9 {n p : ℕ} (hn : n < 9216) (hp : 3 ≤ p) : n < p ^ 9 := by
  have h3 : 9216 < 3 ^ 9 := by decide
  exact hn.trans (h3.trans_le (Nat.pow_le_pow_left hp 9))

private theorem divideOut_spec {n : ℕ} (ps : List ℕ) (hn : 0 < n) (hU : n < 9216)
    (hps : ∀ p ∈ ps, p.Prime) (h3 : ∀ p ∈ ps, 3 ≤ p) :
    ∃ t, divideOut n ps * t = n ∧ (∀ q, q.Prime → q ∣ t → q ∈ ps) ∧
      ∀ q ∈ ps, ¬q ∣ divideOut n ps := by
  induction ps generalizing n with
  | nil =>
    refine ⟨1, by simp [divideOut], ?_, ?_⟩
    · intro q hq hd
      rw [Nat.dvd_one] at hd
      subst hd
      exact absurd hq (by decide : ¬(1 : ℕ).Prime)
    · intro q hq
      simp at hq
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hp3 : 3 ≤ p := h3 p (by simp)
    rw [divideOut]
    by_cases hd : n % p = 0
    · simp only [hd, ite_true]
      obtain ⟨k, _, hmul, hnd⟩ := divAll_mul (by omega) hn (below_pow9 hU hp3)
      have hpos : 0 < divAll n p 9 := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, zero_mul] at hmul
        exact hn.ne' hmul.symm
      have hlt : divAll n p 9 < 9216 :=
        lt_of_le_of_lt (Nat.le_of_dvd hn ⟨p ^ k, hmul.symm⟩) hU
      obtain ⟨t, ht, hfac, hfree⟩ := ih hpos hlt (fun q hq => hps q (by simp [hq]))
        (fun q hq => h3 q (by simp [hq]))
      refine ⟨t * p ^ k, ?_, ?_, ?_⟩
      · rw [← Nat.mul_assoc, ht, hmul]
      · intro q hq hqd
        rcases (hq.dvd_mul).mp hqd with hqt | hqp
        · exact List.mem_cons_of_mem p (hfac q hq hqt)
        · have heq : q = p := (prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
          simp [List.mem_cons, heq]
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · intro hd'
          exact hnd (dvd_trans hd' ⟨t, ht.symm⟩)
        · exact hfree q hq
    · simp only [hd, ite_false]
      obtain ⟨t, ht, hfac, hfree⟩ := ih hn hU (fun q hq => hps q (by simp [hq]))
        (fun q hq => h3 q (by simp [hq]))
      refine ⟨t, ht, ?_, ?_⟩
      · intro q hq hqd
        exact List.mem_cons_of_mem p (hfac q hq hqd)
      · intro q hq hdq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hd ((dvd_iff_mod_eq_zero).mp (dvd_trans hdq ⟨t, ht.symm⟩))
        · exact hfree q hq hdq

private theorem tally_eq {L a n : ℕ} (ps : List ℕ) (hn : 0 < n) (hU : n < 9216)
    (hps : ∀ p ∈ ps, p.Prime) (h3 : ∀ p ∈ ps, 3 ≤ p) (hnd : ps.Nodup) :
    tally L a n ps = (∑ p ∈ ps.toFinset.filter fun p => p ∣ n ∧ p ≤ a, rise L p) +
      (if 1 < divideOut n ps ∧ divideOut n ps ≤ a then rise L (divideOut n ps) else 0) := by
  induction ps generalizing n with
  | nil =>
    simp [tally, divideOut, List.toFinset_nil]
    rfl
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hp3 : 3 ≤ p := h3 p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have h3' : ∀ q ∈ ps, 3 ≤ q := fun q hq => h3 q (List.mem_cons_of_mem _ hq)
    rw [List.nodup_cons] at hnd
    rw [tally, divideOut]
    by_cases hd : n % p = 0
    · simp only [hd, ite_true]
      obtain ⟨k, _, hmul, _⟩ := divAll_mul (by omega) hn (below_pow9 hU hp3)
      set n' := divAll n p 9
      have hpos : 0 < n' := by
        have : n' ≠ 0 := fun h => by simp [n', h] at hmul; omega
        omega
      have hlt : n' < 9216 := lt_of_le_of_lt (Nat.le_of_dvd hn ⟨p ^ k, hmul.symm⟩) hU
      rw [ih hpos hlt hps' h3' hnd.2]
      have hiff {q : ℕ} (hq : q ∈ ps) : q ∣ n ↔ q ∣ n' := by
        have hqP := hps' q hq
        have hne : q ≠ p := fun eq => hnd.1 (eq ▸ hq)
        constructor
        · intro hqd
          rcases (hqP.dvd_mul).mp (by rwa [← hmul] at hqd) with hqn | hqp
          · exact hqn
          · exact absurd ((prime_dvd_prime_iff_eq hqP hp).mp (hqP.dvd_of_dvd_pow hqp)) hne
        · intro hqd
          exact hmul ▸ hqd.mul_right _
      by_cases hle : p ≤ a
      · have hnin : p ∉ ps.toFinset.filter (fun q => q ∣ n' ∧ q ≤ a) :=
          fun hmem => hnd.1 (List.mem_toFinset.mp (mem_filter.mp hmem).1)
        have hhead : p ∈ ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) := by
          refine mem_filter.mpr ⟨?_, dvd_of_mod_eq_zero hd, hle⟩
          rw [List.mem_toFinset, List.mem_cons]
          exact Or.inl rfl
        have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
            insert p (ps.toFinset.filter fun q => q ∣ n' ∧ q ≤ a) := by
          ext q
          constructor
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact mem_insert_self _ _
            · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,
                (hiff hmem).mp hdq, hqle⟩))
          · intro hq
            rw [mem_insert] at hq
            rcases hq with rfl | hq
            · exact hhead
            · have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
              have hdq := (mem_filter.mp hq).2.1
              have hqle := (mem_filter.mp hq).2.2
              refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem),
                (hiff hmem).mpr hdq, hqle⟩
        rw [hset, sum_insert hnin]
        simp [hle]
        omega
      · have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
            ps.toFinset.filter fun q => q ∣ n' ∧ q ≤ a := by
          ext q
          constructor
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd hqle hle
            · exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hiff hmem).mp hdq, hqle⟩
          · intro hq
            have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
            have hdq := (mem_filter.mp hq).2.1
            have hqle := (mem_filter.mp hq).2.2
            refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem),
              (hiff hmem).mpr hdq, hqle⟩
        rw [hset]
        simp [hle]
    · simp only [hd, ite_false]
      rw [ih hn hU hps' h3' hnd.2]
      have hset : ((p :: ps).toFinset.filter fun q => q ∣ n ∧ q ≤ a) =
          ps.toFinset.filter fun q => q ∣ n ∧ q ≤ a := by
        ext q
        constructor
        · intro hq
          have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
          have hdq := (mem_filter.mp hq).2.1
          have hqle := (mem_filter.mp hq).2.2
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hdq (by simpa [dvd_iff_mod_eq_zero] using hd)
          · exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hdq, hqle⟩
        · intro hq
          have hmem := List.mem_toFinset.mp (mem_filter.mp hq).1
          have hdq := (mem_filter.mp hq).2.1
          have hqle := (mem_filter.mp hq).2.2
          exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hmem), hdq, hqle⟩
      rw [hset]

attribute [irreducible] divAll divideOut tally

private theorem cofactor_prime {n : ℕ} (hn : 0 < n) (hU : n < 9216) (h2 : ¬2 ∣ n) :
    divideOut n odds = 1 ∨
      (divideOut n odds).Prime ∧ 97 < divideOut n odds ∧ divideOut n odds ∣ n := by
  obtain ⟨t, ht, _, hfree⟩ := divideOut_spec odds hn hU (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1)
  set m := divideOut n odds
  have hfac : ∀ q, q.Prime → q ∣ m → 97 < q := by
    intro q hq hqd
    have hqn : q ∣ n := dvd_trans hqd ⟨t, ht.symm⟩
    by_contra hle
    have h2q : 2 < q := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd (h ▸ hqn) h2
      · exact Nat.lt_of_le_of_ne hq.two_le (by rintro rfl; simp at h)
    have hmem : q ∈ odds.toFinset := by
      rw [odds_set, mem_filter, mem_range]
      exact ⟨by omega, hq, h2q⟩
    exact hfree q (List.mem_toFinset.mp hmem) hqd
  rcases eq_or_ne m 1 with h1 | h1
  · exact Or.inl h1
  · have hm : 1 < m := by
      have hpos : 0 < m := Nat.pos_of_dvd_of_pos ⟨t, ht.symm⟩ hn
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hpos) h1.symm
    have hsq : m < 97 * 97 := by
      have hm' : m ≤ n := Nat.le_of_dvd hn ⟨t, ht.symm⟩
      have h97 : 9216 < 97 * 97 := by decide
      exact lt_of_le_of_lt hm' (Nat.lt_trans hU h97)
    have hprime : m.Prime := by
      rw [prime_def_le_sqrt]
      refine ⟨by omega, ?_⟩
      intro r hr hs hd
      rw [le_sqrt] at hs
      have hr' : r < 97 := by
        by_contra hle
        have : 97 * 97 ≤ r * r := Nat.mul_le_mul (le_of_not_gt hle) (le_of_not_gt hle)
        exact absurd this (not_le.mpr (lt_of_le_of_lt hs hsq))
      obtain ⟨q, hq, hqd⟩ := exists_prime_and_dvd (by omega : r ≠ 1)
      have hqm : q ∣ m := hqd.trans hd
      have hqr : q ≤ r := Nat.le_of_dvd (by omega) hqd
      exact absurd (lt_of_le_of_lt hqr hr') (not_lt.mpr (le_of_lt (hfac q hq hqm)))
    exact Or.inr ⟨hprime, hfac m hprime dvd_rfl, ⟨t, ht.symm⟩⟩

private theorem large_is_cofactor {n q : ℕ} (hn : 0 < n) (hU : n < 9216) (h2 : ¬2 ∣ n)
    (hq : q.Prime) (hqd : q ∣ n) (hbig : 97 < q) : q = divideOut n odds := by
  obtain ⟨t, ht, hfac, _⟩ := divideOut_spec odds hn hU (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1)
  have hnot : q ∉ odds := fun h => by
    have := (odds_prime h).2.2
    omega
  rcases (hq.dvd_mul).mp (by rwa [← ht] at hqd) with hqm | hqt
  · rcases cofactor_prime hn hU h2 with h1 | ⟨hp, h97, _⟩
    · rw [h1, Nat.dvd_one] at hqm
      exact absurd hqm hq.ne_one
    · exact (prime_dvd_prime_iff_eq hq hp).mp hqm
  · exact False.elim (hnot (hfac q hq hqt))

private def bump (L : ℕ) : ℕ := tally L (anchor L) (divAll L 2 14) odds

private theorem bump_sum {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    bump L = ∑ p ∈ (anchor L).primesLE.erase 2, rise L p := by
  have hpow : L < 2 ^ 14 := Nat.lt_trans hU (by decide : 9216 < 2 ^ 14)
  obtain ⟨k, _, hmul, hodd⟩ := divAll_mul (by decide) hL hpow
  set n := divAll L 2 14
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, zero_mul] at hmul
    exact hL.ne' hmul.symm
  have hlt : n < 9216 := lt_of_le_of_lt (Nat.le_of_dvd hL ⟨2 ^ k, hmul.symm⟩) hU
  have hdiv {q : ℕ} (hq : q.Prime) (h2 : 2 < q) : q ∣ L ↔ q ∣ n := by
    constructor
    · intro hqd
      rcases (hq.dvd_mul).mp (by rwa [← hmul] at hqd) with hqn | hq2
      · exact hqn
      · exact absurd ((prime_dvd_prime_iff_eq hq prime_two).mp (hq.dvd_of_dvd_pow hq2))
          (Ne.symm (_root_.ne_of_lt h2))
    · intro hqd
      rw [← hmul]
      exact hqd.mul_right _
  rw [bump, tally_eq odds hn hlt (fun p hp => (odds_prime hp).1)
    (fun p hp => (odds_prime hp).2.1) odds_nodup]
  set m := divideOut n odds with hm
  have drop_idle :
      (∑ p ∈ ((anchor L).primesLE.erase 2).filter (· ∣ L), rise L p) =
        ∑ p ∈ (anchor L).primesLE.erase 2, rise L p :=
    sum_subset (filter_subset (· ∣ L) _) fun p hp hnin =>
      rise_zero (prime_of_mem_primesLE (mem_erase.mp hp).2)
        (fun hd => hnin (mem_filter.mpr ⟨hp, hd⟩))
  rcases cofactor_prime hn hlt hodd with hm1 | ⟨hmP, hm97, hmD⟩
  · have hzero : ¬(1 < m ∧ m ≤ anchor L) := by
      rw [hm, hm1]
      exact fun h => Nat.lt_irrefl 1 h.1
    simp only [hzero, ite_false, add_zero]
    have hset : odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) =
        ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
      ext q
      constructor
      · intro hq
        obtain ⟨hmem, hqd, hle⟩ := mem_filter.mp hq
        obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
          mem_primesLE.mpr ⟨hle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
      · intro hq
        obtain ⟨herase, hqd⟩ := mem_filter.mp hq
        obtain ⟨hne, hprime⟩ := mem_erase.mp herase
        obtain ⟨hle, hP⟩ := mem_primesLE.mp hprime
        have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
        have hsmall : q ≤ 97 := by
          by_contra hbig
          exact hP.ne_one ((large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega)).trans hm1)
        have hmem : q ∈ odds := by
          rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
          exact ⟨by omega, hP, h2⟩
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hdiv hP h2).mp hqd, hle⟩
    rw [hset, drop_idle]
  · have hbig : m ∉ odds := fun h => by
      have := (odds_prime h).2.2
      omega
    by_cases hle : m ≤ anchor L
    · have hone : 1 < m := hmP.one_lt
      have htwo : 2 < m := lt_trans (by decide : 2 < 97) hm97
      simp [hone, hle]
      have hnin : m ∉ odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) :=
        fun h => hbig (List.mem_toFinset.mp (mem_filter.mp h).1)
      rw [add_comm, ← sum_insert hnin]
      have hset : insert m (odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L)) =
          ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
        ext q
        constructor
        · intro hq
          rw [mem_insert] at hq
          rcases hq with rfl | hq
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt htwo),
              mem_primesLE.mpr ⟨hle, hmP⟩⟩, (hdiv hmP htwo).mpr hmD⟩
          · obtain ⟨hmem, hqd, hqle⟩ := mem_filter.mp hq
            obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
              mem_primesLE.mpr ⟨hqle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
        · intro hq
          obtain ⟨herase, hqd⟩ := mem_filter.mp hq
          obtain ⟨hne, hprime⟩ := mem_erase.mp herase
          obtain ⟨hqle, hP⟩ := mem_primesLE.mp hprime
          have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
          by_cases hqm : q = m
          · exact mem_insert.mpr (Or.inl hqm)
          · have hsmall : q ≤ 97 := by
              by_contra hgt
              exact hqm (large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega))
            have hmem : q ∈ odds := by
              rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
              exact ⟨by omega, hP, h2⟩
            exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,
              (hdiv hP h2).mp hqd, hqle⟩))
      rw [hset, drop_idle]
    · have hzero : ¬(1 < m ∧ m ≤ anchor L) := fun h => hle h.2
      simp only [hzero, ite_false, add_zero]
      have hset : odds.toFinset.filter (fun p => p ∣ n ∧ p ≤ anchor L) =
          ((anchor L).primesLE.erase 2).filter (· ∣ L) := by
        ext q
        constructor
        · intro hq
          obtain ⟨hmem, hqd, hqle⟩ := mem_filter.mp hq
          obtain ⟨hP, h2, _⟩ := odds_prime (List.mem_toFinset.mp hmem)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm (_root_.ne_of_lt h2),
            mem_primesLE.mpr ⟨hqle, hP⟩⟩, (hdiv hP h2).mpr hqd⟩
        · intro hq
          obtain ⟨herase, hqd⟩ := mem_filter.mp hq
          obtain ⟨hne, hprime⟩ := mem_erase.mp herase
          obtain ⟨hqle, hP⟩ := mem_primesLE.mp hprime
          have h2 : 2 < q := lt_of_le_of_ne hP.two_le hne.symm
          have hsmall : q ≤ 97 := by
            by_contra hgt
            have hq' : q = m := large_is_cofactor hn hlt hodd hP ((hdiv hP h2).mp hqd) (by omega)
            exact hle (hq' ▸ hqle)
          have hmem : q ∈ odds := by
            rw [← List.mem_toFinset, odds_set, mem_filter, mem_range]
            exact ⟨by omega, hP, h2⟩
          exact mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, (hdiv hP h2).mp hqd, hqle⟩
      rw [hset, drop_idle]

set_option allowUnsafeReducibility true in
attribute [semireducible] divAll divideOut tally

/-- Trial division by odd candidates, stopping once the square passes `n`. -/
private def oddTrial (n p : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < p * p then true else if n % p = 0 then false else oddTrial n (p + 2) fuel

private theorem oddTrial_iff {n p fuel : ℕ}
    (hclear : ∀ m, 2 ≤ m → m < p → m % 2 = 1 → ¬m ∣ n) (h2 : ¬2 ∣ n) (hp : 2 ≤ p)
    (hodd : p % 2 = 1) (hfuel : n < p + 2 * fuel) :
    oddTrial n p fuel = true ↔ ∀ m, 2 ≤ m → m * m ≤ n → ¬m ∣ n := by
  induction fuel generalizing p with
  | zero =>
    have hn : n < p := by simpa using hfuel
    constructor
    · intro _ m hm hs hd
      have hmp : m < p := ((Nat.le_mul_self m).trans hs).trans_lt hn
      by_cases he : m % 2 = 0
      · exact h2 (dvd_trans (dvd_of_mod_eq_zero he) hd)
      · exact hclear m hm hmp (by omega) hd
    · intro _; rfl
  | succ fuel ih =>
    unfold oddTrial
    split_ifs with hsq hmod
    · constructor
      · intro _ m hm hs hd
        have hmp : m < p := by
          by_contra hle
          have hge : p ≤ m := le_of_not_gt hle
          exact not_le.mpr (lt_of_lt_of_le hsq (Nat.mul_le_mul hge hge)) hs
        by_cases he : m % 2 = 0
        · exact h2 (dvd_trans (dvd_of_mod_eq_zero he) hd)
        · exact hclear m hm hmp (by omega) hd
      · intro _; rfl
    · constructor
      · intro h
        cases h
      · intro h
        exact h p hp (not_lt.mp hsq) (dvd_of_mod_eq_zero hmod)
    · apply ih
      · intro m hm hlt hodd' hd
        rcases lt_or_ge m p with hmp | hmp
        · exact hclear m hm hmp hodd' hd
        · have hdis : m = p ∨ m = p + 1 := by omega
          rcases hdis with rfl | rfl
          · exact hmod ((dvd_iff_mod_eq_zero).mp hd)
          · omega
      · omega
      · omega
      · omega

private def natPrime (n : ℕ) : Bool :=
  if n < 2 then false else if n % 2 = 0 then n == 2 else oddTrial n 3 n

private theorem natPrime_iff (n : ℕ) : natPrime n = true ↔ n.Prime := by
  unfold natPrime
  by_cases hn : n < 2
  · simp only [hn, ite_true]
    constructor
    · intro h
      simp at h
    · intro hp
      exact absurd hp.two_le (not_le.mpr hn)
  · have h2 : 2 ≤ n := le_of_not_gt hn
    by_cases he : n % 2 = 0
    · simp only [hn, he, ite_false, ite_true, beq_iff_eq]
      constructor
      · rintro rfl
        exact Nat.prime_two
      · intro hp
        rcases hp.eq_two_or_odd with rfl | hodd
        · rfl
        · omega
    · simp only [hn, he, ite_false]
      have hnd : ¬2 ∣ n := by simpa [dvd_iff_mod_eq_zero] using he
      rw [oddTrial_iff (fun m hm hlt hodd hd => by omega) hnd (by decide) (by decide) (by omega)]
      rw [Nat.prime_def_le_sqrt]
      constructor
      · intro h
        exact ⟨h2, fun m hm hs hd => h m hm (Nat.le_sqrt.mp hs) hd⟩
      · intro ⟨_, h⟩ m hm hs hd
        exact h m hm (Nat.le_sqrt.mpr hs) hd

private theorem bit_prime (n : ℕ) :
    (if natPrime n then (1 : ℕ) else 0) = if n.Prime then 1 else 0 := by
  by_cases h : n.Prime
  · simp [h, (natPrime_iff n).mpr h]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) h
      | false => rfl
    simp [h, hb]

private theorem anchor_succ (L : ℕ) :
    anchor (L + 1) = anchor L ∨ anchor (L + 1) = anchor L + 1 := by
  unfold anchor
  omega

private theorem half_counting (L : ℕ) :
    ((L + 1) / 2).primeCounting = (L / 2).primeCounting +
      if L % 2 = 1 ∧ (L / 2 + 1).Prime then 1 else 0 := by
  by_cases h : L % 2 = 1
  · have hdiv : (L + 1) / 2 = L / 2 + 1 := by omega
    simp [h, hdiv, primeCounting_succ]
  · have hdiv : (L + 1) / 2 = L / 2 := by omega
    simp [hdiv, h]

private theorem anchor_counting (L : ℕ) :
    (anchor (L + 1)).primeCounting = (anchor L).primeCounting +
      if anchor (L + 1) = anchor L + 1 ∧ (anchor (L + 1)).Prime then 1 else 0 := by
  rcases anchor_succ L with h | h
  · simp [h]
  · rw [h]
    by_cases hp : (anchor L + 1).Prime
    · simp [primeCounting_succ, hp]
    · simp [primeCounting_succ, hp]

private theorem rise_cost (L p : ℕ) : rise L p = cost (L + 1) 2 p - cost L 2 p := by
  rw [rise, clip_cost, clip_cost]

private theorem cost_mono (L p : ℕ) : cost L 2 p ≤ cost (L + 1) 2 p := by
  rw [← clip_cost, ← clip_cost]
  exact clip_mono L p

private theorem sum_sub {s : Finset ℕ} (f g : ℕ → ℕ) (hle : ∀ p ∈ s, g p ≤ f p) :
    ∑ p ∈ s, f p = ∑ p ∈ s, g p + ∑ p ∈ s, (f p - g p) := by
  have h : ∑ p ∈ s, f p = ∑ p ∈ s, (g p + (f p - g p)) := by
    refine sum_congr rfl ?_
    intro p hp
    exact (Nat.add_sub_of_le (hle p hp)).symm
  rw [h, sum_add_distrib]

private theorem total_fixed {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    total (L + 1) 2 (anchor L) = total L 2 (anchor L) + bump L := by
  rw [total, total, sum_sub (fun p => cost (L + 1) 2 p) (fun p => cost L 2 p) fun _ _ => cost_mono L _]
  have hr : ∑ p ∈ (anchor L).primesLE.erase 2, (cost (L + 1) 2 p - cost L 2 p) = bump L := by
    rw [bump_sum hL hU]
    refine sum_congr rfl ?_
    intro p _
    exact (rise_cost L p).symm
  rw [hr]

private theorem total_step {L : ℕ} (hL : 0 < L) (hU : L < 9216) :
    total (L + 1) 2 (anchor (L + 1)) = total L 2 (anchor L) + bump L +
      if anchor (L + 1) = anchor L + 1 ∧ (anchor (L + 1)).Prime then
        clip (L + 1) (anchor (L + 1)) else 0 := by
  rcases anchor_succ L with h | h
  · simp [h, total_fixed hL hU]
  · have hset := Nat.primesLE_succ (anchor L)
    by_cases hp : (anchor L + 1).Prime
    · rw [ite_eq_left hp] at hset
      have hnin : anchor L + 1 ∉ (anchor L).primesLE := fun hmem =>
        Nat.not_succ_le_self _ (Nat.le_of_mem_primesLE hmem)
      have hne : anchor L + 1 ≠ 2 := by
        have : 2 ≤ anchor L := le_max_left _ _
        omega
      have ht : total (L + 1) 2 (anchor (L + 1)) =
          cost (L + 1) 2 (anchor (L + 1)) + total (L + 1) 2 (anchor L) := by
        rw [total, h, hset, erase_insert_of_ne hne,
          sum_insert (fun hmem => hnin (mem_of_mem_erase hmem)), total]
      rw [ht, total_fixed hL hU, clip_cost, h]
      simp [hp]
      omega
    · rw [ite_eq_right hp] at hset
      have heq : total (L + 1) 2 (anchor (L + 1)) = total (L + 1) 2 (anchor L) := by
        rw [total, total, h, hset]
      rw [heq, total_fixed hL hU, h]
      simp [hp]

private structure Run where
  len : ℕ
  piL : ℕ
  piH : ℕ
  piA : ℕ
  tot : ℕ

private def origin : Run := { len := 2, piL := 1, piH := 0, piA := 1, tot := 0 }

private def agrees (r : Run) : Prop :=
  r.piL = r.len.primeCounting ∧ r.piH = (r.len / 2).primeCounting ∧
    r.piA = (anchor r.len).primeCounting ∧ r.tot = total r.len 2 (anchor r.len)

private def budget (r : Run) : ℕ :=
  48 * (2 * (r.piL - r.piA) + (r.piH - r.piA)) + r.tot

private def pass (r : Run) : Bool :=
  if r.len = 7 then true else decide (budget r ≤ 3 * lower 3 (r.len - 1))

private def step (r : Run) : Run where
  len := r.len + 1
  piL := r.piL + if natPrime (r.len + 1) then 1 else 0
  piH := r.piH + if decide (r.len % 2 = 1) && natPrime (r.len / 2 + 1) then 1 else 0
  piA := r.piA +
    if decide (anchor (r.len + 1) = anchor r.len + 1) && natPrime (anchor (r.len + 1)) then 1 else 0
  tot := r.tot + bump r.len +
    if decide (anchor (r.len + 1) = anchor r.len + 1) && natPrime (anchor (r.len + 1)) then
      clip (r.len + 1) (anchor (r.len + 1)) else 0

private theorem origin_agrees : agrees origin := by
  unfold agrees origin anchor total
  decide

private theorem guard_prime (p : Prop) [Decidable p] (n a z : ℕ) :
    (if decide p && natPrime n then a else z) = if p ∧ n.Prime then a else z := by
  by_cases hp : p <;> by_cases hq : n.Prime
  · simp [hp, hq, (natPrime_iff n).mpr hq]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) hq
      | false => rfl
    simp [hp, hq, hb]
  · simp [hp, hq, (natPrime_iff n).mpr hq]
  · have hb : natPrime n = false := by
      cases hb : natPrime n with
      | true => exact absurd ((natPrime_iff n).mp hb) hq
      | false => rfl
    simp [hp, hq, hb]

private theorem step_agrees {r : Run} (ha : agrees r) (h2 : 2 ≤ r.len) (hU : r.len < 9216) :
    agrees (step r) := by
  rcases ha with ⟨hπ, hH, hA, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [step, hπ, primeCounting_succ, bit_prime]
  · simp only [step, hH, half_counting, guard_prime]
  · simp only [step, hA, anchor_counting, guard_prime]
  · simp only [step, hT, total_step (by omega) hU, guard_prime]

private def advance : ℕ → Run → Run
  | 0, r => r
  | fuel + 1, r => advance fuel (step r)

private theorem advance_add (a b : ℕ) (r : Run) :
    advance (a + b) r = advance b (advance a r) := by
  induction a generalizing r with
  | zero => simp [advance]
  | succ a ih => simp only [Nat.succ_add, advance, ih]

private theorem advance_len (fuel : ℕ) (r : Run) : (advance fuel r).len = r.len + fuel := by
  induction fuel generalizing r with
  | zero => simp [advance]
  | succ fuel ih =>
    rw [advance, ih (step r)]
    simp [step]
    omega

private theorem advance_agrees {fuel : ℕ} {r : Run} (ha : agrees r) (h2 : 2 ≤ r.len)
    (hU : r.len + fuel < 9216) : agrees (advance fuel r) := by
  induction fuel generalizing r with
  | zero => exact ha
  | succ fuel ih =>
    rw [advance]
    exact ih (step_agrees ha h2 (by omega)) (by simp [step]; omega) (by simp [step]; omega)

private def chunk : ℕ → Run → Bool × Run
  | 0, r => (true, r)
  | fuel + 1, r =>
    let next := chunk fuel (step r)
    (pass r && next.1, next.2)

private theorem bool_and {a b : Bool} (h : a && b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem chunk_sound (fuel : ℕ) (r : Run) (h : (chunk fuel r).1 = true) :
    (∀ i, i < fuel → pass (advance i r) = true) ∧ (chunk fuel r).2 = advance fuel r := by
  induction fuel generalizing r with
  | zero => exact ⟨fun i hi => absurd hi (by omega), rfl⟩
  | succ fuel ih =>
    simp only [chunk] at h ⊢
    have hpass : pass r = true := (bool_and h).1
    obtain ⟨hrest, hstate⟩ := ih (step r) (bool_and h).2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp [advance, hpass]
      | succ i =>
        simpa [advance] using hrest i (by omega)
    · simpa [advance] using hstate

private def blocks : ℕ → Run → Bool × Run
  | 0, r => (true, r)
  | n + 1, r =>
    let next := chunk 64 r
    let rest := blocks n next.2
    (next.1 && rest.1, rest.2)

private theorem blocks_sound (n : ℕ) (r : Run) (h : (blocks n r).1 = true) :
    (∀ i, i < n * 64 → pass (advance i r) = true) ∧ (blocks n r).2 = advance (n * 64) r := by
  induction n generalizing r with
  | zero => exact ⟨fun i hi => absurd hi (by omega), by simp [blocks, advance]⟩
  | succ n ih =>
    simp only [blocks] at h ⊢
    obtain ⟨hhead, hstate⟩ := chunk_sound 64 r (bool_and h).1
    obtain ⟨htail, hrest⟩ := ih (chunk 64 r).2 (bool_and h).2
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hlow : i < 64
      · exact hhead i hlow
      · have hj : i - 64 < n * 64 := by omega
        have hsum : i = 64 + (i - 64) := by omega
        rw [hsum, advance_add, ← hstate]
        exact htail (i - 64) hj
    · rw [hrest, hstate]
      have hmul : (n + 1) * 64 = 64 + n * 64 := by omega
      rw [hmul, advance_add]

set_option maxHeartbeats 0
set_option maxRecDepth 2048

/-- Lengths `2` through `9215`: `143` blocks of `64`, then the last `62` steps. -/
private theorem scanned :
    (blocks 143 origin).1 = true ∧ (chunk 62 (blocks 143 origin).2).1 = true := by
  decide +kernel

private theorem scanned_pass (i : ℕ) (hi : i < 9214) : pass (advance i origin) = true := by
  obtain ⟨hblocks, htail0⟩ := scanned
  obtain ⟨hlow, hstate⟩ := blocks_sound 143 origin hblocks
  obtain ⟨htail, _⟩ := chunk_sound 62 (blocks 143 origin).2 htail0
  by_cases hsplit : i < 143 * 64
  · exact hlow i hsplit
  · have hj : i - 143 * 64 < 62 := by omega
    have hsum : i = 143 * 64 + (i - 143 * 64) := by omega
    rw [hsum, advance_add, ← hstate]
    exact htail (i - 143 * 64) hj

private theorem budget_price {r : Run} (ha : agrees r) :
    budget r = price r.len 2 (anchor r.len) := by
  rcases ha with ⟨hπ, hH, hA, hT⟩
  simp only [budget, price, rough, hπ, hH, hA, hT]
  norm_num

private theorem pass_price {r : Run} (h : pass r = true) (h7 : r.len ≠ 7) (ha : agrees r) :
    price r.len 2 (anchor r.len) ≤ 3 * lower 3 (r.len - 1) := by
  unfold pass at h
  simp only [h7, ite_false] at h
  have hineq := of_decide_eq_true h
  rwa [budget_price ha] at hineq

private theorem anchor_price {L : ℕ} (h2 : 2 ≤ L) (hU : L < 9216) (h7 : L ≠ 7) :
    price L 2 (anchor L) ≤ 3 * lower 3 (L - 1) := by
  have hpass := scanned_pass (L - 2) (by omega)
  have hbound : origin.len + (L - 2) < 9216 := by
    simp only [origin]
    omega
  have hag := advance_agrees origin_agrees (by decide : (2 : ℕ) ≤ 2) hbound
  have hlen : (advance (L - 2) origin).len = L := by
    rw [advance_len]
    simp [origin]
    omega
  simpa [hlen] using pass_price hpass (by simpa [hlen] using h7) hag

private theorem seven {S : Finset ℕ} {y x : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hp : y.Prime)
    (hy : y ≤ 7) (h₃ : 7 < 3 * y) :
    (∑ t ∈ (window 0 7).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x 7 := by
  have hy3 : 3 ≤ y := by omega
  have hy7 : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  rcases hy7 with rfl | rfl | rfl | rfl | rfl
  · exact window_of_price (k := 1) hS hp h₃ (by decide)
  · exact absurd hp (by decide : ¬Nat.Prime 4)
  · exact window_of_price (k := 1) hS hp h₃ (by decide)
  · exact absurd hp (by decide : ¬Nat.Prime 6)
  · exact window_of_price (k := 1) hS hp h₃ (by decide)

theorem window {S : Finset ℕ} {y x L : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) (hp : y.Prime)
    (hy : y ≤ L) (h₃ : L < 3 * y) (hl : L < 9216) :
    (∑ t ∈ (window 0 L).filter (fun t ↦ ¬smooth y t), weight S t) ≤ mass (weight S) x L := by
  have h2 : 2 ≤ L := hp.two_le.trans hy
  by_cases h7 : L = 7
  · subst h7
    exact seven hS hp hy h₃
  · exact window_of_price (k := 2) hS hp h₃
      ((price_antitone (le_max_left _ _) (by
        have hfloor : L / 3 ≤ anchor L := le_max_right _ _
        omega) (anchor_le hp.two_le h₃) hy).trans (anchor_price h2 hl h7))

end ErdosSuranyi708.GeometricSieve.Short

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Pointwise/Exact.lean` -/

section
set_option warningAsError true
/-! The three length regimes, assembled into the capped envelope. -/

namespace ErdosSuranyi708

private theorem geometric_transfer : ValuationEnvelope.GeometricTransfer :=
  GeometricSieve.nonsmooth_le_of_lastCase (fun S y x L hS hp hy h₃ ↦ by
    by_cases hs : L<9216
    · exact GeometricSieve.Short.window hS hp hy h₃ hs
    by_cases hm : L<9000000
    · exact GeometricSieve.middle_window S y x L hS hp hy h₃ (by omega) hm
    · exact GeometricSieve.large_window GeometricSieve.prime_recip_sum_le S y x L hS hp hy h₃
        (by omega))

/-- The interval estimate pays the cost of rounding every remaining prime constraint. -/
theorem exact_envelope : PointwiseCharge.CappedEnvelope := by
  intro P w x M hp hw
  have h := ValuationEnvelope.sharpened_hinge_of_sieve geometric_transfer P w x M hp
    (fun p hh ↦ (hw p hh).1)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at h
  change _ + (1/2) * (∑ b ∈ window x M, min 1 (hinge (cappedScore P w b))) ≤
    ∑ b ∈ window x M, hinge (cappedScore P w b)
  linarith

end ErdosSuranyi708

end

/-! ### Upstream module `conjectures/ErdosSuranyi708/Proof.lean` -/

section
set_option warningAsError true
/-!
The argument is read in this order.

1. `Pointwise/Matching.lean` fixes anchors and at most one repair for each matched input.
2. `Pointwise/Payment.lean` turns the repairs and the remaining primes into a budget of `2n + 1/2`.
3. `Pointwise/Envelope.lean`, with `FairMean.lean` and `ValuationPairs.lean`, compares the
   translated interval with `1, …, M`.
4. `Pointwise/Sieve.lean` moves each weighted count from the initial segment to every interval.
   Below length `9216` the last cofactor step is one 2-adic inequality, in
   `Pointwise/ShortEndpoint.lean`. Longer intervals are in `Pointwise/MiddleEndpoint.lean`
   and `Pointwise/LargeEndpoint.lean`.
5. `Pointwise/Rounding.lean` rounds the fractional selection. The resulting integer is at most `2n`.
-/

namespace ErdosSuranyi708
open _root_.Finset

/-- At most two selections per input suffice for every nonempty set of integers at least 2. -/
theorem pointwise_resolution : PointwiseConjecture :=
  PointwiseCharge.signed_of_envelope exact_envelope (by decide : 0 < 2)

end ErdosSuranyi708

end


/-- Erdős Problem 708: `g(n) ≤ 2n`. If `A` is a nonempty finite set of integers at least 2 with largest
element `M`, then among any `M` consecutive integers there are at most `2 * |A|` whose product is
divisible by the product of `A`. -/
theorem erdos_708 : ∀ (A : Finset ℕ) (hA : A.Nonempty), (∀ a ∈ A, 2 ≤ a) → ∀ x : ℤ,
    ∃ B ⊆ Finset.Ioc x (x + (A.max' hA : ℤ)), B.card ≤ 2 * A.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b :=
  ErdosSuranyi708.pointwise_resolution

#print axioms erdos_708
-- 'Erdos708.erdos_708' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos708
