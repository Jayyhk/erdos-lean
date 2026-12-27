import Mathlib

namespace Erdos921

/-
# Erdős Problem 921

Let $k\geq 4$ and let $f_k(n)$ be the largest $m$ such that there is a graph on $n$ vertices with
chromatic number $k$ in which every odd cycle has length $> m$. Is it true that
\[f_k(n) \asymp n^{\frac{1}{k-2}}?\]

The answer is **yes**, by Kierstead, Szemerédi and Trotter: `erdos_921` proves $f_k(n) =
\Theta(n^{\frac{1}{k-2}})$ for every $k \geq 4$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos921.lean`), with Codex and GPT-5.6
Sol as formal authors; the 9 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
universe u v

/-! ### Upstream module `ErdosProblems/Erdos921/KST.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat

namespace KST

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type u}

/-- A proper coloring of the vertices in `S`; vertices outside `S` are ignored. -/
def ColorableOn (G : SimpleGraph V) (S : Finset V) (c : ℕ) : Prop :=
  ∃ color : V → Fin c,
    ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S → G.Adj v w → color v ≠ color w

lemma colorableOn_mono {G : SimpleGraph V} {S T : Finset V} {c : ℕ}
    (hST : S ⊆ T) (h : ColorableOn G T c) : ColorableOn G S c := by
  obtain ⟨color, hcolor⟩ := h
  exact ⟨color, fun _ hv _ hw hadj ↦ hcolor (hST hv) (hST hw) hadj⟩

lemma colorableOn_univ_iff [Fintype V] {G : SimpleGraph V} {c : ℕ} :
    ColorableOn G Finset.univ c ↔ G.Colorable c := by
  constructor
  · rintro ⟨color, hcolor⟩
    exact ⟨SimpleGraph.Coloring.mk color fun h ↦ hcolor (by simp) (by simp) h⟩
  · rintro ⟨color, hcolor⟩
    exact ⟨color, fun _ _ _ _ h ↦ hcolor h⟩

lemma colorableOn_empty (G : SimpleGraph V) (c : ℕ) [Nonempty (Fin c)] :
    ColorableOn G ∅ c := by
  exact ⟨fun _ ↦ Classical.choice inferInstance, by simp⟩

lemma colorableOn_one_iff {G : SimpleGraph V} {S : Finset V} :
    ColorableOn G S 1 ↔ ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S → ¬G.Adj v w := by
  constructor
  · rintro ⟨color, hcolor⟩ v hv w hw hadj
    exact (hcolor hv hw hadj) (Subsingleton.elim _ _)
  · intro h
    exact ⟨fun _ ↦ 0, fun _ hv _ hw hadj _heq ↦ h hv hw hadj⟩

lemma exists_adj_of_not_colorableOn_one {G : SimpleGraph V} {S : Finset V}
    (h : ¬ColorableOn G S 1) :
    ∃ v ∈ S, ∃ w ∈ S, G.Adj v w := by
  rw [colorableOn_one_iff] at h
  push Not at h
  exact h

/-- Color the union with disjoint palettes.  No separation hypothesis is
needed because vertices in the two pieces receive colors in different summands. -/
lemma colorableOn_union [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {a b : ℕ}
    (hS : ColorableOn G S a) (hT : ColorableOn G T b) :
    ColorableOn G (S ∪ T) (a + b) := by
  obtain ⟨cS, hcS⟩ := hS
  obtain ⟨cT, hcT⟩ := hT
  let color : V → Fin (a + b) := fun v ↦
    if v ∈ S then Fin.castAdd b (cS v) else Fin.natAdd a (cT v)
  refine ⟨color, ?_⟩
  intro v hv w hw hadj heq
  simp only [Finset.mem_union] at hv hw
  by_cases hvS : v ∈ S <;> by_cases hwS : w ∈ S
  · apply hcS hvS hwS hadj
    have := congrArg Fin.val heq
    exact Fin.eq_of_val_eq (by simpa [color, hvS, hwS] using this)
  · have : (Fin.castAdd b (cS v) : Fin (a + b)) ≠ Fin.natAdd a (cT w) :=
      by
        intro h
        have he := congrArg Fin.val h
        have hvlt := (cS v).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at he
        omega
    exact this (by simpa [color, hvS, hwS] using heq)
  · have : (Fin.natAdd a (cT v) : Fin (a + b)) ≠ Fin.castAdd b (cS w) :=
      by
        intro h
        have he := congrArg Fin.val h
        have hwlt := (cS w).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at he
        omega
    exact this (by simpa [color, hvS, hwS] using heq)
  · have hvT : v ∈ T := hv.resolve_left hvS
    have hwT : w ∈ T := hw.resolve_left hwS
    apply hcT hvT hwT hadj
    have := congrArg Fin.val heq
    exact Fin.eq_of_val_eq (by simpa [color, hvS, hwS] using this)

lemma colorableOn_union_of_le [DecidableEq V] {G : SimpleGraph V} {W S T : Finset V} {a b : ℕ}
    (hW : W ⊆ S ∪ T) (hS : ColorableOn G S a) (hT : ColorableOn G T b) :
    ColorableOn G W (a + b) :=
  colorableOn_mono hW (colorableOn_union hS hT)

lemma colorableOn_of_colorable {G : SimpleGraph V} (S : Finset V) {c : ℕ}
    (h : G.Colorable c) : ColorableOn G S c := by
  obtain ⟨color, hcolor⟩ := h
  exact ⟨color, fun _ _ _ _ hadj ↦ hcolor hadj⟩

/-- The color class with color `i`. -/
def colorClass (H : Finset V) {c : ℕ} (color : V → Fin c) (i : Fin c) : Finset V :=
  H.filter fun v ↦ color v = i

lemma colorClass_subset (H : Finset V) {c : ℕ} (color : V → Fin c) (i : Fin c) :
    colorClass H color i ⊆ H :=
  Finset.filter_subset _ _

lemma colorClass_independent {G : SimpleGraph V} {H : Finset V} {c : ℕ}
    {color : V → Fin c}
    (hcolor : ∀ ⦃v⦄, v ∈ H → ∀ ⦃w⦄, w ∈ H → G.Adj v w → color v ≠ color w)
    (i : Fin c) : G.IsIndepSet (colorClass H color i : Set V) := by
  intro v hv w hw _hvw hadj
  simp only [colorClass, Finset.mem_coe, Finset.mem_filter] at hv hw
  exact hcolor hv.1 hw.1 hadj (hv.2.trans hw.2.symm)

/-- Delete one color class from a `c`-coloring and compress the remaining
colors to `Fin (c-1)`. -/
lemma colorableOn_sdiff_colorClass [DecidableEq V] {G : SimpleGraph V} {H : Finset V} {c : ℕ}
    (hc : 1 < c) {color : V → Fin c}
    (hcolor : ∀ ⦃v⦄, v ∈ H → ∀ ⦃w⦄, w ∈ H → G.Adj v w → color v ≠ color w)
    (i : Fin c) : ColorableOn G (H \ colorClass H color i) (c - 1) := by
  have hcard : Fintype.card {j : Fin c // j ≠ i} = c - 1 := by
    simp
  let e : {j : Fin c // j ≠ i} ≃ Fin (c - 1) :=
    (Fintype.equivFin {j : Fin c // j ≠ i}).trans
      (Equiv.cast (congrArg Fin hcard))
  let newColor : V → Fin (c - 1) := fun v ↦
    if hv : color v ≠ i then e ⟨color v, hv⟩ else ⟨0, by omega⟩
  refine ⟨newColor, ?_⟩
  intro v hv w hw hadj heq
  simp only [Finset.mem_sdiff, colorClass, Finset.mem_filter] at hv hw
  have hvi : color v ≠ i := fun h ↦ hv.2 ⟨hv.1, h⟩
  have hwi : color w ≠ i := fun h ↦ hw.2 ⟨hw.1, h⟩
  have hsub : (⟨color v, hvi⟩ : {j : Fin c // j ≠ i}) = ⟨color w, hwi⟩ :=
    e.injective (by simpa [newColor, hvi, hwi] using heq)
  exact hcolor hv.1 hw.1 hadj (congrArg Subtype.val hsub)

/-- Two sets with no cross-edge may reuse the same palette. -/
lemma colorableOn_union_of_noEdges [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {c : ℕ}
    (hS : ColorableOn G S c) (hT : ColorableOn G T c)
    (hsep : ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ T → ¬G.Adj v w) :
    ColorableOn G (S ∪ T) c := by
  obtain ⟨cS, hcS⟩ := hS
  obtain ⟨cT, hcT⟩ := hT
  let color : V → Fin c := fun v ↦ if v ∈ S then cS v else cT v
  refine ⟨color, ?_⟩
  intro v hv w hw hadj heq
  simp only [Finset.mem_union] at hv hw
  by_cases hvS : v ∈ S <;> by_cases hwS : w ∈ S
  · exact hcS hvS hwS hadj (by simpa [color, hvS, hwS] using heq)
  · exact hsep hvS (hw.resolve_left hwS) hadj
  · exact hsep hwS (hv.resolve_left hvS) hadj.symm
  · exact hcT (hv.resolve_left hvS) (hw.resolve_left hwS) hadj
      (by simpa [color, hvS, hwS] using heq)

/-- Ambient-radius witness, measured in the original graph.  The center need
not lie in the displayed vertex set; this is KST's "radius in `G`". -/
def RadiusAtMost (G : SimpleGraph V) (S : Finset V) (R : ℕ) : Prop :=
  ∃ z : V, ∀ v ∈ S, G.edist z v ≤ R

lemma radiusAtMost_mono {G : SimpleGraph V} {S T : Finset V} {R : ℕ}
    (hST : S ⊆ T) (h : RadiusAtMost G T R) : RadiusAtMost G S R := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun v hv ↦ hz v (hST hv)⟩

lemma radiusAtMost_mono_bound {G : SimpleGraph V} {S : Finset V} {R R' : ℕ}
    (hRR' : R ≤ R') (h : RadiusAtMost G S R) : RadiusAtMost G S R' := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun v hv ↦ (hz v hv).trans (by exact_mod_cast hRR')⟩

lemma radiusAtMost_singleton (G : SimpleGraph V) (v : V) :
    RadiusAtMost G {v} 0 := by
  exact ⟨v, by simp⟩

/-- Extended distance from a nonempty finite set. -/
def eDistTo (G : SimpleGraph V) (P : Finset V) (hP : P.Nonempty) (v : V) : ℕ∞ :=
  P.inf' hP fun p ↦ G.edist p v

lemma exists_edist_eq_eDistTo (G : SimpleGraph V) (P : Finset V)
    (hP : P.Nonempty) (v : V) :
    ∃ p ∈ P, G.edist p v = eDistTo G P hP v := by
  obtain ⟨p, hp, hEq⟩ := Finset.exists_mem_eq_inf' hP (fun p ↦ G.edist p v)
  exact ⟨p, hp, hEq.symm⟩

lemma eDistTo_le_edist (G : SimpleGraph V) (P : Finset V) (hP : P.Nonempty)
    {p v : V} (hp : p ∈ P) : eDistTo G P hP v ≤ G.edist p v :=
  Finset.inf'_le _ hp

lemma eDistTo_self (G : SimpleGraph V) (P : Finset V) (hP : P.Nonempty)
    {p : V} (hp : p ∈ P) : eDistTo G P hP p = 0 := by
  apply le_antisymm
  · simpa using eDistTo_le_edist G P hP (v := p) hp
  · exact bot_le

lemma eDistTo_adj_le_add_one (G : SimpleGraph V) (P : Finset V)
    (hP : P.Nonempty) {v w : V} (hvw : G.Adj v w) :
    eDistTo G P hP w ≤ eDistTo G P hP v + 1 := by
  obtain ⟨p, hp, hpv⟩ := exists_edist_eq_eDistTo G P hP v
  calc
    eDistTo G P hP w ≤ G.edist p w := eDistTo_le_edist G P hP hp
    _ ≤ G.edist p v + G.edist v w := SimpleGraph.edist_triangle
    _ = eDistTo G P hP v + 1 := by rw [hpv, G.edist_eq_one_iff_adj.mpr hvw]

lemma eDistTo_adj_le_add_one' (G : SimpleGraph V) (P : Finset V)
    (hP : P.Nonempty) {v w : V} (hvw : G.Adj v w) :
    eDistTo G P hP v ≤ eDistTo G P hP w + 1 :=
  eDistTo_adj_le_add_one G P hP hvw.symm

/-- The vertices of `H` at ambient distance exactly `j` from `P`. -/
def layer (G : SimpleGraph V) (H P : Finset V) (hP : P.Nonempty) (j : ℕ) : Finset V :=
  H.filter fun v ↦ eDistTo G P hP v = j

@[simp]
lemma mem_layer {G : SimpleGraph V} {H P : Finset V} {hP : P.Nonempty}
    {j : ℕ} {v : V} :
    v ∈ layer G H P hP j ↔ v ∈ H ∧ eDistTo G P hP v = j := by
  simp [layer]

lemma layer_subset (G : SimpleGraph V) (H P : Finset V) (hP : P.Nonempty) (j : ℕ) :
    layer G H P hP j ⊆ H :=
  Finset.filter_subset _ _

lemma disjoint_layers {G : SimpleGraph V} {H P : Finset V} (hP : P.Nonempty)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layer G H P hP i) (layer G H P hP j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  apply hij
  exact_mod_cast (mem_layer.mp hvi).2.symm.trans (mem_layer.mp hvj).2

/-- The KST local hypothesis in its finite-set form. -/
def LocallyColorable (G : SimpleGraph V) (R c : ℕ) : Prop :=
  ∀ S : Finset V, RadiusAtMost G S R → ColorableOn G S c

/-- A large set with small ambient radius. -/
def IsObstruction (G : SimpleGraph V) (Q : Finset V) (s R : ℕ) : Prop :=
  s ≤ Q.card ∧ RadiusAtMost G Q R

lemma exists_maximal_colorableOn (G : SimpleGraph V) (W : Finset V) {c : ℕ}
    (hc : 0 < c) :
    ∃ H : Finset V, H ⊆ W ∧ ColorableOn G H c ∧
      ∀ T : Finset V, T ⊆ W → ColorableOn G T c → T.card ≤ H.card := by
  let candidates : Finset (Finset V) :=
    W.powerset.filter fun H ↦ ColorableOn G H c
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.empty_mem_powerset, true_and]
    have : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp hc
    exact colorableOn_empty G c
  obtain ⟨H, hH, hmax⟩ := candidates.exists_max_image Finset.card hne
  refine ⟨H, ?_, ?_, ?_⟩
  · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
  · exact (Finset.mem_filter.mp hH).2
  · intro T hTW hT
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTW, hT⟩)

lemma card_sdiff_union_gt [DecidableEq V] {P H B : Finset V}
    (hBH : B ⊆ H) (hdisj : Disjoint P H) (hlt : B.card < P.card) :
    H.card < ((H \ B) ∪ P).card := by
  have hsep : Disjoint (H \ B) P :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj.symm
  rw [Finset.card_union_of_disjoint hsep, Finset.card_sdiff_of_subset hBH]
  have hBHcard := Finset.card_le_card hBH
  omega

/-- A set lying in a `j`-neighborhood of `P` inherits the radius of `P`, plus
`j`. -/
lemma radiusAtMost_of_eDistTo_le {G : SimpleGraph V} {P S : Finset V}
    (hP : P.Nonempty) {R j : ℕ} (hPR : RadiusAtMost G P R)
    (hS : ∀ v ∈ S, eDistTo G P hP v ≤ j) :
    RadiusAtMost G S (R + j) := by
  obtain ⟨z, hz⟩ := hPR
  refine ⟨z, ?_⟩
  intro v hv
  obtain ⟨p, hpP, hpv⟩ := exists_edist_eq_eDistTo G P hP v
  calc
    G.edist z v ≤ G.edist z p + G.edist p v := SimpleGraph.edist_triangle
    _ ≤ (R : ℕ∞) + j := add_le_add (hz p hpP) (by simpa [hpv] using hS v hv)
    _ = (R + j : ℕ) := by simp

lemma colorableOn_sdiff_subset_add [DecidableEq V] {G : SimpleGraph V} {W K : Finset V}
    {q r : ℕ} (_hK : K ⊆ W) (hWK : ColorableOn G (W \ K) q)
    (hKcol : ColorableOn G K r) : ColorableOn G W (q + r) := by
  apply colorableOn_union_of_le (S := W \ K) (T := K)
  · intro v hv
    by_cases hvK : v ∈ K
    · exact Finset.mem_union_right _ hvK
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvK⟩)
  · exact hWK
  · exact hKcol

/-- The maximality step in KST: every two consecutive nonzero distance
layers contain many vertices outside an arbitrary independent set. -/
lemma boundary_card_ge [DecidableEq V]
    {G : SimpleGraph V} {W H P I : Finset V} {a c d m j : ℕ}
    (_ha : 0 < a) (_hc : 1 < c) (hm : m + 1 ≤ d) (hj0 : 0 < j) (hj : j < 2 * a)
    (hHW : H ⊆ W) (hHcol : ColorableOn G H c)
    (hHmax : ∀ T : Finset V, T ⊆ W → ColorableOn G T c → T.card ≤ H.card)
    (hPW : P ⊆ W) (hPH : Disjoint P H) (hP : P.Nonempty)
    (hPrad : RadiusAtMost G P (2 * m * a))
    (hI : G.IsIndepSet (I : Set V))
    (hlocal : LocallyColorable G (2 * d * a) c) :
    P.card ≤ (((layer G H P hP j) ∪ (layer G H P hP (j + 1))) \ I).card := by
  let Lj := layer G H P hP j
  let Lj1 := layer G H P hP (j + 1)
  let B := (Lj ∪ Lj1) \ I
  by_contra hnot
  have hlt : B.card < P.card := Nat.lt_of_not_ge hnot
  have hBH : B ⊆ H := by
    intro v hv
    have hv' := (Finset.mem_sdiff.mp hv).1
    rcases Finset.mem_union.mp hv' with hvj | hvj1
    · exact layer_subset G H P hP j hvj
    · exact layer_subset G H P hP (j + 1) hvj1
  let H' := (H \ B) ∪ P
  have hH'W : H' ⊆ W := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hHW (Finset.mem_sdiff.mp hv).1
    · exact hPW hv
  have hcard : H.card < H'.card := by
    exact card_sdiff_union_gt hBH hPH hlt
  let H0 := H'.filter fun v ↦ eDistTo G P hP v ≤ j
  let H1 := H' \ H0
  have hP0 : P ⊆ H0 := by
    intro p hp
    simp only [H0, Finset.mem_filter]
    refine ⟨Finset.mem_union_right _ hp, ?_⟩
    rw [eDistTo_self G P hP hp]
    simp
  have hH0H' : H0 ⊆ H' := Finset.filter_subset _ _
  have hH1base : H1 ⊆ H \ B := by
    intro v hv
    have hvH' := (Finset.mem_sdiff.mp hv).1
    have hvH0 := (Finset.mem_sdiff.mp hv).2
    rcases Finset.mem_union.mp hvH' with hvHB | hvP
    · exact hvHB
    · exact (hvH0 (hP0 hvP)).elim
  have hH1H : H1 ⊆ H := fun _ hv ↦ (Finset.mem_sdiff.mp (hH1base hv)).1
  have hrad0 : RadiusAtMost G H0 (2 * d * a) := by
    have hnear : RadiusAtMost G H0 (2 * m * a + j) := by
      apply radiusAtMost_of_eDistTo_le hP hPrad
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    apply radiusAtMost_mono_bound (h := hnear)
    have hjle : j ≤ 2 * a := hj.le
    nlinarith
  have hH0col : ColorableOn G H0 c := hlocal H0 hrad0
  have hH1col : ColorableOn G H1 c := colorableOn_mono hH1H hHcol
  have hsep : ∀ ⦃v⦄, v ∈ H0 → ∀ ⦃w⦄, w ∈ H1 → ¬G.Adj v w := by
    intro v hv w hw hvw
    have hvdist : eDistTo G P hP v ≤ j := (Finset.mem_filter.mp hv).2
    have hwH' : w ∈ H' := (Finset.mem_sdiff.mp hw).1
    have hwNot0 : w ∉ H0 := (Finset.mem_sdiff.mp hw).2
    have hwNotLe : ¬eDistTo G P hP w ≤ j := by
      intro hwle
      exact hwNot0 (Finset.mem_filter.mpr ⟨hwH', hwle⟩)
    have hwlt : (j : ℕ∞) < eDistTo G P hP w := lt_of_not_ge hwNotLe
    have hwle : eDistTo G P hP w ≤ (j + 1 : ℕ) := by
      calc
        eDistTo G P hP w ≤ eDistTo G P hP v + 1 :=
          eDistTo_adj_le_add_one G P hP hvw
        _ ≤ (j : ℕ∞) + 1 := by simpa [add_comm] using add_le_add_right hvdist 1
        _ = (j + 1 : ℕ) := by simp
    have hwge : (j + 1 : ℕ∞) ≤ eDistTo G P hP w :=
      ENat.natCast_add_one_le_iff.mpr hwlt
    have hwEq : eDistTo G P hP w = (j + 1 : ℕ) := le_antisymm hwle hwge
    have hwLayer : w ∈ Lj1 := by
      exact mem_layer.mpr ⟨hH1H hw, hwEq⟩
    have hwNotB : w ∉ B := (Finset.mem_sdiff.mp (hH1base hw)).2
    have hwI : w ∈ I := by
      by_contra hwNI
      exact hwNotB <| Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ hwLayer, hwNI⟩
    have hback := eDistTo_adj_le_add_one G P hP hvw
    rw [hwEq] at hback
    have hvge : (j : ℕ∞) ≤ eDistTo G P hP v := by
      have : (j : ℕ∞) + 1 ≤ eDistTo G P hP v + 1 := by simpa using hback
      exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp this
    have hvEq : eDistTo G P hP v = (j : ℕ) := le_antisymm hvdist hvge
    have hvNotP : v ∉ P := by
      intro hvP
      have hvzero := eDistTo_self G P hP hvP
      rw [hvEq] at hvzero
      norm_num at hvzero
      have : j = 0 := by exact_mod_cast hvzero
      exact hj0.ne' this
    have hvH' : v ∈ H' := hH0H' hv
    have hvHB : v ∈ H \ B := by
      rcases Finset.mem_union.mp hvH' with h | h
      · exact h
      · exact (hvNotP h).elim
    have hvLayer : v ∈ Lj := mem_layer.mpr ⟨(Finset.mem_sdiff.mp hvHB).1, hvEq⟩
    have hvI : v ∈ I := by
      by_contra hvNI
      exact (Finset.mem_sdiff.mp hvHB).2 <| Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ hvLayer, hvNI⟩
    exact hI hvI hwI hvw.ne hvw
  have hH'col : ColorableOn G H' c := by
    have hcover : H' = H0 ∪ H1 := by
      exact (Finset.union_sdiff_of_subset hH0H').symm
    rw [hcover]
    exact colorableOn_union_of_noEdges hH0col hH1col hsep
  exact (not_lt_of_ge (hHmax H' hH'W hH'col)) hcard

/-- Union of the first `a` disjoint pairs of nonzero layers. -/
def obstructionBands [DecidableEq V] (G : SimpleGraph V) (H P I : Finset V)
    (hP : P.Nonempty) (a : ℕ) : Finset V :=
  (Finset.range a).biUnion fun t ↦
    ((layer G H P hP (2 * t + 1)) ∪ (layer G H P hP (2 * t + 2))) \ I

lemma obstructionBands_subset [DecidableEq V] {G : SimpleGraph V} {W H P I : Finset V}
    (hP : P.Nonempty) {a : ℕ} (hHW : H ⊆ W) :
    obstructionBands G H P I hP a ⊆ W \ I := by
  intro v hv
  simp only [obstructionBands, Finset.mem_biUnion] at hv
  obtain ⟨t, _ht, hv⟩ := hv
  have hvout := Finset.mem_sdiff.mp hv
  refine Finset.mem_sdiff.mpr ⟨?_, hvout.2⟩
  rcases Finset.mem_union.mp hvout.1 with hvL | hvL
  · exact hHW (layer_subset G H P hP (2 * t + 1) hvL)
  · exact hHW (layer_subset G H P hP (2 * t + 2) hvL)

lemma obstructionBands_eDistTo_le [DecidableEq V] {G : SimpleGraph V} {H P I : Finset V}
    (hP : P.Nonempty) {a : ℕ} {v : V}
    (hv : v ∈ obstructionBands G H P I hP a) :
    eDistTo G P hP v ≤ (2 * a : ℕ) := by
  simp only [obstructionBands, Finset.mem_biUnion] at hv
  obtain ⟨t, ht, hv⟩ := hv
  have htlt : t < a := Finset.mem_range.mp ht
  have hv' := (Finset.mem_sdiff.mp hv).1
  rcases Finset.mem_union.mp hv' with hvL | hvL
  · rw [(mem_layer.mp hvL).2]
    exact_mod_cast (by omega : 2 * t + 1 ≤ 2 * a)
  · rw [(mem_layer.mp hvL).2]
    exact_mod_cast (by omega : 2 * t + 2 ≤ 2 * a)

lemma obstructionBands_pairwiseDisjoint [DecidableEq V] {G : SimpleGraph V} {H P I : Finset V}
    (hP : P.Nonempty) {a : ℕ} :
    ((Finset.range a : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t ↦ ((layer G H P hP (2 * t + 1)) ∪
        (layer G H P hP (2 * t + 2))) \ I) := by
  intro s _hs t _ht hst
  change Disjoint
    (((layer G H P hP (2 * s + 1)) ∪ (layer G H P hP (2 * s + 2))) \ I)
    (((layer G H P hP (2 * t + 1)) ∪ (layer G H P hP (2 * t + 2))) \ I)
  rw [Finset.disjoint_left]
  intro v hvs hvt
  have hvs' := (Finset.mem_sdiff.mp hvs).1
  have hvt' := (Finset.mem_sdiff.mp hvt).1
  rcases Finset.mem_union.mp hvs' with hvs1 | hvs2 <;>
    rcases Finset.mem_union.mp hvt' with hvt1 | hvt2
  · have hEq : 2 * s + 1 = 2 * t + 1 := by
      exact_mod_cast (mem_layer.mp hvs1).2.symm.trans (mem_layer.mp hvt1).2
    exact hst (by omega)
  · have hEq : 2 * s + 1 = 2 * t + 2 := by
      exact_mod_cast (mem_layer.mp hvs1).2.symm.trans (mem_layer.mp hvt2).2
    omega
  · have hEq : 2 * s + 2 = 2 * t + 1 := by
      exact_mod_cast (mem_layer.mp hvs2).2.symm.trans (mem_layer.mp hvt1).2
    omega
  · have hEq : 2 * s + 2 = 2 * t + 2 := by
      exact_mod_cast (mem_layer.mp hvs2).2.symm.trans (mem_layer.mp hvt2).2
    exact hst (by omega)

lemma card_obstructionBands_ge [DecidableEq V]
    {G : SimpleGraph V} {W H P I : Finset V} {a c d m : ℕ}
    (ha : 0 < a) (hc : 1 < c) (hm : m + 1 ≤ d)
    (hHW : H ⊆ W) (hHcol : ColorableOn G H c)
    (hHmax : ∀ T : Finset V, T ⊆ W → ColorableOn G T c → T.card ≤ H.card)
    (hPW : P ⊆ W) (hPH : Disjoint P H) (hP : P.Nonempty)
    (hPrad : RadiusAtMost G P (2 * m * a))
    (hI : G.IsIndepSet (I : Set V))
    (hlocal : LocallyColorable G (2 * d * a) c) :
    a * P.card ≤ (obstructionBands G H P I hP a).card := by
  let band : ℕ → Finset V := fun t ↦
    ((layer G H P hP (2 * t + 1)) ∪ (layer G H P hP (2 * t + 2))) \ I
  have hpair : ((Finset.range a : Finset ℕ) : Set ℕ).PairwiseDisjoint band :=
    obstructionBands_pairwiseDisjoint hP
  rw [obstructionBands, Finset.card_biUnion hpair]
  calc
    a * P.card = ∑ _t ∈ Finset.range a, P.card := by simp
    _ ≤ ∑ t ∈ Finset.range a, (band t).card := by
      apply Finset.sum_le_sum
      intro t ht
      exact boundary_card_ge (j := 2 * t + 1) ha hc hm (by omega)
        (by have := Finset.mem_range.mp ht; omega) hHW hHcol hHmax hPW hPH
        hP hPrad hI hlocal
    _ = ∑ t ∈ Finset.range a,
        ((((layer G H P hP (2 * t + 1)) ∪
          (layer G H P hP (2 * t + 2))) \ I).card) := rfl

/-- KST's obstruction induction (Lemma 2 in the 1984 paper). -/
theorem obstruction_induction [DecidableEq V]
    {G : SimpleGraph V} {a c d l : ℕ}
    (ha : 0 < a) (hc : 1 < c) (hl : l ≤ d)
    (hlocal : LocallyColorable G (2 * d * a) c)
    (W I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hnot : ¬ColorableOn G W (l * (c - 1) + 1)) :
    ∃ Q : Finset V, Q ⊆ W \ I ∧ IsObstruction G Q (a ^ l) (2 * l * a) := by
  induction l generalizing W I with
  | zero =>
      have hnot1 : ¬ColorableOn G W 1 := by simpa using hnot
      obtain ⟨v, hvW, w, hwW, hvw⟩ := exists_adj_of_not_colorableOn_one hnot1
      have hout : v ∉ I ∨ w ∉ I := by
        by_contra h
        push Not at h
        exact hI h.1 h.2 hvw.ne hvw
      rcases hout with hvI | hwI
      · refine ⟨{v}, ?_, ?_⟩
        · simpa using And.intro hvW hvI
        · constructor
          · simp
          · simpa using radiusAtMost_singleton G v
      · refine ⟨{w}, ?_, ?_⟩
        · simpa using And.intro hwW hwI
        · constructor
          · simp
          · simpa using radiusAtMost_singleton G w
  | succ m ih =>
      have hm : m + 1 ≤ d := by simpa using hl
      obtain ⟨H, hHW, hHcol, hHmax⟩ :=
        exists_maximal_colorableOn (c := c) G W (by omega)
      have hHcol_saved := hHcol
      obtain ⟨color, hcolor⟩ := hHcol
      let i : Fin c := ⟨0, by omega⟩
      let J : Finset V := colorClass H color i
      let K : Finset V := H \ J
      let W' : Finset V := W \ K
      have hJind : G.IsIndepSet (J : Set V) :=
        colorClass_independent hcolor i
      have hKcol : ColorableOn G K (c - 1) := by
        exact colorableOn_sdiff_colorClass hc hcolor i
      have hKW : K ⊆ W := fun _ hv ↦ hHW (Finset.mem_sdiff.mp hv).1
      have hW'not : ¬ColorableOn G W' (m * (c - 1) + 1) := by
        intro hW'col
        have hWcol := colorableOn_sdiff_subset_add hKW hW'col hKcol
        apply hnot
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hWcol
      obtain ⟨P, hPsub, hPcard, hPrad⟩ :=
        ih (hl := by omega) (W := W') (I := J) hJind hW'not
      have hP : P.Nonempty := by
        exact Finset.card_pos.mp ((pow_pos ha m).trans_le hPcard)
      have hPW : P ⊆ W := by
        intro p hp
        have hpW' : p ∈ W' := (Finset.mem_sdiff.mp (hPsub hp)).1
        exact (Finset.mem_sdiff.mp hpW').1
      have hPH : Disjoint P H := by
        rw [Finset.disjoint_left]
        intro p hpP hpH
        have hpSub := hPsub hpP
        have hpW' := (Finset.mem_sdiff.mp hpSub).1
        have hpNotJ := (Finset.mem_sdiff.mp hpSub).2
        have hpNotK := (Finset.mem_sdiff.mp hpW').2
        by_cases hpi : color p = i
        · exact hpNotJ (by simp [J, colorClass, hpH, hpi])
        · exact hpNotK (by simp [K, J, colorClass, hpH, hpi])
      let Q := obstructionBands G H P I hP a
      refine ⟨Q, obstructionBands_subset hP hHW, ?_, ?_⟩
      · have hbands := card_obstructionBands_ge ha hc hm hHW
          hHcol_saved hHmax hPW hPH hP hPrad hI hlocal
        calc
          a ^ (m + 1) = a * a ^ m := by rw [pow_succ']
          _ ≤ a * P.card := Nat.mul_le_mul_left a hPcard
          _ ≤ Q.card := hbands
      · have hnear : RadiusAtMost G Q (2 * m * a + 2 * a) := by
          apply radiusAtMost_of_eDistTo_le hP hPrad
          intro v hv
          exact obstructionBands_eDistTo_le hP hv
        convert hnear using 1
        ring

/-- Integer form of the Kierstead--Szemerédi--Trotter local-coloring theorem. -/
theorem colorable_of_locallyColorable
    {G : SimpleGraph V} [Fintype V] [Nonempty V] {a c d : ℕ}
    (ha : 0 < a) (hc : 1 < c) (hcard : Fintype.card V ≤ a ^ d)
    (hlocal : LocallyColorable G (2 * d * a) c) :
    G.Colorable (d * (c - 1) + 1) := by
  classical
  rw [← colorableOn_univ_iff]
  by_contra hnot
  let v : V := Classical.choice inferInstance
  have hind : G.IsIndepSet ((↑({v} : Finset V)) : Set V) := by simp
  obtain ⟨Q, hQsub, hQcard, _hQrad⟩ :=
    obstruction_induction ha hc (le_refl d) hlocal Finset.univ {v} hind hnot
  have hupper : Q.card ≤ Fintype.card V - 1 := by
    calc
      Q.card ≤ (Finset.univ \ {v}).card := Finset.card_le_card hQsub
      _ = Fintype.card V - 1 := by
        rw [Finset.card_sdiff_of_subset (by simp)]
        simp
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end

end KST

end

/-! ### Upstream module `ErdosProblems/Erdos921/Cycles.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat _root_.Sym2

section

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type u}

/-- The bounded odd-cycle predicate used in Problem 921. -/
def HasOddCycleAtMost (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧ w.length ≤ L

/-- A simple cycle cannot use more vertices than the ambient finite graph. -/
lemma cycle_length_le_card [Fintype V] {G : SimpleGraph V} {v : V} {w : G.Walk v v}
    (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h := hw.support_nodup.length_le_card
  simpa [Walk.length_support] using h

lemma length_takeUntil_lt_of_mem_dropUntil [DecidableEq V] {G : SimpleGraph V} {a b w x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hw : w ∈ p.support)
    (hx : x ∈ (p.dropUntil w hw).support) (xw : x ≠ w) :
    (p.takeUntil w hw).length <
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length := by
  let pw := p.takeUntil w hw
  let pr := p.dropUntil w hw
  obtain ⟨n, hxn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  change n ≤ pr.length at hnle
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    subst n
    exact xw (by simpa [pr] using hxn.symm)
  have hlen : pw.length + pr.length = p.length := by
    simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  have hposle : pw.length + n ≤ p.length := by omega
  have hget : p.getVert (pw.length + n) = x := by
    conv_lhs => rw [← p.take_spec hw]
    rw [Walk.getVert_append]
    simpa [pw, pr, hnpos.ne'] using hxn
  have hend : p.getVert
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length = x :=
    p.getVert_length_takeUntil _
  have heq : pw.length + n =
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length :=
    hp.getVert_injOn hposle (p.length_takeUntil_le_length _) (hget.trans hend.symm)
  change pw.length < (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length
  omega

lemma length_takeUntil_eq_dist_of_geodesic [DecidableEq V] {G : SimpleGraph V} {root u x : V}
    (p : G.Walk root u) (hp : p.length = G.dist root u) (hx : x ∈ p.support) :
    (p.takeUntil x hx).length = G.dist root x :=
  length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)

/-- The two-geodesic lemma from the proof of Erdős 594 only needs the two
endpoints to be reachable from the root, rather than global connectedness. -/
lemma exists_even_detour_of_reachable {G : SimpleGraph V}
    {root u v : V} {i : ℕ} (hru : G.Reachable root u) (hrv : G.Reachable root v)
    (hu : G.dist root u = i) (hv : G.dist root v = i) (huv : u ≠ v) :
    ∃ m < i, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = 2 * (m + 1) ∧
        ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hru.exists_path_of_dist
  obtain ⟨r, hr_path, hr_len⟩ := hrv.exists_path_of_dist
  let common : Finset V := p.support.toFinset ∩ r.support.toFinset
  have hcommon : common.Nonempty := by
    refine ⟨root, ?_⟩
    simp [common, p.start_mem_support, r.start_mem_support]
  obtain ⟨w, hw_common, hw_max⟩ :=
    common.exists_max_image (G.dist root) hcommon
  have hwp : w ∈ p.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).1
  have hwr : w ∈ r.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).2
  have hp_take : (p.takeUntil w hwp).length = G.dist root w :=
    length_takeUntil_eq_dist_of_geodesic p hp_len hwp
  have hr_take : (r.takeUntil w hwr).length = G.dist root w :=
    length_takeUntil_eq_dist_of_geodesic r hr_len hwr
  have hdist_le : G.dist root w ≤ i := by
    have := p.length_takeUntil_le_length hwp
    omega
  have hdist_lt : G.dist root w < i := by
    refine lt_of_le_of_ne hdist_le ?_
    intro heq
    have hwu : w = u := by
      rw [← p.getVert_length_takeUntil hwp, hp_take, heq, ← hu, ← hp_len,
        p.getVert_length]
    have hwv : w = v := by
      rw [← r.getVert_length_takeUntil hwr, hr_take, heq, ← hv, ← hr_len,
        r.getVert_length]
    exact huv (hwu.symm.trans hwv)
  let pu : G.Walk u w := (p.dropUntil w hwp).reverse
  let rv : G.Walk w v := r.dropUntil w hwr
  have hpu_path : pu.IsPath := (hp_path.dropUntil hwp).reverse
  have hrv_path : rv.IsPath := hr_path.dropUntil hwr
  have hdisj : pu.support.Disjoint rv.support.tail := by
    intro x hxpu hxrv
    have hxpd : x ∈ (p.dropUntil w hwp).support := by
      simpa [pu, Walk.support_reverse] using hxpu
    have hxrd : x ∈ (r.dropUntil w hwr).support := List.mem_of_mem_tail hxrv
    have hwnot : w ∉ rv.support.tail := by
      have hn := hrv_path.support_nodup
      rw [← rv.cons_tail_support] at hn
      exact hn.notMem
    have hxw : x ≠ w := fun h ↦ by subst x; exact hwnot hxrv
    have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
    have hxr : x ∈ r.support := r.support_dropUntil_subset_support hwr hxrd
    have hxcommon : x ∈ common := by simpa [common] using And.intro hxp hxr
    have hle := hw_max x hxcommon
    have hlt := length_takeUntil_lt_of_mem_dropUntil p hp_path hwp hxpd hxw
    have hxp_take := length_takeUntil_eq_dist_of_geodesic p hp_len hxp
    omega
  let q : G.Walk u v := pu.append rv
  have hq_path : q.IsPath := by
    change (pu.append rv).IsPath
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨hpu_path.support_nodup, hrv_path.support_nodup.tail, hdisj⟩
  have hp_drop : (p.dropUntil w hwp).length = i - G.dist root w := by
    have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hwp)
    omega
  have hr_drop : (r.dropUntil w hwr).length = i - G.dist root w := by
    have hsplit : (r.takeUntil w hwr).length + (r.dropUntil w hwr).length = r.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (r.take_spec hwr)
    omega
  let m := i - G.dist root w - 1
  have hm : m < i := by omega
  refine ⟨m, hm, q, hq_path, ?_, ?_⟩
  · simp only [q, Walk.length_append, pu, rv, Walk.length_reverse]
    omega
  · intro x hxq hxu hxv
    change x ∈ (pu.append rv).support at hxq
    rw [Walk.mem_support_append_iff] at hxq
    rcases hxq with hxpu | hxrv
    · have hxpd : x ∈ (p.dropUntil w hwp).support := by
        simpa [pu, Walk.support_reverse] using hxpu
      have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
      have htake := length_takeUntil_eq_dist_of_geodesic p hp_len hxp
      have hlt := p.length_takeUntil_lt_length hxp hxu
      omega
    · have hxr : x ∈ r.support :=
        r.support_dropUntil_subset_support hwr hxrv
      have htake := length_takeUntil_eq_dist_of_geodesic r hr_len hxr
      have hlt := r.length_takeUntil_lt_length hxr hxv
      omega

lemma reachable_of_edist_le_nat {G : SimpleGraph V} {z v : V} {R : ℕ}
    (h : G.edist z v ≤ R) : G.Reachable z v := by
  rw [← G.edist_ne_top_iff_reachable]
  intro he
  rw [he] at h
  simp at h

lemma dist_le_of_edist_le_nat {G : SimpleGraph V} {z v : V} {R : ℕ}
    (h : G.edist z v ≤ R) : G.dist z v ≤ R := by
  have hr := reachable_of_edist_le_nat h
  have hc : (G.dist z v : ℕ∞) ≤ R := by
    rw [hr.coe_dist_eq_edist]
    exact h
  exact_mod_cast hc

lemma dist_eq_of_adj_of_mod_two_eq {G : SimpleGraph V} {z u v : V}
    (hu : G.Reachable z u) (hv : G.Reachable z v) (huv : G.Adj u v)
    (hmod : G.dist z u % 2 = G.dist z v % 2) :
    G.dist z u = G.dist z v := by
  rcases huv.diff_dist_adj (u := z) with h | h | h
  · exact h.symm
  · omega
  · have hposu : 0 < G.dist z u := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hzu : z = u := hu.dist_eq_zero_iff.mp hzero
      have hzv0 : G.dist z v = 0 := by omega
      have hzv : z = v := hv.dist_eq_zero_iff.mp hzv0
      exact huv.ne (hzu.symm.trans hzv)
    omega

/-- A radius-`R` vertex set is bipartite when the ambient graph has no odd
cycle of length at most `2R+1`. -/
theorem colorableOn_two_of_no_short_odd_cycle {G : SimpleGraph V}
    {S : Finset V} {R : ℕ} (hrad : KST.RadiusAtMost G S R)
    (hodd : ¬ HasOddCycleAtMost G (2 * R + 1)) :
    KST.ColorableOn G S 2 := by
  classical
  obtain ⟨z, hz⟩ := hrad
  let color : V → Fin 2 := fun v ↦ ⟨G.dist z v % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨color, ?_⟩
  intro u hu v hv huv heq
  have hzu : G.Reachable z u := reachable_of_edist_le_nat (hz u hu)
  have hzv : G.Reachable z v := reachable_of_edist_le_nat (hz v hv)
  have hmod : G.dist z u % 2 = G.dist z v % 2 := by
    exact congrArg Fin.val heq
  have hdist : G.dist z u = G.dist z v :=
    dist_eq_of_adj_of_mod_two_eq hzu hzv huv hmod
  obtain ⟨m, hm, q, hq, hqLen, _⟩ :=
    exists_even_detour_of_reachable hzu hzv hdist rfl huv.ne
  have hedge : s(u, v) ∉ q.edges := by
    intro hedge
    have hone := hq.length_eq_one_of_mem_edges hedge
    omega
  let p : G.Path u v := ⟨q, hq⟩
  let cyc : G.Walk v v := Walk.cons huv.symm p
  have hcyc : cyc.IsCycle := by
    exact Path.cons_isCycle (p := p) (h := huv.symm) (by
      simpa [Sym2.eq_swap] using hedge)
  apply hodd
  refine ⟨v, cyc, hcyc, ?_, ?_⟩
  · refine ⟨m + 1, ?_⟩
    simp [cyc, p, hqLen]
  · have hdu : G.dist z u ≤ R := dist_le_of_edist_le_nat (hz u hu)
    simp only [cyc, p, Walk.length_cons]
    omega

/-- KST's upper bound in the exact odd-cycle language. -/
theorem colorable_of_no_short_odd_cycle [Fintype V] {G : SimpleGraph V} [Nonempty V]
    {a d : ℕ} (ha : 0 < a) (hcard : Fintype.card V ≤ a ^ d)
    (hodd : ¬ HasOddCycleAtMost G (4 * d * a + 1)) :
    G.Colorable (d + 1) := by
  have hlocal : KST.LocallyColorable G (2 * d * a) 2 := by
    intro S hrad
    apply colorableOn_two_of_no_short_odd_cycle hrad
    intro h
    apply hodd
    obtain ⟨v, w, hw, hwo, hwlen⟩ := h
    refine ⟨v, w, hw, hwo, ?_⟩
    convert hwlen using 1
    ring
  simpa using
    (KST.colorable_of_locallyColorable (a := a) (c := 2) (d := d) ha (by omega) hcard hlocal)

/-- Every finite graph of chromatic number at least four has an odd cycle whose
length is at most its number of vertices. -/
theorem hasOddCycleAtMost_card_of_four_le_chromaticNumber [Fintype V] {G : SimpleGraph V}
    (hχ : (4 : ℕ∞) ≤ G.chromaticNumber) :
    HasOddCycleAtMost G (Fintype.card V) := by
  have hχcard := hχ.trans G.chromaticNumber_le_card
  have hcard4 : 4 ≤ Fintype.card V := by
    exact_mod_cast hχcard
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hex : HasOddCycleAtMost G (4 * 1 * Fintype.card V + 1) := by
    by_contra hno
    have hcol : G.Colorable 2 := by
      simpa using colorable_of_no_short_odd_cycle (G := G)
        (a := Fintype.card V) (d := 1) (by omega) (by simp) hno
    have hbad : (4 : ℕ∞) ≤ (2 : ℕ∞) := hχ.trans hcol.chromaticNumber_le
    norm_num at hbad
  obtain ⟨v, w, hwc, hwo, _⟩ := hex
  exact ⟨v, w, hwc, hwo, cycle_length_le_card hwc⟩

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921/Definitions.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.SimpleGraph

section

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The exact witnesses occurring in the definition of Problem 921. -/
def Admissible (k n m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    G.chromaticNumber = (k : ℕ∞) ∧ ¬ HasOddCycleAtMost G m

/-- Erdős's extremal function. The cutoff at `n` is valid because a
non-bipartite finite graph has an odd cycle no longer than its vertex set. -/
def f (k n : ℕ) : ℕ :=
  Nat.findGreatest (Admissible k n) n

lemma f_le (k n : ℕ) : f k n ≤ n :=
  Nat.findGreatest_le n

lemma le_f_of_admissible {k n m : ℕ} (hmn : m ≤ n)
    (h : Admissible k n m) : m ≤ f k n :=
  Nat.le_findGreatest hmn h

/-- For `k ≥ 4`, every admissible threshold is at most the number of
vertices. Thus the cutoff in `f` does not change Erdős's extremal function. -/
lemma admissible_le_vertices {k n m : ℕ} (hk : 4 ≤ k)
    (h : Admissible k n m) : m ≤ n := by
  obtain ⟨G, hχ, hodd⟩ := h
  have hfour : (4 : ℕ∞) ≤ G.chromaticNumber := by
    rw [hχ]
    exact_mod_cast hk
  obtain ⟨v, w, hwc, hwo, hwlen⟩ :=
    hasOddCycleAtMost_card_of_four_le_chromaticNumber hfour
  have hwlen' : w.length ≤ n := by simpa using hwlen
  by_contra hmn
  apply hodd
  exact ⟨v, w, hwc, hwo, hwlen'.trans (by omega)⟩

/-- The defining maximum dominates every genuine witness, without an extra
cutoff hypothesis, in the range of Problem 921. -/
lemma admissible_le_f {k n m : ℕ} (hk : 4 ≤ k)
    (h : Admissible k n m) : m ≤ f k n :=
  le_f_of_admissible (admissible_le_vertices hk h) h

lemma admissible_f {k n : ℕ} (h : Admissible k n 0) :
    Admissible k n (f k n) :=
  Nat.findGreatest_spec (Nat.zero_le n) h

lemma admissible_antitone {k n a b : ℕ} (hab : a ≤ b)
    (h : Admissible k n b) : Admissible k n a := by
  obtain ⟨G, hχ, hodd⟩ := h
  refine ⟨G, hχ, ?_⟩
  intro ha
  exact hodd <| by
    obtain ⟨v, w, hwc, hwo, hwa⟩ := ha
    exact ⟨v, w, hwc, hwo, hwa.trans hab⟩

/-- If the feasible set is nonempty, `f` is a feasible threshold and is
greater than every feasible threshold: it is the exact maximum in Problem 921. -/
theorem f_isGreatest_of_admissible {k n m : ℕ} (hk : 4 ≤ k)
    (h : Admissible k n m) :
    Admissible k n (f k n) ∧ ∀ t, Admissible k n t → t ≤ f k n := by
  refine ⟨admissible_f (admissible_antitone (Nat.zero_le m) h), ?_⟩
  intro t ht
  exact admissible_le_f hk ht

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921/Tucker.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite octahedral Tucker lemma

This file formalizes the signed-sequence, finite handshaking proof of
Freund--Todd in the specialization recorded by Matoušek.  No topological
principle is assumed.
-/

open _root_.Function _root_.Set

namespace Tucker

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A sign vector is represented by its positive and negative supports. -/
@[ext] structure SignVector (N : ℕ) where
  pos : Finset (Fin N)
  neg : Finset (Fin N)
  deriving DecidableEq

instance (N : ℕ) : Fintype (SignVector N) :=
  Fintype.ofInjective (fun X ↦ (X.pos, X.neg)) (by intro X Y h; cases X; cases Y; simp_all)

def SignVector.zero (N : ℕ) : SignVector N := ⟨∅, ∅⟩

def SignVector.negate {N : ℕ} (X : SignVector N) : SignVector N :=
  ⟨X.neg, X.pos⟩

@[simp] lemma SignVector.negate_pos {N : ℕ} (X : SignVector N) : X.negate.pos = X.neg := rfl
@[simp] lemma SignVector.negate_neg {N : ℕ} (X : SignVector N) : X.negate.neg = X.pos := rfl
@[simp] lemma SignVector.negate_negate {N : ℕ} (X : SignVector N) : X.negate.negate = X := by
  cases X
  rfl

@[simp] lemma SignVector.negate_eq_zero_iff {N : ℕ} (X : SignVector N) :
    X.negate = .zero N ↔ X = .zero N := by
  rcases X with ⟨p, n⟩
  simp only [SignVector.negate, SignVector.zero, SignVector.mk.injEq]
  aesop

def SignVector.LE {N : ℕ} (X Y : SignVector N) : Prop :=
  X.pos ⊆ Y.pos ∧ X.neg ⊆ Y.neg

instance {N : ℕ} : LE (SignVector N) := ⟨SignVector.LE⟩

@[simp] lemma SignVector.le_def {N : ℕ} {X Y : SignVector N} :
    X ≤ Y ↔ X.pos ⊆ Y.pos ∧ X.neg ⊆ Y.neg := Iff.rfl

/-- The positive and negative supports of a genuine sign vector are disjoint.
The ambient structure keeps the two finite sets separate so that prefix states
remain computationally simple; all Tucker hypotheses are restricted to this
mathematically intended subdomain. -/
def SignVector.Consistent {N : ℕ} (X : SignVector N) : Prop :=
  Disjoint X.pos X.neg

@[simp] lemma SignVector.zero_consistent (N : ℕ) :
    (SignVector.zero N).Consistent := by
  simp [SignVector.Consistent, SignVector.zero]

lemma SignVector.consistent_negate {N : ℕ} {X : SignVector N}
    (hX : X.Consistent) : X.negate.Consistent := by
  simpa [SignVector.Consistent, SignVector.negate] using hX.symm

/-- A signed coordinate.  `true` denotes the positive support. -/
abbrev Atom (N : ℕ) := Fin N × Bool

def Atom.negate {N : ℕ} (a : Atom N) : Atom N := (a.1, !a.2)

@[simp] lemma Atom.negate_fst {N : ℕ} (a : Atom N) : a.negate.1 = a.1 := rfl
@[simp] lemma Atom.negate_snd {N : ℕ} (a : Atom N) : a.negate.2 = !a.2 := rfl
@[simp] lemma Atom.negate_negate {N : ℕ} (a : Atom N) : a.negate.negate = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

lemma Atom.eq_or_eq_negate_of_fst_eq {N : ℕ} {a b : Atom N} (h : a.1 = b.1) :
    a = b ∨ a = b.negate := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  simp only at h
  subst j
  cases a <;> cases b <;> simp [Atom.negate]

lemma Atom.negate_ne_self {N : ℕ} (a : Atom N) : a.negate ≠ a := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [Atom.negate]

/-- The sign vector encoded by a signed list. -/
def stateOfList {N : ℕ} (l : List (Atom N)) : SignVector N where
  pos := (l.filter fun a ↦ a.2).toFinset.image Prod.fst
  neg := (l.filter fun a ↦ !a.2).toFinset.image Prod.fst

lemma stateOfList_consistent {N : ℕ} {l : List (Atom N)}
    (hl : (l.map Prod.fst).Nodup) : (stateOfList l).Consistent := by
  rw [SignVector.Consistent, Finset.disjoint_left]
  intro x hxpos hxneg
  simp only [stateOfList, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    at hxpos hxneg
  obtain ⟨a, ⟨ha, hapos⟩, hax⟩ := hxpos
  obtain ⟨b, ⟨hb, hbneg⟩, hbx⟩ := hxneg
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  have hij : i = j := by
    let i' : Fin (l.map Prod.fst).length := ⟨i, by simp⟩
    let j' : Fin (l.map Prod.fst).length := ⟨j, by simp⟩
    have hcoord : (l.get i).1 = (l.get j).1 := by
      rw [hi, hj]
      exact hax.trans hbx.symm
    have hij' : i' = j' := hl.get_inj_iff.mp (by
      simpa [i', j'] using hcoord)
    apply Fin.ext
    simpa [i', j'] using congrArg Fin.val hij'
  subst j
  have hab : a = b := hi.symm.trans hj
  subst b
  cases a.2 <;> simp_all

@[simp] lemma stateOfList_nil {N : ℕ} : stateOfList ([] : List (Atom N)) = .zero N := by
  rfl

lemma stateOfList_perm {N : ℕ} {l r : List (Atom N)} (h : l.Perm r) :
    stateOfList l = stateOfList r := by
  ext
  · simp only [stateOfList, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor <;> rintro ⟨a, ha, rfl⟩
    · exact ⟨a, ⟨(h.mem_iff.mp ha.1), ha.2⟩, rfl⟩
    · exact ⟨a, ⟨(h.mem_iff.mpr ha.1), ha.2⟩, rfl⟩
  · simp only [stateOfList, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor <;> rintro ⟨a, ha, rfl⟩
    · exact ⟨a, ⟨(h.mem_iff.mp ha.1), ha.2⟩, rfl⟩
    · exact ⟨a, ⟨(h.mem_iff.mpr ha.1), ha.2⟩, rfl⟩

def negateList {N : ℕ} (l : List (Atom N)) : List (Atom N) := l.map Atom.negate

@[simp] lemma negateList_nil {N : ℕ} : negateList ([] : List (Atom N)) = [] := rfl

@[simp] lemma negateList_negateList {N : ℕ} (l : List (Atom N)) :
    negateList (negateList l) = l := by
  change (l.map Atom.negate).map Atom.negate = l
  rw [List.map_map]
  have hfun : Atom.negate ∘ Atom.negate = (id : Atom N → Atom N) := by
    funext a
    exact Atom.negate_negate a
  rw [hfun, List.map_id]

lemma stateOfList_negateList {N : ℕ} (l : List (Atom N)) :
    stateOfList (negateList l) = (stateOfList l).negate := by
  ext
  · simp only [stateOfList, negateList, SignVector.negate_pos,
      Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨a, ⟨⟨b, hb, rfl⟩, ha⟩, rfl⟩
      refine ⟨b, ⟨hb, ?_⟩, rfl⟩
      obtain ⟨i, sb⟩ := b
      cases sb <;> simp_all [Atom.negate]
    · rintro ⟨b, ⟨hb, hsign⟩, rfl⟩
      refine ⟨Atom.negate b, ⟨⟨b, hb, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨i, sb⟩ := b
      cases sb <;> simp_all [Atom.negate]
  · simp only [stateOfList, negateList, SignVector.negate_neg,
      Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨a, ⟨⟨b, hb, rfl⟩, ha⟩, rfl⟩
      refine ⟨b, ⟨hb, ?_⟩, rfl⟩
      obtain ⟨i, sb⟩ := b
      cases sb <;> simp_all [Atom.negate]
    · rintro ⟨b, ⟨hb, hsign⟩, rfl⟩
      refine ⟨Atom.negate b, ⟨⟨b, hb, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨i, sb⟩ := b
      cases sb <;> simp_all [Atom.negate]

/-- Signed sequences never reuse an absolute coordinate. -/
def SignedSequence (N : ℕ) :=
  {l : List (Atom N) // (l.map Prod.fst).Nodup}

instance (N : ℕ) : DecidableEq (SignedSequence N) := Classical.decEq _

instance (N : ℕ) : Fintype (SignedSequence N) := by
  let e : SignedSequence N → {l : List (Atom N) // l.Nodup} := fun l ↦
    ⟨l.1, l.2.of_map Prod.fst⟩
  exact Fintype.ofInjective e (by
    intro l r h
    apply Subtype.ext
    exact congrArg (fun x : {l : List (Atom N) // l.Nodup} ↦ x.1) h)

def SignedSequence.nil (N : ℕ) : SignedSequence N := ⟨[], by simp⟩

@[simp] lemma SignedSequence.coe_nil {N : ℕ} : (SignedSequence.nil N).1 = [] := rfl

def SignedSequence.negate {N : ℕ} (s : SignedSequence N) : SignedSequence N :=
  ⟨negateList s.1, by
    have hf : Prod.fst ∘ Atom.negate = (Prod.fst : Atom N → Fin N) := by
      funext a
      rfl
    rw [negateList, List.map_map]
    simpa only [hf] using s.2⟩

@[simp] lemma SignedSequence.coe_negate {N : ℕ} (s : SignedSequence N) :
    s.negate.1 = negateList s.1 := rfl

@[simp] lemma SignedSequence.negate_negate {N : ℕ} (s : SignedSequence N) :
    s.negate.negate = s := by
  apply Subtype.ext
  exact negateList_negateList s.1

@[simp] lemma SignedSequence.length_negate {N : ℕ} (s : SignedSequence N) :
    s.negate.1.length = s.1.length := by
  simp [SignedSequence.negate, negateList]

lemma SignedSequence.length_le {N : ℕ} (s : SignedSequence N) : s.1.length ≤ N := by
  have hcard := s.2.length_le_card
  simpa using hcard

/-- The state after the first `i` signed coordinates. -/
def prefixState {N : ℕ} (s : SignedSequence N) (i : ℕ) : SignVector N :=
  stateOfList (s.1.take i)

lemma prefixState_consistent {N : ℕ} (s : SignedSequence N) (i : ℕ) :
    (prefixState s i).Consistent := by
  apply stateOfList_consistent
  rw [List.map_take]
  exact List.Nodup.sublist (List.take_sublist i _) s.2

@[simp] lemma prefixState_zero {N : ℕ} (s : SignedSequence N) :
    prefixState s 0 = .zero N := by simp [prefixState]

@[simp] lemma prefixState_length {N : ℕ} (s : SignedSequence N) :
    prefixState s s.1.length = stateOfList s.1 := by simp [prefixState]

def labelSequence {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) : List (Atom N) :=
  (List.range (s.1.length + 1)).map fun i ↦ label (prefixState s i)

@[simp] lemma length_labelSequence {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) : (labelSequence label s).length = s.1.length + 1 := by
  simp [labelSequence]

/-- Every term of the signed sequence occurs among its prefix labels. -/
def Permissible {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) : Prop :=
  ∀ a ∈ s.1, a ∈ labelSequence label s

def PermissibleSequence {N : ℕ} (label : SignVector N → Atom N) :=
  {s : SignedSequence N // Permissible label s}

instance {N : ℕ} (label : SignVector N → Atom N) :
    Fintype (PermissibleSequence label) :=
  Fintype.ofInjective (fun s ↦ s.1) Subtype.val_injective

instance {N : ℕ} (label : SignVector N → Atom N) :
    DecidableEq (PermissibleSequence label) := Classical.decEq _

lemma mem_take_mono {N : ℕ} {a : Atom N} {l : List (Atom N)} {i j : ℕ}
    (hij : i ≤ j) (ha : a ∈ l.take i) : a ∈ l.take j := by
  rw [List.mem_take_iff_getElem] at ha ⊢
  obtain ⟨q, hq, hqa⟩ := ha
  exact ⟨q, by omega, hqa⟩

lemma prefixState_mono {N : ℕ} (s : SignedSequence N) {i j : ℕ}
    (hij : i ≤ j) : prefixState s i ≤ prefixState s j := by
  constructor
  · intro x hx
    simp only [prefixState, stateOfList, Finset.mem_image, List.mem_toFinset,
      List.mem_filter] at hx ⊢
    obtain ⟨a, ⟨ha, hsign⟩, rfl⟩ := hx
    exact ⟨a, ⟨mem_take_mono hij ha, hsign⟩, rfl⟩
  · intro x hx
    simp only [prefixState, stateOfList, Finset.mem_image, List.mem_toFinset,
      List.mem_filter] at hx ⊢
    obtain ⟨a, ⟨ha, hsign⟩, rfl⟩ := hx
    exact ⟨a, ⟨mem_take_mono hij ha, hsign⟩, rfl⟩

/-- No pair of comparable sign vectors receives complementary labels. -/
def NoComplement {N : ℕ} (label : SignVector N → Atom N) : Prop :=
  ∀ {X Y : SignVector N}, X.Consistent → Y.Consistent → X ≤ Y →
    label X ≠ Atom.negate (label Y)

/-- Antipodality away from the zero sign vector. -/
def Antipodal {N : ℕ} (label : SignVector N → Atom N) : Prop :=
  ∀ X : SignVector N, X.Consistent → X ≠ .zero N →
    label X.negate = Atom.negate (label X)

/-- The fresh absolute label at zero is not used at a nonzero sign vector. -/
def ZeroUniqueMagnitude {N : ℕ} (label : SignVector N → Atom N) : Prop :=
  ∀ X : SignVector N, X.Consistent →
    (label X).1 = (label (.zero N)).1 → X = .zero N

lemma label_prefix_ne_negate {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (s : SignedSequence N) {i j : ℕ}
    (hij : i ≤ j) :
    label (prefixState s i) ≠ Atom.negate (label (prefixState s j)) :=
  hno (prefixState_consistent s i) (prefixState_consistent s j)
    (prefixState_mono s hij)

lemma label_eq_of_fst_eq_of_mem_labelSequence
    {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (s : SignedSequence N)
    {a b : Atom N} (ha : a ∈ labelSequence label s)
    (hb : b ∈ labelSequence label s) (hab : a.1 = b.1) : a = b := by
  simp only [labelSequence, List.mem_map, List.mem_range] at ha hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases Atom.eq_or_eq_negate_of_fst_eq hab with heq | heq
  · exact heq
  · rcases le_total i j with hij | hji
    · exact (label_prefix_ne_negate hno s hij heq).elim
    · have hneg : label (prefixState s j) =
          Atom.negate (label (prefixState s i)) := by
        rw [heq, Atom.negate_negate]
      exact (label_prefix_ne_negate hno s hji hneg).elim

lemma labelSequence_nodup_fst_iff_nodup
    {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (s : SignedSequence N) :
    (labelSequence label s).Nodup ↔
      ((labelSequence label s).map Prod.fst).Nodup := by
  constructor
  · intro h
    exact h.map_on fun a ha b hb hab ↦
      label_eq_of_fst_eq_of_mem_labelSequence hno s ha hb hab
  · exact List.Nodup.of_map Prod.fst

lemma atom_mem_labelSequence_of_permissible
    {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) {a : Atom N}
    (ha : a ∈ s.1) : a ∈ labelSequence label s := hs a ha

abbrev LabelIndex {N : ℕ} (s : SignedSequence N) := Fin (s.1.length + 1)
abbrev EntryIndex {N : ℕ} (s : SignedSequence N) := Fin s.1.length

def prefixLabel {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) (i : LabelIndex s) : Atom N :=
  label (prefixState s i)

def entryAt {N : ℕ} (s : SignedSequence N) (i : EntryIndex s) : Atom N :=
  s.1[i]

lemma mem_labelSequence_iff {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} {a : Atom N} :
    a ∈ labelSequence label s ↔ ∃ i : LabelIndex s, prefixLabel label s i = a := by
  simp only [labelSequence, List.mem_map, List.mem_range, prefixLabel]
  constructor
  · rintro ⟨i, hi, hia⟩
    exact ⟨⟨i, hi⟩, hia⟩
  · rintro ⟨⟨i, hi⟩, hia⟩
    exact ⟨i, hi, hia⟩

lemma exists_prefixLabel_eq_entryAt_of_permissible
    {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) (e : EntryIndex s) :
    ∃ i : LabelIndex s, prefixLabel label s i = entryAt s e := by
  rw [← mem_labelSequence_iff]
  exact hs _ (List.getElem_mem ..)

lemma entryAt_injective {N : ℕ} (s : SignedSequence N) :
    Function.Injective (entryAt s) := by
  intro i j hij
  apply Fin.ext
  exact (s.2.of_map Prod.fst).getElem_inj_iff.mp hij

def IsExtra {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) (i : LabelIndex s) : Prop :=
  ∀ e : EntryIndex s, prefixLabel label s i ≠ entryAt s e

def IsRepeated {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) (i : LabelIndex s) : Prop :=
  ∃ j : LabelIndex s, j ≠ i ∧ prefixLabel label s j = prefixLabel label s i

def IsRedundant {N : ℕ} (label : SignVector N → Atom N)
    (s : SignedSequence N) (i : LabelIndex s) : Prop :=
  IsExtra label s i ∨ IsRepeated label s i

/-- The elementary pigeonhole classification underlying the two-neighbor
argument: the `m+1` prefix labels cover the `m` distinct sequence entries, so
either one label is extra or exactly one entry label is repeated. -/
lemma prefixLabel_classification
    {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) :
    (∃ q : LabelIndex s,
      IsExtra label s q ∧
      (∀ i, IsExtra label s i ↔ i = q) ∧
      (∀ i, IsRedundant label s i ↔ i = q)) ∨
    (∃ p q : LabelIndex s, p ≠ q ∧
      prefixLabel label s p = prefixLabel label s q ∧
      (∀ i, ¬ IsExtra label s i) ∧
      (∀ i, IsRedundant label s i ↔ i = p ∨ i = q)) := by
  let pick : EntryIndex s → LabelIndex s := fun e ↦
    Classical.choose (exists_prefixLabel_eq_entryAt_of_permissible hs e)
  have hpick (e : EntryIndex s) :
      prefixLabel label s (pick e) = entryAt s e :=
    Classical.choose_spec (exists_prefixLabel_eq_entryAt_of_permissible hs e)
  have hpickInj : Function.Injective pick := by
    intro e f hef
    apply entryAt_injective s
    rw [← hpick e, ← hpick f, hef]
  let used : Finset (LabelIndex s) := Finset.univ.image pick
  let missing : Finset (LabelIndex s) := Finset.univ \ used
  have hmissingCard : missing.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hused : used.card = Fintype.card (EntryIndex s) := by
      rw [show used = Finset.univ.image pick from rfl,
        Finset.card_image_of_injective _ hpickInj, Finset.card_univ]
    rw [hused]
    simp
  obtain ⟨q, hmissing⟩ := Finset.card_eq_one.mp hmissingCard
  have hqNot : q ∉ used := by
    have : q ∈ missing := by simp [hmissing]
    exact (Finset.mem_sdiff.mp this).2
  have hnotRange_iff (i : LabelIndex s) : i ∉ used ↔ i = q := by
    constructor
    · intro hi
      have : i ∈ missing := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      simpa [hmissing] using this
    · rintro rfl
      exact hqNot
  by_cases hqExtra : IsExtra label s q
  · left
    refine ⟨q, hqExtra, ?_, ?_⟩
    · intro i
      constructor
      · intro hi
        apply (hnotRange_iff i).mp
        intro hirange
        obtain ⟨e, -, he⟩ := Finset.mem_image.mp hirange
        exact hi e (by rw [← hpick e, he])
      · rintro rfl
        exact hqExtra
    · intro i
      constructor
      · rintro (hi | hi)
        · exact (hnotRange_iff i).mp fun hirange ↦ by
            obtain ⟨e, -, he⟩ := Finset.mem_image.mp hirange
            exact hi e (by rw [← hpick e, he])
        · obtain ⟨j, hji, hlabel⟩ := hi
          have hiRange : i ∈ used := by
            by_contra hir
            have hiq := (hnotRange_iff i).mp hir
            subst i
            have hjRange : j ∈ used := by
              by_contra hjr
              exact hji ((hnotRange_iff j).mp hjr)
            obtain ⟨e, -, he⟩ := Finset.mem_image.mp hjRange
            exact hqExtra e (by rw [← hpick e, he, hlabel])
          obtain ⟨e, -, he⟩ := Finset.mem_image.mp hiRange
          have hjRange : j ∈ used := by
            by_contra hjr
            have hjq := (hnotRange_iff j).mp hjr
            subst j
            exact hqExtra e (by rw [← hpick e, he, hlabel])
          obtain ⟨f, -, hf⟩ := Finset.mem_image.mp hjRange
          have : e = f := entryAt_injective s (by rw [← hpick e, ← hpick f, he, hf, hlabel])
          subst f
          exact (hji (he.symm.trans hf).symm).elim
      · rintro rfl
        exact Or.inl hqExtra
  · right
    unfold IsExtra at hqExtra
    push Not at hqExtra
    obtain ⟨e, hqe⟩ := hqExtra
    let p := pick e
    have hpq : p ≠ q := by
      intro h
      exact hqNot (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, h⟩)
    have hpqlabel : prefixLabel label s p = prefixLabel label s q := by
      rw [hpick e]
      exact hqe.symm
    refine ⟨p, q, hpq, hpqlabel, ?_, ?_⟩
    · intro i hi
      have hiRange : i ∈ used := by
        by_contra hir
        have : i = q := (hnotRange_iff i).mp hir
        exact hi e (by simpa [this] using hqe)
      obtain ⟨f, -, hf⟩ := Finset.mem_image.mp hiRange
      exact hi f (by rw [← hpick f, hf])
    · intro i
      constructor
      · rintro (hi | ⟨j, hji, hij⟩)
        · have hiRange : i ∈ used := by
            by_contra hir
            have hiq : i = q := (hnotRange_iff i).mp hir
            exact hi e (by simpa [hiq] using hqe)
          obtain ⟨f, -, hf⟩ := Finset.mem_image.mp hiRange
          exact (hi f (by rw [← hpick f, hf])).elim
        by_cases hiq : i = q
        · exact Or.inr hiq
        have hiRange : i ∈ used := by
          by_contra hir
          exact hiq ((hnotRange_iff i).mp hir)
        obtain ⟨f, -, hf⟩ := Finset.mem_image.mp hiRange
        by_cases hjq : j = q
        · left
          subst j
          have hef : e = f := entryAt_injective s (by
            rw [← hpick e, ← hpick f, hpqlabel, hf, hij])
          change i = pick e
          rw [← hf, hef]
        have hjRange : j ∈ used := by
          by_contra hjr
          exact hjq ((hnotRange_iff j).mp hjr)
        obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hjRange
        have hfg : f = g := by
          apply entryAt_injective s
          rw [← hpick f, ← hpick g, hf, hg, hij]
        subst g
        exact (hji (hf.symm.trans hg).symm).elim
      · rintro (rfl | rfl)
        · exact Or.inr ⟨q, hpq.symm, hpqlabel.symm⟩
        · exact Or.inr ⟨p, hpq, hpqlabel⟩

lemma extra_index_unique {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s)
    {i j : LabelIndex s} (hi : IsExtra label s i) (hj : IsExtra label s j) :
    i = j := by
  rcases prefixLabel_classification hs with h | h
  · obtain ⟨q, -, hextra, -⟩ := h
    exact ((hextra i).mp hi).trans ((hextra j).mp hj).symm
  · obtain ⟨-, -, -, -, hnoextra, -⟩ := h
    exact (hnoextra i hi).elim

/-! ## Elementary operations on signed sequences -/

def SignedSequence.appendAtom {N : ℕ} (s : SignedSequence N) (a : Atom N)
    (ha : a.1 ∉ s.1.map Prod.fst) : SignedSequence N :=
  ⟨s.1 ++ [a], by
    simp only [List.map_append, List.map_singleton, List.nodup_append,
      List.nodup_singleton]
    refine ⟨s.2, True.intro, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    intro hxa
    subst x
    exact ha hx⟩

@[simp] lemma SignedSequence.coe_appendAtom {N : ℕ} (s : SignedSequence N)
    (a : Atom N) (ha) : (s.appendAtom a ha).1 = s.1 ++ [a] := rfl

def SignedSequence.dropLast {N : ℕ} (s : SignedSequence N) : SignedSequence N :=
  ⟨s.1.dropLast, by
    rw [List.map_dropLast]
    exact s.2.sublist (List.dropLast_sublist _)⟩

@[simp] lemma SignedSequence.coe_dropLast {N : ℕ} (s : SignedSequence N) :
    s.dropLast.1 = s.1.dropLast := rfl

@[simp] lemma SignedSequence.length_dropLast {N : ℕ} (s : SignedSequence N) :
    s.dropLast.1.length = s.1.length - 1 := by
  simp [SignedSequence.dropLast]

/-- Exchange entries `i` and `i+1`. -/
def swapAdjacentList {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) : List (Atom N) :=
  l.take i ++ l[i + 1] :: l[i] :: l.drop (i + 2)

lemma list_eq_take_two_drop {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) :
    l = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
  calc
    l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
    _ = l.take i ++ l[i] :: l.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : i < l.length)]
    _ = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons hi]

lemma swapAdjacentList_perm {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) : (swapAdjacentList l i hi).Perm l := by
  have hswap :
      (l.take i ++ l[i + 1] :: l[i] :: l.drop (i + 2)).Perm
        (l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2)) :=
    List.Perm.append_left _ (List.Perm.swap _ _ _)
  have hdecomp :
      (l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2)).Perm l := by
    rw [← list_eq_take_two_drop l i hi]
  exact hswap.trans hdecomp

def SignedSequence.swapAdjacent {N : ℕ} (s : SignedSequence N) (i : ℕ)
    (hi : i + 1 < s.1.length) : SignedSequence N :=
  ⟨swapAdjacentList s.1 i hi, by
    exact ((swapAdjacentList_perm s.1 i hi).map Prod.fst).nodup_iff.mpr s.2⟩

@[simp] lemma SignedSequence.coe_swapAdjacent {N : ℕ} (s : SignedSequence N)
    (i : ℕ) (hi) : (s.swapAdjacent i hi).1 = swapAdjacentList s.1 i hi := rfl

@[simp] lemma length_swapAdjacentList {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) : (swapAdjacentList l i hi).length = l.length := by
  exact (swapAdjacentList_perm l i hi).length_eq

@[simp] lemma SignedSequence.length_swapAdjacent {N : ℕ} (s : SignedSequence N)
    (i : ℕ) (hi) : (s.swapAdjacent i hi).1.length = s.1.length := by
  simp [SignedSequence.swapAdjacent]

@[simp] lemma SignedSequence.length_appendAtom {N : ℕ} (s : SignedSequence N)
    (a : Atom N) (ha) : (s.appendAtom a ha).1.length = s.1.length + 1 := by
  simp [SignedSequence.appendAtom]

lemma prefixState_appendAtom_of_le {N : ℕ} (s : SignedSequence N) (a : Atom N)
    (ha) {j : ℕ} (hj : j ≤ s.1.length) :
    prefixState (s.appendAtom a ha) j = prefixState s j := by
  simp only [prefixState, SignedSequence.coe_appendAtom]
  rw [List.take_append_of_le_length hj]

lemma prefixState_dropLast_of_le {N : ℕ} (s : SignedSequence N) {j : ℕ}
    (hj : j ≤ s.1.length - 1) :
    prefixState s.dropLast j = prefixState s j := by
  simp only [prefixState, SignedSequence.coe_dropLast, List.dropLast_eq_take,
    List.take_take]
  rw [Nat.min_eq_left hj]

lemma prefixState_negate {N : ℕ} (s : SignedSequence N) (j : ℕ) :
    prefixState s.negate j = (prefixState s j).negate := by
  simp only [prefixState, SignedSequence.coe_negate, negateList]
  rw [← List.map_take]
  exact stateOfList_negateList (s.1.take j)

lemma take_swapAdjacentList_of_le {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) {j : ℕ} (hj : j ≤ i) :
    (swapAdjacentList l i hi).take j = l.take j := by
  have hil : i ≤ l.length := by omega
  have hlen : (l.take i).length = i := List.length_take_of_le hil
  have hjlen : j ≤ (l.take i).length := by simpa [hlen] using hj
  simp only [swapAdjacentList]
  rw [List.take_append_of_le_length hjlen, List.take_take,
    Nat.min_eq_left hj]

lemma drop_swapAdjacentList_of_le {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) {j : ℕ} (hj : i + 2 ≤ j) :
    (swapAdjacentList l i hi).drop j = l.drop j := by
  have hil : i ≤ l.length := by omega
  have hlen : (l.take i).length = i := List.length_take_of_le hil
  have hbase : (swapAdjacentList l i hi).drop (i + 2) = l.drop (i + 2) := by
    simp [swapAdjacentList, List.drop_append, hlen]
  calc
    (swapAdjacentList l i hi).drop j =
        ((swapAdjacentList l i hi).drop (i + 2)).drop (j - (i + 2)) := by
      rw [List.drop_drop, Nat.add_sub_of_le hj]
    _ = (l.drop (i + 2)).drop (j - (i + 2)) := by rw [hbase]
    _ = l.drop j := by rw [List.drop_drop, Nat.add_sub_of_le hj]

@[simp] lemma getElem_swapAdjacentList_left {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) :
    (swapAdjacentList l i hi)[i]'(by rw [length_swapAdjacentList]; omega) = l[i + 1] := by
  have hmin : min i l.length = i := Nat.min_eq_left (by omega)
  simp [swapAdjacentList, List.length_take, hmin]

@[simp] lemma getElem_swapAdjacentList_right {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) :
    (swapAdjacentList l i hi)[i + 1]'(by rw [length_swapAdjacentList]; omega) = l[i] := by
  have hmin : min i l.length = i := Nat.min_eq_left (by omega)
  simp [swapAdjacentList, List.length_take, hmin]

lemma swapAdjacentList_involutive {N : ℕ} (l : List (Atom N)) (i : ℕ)
    (hi : i + 1 < l.length) :
    swapAdjacentList (swapAdjacentList l i hi) i (by simpa using hi) = l := by
  let l' := swapAdjacentList l i hi
  have hi' : i + 1 < l'.length := by simpa [l'] using hi
  change swapAdjacentList l' i hi' = l
  rw [show swapAdjacentList l' i hi' =
      l'.take i ++ l'[i + 1] :: l'[i] :: l'.drop (i + 2) from rfl,
    take_swapAdjacentList_of_le l i hi le_rfl,
    getElem_swapAdjacentList_right l i hi,
    getElem_swapAdjacentList_left l i hi,
    drop_swapAdjacentList_of_le l i hi (by omega)]
  exact (list_eq_take_two_drop l i hi).symm

lemma SignedSequence.swapAdjacent_involutive {N : ℕ} (s : SignedSequence N) (i : ℕ)
    (hi : i + 1 < s.1.length) :
    (s.swapAdjacent i hi).swapAdjacent i (by simpa using hi) = s := by
  apply Subtype.ext
  exact swapAdjacentList_involutive s.1 i hi

lemma prefixState_swapAdjacent_of_ne {N : ℕ} (s : SignedSequence N) (i : ℕ)
    (hi : i + 1 < s.1.length) {j : ℕ} (hj : j ≠ i + 1) :
    prefixState (s.swapAdjacent i hi) j = prefixState s j := by
  simp only [prefixState, SignedSequence.coe_swapAdjacent]
  by_cases hji : j ≤ i
  · rw [take_swapAdjacentList_of_le _ _ _ hji]
  · have hij : i + 2 ≤ j := by omega
    apply stateOfList_perm
    exact (swapAdjacentList_perm s.1 i hi).take
      (List.Perm.of_eq (drop_swapAdjacentList_of_le s.1 i hi hij))

lemma isExtra_iff_forall_mem {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} {i : LabelIndex s} :
    IsExtra label s i ↔ ∀ a ∈ s.1, prefixLabel label s i ≠ a := by
  constructor
  · intro h a ha
    obtain ⟨e, he⟩ := List.mem_iff_get.mp ha
    exact fun hieq ↦ h e (by simpa [entryAt] using hieq.trans he.symm)
  · intro h e
    exact h _ (List.get_mem _ _)

lemma extra_fst_not_mem {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) {s : SignedSequence N} (hs : Permissible label s)
    {i : LabelIndex s} (hi : IsExtra label s i) :
    (prefixLabel label s i).1 ∉ s.1.map Prod.fst := by
  intro hmem
  simp only [List.mem_map] at hmem
  obtain ⟨a, ha, hafst⟩ := hmem
  have hla : a ∈ labelSequence label s := hs a ha
  have hli : prefixLabel label s i ∈ labelSequence label s :=
    mem_labelSequence_iff.mpr ⟨i, rfl⟩
  have heq : prefixLabel label s i = a :=
    label_eq_of_fst_eq_of_mem_labelSequence hno s hli hla hafst.symm
  exact (isExtra_iff_forall_mem.mp hi a ha) heq

lemma permissible_append_extra {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) {s : SignedSequence N} (hs : Permissible label s)
    (i : LabelIndex s) (hi : IsExtra label s i) :
    Permissible label
      (s.appendAtom (prefixLabel label s i) (extra_fst_not_mem hno hs hi)) := by
  let a := prefixLabel label s i
  let ha := extra_fst_not_mem hno hs hi
  let t := s.appendAtom a ha
  intro b hb
  have hb' : b ∈ s.1 ∨ b = a := by
    simpa [t, a] using hb
  rw [mem_labelSequence_iff]
  rcases hb' with hbs | rfl
  · obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs b hbs)
    let j' : LabelIndex t := ⟨j, by simp [t]⟩
    refine ⟨j', ?_⟩
    change label (prefixState t j') = b
    rw [show prefixState t j' = prefixState s j by
      apply prefixState_appendAtom_of_le
      exact Nat.le_of_lt_succ j.isLt]
    exact hj
  · let i' : LabelIndex t := ⟨i, by simp [t]⟩
    refine ⟨i', ?_⟩
    change label (prefixState t i') = a
    rw [show prefixState t i' = prefixState s i by
      apply prefixState_appendAtom_of_le
      exact Nat.le_of_lt_succ i.isLt]
    rfl

@[simp] lemma SignedSequence.dropLast_appendAtom {N : ℕ} (s : SignedSequence N)
    (a : Atom N) (ha) : (s.appendAtom a ha).dropLast = s := by
  apply Subtype.ext
  simp [SignedSequence.appendAtom, SignedSequence.dropLast]

lemma last_redundant_append_extra {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) {s : SignedSequence N} (hs : Permissible label s)
    (i : LabelIndex s) (hi : IsExtra label s i) :
    let t := s.appendAtom (prefixLabel label s i) (extra_fst_not_mem hno hs hi)
    IsRedundant label t ⟨t.1.length, by omega⟩ := by
  let a := prefixLabel label s i
  let ha := extra_fst_not_mem hno hs hi
  let t := s.appendAtom a ha
  let p : LabelIndex t := ⟨t.1.length, by omega⟩
  change IsRedundant label t p
  by_cases he : IsExtra label t p
  · exact Or.inl he
  · right
    unfold IsExtra at he
    push Not at he
    obtain ⟨e, he⟩ := he
    have het : entryAt t e ∈ t.1 := List.getElem_mem ..
    have het' : entryAt t e ∈ s.1 ∨ entryAt t e = a := by
      simpa [t, a] using het
    rcases het' with hes | hea
    · obtain ⟨u, hu⟩ := mem_labelSequence_iff.mp (hs _ hes)
      let u' : LabelIndex t := ⟨u, by simp [t]⟩
      refine ⟨u', ?_, ?_⟩
      · intro hup
        have := congrArg Fin.val hup
        change (u : ℕ) = t.1.length at this
        have htlen : t.1.length = s.1.length + 1 := by simp [t]
        rw [htlen] at this
        omega
      · change label (prefixState t u') = label (prefixState t p)
        rw [show prefixState t u' = prefixState s u by
          apply prefixState_appendAtom_of_le
          exact Nat.le_of_lt_succ u.isLt]
        exact hu.trans he.symm
    · let i' : LabelIndex t := ⟨i, by simp [t]⟩
      refine ⟨i', ?_, ?_⟩
      · intro hip
        have := congrArg Fin.val hip
        change (i : ℕ) = t.1.length at this
        have htlen : t.1.length = s.1.length + 1 := by simp [t]
        rw [htlen] at this
        omega
      · change label (prefixState t i') = label (prefixState t p)
        rw [show prefixState t i' = prefixState s i by
          apply prefixState_appendAtom_of_le
          exact Nat.le_of_lt_succ i.isLt]
        exact hea.symm.trans he.symm

lemma permissible_swap_redundant {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) (q : ℕ)
    (hq : q + 1 < s.1.length)
    (hr : IsRedundant label s ⟨q + 1, by omega⟩) :
    Permissible label (s.swapAdjacent q hq) := by
  let p : LabelIndex s := ⟨q + 1, by omega⟩
  let t := s.swapAdjacent q hq
  intro a hat
  have has : a ∈ s.1 := (swapAdjacentList_perm s.1 q hq).mem_iff.mp hat
  obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs a has)
  rw [mem_labelSequence_iff]
  have lift_of_ne (u : LabelIndex s) (hu : (u : ℕ) ≠ q + 1)
      (hua : prefixLabel label s u = a) :
      ∃ u' : LabelIndex t, prefixLabel label t u' = a := by
    let u' : LabelIndex t := ⟨u, by simpa [t] using u.isLt⟩
    refine ⟨u', ?_⟩
    change label (prefixState t u') = a
    rw [show prefixState t u' = prefixState s u by
      apply prefixState_swapAdjacent_of_ne
      exact hu]
    exact hua
  by_cases hjp : (j : ℕ) = q + 1
  · have hjeq : j = p := Fin.ext hjp
    subst j
    rcases hr with he | ⟨u, hup, hu⟩
    · exact (isExtra_iff_forall_mem.mp he a has hj).elim
    · apply lift_of_ne u
      · intro hueq
        exact hup (Fin.ext hueq)
      · exact hu.trans hj
  · exact lift_of_ne j hjp hj

lemma redundant_swap_redundant {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) (q : ℕ)
    (hq : q + 1 < s.1.length)
    (hr : IsRedundant label s ⟨q + 1, by omega⟩) :
    IsRedundant label (s.swapAdjacent q hq)
      ⟨q + 1, by simpa using (show q + 1 < s.1.length + 1 by omega)⟩ := by
  let p : LabelIndex s := ⟨q + 1, by omega⟩
  let t := s.swapAdjacent q hq
  let p' : LabelIndex t := ⟨q + 1, by simp [t]; omega⟩
  change IsRedundant label t p'
  by_cases he : IsExtra label t p'
  · exact Or.inl he
  · right
    unfold IsExtra at he
    push Not at he
    obtain ⟨e, he⟩ := he
    have het : entryAt t e ∈ t.1 := List.getElem_mem ..
    have hes : entryAt t e ∈ s.1 :=
      (swapAdjacentList_perm s.1 q hq).mem_iff.mp het
    obtain ⟨u, hu⟩ := mem_labelSequence_iff.mp (hs _ hes)
    have lift_outside (v : LabelIndex s) (hv : (v : ℕ) ≠ q + 1) :
        ∃ v' : LabelIndex t,
          v' ≠ p' ∧ prefixLabel label t v' = prefixLabel label s v := by
      let v' : LabelIndex t := ⟨v, by simpa [t] using v.isLt⟩
      refine ⟨v', ?_, ?_⟩
      · intro hvp
        exact hv (congrArg Fin.val hvp)
      · change label (prefixState t v') = label (prefixState s v)
        rw [show prefixState t v' = prefixState s v by
          apply prefixState_swapAdjacent_of_ne
          exact hv]
    by_cases hup : (u : ℕ) = q + 1
    · have hueq : u = p := Fin.ext hup
      subst u
      have hsp : prefixLabel label s p = prefixLabel label t p' := hu.trans he.symm
      rcases hr with hex | ⟨v, hvp, hv⟩
      · exact (isExtra_iff_forall_mem.mp hex _ hes hu).elim
      · have hvval : (v : ℕ) ≠ q + 1 := by
          intro h
          exact hvp (Fin.ext h)
        obtain ⟨v', hvp', hv'⟩ := lift_outside v hvval
        exact ⟨v', hvp', hv'.trans (hv.trans hsp)⟩
    · obtain ⟨u', hup', hu'⟩ := lift_outside u hup
      exact ⟨u', hup', hu'.trans (hu.trans he.symm)⟩

lemma permissible_dropLast_redundant {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s)
    (hpos : 0 < s.1.length)
    (hr : IsRedundant label s ⟨s.1.length, by omega⟩) :
    Permissible label s.dropLast := by
  let p : LabelIndex s := ⟨s.1.length, by omega⟩
  let t := s.dropLast
  intro a hat
  have has : a ∈ s.1 := (List.dropLast_sublist s.1).subset hat
  obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs a has)
  rw [mem_labelSequence_iff]
  have lift_of_lt (u : LabelIndex s) (hu : (u : ℕ) < s.1.length)
      (hua : prefixLabel label s u = a) :
      ∃ u' : LabelIndex t, prefixLabel label t u' = a := by
    let u' : LabelIndex t := ⟨u, by simp [t]; omega⟩
    refine ⟨u', ?_⟩
    change label (prefixState t u') = a
    rw [show prefixState t u' = prefixState s u by
      apply prefixState_dropLast_of_le
      change (u : ℕ) ≤ s.1.length - 1
      omega]
    exact hua
  by_cases hjlt : (j : ℕ) < s.1.length
  · exact lift_of_lt j hjlt hj
  · have hjeq : j = p := by
      apply Fin.ext
      change (j : ℕ) = s.1.length
      omega
    subst j
    rcases hr with he | ⟨u, hup, hu⟩
    · exact (isExtra_iff_forall_mem.mp he a has hj).elim
    · apply lift_of_lt u
      · by_contra hult
        apply hup
        apply Fin.ext
        omega
      · exact hu.trans hj

def SignedSequence.lastAtom {N : ℕ} (s : SignedSequence N) (hne : s.1 ≠ []) :
    Atom N := s.1.getLast hne

lemma SignedSequence.lastAtom_mem {N : ℕ} (s : SignedSequence N) (hne : s.1 ≠ []) :
    s.lastAtom hne ∈ s.1 := List.getLast_mem hne

lemma SignedSequence.lastAtom_not_mem_dropLast {N : ℕ} (s : SignedSequence N)
    (hne : s.1 ≠ []) : s.lastAtom hne ∉ s.dropLast.1 := by
  intro hm
  exact ((s.2.of_map Prod.fst).rel_dropLast_getLast hm) rfl

lemma exists_extra_dropLast_of_last_redundant
    {N : ℕ} {label : SignVector N → Atom N}
    {s : SignedSequence N} (hs : Permissible label s) (hne : s.1 ≠ [])
    (hr : IsRedundant label s ⟨s.1.length, by omega⟩) :
    ∃ i : LabelIndex s.dropLast,
      IsExtra label s.dropLast i ∧
      prefixLabel label s.dropLast i = s.lastAtom hne := by
  let p : LabelIndex s := ⟨s.1.length, by omega⟩
  let a := s.lastAtom hne
  let t := s.dropLast
  have ha : a ∈ s.1 := s.lastAtom_mem hne
  obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs a ha)
  have make (u : LabelIndex s) (hu : (u : ℕ) < s.1.length)
      (hua : prefixLabel label s u = a) :
      ∃ i : LabelIndex t, IsExtra label t i ∧ prefixLabel label t i = a := by
    let i : LabelIndex t := ⟨u, by simp [t]; omega⟩
    have hilabel : prefixLabel label t i = a := by
      change label (prefixState t i) = a
      rw [show prefixState t i = prefixState s u by
        apply prefixState_dropLast_of_le
        change (u : ℕ) ≤ s.1.length - 1
        omega]
      exact hua
    refine ⟨i, ?_, hilabel⟩
    rw [isExtra_iff_forall_mem]
    intro b hb hib
    have : a ∈ t.1 := by rw [hilabel] at hib; simpa [hib] using hb
    exact s.lastAtom_not_mem_dropLast hne this
  by_cases hjlt : (j : ℕ) < s.1.length
  · exact make j hjlt hj
  · have hjp : j = p := by
      apply Fin.ext
      change (j : ℕ) = s.1.length
      omega
    subst j
    rcases hr with he | ⟨u, hup, hu⟩
    · exact (isExtra_iff_forall_mem.mp he a ha hj).elim
    · apply make u
      · by_contra hult
        apply hup
        apply Fin.ext
        omega
      · exact hu.trans hj

lemma SignedSequence.append_lastAtom_dropLast {N : ℕ} (s : SignedSequence N)
    (hne : s.1 ≠ []) (ha : (s.lastAtom hne).1 ∉ s.dropLast.1.map Prod.fst) :
    s.dropLast.appendAtom (s.lastAtom hne) ha = s := by
  apply Subtype.ext
  exact List.dropLast_append_getLast hne

lemma stateOfList_ne_zero_of_mem {N : ℕ} {l : List (Atom N)} {a : Atom N}
    (ha : a ∈ l) : stateOfList l ≠ .zero N := by
  rcases a with ⟨x, b⟩
  cases b
  · intro hzero
    have hx : x ∈ (stateOfList l).neg := by
      simp [stateOfList, ha]
    simp [hzero, SignVector.zero] at hx
  · intro hzero
    have hx : x ∈ (stateOfList l).pos := by
      simp [stateOfList, ha]
    simp [hzero, SignVector.zero] at hx

lemma prefixState_ne_zero_of_pos {N : ℕ} (s : SignedSequence N) (j : ℕ)
    (hj : 0 < j) (hjl : j ≤ s.1.length) :
    prefixState s j ≠ .zero N := by
  have hlen : 0 < s.1.length := hj.trans_le hjl
  apply stateOfList_ne_zero_of_mem (a := s.1[0])
  rw [List.mem_take_iff_getElem]
  refine ⟨0, ?_, rfl⟩
  simp [hj, hlen]

lemma permissible_negate_of_extra_zero {N : ℕ} {label : SignVector N → Atom N}
    (hanti : Antipodal label) {s : SignedSequence N} (hs : Permissible label s)
    (hzero : IsExtra label s ⟨0, by simp⟩) :
    Permissible label s.negate := by
  intro b hb
  simp only [SignedSequence.coe_negate, negateList, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs a ha)
  have hjpos : 0 < (j : ℕ) := by
    by_contra hjn
    have hjval : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hjn
    have hjz : j = ⟨0, by simp⟩ := Fin.ext hjval
    subst j
    exact (isExtra_iff_forall_mem.mp hzero a ha hj).elim
  let j' : LabelIndex s.negate := ⟨j, by
    change (j : ℕ) < (negateList s.1).length + 1
    simpa [negateList] using j.isLt⟩
  rw [mem_labelSequence_iff]
  refine ⟨j', ?_⟩
  change label (prefixState s.negate j') = Atom.negate a
  rw [prefixState_negate]
  rw [hanti _ (prefixState_consistent s j)
    (prefixState_ne_zero_of_pos s j hjpos (by omega))]
  exact congrArg Atom.negate hj

lemma extra_zero_of_redundant {N : ℕ} {label : SignVector N → Atom N}
    (hzeroUnique : ZeroUniqueMagnitude label) {s : SignedSequence N}
    (hr : IsRedundant label s ⟨0, by simp⟩) :
    IsExtra label s ⟨0, by simp⟩ := by
  rcases hr with he | ⟨j, hj0, hj⟩
  · exact he
  · exfalso
    have hjpos : 0 < (j : ℕ) := by
      by_contra h
      apply hj0
      apply Fin.ext
      exact Nat.eq_zero_of_not_pos h
    have hstate : prefixState s j = .zero N := by
      apply hzeroUnique
      · exact prefixState_consistent s j
      have := congrArg Prod.fst hj
      simpa [prefixLabel, prefixState_zero] using this
    exact prefixState_ne_zero_of_pos s j hjpos (by omega) hstate

lemma extra_zero_negate {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) {s : SignedSequence N} (hs : Permissible label s)
    (_hzero : IsExtra label s ⟨0, by simp⟩) :
    IsExtra label s.negate ⟨0, by simp⟩ := by
  rw [isExtra_iff_forall_mem]
  intro b hb hlabel
  simp only [SignedSequence.coe_negate, negateList, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨j, hj⟩ := mem_labelSequence_iff.mp (hs a ha)
  have hc := hno (prefixState_consistent s 0) (prefixState_consistent s j)
    (prefixState_mono s (Nat.zero_le (j : ℕ)))
  apply hc
  have hj' : label (prefixState s (j : ℕ)) = a := hj
  rw [hj']
  simpa [prefixLabel, prefixState_zero] using hlabel

/-! ## Ports in the finite path argument -/

/-- A `true` port expands at an extra label.  A `false` port performs the
boundary operation attached to a redundant label; such a port is suppressed
at the empty sequence, where sign change would be a loop. -/
def PortAt {N : ℕ} (label : SignVector N → Atom N)
    (s : PermissibleSequence label) :=
  {i : LabelIndex s.1 // IsExtra label s.1 i} ⊕
    {i : LabelIndex s.1 // IsRedundant label s.1 i ∧ s.1.1 ≠ []}

instance {N : ℕ} (label : SignVector N → Atom N)
    (s : PermissibleSequence label) : Fintype (PortAt label s) := by
  classical
  unfold PortAt
  infer_instance

instance {N : ℕ} (label : SignVector N → Atom N)
    (s : PermissibleSequence label) : DecidableEq (PortAt label s) :=
  Classical.decEq _

def Ports {N : ℕ} (label : SignVector N → Atom N) :=
  Σ s : PermissibleSequence label, PortAt label s

instance {N : ℕ} (label : SignVector N → Atom N) : Fintype (Ports label) :=
  by
    classical
    unfold Ports
    infer_instance

instance {N : ℕ} (label : SignVector N → Atom N) : DecidableEq (Ports label) :=
  Classical.decEq _

def ExtraPorts {N : ℕ} (label : SignVector N → Atom N) :=
  Σ s : PermissibleSequence label,
    {i : LabelIndex s.1 // IsExtra label s.1 i}

def BoundaryPorts {N : ℕ} (label : SignVector N → Atom N) :=
  Σ s : PermissibleSequence label,
    {i : LabelIndex s.1 // IsRedundant label s.1 i ∧ s.1.1 ≠ []}

instance {N : ℕ} (label : SignVector N → Atom N) : Fintype (ExtraPorts label) := by
  classical unfold ExtraPorts; infer_instance

instance {N : ℕ} (label : SignVector N → Atom N) : Fintype (BoundaryPorts label) := by
  classical unfold BoundaryPorts; infer_instance

instance {N : ℕ} (label : SignVector N → Atom N) : DecidableEq (ExtraPorts label) :=
  Classical.decEq _

instance {N : ℕ} (label : SignVector N → Atom N) : DecidableEq (BoundaryPorts label) :=
  Classical.decEq _

def ZeroBoundaryPorts {N : ℕ} (label : SignVector N → Atom N) :=
  {p : BoundaryPorts label // (p.2.1 : ℕ) = 0}

def LastBoundaryPorts {N : ℕ} (label : SignVector N → Atom N) :=
  {p : BoundaryPorts label // (p.2.1 : ℕ) = p.1.1.1.length}

def InteriorBoundaryPorts {N : ℕ} (label : SignVector N → Atom N) :=
  {p : BoundaryPorts label //
    0 < (p.2.1 : ℕ) ∧ (p.2.1 : ℕ) < p.1.1.1.length}

instance {N : ℕ} (label : SignVector N → Atom N) :
    Fintype (ZeroBoundaryPorts label) := by
  classical unfold ZeroBoundaryPorts; infer_instance

instance {N : ℕ} (label : SignVector N → Atom N) :
    Fintype (LastBoundaryPorts label) := by
  classical unfold LastBoundaryPorts; infer_instance

instance {N : ℕ} (label : SignVector N → Atom N) :
    Fintype (InteriorBoundaryPorts label) := by
  classical unfold InteriorBoundaryPorts; infer_instance

def boundaryPortsEquiv {N : ℕ} (label : SignVector N → Atom N) :
    BoundaryPorts label ≃
      ZeroBoundaryPorts label ⊕ LastBoundaryPorts label ⊕ InteriorBoundaryPorts label where
  toFun p := if h0 : (p.2.1 : ℕ) = 0 then
      Sum.inl ⟨p, h0⟩
    else if hl : (p.2.1 : ℕ) = p.1.1.1.length then
      Sum.inr (Sum.inl ⟨p, hl⟩)
    else
      Sum.inr (Sum.inr ⟨p, by
        constructor
        · omega
        · have hp := p.2.1.isLt
          omega⟩)
  invFun := fun p ↦ match p with
    | Sum.inl p => p.1
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr p) => p.1
  left_inv p := by
    dsimp only
    by_cases h0 : (p.2.1 : ℕ) = 0
    · rw [dif_pos h0]
    · rw [dif_neg h0]
      by_cases hl : (p.2.1 : ℕ) = p.1.1.1.length
      · rw [dif_pos hl]
      · rw [dif_neg hl]
  right_inv p := by
    rcases p with p | p
    · dsimp only
      rw [dif_pos p.2]
      congr 1
    · rcases p with p | p
      · have h0 : (p.1.2.1 : ℕ) ≠ 0 := by
          intro hq0
          apply p.1.2.2.2
          have hlen : p.1.1.1.1.length = 0 := p.2.symm.trans hq0
          exact List.length_eq_zero_iff.mp hlen
        dsimp only
        rw [dif_neg h0, dif_pos p.2]
        congr 2
      · have h0 : (p.1.2.1 : ℕ) ≠ 0 := Nat.ne_of_gt p.2.1
        have hl : (p.1.2.1 : ℕ) ≠ p.1.1.1.1.length := Nat.ne_of_lt p.2.2
        dsimp only
        rw [dif_neg h0, dif_neg hl]
        congr 2

lemma card_ports_decomposition {N : ℕ} (label : SignVector N → Atom N) :
    Fintype.card (Ports label) =
      Fintype.card (ExtraPorts label) + Fintype.card (ZeroBoundaryPorts label) +
        Fintype.card (LastBoundaryPorts label) +
          Fintype.card (InteriorBoundaryPorts label) := by
  have hfirst : Fintype.card (Ports label) =
      Fintype.card (ExtraPorts label) + Fintype.card (BoundaryPorts label) := by
    calc
      Fintype.card (Ports label) =
          Fintype.card (ExtraPorts label ⊕ BoundaryPorts label) := by
        apply Fintype.card_congr
        simpa only [Ports, PortAt, ExtraPorts, BoundaryPorts] using
          (Equiv.sigmaSumDistrib
            (fun s : PermissibleSequence label ↦
              {i : LabelIndex s.1 // IsExtra label s.1 i})
            (fun s : PermissibleSequence label ↦
              {i : LabelIndex s.1 // IsRedundant label s.1 i ∧ s.1.1 ≠ []}))
      _ = _ := Fintype.card_sum
  rw [hfirst, Fintype.card_congr (boundaryPortsEquiv label)]
  simp only [Fintype.card_sum]
  omega

lemma card_portAt_extra_case {N : ℕ} {label : SignVector N → Atom N}
    (s : PermissibleSequence label) (q : LabelIndex s.1)
    (_hq : IsExtra label s.1 q)
    (hextra : ∀ i, IsExtra label s.1 i ↔ i = q)
    (hred : ∀ i, IsRedundant label s.1 i ↔ i = q) :
    Fintype.card (PortAt label s) = if s.1.1 = [] then 1 else 2 := by
  classical
  simp only [PortAt, Fintype.card_sum, Fintype.card_subtype]
  have hExtraCard :
      (Finset.univ.filter fun i : LabelIndex s.1 ↦ IsExtra label s.1 i).card = 1 := by
    rw [show (Finset.univ.filter fun i : LabelIndex s.1 ↦ IsExtra label s.1 i) = {q} by
      ext i
      simp [hextra]]
    simp
  by_cases hnil : s.1.1 = []
  · have hRedCard :
        (Finset.univ.filter fun i : LabelIndex s.1 ↦
          IsRedundant label s.1 i ∧ s.1.1 ≠ []).card = 0 := by
      rw [show (Finset.univ.filter fun i : LabelIndex s.1 ↦
          IsRedundant label s.1 i ∧ s.1.1 ≠ []) = ∅ by
        ext i
        simp [hnil]]
      simp
    rw [hExtraCard, hRedCard]
    simp [hnil]
  · have hRedCard :
        (Finset.univ.filter fun i : LabelIndex s.1 ↦
          IsRedundant label s.1 i ∧ s.1.1 ≠ []).card = 1 := by
      rw [show (Finset.univ.filter fun i : LabelIndex s.1 ↦
          IsRedundant label s.1 i ∧ s.1.1 ≠ []) = {q} by
        ext i
        simp [hnil, hred]]
      simp
    rw [hExtraCard, hRedCard]
    simp [hnil]

lemma card_portAt_repeated_case {N : ℕ} {label : SignVector N → Atom N}
    (s : PermissibleSequence label) (hne : s.1.1 ≠ [])
    (p q : LabelIndex s.1) (hpq : p ≠ q)
    (hnoextra : ∀ i, ¬ IsExtra label s.1 i)
    (hred : ∀ i, IsRedundant label s.1 i ↔ i = p ∨ i = q) :
    Fintype.card (PortAt label s) = 2 := by
  classical
  simp only [PortAt, Fintype.card_sum, Fintype.card_subtype]
  have hExtraCard :
      (Finset.univ.filter fun i : LabelIndex s.1 ↦ IsExtra label s.1 i).card = 0 := by
    rw [show (Finset.univ.filter fun i : LabelIndex s.1 ↦ IsExtra label s.1 i) = ∅ by
      ext i
      simp [hnoextra]]
    simp
  have hRedCard :
      (Finset.univ.filter fun i : LabelIndex s.1 ↦
        IsRedundant label s.1 i ∧ s.1.1 ≠ []).card = 2 := by
    rw [show (Finset.univ.filter fun i : LabelIndex s.1 ↦
        IsRedundant label s.1 i ∧ s.1.1 ≠ []) = {p, q} by
      ext i
      simp [hne, hred]]
    simp [hpq]
  omega

lemma card_portAt {N : ℕ} {label : SignVector N → Atom N}
    (s : PermissibleSequence label) :
    Fintype.card (PortAt label s) = if s.1.1 = [] then 1 else 2 := by
  rcases prefixLabel_classification s.2 with h | h
  · obtain ⟨q, hq, hextra, hred⟩ := h
    exact card_portAt_extra_case s q hq hextra hred
  · obtain ⟨p, q, hpq, -, hnoextra, hred⟩ := h
    have hne : s.1.1 ≠ [] := by
      intro hnil
      apply hpq
      apply Fin.ext
      have hp : (p : ℕ) < 1 := by simpa [hnil] using p.isLt
      have hq : (q : ℕ) < 1 := by simpa [hnil] using q.isLt
      omega
    simpa [hne] using card_portAt_repeated_case s hne p q hpq hnoextra hred

def nilPermissible {N : ℕ} (label : SignVector N → Atom N) :
    PermissibleSequence label :=
  ⟨SignedSequence.nil N, by simp [Permissible]⟩

@[simp] lemma nilPermissible_coe {N : ℕ} (label : SignVector N → Atom N) :
    (nilPermissible label).1.1 = [] := rfl

lemma eq_nilPermissible_of_coe_eq_nil {N : ℕ} {label : SignVector N → Atom N}
    (s : PermissibleSequence label) (hs : s.1.1 = []) :
    s = nilPermissible label := by
  apply Subtype.ext
  apply Subtype.ext
  exact hs

lemma odd_card_ports {N : ℕ} (label : SignVector N → Atom N) :
    Odd (Fintype.card (Ports label)) := by
  let z := nilPermissible label
  let rest := (Finset.univ : Finset (PermissibleSequence label)).erase z
  have hzmem : z ∈ (Finset.univ : Finset (PermissibleSequence label)) := Finset.mem_univ _
  have hrest (s : PermissibleSequence label) (hs : s ∈ rest) : s.1.1 ≠ [] := by
    intro hnil
    have hsz : s = z := by
      change s = nilPermissible label
      exact eq_nilPermissible_of_coe_eq_nil s hnil
    exact (Finset.mem_erase.mp hs).1 hsz
  have hsum :
      ∑ s ∈ rest, Fintype.card (PortAt label s) = rest.card * 2 := by
    calc
      ∑ s ∈ rest, Fintype.card (PortAt label s) = ∑ _s ∈ rest, 2 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [card_portAt]
        simp [hrest s hs]
      _ = rest.card * 2 := by simp
  refine ⟨rest.card, ?_⟩
  calc
    Fintype.card (Ports label) =
        ∑ s : PermissibleSequence label, Fintype.card (PortAt label s) :=
      Fintype.card_sigma
    _ = Fintype.card (PortAt label z) +
        ∑ s ∈ rest, Fintype.card (PortAt label s) := by
      exact (Finset.add_sum_erase Finset.univ
        (fun s ↦ Fintype.card (PortAt label s)) hzmem).symm
    _ = 1 + rest.card * 2 := by
      rw [hsum, card_portAt]
      simp [z]
    _ = 2 * rest.card + 1 := by omega

/-! ## Pairing the ports -/

/-- Expanding an extra label appends that label and makes the new terminal
index redundant. -/
def extraToLast {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (p : ExtraPorts label) :
    LastBoundaryPorts label := by
  let s := p.1.1
  have hs : Permissible label s := p.1.2
  let i : LabelIndex s := p.2.1
  have hi : IsExtra label s i := p.2.2
  let a := prefixLabel label s i
  let ha := extra_fst_not_mem hno hs hi
  let t := s.appendAtom a ha
  have ht : Permissible label t := permissible_append_extra hno hs i hi
  let q : LabelIndex t := ⟨t.1.length, by omega⟩
  have hq : IsRedundant label t q := last_redundant_append_extra hno hs i hi
  have hne : t.1 ≠ [] := by simp [t]
  exact ⟨⟨⟨t, ht⟩, ⟨q, hq, hne⟩⟩, rfl⟩

/-- Removing a redundant terminal entry exposes the unique extra label that
reconstructs it. -/
def lastToExtra {N : ℕ} {label : SignVector N → Atom N}
    (p : LastBoundaryPorts label) : ExtraPorts label := by
  let s := p.1.1.1
  have hs : Permissible label s := p.1.1.2
  have hne : s.1 ≠ [] := p.1.2.2.2
  let q : LabelIndex s := ⟨s.1.length, by omega⟩
  have hpq : p.1.2.1 = q := by
    apply Fin.ext
    exact p.2
  have hq : IsRedundant label s q := by
    rw [← hpq]
    exact p.1.2.2.1
  have ht : Permissible label s.dropLast :=
    permissible_dropLast_redundant hs (List.length_pos_of_ne_nil hne) hq
  have hex := exists_extra_dropLast_of_last_redundant hs hne hq
  let i : LabelIndex s.dropLast := Classical.choose hex
  have hi : IsExtra label s.dropLast i := (Classical.choose_spec hex).1
  exact ⟨⟨s.dropLast, ht⟩, ⟨i, hi⟩⟩

lemma lastToExtra_prefixLabel {N : ℕ} {label : SignVector N → Atom N}
    (p : LastBoundaryPorts label) :
    prefixLabel label (lastToExtra p).1.1 (lastToExtra p).2.1 =
      p.1.1.1.lastAtom p.1.2.2.2 := by
  classical
  simp only [lastToExtra]
  exact (Classical.choose_spec
    (exists_extra_dropLast_of_last_redundant p.1.1.2 p.1.2.2.2 (by
      have hpq : p.1.2.1 =
          (⟨p.1.1.1.1.length, by omega⟩ : LabelIndex p.1.1.1) := by
        apply Fin.ext
        exact p.2
      rw [← hpq]
      exact p.1.2.2.1))).2

lemma lastToExtra_extraToLast {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (p : ExtraPorts label) :
    lastToExtra (extraToLast hno p) = p := by
  classical
  let q := lastToExtra (extraToLast hno p)
  change q = p
  have hbase : q.1 = p.1 := by
    apply Subtype.ext
    simp [q, lastToExtra, extraToLast]
  rcases q with ⟨qs, qi⟩
  rcases p with ⟨ps, pi⟩
  change qs = ps at hbase
  subst qs
  congr 1
  apply Subtype.ext
  exact extra_index_unique ps.2 qi.2 pi.2

lemma extraToLast_lastToExtra {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (p : LastBoundaryPorts label) :
    extraToLast hno (lastToExtra p) = p := by
  classical
  let q := extraToLast hno (lastToExtra p)
  change q = p
  have hseq : q.1.1.1 = p.1.1.1 := by
    dsimp only [q, extraToLast]
    apply Subtype.ext
    change (lastToExtra p).1.1.1 ++
      [prefixLabel label (lastToExtra p).1.1 (lastToExtra p).2.1] = p.1.1.1.1
    rw [lastToExtra_prefixLabel p]
    change p.1.1.1.1.dropLast ++ [p.1.1.1.1.getLast p.1.2.2.2] = p.1.1.1.1
    exact List.dropLast_append_getLast p.1.2.2.2
  rcases q with ⟨⟨qs, qi⟩, qlast⟩
  rcases p with ⟨⟨ps, pi⟩, plast⟩
  change qs.1 = ps.1 at hseq
  have hbase : qs = ps := Subtype.ext hseq
  subst qs
  apply Subtype.ext
  change (⟨ps, qi⟩ : BoundaryPorts label) = ⟨ps, pi⟩
  congr 1
  apply Subtype.ext
  apply Fin.ext
  exact qlast.trans plast.symm

def extraLastEquiv {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) : ExtraPorts label ≃ LastBoundaryPorts label where
  toFun := extraToLast hno
  invFun := lastToExtra
  left_inv := lastToExtra_extraToLast hno
  right_inv := extraToLast_lastToExtra hno

lemma card_extra_eq_card_last {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) :
    Fintype.card (ExtraPorts label) = Fintype.card (LastBoundaryPorts label) :=
  Fintype.card_congr (extraLastEquiv hno)

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
lemma even_card_of_fixedPointFree_involution {α : Type*} [Fintype α]
    (f : α → α) (hinv : Function.Involutive f) (hfix : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  let r : α → α → Prop := fun x y ↦ f x = y
  have hrsymm : Std.Symm r := ⟨by
      intro x y hxy
      rw [← hxy]
      exact hinv x⟩
  have hrirr : Std.Irrefl r := ⟨hfix⟩
  let G : SimpleGraph α := ⟨r, hrsymm, hrirr⟩
  have hdegree (x : α) : G.degree x = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨f x, rfl, ?_⟩
    intro y hy
    change f x = y at hy
    exact Eq.symm hy
  have hcard : Fintype.card α = 2 * G.edgeFinset.card := by
    calc
      Fintype.card α = ∑ _x : α, 1 := by simp
      _ = ∑ x : α, G.degree x := by
        apply Finset.sum_congr rfl
        intro x _
        exact (hdegree x).symm
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  exact ⟨G.edgeFinset.card, by omega⟩

lemma SignedSequence.negate_ne_self_of_nonempty {N : ℕ} (s : SignedSequence N)
    (hne : s.1 ≠ []) : s.negate ≠ s := by
  intro h
  have hl : negateList s.1 = s.1 := congrArg Subtype.val h
  obtain ⟨a, l, hslist⟩ := List.exists_cons_of_ne_nil hne
  rw [hslist] at hl
  simp only [negateList, List.map_cons, List.cons.injEq] at hl
  exact Atom.negate_ne_self a hl.1

lemma SignedSequence.swapAdjacent_ne_self {N : ℕ} (s : SignedSequence N)
    (q : ℕ) (hq : q + 1 < s.1.length) : s.swapAdjacent q hq ≠ s := by
  intro h
  have hqleft : q < (s.swapAdjacent q hq).1.length := by simp; omega
  have hqright : q < s.1.length := by omega
  have hopt := congrArg (fun l : List (Atom N) ↦ l[q]?) (congrArg Subtype.val h)
  rw [List.getElem?_eq_getElem hqleft, List.getElem?_eq_getElem hqright] at hopt
  have helem : (s.swapAdjacent q hq).1[q]'hqleft = s.1[q]'hqright :=
    Option.some.inj hopt
  have hentry : s.1[q + 1] = s.1[q] := by
    simpa only [SignedSequence.coe_swapAdjacent,
      getElem_swapAdjacentList_left] using helem
  have hmapleft : q + 1 < (s.1.map Prod.fst).length := by simp; omega
  have hmapright : q < (s.1.map Prod.fst).length := by simp; omega
  have hfst : (s.1.map Prod.fst)[q + 1]'hmapleft =
      (s.1.map Prod.fst)[q]'hmapright := by
    simpa using congrArg Prod.fst hentry
  have hindex : q + 1 = q :=
    s.2.getElem_inj_iff.mp hfst
  omega

/-- At the zero boundary, change every sign. -/
def zeroPartner {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (hanti : Antipodal label)
    (hzeroUnique : ZeroUniqueMagnitude label) (p : ZeroBoundaryPorts label) :
    ZeroBoundaryPorts label := by
  let s := p.1.1.1
  have hs : Permissible label s := p.1.1.2
  have hne : s.1 ≠ [] := p.1.2.2.2
  let z : LabelIndex s := ⟨0, by simp⟩
  have hpz : p.1.2.1 = z := by
    apply Fin.ext
    exact p.2
  have hr : IsRedundant label s z := by
    rw [← hpz]
    exact p.1.2.2.1
  have he : IsExtra label s z := extra_zero_of_redundant hzeroUnique hr
  have ht : Permissible label s.negate :=
    permissible_negate_of_extra_zero hanti hs he
  let z' : LabelIndex s.negate := ⟨0, by simp⟩
  have he' : IsExtra label s.negate z' := extra_zero_negate hno hs he
  have hne' : s.negate.1 ≠ [] := by
    simpa [SignedSequence.coe_negate, negateList] using hne
  exact ⟨⟨⟨s.negate, ht⟩, ⟨z', Or.inl he', hne'⟩⟩, rfl⟩

lemma zeroPartner_involutive {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (hanti : Antipodal label)
    (hzeroUnique : ZeroUniqueMagnitude label) :
    Function.Involutive (zeroPartner hno hanti hzeroUnique) := by
  classical
  intro p
  let q := zeroPartner hno hanti hzeroUnique
    (zeroPartner hno hanti hzeroUnique p)
  change q = p
  have hseq : q.1.1.1 = p.1.1.1 := by
    simp [q, zeroPartner]
  rcases q with ⟨⟨qs, qi⟩, qzero⟩
  rcases p with ⟨⟨ps, pi⟩, pzero⟩
  change qs.1 = ps.1 at hseq
  have hbase : qs = ps := Subtype.ext hseq
  subst qs
  apply Subtype.ext
  change (⟨ps, qi⟩ : BoundaryPorts label) = ⟨ps, pi⟩
  congr 1
  apply Subtype.ext
  apply Fin.ext
  exact qzero.trans pzero.symm

lemma zeroPartner_ne_self {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (hanti : Antipodal label)
    (hzeroUnique : ZeroUniqueMagnitude label) (p : ZeroBoundaryPorts label) :
    zeroPartner hno hanti hzeroUnique p ≠ p := by
  intro hp
  have hseq := congrArg (fun q : ZeroBoundaryPorts label ↦ q.1.1.1) hp
  change p.1.1.1.negate = p.1.1.1 at hseq
  exact p.1.1.1.negate_ne_self_of_nonempty p.1.2.2.2 hseq

lemma even_card_zeroBoundaryPorts {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (hanti : Antipodal label)
    (hzeroUnique : ZeroUniqueMagnitude label) :
    Even (Fintype.card (ZeroBoundaryPorts label)) :=
  even_card_of_fixedPointFree_involution
    (zeroPartner hno hanti hzeroUnique)
    (zeroPartner_involutive hno hanti hzeroUnique)
    (zeroPartner_ne_self hno hanti hzeroUnique)

/-- At an interior redundant index, exchange the two entries straddling that
index. -/
def interiorPartner {N : ℕ} {label : SignVector N → Atom N}
    (p : InteriorBoundaryPorts label) : InteriorBoundaryPorts label := by
  let s := p.1.1.1
  have hs : Permissible label s := p.1.1.2
  have hne : s.1 ≠ [] := p.1.2.2.2
  let q := (p.1.2.1 : ℕ) - 1
  have hqsucc : q + 1 = (p.1.2.1 : ℕ) := by
    have hjpos : 0 < (p.1.2.1 : ℕ) := p.2.1
    dsimp only [q]
    omega
  have hq : q + 1 < s.1.length := hqsucc.trans_lt p.2.2
  let j : LabelIndex s := ⟨q + 1, by omega⟩
  have hpj : p.1.2.1 = j := by
    apply Fin.ext
    exact hqsucc.symm
  have hr : IsRedundant label s j := by
    rw [← hpj]
    exact p.1.2.2.1
  let t := s.swapAdjacent q hq
  have ht : Permissible label t := permissible_swap_redundant hs q hq hr
  let j' : LabelIndex t := ⟨q + 1, by simp [t]; omega⟩
  have hr' : IsRedundant label t j' := redundant_swap_redundant hs q hq hr
  have hne' : t.1 ≠ [] := by
    intro hnil
    have hlen : t.1.length = 0 := by simp [hnil]
    have : s.1.length = 0 := by simpa [t] using hlen
    exact hne (List.length_eq_zero_iff.mp this)
  exact ⟨⟨⟨t, ht⟩, ⟨j', hr', hne'⟩⟩, by
    constructor
    · change 0 < q + 1
      omega
    · change q + 1 < t.1.length
      simpa [t] using hq⟩

lemma interiorPartner_index {N : ℕ} {label : SignVector N → Atom N}
    (p : InteriorBoundaryPorts label) :
    ((interiorPartner p).1.2.1 : ℕ) = (p.1.2.1 : ℕ) := by
  have hjpos : 0 < (p.1.2.1 : ℕ) := p.2.1
  dsimp only [interiorPartner]
  omega

lemma interiorPartner_sequence {N : ℕ} {label : SignVector N → Atom N}
    (p : InteriorBoundaryPorts label) :
    (interiorPartner p).1.1.1 =
      p.1.1.1.swapAdjacent ((p.1.2.1 : ℕ) - 1) (by
        have hjpos : 0 < (p.1.2.1 : ℕ) := p.2.1
        have hjlt : (p.1.2.1 : ℕ) < p.1.1.1.1.length := p.2.2
        omega) := by
  rfl

lemma interiorPartner_involutive {N : ℕ} {label : SignVector N → Atom N} :
    Function.Involutive (interiorPartner (label := label)) := by
  classical
  intro p
  let q := interiorPartner (interiorPartner p)
  change q = p
  have hseq : q.1.1.1 = p.1.1.1 := by
    simp [q, interiorPartner_sequence, interiorPartner_index,
      SignedSequence.swapAdjacent_involutive]
  have hindex : (q.1.2.1 : ℕ) = (p.1.2.1 : ℕ) := by
    simp [q, interiorPartner_index]
  rcases q with ⟨⟨qs, qi⟩, qinterior⟩
  rcases p with ⟨⟨ps, pi⟩, pinterior⟩
  change qs.1 = ps.1 at hseq
  change (qi.1 : ℕ) = (pi.1 : ℕ) at hindex
  have hbase : qs = ps := Subtype.ext hseq
  subst qs
  apply Subtype.ext
  change (⟨ps, qi⟩ : BoundaryPorts label) = ⟨ps, pi⟩
  congr 1
  apply Subtype.ext
  apply Fin.ext
  exact hindex

lemma interiorPartner_ne_self {N : ℕ} {label : SignVector N → Atom N}
    (p : InteriorBoundaryPorts label) : interiorPartner p ≠ p := by
  intro hp
  have hseq := congrArg (fun q : InteriorBoundaryPorts label ↦ q.1.1.1) hp
  have hswap : p.1.1.1.swapAdjacent ((p.1.2.1 : ℕ) - 1) (by
      have hjpos : 0 < (p.1.2.1 : ℕ) := p.2.1
      have hjlt : (p.1.2.1 : ℕ) < p.1.1.1.1.length := p.2.2
      omega) = p.1.1.1 := (interiorPartner_sequence p).symm.trans hseq
  exact p.1.1.1.swapAdjacent_ne_self ((p.1.2.1 : ℕ) - 1) (by
    have hjpos : 0 < (p.1.2.1 : ℕ) := p.2.1
    have hjlt : (p.1.2.1 : ℕ) < p.1.1.1.1.length := p.2.2
    omega) hswap

lemma even_card_interiorBoundaryPorts {N : ℕ} {label : SignVector N → Atom N} :
    Even (Fintype.card (InteriorBoundaryPorts label)) :=
  even_card_of_fixedPointFree_involution interiorPartner
    interiorPartner_involutive interiorPartner_ne_self

lemma even_card_ports {N : ℕ} {label : SignVector N → Atom N}
    (hno : NoComplement label) (hanti : Antipodal label)
    (hzeroUnique : ZeroUniqueMagnitude label) :
    Even (Fintype.card (Ports label)) := by
  rcases even_card_zeroBoundaryPorts hno hanti hzeroUnique with ⟨z, hz⟩
  rcases even_card_interiorBoundaryPorts (label := label) with ⟨i, hi⟩
  have hdecomp := card_ports_decomposition label
  have helast := card_extra_eq_card_last hno
  refine ⟨Fintype.card (ExtraPorts label) + z + i, ?_⟩
  omega

/-- The finite octahedral Tucker lemma.  The label at zero need not be fresh:
under the negation of the conclusion, freshness follows from antipodality and
the fact that zero is below every consistent sign vector. -/
theorem finite_tucker {N : ℕ} (label : SignVector N → Atom N)
    (hanti : Antipodal label) :
    ∃ X Y : SignVector N,
      X.Consistent ∧ Y.Consistent ∧ X ≤ Y ∧
        label X = Atom.negate (label Y) := by
  by_contra h
  have hno : NoComplement label := by
    intro X Y hX hY hXY hcomp
    exact h ⟨X, Y, hX, hY, hXY, hcomp⟩
  have hzeroUnique : ZeroUniqueMagnitude label := by
    intro X hX hmag
    by_contra hXzero
    rcases Atom.eq_or_eq_negate_of_fst_eq hmag with heq | heq
    · have hantiX := hanti X hX hXzero
      have hcomp : label (.zero N) = Atom.negate (label X.negate) := by
        rw [hantiX, Atom.negate_negate, heq]
      exact hno (SignVector.zero_consistent N) (SignVector.consistent_negate hX)
        (by constructor <;> simp [SignVector.zero]) hcomp
    · have hcomp : label (.zero N) = Atom.negate (label X) := by
        rw [heq, Atom.negate_negate]
      exact hno (SignVector.zero_consistent N) hX
        (by constructor <;> simp [SignVector.zero]) hcomp
  exact (Nat.not_even_iff_odd.mpr (odd_card_ports label))
    (even_card_ports hno hanti hzeroUnique)

/-- The usual octahedral Tucker lemma on the deleted origin.  A labeling of
the nonzero `N`-dimensional sign vectors by only `N - 1` magnitudes has a
complementary comparable pair.  The proof embeds those magnitudes into the
first `N - 1` coordinates and reserves the final coordinate as a fresh label
for the origin, reducing the statement to `finite_tucker`. -/
theorem finite_tucker_nonzero {N : ℕ} (hN : 0 < N)
    (label : SignVector N → Atom (N - 1))
    (hanti : ∀ X : SignVector N, X.Consistent → X ≠ .zero N →
      label X.negate = Atom.negate (label X)) :
    ∃ X Y : SignVector N,
      X.Consistent ∧ Y.Consistent ∧ X ≠ .zero N ∧ Y ≠ .zero N ∧
        X ≤ Y ∧ label X = Atom.negate (label Y) := by
  let embed : Atom (N - 1) → Atom N := fun a ↦
    (⟨a.1, by have := a.1.isLt; omega⟩, a.2)
  let last : Fin N := ⟨N - 1, by omega⟩
  let lifted : SignVector N → Atom N := fun X ↦
    if h : X.Consistent ∧ X ≠ .zero N then embed (label X) else (last, false)
  have hliftAnti : Antipodal lifted := by
    intro X hX hXne
    have hnegCons : X.negate.Consistent := SignVector.consistent_negate hX
    have hnegNe : X.negate ≠ .zero N := by simpa using hXne
    change (if h : X.negate.Consistent ∧ X.negate ≠ .zero N then
        embed (label X.negate) else (last, false)) =
      Atom.negate (if h : X.Consistent ∧ X ≠ .zero N then
        embed (label X) else (last, false))
    rw [dif_pos (And.intro hnegCons hnegNe), dif_pos (And.intro hX hXne),
      hanti X hX hXne]
    rfl
  have hzeroUnique : ZeroUniqueMagnitude lifted := by
    intro X hX hmag
    by_contra hXne
    have hnon : X.Consistent ∧ X ≠ .zero N := ⟨hX, hXne⟩
    have hzero : ¬((SignVector.zero N).Consistent ∧
        SignVector.zero N ≠ .zero N) := by simp
    have hval := congrArg Fin.val hmag
    simp only [lifted, dif_pos hnon, dif_neg hzero] at hval
    dsimp only [embed, last] at hval
    have hlt := (label X).1.isLt
    omega
  obtain ⟨X, Y, hX, hY, hXY, hcomp⟩ := finite_tucker lifted hliftAnti
  have hXne : X ≠ .zero N := by
    intro hXzero
    subst X
    have hmag : (lifted Y).1 = (lifted (.zero N)).1 := by
      exact (congrArg Prod.fst hcomp).symm
    have hYzero := hzeroUnique Y hY hmag
    subst Y
    exact Atom.negate_ne_self (lifted (.zero N)) hcomp.symm
  have hYne : Y ≠ .zero N := by
    intro hYzero
    subst Y
    have hmag : (lifted X).1 = (lifted (.zero N)).1 := by
      simpa using congrArg Prod.fst hcomp
    exact hXne (hzeroUnique X hX hmag)
  have hliftX : lifted X = embed (label X) := by
    simp [lifted, hX, hXne]
  have hliftY : lifted Y = embed (label Y) := by
    simp [lifted, hY, hYne]
  have hemb : embed (label X) = Atom.negate (embed (label Y)) := by
    simpa [hliftX, hliftY] using hcomp
  have hindex : (label X).1 = (label Y).1 := by
    apply Fin.ext
    have h := congrArg (fun a : Atom N ↦ (a.1 : ℕ)) hemb
    simpa [embed, Atom.negate] using h
  have hsign : (label X).2 = !(label Y).2 := by
    have h := congrArg (fun a : Atom N ↦ a.2) hemb
    simpa [embed, Atom.negate] using h
  refine ⟨X, Y, hX, hY, hXne, hYne, hXY, ?_⟩
  exact Prod.ext hindex hsign

end

end Tucker

end

/-! ### Upstream module `ErdosProblems/Erdos921/StableKneser.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Stable Kneser graphs

This file develops the finite Schrijver construction used for the lower bound
in Erdős Problem 921.  The chromatic lower bound is derived from the finite
Tucker theorem proved in `Tucker.lean`.
-/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat

section

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A subset of `Fin N` is cyclically stable if it contains no two cyclically
consecutive elements. -/
def CyclicallyStable {N : ℕ} (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S,
    (i : ℕ) + 1 ≠ (j : ℕ) ∧ ¬((i : ℕ) = 0 ∧ (j : ℕ) + 1 = N)

/-- Vertices of the stable Kneser graph. -/
def StableSet (N r : ℕ) :=
  {S : Finset (Fin N) // S.card = r ∧ CyclicallyStable S}

instance (N r : ℕ) : Fintype (StableSet N r) :=
  Fintype.ofInjective (fun S : StableSet N r ↦ S.1) Subtype.val_injective

instance (N r : ℕ) : DecidableEq (StableSet N r) :=
  Classical.decEq _

/-- Schrijver's stable Kneser graph: two stable sets are adjacent exactly when
they are disjoint. -/
def stableKneser (N r : ℕ) : SimpleGraph (StableSet N r) where
  Adj S T := S ≠ T ∧ Disjoint S.1 T.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma stableKneser_adj {N r : ℕ} (hr : 0 < r) {S T : StableSet N r} :
    (stableKneser N r).Adj S T ↔ Disjoint S.1 T.1 := by
  change (S ≠ T ∧ Disjoint S.1 T.1) ↔ Disjoint S.1 T.1
  rw [and_iff_right_iff_imp]
  intro hdis hST
  subst T
  have hempty : S.1 = ∅ := (Finset.disjoint_self_iff_empty S.1).mp hdis
  have : r = 0 := by rw [← S.2.1, hempty]; simp
  omega

/-! ## Alternating subsequences of a sign vector -/

open Tucker

/-- The Boolean sign attached to a coordinate.  On a consistent sign vector
this is used only at coordinates in one of the two supports. -/
def signAt {N : ℕ} (X : SignVector N) (i : Fin N) : Bool :=
  decide (i ∈ X.pos)

/-- A strictly increasing list of nonzero coordinates whose signs alternate. -/
def IsAlternating {N : ℕ} (X : SignVector N) (l : List (Fin N)) : Prop :=
  l.Pairwise (· < ·) ∧
    (∀ i ∈ l, i ∈ X.pos ∨ i ∈ X.neg) ∧
    l.IsChain (fun i j ↦ signAt X i ≠ signAt X j)

def HasAlternation {N : ℕ} (X : SignVector N) (a : ℕ) : Prop :=
  ∃ l : List (Fin N), l.length = a ∧ IsAlternating X l

lemma hasAlternation_zero {N : ℕ} (X : SignVector N) : HasAlternation X 0 := by
  exact ⟨[], rfl, by simp [IsAlternating]⟩

lemma alternating_length_le {N : ℕ} {X : SignVector N} {l : List (Fin N)}
    (hl : IsAlternating X l) : l.length ≤ N := by
  have hnodup : l.Nodup := hl.1.imp fun hlt ↦ ne_of_lt hlt
  exact hnodup.length_le_card.trans_eq (Fintype.card_fin N)

/-- Maximum length of an alternating subsequence of the nonzero signs. -/
def alternation {N : ℕ} (X : SignVector N) : ℕ :=
  Nat.findGreatest (HasAlternation X) N

lemma alternation_le {N : ℕ} (X : SignVector N) : alternation X ≤ N :=
  Nat.findGreatest_le _

lemma hasAlternation_alternation {N : ℕ} (X : SignVector N) :
    HasAlternation X (alternation X) :=
  Nat.findGreatest_spec (Nat.zero_le N) (hasAlternation_zero X)

lemma le_alternation_of_hasAlternation {N a : ℕ} {X : SignVector N}
    (h : HasAlternation X a) : a ≤ alternation X := by
  apply Nat.le_findGreatest
  · obtain ⟨l, rfl, hl⟩ := h
    exact alternating_length_le hl
  · exact h

lemma signAt_eq_true_iff {N : ℕ} {X : SignVector N} {i : Fin N} :
    signAt X i = true ↔ i ∈ X.pos := by
  simp [signAt]

lemma signAt_eq_false_iff_of_mem {N : ℕ} {X : SignVector N} (hX : X.Consistent)
    {i : Fin N} (hi : i ∈ X.pos ∨ i ∈ X.neg) :
    signAt X i = false ↔ i ∈ X.neg := by
  rw [signAt]
  simp only [decide_eq_false_iff_not]
  constructor
  · intro hip
    exact hi.resolve_left hip
  · intro hin hip
    exact Finset.disjoint_left.mp hX hip hin

lemma signAt_eq_of_le {N : ℕ} {X Y : SignVector N}
    (hX : X.Consistent) (hY : Y.Consistent) (hXY : X ≤ Y)
    {i : Fin N} (hi : i ∈ X.pos ∨ i ∈ X.neg) : signAt X i = signAt Y i := by
  rcases hi with hip | hin
  · have hiY : i ∈ Y.pos := hXY.1 hip
    simp [signAt, hip, hiY]
  · have hiY : i ∈ Y.neg := hXY.2 hin
    have hiXpos : i ∉ X.pos := fun hip ↦ Finset.disjoint_left.mp hX hip hin
    have hiYpos : i ∉ Y.pos := fun hip ↦ Finset.disjoint_left.mp hY hip hiY
    simp [signAt, hiXpos, hiYpos]

lemma signAt_negate {N : ℕ} {X : SignVector N} (hX : X.Consistent)
    {i : Fin N} (hi : i ∈ X.pos ∨ i ∈ X.neg) :
    signAt X.negate i = !(signAt X i) := by
  rcases hi with hip | hin
  · have hin' : i ∉ X.neg := fun hin ↦ Finset.disjoint_left.mp hX hip hin
    simp [signAt, SignVector.negate, hip, hin']
  · have hip' : i ∉ X.pos := fun hip ↦ Finset.disjoint_left.mp hX hip hin
    simp [signAt, SignVector.negate, hip', hin]

lemma IsAlternating.mono {N : ℕ} {X Y : SignVector N} {l : List (Fin N)}
    (hX : X.Consistent) (hY : Y.Consistent) (hXY : X ≤ Y)
    (hl : IsAlternating X l) : IsAlternating Y l := by
  refine ⟨hl.1, ?_, ?_⟩
  · intro i hi
    rcases hl.2.1 i hi with hip | hin
    · exact Or.inl (hXY.1 hip)
    · exact Or.inr (hXY.2 hin)
  · apply hl.2.2.imp_of_mem_imp
    intro i j hi hj hij
    rw [← signAt_eq_of_le hX hY hXY (hl.2.1 i hi),
      ← signAt_eq_of_le hX hY hXY (hl.2.1 j hj)]
    exact hij

lemma IsAlternating.negate {N : ℕ} {X : SignVector N} {l : List (Fin N)}
    (hX : X.Consistent) (hl : IsAlternating X l) : IsAlternating X.negate l := by
  refine ⟨hl.1, ?_, ?_⟩
  · intro i hi
    rcases hl.2.1 i hi with hip | hin
    · exact Or.inr hip
    · exact Or.inl hin
  · apply hl.2.2.imp_of_mem_imp
    intro i j hi hj hij
    rw [signAt_negate hX (hl.2.1 i hi), signAt_negate hX (hl.2.1 j hj)]
    simpa using hij

lemma HasAlternation.mono {N a : ℕ} {X Y : SignVector N}
    (hX : X.Consistent) (hY : Y.Consistent) (hXY : X ≤ Y)
    (h : HasAlternation X a) : HasAlternation Y a := by
  obtain ⟨l, hl, halt⟩ := h
  exact ⟨l, hl, halt.mono hX hY hXY⟩

lemma HasAlternation.negate {N a : ℕ} {X : SignVector N}
    (hX : X.Consistent) (h : HasAlternation X a) : HasAlternation X.negate a := by
  obtain ⟨l, hl, halt⟩ := h
  exact ⟨l, hl, halt.negate hX⟩

lemma alternation_mono {N : ℕ} {X Y : SignVector N}
    (hX : X.Consistent) (hY : Y.Consistent) (hXY : X ≤ Y) :
    alternation X ≤ alternation Y := by
  apply le_alternation_of_hasAlternation
  exact (hasAlternation_alternation X).mono hX hY hXY

lemma alternation_negate {N : ℕ} {X : SignVector N} (hX : X.Consistent) :
    alternation X.negate = alternation X := by
  apply le_antisymm
  · apply le_alternation_of_hasAlternation
    have h := (hasAlternation_alternation X.negate).negate
      (SignVector.consistent_negate hX)
    simpa using h
  · apply le_alternation_of_hasAlternation
    exact (hasAlternation_alternation X).negate hX

lemma alternation_pos_of_ne_zero {N : ℕ} {X : SignVector N}
    (_hX : X.Consistent) (hne : X ≠ .zero N) : 0 < alternation X := by
  have hsupp : X.pos.Nonempty ∨ X.neg.Nonempty := by
    by_contra h
    push Not at h
    apply hne
    ext i <;> simp [SignVector.zero, h.1, h.2]
  rcases hsupp with hp | hn
  · obtain ⟨i, hi⟩ := hp
    have hAlt : HasAlternation X 1 := by
      refine ⟨[i], by simp, ?_⟩
      simp [IsAlternating, hi]
    exact Nat.zero_lt_of_lt (le_alternation_of_hasAlternation hAlt)
  · obtain ⟨i, hi⟩ := hn
    have hAlt : HasAlternation X 1 := by
      refine ⟨[i], by simp, ?_⟩
      simp [IsAlternating, hi]
    exact Nat.zero_lt_of_lt (le_alternation_of_hasAlternation hAlt)

def signSupport {N : ℕ} (X : SignVector N) : Finset (Fin N) :=
  X.pos ∪ X.neg

lemma mem_signSupport {N : ℕ} {X : SignVector N} {i : Fin N} :
    i ∈ signSupport X ↔ i ∈ X.pos ∨ i ∈ X.neg := by
  simp [signSupport]

lemma signSupport_nonempty_of_ne_zero {N : ℕ} {X : SignVector N}
    (hne : X ≠ .zero N) : (signSupport X).Nonempty := by
  by_contra h
  have hs : signSupport X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hp : X.pos = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨i, hi⟩
    have : i ∈ signSupport X := mem_signSupport.mpr (Or.inl hi)
    simp [hs] at this
  have hn : X.neg = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨i, hi⟩
    have : i ∈ signSupport X := mem_signSupport.mpr (Or.inr hi)
    simp [hs] at this
  apply hne
  ext i <;> simp [SignVector.zero, hp, hn]

def firstCoord {N : ℕ} (X : SignVector N) (h : (signSupport X).Nonempty) : Fin N :=
  (signSupport X).min' h

def firstSign {N : ℕ} (X : SignVector N) (h : (signSupport X).Nonempty) : Bool :=
  signAt X (firstCoord X h)

lemma firstCoord_mem {N : ℕ} (X : SignVector N) (h : (signSupport X).Nonempty) :
    firstCoord X h ∈ signSupport X := Finset.min'_mem _ _

lemma firstCoord_le_of_mem {N : ℕ} (X : SignVector N)
    (h : (signSupport X).Nonempty) {i : Fin N} (hi : i ∈ signSupport X) :
    firstCoord X h ≤ i := Finset.min'_le _ _ hi

lemma IsAlternating.cons_of_lt {N : ℕ} {X : SignVector N}
    {i a : Fin N} {t : List (Fin N)} (hi : i ∈ signSupport X) (hia : i < a)
    (hsign : signAt X i ≠ signAt X a) (hl : IsAlternating X (a :: t)) :
    IsAlternating X (i :: a :: t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, hl.1⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hia
    · exact hia.trans ((List.pairwise_cons.mp hl.1).1 b hb)
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact mem_signSupport.mp hi
    · exact hl.2.1 b (List.mem_cons.mpr hb)
  · exact hl.2.2.cons_of_ne_nil (by simp) hsign

lemma maximal_alternating_head_sign {N : ℕ} {X : SignVector N}
    (hX : X.Consistent) (hne : X ≠ .zero N) {l : List (Fin N)}
    (hlen : l.length = alternation X) (hl : IsAlternating X l) :
    l ≠ [] ∧ signAt X (l.head (by
      intro hnil
      subst l
      simp only [List.length_nil] at hlen
      have := alternation_pos_of_ne_zero hX hne
      omega)) = firstSign X (signSupport_nonempty_of_ne_zero hne) := by
  have haltpos := alternation_pos_of_ne_zero hX hne
  have hlnil : l ≠ [] := by
    intro hnil
    subst l
    simp only [List.length_nil] at hlen
    omega
  refine ⟨hlnil, ?_⟩
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hlnil
  let hsupp := signSupport_nonempty_of_ne_zero hne
  let m := firstCoord X hsupp
  have hma : m ≤ a := firstCoord_le_of_mem X hsupp
    (mem_signSupport.mpr (hl.2.1 a (by simp)))
  by_contra hsign
  have hmal : m < a := by
    exact lt_of_le_of_ne hma (fun hmaeq ↦ hsign (by simp [firstSign, m, hmaeq]))
  have hnew : IsAlternating X (m :: a :: t) := by
    apply IsAlternating.cons_of_lt (firstCoord_mem X hsupp) hmal
    · simpa [firstSign, m] using Ne.symm hsign
    · exact hl
  have hhas : HasAlternation X ((a :: t).length + 1) := by
    exact ⟨m :: a :: t, by simp, hnew⟩
  have hle := le_alternation_of_hasAlternation hhas
  rw [← hlen] at hle
  omega

@[simp] lemma signSupport_negate {N : ℕ} (X : SignVector N) :
    signSupport X.negate = signSupport X := by
  simp [signSupport, SignVector.negate, Finset.union_comm]

lemma firstSign_negate {N : ℕ} {X : SignVector N} (hX : X.Consistent)
    (h : (signSupport X).Nonempty) (h' : (signSupport X.negate).Nonempty) :
    firstSign X.negate h' = !(firstSign X h) := by
  have hcoord : firstCoord X.negate h' = firstCoord X h := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by
        simpa using firstCoord_mem X h)
    · exact Finset.min'_le _ _ (by
        simpa using firstCoord_mem X.negate h')
  unfold firstSign
  rw [hcoord]
  exact signAt_negate hX (mem_signSupport.mp (firstCoord_mem X h))

lemma ne_zero_of_le_of_ne_zero {N : ℕ} {X Y : SignVector N}
    (hXY : X ≤ Y) (hX : X ≠ .zero N) : Y ≠ .zero N := by
  intro hY
  apply hX
  ext i
  · constructor
    · intro hi
      have := hXY.1 hi
      simp [hY, SignVector.zero] at this
    · simp [SignVector.zero]
  · constructor
    · intro hi
      have := hXY.2 hi
      simp [hY, SignVector.zero] at this
    · simp [SignVector.zero]

lemma firstSign_eq_of_le_of_alternation_eq {N : ℕ} {X Y : SignVector N}
    (hX : X.Consistent) (hY : Y.Consistent) (hXY : X ≤ Y)
    (hXne : X ≠ .zero N) (halt : alternation X = alternation Y) :
    firstSign X (signSupport_nonempty_of_ne_zero hXne) =
      firstSign Y (signSupport_nonempty_of_ne_zero
        (ne_zero_of_le_of_ne_zero hXY hXne)) := by
  obtain ⟨l, hlen, hl⟩ := hasAlternation_alternation X
  have hheadX := (maximal_alternating_head_sign hX hXne hlen hl).2
  have hlY := hl.mono hX hY hXY
  have hYne := ne_zero_of_le_of_ne_zero hXY hXne
  have hheadY :=
    (maximal_alternating_head_sign hY hYne (hlen.trans halt) hlY).2
  have hlnil := (maximal_alternating_head_sign hX hXne hlen hl).1
  have hmem : l.head hlnil ∈ X.pos ∨ l.head hlnil ∈ X.neg :=
    hl.2.1 _ (List.head_mem hlnil)
  calc
    firstSign X (signSupport_nonempty_of_ne_zero hXne) =
        signAt X (l.head hlnil) := hheadX.symm
    _ = signAt Y (l.head hlnil) := signAt_eq_of_le hX hY hXY hmem
    _ = firstSign Y (signSupport_nonempty_of_ne_zero hYne) := hheadY

lemma bool_even_chain_filter_lengths (r : ℕ) {l : List Bool}
    (hchain : l.IsChain (· ≠ ·)) (hlen : l.length = 2 * r) :
    (l.filter (· = true)).length = r ∧
      (l.filter (· = false)).length = r := by
  induction r generalizing l with
  | zero =>
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      simp
  | succ r ih =>
      cases l with
      | nil => simp at hlen
      | cons b l =>
          cases l with
          | nil => simp at hlen; omega
          | cons c t =>
              have hbc : b ≠ c := hchain.rel
              have hrest : t.IsChain (· ≠ ·) := hchain.tail.tail
              have hlenrest : t.length = 2 * r := by simp at hlen; omega
              have hcounts := ih hrest hlenrest
              cases b <;> cases c <;> simp_all

lemma bool_even_chain_head_ne_last (r : ℕ) {l : List Bool}
    (hr : 0 < r) (hchain : l.IsChain (· ≠ ·)) (hlen : l.length = 2 * r) :
    l.head (by intro h; subst l; simp only [List.length_nil] at hlen; omega) ≠
      l.getLast (by intro h; subst l; simp only [List.length_nil] at hlen; omega) := by
  induction r using Nat.strong_induction_on generalizing l with
  | h r ih =>
      cases r with
      | zero => omega
      | succ r =>
          cases l with
          | nil => simp at hlen
          | cons b l =>
              cases l with
              | nil => simp at hlen; omega
              | cons c t =>
                  have hbc : b ≠ c := hchain.rel
                  by_cases hr0 : r = 0
                  · subst r
                    have ht : t = [] := by simpa using hlen
                    subst t
                    simpa using hbc
                  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
                    have htlen : t.length = 2 * r := by simp at hlen; omega
                    have htne : t ≠ [] := by
                      intro ht
                      subst t
                      simp at htlen
                      omega
                    obtain ⟨d, u, rfl⟩ := List.exists_cons_of_ne_nil htne
                    have hcd : c ≠ d := hchain.tail.rel
                    have hbd : b = d := by
                      cases b <;> cases c <;> cases d <;> simp_all
                    have htailchain : (d :: u).IsChain (· ≠ ·) := hchain.tail.tail
                    have htail := ih r (by omega) hrpos htailchain htlen
                    simpa [hbd] using htail

lemma sign_ne_of_consecutive_mem_sorted {N : ℕ} {X : SignVector N}
    {l : List (Fin N)} (hsorted : l.Pairwise (· < ·))
    (hchain : l.IsChain fun i j ↦ signAt X i ≠ signAt X j)
    {i j : Fin N} (hi : i ∈ l) (hj : j ∈ l) (hsucc : (i : ℕ) + 1 = (j : ℕ)) :
    signAt X i ≠ signAt X j := by
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp hi
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hj
  have hpqne : p ≠ q := by
    intro hpq
    subst q
    have hij : i = j := hp.symm.trans hq
    have := congrArg Fin.val hij
    omega
  have hpq : p < q := by
    rcases lt_or_gt_of_ne hpqne with hpq | hqp
    · exact hpq
    · have hji : j < i := by
        calc
          j = l.get q := hq.symm
          _ < l.get p := hsorted.rel_get_of_lt hqp
          _ = i := hp
      omega
  have hqval : (q : ℕ) = (p : ℕ) + 1 := by
    by_contra hne
    have hgap : (p : ℕ) + 1 < (q : ℕ) := by omega
    let u : Fin l.length :=
      ⟨(p : ℕ) + 1, hgap.trans q.isLt⟩
    have hpu : i < l.get u := by
      calc
        i = l.get p := hp.symm
        _ < l.get u := hsorted.rel_get_of_lt (show p < u by
          change (p : ℕ) < (u : ℕ)
          dsimp only [u]
          omega)
    have huq : l.get u < j := by
      calc
        l.get u < l.get q := hsorted.rel_get_of_lt (show u < q by
          change (u : ℕ) < (q : ℕ)
          dsimp only [u]
          exact hgap)
        _ = j := hq
    omega
  have hc := (List.isChain_iff_getElem.mp hchain) (p : ℕ) (by omega)
  have hp' : l[(p : ℕ)] = i := by simpa using hp
  have hq' : l[(p : ℕ) + 1] = j := by
    have : l[(q : ℕ)] = j := by simpa using hq
    simpa [hqval] using this
  simpa [hp', hq'] using hc

lemma sign_ne_of_wrap_mem_sorted_even {N r : ℕ} {X : SignVector N}
    {l : List (Fin N)} (hr : 0 < r) (hsorted : l.Pairwise (· < ·))
    (hchain : l.IsChain fun i j ↦ signAt X i ≠ signAt X j)
    (hlen : l.length = 2 * r) {i j : Fin N} (hi : i ∈ l) (hj : j ∈ l)
    (hi0 : (i : ℕ) = 0) (hjlast : (j : ℕ) + 1 = N) :
    signAt X i ≠ signAt X j := by
  have hnodup : l.Nodup := hsorted.imp fun hlt ↦ ne_of_lt hlt
  have hN : l.length ≤ N := by
    simpa using hnodup.length_le_card
  have hij : i < j := by
    change (i : ℕ) < (j : ℕ)
    omega
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp hi
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hj
  have hpq : p < q := by
    by_contra hpqn
    have hqp : q ≤ p := le_of_not_gt hpqn
    rcases hqp.eq_or_lt with hqp | hqp
    · have hij' : i = j := hp.symm.trans (hqp ▸ hq)
      exact (ne_of_lt hij) hij'
    · have hji : j < i := by
        calc
          j = l.get q := hq.symm
          _ < l.get p := hsorted.rel_get_of_lt hqp
          _ = i := hp
      exact (not_lt_of_ge (le_of_lt hij)) hji
  have hpzero : (p : ℕ) = 0 := by
    by_contra hp0
    let z : Fin l.length := ⟨0, by omega⟩
    have hzi : l.get z < i := by
      calc
        l.get z < l.get p := hsorted.rel_get_of_lt (show z < p by
          change (z : ℕ) < (p : ℕ)
          simp [z]
          omega)
        _ = i := hp
    omega
  have hqlast : (q : ℕ) + 1 = l.length := by
    by_contra hql
    have hqlt : (q : ℕ) + 1 < l.length := by omega
    let z : Fin l.length := ⟨(q : ℕ) + 1, hqlt⟩
    have hjz : j < l.get z := by
      calc
        j = l.get q := hq.symm
        _ < l.get z := hsorted.rel_get_of_lt (show q < z by
          change (q : ℕ) < (z : ℕ)
          simp [z])
    have hzlt : (l.get z : ℕ) < N := (l.get z).isLt
    omega
  have hlnil : l ≠ [] := by
    intro hnil
    subst l
    simp at hlen
    omega
  have hhead : l.head hlnil = i := by
    rw [List.head_eq_getElem]
    have hp' : l[(p : ℕ)] = i := by simpa using hp
    simpa [hpzero] using hp'
  have hlast : l.getLast hlnil = j := by
    rw [List.getLast_eq_getElem]
    have hq' : l[(q : ℕ)] = j := by simpa using hq
    have hqsub : (q : ℕ) = l.length - 1 := by omega
    simpa [hqsub] using hq'
  let signs := l.map (signAt X)
  have hsignChain : signs.IsChain (· ≠ ·) := by
    apply List.isChain_map_of_isChain (signAt X) (fun _ _ h ↦ h)
    exact hchain
  have hsignLen : signs.length = 2 * r := by simpa [signs] using hlen
  have hend := bool_even_chain_head_ne_last r hr hsignChain hsignLen
  have hend' : signAt X (l.head hlnil) ≠ signAt X (l.getLast hlnil) := by
    simpa [signs] using hend
  simpa [hhead, hlast] using hend'

def signClass {N : ℕ} (X : SignVector N) (l : List (Fin N)) (b : Bool) :
    Finset (Fin N) :=
  (l.filter fun i ↦ signAt X i = b).toFinset

lemma mem_signClass {N : ℕ} {X : SignVector N} {l : List (Fin N)}
    {b : Bool} {i : Fin N} :
    i ∈ signClass X l b ↔ i ∈ l ∧ signAt X i = b := by
  simp [signClass]

lemma signClass_card {N r : ℕ} {X : SignVector N} {l : List (Fin N)}
    (hl : IsAlternating X l) (hlen : l.length = 2 * r) (b : Bool) :
    (signClass X l b).card = r := by
  have hnodup : l.Nodup := hl.1.imp fun hlt ↦ ne_of_lt hlt
  have hfilterNodup : (l.filter fun i ↦ signAt X i = b).Nodup :=
    hnodup.filter _
  rw [signClass, List.toFinset_card_of_nodup hfilterNodup]
  let signs := l.map (signAt X)
  have hsignChain : signs.IsChain (· ≠ ·) := by
    apply List.isChain_map_of_isChain (signAt X) (fun _ _ h ↦ h)
    exact hl.2.2
  have hsignLen : signs.length = 2 * r := by simpa [signs] using hlen
  have hcounts := bool_even_chain_filter_lengths r hsignChain hsignLen
  cases b
  · have h := hcounts.2
    rw [List.filter_map] at h
    simpa [signs, Function.comp_def] using h
  · have h := hcounts.1
    rw [List.filter_map] at h
    simpa [signs, Function.comp_def] using h

lemma signClass_cyclicallyStable {N r : ℕ} {X : SignVector N}
    {l : List (Fin N)} (hr : 0 < r) (hl : IsAlternating X l)
    (hlen : l.length = 2 * r) (b : Bool) : CyclicallyStable (signClass X l b) := by
  intro i hi j hj
  obtain ⟨hil, hib⟩ := mem_signClass.mp hi
  obtain ⟨hjl, hjb⟩ := mem_signClass.mp hj
  constructor
  · intro hsucc
    exact sign_ne_of_consecutive_mem_sorted hl.1 hl.2.2 hil hjl hsucc
      (hib.trans hjb.symm)
  · rintro ⟨hi0, hjlast⟩
    exact sign_ne_of_wrap_mem_sorted_even hr hl.1 hl.2.2 hlen hil hjl hi0 hjlast
      (hib.trans hjb.symm)

lemma signClass_subset_support {N : ℕ} {X : SignVector N} (hX : X.Consistent)
    {l : List (Fin N)} (hl : IsAlternating X l) (b : Bool) :
    signClass X l b ⊆ if b then X.pos else X.neg := by
  intro i hi
  obtain ⟨hil, hib⟩ := mem_signClass.mp hi
  have himem := hl.2.1 i hil
  cases b
  · simp only [Bool.false_eq]
    exact (signAt_eq_false_iff_of_mem hX himem).mp hib
  · simp only [↓reduceIte]
    exact signAt_eq_true_iff.mp hib

lemma stableSets_of_alternation {N r : ℕ} {X : SignVector N}
    (hX : X.Consistent) (hr : 0 < r) (halt : 2 * r ≤ alternation X) :
    (∃ S : StableSet N r, S.1 ⊆ X.pos) ∧
      ∃ T : StableSet N r, T.1 ⊆ X.neg := by
  obtain ⟨l, hlen, hl⟩ := hasAlternation_alternation X
  let u := l.take (2 * r)
  have hulength : u.length = 2 * r := by
    simp [u, List.length_take, hlen, Nat.min_eq_left halt]
  have hu : IsAlternating X u := by
    refine ⟨hl.1.take, ?_, hl.2.2.take _⟩
    intro i hi
    exact hl.2.1 i (List.mem_of_mem_take hi)
  let P := signClass X u true
  let M := signClass X u false
  have hPcard : P.card = r := signClass_card hu hulength true
  have hMcard : M.card = r := signClass_card hu hulength false
  have hPstable : CyclicallyStable P := signClass_cyclicallyStable hr hu hulength true
  have hMstable : CyclicallyStable M := signClass_cyclicallyStable hr hu hulength false
  refine ⟨⟨⟨P, hPcard, hPstable⟩, ?_⟩, ⟨⟨M, hMcard, hMstable⟩, ?_⟩⟩
  · simpa [P] using signClass_subset_support hX hu true
  · simpa [M] using signClass_subset_support hX hu false

/-! ## The Schrijver--Tucker labeling -/

/-- Stable vertices contained in the positive (`true`) or negative (`false`)
support of a sign vector. -/
def sideVertices {N r : ℕ} (X : SignVector N) (b : Bool) :
    Finset (StableSet N r) :=
  Finset.univ.filter fun S ↦ S.1 ⊆ if b then X.pos else X.neg

lemma mem_sideVertices {N r : ℕ} {X : SignVector N} {b : Bool}
    {S : StableSet N r} :
    S ∈ sideVertices X b ↔ S.1 ⊆ if b then X.pos else X.neg := by
  simp [sideVertices]

@[simp]
lemma sideVertices_negate {N r : ℕ} (X : SignVector N) (b : Bool) :
    sideVertices (r := r) X.negate b = sideVertices X (!b) := by
  cases b <;> ext S <;> simp [sideVertices, SignVector.negate]

/-- The set of colors used on stable vertices lying in one signed support. -/
def sideColors {N r c : ℕ} (C : (stableKneser N r).Coloring (Fin c))
    (X : SignVector N) (b : Bool) : Finset ℕ :=
  (sideVertices (r := r) X b).image fun S ↦ (C S : ℕ)

@[simp]
lemma sideColors_negate {N r c : ℕ}
    (C : (stableKneser N r).Coloring (Fin c)) (X : SignVector N) (b : Bool) :
    sideColors C X.negate b = sideColors C X (!b) := by
  simp [sideColors]

/-- Least color used on one side, with default value zero when that side has
no stable vertex.  The default is harmless and makes the labeling total even
on inconsistent ambient sign vectors. -/
def sideColorMin {N r c : ℕ} (C : (stableKneser N r).Coloring (Fin c))
    (X : SignVector N) (b : Bool) : ℕ :=
  if h : (sideColors C X b).Nonempty then (sideColors C X b).min' h else 0

@[simp]
lemma sideColorMin_negate {N r c : ℕ}
    (C : (stableKneser N r).Coloring (Fin c)) (X : SignVector N) (b : Bool) :
    sideColorMin C X.negate b = sideColorMin C X (!b) := by
  simp only [sideColorMin, sideColors_negate]

lemma exists_sideVertex_color_eq_min {N r c : ℕ}
    (C : (stableKneser N r).Coloring (Fin c)) {X : SignVector N} {b : Bool}
    (hside : (sideVertices (r := r) X b).Nonempty) :
    ∃ S : StableSet N r,
      S ∈ sideVertices X b ∧ (C S : ℕ) = sideColorMin C X b := by
  have hcolors : (sideColors C X b).Nonempty := by
    exact hside.image fun S ↦ (C S : ℕ)
  have hmem : (sideColors C X b).min' hcolors ∈ sideColors C X b :=
    Finset.min'_mem _ _
  change (sideColors C X b).min' hcolors ∈
    (sideVertices (r := r) X b).image (fun S ↦ (C S : ℕ)) at hmem
  obtain ⟨S, hS, hcolor⟩ := Finset.mem_image.mp hmem
  refine ⟨S, hS, ?_⟩
  simpa [sideColorMin, hcolors] using hcolor

lemma sideColorMin_lt {N r c : ℕ} (hc : 0 < c)
    (C : (stableKneser N r).Coloring (Fin c)) (X : SignVector N) (b : Bool) :
    sideColorMin C X b < c := by
  by_cases hcolors : (sideColors C X b).Nonempty
  · have hmem := Finset.min'_mem (sideColors C X b) hcolors
    obtain ⟨S, -, hval⟩ := Finset.mem_image.mp hmem
    rw [sideColorMin, dif_pos hcolors]
    rw [← hval]
    exact (C S).isLt
  · simp [sideColorMin, hcolors, hc]

lemma sideColorMin_ne {N r c : ℕ} (hr : 0 < r)
    (C : (stableKneser N r).Coloring (Fin c)) {X : SignVector N}
    (hX : X.Consistent) (halt : 2 * r ≤ alternation X) :
    sideColorMin C X true ≠ sideColorMin C X false := by
  obtain ⟨⟨S, hSsub⟩, ⟨T, hTsub⟩⟩ := stableSets_of_alternation hX hr halt
  have hSmem : S ∈ sideVertices X true := by
    simpa [mem_sideVertices] using hSsub
  have hTmem : T ∈ sideVertices X false := by
    simpa [mem_sideVertices] using hTsub
  obtain ⟨S', hS'mem, hS'color⟩ :=
    exists_sideVertex_color_eq_min C (X := X) (b := true) ⟨S, hSmem⟩
  obtain ⟨T', hT'mem, hT'color⟩ :=
    exists_sideVertex_color_eq_min C (X := X) (b := false) ⟨T, hTmem⟩
  have hS'sub : S'.1 ⊆ X.pos := by
    exact (mem_sideVertices (X := X) (b := true)).mp hS'mem
  have hT'sub : T'.1 ⊆ X.neg := by
    exact (mem_sideVertices (X := X) (b := false)).mp hT'mem
  have hdis : Disjoint S'.1 T'.1 := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    exact Finset.disjoint_left.mp hX (hS'sub hiS) (hT'sub hiT)
  intro hmin
  have hcolor : C S' = C T' := by
    apply Fin.ext
    exact hS'color.trans (hmin.trans hT'color.symm)
  exact C.valid ((stableKneser_adj hr).mpr hdis) hcolor

lemma sideVertices_nonempty_of_alternation {N r : ℕ} (hr : 0 < r)
    {X : SignVector N} (hX : X.Consistent) (halt : 2 * r ≤ alternation X)
    (b : Bool) : (sideVertices (r := r) X b).Nonempty := by
  obtain ⟨⟨P, hP⟩, ⟨M, hM⟩⟩ := stableSets_of_alternation hX hr halt
  cases b
  · exact ⟨M, mem_sideVertices.mpr (by simpa using hM)⟩
  · exact ⟨P, mem_sideVertices.mpr (by simpa using hP)⟩

/-- The side with the larger of the two least colors. -/
def preferredSide {N r c : ℕ} (C : (stableKneser N r).Coloring (Fin c))
    (X : SignVector N) : Bool :=
  decide (sideColorMin C X false < sideColorMin C X true)

lemma sideColorMin_preferredSide_eq_max {N r c : ℕ}
    (C : (stableKneser N r).Coloring (Fin c)) {X : SignVector N}
    (hne : sideColorMin C X true ≠ sideColorMin C X false) :
    sideColorMin C X (preferredSide C X) =
      max (sideColorMin C X true) (sideColorMin C X false) := by
  rcases lt_or_gt_of_ne hne with hpm | hmp
  · have hnmp : ¬sideColorMin C X false < sideColorMin C X true :=
      not_lt_of_ge hpm.le
    simp [preferredSide, hnmp, max_eq_right hpm.le]
  · simp [preferredSide, hmp, max_eq_left hmp.le]

lemma disjoint_opposite_sides_of_le {N : ℕ} {X Y : SignVector N}
    (hY : Y.Consistent) (hXY : X ≤ Y) (b : Bool) :
    Disjoint (if b then X.pos else X.neg)
      (if !b then Y.pos else Y.neg) := by
  cases b
  · simp only [Bool.false_eq, Bool.not_false, ↓reduceIte]
    exact hY.symm.mono hXY.2 fun _ h ↦ h
  · simp only [Bool.not_true, ↓reduceIte]
    exact hY.mono hXY.1 fun _ h ↦ h

/-- The signed label used in Schrijver's Tucker argument.  Low-alternation
vectors use magnitudes `0, ..., 2r-2`.  In the high-alternation case the
larger of the two distinct side minima is positive, so the magnitudes
`2r-1, ..., 2r+d-2` suffice.  Altogether this uses only `2r+d-1`
magnitudes, exactly the range of the deleted-origin Tucker lemma. -/
def schrijverLabel {r d : ℕ} (hr : 0 < r)
    (C : (stableKneser (2 * r + d) r).Coloring (Fin (d + 1)))
    (X : SignVector (2 * r + d)) : Atom (2 * r + d - 1) :=
  if hX : X = .zero (2 * r + d) then
    (⟨0, by omega⟩, false)
  else if hlow : alternation X < 2 * r then
    (⟨alternation X - 1, by omega⟩,
      firstSign X (signSupport_nonempty_of_ne_zero hX))
  else
    (⟨2 * r - 2 + max (sideColorMin C X true) (sideColorMin C X false), by
        have hp := sideColorMin_lt (by omega : 0 < d + 1) C X true
        have hm := sideColorMin_lt (by omega : 0 < d + 1) C X false
        have hmax : max (sideColorMin C X true) (sideColorMin C X false) < d + 1 :=
          (max_lt_iff).mpr ⟨hp, hm⟩
        omega⟩,
      preferredSide C X)

lemma schrijverLabel_antipodal {r d : ℕ} (hr : 0 < r)
    (C : (stableKneser (2 * r + d) r).Coloring (Fin (d + 1))) :
    ∀ X : SignVector (2 * r + d), X.Consistent → X ≠ .zero (2 * r + d) →
      schrijverLabel hr C X.negate = Atom.negate (schrijverLabel hr C X) := by
  intro X hX hXne
  have hnegne : X.negate ≠ .zero (2 * r + d) := by
    simpa using hXne
  have halt : alternation X.negate = alternation X := alternation_negate hX
  by_cases hlow : alternation X < 2 * r
  · simp only [schrijverLabel, hXne, hnegne, ↓reduceDIte, hlow, halt,
      Atom.negate]
    congr 1
    exact firstSign_negate hX _ _
  · have hhigh : 2 * r ≤ alternation X := by omega
    have hmins := sideColorMin_ne hr C hX hhigh
    simp only [schrijverLabel, hXne, hnegne, ↓reduceDIte, hlow, halt,
      preferredSide, sideColorMin_negate, Bool.not_true, Bool.not_false, Atom.negate]
    congr 1
    · simp [Nat.max_comm]
    · let p := sideColorMin C X true
      let m := sideColorMin C X false
      have hpm : p ≠ m := hmins
      change decide (p < m) = !(decide (m < p))
      rcases lt_or_gt_of_ne hpm with hlt | hgt
      · simp [hlt, not_lt_of_ge hlt.le]
      · simp [hgt, not_lt_of_ge hgt.le]

/-- Schrijver's lower bound in the parameterization used for Problem 921:
the stable Kneser graph on `2r+d` points is not colorable with `d+1`
colors. -/
theorem stableKneser_not_colorable {r d : ℕ} (hr : 0 < r) :
    ¬(stableKneser (2 * r + d) r).Colorable (d + 1) := by
  rintro ⟨C⟩
  obtain ⟨X, Y, hX, hY, hXne, hYne, hXY, hcomp⟩ :=
    finite_tucker_nonzero (by omega : 0 < 2 * r + d)
      (schrijverLabel hr C) (schrijverLabel_antipodal hr C)
  have hmono : alternation X ≤ alternation Y := alternation_mono hX hY hXY
  by_cases hXlow : alternation X < 2 * r
  · by_cases hYlow : alternation Y < 2 * r
    · have hmag := congrArg
        (fun a : Atom (2 * r + d - 1) ↦ (a.1 : ℕ)) hcomp
      simp only [schrijverLabel, hXne, hYne, ↓reduceDIte, hXlow, hYlow,
        Atom.negate] at hmag
      have hXpos := alternation_pos_of_ne_zero hX hXne
      have halt : alternation X = alternation Y := by omega
      have hfirst := firstSign_eq_of_le_of_alternation_eq hX hY hXY hXne halt
      have hsign := congrArg (fun a : Atom (2 * r + d - 1) ↦ a.2) hcomp
      simp only [schrijverLabel, hXne, hYne, ↓reduceDIte, hXlow, hYlow,
        Atom.negate] at hsign
      rw [hfirst] at hsign
      cases firstSign Y
          (signSupport_nonempty_of_ne_zero (ne_zero_of_le_of_ne_zero hXY hXne)) <;>
        simp at hsign
    · have hYhigh : 2 * r ≤ alternation Y := by omega
      have hminsY := sideColorMin_ne hr C hY hYhigh
      have hmaxpos : 0 < max (sideColorMin C Y true) (sideColorMin C Y false) := by
        rcases lt_or_gt_of_ne hminsY with hlt | hgt
        · rw [max_eq_right hlt.le]
          omega
        · rw [max_eq_left hgt.le]
          omega
      have hmag := congrArg
        (fun a : Atom (2 * r + d - 1) ↦ (a.1 : ℕ)) hcomp
      simp only [schrijverLabel, hXne, hYne, ↓reduceDIte, hXlow, hYlow,
        Atom.negate] at hmag
      omega
  · have hXhigh : 2 * r ≤ alternation X := by omega
    have hYhigh : 2 * r ≤ alternation Y := hXhigh.trans hmono
    have hYlow : ¬alternation Y < 2 * r := by omega
    have hminsX := sideColorMin_ne hr C hX hXhigh
    have hminsY := sideColorMin_ne hr C hY hYhigh
    have hmag := congrArg
      (fun a : Atom (2 * r + d - 1) ↦ (a.1 : ℕ)) hcomp
    simp only [schrijverLabel, hXne, hYne, ↓reduceDIte, hXlow, hYlow,
      Atom.negate] at hmag
    have hmax :
        max (sideColorMin C X true) (sideColorMin C X false) =
          max (sideColorMin C Y true) (sideColorMin C Y false) := by
      omega
    have hsign := congrArg (fun a : Atom (2 * r + d - 1) ↦ a.2) hcomp
    simp only [schrijverLabel, hXne, hYne, ↓reduceDIte, hXlow, hYlow,
      Atom.negate] at hsign
    have hopposite : preferredSide C Y = !(preferredSide C X) := by
      cases hx : preferredSide C X <;> cases hy : preferredSide C Y <;>
        simp_all
    have hsideX := sideVertices_nonempty_of_alternation hr hX hXhigh
      (preferredSide C X)
    have hsideY := sideVertices_nonempty_of_alternation hr hY hYhigh
      (preferredSide C Y)
    obtain ⟨S, hSmem, hScolor⟩ :=
      exists_sideVertex_color_eq_min C hsideX
    obtain ⟨T, hTmem, hTcolor⟩ :=
      exists_sideVertex_color_eq_min C hsideY
    have hSsub : S.1 ⊆ if preferredSide C X then X.pos else X.neg :=
      mem_sideVertices.mp hSmem
    have hTsub : T.1 ⊆ if !(preferredSide C X) then Y.pos else Y.neg := by
      simpa [hopposite] using (mem_sideVertices.mp hTmem)
    have hdis : Disjoint S.1 T.1 :=
      (disjoint_opposite_sides_of_le hY hXY (preferredSide C X)).mono
        hSsub hTsub
    have hSmin := sideColorMin_preferredSide_eq_max C hminsX
    have hTmin := sideColorMin_preferredSide_eq_max C hminsY
    have hcolorVal : (C S : ℕ) = (C T : ℕ) :=
      hScolor.trans (hSmin.trans (hmax.trans (hTmin.symm.trans hTcolor.symm)))
    have hcolor : C S = C T := Fin.ext hcolorVal
    exact C.valid ((stableKneser_adj hr).mpr hdis) hcolor

/-! ## The explicit upper coloring -/

lemma stableSet_nonempty {N r : ℕ} (hr : 0 < r) (S : StableSet N r) :
    S.1.Nonempty := by
  rw [← Finset.card_pos, S.2.1]
  exact hr

/-- Color a stable `r`-set by its least element, with all least elements at
least `d+1` merged into the final color. -/
def stableKneserColor {r d : ℕ} (hr : 0 < r) :
    StableSet (2 * r + d) r → Fin (d + 2) := fun S ↦
  ⟨min ((S.1.min' (stableSet_nonempty hr S) : Fin (2 * r + d)) : ℕ) (d + 1), by
    omega⟩

lemma stableKneserColor_proper {r d : ℕ} (hr : 0 < r)
    {S T : StableSet (2 * r + d) r}
    (hST : (stableKneser (2 * r + d) r).Adj S T) :
    stableKneserColor hr S ≠ stableKneserColor hr T := by
  let smin := S.1.min' (stableSet_nonempty hr S)
  let tmin := T.1.min' (stableSet_nonempty hr T)
  have hsmin : smin ∈ S.1 := Finset.min'_mem _ _
  have htmin : tmin ∈ T.1 := Finset.min'_mem _ _
  have hdis : Disjoint S.1 T.1 := (stableKneser_adj hr).mp hST
  intro heq
  have hval : min (smin : ℕ) (d + 1) = min (tmin : ℕ) (d + 1) := by
    exact congrArg Fin.val heq
  by_cases hs : (smin : ℕ) < d + 1
  · have ht : (tmin : ℕ) < d + 1 := by
      by_contra ht
      rw [min_eq_left hs.le, min_eq_right (by omega)] at hval
      omega
    have hst : smin = tmin := by
      apply Fin.ext
      simpa [min_eq_left hs.le, min_eq_left ht.le] using hval
    have hsminT : smin ∈ T.1 := by simpa [hst] using htmin
    exact Finset.disjoint_left.mp hdis hsmin hsminT
  · have ht : ¬(tmin : ℕ) < d + 1 := by
      intro ht
      rw [min_eq_right (by omega), min_eq_left ht.le] at hval
      omega
    let U := S.1 ∪ T.1
    let vals := U.image fun i : Fin (2 * r + d) ↦ (i : ℕ)
    have hUcard : U.card = 2 * r := by
      dsimp [U]
      rw [Finset.card_union_of_disjoint hdis, S.2.1, T.2.1]
      omega
    have hvalsCard : vals.card = 2 * r := by
      dsimp [vals]
      rw [Finset.card_image_iff.mpr Fin.val_injective.injOn]
      exact hUcard
    have hsubset : vals ⊆ Finset.Ico (d + 1) (2 * r + d) := by
      intro z hz
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hz
      have hilower : d + 1 ≤ (i : ℕ) := by
        rcases Finset.mem_union.mp hiU with hiS | hiT
        · exact (by omega : d + 1 ≤ (smin : ℕ)).trans
            (Finset.min'_le S.1 i hiS)
        · exact (by omega : d + 1 ≤ (tmin : ℕ)).trans
            (Finset.min'_le T.1 i hiT)
      exact Finset.mem_Ico.mpr ⟨hilower, i.isLt⟩
    have hcardle := Finset.card_le_card hsubset
    rw [hvalsCard, Nat.card_Ico] at hcardle
    omega

theorem stableKneser_colorable {r d : ℕ} (hr : 0 < r) :
    (stableKneser (2 * r + d) r).Colorable (d + 2) := by
  exact ⟨SimpleGraph.Coloring.mk (stableKneserColor hr)
    (fun h ↦ stableKneserColor_proper hr h)⟩

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921/Quantitative.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat

section

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Counting stable sets -/

/-- The clockwise successor in a finite cyclic order. -/
def cyclicNext {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.val + 1 < N then ⟨i.val + 1, h⟩
  else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

lemma cyclicNext_injective {N : ℕ} : Function.Injective (@cyclicNext N) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  by_cases ha : a.val + 1 < N <;> by_cases hb : b.val + 1 < N
  · simp only [cyclicNext, dif_pos ha, dif_pos hb] at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  · simp [cyclicNext, ha, hb] at hv
  · simp [cyclicNext, ha, hb] at hv
  · have hae : a.val + 1 = N := by omega
    have hbe : b.val + 1 = N := by omega
    apply Fin.ext
    omega

/-- The cyclic successor set of a finite set. -/
def cyclicSucc {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N) :=
  S.image cyclicNext

/-- The positions which are neither selected nor the compulsory zero directly
after a selected position. -/
def extraPositions {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ (S ∪ cyclicSucc S)

lemma cyclicSucc_card {N : ℕ} [NeZero N] (S : Finset (Fin N)) :
    (cyclicSucc S).card = S.card := by
  rw [cyclicSucc, Finset.card_image_iff.mpr]
  exact cyclicNext_injective.injOn

lemma not_mem_cyclicNext_of_stable {N : ℕ}
    {S : Finset (Fin N)} (hS : CyclicallyStable S) {x : Fin N}
    (hxS : x ∈ S) : cyclicNext x ∉ S := by
  intro hnext
  have hxle : x.val + 1 ≤ N := by omega
  by_cases hlt : x.val + 1 < N
  · exact (hS x hxS (cyclicNext x) hnext).1 (by
      simp [cyclicNext, hlt])
  · have hxeq : x.val + 1 = N := by omega
    exact (hS (cyclicNext x) hnext x hxS).2 ⟨by
      simp [cyclicNext, hlt], hxeq⟩

lemma disjoint_cyclicSucc_of_stable {N : ℕ} [NeZero N]
    {S : Finset (Fin N)} (hS : CyclicallyStable S) :
    Disjoint S (cyclicSucc S) := by
  rw [Finset.disjoint_left]
  intro x hxS hxsucc
  obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp (by
    simpa [cyclicSucc] using hxsucc)
  exact not_mem_cyclicNext_of_stable hS hyS (hyx ▸ hxS)

lemma extraPositions_card {r d : ℕ} (hr : 0 < r)
    (S : StableSet (2 * r + d) r) :
    (extraPositions S.1).card = d := by
  let : NeZero (2 * r + d) := ⟨by omega⟩
  have hdisj : Disjoint S.1 (cyclicSucc S.1) :=
    disjoint_cyclicSucc_of_stable S.2.2
  have hunion : (S.1 ∪ cyclicSucc S.1).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, cyclicSucc_card, S.2.1]
    omega
  rw [extraPositions, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hunion]
  omega

lemma mem_extraPositions_iff {N : ℕ} {S : Finset (Fin N)} {x : Fin N} :
    x ∈ extraPositions S ↔ x ∉ S ∧ x ∉ cyclicSucc S := by
  simp [extraPositions]

/-- Membership in a stable set is recovered recursively from its extra
positions: after a selected point comes a compulsory gap; after any other
non-extra point comes a selected point. -/
lemma mem_succ_iff_of_stable {N : ℕ}
    {S : Finset (Fin N)} (hS : CyclicallyStable S) (x : Fin N) :
    cyclicNext x ∈ S ↔ x ∉ S ∧ cyclicNext x ∉ extraPositions S := by
  constructor
  · intro hx
    refine ⟨?_, (mem_extraPositions_iff.not.mpr <| not_and_or.mpr <| Or.inl <| not_not.mpr hx)⟩
    exact fun hxS ↦ not_mem_cyclicNext_of_stable hS hxS hx
  · rintro ⟨hxS, hxextra⟩
    have hcovered : cyclicNext x ∈ S ∪ cyclicSucc S := by
      by_contra hnot
      exact hxextra (by simpa [extraPositions] using hnot)
    rcases Finset.mem_union.mp hcovered with hx | hx
    · exact hx
    · obtain ⟨y, hyS, hy⟩ := Finset.mem_image.mp (by
        simpa [cyclicSucc] using hx)
      have hyx : y = x := cyclicNext_injective hy
      exact (hxS (hyx ▸ hyS)).elim

/-- The point reached after `t` clockwise steps from `s`. -/
def cycleFrom {N : ℕ} [NeZero N] (s : Fin N) (t : ℕ) : Fin N :=
  ⟨(s.val + t) % N, Nat.mod_lt _ (NeZero.pos N)⟩

@[simp] lemma cycleFrom_zero {N : ℕ} [NeZero N] (s : Fin N) :
    cycleFrom s 0 = s := by
  apply Fin.ext
  simp [cycleFrom, Nat.mod_eq_of_lt s.isLt]

lemma cycleFrom_succ {N : ℕ} [NeZero N] (hN : 1 < N)
    (s : Fin N) (t : ℕ) :
    cycleFrom s (t + 1) = cyclicNext (cycleFrom s t) := by
  apply Fin.ext
  simp only [cycleFrom]
  have hmod : (s.val + (t + 1)) % N = ((s.val + t) % N + 1) % N := by
    rw [show s.val + (t + 1) = (s.val + t) + 1 by omega, Nat.add_mod,
      Nat.mod_eq_of_lt hN]
  rw [hmod]
  by_cases h : (s.val + t) % N + 1 < N
  · simp [cyclicNext, h, Nat.mod_eq_of_lt h]
  · have hle : (s.val + t) % N < N := Nat.mod_lt _ (NeZero.pos N)
    have heq : (s.val + t) % N + 1 = N := by omega
    simp [cyclicNext, heq]

lemma exists_cycleFrom_eq {N : ℕ} [NeZero N] (s x : Fin N) :
    ∃ t : ℕ, cycleFrom s t = x := by
  refine ⟨N + x.val - s.val, ?_⟩
  apply Fin.ext
  simp only [cycleFrom]
  have hs : s.val < N := s.isLt
  have hx : x.val < N := x.isLt
  have heq : s.val + (N + x.val - s.val) = N + x.val := by omega
  rw [heq, Nat.add_mod, Nat.mod_self, zero_add]
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hx]

lemma stable_eq_of_extraPositions_eq_of_mem {N : ℕ} [NeZero N] (hN : 1 < N)
    {S T : Finset (Fin N)} (hS : CyclicallyStable S)
    (hT : CyclicallyStable T) {s : Fin N} (hsS : s ∈ S) (hsT : s ∈ T)
    (hextra : extraPositions S = extraPositions T) : S = T := by
  ext x
  obtain ⟨t, ht⟩ := exists_cycleFrom_eq s x
  subst x
  induction t with
  | zero => simp [hsS, hsT]
  | succ t ih =>
      rw [cycleFrom_succ hN, mem_succ_iff_of_stable hS,
        mem_succ_iff_of_stable hT, hextra, ih]

/-- A stable set with one of its selected positions distinguished. -/
def PointedStableSet (N r : ℕ) :=
  Σ S : StableSet N r, {i : Fin N // i ∈ S.1}

instance (N r : ℕ) : Fintype (PointedStableSet N r) :=
  by
    unfold PointedStableSet
    infer_instance

lemma card_pointedStableSet (N r : ℕ) :
    Fintype.card (PointedStableSet N r) =
      Fintype.card (StableSet N r) * r := by
  change Fintype.card (Σ S : StableSet N r, {i : Fin N // i ∈ S.1}) = _
  rw [Fintype.card_sigma]
  have hfiber : ∀ S : StableSet N r,
      Fintype.card {i : Fin N // i ∈ S.1} = r := by
    intro S
    change Fintype.card (↑S.1) = r
    rw [Fintype.card_coe, S.2.1]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- Encode a pointed stable set by its distinguished point and the `d`
non-compulsory gap positions. -/
def pointedStableCode {r d : ℕ} (hr : 0 < r) :
    PointedStableSet (2 * r + d) r →
      Fin (2 * r + d) × Set.powersetCard (Fin (2 * r + d)) d := fun p ↦
  ⟨p.2.1, Set.powersetCard.ofCard (extraPositions_card hr p.1)⟩

lemma pointedStableCode_injective {r d : ℕ} (hr : 0 < r) :
    Function.Injective (pointedStableCode (d := d) hr) := by
  let : NeZero (2 * r + d) := ⟨by omega⟩
  intro p q hpq
  have hs : p.2.1 = q.2.1 := congrArg Prod.fst hpq
  have he : extraPositions p.1.1 = extraPositions q.1.1 := by
    exact congrArg (fun z ↦ (z.2 : Finset (Fin (2 * r + d)))) hpq
  have hsets : p.1.1 = q.1.1 := by
    apply stable_eq_of_extraPositions_eq_of_mem (by omega) p.1.2.2 q.1.2.2 p.2.2
    · rw [hs]
      exact q.2.2
    · exact he
  have hvertices : p.1 = q.1 := Subtype.ext hsets
  apply Sigma.ext hvertices
  rcases p with ⟨S, s⟩
  rcases q with ⟨T, t⟩
  simp only at hvertices hs ⊢
  subst T
  exact heq_of_eq (Subtype.ext hs)

theorem stableSet_card_mul_le {r d : ℕ} (hr : 0 < r) :
    Fintype.card (StableSet (2 * r + d) r) * r ≤
      (2 * r + d) * Nat.choose (2 * r + d) d := by
  rw [← card_pointedStableSet (2 * r + d) r]
  calc
    Fintype.card (PointedStableSet (2 * r + d) r) ≤
        Fintype.card (Fin (2 * r + d) ×
          Set.powersetCard (Fin (2 * r + d)) d) :=
      Fintype.card_le_of_injective (pointedStableCode (d := d) hr)
        (pointedStableCode_injective (d := d) hr)
    _ = (2 * r + d) * Nat.choose (2 * r + d) d := by
      rw [Fintype.card_prod, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The polynomial vertex bound used in the lower construction. -/
theorem stableSet_card_le {r d : ℕ} (hr : 0 < r) :
    Fintype.card (StableSet (2 * r + d) r) ≤
      (d + 2) * (2 * r + d) ^ d := by
  have hmul := stableSet_card_mul_le (d := d) hr
  have hchoose := Nat.choose_le_pow (2 * r + d) d
  have hN : 2 * r + d ≤ (d + 2) * r := by
    nlinarith
  have hbig :
      Fintype.card (StableSet (2 * r + d) r) * r ≤
        ((d + 2) * (2 * r + d) ^ d) * r := by
    calc
      Fintype.card (StableSet (2 * r + d) r) * r
          ≤ (2 * r + d) * Nat.choose (2 * r + d) d := hmul
      _ ≤ (2 * r + d) * (2 * r + d) ^ d :=
        Nat.mul_le_mul_left _ hchoose
      _ ≤ ((d + 2) * (2 * r + d) ^ d) * r := by
        nlinarith [Nat.zero_le ((2 * r + d) ^ d)]
  exact Nat.le_of_mul_le_mul_right hbig hr

/-! ## Odd cycles in stable Kneser graphs -/

lemma card_sdiff_le_card_sdiff_add_card_sdiff {N : ℕ}
    (A B C : Finset (Fin N)) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have hsub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hx'.2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx'.1, hxB⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- If `A` and `C` are both disjoint from an `r`-set `B` inside an
ambient set of size `2r+d`, then at most `d` points of `A` are lost on
moving to `C`. -/
lemma stable_sdiff_card_le_of_common_neighbor {r d : ℕ}
    (A B C : StableSet (2 * r + d) r)
    (hAB : Disjoint A.1 B.1) (hBC : Disjoint B.1 C.1) :
    (A.1 \ C.1).card ≤ d := by
  let U := (A.1 \ C.1) ∪ C.1
  have hdisAC : Disjoint (A.1 \ C.1) C.1 := by
    exact Finset.disjoint_left.mpr fun _ hxA hxC ↦
      (Finset.mem_sdiff.mp hxA).2 hxC
  have hUcard : U.card = (A.1 \ C.1).card + r := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdisAC, C.2.1]
  have hUsub : U ⊆ Finset.univ \ B.1 := by
    intro x hx
    have hxnotB : x ∉ B.1 := by
      rcases Finset.mem_union.mp hx with hxA | hxC
      · exact fun hxB ↦
          Finset.disjoint_left.mp hAB (Finset.mem_sdiff.mp hxA).1 hxB
      · exact fun hxB ↦ Finset.disjoint_left.mp hBC hxB hxC
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotB⟩
  have hcard := Finset.card_le_card hUsub
  rw [hUcard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, B.2.1] at hcard
  omega

/-- Along a closed odd walk of length `2q+1` in `SG(2r+d,r)`, the `q`
two-edge moves can lose at most `d` elements each, while the final set is
disjoint from the initial set. -/
theorem stableKneser_odd_walk_bound {r d q : ℕ} (hr : 0 < r)
    {v : StableSet (2 * r + d) r}
    (w : (stableKneser (2 * r + d) r).Walk v v)
    (hlen : w.length = 2 * q + 1) :
    r ≤ q * d := by
  let A : ℕ → Finset (Fin (2 * r + d)) := fun i ↦ (w.getVert (2 * i)).1
  have hstep : ∀ i < q, (A i \ A (i + 1)).card ≤ d := by
    intro i hi
    have hfirst := w.adj_getVert_succ (i := 2 * i) (by omega : 2 * i < w.length)
    have hsecond := w.adj_getVert_succ (i := 2 * i + 1)
      (by omega : 2 * i + 1 < w.length)
    apply stable_sdiff_card_le_of_common_neighbor
      (w.getVert (2 * i)) (w.getVert (2 * i + 1)) (w.getVert (2 * (i + 1)))
    · exact (stableKneser_adj hr).mp hfirst
    · apply (stableKneser_adj hr).mp
      simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using hsecond
  have htel : ∀ i ≤ q, (A 0 \ A i).card ≤ i * d := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have hiq : i < q := by omega
        have htri := card_sdiff_le_card_sdiff_add_card_sdiff (A 0) (A i) (A (i + 1))
        have hprev := ih (by omega)
        have hnext := hstep i hiq
        calc
          (A 0 \ A (Nat.succ i)).card
              ≤ (A 0 \ A i).card + (A i \ A (i + 1)).card := by
                simpa only [Nat.succ_eq_add_one] using htri
          _ ≤ i * d + d := Nat.add_le_add hprev hnext
          _ = Nat.succ i * d := by simp [Nat.succ_mul]
  have hlast := w.adj_getVert_succ (i := 2 * q) (by omega : 2 * q < w.length)
  have hdis : Disjoint (A 0) (A q) := by
    apply (stableKneser_adj hr).mp
    have hend : w.getVert (2 * q + 1) = w.getVert 0 := by
      rw [← hlen, w.getVert_length, w.getVert_zero]
    simpa [A, hend] using hlast.symm
  have hsdiff : A 0 \ A q = A 0 := Finset.sdiff_eq_self_of_disjoint hdis
  have hcardA : (A 0).card = r := (w.getVert 0).2.1
  have := htel q le_rfl
  rw [hsdiff, hcardA] at this
  exact this

/-- Consequently every odd cycle in the stable Kneser graph has length at
least `2 * ceil(r/d) + 1`, in the division-free form needed below. -/
theorem stableKneser_cycle_bound {r d : ℕ} (hr : 0 < r)
    {v : StableSet (2 * r + d) r}
    {w : (stableKneser (2 * r + d) r).Walk v v}
    (hw : Odd w.length) :
    r ≤ (w.length / 2) * d := by
  obtain ⟨q, hq⟩ := hw
  have hlen : w.length = 2 * q + 1 := by omega
  have hb := stableKneser_odd_walk_bound hr w hlen
  have hhalf : w.length / 2 = q := by
    rw [hlen, Nat.mul_add_div (by omega) q 1]
    norm_num
  simpa [hhalf] using hb

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921/Padding.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat

section

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The canonical homomorphism into the graph mapped along an embedding. -/
def mapEmbeddingHom {V : Type u} {W : Type v} (f : V ↪ W)
    (G : SimpleGraph V) : G →g G.map f where
  toFun := f
  map_rel' h := SimpleGraph.map_adj_apply' h (f.injective.ne h.ne)

@[simp] lemma mapEmbeddingHom_apply {V : Type u} {W : Type v}
    (f : V ↪ W) (G : SimpleGraph V) (x : V) :
    mapEmbeddingHom f G x = f x := rfl

/-- Lift a walk in the graph obtained by mapping along an embedding, provided
its initial vertex lies in the image. -/
lemma exists_lift_walk_map {V : Type u} {W : Type v} {G : SimpleGraph V}
    (f : V ↪ W) {x y : W} (w : (G.map f).Walk x y)
    (hx : x ∈ Set.range f) :
    ∃ a b : V, ∃ p : G.Walk a b,
      f a = x ∧ f b = y ∧
        HEq (p.map (mapEmbeddingHom f G)) w := by
  induction w with
  | nil =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, a, .nil, rfl, rfl, by simp⟩
  | @cons x z y hxz p ih =>
      obtain ⟨a, z', haz, hax, hz'z⟩ := (SimpleGraph.map_adj f G x z).mp hxz
      subst x
      subst z
      obtain ⟨b, c, q, hbz, hcy, hq⟩ := ih ⟨z', rfl⟩
      have hb : b = z' := f.injective hbz
      subst b
      subst y
      cases hq
      refine ⟨a, c, .cons haz q, rfl, rfl, ?_⟩
      rfl

/-- Every nonempty closed walk in a mapped graph is the image of a closed
walk in the original graph. -/
lemma exists_lift_closed_walk_map {V : Type u} {W : Type v} {G : SimpleGraph V}
    (f : V ↪ W) {x : W} (w : (G.map f).Walk x x) (hw : ¬w.Nil) :
    ∃ a : V, f a = x ∧ ∃ p : G.Walk a a,
      HEq (p.map (mapEmbeddingHom f G)) w := by
  have hadj := w.adj_snd hw
  obtain ⟨a, b, hab, hax, _⟩ := (SimpleGraph.map_adj f G x w.snd).mp hadj
  obtain ⟨a', b', p, ha'x, hb'x, hp⟩ := exists_lift_walk_map f w ⟨a, hax⟩
  have hab' : a' = b' := f.injective (ha'x.trans hb'x.symm)
  subst b'
  exact ⟨a', ha'x, p, hp⟩

/-- Mapping along an embedding (and hence adjoining isolated vertices) does
not create new bounded odd cycles. -/
lemma no_short_odd_cycle_map {V : Type u} {W : Type v} {G : SimpleGraph V}
    (f : V ↪ W) {L : ℕ} (hodd : ¬ HasOddCycleAtMost G L) :
    ¬ HasOddCycleAtMost (G.map f) L := by
  rintro ⟨x, w, hwc, hwo, hwlen⟩
  obtain ⟨a, hax, p, hp⟩ := exists_lift_closed_walk_map f w hwc.not_nil
  subst x
  have hp' : p.map (mapEmbeddingHom f G) = w := eq_of_heq hp
  subst w
  have hinj : Function.Injective (mapEmbeddingHom f G) := by
    intro b c hbc
    exact f.injective hbc
  have hlenmap : (p.map (mapEmbeddingHom f G)).length = p.length :=
    Walk.length_map (mapEmbeddingHom f G) p
  have hwo' : Odd p.length := hlenmap ▸ hwo
  have hwlen' : p.length ≤ L := hlenmap ▸ hwlen
  apply hodd
  refine ⟨a, p, ?_, ?_, ?_⟩
  · rw [← Walk.isCycle_map_iff_of_injective hinj]
    exact hwc
  · exact hwo'
  · exact hwlen'

/-- The canonical embedding into a larger `Fin` type. -/
def embeddingFinOfCardLE (V : Type u) [Fintype V] {n : ℕ}
    (h : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h)

/-- A finite graph padded with isolated vertices to have exactly `n`
vertices. -/
def padGraph {V : Type u} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (h : Fintype.card V ≤ n) : SimpleGraph (Fin n) :=
  G.map (embeddingFinOfCardLE V h)

lemma padGraph_colorable {V : Type u} [Fintype V] {G : SimpleGraph V}
    {n c : ℕ} (hn : Fintype.card V ≤ n) [NeZero c]
    (hc : G.Colorable c) : (padGraph G hn).Colorable c :=
  hc.map (embeddingFinOfCardLE V hn)

lemma padGraph_not_colorable {V : Type u} [Fintype V] {G : SimpleGraph V}
    {n c : ℕ} (hn : Fintype.card V ≤ n)
    (hc : ¬G.Colorable c) : ¬(padGraph G hn).Colorable c := by
  intro hpad
  exact hc (hpad.of_hom (SimpleGraph.Embedding.map (embeddingFinOfCardLE V hn) G).toHom)

lemma padGraph_chromaticNumber {V : Type u} [Fintype V] {G : SimpleGraph V}
    {n c : ℕ} (hcpos : 0 < c) (hn : Fintype.card V ≤ n)
    (hcol : G.Colorable c) (hnot : ¬G.Colorable (c - 1)) :
    (padGraph G hn).chromaticNumber = (c : ℕ∞) := by
  let : NeZero c := ⟨hcpos.ne'⟩
  have hpadcol := padGraph_colorable hn hcol
  have hpadnot := padGraph_not_colorable hn hnot
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  exact (chromaticNumber_eq_iff_colorable_not_colorable).2 ⟨hpadcol, by simpa using hpadnot⟩

lemma padGraph_no_short_odd_cycle {V : Type u} [Fintype V]
    {G : SimpleGraph V} {n L : ℕ} (hn : Fintype.card V ≤ n)
    (hodd : ¬ HasOddCycleAtMost G L) :
    ¬ HasOddCycleAtMost (padGraph G hn) L :=
  no_short_odd_cycle_map (embeddingFinOfCardLE V hn) hodd

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921/Assembly.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

open _root_.Filter _root_.Function _root_.Set _root_.SimpleGraph
open scoped ENat _root_.NNReal _root_.Topology

section

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Exact finite lower construction -/

lemma stableKneser_chromaticNumber {r d : ℕ} (hr : 0 < r) :
    (stableKneser (2 * r + d) r).chromaticNumber = ((d + 2 : ℕ) : ℕ∞) := by
  have h := (chromaticNumber_eq_iff_colorable_not_colorable
    (G := stableKneser (2 * r + d) r) (n := d + 1)).2
      ⟨stableKneser_colorable hr, stableKneser_not_colorable hr⟩
  calc
    (stableKneser (2 * r + d) r).chromaticNumber =
        ((d + 1 : ℕ) : ℕ∞) + 1 := h
    _ = (((d + 1) + 1 : ℕ) : ℕ∞) := by
      simp
    _ = ((d + 2 : ℕ) : ℕ∞) := rfl

lemma stableKneser_no_short_odd_cycle {r d : ℕ} (hr : 0 < r)
    (hd : 0 < d) :
    ¬ HasOddCycleAtMost (stableKneser (2 * r + d) r) (r / d) := by
  rintro ⟨v, w, _hwc, hwo, hwlen⟩
  have hb := stableKneser_cycle_bound hr hwo
  have hlenpos : 0 < w.length := Odd.pos hwo
  have hhalf : w.length / 2 < w.length :=
    Nat.div_lt_self hlenpos (by omega)
  have hmul_lt : (w.length / 2) * d < w.length * d :=
    Nat.mul_lt_mul_of_pos_right hhalf hd
  have hmul_le : w.length * d ≤ r :=
    (Nat.le_div_iff_mul_le hd).mp hwlen
  omega

/-- The padded stable-Kneser construction, stated directly in the extremal
predicate of Problem 921. -/
theorem stableKneser_admissible {d r n : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hcard : Fintype.card (StableSet (2 * r + d) r) ≤ n) :
    Admissible (d + 2) n (r / d) := by
  let G := stableKneser (2 * r + d) r
  refine ⟨padGraph G hcard, ?_, padGraph_no_short_odd_cycle hcard
    (stableKneser_no_short_odd_cycle hr hd)⟩
  apply padGraph_chromaticNumber (c := d + 2) (by omega) hcard
  · exact stableKneser_colorable hr
  · change ¬(stableKneser (2 * r + d) r).Colorable (d + 2 - 1)
    simpa only [show d + 2 - 1 = d + 1 by omega] using
      stableKneser_not_colorable hr

/-! ## Pointwise KST upper bound -/

theorem admissible_lt_kst_bound {k n m : ℕ} (hk : 4 ≤ k)
    (h : Admissible k n m) :
    m < 4 * (k - 2) * (Nat.nthRoot (k - 2) n + 1) + 1 := by
  obtain ⟨G, hχ, hodd⟩ := h
  let d := k - 2
  let a := Nat.nthRoot d n + 1
  have hd : 0 < d := by omega
  have ha : 0 < a := by simp [a]
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    have hcard := G.chromaticNumber_le_card
    rw [hχ] at hcard
    simp at hcard
    omega
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcard : Fintype.card (Fin n) ≤ a ^ d := by
    simp only [Fintype.card_fin]
    exact (Nat.lt_pow_nthRoot_add_one hd.ne' n).le
  by_contra hm
  have hcut : 4 * d * a + 1 ≤ m := by
    change ¬ m < 4 * d * a + 1 at hm
    omega
  have hnoshort : ¬ HasOddCycleAtMost G (4 * d * a + 1) := by
    intro hshort
    apply hodd
    obtain ⟨v, w, hwc, hwo, hwlen⟩ := hshort
    exact ⟨v, w, hwc, hwo, hwlen.trans hcut⟩
  have hcol : G.Colorable (d + 1) :=
    colorable_of_no_short_odd_cycle ha hcard hnoshort
  have hχle := hcol.chromaticNumber_le
  rw [hχ] at hχle
  change (k : ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) at hχle
  have hnat : k ≤ d + 1 := by exact_mod_cast hχle
  omega

theorem f_lt_kst_bound {k n : ℕ} (hk : 4 ≤ k) :
    f k n < 4 * (k - 2) * (Nat.nthRoot (k - 2) n + 1) + 1 := by
  by_cases hf : f k n = 0
  · simp [hf]
  · have hfpos : 0 < f k n := Nat.pos_of_ne_zero hf
    obtain ⟨m, hmpos, hmn, hmad⟩ := (Nat.findGreatest_pos.mp hfpos)
    have hspec : Admissible k n (f k n) :=
      Nat.findGreatest_spec hmn hmad
    exact admissible_lt_kst_bound hk hspec

/-! ## A uniform choice of the stable-Kneser parameter -/

/-- The fixed denominator used to choose the stable-set size from an integer
`d`-th root. -/
def lowerDivisor (d : ℕ) : ℕ := 4 * (d + 2)

/-- The stable-set size used for the lower construction. -/
def lowerParameter (d n : ℕ) : ℕ :=
  Nat.nthRoot d n / lowerDivisor d

lemma lowerParameter_pos_and_card {d n : ℕ} (hd : 2 ≤ d)
    (hn : (lowerDivisor d * d) ^ d ≤ n) :
    0 < lowerParameter d n ∧
      Fintype.card (StableSet (2 * lowerParameter d n + d) (lowerParameter d n)) ≤ n := by
  let s := Nat.nthRoot d n
  let A := lowerDivisor d
  let r := lowerParameter d n
  have hdpos : 0 < d := by omega
  have hApos : 0 < A := by simp [A, lowerDivisor]
  have hAs : A * d ≤ s := by
    rw [Nat.le_nthRoot_iff hdpos.ne']
    exact hn
  have hdr : d ≤ r := by
    dsimp [r, lowerParameter, A]
    rw [Nat.le_div_iff_mul_le hApos]
    simpa [Nat.mul_comm] using hAs
  have hr : 0 < r := lt_of_lt_of_le hdpos hdr
  refine ⟨hr, ?_⟩
  have hbasic := stableSet_card_le (d := d) hr
  have hN : 2 * r + d ≤ 3 * r := by omega
  have hdiv : A * r ≤ s := by
    simpa [A, r, lowerParameter] using Nat.mul_div_le s A
  have hscaled : (d + 2) * (3 * r) ≤ s := by
    calc
      (d + 2) * (3 * r) ≤ A * r := by
        dsimp [A, lowerDivisor]
        nlinarith
      _ ≤ s := hdiv
  have hcoeff : d + 2 ≤ (d + 2) ^ d :=
    Nat.le_pow (by omega)
  have hsPow : s ^ d ≤ n := by
    exact Nat.pow_nthRoot_le (.inl hdpos.ne')
  calc
    Fintype.card (StableSet (2 * r + d) r)
        ≤ (d + 2) * (2 * r + d) ^ d := hbasic
    _ ≤ (d + 2) * (3 * r) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN d)
    _ ≤ (d + 2) ^ d * (3 * r) ^ d :=
      Nat.mul_le_mul_right _ hcoeff
    _ = ((d + 2) * (3 * r)) ^ d := (mul_pow _ _ _).symm
    _ ≤ s ^ d := Nat.pow_le_pow_left hscaled d
    _ ≤ n := hsPow

lemma nthRoot_le_self {d n : ℕ} (hd : 0 < d) (_hn : 0 < n) :
    Nat.nthRoot d n ≤ n := by
  rw [← Nat.pow_le_pow_iff_left hd.ne']
  exact (Nat.pow_nthRoot_le (.inl hd.ne')).trans
    (Nat.le_pow hd)

theorem lowerParameter_div_le_f {d n : ℕ} (hd : 2 ≤ d)
    (hn : (lowerDivisor d * d) ^ d ≤ n) :
    lowerParameter d n / d ≤ f (d + 2) n := by
  obtain ⟨hr, hcard⟩ := lowerParameter_pos_and_card hd hn
  have hbase : 0 < lowerDivisor d * d :=
    Nat.mul_pos (by simp [lowerDivisor]) (by omega)
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos hbase) hn
  have hsle : Nat.nthRoot d n ≤ n := nthRoot_le_self (by omega) hnpos
  have hmle : lowerParameter d n / d ≤ n := by
    exact (Nat.div_le_self _ _).trans
      ((Nat.div_le_self _ _).trans hsle)
  exact le_f_of_admissible hmle
    (stableKneser_admissible (by omega) hr hcard)

/-! ## Relating integer roots to the real scale -/

def rootScale (d n : ℕ) : ℝ :=
  (n : ℝ) ^ ((d : ℝ)⁻¹)

lemma nthRoot_cast_le_rootScale {d n : ℕ} (hd : 0 < d) :
    (Nat.nthRoot d n : ℝ) ≤ rootScale d n := by
  rw [rootScale, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by exact_mod_cast hd)]
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.pow_nthRoot_le (.inl hd.ne')

lemma rootScale_lt_nthRoot_add_one {d n : ℕ} (hd : 0 < d) :
    rootScale d n < Nat.nthRoot d n + 1 := by
  rw [rootScale, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity)
    (by exact_mod_cast hd)]
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_pow_nthRoot_add_one hd.ne' n

lemma rootScale_nonneg (d n : ℕ) : 0 ≤ rootScale d n :=
  Real.rpow_nonneg (by positivity) _

/-! ## Real-valued pointwise estimates -/

lemma f_cast_le_rootScale_mul {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (f (d + 2) n : ℝ) ≤ (8 * d + 1 : ℝ) * rootScale d n := by
  have hf0 := f_lt_kst_bound (k := d + 2) (n := n) (by omega)
  have hf : f (d + 2) n < 4 * d * (Nat.nthRoot d n + 1) + 1 := by
    simpa only [Nat.add_sub_cancel] using hf0
  have hfc : (f (d + 2) n : ℝ) <
      4 * d * (Nat.nthRoot d n + 1) + 1 := by
    exact_mod_cast hf
  have hs := nthRoot_cast_le_rootScale (d := d) (n := n) (by omega)
  have hrootOne : 1 ≤ rootScale d n := by
    apply Real.one_le_rpow
    · exact_mod_cast hn
    · positivity
  nlinarith [rootScale_nonneg d n]

lemma rootScale_le_f_cast_mul {d n : ℕ} (hd : 2 ≤ d)
    (hn : (lowerDivisor d * d) ^ d ≤ n) :
    rootScale d n ≤ (2 * (lowerDivisor d * d) : ℝ) * f (d + 2) n := by
  let s := Nat.nthRoot d n
  let B := lowerDivisor d * d
  let m := lowerParameter d n / d
  have hdpos : 0 < d := by omega
  have hBpos : 0 < B := Nat.mul_pos (by simp [lowerDivisor]) hdpos
  have hBs : B ≤ s := by
    rw [Nat.le_nthRoot_iff hdpos.ne']
    exact hn
  have hmdef : m = s / B := by
    dsimp [m, s, B, lowerParameter]
    exact Nat.div_div_eq_div_mul _ _ _
  have hmpos : 0 < m := by
    have hmone : 1 ≤ m := by
      rw [hmdef, Nat.le_div_iff_mul_le hBpos]
      simpa using hBs
    omega
  have hslt : s < (m + 1) * B := by
    rw [hmdef]
    exact (Nat.div_lt_iff_lt_mul hBpos).mp (Nat.lt_succ_self _)
  have hsadd : s + 1 ≤ (m + 1) * B := hslt
  have hmle : m ≤ f (d + 2) n := lowerParameter_div_le_f hd hn
  have hroot := rootScale_lt_nthRoot_add_one (d := d) (n := n) hdpos
  have hroot' : rootScale d n < (s + 1 : ℕ) := by simpa [s] using hroot
  have hmposR : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hsaddR : (s + 1 : ℝ) ≤ (m + 1) * B := by exact_mod_cast hsadd
  have hmleR : (m : ℝ) ≤ f (d + 2) n := by exact_mod_cast hmle
  rw [Nat.cast_add, Nat.cast_one] at hroot'
  calc
    rootScale d n ≤ (s : ℝ) + 1 := hroot'.le
    _ ≤ ((m : ℝ) + 1) * B := hsaddR
    _ ≤ (2 * (m : ℝ)) * B := by
      gcongr
      nlinarith
    _ = 2 * B * (m : ℝ) := by ring
    _ ≤ 2 * B * f (d + 2) n := by
      gcongr
    _ = (2 * (lowerDivisor d * d) : ℝ) * f (d + 2) n := by
      dsimp [B]
      push_cast
      ring

/-! ## The asymptotic theorem -/

theorem f_isBigO_rootScale (d : ℕ) (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (f (d + 2) n : ℝ)) =O[atTop] rootScale d := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(8 * d + 1 : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (f (d + 2) n : ℝ)),
    abs_of_nonneg (rootScale_nonneg d n)]
  exact f_cast_le_rootScale_mul hd hn

theorem rootScale_isBigO_f (d : ℕ) (hd : 2 ≤ d) :
    rootScale d =O[atTop] (fun n : ℕ ↦ (f (d + 2) n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * (lowerDivisor d * d) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop ((lowerDivisor d * d) ^ d)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (rootScale_nonneg d n),
    abs_of_nonneg (by positivity : 0 ≤ (f (d + 2) n : ℝ))]
  exact rootScale_le_f_cast_mul hd hn

theorem erdos_921_aux (d : ℕ) (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (f (d + 2) n : ℝ)) =Θ[atTop] rootScale d :=
  ⟨f_isBigO_rootScale d hd, rootScale_isBigO_f d hd⟩

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos921.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 921.
https://www.erdosproblems.com/forum/thread/921

Informal authors:
- H. A. Kierstead
- Endre Szemerédi
- William T. Trotter Jr.

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos921.md
-/

/-!
# Erdős Problem 921

For fixed `k ≥ 4`, the largest possible odd-girth threshold of a
`k`-chromatic graph on `n` vertices has order `n ^ (1 / (k - 2))`.

The upper bound is the local-colouring argument of Kierstead, Szemerédi and
Trotter. The lower bound uses Schrijver's stable Kneser graphs; their exact
chromatic number is proved here from a finite octahedral Tucker lemma. A
detailed mathematical proof and Leanization map are in `tex/921.tex`.
-/

open _root_.Filter

section

/-- Resolution of Erdős Problem 921. The function `f` is exactly the largest
`m` for which an `n`-vertex graph of chromatic number `k` has no odd cycle of
length at most `m`. -/
theorem erdos_921 (k : ℕ) (hk : 4 ≤ k) :
    (fun n : ℕ ↦ (f k n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / (((k - 2 : ℕ) : ℝ)))) := by
  have hd : 2 ≤ k - 2 := by omega
  have h := erdos_921_aux (k - 2) hd
  simp only [one_div]
  change (fun n : ℕ ↦ (f k n : ℝ)) =Θ[atTop] rootScale (k - 2)
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using h

end

end

#print axioms erdos_921
-- 'Erdos921.erdos_921' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos921
