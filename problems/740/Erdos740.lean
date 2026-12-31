import Mathlib

namespace Erdos740

/-
# Erdős Problem 740

Let $\mathfrak{m}$ be an infinite cardinal and $G$ be a graph with chromatic number $\mathfrak{m}$.
Let $r\geq 1$. Must $G$ contain a subgraph of chromatic number $\mathfrak{m}$ which does not contain
any odd cycle of length $\leq r$?

The answer is **no**. `erdos_740` shows that it is false that every graph $G$ of infinite chromatic
number contains, for every $r$, a subgraph of the same chromatic number without odd cycles of length
$\leq r$. The counterexample, due to Johan Land, has chromatic number $\aleph_1$, and all its
triangle-free subgraphs have countable chromatic number, so the statement already fails for
$\mathfrak{m} = \aleph_1$ and $r = 3$.

Formalised by Ying Chen in `yingchen066/erdos-740-lean` (`Erdos740/Disproof.lean`, a single module).
It is reproduced here with the `module` and `public` keywords removed and with the final theorem
named `erdos_740` (upstream `not_erdos_740`). No mathematical content is changed.

Declarations that `erdos_740` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos740/Disproof.lean` -/

/-!
# Disproof of Erdős Problem 740 via the Injective Sequence-Tree Comparability Graph

We formalize the elementary sequence-tree counterexample to Erdős Problem 740 due to
Johan Land (*A sequence-tree obstruction to preserving uncountable chromatic number*,
subtitle: *A counterexample to Erdős Problem 740*, 6 September 2026; cf. also Bowler–Pitz (2025)
and Komjáth–Shelah (1988) for related constructions and set-theoretic results on uncountably
chromatic graphs):

* `OmegaOne.{u}` is the well-ordered type `(Ordinal.omega 1 : Ordinal.{u}).ToType` of
  cardinality `ℵ₁`.
* `SeqTree.{u}` consists of injective sequences `t : α → ℕ` of length `α : OmegaOne.{u}`,
  padded by `0` outside `[0, α)` for canonical equality.
* `hostGraph.{u}` is the prefix-comparability graph on `SeqTree.{u}`, where `s` and `t`
  are adjacent iff one is a strict prefix of the other.
* `hostGraph_chromaticCardinal`: `chromaticCardinal hostGraph.{u} = ℵ₁`:
  - Upper bound: `t ↦ t.len` is a proper coloring into `OmegaOne.{u}`.
  - Lower bound: any proper `ℕ`-coloring yields via well-founded transfinite recursion
    an injective map `diag : OmegaOne.{u} → ℕ`, contradicting `#OmegaOne = ℵ₁ > ℵ₀`.
* `subgraph_chromaticCardinal_le_aleph0`: every triangle-free (`CliqueFree 3`) subgraph `H`
  of `hostGraph.{u}` admits a proper coloring into `Option ℕ` by assigning to `t` either `none`
  (if `t` has no `H`-adjacent strict prefix) or `some (t.val w.len)` for a chosen `H`-adjacent
  strict prefix `w ≺ t`. Equal colors along an `H`-edge `s ≺ t` force `w_s = w_t` by
  injectivity of `t`, creating a triangle `{w_s, s, t}` in `H`.
* `erdos_740`: combining the two bounds at `r = 3` refutes Erdős Problem 740 uniformly
  in every universe `u`.
-/

section

open scoped _root_.Cardinal

/-- The chromatic cardinal of a simple graph, matching `FormalConjecturesForMathlib` verbatim. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

/-- A graph avoids odd cycles of length at most `r`, matching `FormalConjectures/ErdosProblems/740.lean`. -/
def NoShortOddCycle {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → Odd c.length → c.length > r

/-- The well-ordered type of ordinals below `ω₁` in universe `u`. -/
abbrev OmegaOne.{u} : Type u := (Ordinal.omega 1 : Ordinal.{u}).ToType

lemma mk_omegaOne.{u} : #(OmegaOne.{u}) = (ℵ₁ : Cardinal.{u}) := by
  simp [OmegaOne]

lemma not_countable_omegaOne.{u} : ¬ Countable (OmegaOne.{u}) := by
  intro h
  have hle : #(OmegaOne.{u}) ≤ (ℵ₀ : Cardinal.{u}) := Cardinal.mk_le_aleph0_iff.mpr h
  rw [mk_omegaOne] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-- Vertices of the sequence-tree host graph: injective sequences of natural numbers indexed
by a strict initial segment `[0, len)` of `ω₁`, padded with `0` at `β ≥ len`. -/
structure SeqTree.{u} where
  len : OmegaOne.{u}
  val : OmegaOne.{u} → ℕ
  zero_of_ge : ∀ β, len ≤ β → val β = 0
  inj_lt : ∀ β₁ β₂, β₁ < len → β₂ < len → val β₁ = val β₂ → β₁ = β₂

namespace SeqTree

@[ext]
theorem ext {s t : SeqTree.{u}} (hlen : s.len = t.len) (hval : s.val = t.val) : s = t := by
  cases s
  cases t
  cases hlen
  cases hval
  rfl

theorem ext_lt {s t : SeqTree.{u}} (hlen : s.len = t.len)
    (hval : ∀ β < s.len, s.val β = t.val β) : s = t := by
  apply SeqTree.ext hlen
  funext β
  rcases lt_or_ge β s.len with hlt | hge
  · exact hval β hlt
  · rw [s.zero_of_ge β hge, t.zero_of_ge β (hlen ▸ hge)]

end SeqTree

/-- Strict prefix relation `s ≺ t` on `SeqTree`. -/
def IsPrefix (s t : SeqTree.{u}) : Prop :=
  s.len < t.len ∧ ∀ β < s.len, s.val β = t.val β

lemma IsPrefix.trans {r s t : SeqTree.{u}} (hrs : IsPrefix r s) (hst : IsPrefix s t) :
    IsPrefix r t :=
  ⟨hrs.1.trans hst.1, fun β hβ => (hrs.2 β hβ).trans (hst.2 β (hβ.trans hrs.1))⟩

/-- Prefix-comparability graph on `SeqTree.{u}`: `s` and `t` are adjacent iff one is a strict
prefix of the other. -/
def hostGraph.{u} : SimpleGraph (SeqTree.{u}) where
  Adj s t := IsPrefix s t ∨ IsPrefix t s
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => lt_irrefl _ h1.1) (fun h1 => lt_irrefl _ h1.1)⟩

lemma chromaticCardinal_le_of_coloring.{u} {V C : Type u} {G : SimpleGraph V}
    (c : G.Coloring C) : chromaticCardinal G ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, rfl, ⟨c⟩⟩

/-- Proper `ω₁`-coloring of `hostGraph` by sequence length. -/
def heightColoring.{u} : hostGraph.{u}.Coloring (OmegaOne.{u}) :=
  SimpleGraph.Coloring.mk (fun t => t.len) fun {s t} hadj => by
    rcases hadj with h | h
    · exact ne_of_lt h.1
    · exact ne_of_gt h.1

lemma hostGraph_chromaticCardinal_le.{u} :
    chromaticCardinal hostGraph.{u} ≤ (ℵ₁ : Cardinal.{u}) := by
  rw [← mk_omegaOne.{u}]
  exact chromaticCardinal_le_of_coloring heightColoring.{u}

/-- Extend a partial sequence `prev` defined below `α` by `0` outside `[0, α)`. -/
noncomputable def mkVal (α : OmegaOne.{u}) (prev : ∀ β < α, ℕ) : OmegaOne.{u} → ℕ :=
  open Classical in
  fun β => if h : β < α then prev β h else 0

/-- Construct a `SeqTree` node of length `α` from an injective partial sequence below `α`. -/
noncomputable def mkSeq (α : OmegaOne.{u}) (prev : ∀ β < α, ℕ)
    (hinj : ∀ β₁ β₂ (h₁ : β₁ < α) (h₂ : β₂ < α), prev β₁ h₁ = prev β₂ h₂ → β₁ = β₂) :
    SeqTree.{u} where
  len := α
  val := mkVal α prev
  zero_of_ge := fun β h => by
    classical
    simp [mkVal, not_lt.mpr h]
  inj_lt := fun β₁ β₂ h₁ h₂ heq => by
    classical
    simp only [mkVal, h₁, h₂, ↓reduceDIte] at heq
    exact hinj β₁ β₂ h₁ h₂ heq

/-- Transfinite diagonal sequence constructed from a proper `ℕ`-coloring `c` of `hostGraph`. -/
noncomputable def diag (c : hostGraph.{u}.Coloring ℕ) : OmegaOne.{u} → ℕ :=
  open Classical in
  WellFounded.fix wellFounded_lt fun α prev =>
    if h : ∀ β₁ β₂ (h₁ : β₁ < α) (h₂ : β₂ < α), prev β₁ h₁ = prev β₂ h₂ → β₁ = β₂ then
      c (mkSeq α prev h)
    else
      0

lemma diag_eq_of_inj (c : hostGraph.{u}.Coloring ℕ) (α : OmegaOne.{u})
    (hα : ∀ β₁ β₂ (_ : β₁ < α) (_ : β₂ < α), diag c β₁ = diag c β₂ → β₁ = β₂) :
    diag c α = c (mkSeq α (fun δ _ => diag c δ) hα) := by
  classical
  have hfix : diag c α =
      if h : ∀ β₁ β₂ (_ : β₁ < α) (_ : β₂ < α), diag c β₁ = diag c β₂ → β₁ = β₂ then
        c (mkSeq α (fun δ _ => diag c δ) h)
      else 0 :=
    WellFounded.fix_eq wellFounded_lt _ α
  exact hfix.trans (dite_eq_left_of_eq_true (eq_true hα))

lemma diag_ne_of_lt (c : hostGraph.{u}.Coloring ℕ) :
    ∀ α : OmegaOne.{u}, ∀ β < α, diag c β ≠ diag c α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hinj : ∀ γ ≤ α, ∀ β₁ β₂, β₁ < γ → β₂ < γ → diag c β₁ = diag c β₂ → β₁ = β₂ := by
      intro γ hγ β₁ β₂ h₁ h₂ heq
      rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
      · exact absurd heq (ih β₂ (lt_of_lt_of_le h₂ hγ) β₁ hlt)
      · rfl
      · exact absurd heq.symm (ih β₁ (lt_of_lt_of_le h₁ hγ) β₂ hgt)
    intro β hβα
    have hα : ∀ β₁ β₂ (_ : β₁ < α) (_ : β₂ < α), diag c β₁ = diag c β₂ → β₁ = β₂ :=
      hinj α le_rfl
    have hβ : ∀ β₁ β₂ (_ : β₁ < β) (_ : β₂ < β), diag c β₁ = diag c β₂ → β₁ = β₂ :=
      hinj β (le_of_lt hβα)
    rw [diag_eq_of_inj c β hβ, diag_eq_of_inj c α hα]
    refine c.valid (Or.inl ⟨hβα, fun δ hδ => ?_⟩)
    classical
    have hδ' : δ < β := hδ
    simp only [mkSeq, mkVal, hδ', hδ'.trans hβα, ↓reduceDIte]

lemma diag_injective (c : hostGraph.{u}.Coloring ℕ) : Function.Injective (diag c) := by
  intro α β heq
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact absurd heq (diag_ne_of_lt c β α hlt)
  · rfl
  · exact absurd heq.symm (diag_ne_of_lt c α β hgt)

lemma not_coloring_nat.{u} : IsEmpty (hostGraph.{u}.Coloring ℕ) :=
  ⟨fun c => not_countable_omegaOne.{u} (diag_injective c).countable⟩

lemma aleph_one_le_hostGraph_chromaticCardinal.{u} :
    (ℵ₁ : Cardinal.{u}) ≤ chromaticCardinal hostGraph.{u} := by
  refine le_csInf ⟨#(SeqTree.{u}), SeqTree.{u}, rfl, ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩ ?_
  rintro κ ⟨C, rfl, ⟨c⟩⟩
  rw [Cardinal.aleph_one_le_iff]
  by_contra hle
  have hcnt : Countable C := Cardinal.mk_le_aleph0_iff.mp (not_lt.mp hle)
  obtain ⟨e, he⟩ := exists_injective_nat C
  exact not_coloring_nat.{u}.false
    (SimpleGraph.Coloring.mk (fun v => e (c v)) fun h => he.ne (c.valid h))

theorem hostGraph_chromaticCardinal.{u} :
    chromaticCardinal hostGraph.{u} = (ℵ₁ : Cardinal.{u}) :=
  le_antisymm hostGraph_chromaticCardinal_le.{u} aleph_one_le_hostGraph_chromaticCardinal.{u}

lemma hostGraph_aleph0_le_chromaticCardinal.{u} :
    (ℵ₀ : Cardinal.{u}) ≤ chromaticCardinal hostGraph.{u} := by
  rw [hostGraph_chromaticCardinal.{u}]
  exact Cardinal.aleph0_lt_aleph_one.le

/-- Countable coloring of any subgraph `H` of `hostGraph`: map `t` to `some (t.val w.len)` for
a chosen `H`-adjacent strict prefix `w ≺ t`, or to `none` if no such `w` exists. -/
noncomputable def subColor (H : hostGraph.{u}.Subgraph) (t : H.verts) : Option ℕ := by
  classical
  exact if h : ∃ w : H.verts, IsPrefix w.val t.val ∧ H.coe.Adj w t then
    some (t.val.val h.choose.val.len)
  else
    none

lemma subColor_ne_of_isPrefix {H : hostGraph.{u}.Subgraph} (h_tf : H.coe.CliqueFree 3)
    {s t : H.verts} (hpst : IsPrefix s.val t.val) (hadj : H.coe.Adj s t) :
    subColor H s ≠ subColor H t := by
  classical
  intro heq
  have ht : ∃ w : H.verts, IsPrefix w.val t.val ∧ H.coe.Adj w t := ⟨s, hpst, hadj⟩
  have hct : subColor H t = some (t.val.val ht.choose.val.len) := by
    simp only [subColor, ht, ↓reduceDIte]
  by_cases hs : ∃ w : H.verts, IsPrefix w.val s.val ∧ H.coe.Adj w s
  · have hcs : subColor H s = some (s.val.val hs.choose.val.len) := by
      simp only [subColor, hs, ↓reduceDIte]
    rw [hcs, hct, Option.some.injEq] at heq
    set w_s : H.verts := hs.choose
    set w_t : H.verts := ht.choose
    have hw_s : IsPrefix w_s.val s.val ∧ H.coe.Adj w_s s := hs.choose_spec
    have hw_t : IsPrefix w_t.val t.val ∧ H.coe.Adj w_t t := ht.choose_spec
    have hval_eq : t.val.val w_s.val.len = t.val.val w_t.val.len := by
      rw [← hpst.2 w_s.val.len hw_s.1.1, heq]
    have hlen_eq : w_s.val.len = w_t.val.len :=
      t.val.inj_lt w_s.val.len w_t.val.len (hw_s.1.1.trans hpst.1) hw_t.1.1 hval_eq
    have hw_eq : w_s = w_t := by
      apply Subtype.ext
      apply SeqTree.ext_lt hlen_eq
      intro β hβ
      have h1 : IsPrefix w_s.val t.val := hw_s.1.trans hpst
      rw [h1.2 β hβ, hw_t.1.2 β (hlen_eq ▸ hβ)]
    have h3 : H.coe.IsNClique 3 ({w_s, s, t} : Finset H.verts) :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hw_s.2, hw_eq ▸ hw_t.2, hadj⟩
    exact h_tf {w_s, s, t} h3
  · have hcs : subColor H s = none := by simp only [subColor, hs, ↓reduceDIte]
    rw [hcs, hct] at heq
    cases heq

/-- Every triangle-free subgraph of `hostGraph` has countable chromatic cardinal (`≤ ℵ₀`). -/
theorem subgraph_chromaticCardinal_le_aleph0.{u} (H : hostGraph.{u}.Subgraph)
    (h_tf : H.coe.CliqueFree 3) :
    chromaticCardinal H.coe ≤ (ℵ₀ : Cardinal.{u}) := by
  let c : H.coe.Coloring (ULift.{u} (Option ℕ)) :=
    SimpleGraph.Coloring.mk (fun t => ULift.up (subColor H t)) fun {s t} hadj => by
      intro heq
      have hcol : subColor H s = subColor H t := ULift.up.inj heq
      rcases H.adj_sub hadj with hpst | hpts
      · exact subColor_ne_of_isPrefix h_tf hpst hadj hcol
      · exact subColor_ne_of_isPrefix h_tf hpts hadj.symm hcol.symm
  exact (chromaticCardinal_le_of_coloring c).trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance)

/-- Avoiding odd cycles of length `≤ 3` implies being triangle-free (`CliqueFree 3`). -/
lemma cliqueFree_three_of_noShortOddCycle_three {V : Type*} {G : SimpleGraph V}
    (h : NoShortOddCycle G 3) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨v, w, hcyc, hlen⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  have hodd : Odd w.length := hlen ▸ ⟨1, rfl⟩
  have hgt : w.length > 3 := h v w hcyc hodd
  omega

/-- Main refutation of Erdős Problem 740, uniformly in every universe `u`. -/
theorem erdos_740.{u} :
    ¬ ∀ (V : Type u) (G : SimpleGraph V),
      (ℵ₀ : Cardinal.{u}) ≤ chromaticCardinal G →
        ∀ (r : ℕ),
          ∃ (H : G.Subgraph), chromaticCardinal H.coe = chromaticCardinal G ∧
            NoShortOddCycle H.coe r := by
  intro h
  obtain ⟨H, hchrom, hodd⟩ :=
    h SeqTree.{u} hostGraph.{u} hostGraph_aleph0_le_chromaticCardinal.{u} 3
  have hle : chromaticCardinal H.coe ≤ (ℵ₀ : Cardinal.{u}) :=
    subgraph_chromaticCardinal_le_aleph0.{u} H (cliqueFree_three_of_noShortOddCycle_three hodd)
  rw [hchrom, hostGraph_chromaticCardinal.{u}] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

end

#print axioms erdos_740
-- 'Erdos740.erdos_740' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos740
