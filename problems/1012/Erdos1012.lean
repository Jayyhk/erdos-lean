import Mathlib

namespace Erdos1012

/-
# Erdős Problem 1012

Let $k\geq 0$. Let $f(k)$ be such that every graph on $n\geq f(k)$ vertices with at least
\[\binom{n-k-1}{2}+\binom{k+2}{2}+1\]
edges contains a cycle on $n-k$ vertices. Determine or estimate $f(k)$.

`erdos_1012` proves that $f(k) = 1$ works for every $k$: the conclusion holds for all $n \geq 1$.
For $n \leq k+2$ this is because no graph has that many edges.

Formalised by Tyler Wildberger in `TWildberger/erdos-1012-woodall-cycle-thresholds`
(`Solution.lean`); the 7 modules forming its import closure are flattened here in dependency order,
with the `module` and `public` keywords removed. No mathematical content is changed.

Declarations that `erdos_1012` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos1012Proofs/WalkCycles.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# List-Based Simple Paths, Simple Cycles, and Induced Subgraph Edge Partitioning

Provides a clean, dependent-cast-free representation of simple paths (`SimplePath`) and simple
cycles (`SimpleCycle`) as `Nodup` vertex lists, proves equivalence with `cycleLengths`, and
establishes vertex-deletion, disjoint-cut, and cut-vertex wedge-partition identities.
-/

section

open _root_.Finset _root_.SimpleGraph

namespace Erdos1012Proofs

/-- `cycleLengths G` is the set of lengths of cycles in `G` (definitionally identical to
`SimpleGraph.cycleLengths` in `Challenge.lean` and `Solution.lean`). -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- Extremal edge threshold `(n - k - 1).choose 2 + (k + 2).choose 2 + 1` (definitionally identical
to `Erdos1012.edgeThreshold` in `Challenge.lean` and `Solution.lean`). -/
def edgeThreshold (n k : ℕ) : ℕ :=
  (n - k - 1).choose 2 + (k + 2).choose 2 + 1

section AdjChain

variable {V : Type*} (G : SimpleGraph V)

/-- Consecutive vertices in `l` are adjacent in `G`. -/
def AdjChain : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.Adj u v ∧ AdjChain (v :: rest)

@[simp]
theorem adjChain_nil : AdjChain G [] := trivial

@[simp]
theorem adjChain_singleton (u : V) : AdjChain G [u] := trivial

@[simp]
theorem adjChain_cons_cons (u v : V) (rest : List V) :
    AdjChain G (u :: v :: rest) ↔ G.Adj u v ∧ AdjChain G (v :: rest) := Iff.rfl

theorem AdjChain.tail {G : SimpleGraph V} : ∀ {l : List V}, AdjChain G l → AdjChain G l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

theorem adjChain_cons_iff {u : V} {l : List V} :
    AdjChain G (u :: l) ↔ AdjChain G l ∧ ∀ (hl : l ≠ []), G.Adj u (l.head hl) := by
  cases l with
  | nil => simp
  | cons v rest =>
    simp only [adjChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, List.head_cons,
      forall_true_left, and_comm]

theorem adjChain_append {l₁ l₂ : List V} :
    AdjChain G (l₁ ++ l₂) ↔
      AdjChain G l₁ ∧ AdjChain G l₂ ∧
        ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), G.Adj (l₁.getLast h₁) (l₂.head h₂) := by
  induction l₁ with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append, adjChain_singleton, true_and, ne_eq, reduceCtorEq,
        not_false_eq_true, List.getLast_singleton, forall_true_left]
      exact adjChain_cons_iff G
    | cons v rest' =>
      change (G.Adj u v ∧ AdjChain G ((v :: rest') ++ l₂)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨huv, hr₁, hr₂, hlast⟩
        refine ⟨⟨huv, hr₁⟩, hr₂, fun _ h₂ => ?_⟩
        simpa [List.getLast_cons_cons] using hlast (List.cons_ne_nil v rest') h₂
      · rintro ⟨⟨huv, hr₁⟩, hr₂, hlast⟩
        refine ⟨huv, hr₁, hr₂, fun _ h₂ => ?_⟩
        simpa [List.getLast_cons_cons] using hlast (List.cons_ne_nil u (v :: rest')) h₂

theorem AdjChain.append_overlap {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : AdjChain G l₁) (h₂ : AdjChain G l₂)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) (heq : l₁.getLast hne₁ = l₂.head hne₂) :
    AdjChain G (l₁.dropLast ++ l₂) := by
  cases l₁ with
  | nil => contradiction
  | cons u rest =>
    induction rest generalizing u with
    | nil =>
      simpa using h₂
    | cons v rest' ih =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest'), List.cons_append]
      have ⟨huv, hrest⟩ := h₁
      have htail : AdjChain G ((v :: rest').dropLast ++ l₂) :=
        ih (u := v) hrest (List.cons_ne_nil v rest') (by simp at heq; exact heq)
      rw [adjChain_cons_iff]
      refine ⟨htail, fun _ => ?_⟩
      cases rest' with
      | nil =>
        have hv : v = l₂.head hne₂ := by simp at heq; exact heq
        simpa [← hv] using huv
      | cons w rest'' =>
        simpa using huv

theorem AdjChain.reverse {G : SimpleGraph V} : ∀ {l : List V}, AdjChain G l → AdjChain G l.reverse
  | [], _ => trivial
  | [u], _ => by simp
  | u :: v :: rest, ⟨huv, hrest⟩ => by
    rw [List.reverse_cons, adjChain_append]
    refine ⟨hrest.reverse, adjChain_singleton G u, fun h₁ _ => ?_⟩
    have hlast : (v :: rest).reverse.getLast h₁ = v := by simp
    rw [hlast, List.head_singleton]
    exact huv.symm

theorem AdjChain.take {G : SimpleGraph V} :
    ∀ (k : ℕ) {l : List V}, AdjChain G l → AdjChain G (l.take k)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | _ + 1, [_], _ => by simp
  | 0 + 1, _ :: _ :: _, _ => trivial
  | k + 1 + 1, _ :: _ :: _, ⟨huv, hrest⟩ => ⟨huv, AdjChain.take (k + 1) hrest⟩

theorem AdjChain.drop {G : SimpleGraph V} :
    ∀ (k : ℕ) {l : List V}, AdjChain G l → AdjChain G (l.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, _ :: _, h => AdjChain.drop k h.tail

theorem AdjChain.dropLast {G : SimpleGraph V} {l : List V} (h : AdjChain G l) :
    AdjChain G l.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take _

theorem AdjChain.mono {G H : SimpleGraph V} (hle : G ≤ H) :
    ∀ {l : List V}, AdjChain G l → AdjChain H l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨huv, hrest⟩ => ⟨hle huv, hrest.mono hle⟩

theorem AdjChain.map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y)) :
    ∀ {l : List V}, AdjChain G l → AdjChain H (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨huv, hrest⟩ => ⟨hf huv, hrest.map f hf⟩

theorem AdjChain.getElem_adj {G : SimpleGraph V} :
    ∀ {l : List V}, AdjChain G l → ∀ (i : ℕ) (hi : i + 1 < l.length),
      G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, ⟨huv, _⟩, 0, _ => huv
  | _ :: _ :: _, ⟨_, hrest⟩, i + 1, hi =>
    hrest.getElem_adj i (by simpa using hi)

theorem adjChain_of_getElem {G : SimpleGraph V} :
    ∀ (l : List V),
      (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)) →
      AdjChain G l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: v :: rest, h =>
    ⟨h 0 (by simp), adjChain_of_getElem (v :: rest) (fun i hi => h (i + 1) (by simpa using hi))⟩

end AdjChain

section SimplePathAndCycle

variable {V : Type*}

/-- A nonempty simple vertex path in `G`. -/
structure SimplePath (G : SimpleGraph V) (l : List V) : Prop where
  nonempty : l ≠ []
  nodup : l.Nodup
  chain : AdjChain G l

/-- A simple cycle of length `≥ 3` represented as its `Nodup` list of vertices in cyclic order. -/
structure SimpleCycle (G : SimpleGraph V) (c : List V) : Prop where
  three_le : 3 ≤ c.length
  nodup : c.Nodup
  chain : AdjChain G c
  close : ∀ (h : c ≠ []), G.Adj (c.getLast h) (c.head h)

theorem SimpleCycle.nonempty {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) : c ≠ [] := by
  intro h
  have := hc.three_le
  simp [h] at this

theorem SimplePath.singleton (G : SimpleGraph V) (u : V) : SimplePath G [u] :=
  ⟨List.cons_ne_nil u [], List.nodup_singleton u, trivial⟩

theorem SimplePath.reverse {G : SimpleGraph V} {l : List V} (hl : SimplePath G l) :
    SimplePath G l.reverse :=
  ⟨by simpa using hl.nonempty, List.nodup_reverse.2 hl.nodup, hl.chain.reverse⟩

theorem SimplePath.mono {G H : SimpleGraph V} (hle : G ≤ H) {l : List V} (hl : SimplePath G l) :
    SimplePath H l :=
  ⟨hl.nonempty, hl.nodup, hl.chain.mono hle⟩

theorem SimpleCycle.map_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    {c : List V} (hc : SimpleCycle G c) : SimpleCycle H (c.map f) := by
  refine ⟨by simpa using hc.three_le, hc.nodup.map hinj, hc.chain.map f hf, fun h => ?_⟩
  have hne : c ≠ [] := hc.nonempty
  rw [List.getLast_map h, List.head_map h]
  exact hf (hc.close hne)

theorem SimplePath.take {G : SimpleGraph V} {l : List V} (hl : SimplePath G l)
    {k : ℕ} (hk : 1 ≤ k) : SimplePath G (l.take k) := by
  refine ⟨?_, hl.nodup.sublist (List.take_sublist k l), hl.chain.take k⟩
  cases l with
  | nil => exact absurd rfl hl.nonempty
  | cons u rest =>
    cases k with
    | zero => omega
    | succ k' => simp

theorem SimplePath.drop {G : SimpleGraph V} {l : List V} (hl : SimplePath G l)
    {k : ℕ} (hk : k < l.length) : SimplePath G (l.drop k) := by
  refine ⟨?_, hl.nodup.sublist (List.drop_sublist k l), hl.chain.drop k⟩
  intro h
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  omega

theorem SimplePath.append_adj {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : SimplePath G l₁) (h₂ : SimplePath G l₂)
    (hdisj : l₁.Disjoint l₂) (hadj : G.Adj (l₁.getLast h₁.nonempty) (l₂.head h₂.nonempty)) :
    SimplePath G (l₁ ++ l₂) := by
  refine ⟨by simp [h₁.nonempty], List.nodup_append'.2 ⟨h₁.nodup, h₂.nodup, hdisj⟩, ?_⟩
  exact (adjChain_append G).2 ⟨h₁.chain, h₂.chain, fun _ _ => hadj⟩

theorem SimplePath.splice {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : SimplePath G l₁) (h₂ : SimplePath G l₂)
    (heq : l₁.getLast h₁.nonempty = l₂.head h₂.nonempty)
    (hdisj : l₁.dropLast.Disjoint l₂) :
    SimplePath G (l₁.dropLast ++ l₂) := by
  refine ⟨by simp [h₂.nonempty], ?_, AdjChain.append_overlap h₁.chain h₂.chain h₁.nonempty h₂.nonempty heq⟩
  exact List.nodup_append'.2 ⟨h₁.nodup.sublist (List.dropLast_sublist l₁), h₂.nodup, hdisj⟩

/-- Build a `G.Walk` from a nonempty `AdjChain` list, with exact `support` equality. -/
def adjChainToWalk {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []), AdjChain G l → G.Walk (l.head hne) (l.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | _ :: v :: rest, _, ⟨huv, hrest⟩ =>
    Walk.cons huv (adjChainToWalk (v :: rest) (List.cons_ne_nil v rest) hrest)

@[simp]
theorem support_adjChainToWalk {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (hc : AdjChain G l),
      (adjChainToWalk l hne hc).support = l
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | u :: v :: rest, _, ⟨_, hrest⟩ =>
    congrArg (u :: ·) (support_adjChainToWalk (v :: rest) (List.cons_ne_nil v rest) hrest)

@[simp]
theorem length_adjChainToWalk {G : SimpleGraph V} (l : List V) (hne : l ≠ []) (hc : AdjChain G l) :
    (adjChainToWalk l hne hc).length = l.length - 1 := by
  have h := congrArg List.length (support_adjChainToWalk l hne hc)
  rw [Walk.length_support] at h
  omega

theorem walk_support_adjChain {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    AdjChain G w.support := by
  induction w with
  | nil => trivial
  | cons h p ih =>
    rw [Walk.support_cons]
    exact (adjChain_cons_iff G).2 ⟨ih, fun hne => by rwa [Walk.head_support]⟩

/-- Prepending an edge `u ~ v` to a path `p : G.Walk v u` of length `≥ 2` yields a simple cycle. -/
theorem cons_isCycle_of_isPath_of_two_le {G : SimpleGraph V} {u v : V}
    (p : G.Walk v u) (h : G.Adj u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, fun hmem => ?_⟩
  cases p with
  | nil => simp at hlen
  | cons h₁ q =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    have hnodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    rcases hmem with heq | hqmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨huw, _⟩
      · exact h.ne h1
      · subst huw
        have hqnil : q.Nil := Walk.isPath_iff_nil.1 hp.of_cons
        cases hqnil
        simp at hlen
    · have hvu : s(v, u) ∈ q.edges := Sym2.eq_swap ▸ hqmem
      exact hnodup.1 (Walk.fst_mem_support_of_mem_edges q hvu)

theorem SimpleCycle.mem_cycleLengths {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) :
    c.length ∈ cycleLengths G := by
  match c, hc with
  | [], hc => exact absurd rfl hc.nonempty
  | [_], hc =>
    have := hc.three_le
    simp at this
  | [_, _], hc =>
    have := hc.three_le
    simp at this
  | u :: v :: w :: rest, hc =>
    have ⟨huv, htail_chain⟩ := hc.chain
    have hclose : G.Adj ((v :: w :: rest).getLast (List.cons_ne_nil v _)) u := by
      simpa using hc.close (List.cons_ne_nil u _)
    let pList : List V := (v :: w :: rest) ++ [u]
    have hp_ne : pList ≠ [] := by simp [pList]
    have hp_chain : AdjChain G pList :=
      (adjChain_append G).2 ⟨htail_chain, trivial, fun _ _ => by simpa using hclose⟩
    have hp_nodup : pList.Nodup := by
      have hcn := hc.nodup
      rw [List.nodup_cons] at hcn
      exact List.nodup_append.2 ⟨hcn.2, List.nodup_singleton u, fun x hx y hy hxy => by
        simp only [List.mem_singleton] at hy
        subst hy hxy
        exact hcn.1 hx⟩
    let pw := adjChainToWalk pList hp_ne hp_chain
    have hhead : pList.head hp_ne = v := rfl
    have hlast : pList.getLast hp_ne = u := by simp [pList]
    let pw' : G.Walk v u := pw.copy hhead hlast
    have hpw_path : pw'.IsPath := by
      rw [Walk.isPath_copy]
      exact Walk.IsPath.mk' (by simpa [pw] using hp_nodup)
    have hpw_len : pw'.length = rest.length + 2 := by
      rw [Walk.length_copy, length_adjChainToWalk]
      simp [pList]
    have h2 : 2 ≤ pw'.length := by omega
    have hcyc : (Walk.cons huv pw').IsCycle :=
      cons_isCycle_of_isPath_of_two_le pw' huv hpw_path h2
    refine ⟨u, Walk.cons huv pw', hcyc, ?_⟩
    simp [Walk.length_cons, hpw_len]

theorem exists_simpleCycle_of_mem_cycleLengths {G : SimpleGraph V} {m : ℕ}
    (hm : m ∈ cycleLengths G) : ∃ c : List V, SimpleCycle G c ∧ c.length = m := by
  rcases hm with ⟨a, w, hw, rfl⟩
  let c := w.support.dropLast
  have hlen : c.length = w.length := by simp [c]
  have h3 : 3 ≤ c.length := hlen ▸ hw.three_le_length
  have hnodup : c.Nodup := hw.nodup_dropLast_support
  have hsupp_chain : AdjChain G w.support := walk_support_adjChain w
  have hc_chain : AdjChain G c := hsupp_chain.dropLast
  refine ⟨c, ⟨h3, hnodup, hc_chain, fun hcne => ?_⟩, hlen⟩
  have hsupp_eq : w.support = c ++ [a] := by
    have hlast : w.support.getLast (Walk.support_ne_nil w) = a := Walk.getLast_support w
    have hdl := List.dropLast_append_getLast (Walk.support_ne_nil w)
    rw [hlast] at hdl
    exact hdl.symm
  rw [hsupp_eq, adjChain_append] at hsupp_chain
  have hadj_last : G.Adj (c.getLast hcne) a := by
    simpa using hsupp_chain.2.2 hcne (List.cons_ne_nil a [])
  have hhead_c : c.head hcne = a := by
    have hhead_w : w.support.head (Walk.support_ne_nil w) = a := Walk.head_support w
    have hhead_app : (c ++ [a]).head (by simp [hcne]) = c.head hcne := List.head_append_of_ne_nil _
    simpa [hsupp_eq, hhead_app] using hhead_w
  rwa [hhead_c]

theorem mem_cycleLengths_iff_exists_simpleCycle (G : SimpleGraph V) (m : ℕ) :
    m ∈ cycleLengths G ↔ ∃ c : List V, SimpleCycle G c ∧ c.length = m :=
  ⟨exists_simpleCycle_of_mem_cycleLengths, fun ⟨_, hc, hlen⟩ => hlen ▸ hc.mem_cycleLengths⟩

theorem cycleLengths_subset_of_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : Function.Injective f) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y)) :
    cycleLengths G ⊆ cycleLengths H := by
  intro m hm
  rcases (mem_cycleLengths_iff_exists_simpleCycle G m).1 hm with ⟨c, hc, rfl⟩
  exact (mem_cycleLengths_iff_exists_simpleCycle H _).2
    ⟨c.map f, hc.map_injective f hinj hf, List.length_map f⟩

/-- Rotate a simple cycle `c` by `k` steps (`c.drop k ++ c.take k`). -/
theorem SimpleCycle.rotate {G : SimpleGraph V} {c : List V} (hc : SimpleCycle G c) (k : ℕ) :
    SimpleCycle G (c.drop k ++ c.take k) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using hc
  by_cases hkl : c.length ≤ k
  · have hd : c.drop k = [] := List.drop_eq_nil_of_le hkl
    have ht : c.take k = c := List.take_of_length_le hkl
    simpa [hd, ht] using hc
  have hlt : k < c.length := Nat.lt_of_not_ge hkl
  have hperm : (c.drop k ++ c.take k).Perm c := by
    simpa [List.take_append_drop] using List.perm_append_comm (l₁ := c.drop k) (l₂ := c.take k)
  have hlen : (c.drop k ++ c.take k).length = c.length := hperm.length_eq
  have hd_ne : c.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have ht_ne : c.take k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨hlen ▸ hc.three_le, hperm.nodup_iff.2 hc.nodup, ?_, fun hne => ?_⟩
  · rw [adjChain_append]
    refine ⟨hc.chain.drop k, hc.chain.take k, fun _ _ => ?_⟩
    have hlast_d : (c.drop k).getLast hd_ne = c.getLast hc.nonempty :=
      List.getLast_drop hd_ne
    have hhead_t : (c.take k).head ht_ne = c.head hc.nonempty :=
      List.head_take ht_ne
    rw [hlast_d, hhead_t]
    exact hc.close hc.nonempty
  · have hsplit : c = c.take k ++ c.drop k := (List.take_append_drop k c).symm
    have hchain_split := hc.chain
    rw [hsplit, adjChain_append] at hchain_split
    have hadj_mid : G.Adj ((c.take k).getLast ht_ne) ((c.drop k).head hd_ne) :=
      hchain_split.2.2 ht_ne hd_ne
    have hlast_rot : (c.drop k ++ c.take k).getLast hne = (c.take k).getLast ht_ne :=
      List.getLast_append_of_ne_nil _ ht_ne
    have hhead_rot : (c.drop k ++ c.take k).head hne = (c.drop k).head hd_ne :=
      List.head_append_of_ne_nil _
    rw [hlast_rot, hhead_rot]
    exact hadj_mid

/-- Every clique of size `≥ l` (`l ≥ 3`) in `G` produces a cycle of length `l` in `G`. -/
theorem mem_cycleLengths_of_cliqueFinset {G : SimpleGraph V} [DecidableEq V]
    {S : Finset V} (hclq : G.IsClique (S : Set V)) {l : ℕ} (hl3 : 3 ≤ l) (hls : l ≤ S.card) :
    l ∈ cycleLengths G := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hls
  have hTclq : G.IsClique (T : Set V) := hclq.subset (Finset.coe_subset.2 hTS)
  let cl := T.toList
  have hclen : cl.length = l := by simp [cl, hTcard]
  have hcnodup : cl.Nodup := Finset.nodup_toList T
  have hcyc : SimpleCycle G cl := by
    refine ⟨hclen ▸ hl3, hcnodup, adjChain_of_getElem cl fun i hi => ?_, fun hne => ?_⟩
    · have hi0 : cl[i]'(Nat.lt_of_succ_lt hi) ∈ T := Finset.mem_toList.1 (List.getElem_mem _)
      have hi1 : cl[i + 1]'hi ∈ T := Finset.mem_toList.1 (List.getElem_mem _)
      have hne_elem : cl[i]'(Nat.lt_of_succ_lt hi) ≠ cl[i + 1]'hi :=
        (List.Nodup.getElem_inj_iff hcnodup).not.2 (by omega)
      exact hTclq hi0 hi1 hne_elem
    · have hlast_mem : cl.getLast hne ∈ T := Finset.mem_toList.1 (List.getLast_mem hne)
      have hhead_mem : cl.head hne ∈ T := Finset.mem_toList.1 (List.head_mem hne)
      have hne_ends : cl.getLast hne ≠ cl.head hne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        exact (List.Nodup.getElem_inj_iff hcnodup).not.2 (by omega)
      exact hTclq hlast_mem hhead_mem hne_ends
  rw [← hclen]
  exact hcyc.mem_cycleLengths

end SimplePathAndCycle

section InducedAndEdgePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting vertex `v` from `G` via `G.induce {x | x ≠ v}` removes exactly `G.degree v` edges. -/
theorem card_edgeFinset_induce_compl_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let H := G.induce {x : V | x ≠ v}
  let f : Sym2 {x : V | x ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
  have hdisj : Disjoint (H.edgeFinset.image f) (G.incidenceFinset v) := by
    rw [Finset.disjoint_left]
    intro e he_im he_inc
    rcases Finset.mem_image.1 he_im with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      have hv_inc : s(a.val, b.val) ∈ G.incidenceSet v := by
        simpa [f, mem_incidenceFinset] using he_inc
      have hv_mem : v ∈ (s(a.val, b.val) : Sym2 V) := hv_inc.2
      rw [Sym2.mem_iff] at hv_mem
      rcases hv_mem with h1 | h2
      · exact a.prop h1.symm
      · exact b.prop h2.symm
  have hunion : H.edgeFinset.image f ∪ G.incidenceFinset v = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, Finset.mem_image, mem_incidenceFinset, mem_edgeFinset]
      constructor
      · rintro (⟨e', he', heq⟩ | hinc)
        · induction e' using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x.val y.val := by simpa [H] using he'
            have hs : s(x.val, y.val) = s(a, b) := by simpa [f] using heq
            rw [← hs]
            exact hxy
        · exact hinc.1
      · intro hab
        by_cases hv : v ∈ s(a, b)
        · right
          exact ⟨hab, hv⟩
        · left
          rw [Sym2.mem_iff, not_or] at hv
          exact ⟨s(⟨a, Ne.symm hv.1⟩, ⟨b, Ne.symm hv.2⟩), hab, rfl⟩
  rw [← G.card_incidenceFinset_eq_degree v, ← Finset.card_image_of_injective _ hf_inj,
    ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Disjoint union decomposition (`V = A ⊔ B` with no cross edges): edges add. -/
theorem card_edgeFinset_of_disjoint_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  classical
  let fA : Sym2 (A : Set V) → Sym2 V := Sym2.map Subtype.val
  let fB : Sym2 (B : Set V) → Sym2 V := Sym2.map Subtype.val
  have hfA : Function.Injective fA := Sym2.map.injective Subtype.coe_injective
  have hfB : Function.Injective fB := Sym2.map.injective Subtype.coe_injective
  let EA := (G.induce (A : Set V)).edgeFinset.image fA
  let EB := (G.induce (B : Set V)).edgeFinset.image fB
  have hEd : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.1 heA with ⟨eA, _, rfl⟩
    rcases Finset.mem_image.1 heB with ⟨eB, _, heq⟩
    induction eA using Sym2.ind with
    | _ a₁ a₂ =>
      induction eB using Sym2.ind with
      | _ b₁ b₂ =>
        have hs : s(b₁.val, b₂.val) = s(a₁.val, a₂.val) := by simpa [fA, fB] using heq
        have ha_in : a₁.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_left a₁.val a₂.val
        rw [Sym2.mem_iff] at ha_in
        rcases ha_in with h1 | h2
        · exact Finset.disjoint_left.1 hdisj a₁.prop (h1 ▸ b₁.prop)
        · exact Finset.disjoint_left.1 hdisj a₁.prop (h2 ▸ b₂.prop)
  have hEu : EA ∪ EB = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro (⟨eA, hadj, heq⟩ | ⟨eB, hadj, heq⟩)
        · induction eA using Sym2.ind with
          | _ a₁ a₂ =>
            have hs : s(a₁.val, a₂.val) = s(x, y) := by simpa [fA] using heq
            rw [← hs]; exact hadj
        · induction eB using Sym2.ind with
          | _ b₁ b₂ =>
            have hs : s(b₁.val, b₂.val) = s(x, y) := by simpa [fB] using heq
            rw [← hs]; exact hadj
      · intro hxy
        have hx : x ∈ A ∪ B := huniv ▸ Finset.mem_univ x
        have hy : y ∈ A ∪ B := huniv ▸ Finset.mem_univ y
        rw [Finset.mem_union] at hx hy
        rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
        · left; exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), hxy, rfl⟩
        · exact absurd hxy (hcross x hxA y hyB)
        · exact absurd hxy.symm (hcross y hyA x hxB)
        · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hxy, rfl⟩
  rw [← hEu, Finset.card_union_of_disjoint hEd,
    Finset.card_image_of_injective _ hfA, Finset.card_image_of_injective _ hfB]

/-- Cut-vertex wedge decomposition (`V \ {v} = A ⊔ B` with no edges between `A` and `B`):
edges equal `e(G[A ∪ {v}]) + e(G[B ∪ {v}])`. -/
theorem card_edgeFinset_of_cutVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (A B : Finset V) (hvA : v ∉ A) (hvB : v ∉ B) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Finset.univ.erase v) (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card =
      (G.induce (↑(insert v A) : Set V)).edgeFinset.card +
      (G.induce (↑(insert v B) : Set V)).edgeFinset.card := by
  classical
  let _ := hvA
  let _ := hvB
  let fA : Sym2 (↑(insert v A) : Set V) → Sym2 V := Sym2.map Subtype.val
  let fB : Sym2 (↑(insert v B) : Set V) → Sym2 V := Sym2.map Subtype.val
  have hfA : Function.Injective fA := Sym2.map.injective Subtype.coe_injective
  have hfB : Function.Injective fB := Sym2.map.injective Subtype.coe_injective
  let EA := (G.induce (↑(insert v A) : Set V)).edgeFinset.image fA
  let EB := (G.induce (↑(insert v B) : Set V)).edgeFinset.image fB
  have hAB_inter : insert v A ∩ insert v B = {v} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | hxA, h2 | hxB⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd hxB (Finset.disjoint_left.1 hdisj hxA)
    · intro hxv
      exact ⟨Or.inl hxv, Or.inl hxv⟩
  have hEd : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.1 heA with ⟨eA, hadjA, rfl⟩
    rcases Finset.mem_image.1 heB with ⟨eB, _, heq⟩
    induction eA using Sym2.ind with
    | _ a₁ a₂ =>
      induction eB using Sym2.ind with
      | _ b₁ b₂ =>
        have hadj_val : G.Adj a₁.val a₂.val := by simpa using hadjA
        have hs : s(b₁.val, b₂.val) = s(a₁.val, a₂.val) := by simpa [fA, fB] using heq
        have ha₁_B : a₁.val ∈ insert v B := by
          have : a₁.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_left a₁.val a₂.val
          rw [Sym2.mem_iff] at this
          rcases this with h1 | h2
          · exact h1 ▸ b₁.prop
          · exact h2 ▸ b₂.prop
        have ha₂_B : a₂.val ∈ insert v B := by
          have : a₂.val ∈ s(b₁.val, b₂.val) := hs.symm ▸ Sym2.mem_mk_right a₁.val a₂.val
          rw [Sym2.mem_iff] at this
          rcases this with h1 | h2
          · exact h1 ▸ b₁.prop
          · exact h2 ▸ b₂.prop
        have h₁ : a₁.val = v := Finset.mem_singleton.1 (hAB_inter ▸ Finset.mem_inter.2 ⟨a₁.prop, ha₁_B⟩)
        have h₂ : a₂.val = v := Finset.mem_singleton.1 (hAB_inter ▸ Finset.mem_inter.2 ⟨a₂.prop, ha₂_B⟩)
        exact hadj_val.ne (h₁.trans h₂.symm)
  have hEu : EA ∪ EB = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro (⟨eA, hadj, heq⟩ | ⟨eB, hadj, heq⟩)
        · induction eA using Sym2.ind with
          | _ a₁ a₂ =>
            have hs : s(a₁.val, a₂.val) = s(x, y) := by simpa [fA] using heq
            rw [← hs]; exact hadj
        · induction eB using Sym2.ind with
          | _ b₁ b₂ =>
            have hs : s(b₁.val, b₂.val) = s(x, y) := by simpa [fB] using heq
            rw [← hs]; exact hadj
      · intro hxy
        have classify : ∀ z : V, z = v ∨ z ∈ A ∨ z ∈ B := fun z => by
          by_cases hzv : z = v
          · exact Or.inl hzv
          · have : z ∈ A ∪ B := huniv ▸ Finset.mem_erase.2 ⟨hzv, Finset.mem_univ z⟩
            exact Or.inr (Finset.mem_union.1 this)
        rcases classify x with hx_v | hxA | hxB <;> rcases classify y with hy_v | hyA | hyB
        · exact absurd (hx_v.trans hy_v.symm) hxy.ne
        · left; exact ⟨s(⟨x, hx_v ▸ Finset.mem_insert_self v A⟩, ⟨y, Finset.mem_insert_of_mem hyA⟩), hxy, rfl⟩
        · right; exact ⟨s(⟨x, hx_v ▸ Finset.mem_insert_self v B⟩, ⟨y, Finset.mem_insert_of_mem hyB⟩), hxy, rfl⟩
        · left; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxA⟩, ⟨y, hy_v ▸ Finset.mem_insert_self v A⟩), hxy, rfl⟩
        · left; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxA⟩, ⟨y, Finset.mem_insert_of_mem hyA⟩), hxy, rfl⟩
        · exact absurd hxy (hcross x hxA y hyB)
        · right; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxB⟩, ⟨y, hy_v ▸ Finset.mem_insert_self v B⟩), hxy, rfl⟩
        · exact absurd hxy.symm (hcross y hyA x hxB)
        · right; exact ⟨s(⟨x, Finset.mem_insert_of_mem hxB⟩, ⟨y, Finset.mem_insert_of_mem hyB⟩), hxy, rfl⟩
  rw [← hEu, Finset.card_union_of_disjoint hEd,
    Finset.card_image_of_injective _ hfA, Finset.card_image_of_injective _ hfB]

end InducedAndEdgePartitions

end Erdos1012Proofs

end
end

/-! ### Upstream module `Erdos1012Proofs/TwoConnectedStepping.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Two-Path Stepping Lemma Along a Spine Path (`TwoConnectedStepping.lean`)

Proves an elementary, self-contained two-disjoint-paths stepping theorem along a given simple spine
path `P` without invoking Menger's theorem or max-flow libraries. Used both in Kopylov's
2-connected circumference disintegration proof and in Bondy's outside-cycle edge bound.
-/

namespace Erdos1012Proofs

/-- Given any simple path `w` from `Left` to `Right` (disjoint sets) avoiding `Forbidden`, trimming
at the first hit in `Right` and then the last hit in `Left` produces a simple path `W` whose *only*
vertex in `Left` is `W.head` and whose *only* vertex in `Right` is `W.getLast`. -/
theorem exists_clean_bridge {V : Type*} {G : SimpleGraph V} {Left Right : Set V}
    [DecidablePred (· ∈ Left)] [DecidablePred (· ∈ Right)]
    (hLR : Disjoint Left Right) {Forbidden : Set V}
    {w : List V} (hw : SimplePath G w)
    (hhead : w.head hw.nonempty ∈ Left) (hlast : w.getLast hw.nonempty ∈ Right)
    (hforb : ∀ x ∈ w, x ∉ Forbidden) :
    ∃ W : List V, ∃ hW : SimplePath G W,
      2 ≤ W.length ∧
      W.head hW.nonempty ∈ Left ∧
      W.getLast hW.nonempty ∈ Right ∧
      (∀ x ∈ W, x ∉ Forbidden) ∧
      (∀ i : ℕ, (hi : i < W.length) → W[i]'hi ∈ Left → i = 0) ∧
      (∀ i : ℕ, (hi : i < W.length) → W[i]'hi ∈ Right → i = W.length - 1) := by
  have hexR : ∃ i : ℕ, ∃ hi : i < w.length, w[i]'hi ∈ Right := by
    refine ⟨w.length - 1, Nat.sub_lt (List.length_pos_iff.2 hw.nonempty) Nat.one_pos, ?_⟩
    simpa [List.getLast_eq_getElem] using hlast
  let i₀ := Nat.find hexR
  have hi₀_spec := Nat.find_spec hexR
  have hi₀_lt : i₀ < w.length := hi₀_spec.1
  have hi₀_R : w[i₀]'hi₀_lt ∈ Right := hi₀_spec.2
  have hi₀_min : ∀ r : ℕ, (hr : r < i₀) → w[r]'(lt_trans hr hi₀_lt) ∉ Right := by
    intro r hr hmem
    exact Nat.find_min hexR hr ⟨lt_trans hr hi₀_lt, hmem⟩
  let w₁ := w.take (i₀ + 1)
  have hw₁ : SimplePath G w₁ := hw.take (Nat.succ_le_succ (Nat.zero_le i₀))
  have hw₁_len : w₁.length = i₀ + 1 := by simp [w₁]; omega
  have hw₁_0 : w₁[0]'(by omega) ∈ Left := by
    have : w₁[0]'(by omega) = w.head hw.nonempty := by
      simp [w₁, List.head_eq_getElem]
    rwa [this]
  have hexL : ∃ d : ℕ, ∃ _ : d ≤ i₀, w₁[i₀ - d]'(by omega) ∈ Left :=
    ⟨i₀, le_refl i₀, by
      have h0 : w₁[i₀ - i₀]'(by omega) = w₁[0]'(by omega) := by congr 1; omega
      rwa [h0]⟩
  let d₀ := Nat.find hexL
  have hd₀_spec := Nat.find_spec hexL
  have hd₀_le : d₀ ≤ i₀ := hd₀_spec.1
  let j₀ := i₀ - d₀
  have hj₀_L : w₁[j₀]'(by omega) ∈ Left := hd₀_spec.2
  have hj₀_lt : j₀ < i₀ := by
    by_contra hge
    have heq : j₀ = i₀ := by omega
    have h1 : w₁[j₀]'(by omega) = w₁[i₀]'(by omega) := by congr 1
    have h2 : w₁[i₀]'(by omega) = w[i₀]'hi₀_lt := by simp [w₁]
    have hL : w[i₀]'hi₀_lt ∈ Left := by rwa [← h2, ← h1]
    exact Set.disjoint_left.1 hLR hL hi₀_R
  have hj₀_max : ∀ r : ℕ, j₀ < r → (hr : r ≤ i₀) → w₁[r]'(by omega) ∉ Left := by
    intro r hjr hri hmem
    have hd_lt : i₀ - r < d₀ := by omega
    have hget_eq : w₁[i₀ - (i₀ - r)]'(by omega) = w₁[r]'(by omega) := by congr 1; omega
    exact Nat.find_min hexL hd_lt ⟨Nat.sub_le i₀ r, by rwa [hget_eq]⟩
  let W := w₁.drop j₀
  have hW : SimplePath G W := hw₁.drop (by omega)
  have hW_len : W.length = i₀ + 1 - j₀ := by simp [W, hw₁_len]
  have hW_2 : 2 ≤ W.length := by omega
  have hW_sub : ∀ x ∈ W, x ∈ w := fun x hx =>
    List.mem_of_mem_take (List.mem_of_mem_drop hx)
  refine ⟨W, hW, hW_2, ?_, ?_, fun x hx => hforb x (hW_sub x hx), ?_, ?_⟩
  · rw [List.head_eq_getElem]
    have h0 : W[0]'(by omega) = w₁[j₀]'(by omega) := by simp [W]
    rwa [h0]
  · rw [List.getLast_eq_getElem]
    have h1 : W[W.length - 1]'(by omega) = w₁[j₀ + (W.length - 1)]'(by omega) := by
      simp [W]
    have h2 : w₁[j₀ + (W.length - 1)]'(by omega) = w₁[i₀]'(by omega) := by congr 1; omega
    have h3 : w₁[i₀]'(by omega) = w[i₀]'hi₀_lt := by simp [w₁]
    rwa [h1, h2, h3]
  · intro i hi hmemL
    by_contra hi0
    have h1 : W[i]'hi = w₁[j₀ + i]'(by omega) := by simp [W]
    rw [h1] at hmemL
    exact hj₀_max (j₀ + i) (by omega) (by omega) hmemL
  · intro i hi hmemR
    by_contra hine
    have h1 : W[i]'hi = w[j₀ + i]'(by omega) := by simp [W, w₁]
    rw [h1] at hmemR
    exact hi₀_min (j₀ + i) (by omega) hmemR

section SpineStepping

/-- Slice `P[i .. j]` (`i ≤ j < P.length`) of a `SimplePath G P` is a `SimplePath` from `P[i]`
to `P[j]` whose vertices are precisely `{P[k] | i ≤ k ≤ j}`. -/
theorem simplePath_slice {V : Type*} {G : SimpleGraph V} {P : List V} (hP : SimplePath G P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    SimplePath G ((P.drop i).take (j - i + 1)) ∧
    ((P.drop i).take (j - i + 1)).length = j - i + 1 ∧
    (∀ hne, ((P.drop i).take (j - i + 1)).head hne = P[i]'(by omega)) ∧
    (∀ hne, ((P.drop i).take (j - i + 1)).getLast hne = P[j]'hj) ∧
    (∀ x, x ∈ (P.drop i).take (j - i + 1) ↔
      ∃ k : ℕ, ∃ hk : k < P.length, i ≤ k ∧ k ≤ j ∧ P[k]'hk = x) := by
  have hdrop : SimplePath G (P.drop i) := hP.drop (by omega)
  have hslice : SimplePath G ((P.drop i).take (j - i + 1)) := hdrop.take (by omega)
  have hlen : ((P.drop i).take (j - i + 1)).length = j - i + 1 := by simp; omega
  refine ⟨hslice, hlen, ?_, ?_, ?_⟩
  · intro hne
    rw [List.head_eq_getElem]
    simp
  · intro hne
    rw [List.getLast_eq_getElem]
    simp [hlen]
    congr 1; omega
  · intro x
    rw [List.mem_iff_getElem]
    simp only [hlen]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨i + r, by omega, by omega, by omega, ?_⟩
      simp
    · rintro ⟨k, hk, hik, hkj, rfl⟩
      refine ⟨k - i, by omega, ?_⟩
      have hsum : i + (k - i) = k := by omega
      simp [hsum]

variable {V : Type*} [DecidableEq V]

/-- Helper packaging the two-path invariant at frontier index `q` (`a < q < P.length`) along
a simple spine path `P`. -/
private structure SpinePair {G : SimpleGraph V} (P : List V) (S : Finset V) (a p q : ℕ) : Prop where
  hap : a ≤ p
  hpq : p < q
  hq_lt : q < P.length
  exists_paths :
    ∃ (u : V) (R_lo R_hi : List V) (hRlo : SimplePath G R_lo) (hRhi : SimplePath G R_hi),
      u ∈ S.erase (P[a]'(by omega)) ∧
      R_lo.Disjoint R_hi ∧
      ((R_lo.head hRlo.nonempty = P[a]'(by omega) ∧ R_hi.head hRhi.nonempty = u) ∨
       (R_lo.head hRlo.nonempty = u ∧ R_hi.head hRhi.nonempty = P[a]'(by omega))) ∧
      R_lo.getLast hRlo.nonempty = P[p]'(by omega) ∧
      R_hi.getLast hRhi.nonempty = P[q]'(by omega) ∧
      (∀ x ∈ R_lo, x ∈ S → x = R_lo.head hRlo.nonempty) ∧
      (∀ x ∈ R_hi, x ∈ S → x = R_hi.head hRhi.nonempty) ∧
      (∀ k : ℕ, (hk : k < P.length) → p < k → P[k]'hk ∉ R_lo) ∧
      (∀ k : ℕ, (hk : k < P.length) → p < k → k ≠ q → P[k]'hk ∉ R_hi)

/--
**Two-Path Spine Stepping Theorem:**
Let `P` be a simple path in `G`, `S` a vertex finset containing `P[a]` and disjoint from
`{P[k] | a < k < P.length}`, and `a ≤ b` with `b + 1 < P.length`.
Suppose that for every `q ∈ [a, b]`, deleting the single vertex `P[q]` does not disconnect
`S.erase P[q]` from `{P[k] | q < k < P.length}`.
Then there exist `u ∈ S.erase P[a]`, `β` with `b < β < P.length`, and two vertex-disjoint simple
paths `R_b, R_β` connecting `{u, P[a]}` to `P[b]` and `P[β]` respectively, whose internal vertices
avoid `S ∪ {P[k] | b ≤ k < P.length}`.
-/
theorem exists_two_disjoint_paths_along_spine {G : SimpleGraph V}
    {P : List V} (hP : SimplePath G P) {S : Finset V} {a b : ℕ}
    (hab : a ≤ b) (hb_lt : b + 1 < P.length)
    (haS : P[a]'(by omega) ∈ S)
    (hPS_disj : ∀ k : ℕ, (hk : k < P.length) → a < k → P[k]'hk ∉ S)
    (hcut : ∀ q : ℕ, (hq_lo : a ≤ q) → (hq_hi : q ≤ b) →
      ∃ (w : List V) (hw : SimplePath G w) (k : ℕ) (hk : k < P.length),
        w.head hw.nonempty ∈ S.erase (P[q]'(by omega)) ∧
        q < k ∧
        w.getLast hw.nonempty = P[k]'hk ∧
        P[q]'(by omega) ∉ w) :
    ∃ (u : V) (β : ℕ) (hβ : β < P.length) (R_b R_β : List V)
      (hRb : SimplePath G R_b) (hRβ : SimplePath G R_β),
      u ∈ S.erase (P[a]'(by omega)) ∧
      b < β ∧
      R_b.Disjoint R_β ∧
      ((R_b.head hRb.nonempty = P[a]'(by omega) ∧ R_β.head hRβ.nonempty = u) ∨
       (R_b.head hRb.nonempty = u ∧ R_β.head hRβ.nonempty = P[a]'(by omega))) ∧
      R_b.getLast hRb.nonempty = P[b]'(by omega) ∧
      R_β.getLast hRβ.nonempty = P[β]'hβ ∧
      (∀ x ∈ R_b, x ∈ S → x = R_b.head hRb.nonempty) ∧
      (∀ x ∈ R_β, x ∈ S → x = R_β.head hRβ.nonempty) ∧
      (∀ k : ℕ, (hk : k < P.length) → b ≤ k → P[k]'hk ∈ R_b → k = b) ∧
      (∀ k : ℕ, (hk : k < P.length) → b ≤ k → P[k]'hk ∈ R_β → k = β) := by
  let _ := haS
  -- Step 1: Base `SpinePair P S a a q₁` for some `q₁ > a`.
  have hbase : ∃ p q : ℕ, p ≤ b ∧ SpinePair (G := G) P S a p q := by
    obtain ⟨w, hw, k, hk, hw_head, hak, hw_last, hw_avoid⟩ := hcut a (le_refl a) hab
    let LeftFin : Finset V := S.erase (P[a]'(by omega))
    let RightFin : Finset V :=
      (Finset.Ioo a P.length).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    have hmem_R : ∀ z, z ∈ RightFin ↔ ∃ r : ℕ, ∃ hr : r < P.length, a < r ∧ P[r]'hr = z := by
      intro z
      simp only [RightFin, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨har, hrL⟩, hif⟩; exact ⟨r, hrL, har, by simpa [hrL] using hif⟩
      · rintro ⟨r, hr, har, rfl⟩; exact ⟨r, ⟨har, hr⟩, by simp [hr]⟩
    have hLR : Disjoint (LeftFin : Set V) (RightFin : Set V) := by
      rw [Set.disjoint_left]
      intro z hzL hzR
      rcases (hmem_R z).1 hzR with ⟨r, hr, har, rfl⟩
      exact hPS_disj r hr har (Finset.mem_of_mem_erase hzL)
    obtain ⟨W, hW, _, hW_head, hW_last, hW_forb, hW_L, hW_R⟩ :=
      exists_clean_bridge (Left := (LeftFin : Set V)) (Right := (RightFin : Set V))
        (Forbidden := {P[a]'(by omega)}) hLR hw hw_head
        ((hmem_R _).2 ⟨k, hk, hak, hw_last.symm⟩)
        (fun x hx hxa => hw_avoid (by simpa [Set.mem_singleton_iff] using hxa ▸ hx))
    rcases (hmem_R _).1 hW_last with ⟨q₁, hq₁, haq₁, hq₁_eq⟩
    let u := W.head hW.nonempty
    let R_lo : List V := [P[a]'(by omega)]
    have hRlo : SimplePath G R_lo := SimplePath.singleton G _
    have hdisj : R_lo.Disjoint W := by
      rw [List.disjoint_left]
      intro x hx hxW
      simp only [R_lo, List.mem_singleton] at hx
      subst hx
      exact hW_forb _ hxW rfl
    refine ⟨a, q₁, hab, ⟨le_refl a, haq₁, hq₁, u, R_lo, W, hRlo, hW, hW_head, hdisj,
      Or.inl ⟨rfl, rfl⟩, rfl, hq₁_eq.symm, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx _; simp only [R_lo, List.mem_singleton] at hx; exact hx
    · intro x hxW hxS
      have hx_ne_pa : x ≠ P[a]'(by omega) := fun h => hW_forb x hxW h
      have hxL : x ∈ (LeftFin : Set V) := Finset.mem_erase.2 ⟨hx_ne_pa, hxS⟩
      rcases List.mem_iff_getElem.1 hxW with ⟨idx, hidx, rfl⟩
      have hidx0 : idx = 0 := hW_L idx hidx hxL
      simp [hidx0, List.head_eq_getElem]
    · intro r hr har hmem
      simp only [R_lo, List.mem_singleton] at hmem
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := a)
        (hi := hr) (hj := by omega)).1 hmem
      omega
    · intro r hr har hrne hmem
      rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, hget⟩
      have hrR : W[idx]'hidx ∈ (RightFin : Set V) := (hmem_R _).2 ⟨r, hr, har, hget.symm⟩
      have hidx_last : idx = W.length - 1 := hW_R idx hidx hrR
      have hlast_eq : W[idx]'hidx = P[q₁]'hq₁ := by
        simpa [hidx_last, List.getLast_eq_getElem] using hq₁_eq.symm
      exact hrne ((List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := q₁)
        (hi := hr) (hj := hq₁)).1 (hget.symm.trans hlast_eq))

  -- Step 2: Advance `q` strictly whenever `q ≤ b`.
  have hstep : ∀ p q : ℕ, p ≤ b → q ≤ b → SpinePair (G := G) P S a p q →
      ∃ p' q' : ℕ, p' ≤ b ∧ q < q' ∧ SpinePair (G := G) P S a p' q' := by
    intro p q hpb hqb hpair
    rcases hpair with ⟨hap, hpq, hq_lt, u, R_lo, R_hi, hRlo, hRhi, huS, hdisj_R, hheads,
      hlast_lo, hlast_hi, hS_lo, hS_hi, hP_lo, hP_hi⟩
    obtain ⟨w, hw, k_end, hk_end, hw_head, hqk, hw_last, hw_avoid⟩ :=
      hcut q (by omega) hqb
    let MidP : Finset V :=
      (Finset.Ioo p q).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    let LeftFin : Finset V :=
      (S.erase (P[q]'hq_lt)) ∪ R_lo.toFinset ∪ (R_hi.toFinset.erase (P[q]'hq_lt)) ∪ MidP
    let RightFin : Finset V :=
      (Finset.Ioo q P.length).image (fun r => if hr : r < P.length then P[r]'hr else P[a]'(by omega))
    have hmem_MidP : ∀ z, z ∈ MidP ↔ ∃ r : ℕ, ∃ hr : r < P.length, p < r ∧ r < q ∧ P[r]'hr = z := by
      intro z
      simp only [MidP, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hpr, hrq⟩, hif⟩
        have hr : r < P.length := by omega
        exact ⟨r, hr, hpr, hrq, by simpa [hr] using hif⟩
      · rintro ⟨r, hr, hpr, hrq, rfl⟩
        exact ⟨r, ⟨hpr, hrq⟩, by simp [hr]⟩
    have hmem_RightFin : ∀ z, z ∈ RightFin ↔ ∃ r : ℕ, ∃ hr : r < P.length, q < r ∧ P[r]'hr = z := by
      intro z
      simp only [RightFin, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hqr, hrL⟩, hif⟩; exact ⟨r, hrL, hqr, by simpa [hrL] using hif⟩
      · rintro ⟨r, hr, hqr, rfl⟩; exact ⟨r, ⟨hqr, hr⟩, by simp [hr]⟩
    have hLR : Disjoint (LeftFin : Set V) (RightFin : Set V) := by
      rw [Set.disjoint_left]
      intro z hzL hzR
      rcases (hmem_RightFin z).1 hzR with ⟨r, hr, hqr, rfl⟩
      have hzL' : P[r]'hr ∈ LeftFin := hzL
      simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hzL'
      rcases hzL' with (((⟨_, hrS⟩ | hr_lo) | ⟨_, hr_hi⟩) | hr_mid)
      · exact hPS_disj r hr (by omega) hrS
      · exact hP_lo r hr (by omega) hr_lo
      · exact hP_hi r hr (by omega) (by omega) hr_hi
      · rcases (hmem_MidP _).1 hr_mid with ⟨r', hr', _, hr'q, heq⟩
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := r') (j := r) (hi := hr') (hj := hr)).1 heq
        omega
    have hw_headL : w.head hw.nonempty ∈ (LeftFin : Set V) := by
      change w.head hw.nonempty ∈ LeftFin
      simp only [LeftFin, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hw_head))
    have hw_lastR : w.getLast hw.nonempty ∈ (RightFin : Set V) :=
      (hmem_RightFin _).2 ⟨k_end, hk_end, hqk, hw_last.symm⟩
    obtain ⟨W, hW, _, hW_head, hW_last, hW_forb, hW_L, hW_R⟩ :=
      exists_clean_bridge (Left := (LeftFin : Set V)) (Right := (RightFin : Set V))
        (Forbidden := {P[q]'hq_lt}) hLR hw hw_headL hw_lastR
        (fun x hx hxq => hw_avoid (by simpa [Set.mem_singleton_iff] using hxq ▸ hx))
    rcases (hmem_RightFin _).1 hW_last with ⟨q', hq', hqq', hW_last_eq⟩
    let z := W.head hW.nonempty
    have hzL : z ∈ LeftFin := hW_head
    have hW_tail_notL : ∀ x ∈ W.tail, x ∉ LeftFin := by
      intro x hx hxL
      rcases List.mem_iff_getElem.1 hx with ⟨t, ht, rfl⟩
      cases hW_cases : W with
      | nil => exact absurd hW_cases hW.nonempty
      | cons z0 wt =>
        have ht' : t < wt.length := by simpa [hW_cases] using ht
        have hget : W[t + 1]'(by simp [hW_cases]; exact ht') = (W.tail)[t]'ht := by
          simp [hW_cases]
        have := hW_L (t + 1) (by simp [hW_cases]; exact ht') (by rwa [hget])
        omega
    have hW_not_Pq : P[q]'hq_lt ∉ W := fun h => hW_forb _ h rfl
    have hW_not_S_tail : ∀ x ∈ W.tail, x ∉ S := by
      intro x hx hxS
      have hne_Pq : x ≠ P[q]'hq_lt := by
        intro h; subst h
        exact hW_not_Pq ((List.cons_head_tail hW.nonempty) ▸ List.mem_cons_of_mem z hx)
      apply hW_tail_notL x hx
      simp only [LeftFin, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_erase.2 ⟨hne_Pq, hxS⟩)))
    have hW_P_above : ∀ r : ℕ, (hr : r < P.length) → q < r → r ≠ q' → P[r]'hr ∉ W := by
      intro r hr hqr hrne hmem
      rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, hget⟩
      have hrR : W[idx]'hidx ∈ (RightFin : Set V) := (hmem_RightFin _).2 ⟨r, hr, hqr, hget.symm⟩
      have hidx_last : idx = W.length - 1 := hW_R idx hidx hrR
      have hlast_eq : W[idx]'hidx = P[q']'hq' := by
        simpa [hidx_last, List.getLast_eq_getElem] using hW_last_eq.symm
      exact hrne ((List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := q')
        (hi := hr) (hj := hq')).1 (hget.symm.trans hlast_eq))

    -- Branch A: `z ∈ R_lo`
    by_cases hz_lo : z ∈ R_lo
    · let idx_z := R_lo.idxOf z
      have hidx_z : idx_z < R_lo.length := List.idxOf_lt_length_iff.2 hz_lo
      let pref := R_lo.take (idx_z + 1)
      have hpref : SimplePath G pref := hRlo.take (by omega)
      have hpref_sub : ∀ x ∈ pref, x ∈ R_lo := fun x hx => List.mem_of_mem_take hx
      have hpref_head : pref.head hpref.nonempty = R_lo.head hRlo.nonempty := by
        simp [pref, List.head_eq_getElem]
      have hpref_last : pref.getLast hpref.nonempty = z := by
        have hlen_p : pref.length = idx_z + 1 := by simp [pref]; omega
        rw [List.getLast_eq_getElem]
        have h1 : pref[pref.length - 1]'(by omega) = pref[idx_z]'(by omega) := by congr 1; omega
        have h2 : pref[idx_z]'(by omega) = R_lo[idx_z]'hidx_z := by simp [pref]
        rw [h1, h2, List.getElem_idxOf hidx_z]
      have hdisj_splice : pref.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx hxW
        have hx_lo : x ∈ R_lo := hpref_sub x (List.dropLast_sublist _ |>.subset hx)
        have hx_ne_z : x ≠ z := by
          have hnp := hpref.nodup
          rw [← List.dropLast_append_getLast hpref.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx _ (List.mem_singleton_self _) (h.trans hpref_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
        exact Or.inl (Or.inl (Or.inr hx_lo))
      let R_hi' := pref.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hpref.splice hW hpref_last hdisj_splice
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_lo.head hRlo.nonempty := by
        by_cases hp_empty : pref.dropLast = []
        · have hlen1 : pref.length ≤ 1 := by
            have hdl := congrArg List.length hp_empty
            simp at hdl; omega
          have hzeq : z = R_lo.head hRlo.nonempty := by
            rw [← hpref_head, ← hpref_last, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [R_hi', hp_empty] using hzeq
        · rw [List.head_append_of_ne_nil hp_empty, List.head_eq_getElem, ← hpref_head, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_hi.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_hi hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_pr | hx_W
        · exact List.disjoint_left.1 hdisj_R (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hx_hi
        · have hx_ne_z : x ≠ z := fun h => List.disjoint_left.1 hdisj_R hz_lo (h ▸ hx_hi)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hx_W)
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
          exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', u, R_hi, R_hi', hRhi, hRhi', huS, hdisj_new,
        ?_, hlast_hi, hRhi'_last, hS_hi, ?_, ?_, ?_⟩⟩
      · rw [hRhi'_head]
        rcases hheads with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_pr | hx_W
        · exact hS_lo x (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hxS
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact hS_lo z hz_lo hxS
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hqr hmem
        exact hP_hi r hr (by omega) (by omega) hmem
      · intro r hr hqr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_pr | hx_W
        · exact hP_lo r hr (by omega) (hpref_sub _ (List.dropLast_sublist _ |>.subset hx_pr))
        · exact hW_P_above r hr hqr hrne hx_W

    -- Branch B: `z ∈ R_hi`
    by_cases hz_hi : z ∈ R_hi
    · let idx_z := R_hi.idxOf z
      have hidx_z : idx_z < R_hi.length := List.idxOf_lt_length_iff.2 hz_hi
      have hz_ne_Pq : z ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ List.head_mem hW.nonempty)
      have hidx_lt_last : idx_z < R_hi.length - 1 := by
        by_contra hge
        have heq : idx_z = R_hi.length - 1 := by omega
        have : z = P[q]'hq_lt := by
          have h1 : R_hi[idx_z]'hidx_z = z := List.getElem_idxOf hidx_z
          rw [← h1, ← hlast_hi, List.getLast_eq_getElem]
          congr 1
        exact hz_ne_Pq this
      let pref := R_hi.take (idx_z + 1)
      have hpref : SimplePath G pref := hRhi.take (by omega)
      have hpref_sub : ∀ x ∈ pref, x ∈ R_hi := fun x hx => List.mem_of_mem_take hx
      have hpref_not_Pq : P[q]'hq_lt ∉ pref := by
        intro hmem
        rcases List.mem_iff_getElem.1 hmem with ⟨t, ht, hget⟩
        have ht_le : t ≤ idx_z := by simp [pref] at ht; omega
        have h1 : R_hi[t]'(by omega) = P[q]'hq_lt := by simpa [pref] using hget
        have h2 : R_hi[R_hi.length - 1]'(by have := List.length_pos_iff.2 hRhi.nonempty; omega) = P[q]'hq_lt := by
          simpa [List.getLast_eq_getElem] using hlast_hi
        have := (List.Nodup.getElem_inj_iff hRhi.nodup (i := t) (j := R_hi.length - 1)
          (hi := by omega) (hj := by have := List.length_pos_iff.2 hRhi.nonempty; omega)).1 (h1.trans h2.symm)
        omega
      have hpref_head : pref.head hpref.nonempty = R_hi.head hRhi.nonempty := by
        simp [pref, List.head_eq_getElem]
      have hpref_last : pref.getLast hpref.nonempty = z := by
        have hlen_p : pref.length = idx_z + 1 := by simp [pref]; omega
        rw [List.getLast_eq_getElem]
        have h1 : pref[pref.length - 1]'(by omega) = pref[idx_z]'(by omega) := by congr 1; omega
        have h2 : pref[idx_z]'(by omega) = R_hi[idx_z]'hidx_z := by simp [pref]
        rw [h1, h2, List.getElem_idxOf hidx_z]
      have hdisj_splice : pref.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx hxW
        have hx_p : x ∈ pref := List.dropLast_sublist _ |>.subset hx
        have hx_hi : x ∈ R_hi := hpref_sub x hx_p
        have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hpref_not_Pq (h ▸ hx_p)
        have hx_ne_z : x ≠ z := by
          have hnp := hpref.nodup
          rw [← List.dropLast_append_getLast hpref.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx _ (List.mem_singleton_self _) (h.trans hpref_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
        exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      let R_hi' := pref.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hpref.splice hW hpref_last hdisj_splice
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_hi.head hRhi.nonempty := by
        by_cases hp_empty : pref.dropLast = []
        · have hlen1 : pref.length ≤ 1 := by
            have hdl := congrArg List.length hp_empty
            simp at hdl; omega
          have hzeq : z = R_hi.head hRhi.nonempty := by
            rw [← hpref_head, ← hpref_last, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [R_hi', hp_empty] using hzeq
        · rw [List.head_append_of_ne_nil hp_empty, List.head_eq_getElem, ← hpref_head, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_lo.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_lo hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_pr | hx_W
        · exact List.disjoint_left.1 hdisj_R hx_lo (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr))
        · have hx_ne_z : x ≠ z := fun h => hz_lo (h ▸ hx_lo)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inl (Or.inr hx_lo))
      refine ⟨p, q', hpb, hqq', ⟨hap, by omega, hq', u, R_lo, R_hi', hRlo, hRhi', huS, hdisj_new,
        by rwa [hRhi'_head], hlast_lo, hRhi'_last, hS_lo, ?_, hP_lo, ?_⟩⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_pr | hx_W
        · exact hS_hi x (hpref_sub x (List.dropLast_sublist _ |>.subset hx_pr)) hxS
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact hS_hi z hz_hi hxS
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hpr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_pr | hx_W
        · have hx_p : P[r]'hr ∈ pref := List.dropLast_sublist _ |>.subset hx_pr
          by_cases hrq : r = q
          · subst r; exact hpref_not_Pq hx_p
          · exact hP_hi r hr hpr hrq (hpref_sub _ hx_p)
        · by_cases hrq : r = q
          · subst r; exact hW_not_Pq hx_W
          · by_cases hlt : r < q
            · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
              rcases List.mem_cons.1 this with hrz | ht
              · exact hP_hi r hr hpr hrq (hrz.symm ▸ hz_hi)
              · apply hW_tail_notL (P[r]'hr) ht
                simp only [LeftFin, Finset.mem_union]
                exact Or.inr ((hmem_MidP _).2 ⟨r, hr, hpr, hlt, rfl⟩)
            · exact hW_P_above r hr (by omega) hrne hx_W

    -- Branch C: `z ∈ MidP`
    by_cases hz_mid : z ∈ MidP
    · rcases (hmem_MidP z).1 hz_mid with ⟨r₀, hr₀, hpr₀, hr₀q, hPr₀⟩
      obtain ⟨hslice, hslice_len, hslice_head, hslice_last, hslice_mem⟩ :=
        simplePath_slice (G := G) hP (le_of_lt hpr₀) hr₀
      let seg := (P.drop p).take (r₀ - p + 1)
      have hdisj_lo_seg : R_lo.dropLast.Disjoint seg := by
        rw [List.disjoint_left]
        intro x hx_lo hx_seg
        rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
        by_cases hkp : k = p
        · subst k
          have hnp := hRlo.nodup
          rw [← List.dropLast_append_getLast hRlo.nonempty, List.nodup_append] at hnp
          exact hnp.2.2 _ hx_lo _ (List.mem_singleton_self _) hlast_lo.symm
        · exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
      let ext₁ := R_lo.dropLast ++ seg
      have hext₁ : SimplePath G ext₁ :=
        hRlo.splice hslice (hlast_lo.trans (hslice_head hslice.nonempty).symm) hdisj_lo_seg
      have hext₁_last : ext₁.getLast hext₁.nonempty = z := by
        rw [List.getLast_append_of_ne_nil _ hslice.nonempty, hslice_last hslice.nonempty, hPr₀]
      have hdisj_ext₁_W : ext₁.dropLast.Disjoint W := by
        rw [List.disjoint_left]
        intro x hx_e hxW
        have hx_sub : x ∈ ext₁ := List.dropLast_sublist _ |>.subset hx_e
        have hx_ne_z : x ≠ z := by
          have hnp := hext₁.nodup
          rw [← List.dropLast_append_getLast hext₁.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 x hx_e _ (List.mem_singleton_self _) (h.trans hext₁_last.symm)
        have hx_tail : x ∈ W.tail := by
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd rfl hx_ne_z
          · exact ht
        apply hW_tail_notL x hx_tail
        rw [List.mem_append] at hx_sub
        rcases hx_sub with hx_lo | hx_seg
        · simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inl (Or.inr (List.dropLast_sublist _ |>.subset hx_lo)))
        · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
          by_cases hkp : k = p
          · subst k
            simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
            exact Or.inl (Or.inl (Or.inr (hlast_lo ▸ List.getLast_mem hRlo.nonempty)))
          · simp only [LeftFin, Finset.mem_union]
            exact Or.inr ((hmem_MidP _).2 ⟨k, hk, by omega, by omega, rfl⟩)
      let R_hi' := ext₁.dropLast ++ W
      have hRhi' : SimplePath G R_hi' := hext₁.splice hW hext₁_last hdisj_ext₁_W
      have hext₁_head : ext₁.head hext₁.nonempty = R_lo.head hRlo.nonempty := by
        by_cases hdl : R_lo.dropLast = []
        · have hlen1 : R_lo.length ≤ 1 := by
            cases R_lo with
            | nil => simp
            | cons _ t₁ => cases t₁ with | nil => simp | cons _ _ => exfalso; exact List.cons_ne_nil _ _ hdl
          have hpeq : R_lo.head hRlo.nonempty = P[p]'(by omega) := by
            rw [← hlast_lo, List.head_eq_getElem, List.getLast_eq_getElem]
            congr 1; omega
          simpa [ext₁, hdl, hpeq] using hslice_head hslice.nonempty
        · rw [List.head_append_of_ne_nil hdl, List.head_eq_getElem, List.head_eq_getElem]
          exact List.getElem_dropLast ..
      have hRhi'_head : R_hi'.head hRhi'.nonempty = R_lo.head hRlo.nonempty := by
        have hext₁_dl_ne : ext₁.dropLast ≠ [] := by
          have : 2 ≤ seg.length := by simp [seg, hslice_len]; omega
          have : 2 ≤ ext₁.length := by simp [ext₁]; omega
          intro h
          have := congrArg List.length h
          simp at this; omega
        rw [List.head_append_of_ne_nil hext₁_dl_ne, List.head_eq_getElem, ← hext₁_head, List.head_eq_getElem]
        exact List.getElem_dropLast ..
      have hRhi'_last : R_hi'.getLast hRhi'.nonempty = P[q']'hq' := by
        rw [List.getLast_append_of_ne_nil _ hW.nonempty]
        exact hW_last_eq.symm
      have hdisj_new : R_hi.Disjoint R_hi' := by
        rw [List.disjoint_left]
        intro x hx_hi hx_new
        rw [List.mem_append] at hx_new
        rcases hx_new with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact List.disjoint_left.1 hdisj_R (List.dropLast_sublist _ |>.subset hx_lo) hx_hi
          · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
            by_cases hkp : k = p
            · subst k
              exact List.disjoint_left.1 hdisj_R (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hx_hi
            · exact hP_hi k hk (by omega) (by omega) hx_hi
        · have hx_ne_z : x ≠ z := fun h => hz_hi (h ▸ hx_hi)
          have hx_tail : x ∈ W.tail := by
            have := (List.cons_head_tail hW.nonempty) ▸ hx_W
            rcases List.mem_cons.1 this with rfl | ht
            · exact absurd rfl hx_ne_z
            · exact ht
          have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hx_W)
          apply hW_tail_notL x hx_tail
          simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
          exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
      refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', u, R_hi, R_hi', hRhi, hRhi', huS, hdisj_new,
        ?_, hlast_hi, hRhi'_last, hS_hi, ?_, ?_, ?_⟩⟩
      · rw [hRhi'_head]
        rcases hheads with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · intro x hx hxS
        rw [hRhi'_head]
        rw [List.mem_append] at hx
        rcases hx with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact hS_lo x (List.dropLast_sublist _ |>.subset hx_lo) hxS
          · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
            by_cases hka : k = a
            · subst k
              have hpa : p = a := by omega
              subst p
              exact hS_lo _ (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hxS
            · exact absurd hxS (hPS_disj k hk (by omega))
        · have := (List.cons_head_tail hW.nonempty) ▸ hx_W
          rcases List.mem_cons.1 this with rfl | ht
          · exact absurd (hPr₀ ▸ hxS) (hPS_disj r₀ hr₀ (by omega))
          · exact absurd hxS (hW_not_S_tail x ht)
      · intro r hr hqr hmem
        exact hP_hi r hr (by omega) (by omega) hmem
      · intro r hr hqr hrne hmem
        rw [List.mem_append] at hmem
        rcases hmem with hx_e | hx_W
        · have hx_sub := List.dropLast_sublist _ |>.subset hx_e
          rw [List.mem_append] at hx_sub
          rcases hx_sub with hx_lo | hx_seg
          · exact hP_lo r hr (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
          · rcases (hslice_mem _).1 hx_seg with ⟨k, hk, _, _, heq⟩
            have := (List.Nodup.getElem_inj_iff hP.nodup (i := k) (j := r) (hi := hk) (hj := hr)).1 heq
            omega
        · exact hW_P_above r hr hqr hrne hx_W

    -- Branch D: `z ∈ S.erase P[q]` and `z ∉ R_lo ∪ R_hi ∪ MidP`!
    · have hzS : z ∈ S := by
        simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hzL
        rcases hzL with (((⟨_, hs⟩ | hlo) | ⟨_, hhi⟩) | hmid)
        · exact hs
        · exact absurd hlo hz_lo
        · exact absurd hhi hz_hi
        · exact absurd hmid hz_mid
      have hW_S : ∀ x ∈ W, x ∈ S → x = W.head hW.nonempty := by
        intro x hxW hxS
        have := (List.cons_head_tail hW.nonempty) ▸ hxW
        rcases List.mem_cons.1 this with rfl | ht
        · rfl
        · exact absurd hxS (hW_not_S_tail x ht)
      rcases hheads with ⟨hlo_pa, _⟩ | ⟨_, hhi_pa⟩
      · have hz_ne_Pa : z ≠ P[a]'(by omega) :=
          fun h => hz_lo (h ▸ hlo_pa ▸ List.head_mem hRlo.nonempty)
        have hz_erase : z ∈ S.erase (P[a]'(by omega)) := Finset.mem_erase.2 ⟨hz_ne_Pa, hzS⟩
        have hdisj_lo_W : R_lo.Disjoint W := by
          rw [List.disjoint_left]
          intro x hx_lo hxW
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact hz_lo hx_lo
          · apply hW_tail_notL x ht
            simp only [LeftFin, Finset.mem_union, List.mem_toFinset]
            exact Or.inl (Or.inl (Or.inr hx_lo))
        refine ⟨p, q', hpb, hqq', ⟨hap, by omega, hq', z, R_lo, W, hRlo, hW, hz_erase, hdisj_lo_W,
          Or.inl ⟨hlo_pa, rfl⟩, hlast_lo, hW_last_eq.symm, hS_lo, hW_S, hP_lo, ?_⟩⟩
        intro r hr hpr hrne hmem
        by_cases hrq : r = q
        · subst r; exact hW_not_Pq hmem
        · by_cases hlt : r < q
          · have hmid : P[r]'hr ∈ MidP := (hmem_MidP _).2 ⟨r, hr, hpr, hlt, rfl⟩
            have := (List.cons_head_tail hW.nonempty) ▸ hmem
            rcases List.mem_cons.1 this with hrz | ht
            · have hrz' : P[r]'hr = z := hrz
              exact hz_mid (hrz' ▸ hmid)
            · apply hW_tail_notL (P[r]'hr) ht
              simp only [LeftFin, Finset.mem_union]
              exact Or.inr hmid
          · exact hW_P_above r hr (by omega) hrne hmem
      · have hz_ne_Pa : z ≠ P[a]'(by omega) :=
          fun h => hz_hi (h ▸ hhi_pa ▸ List.head_mem hRhi.nonempty)
        have hz_erase : z ∈ S.erase (P[a]'(by omega)) := Finset.mem_erase.2 ⟨hz_ne_Pa, hzS⟩
        have hdisj_hi_W : R_hi.Disjoint W := by
          rw [List.disjoint_left]
          intro x hx_hi hxW
          have := (List.cons_head_tail hW.nonempty) ▸ hxW
          rcases List.mem_cons.1 this with rfl | ht
          · exact hz_hi hx_hi
          · have hx_ne_Pq : x ≠ P[q]'hq_lt := fun h => hW_not_Pq (h ▸ hxW)
            apply hW_tail_notL x ht
            simp only [LeftFin, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
            exact Or.inl (Or.inr ⟨hx_ne_Pq, hx_hi⟩)
        refine ⟨q, q', hqb, hqq', ⟨by omega, hqq', hq', z, R_hi, W, hRhi, hW, hz_erase, hdisj_hi_W,
          Or.inl ⟨hhi_pa, rfl⟩, hlast_hi, hW_last_eq.symm, hS_hi, hW_S, ?_, ?_⟩⟩
        · intro r hr hqr hmem
          exact hP_hi r hr (by omega) (by omega) hmem
        · intro r hr hqr hrne hmem
          exact hW_P_above r hr hqr hrne hmem

  -- Step 3: Iterate `hstep` by decreasing measure `b + 1 - q` until `q > b`!
  have hreach : ∀ (rem : ℕ) (p q : ℕ), b + 1 - q ≤ rem → p ≤ b → SpinePair (G := G) P S a p q →
      ∃ p_f β : ℕ, p_f ≤ b ∧ b < β ∧ SpinePair (G := G) P S a p_f β := by
    intro rem
    induction rem with
    | zero =>
      intro p q hrem hpb hpair
      exact ⟨p, q, hpb, by omega, hpair⟩
    | succ rem' ih =>
      intro p q hrem hpb hpair
      by_cases hqb : q ≤ b
      · obtain ⟨p', q', hp'b, hqq', hpair'⟩ := hstep p q hpb hqb hpair
        exact ih p' q' (by omega) hp'b hpair'
      · exact ⟨p, q, hpb, by omega, hpair⟩
  rcases hbase with ⟨p₀, q₀, hp₀b, hpair₀⟩
  obtain ⟨p_f, β, hpf_b, hbβ, hpair_f⟩ := hreach (b + 1) p₀ q₀ (by omega) hp₀b hpair₀
  rcases hpair_f with ⟨hap_f, _, hβ_lt, u, R_lo, R_hi, hRlo, hRhi, huS, hdisj_R, hheads,
    hlast_lo, hlast_hi, hS_lo, hS_hi, hP_lo, hP_hi⟩
  obtain ⟨hslice, _, hslice_head, hslice_last, hslice_mem⟩ :=
    simplePath_slice (G := G) hP hpf_b (by omega : b < P.length)
  let seg_b := (P.drop p_f).take (b - p_f + 1)
  have hdisj_lo_segb : R_lo.dropLast.Disjoint seg_b := by
    rw [List.disjoint_left]
    intro x hx_lo hx_seg
    rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
    by_cases hkp : k = p_f
    · subst k
      have hnp := hRlo.nodup
      rw [← List.dropLast_append_getLast hRlo.nonempty, List.nodup_append] at hnp
      exact hnp.2.2 _ hx_lo _ (List.mem_singleton_self _) hlast_lo.symm
    · exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
  let R_b := R_lo.dropLast ++ seg_b
  have hRb : SimplePath G R_b :=
    hRlo.splice hslice (hlast_lo.trans (hslice_head hslice.nonempty).symm) hdisj_lo_segb
  have hRb_head : R_b.head hRb.nonempty = R_lo.head hRlo.nonempty := by
    by_cases hdl : R_lo.dropLast = []
    · have hlen1 : R_lo.length ≤ 1 := by
        cases R_lo with
        | nil => simp
        | cons _ t₁ => cases t₁ with | nil => simp | cons _ _ => simp at hdl
      have hpeq : R_lo.head hRlo.nonempty = P[p_f]'(by omega) := by
        rw [← hlast_lo, List.head_eq_getElem, List.getLast_eq_getElem]
        congr 1; omega
      simpa [R_b, hdl, hpeq] using hslice_head hslice.nonempty
    · rw [List.head_append_of_ne_nil hdl, List.head_eq_getElem, List.head_eq_getElem]
      exact List.getElem_dropLast ..
  have hRb_last : R_b.getLast hRb.nonempty = P[b]'(by omega) := by
    rw [List.getLast_append_of_ne_nil _ hslice.nonempty, hslice_last hslice.nonempty]
  have hdisj_final : R_b.Disjoint R_hi := by
    rw [List.disjoint_left]
    intro x hx_b hx_hi
    rw [List.mem_append] at hx_b
    rcases hx_b with hx_lo | hx_seg
    · exact List.disjoint_left.1 hdisj_R (List.dropLast_sublist _ |>.subset hx_lo) hx_hi
    · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
      by_cases hkp : k = p_f
      · subst k
        exact List.disjoint_left.1 hdisj_R (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hx_hi
      · exact hP_hi k hk (by omega) (by omega) hx_hi
  refine ⟨u, β, hβ_lt, R_b, R_hi, hRb, hRhi, huS, hbβ, hdisj_final,
    by rwa [hRb_head], hRb_last, hlast_hi, ?_, hS_hi, ?_, ?_⟩
  · intro x hx hxS
    rw [hRb_head]
    rw [List.mem_append] at hx
    rcases hx with hx_lo | hx_seg
    · exact hS_lo x (List.dropLast_sublist _ |>.subset hx_lo) hxS
    · rcases (hslice_mem x).1 hx_seg with ⟨k, hk, _, _, rfl⟩
      by_cases hka : k = a
      · subst k
        have hpa : p_f = a := by omega
        subst hpa
        exact hS_lo _ (hlast_lo ▸ List.getLast_mem hRlo.nonempty) hxS
      · exact absurd hxS (hPS_disj k hk (by omega))
  · intro k hk hbk hmem
    rw [List.mem_append] at hmem
    rcases hmem with hx_lo | hx_seg
    · by_cases hkp : k = p_f
      · omega
      · exfalso
        exact hP_lo k hk (by omega) (List.dropLast_sublist _ |>.subset hx_lo)
    · rcases (hslice_mem _).1 hx_seg with ⟨k', hk', _, _, heq⟩
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := k') (j := k) (hi := hk') (hj := hk)).1 heq
      omega
  · intro k hk hbk hmem
    by_contra hkβ
    by_cases hkp : k = p_f
    · subst k
      have hkb : p_f = b := by omega
      subst hkb
      exact List.disjoint_left.1 hdisj_final (hRb_last ▸ List.getLast_mem hRb.nonempty) hmem
    · exact hP_hi k hk (by omega) hkβ hmem

end SpineStepping

end Erdos1012Proofs

end

/-! ### Upstream module `Erdos1012Proofs/ArithmeticAndSharpness.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Extremal Algebra Identities and Wedge-of-Cliques Sharpness (`ArithmeticAndSharpness.lean`)

Establishes all binomial quadratic inequalities required for Kopylov's disintegration theorem,
Bondy's weak-pancyclicity discriminant check, and the `k' = n - k - 3` duality, and constructs the
extremal cut-vertex wedge graph `K_{n-k-1} ∧ K_{k+2}` proving `Erdos1012.erdos_1012.variants.sharpness`.
-/

namespace Erdos1012Proofs

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases m with _ | m'
  · simp
  · simp only [Nat.add_sub_cancel]
    have hev : Even ((m' + 1) * m') := by
      rcases Nat.even_or_odd m' with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    rcases hev with ⟨q, hq⟩
    rw [hq]
    omega

theorem two_mul_choose_two_int (m : ℕ) :
    (2 * (m.choose 2 : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  rcases m with _ | m'
  · simp
  · have h := two_mul_choose_two (m' + 1)
    have hz : ((2 * (m' + 1).choose 2 : ℕ) : ℤ) = (((m' + 1) * m' : ℕ) : ℤ) := by
      simpa using congrArg (Nat.cast (R := ℤ)) h
    push_cast at hz ⊢
    linarith

/-- `4 * edgeThreshold n k > c * (2 * n - c)` for all `2 * k + 3 ≤ n` and `c ≤ n`. -/
theorem four_mul_edgeThreshold_gt_bondy {k n c : ℕ} (hn : 2 * k + 3 ≤ n) (hc : c ≤ n) :
    c * (2 * n - c) < 4 * edgeThreshold n k := by
  unfold edgeThreshold
  have h1 := two_mul_choose_two_int (n - k - 1)
  have h2 := two_mul_choose_two_int (k + 2)
  have hsub1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hsub2 : ((2 * n - c : ℕ) : ℤ) = 2 * (n : ℤ) - (c : ℤ) := by omega
  zify
  rw [hsub2]
  rw [hsub1] at h1
  push_cast at h2
  have hident :
      4 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ) + 1) -
        (c : ℤ) * (2 * (n : ℤ) - (c : ℤ)) =
      ((n : ℤ) - (2 * (k : ℤ) + 3)) ^ 2 + ((n : ℤ) - (c : ℤ)) ^ 2 + 3 := by
    linear_combination 2 * h1 + 2 * h2
  have hsq1 : (0 : ℤ) ≤ ((n : ℤ) - (2 * (k : ℤ) + 3)) ^ 2 := sq_nonneg _
  have hsq2 : (0 : ℤ) ≤ ((n : ℤ) - (c : ℤ)) ^ 2 := sq_nonneg _
  linarith

theorem edgeThreshold_gt_choose_two_of_le {k n : ℕ} (hn : n ≤ k + 2) :
    n.choose 2 < edgeThreshold n k := by
  unfold edgeThreshold
  have hle : n.choose 2 ≤ (k + 2).choose 2 := Nat.choose_le_choose 2 hn
  omega

theorem edgeThreshold_duality {k n : ℕ} (hlo : k + 3 ≤ n) (hhi : n ≤ 2 * k + 2) :
    2 * (n - k - 3) + 3 ≤ n ∧
    3 ≤ n - k ∧
    n - k ≤ n - (n - k - 3) ∧
    edgeThreshold n (n - k - 3) = edgeThreshold n k := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold edgeThreshold
  have h1 : n - (n - k - 3) - 1 = k + 2 := by omega
  have h2 : (n - k - 3) + 2 = n - k - 1 := by omega
  rw [h1, h2]
  omega

/-- Kopylov empty-core inequality:
`((m - 1)/2 + 1).choose 2 + ((m - 1)/2) * (n - (m - 1)/2 - 1) ≤ (n - k - 1).choose 2 + (k + 2).choose 2`
for `m = n - k` and `2 * k + 3 ≤ n`. -/
theorem kopylov_empty_core_le {k n : ℕ} (hn : 2 * k + 3 ≤ n) :
    let m := n - k
    let α := (m - 1) / 2
    (α + 1).choose 2 + α * (n - α - 1) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  intro m α
  have hα_pos : 1 ≤ α := by dsimp [α, m]; omega
  have hα_hi : 2 * α ≤ n - k - 1 := by dsimp [α, m]; omega
  have hα_lo2 : n - k - 2 ≤ 2 * α := by dsimp [α, m]; omega
  have hα_n : α + 1 ≤ n := by omega
  have h1 := two_mul_choose_two_int (α + 1)
  have h2 := two_mul_choose_two_int (n - k - 1)
  have h3 := two_mul_choose_two_int (k + 2)
  have hs1 : ((n - α - 1 : ℕ) : ℤ) = (n : ℤ) - (α : ℤ) - 1 := by omega
  have hs2 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hd : ((n : ℤ) - (k : ℤ) - 1 - 2 * (α : ℤ)) = 0 ∨
            ((n : ℤ) - (k : ℤ) - 1 - 2 * (α : ℤ)) = 1 := by omega
  have hαk : (1 : ℤ) ≤ (α : ℤ) := by omega
  have hnk : 2 * (k : ℤ) + 3 ≤ (n : ℤ) := by omega
  have hK0 : (0 : ℤ) ≤ (k : ℤ) := by omega
  zify
  rw [hs1]
  rw [hs2] at h2
  push_cast at h1 h3
  rcases hd with hd0 | hd1
  · have hn_eq : (n : ℤ) = (k : ℤ) + 2 * (α : ℤ) + 1 := by linarith
    rw [hn_eq] at h2 ⊢
    have hident0 :
        2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          2 * (((α + 1).choose 2 : ℤ) + (α : ℤ) * ((k : ℤ) + 2 * (α : ℤ) + 1 - (α : ℤ) - 1)) =
        ((α : ℤ) - (k : ℤ) - 1) * ((α : ℤ) - (k : ℤ) - 2) := by
      linear_combination h2 + h3 - h1
    let t : ℤ := (α : ℤ) - (k : ℤ) - 1
    have hprod0 : (0 : ℤ) ≤ t * (t - 1) := by
      by_cases ht : 1 ≤ t
      · exact mul_nonneg (by omega) (by omega)
      · have hneg : (0 : ℤ) ≤ (-t) * (1 - t) := mul_nonneg (by omega) (by omega)
        have heq : (-t) * (1 - t) = t * (t - 1) := by ring
        linarith
    have heq0 : t * (t - 1) = ((α : ℤ) - (k : ℤ) - 1) * ((α : ℤ) - (k : ℤ) - 2) := by
      dsimp [t]; ring
    linarith
  · have hn_eq : (n : ℤ) = (k : ℤ) + 2 * (α : ℤ) + 2 := by linarith
    rw [hn_eq] at h2 ⊢
    let t : ℤ := (α : ℤ) - (k : ℤ) - 1
    have hident1 :
        2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          2 * (((α + 1).choose 2 : ℤ) + (α : ℤ) * ((k : ℤ) + 2 * (α : ℤ) + 2 - (α : ℤ) - 1)) =
        t * (t + 1) + 2 * (k : ℤ) + 2 := by
      dsimp [t]
      linear_combination h2 + h3 - h1
    have hprod1 : (0 : ℤ) ≤ t * (t + 1) := by
      by_cases ht : 0 ≤ t
      · exact mul_nonneg ht (by omega)
      · have hneg : (0 : ℤ) ≤ (-t) * (-t - 1) := mul_nonneg (by omega) (by omega)
        have heq : (-t) * (-t - 1) = t * (t + 1) := by ring
        linarith
    linarith

/-- Kopylov clique-core inequality:
`s.choose 2 + (m - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2`
for `m = n - k`, `2 * k + 3 ≤ n`, `(m - 1) / 2 + 2 ≤ s`, and `s ≤ m - 1`. -/
theorem kopylov_clique_core_le {k n s : ℕ} (hn : 2 * k + 3 ≤ n)
    (hslo : (n - k - 1) / 2 + 2 ≤ s) (hshi : s ≤ n - k - 1) :
    s.choose 2 + (n - k - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  by_cases hsm1 : s = n - k - 1
  · -- At `s = n - k - 1`, `n - k - s = 1` and `n - s = k + 1 ≤ (k + 2).choose 2`!
    subst hsm1
    have h1 : n - k - (n - k - 1) = 1 := by omega
    have h2 : n - (n - k - 1) = k + 1 := by omega
    rw [h1, h2, Nat.one_mul]
    have h3 := two_mul_choose_two_int (k + 2)
    have hk_le : k + 1 ≤ (k + 2).choose 2 := by
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hprod : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := mul_nonneg hk0 (by linarith)
      zify
      push_cast at h3
      linarith
    omega
  · have hshi2 : s ≤ n - k - 2 := by omega
    have hdiv : n - k - 2 ≤ 2 * ((n - k - 1) / 2) := by omega
    have h2s_lo : n - k + 2 ≤ 2 * s := by omega
    by_cases hm6 : n - k = 6
    · have hs4 : s = 4 := by omega
      subst hs4
      have hsub1 : n - k - 4 = 2 := by omega
      have hsub2 : n - 4 = k + 2 := by omega
      have hsub3 : n - k - 1 = 5 := by omega
      rw [hsub1, hsub2, hsub3]
      have hc4 : (4 : ℕ).choose 2 = 6 := by decide
      have hc5 : (5 : ℕ).choose 2 = 10 := by decide
      rw [hc4, hc5]
      have h3 := two_mul_choose_two_int (k + 2)
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hsq : (0 : ℤ) ≤ ((k : ℤ) - 1) ^ 2 := sq_nonneg _
      zify
      push_cast at h3
      have hid6 :
          2 * ((10 : ℤ) + ((k + 2).choose 2 : ℤ)) - 2 * ((6 : ℤ) + 2 * ((k : ℤ) + 2)) =
          ((k : ℤ) - 1) ^ 2 + (k : ℤ) + 1 := by
        linear_combination h3
      linarith
    · have hm7_nat : 7 ≤ n - k := by omega
      have h1 := two_mul_choose_two_int s
      have h2 := two_mul_choose_two_int (n - k - 1)
      have h3 := two_mul_choose_two_int (k + 2)
      have hs_sub1 : ((n - k - s : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - (s : ℤ) := by omega
      have hs_sub2 : ((n - s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := by omega
      have hs_sub3 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
      let mZ : ℤ := (n : ℤ) - (k : ℤ)
      let u : ℤ := 2 * (s : ℤ) - (mZ + 2)
      let v : ℤ := 2 * (mZ - 2) - 2 * (s : ℤ)
      have hm7 : (7 : ℤ) ≤ mZ := by dsimp [mZ]; omega
      have hu : 0 ≤ u := by dsimp [u, mZ]; omega
      have hv : 0 ≤ v := by dsimp [v, mZ]; omega
      have huv_pos : 0 < u + v := by dsimp [u, v, mZ]; omega
      have hM_hi : 0 ≤ 4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3) := by
        rcases k with _ | _ | _ | k'
        · push_cast; linarith
        · push_cast; linarith
        · push_cast; linarith
        · have hp : (0 : ℤ) ≤ (((k' + 3 : ℕ) : ℤ) + 2) * (((k' + 3 : ℕ) : ℤ) - 3) :=
            mul_nonneg (by omega) (by omega)
          linarith
      have hN_lo : 0 ≤ (mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1 := by
        rcases k with _ | k'
        · have h4 : (4 : ℤ) ≤ mZ - 2 * ((0 : ℕ) : ℤ) - 3 := by push_cast; linarith
          have hdiff16 :
              (mZ - 2 * ((0 : ℕ) : ℤ) - 3) ^ 2 - 16 =
              ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) - 4) * ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) + 4) := by
            ring
          have hp : (0 : ℤ) ≤
              ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) - 4) * ((mZ - 2 * ((0 : ℕ) : ℤ) - 3) + 4) :=
            mul_nonneg (by linarith) (by linarith)
          push_cast at hdiff16 hp ⊢
          linarith
        · have hk1 : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) := by omega
          have hsq : (0 : ℤ) ≤ (mZ - 2 * ((k' + 1 : ℕ) : ℤ) - 3) ^ 2 := sq_nonneg _
          linarith
      zify
      rw [hs_sub1, hs_sub2]
      rw [hs_sub3] at h2
      push_cast at h3
      have hconv_id :
          (u + v) * (8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
            8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ)))) =
          v * ((mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1) +
          2 * u * (4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3)) +
          3 * u * v * (u + v) := by
        dsimp [u, v, mZ]
        linear_combination
          (2 * (n : ℤ) - 2 * (k : ℤ) - 12) * (2 * h2 + 2 * h3 - 2 * h1)
      have ht1 : 0 ≤ v * ((mZ - 2 * (k : ℤ) - 3) ^ 2 + 8 * (k : ℤ) - 1) :=
        mul_nonneg hv hN_lo
      have ht2 : 0 ≤ 2 * u * (4 * (mZ - 2) + 2 * ((k : ℤ) + 2) * ((k : ℤ) - 3)) :=
        mul_nonneg (by linarith) hM_hi
      have ht3 : 0 ≤ 3 * u * v * (u + v) :=
        mul_nonneg (mul_nonneg (by linarith) hv) (le_of_lt huv_pos)
      have hprod_nonneg :
          0 ≤ (u + v) * (8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
            8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ)))) := by
        rw [hconv_id]
        linarith
      have h8 : 0 ≤ 8 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
          8 * ((s.choose 2 : ℤ) + (mZ - (s : ℤ)) * ((n : ℤ) - (s : ℤ))) :=
        nonneg_of_mul_nonneg_right hprod_nonneg huv_pos
      dsimp [mZ] at h8
      linarith

/-- Convexity of `x.choose 2` on `[2, n - k - 1]` when `x + y = n + 1`:
`x.choose 2 + y.choose 2 ≤ (n - k - 1).choose 2 + (k + 2).choose 2`. -/
theorem choose_two_convex_wedge {k n x y : ℕ} (hn : 2 * k + 3 ≤ n)
    (hsum : x + y = n + 1) (hx_hi : x ≤ n - k - 1) (hy_hi : y ≤ n - k - 1) :
    x.choose 2 + y.choose 2 ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
  have hx_lo : k + 2 ≤ x := by omega
  have h1 := two_mul_choose_two_int x
  have h2 := two_mul_choose_two_int y
  have h3 := two_mul_choose_two_int (n - k - 1)
  have h4 := two_mul_choose_two_int (k + 2)
  have hs : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
  have hy_eq : (y : ℤ) = (n : ℤ) + 1 - (x : ℤ) := by omega
  have hx_loZ : (k : ℤ) + 2 ≤ (x : ℤ) := by omega
  have hx_hiZ : (x : ℤ) ≤ (n : ℤ) - (k : ℤ) - 1 := by omega
  zify
  rw [hs] at h3
  rw [hy_eq] at h2
  push_cast at h4
  have hdiff :
      2 * (((n - k - 1).choose 2 : ℤ) + ((k + 2).choose 2 : ℤ)) -
        2 * ((x.choose 2 : ℤ) + (y.choose 2 : ℤ)) =
      2 * ((x : ℤ) - ((k : ℤ) + 2)) * (((n : ℤ) - (k : ℤ) - 1) - (x : ℤ)) := by
    linear_combination h3 + h4 - h1 - h2
  have hp : (0 : ℤ) ≤ ((x : ℤ) - ((k : ℤ) + 2)) * (((n : ℤ) - (k : ℤ) - 1) - (x : ℤ)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem choose_two_sub_split {k b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k) :
    (k - b + 2).choose 2 + (b + 1).choose 2 ≤ (k + 2).choose 2 := by
  have h1 := two_mul_choose_two_int (k - b + 2)
  have h2 := two_mul_choose_two_int (b + 1)
  have h3 := two_mul_choose_two_int (k + 2)
  have hs : ((k - b + 2 : ℕ) : ℤ) = (k : ℤ) - (b : ℤ) + 2 := by omega
  have hbZ : (1 : ℤ) ≤ (b : ℤ) := by omega
  have hbkZ : (b : ℤ) ≤ (k : ℤ) := by omega
  zify
  rw [hs] at h1
  push_cast at h2 h3
  have hdiff :
      2 * ((k + 2).choose 2 : ℤ) - 2 * (((k - b + 2).choose 2 : ℤ) + ((b + 1).choose 2 : ℤ)) =
      2 * (b : ℤ) * ((k : ℤ) - (b : ℤ) + 1) := by
    linear_combination h3 - h1 - h2
  have hp : (0 : ℤ) ≤ (b : ℤ) * ((k : ℤ) - (b : ℤ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

end Erdos1012Proofs

end

/-! ### Upstream module `Erdos1012Proofs/KopylovCircumference.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Erdős–Gallai and Kopylov–Woodall Circumference Theorems (`KopylovCircumference.lean`)

Proves:
1. `assemble_four_piece_cycle`: splices two internal simple paths in disjoint vertex sets `S, T`
   with two disjoint `(S, T)`-bridges into a single `SimpleCycle` of length `≥ |L_S| + |L_T|`.
2. `erdos_gallai_circumference`: every `n`-vertex simple graph (`n ≥ 1`) with circumference `≤ c`
   (`c ≥ 2`) has `2 * e(G) ≤ c * (n - 1)`.
3. `circumference_ge_sub`: for `2 * k + 3 ≤ n`, every `G : SimpleGraph (Fin n)` with
   `edgeThreshold n k ≤ G.edgeFinset.card` contains a cycle of length `≥ n - k`.
-/

section

open _root_.Finset _root_.SimpleGraph

namespace Erdos1012Proofs

section FourPieceCycle

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Splices an `(u, x_a)`-path `L_S` inside `S`, a `(y_b, y_β)`-path `L_T` inside `T` (`Disjoint S T`),
and two disjoint bridges `R_b, R_β` between `{u, x_a}` and `{y_b, y_β}` into a `SimpleCycle` of
length at least `L_S.length + L_T.length`. -/
theorem assemble_four_piece_cycle {G : SimpleGraph V} {S T : Finset V} (hST : Disjoint S T)
    {u x_a y_b y_β : V} {L_S L_T R_b R_β : List V}
    (hLS : SimplePath G L_S) (hLS_len : 2 ≤ L_S.length)
    (hLS_head : L_S.head hLS.nonempty = u) (hLS_last : L_S.getLast hLS.nonempty = x_a)
    (hLS_sub : ∀ z ∈ L_S, z ∈ S)
    (hLT : SimplePath G L_T) (hLT_len : 2 ≤ L_T.length)
    (hLT_head : L_T.head hLT.nonempty = y_b) (hLT_last : L_T.getLast hLT.nonempty = y_β)
    (hLT_sub : ∀ z ∈ L_T, z ∈ T)
    (hRb : SimplePath G R_b) (hRβ : SimplePath G R_β) (hR_disj : R_b.Disjoint R_β)
    (hheads : (R_b.head hRb.nonempty = x_a ∧ R_β.head hRβ.nonempty = u) ∨
              (R_b.head hRb.nonempty = u ∧ R_β.head hRβ.nonempty = x_a))
    (hRb_last : R_b.getLast hRb.nonempty = y_b)
    (hRβ_last : R_β.getLast hRβ.nonempty = y_β)
    (hRb_S : ∀ z ∈ R_b, z ∈ S → z = R_b.head hRb.nonempty)
    (hRβ_S : ∀ z ∈ R_β, z ∈ S → z = R_β.head hRβ.nonempty)
    (hRb_T : ∀ z ∈ R_b, z ∈ T → z = y_b)
    (hRβ_T : ∀ z ∈ R_β, z ∈ T → z = y_β) :
    ∃ cyc : List V, SimpleCycle G cyc ∧ L_S.length + L_T.length ≤ cyc.length := by
  -- Orient `L_S` so it runs from `s₀ := R_β.head` to `s₁ := R_b.head`.
  have hunif :
      ∃ L_S' : List V, SimplePath G L_S' ∧ L_S'.length = L_S.length ∧
        (∀ hne, L_S'.head hne = R_β.head hRβ.nonempty) ∧
        (∀ hne, L_S'.getLast hne = R_b.head hRb.nonempty) ∧
        (∀ z ∈ L_S', z ∈ S) := by
    rcases hheads with ⟨hb_xa, hβ_u⟩ | ⟨hb_u, hβ_xa⟩
    · refine ⟨L_S, hLS, rfl, fun _ => hLS_head.trans hβ_u.symm, fun _ => hLS_last.trans hb_xa.symm, hLS_sub⟩
    · refine ⟨L_S.reverse, hLS.reverse, List.length_reverse, ?_, ?_, fun z hz => hLS_sub z (List.mem_reverse.1 hz)⟩
      · intro _; rw [List.head_reverse]; exact hLS_last.trans hβ_xa.symm
      · intro _; rw [List.getLast_reverse]; exact hLS_head.trans hb_u.symm
  rcases hunif with ⟨L_S', hLS', hLS'_eq, hLS'_head_fn, hLS'_last_fn, hLS'_sub⟩
  have hLS'_head : L_S'.head hLS'.nonempty = R_β.head hRβ.nonempty := hLS'_head_fn hLS'.nonempty
  have hLS'_last : L_S'.getLast hLS'.nonempty = R_b.head hRb.nonempty := hLS'_last_fn hLS'.nonempty
  let s₀ := R_β.head hRβ.nonempty
  let s₁ := R_b.head hRb.nonempty
  have hs₀S : s₀ ∈ S := hLS'_sub _ (by dsimp [s₀]; rw [← hLS'_head]; exact List.head_mem hLS'.nonempty)
  have hs₁S : s₁ ∈ S := hLS'_sub _ (by dsimp [s₁]; rw [← hLS'_last]; exact List.getLast_mem hLS'.nonempty)
  have hybT : y_b ∈ T := hLT_sub _ (hLT_head ▸ List.head_mem hLT.nonempty)
  have hyβT : y_β ∈ T := hLT_sub _ (hLT_last ▸ List.getLast_mem hLT.nonempty)
  have hRb_len : 2 ≤ R_b.length := by
    by_contra hlt
    have h1 : R_b.length = 1 := by have := List.length_pos_iff.2 hRb.nonempty; omega
    have heq : s₁ = y_b := by
      dsimp [s₁]
      rw [← hRb_last, List.head_eq_getElem, List.getLast_eq_getElem]
      congr 1; omega
    exact Finset.disjoint_left.1 hST hs₁S (heq ▸ hybT)
  have hRβ_len : 2 ≤ R_β.length := by
    by_contra hlt
    have h1 : R_β.length = 1 := by have := List.length_pos_iff.2 hRβ.nonempty; omega
    have heq : s₀ = y_β := by
      dsimp [s₀]
      rw [← hRβ_last, List.head_eq_getElem, List.getLast_eq_getElem]
      congr 1; omega
    exact Finset.disjoint_left.1 hST hs₀S (heq ▸ hyβT)
  -- Splice 1: `P₁ = L_S'.dropLast ++ R_b` (`s₀ → y_b`)
  have hdisj₁ : L_S'.dropLast.Disjoint R_b := by
    rw [List.disjoint_left]
    intro z hz_ls hz_rb
    have hzS : z ∈ S := hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)
    have hzs₁ : z = s₁ := hRb_S z hz_rb hzS
    have hnp := hLS'.nodup
    rw [← List.dropLast_append_getLast hLS'.nonempty, List.nodup_append] at hnp
    exact hnp.2.2 z hz_ls _ (List.mem_singleton_self _) (hzs₁.trans hLS'_last.symm)
  let P₁ := L_S'.dropLast ++ R_b
  have hP₁ : SimplePath G P₁ := hLS'.splice hRb hLS'_last hdisj₁
  have hP₁_last : P₁.getLast hP₁.nonempty = y_b := by
    rw [List.getLast_append_of_ne_nil _ hRb.nonempty, hRb_last]
  have hLS'_dl_ne : L_S'.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp [hLS'_eq] at this; omega
  have hP₁_head : P₁.head hP₁.nonempty = s₀ := by
    dsimp [s₀]
    rw [List.head_append_of_ne_nil hLS'_dl_ne, List.head_eq_getElem]
    rw [← hLS'_head, List.head_eq_getElem]
    simp
  -- Splice 2: `P₂ = P₁.dropLast ++ L_T` (`s₀ → y_β`)
  have hdisj₂ : P₁.dropLast.Disjoint L_T := by
    rw [List.disjoint_left]
    intro z hz_p1 hz_lt
    have hzT : z ∈ T := hLT_sub z hz_lt
    have hz_in_P₁ : z ∈ P₁ := List.dropLast_sublist _ |>.subset hz_p1
    have hz_ne_yb : z ≠ y_b := by
      have hnp := hP₁.nodup
      rw [← List.dropLast_append_getLast hP₁.nonempty, List.nodup_append] at hnp
      exact fun h => hnp.2.2 z hz_p1 _ (List.mem_singleton_self _) (h.trans hP₁_last.symm)
    rw [List.mem_append] at hz_in_P₁
    rcases hz_in_P₁ with hz_ls | hz_rb
    · exact Finset.disjoint_left.1 hST (hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)) hzT
    · exact hz_ne_yb (hRb_T z hz_rb hzT)
  let P₂ := P₁.dropLast ++ L_T
  have hP₂ : SimplePath G P₂ := hP₁.splice hLT (hP₁_last.trans hLT_head.symm) hdisj₂
  have hP₂_last : P₂.getLast hP₂.nonempty = y_β := by
    rw [List.getLast_append_of_ne_nil _ hLT.nonempty, hLT_last]
  have hP₁_dl_ne : P₁.dropLast ≠ [] := by
    have : 2 ≤ P₁.length := by simp [P₁]; omega
    intro h; have := congrArg List.length h; simp at this; omega
  have hP₂_head : P₂.head hP₂.nonempty = s₀ := by
    rw [List.head_append_of_ne_nil hP₁_dl_ne, List.head_eq_getElem, ← hP₁_head, List.head_eq_getElem]
    simp
  -- Splice 3: `R_rev_dl = (R_β.reverse).dropLast` (`y_β → prev`, where `G.Adj prev s₀`)!
  let R_rev := R_β.reverse
  have hRrev : SimplePath G R_rev := hRβ.reverse
  have hRrev_len : 2 ≤ R_rev.length := by simpa [R_rev] using hRβ_len
  have hRrev_head : R_rev.head hRrev.nonempty = y_β := by
    simpa [R_rev, List.head_reverse] using hRβ_last
  have hRrev_last : R_rev.getLast hRrev.nonempty = s₀ := by
    simp [R_rev, s₀, List.getLast_reverse]
  let R_tail := R_rev.take (R_rev.length - 1)
  have hRtail : SimplePath G R_tail := hRrev.take (by omega)
  have hRtail_eq : R_tail = R_rev.dropLast := List.dropLast_eq_take.symm
  have hRtail_head : R_tail.head hRtail.nonempty = y_β := by
    rw [List.head_eq_getElem, ← hRrev_head, List.head_eq_getElem]
    simp [R_tail]
  have hRtail_not_s₀ : s₀ ∉ R_tail := by
    rw [hRtail_eq]
    have hnp := hRrev.nodup
    rw [← List.dropLast_append_getLast hRrev.nonempty, List.nodup_append] at hnp
    exact fun h => hnp.2.2 s₀ h _ (List.mem_singleton_self _) hRrev_last.symm
  have hdisj₃ : P₂.dropLast.Disjoint R_tail := by
    rw [List.disjoint_left]
    intro z hz_p2 hz_rt
    have hz_rβ : z ∈ R_β := List.mem_reverse.1 (hRtail_eq ▸ List.dropLast_sublist _ |>.subset hz_rt)
    have hz_ne_s₀ : z ≠ s₀ := fun h => hRtail_not_s₀ (h ▸ hz_rt)
    have hz_ne_yβ : z ≠ y_β := by
      have hnp := hP₂.nodup
      rw [← List.dropLast_append_getLast hP₂.nonempty, List.nodup_append] at hnp
      exact fun h => hnp.2.2 z hz_p2 _ (List.mem_singleton_self _) (h.trans hP₂_last.symm)
    have hz_in_P₂ : z ∈ P₂ := List.dropLast_sublist _ |>.subset hz_p2
    rw [List.mem_append] at hz_in_P₂
    rcases hz_in_P₂ with hz_p1 | hz_lt
    · have hz_in_P₁ : z ∈ P₁ := List.dropLast_sublist _ |>.subset hz_p1
      rw [List.mem_append] at hz_in_P₁
      rcases hz_in_P₁ with hz_ls | hz_rb
      · exact hz_ne_s₀ (hRβ_S z hz_rβ (hLS'_sub z (List.dropLast_sublist _ |>.subset hz_ls)))
      · exact List.disjoint_left.1 hR_disj hz_rb hz_rβ
    · exact hz_ne_yβ (hRβ_T z hz_rβ (hLT_sub z hz_lt))
  let cyc := P₂.dropLast ++ R_tail
  have hcyc_path : SimplePath G cyc := hP₂.splice hRtail (hP₂_last.trans hRtail_head.symm) hdisj₃
  have hP₂_dl_ne : P₂.dropLast ≠ [] := by
    have : 2 ≤ P₂.length := by simp [P₂]; omega
    intro h; have := congrArg List.length h; simp at this; omega
  have hcyc_head : cyc.head hcyc_path.nonempty = s₀ := by
    rw [List.head_append_of_ne_nil hP₂_dl_ne, List.head_eq_getElem, ← hP₂_head, List.head_eq_getElem]
    simp
  have hcyc_last : cyc.getLast hcyc_path.nonempty = R_tail.getLast hRtail.nonempty :=
    List.getLast_append_of_ne_nil _ hRtail.nonempty
  have hadj_close : G.Adj (R_tail.getLast hRtail.nonempty) s₀ := by
    have hsplit : R_rev = R_tail ++ [s₀] := by
      rw [hRtail_eq, ← hRrev_last]
      exact (List.dropLast_append_getLast hRrev.nonempty).symm
    have hch := hRrev.chain
    rw [hsplit, adjChain_append] at hch
    simpa using hch.2.2 hRtail.nonempty (List.cons_ne_nil s₀ [])
  have hcyc_len : cyc.length = L_S.length + L_T.length + R_b.length + R_β.length - 4 := by
    have hl_rt : R_tail.length = R_β.length - 1 := by simp [R_tail, R_rev]
    have hl_p1 : P₁.length = L_S.length + R_b.length - 1 := by simp [P₁, hLS'_eq]; omega
    have hl_p2 : P₂.length = P₁.length + L_T.length - 1 := by simp [P₂]; omega
    have hl_c : cyc.length = P₂.length + R_tail.length - 1 := by simp [cyc]; omega
    omega
  refine ⟨cyc, ⟨by omega, hcyc_path.nodup, hcyc_path.chain, fun hne => ?_⟩, by omega⟩
  rw [hcyc_last, hcyc_head]
  exact hadj_close

end FourPieceCycle

section TwoConnectedAndMaximal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `2`-connected on `V` if `|V| ≥ 3` and removing any single vertex `v` leaves a simple path
between every pair of remaining vertices. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∀ (v x y : V), x ≠ v → y ≠ v →
      ∃ w : List V, SimplePath G w ∧
        (∀ hne, w.head hne = x) ∧ (∀ hne, w.getLast hne = y) ∧ v ∉ w

omit [DecidableEq V] in
theorem IsTwoConnected.mono {G H : SimpleGraph V} (hle : G ≤ H) (hG : IsTwoConnected G) :
    IsTwoConnected H :=
  ⟨hG.1, fun v x y hx hy => by
    rcases hG.2 v x y hx hy with ⟨w, hw, hh, hl, hv⟩
    exact ⟨w, hw.mono hle, hh, hl, hv⟩⟩

/-- Every non-`2`-connected graph on `|V| ≥ 3` vertices admits a cut-vertex separation
`V \ {v} = A ⊔ B` with `A.Nonempty`, `B.Nonempty`, and no edges between `A` and `B`. -/
theorem not_isTwoConnected_decomp (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hnot : ¬ IsTwoConnected G) :
    ∃ (v : V) (A B : Finset V),
      A.Nonempty ∧ B.Nonempty ∧ v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
      A ∪ B = Finset.univ.erase v ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by
  classical
  unfold IsTwoConnected at hnot
  push Not at hnot
  obtain ⟨v, x, y, hxv, hyv, hnow⟩ := hnot hcard
  let Reach : V → Prop := fun z =>
    ∃ w : List V, SimplePath G w ∧
      (∀ hne, w.head hne = x) ∧ (∀ hne, w.getLast hne = z) ∧ v ∉ w
  let A : Finset V := (Finset.univ.erase v).filter Reach
  let B : Finset V := (Finset.univ.erase v) \ A
  have hxA : x ∈ A := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_erase.2 ⟨hxv, Finset.mem_univ x⟩, [x], SimplePath.singleton G x,
      fun _ => rfl, fun _ => rfl, ?_⟩
    simp [Ne.symm hxv]
  have hyB : y ∈ B := by
    rw [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩, fun ⟨_, hw⟩ => ?_⟩
    rcases hw with ⟨w, hw_p, hh, hl, hv⟩
    exact hv (hnow w hw_p hh hl)
  refine ⟨v, A, B, ⟨x, hxA⟩, ⟨y, hyB⟩,
    fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_filter v h)).1 rfl,
    fun h => (Finset.mem_erase.1 (Finset.sdiff_subset h)).1 rfl,
    Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), ?_⟩
  intro a ha b hb hadj
  have hb_er : b ∈ Finset.univ.erase v := Finset.sdiff_subset hb
  have hbv : b ≠ v := (Finset.mem_erase.1 hb_er).1
  have hb_notA : b ∉ A := (Finset.mem_sdiff.1 hb).2
  rcases (Finset.mem_filter.1 ha).2 with ⟨w, hw, hh, hl, hvw⟩
  have hb_not_w : b ∉ w := by
    intro hbw
    let idx := w.idxOf b
    have hidx : idx < w.length := List.idxOf_lt_length_iff.2 hbw
    let w' := w.take (idx + 1)
    have hw' : SimplePath G w' := hw.take (by omega)
    apply hb_notA
    rw [Finset.mem_filter]
    refine ⟨hb_er, w', hw', ?_, ?_, fun hvw' => hvw (List.mem_of_mem_take hvw')⟩
    · intro hne
      rw [List.head_eq_getElem]
      have : w'[0]'(by simp [w']; exact List.length_pos_iff.2 hw.nonempty) = w.head hw.nonempty := by
        simp [w', List.head_eq_getElem]
      exact this.trans (hh hw.nonempty)
    · intro hne
      have hw'_pos : 1 ≤ w'.length := by simp [w']; omega
      have hlen' : w'.length - 1 = idx := by simp [w']; omega
      rw [List.getLast_eq_getElem]
      have h1 : w'[w'.length - 1]'(by omega) = w'[idx]'(by simp [w']; omega) := by
        congr 1
      rw [h1]
      simp [w', idx]
  let w_ext := w ++ [b]
  have hdisj_wb : w.Disjoint [b] := by
    rw [List.disjoint_left]
    intro z hzw hzb
    simp only [List.mem_singleton] at hzb
    subst hzb
    exact hb_not_w hzw
  have hw_ext : SimplePath G w_ext :=
    hw.append_adj (SimplePath.singleton G b) hdisj_wb (by simpa [hl hw.nonempty] using hadj)
  apply hb_notA
  rw [Finset.mem_filter]
  refine ⟨hb_er, w_ext, hw_ext, ?_, ?_, ?_⟩
  · intro _; rw [List.head_append_of_ne_nil hw.nonempty]; exact hh hw.nonempty
  · intro _; simp [w_ext]
  · simp [w_ext, hvw, Ne.symm hbv]

/-- Single-edge simple graph on `{u, v}` (`u ≠ v`). -/
private def singleEdgeGraph (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun ⟨h1, h2⟩ => huv (h1.symm.trans h2))
    (fun ⟨h1, h2⟩ => huv (h2.symm.trans h1))⟩

/-- Every `C_{\ge m}`-free graph `G` (`4 ≤ m`) extends to a maximal `C_{\ge m}`-free supergraph `H ≥ G`
on `V`, in which every non-adjacent pair `u ≠ v` is joined by a `SimplePath H P` of length `≥ m`. -/
theorem exists_maximal_no_long_cycle (G : SimpleGraph V) {m : ℕ} (hm4 : 4 ≤ m)
    (hfree : ∀ l ∈ cycleLengths G, l < m) :
    ∃ H : SimpleGraph V, G ≤ H ∧
      (∀ l ∈ cycleLengths H, l < m) ∧
      (∀ u v : V, u ≠ v → ¬ H.Adj u v →
        ∃ P : List V, SimplePath H P ∧
          (∀ hne, P.head hne = u) ∧ (∀ hne, P.getLast hne = v) ∧ m ≤ P.length) := by
  classical
  have step_ind : ∀ (rem : ℕ) (G₀ : SimpleGraph V),
      (Fintype.card V).choose 2 - G₀.edgeFinset.card ≤ rem →
      (∀ l ∈ cycleLengths G₀, l < m) →
      ∃ H : SimpleGraph V, G₀ ≤ H ∧
        (∀ l ∈ cycleLengths H, l < m) ∧
        (∀ u v : V, u ≠ v → ¬ H.Adj u v →
          ∃ P : List V, SimplePath H P ∧
            (∀ hne, P.head hne = u) ∧ (∀ hne, P.getLast hne = v) ∧ m ≤ P.length) := by
    intro rem
    induction rem with
    | zero =>
      intro G₀ hrem hfree₀
      -- Either already maximal, or we can add an edge preserving `C_{≥ m}`-freeness (impossible when `rem = 0`!).
      by_cases hadd : ∃ u v : V, ∃ huv : u ≠ v, ¬ G₀.Adj u v ∧
          ∀ l ∈ cycleLengths (G₀ ⊔ singleEdgeGraph u v huv), l < m
      · rcases hadd with ⟨u, v, huv, hnot, _⟩
        let G₁ := G₀ ⊔ singleEdgeGraph u v huv
        have hlt_card : G₀.edgeFinset.card < G₁.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨edgeFinset_mono le_sup_left, fun heq => hnot ?_⟩
          have hmem : s(u, v) ∈ G₁.edgeFinset := by
            rw [mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [← heq, mem_edgeFinset] at hmem
          exact hmem
        have hbound : G₁.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
          card_edgeFinset_le_card_choose_two
        omega
      · push Not at hadd
        refine ⟨G₀, le_rfl, hfree₀, fun u v huv hnot => ?_⟩
        obtain ⟨l, hl_mem, hml⟩ := hadd u v huv hnot
        rcases (mem_cycleLengths_iff_exists_simpleCycle _ l).1 hl_mem with ⟨cyc, hcyc, rfl⟩
        -- `cyc` cannot be a `SimpleCycle G₀`, so at least one cyclic edge of `cyc` is `{u, v}`!
        have hhas_uv : ∃ k : ℕ, ∃ hk : k < cyc.length,
            let nxt := (k + 1) % cyc.length
            let a := cyc[k]'hk
            let b := cyc[nxt]'(Nat.mod_lt _ (by have := hcyc.three_le; omega))
            (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          by_contra hno
          push Not at hno
          have hG₀_cyc : SimpleCycle G₀ cyc := by
            refine ⟨hcyc.three_le, hcyc.nodup, adjChain_of_getElem cyc fun i hi => ?_, fun hne => ?_⟩
            · have hadj1 := hcyc.chain.getElem_adj i hi
              rcases hadj1 with h0 | h1
              · exact h0
              · exfalso
                have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hi
                have hno_i := hno i (Nat.lt_of_succ_lt hi)
                dsimp only at hno_i
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_i (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_i (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
            · have hadj_c := hcyc.close hne
              rw [List.getLast_eq_getElem, List.head_eq_getElem] at hadj_c
              rcases hadj_c with h0 | h1
              · rwa [List.getLast_eq_getElem, List.head_eq_getElem]
              · exfalso
                have hlast_lt : cyc.length - 1 < cyc.length := by have := hcyc.three_le; omega
                have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  have : cyc.length - 1 + 1 = cyc.length := by have := hcyc.three_le; omega
                  simp [this]
                have hno_l := hno (cyc.length - 1) hlast_lt
                dsimp only at hno_l
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_l (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_l (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
          exact Nat.not_lt.2 hml (hfree₀ _ hG₀_cyc.mem_cycleLengths)
        rcases hhas_uv with ⟨k, hk, hpair⟩
        let s := (k + 1) % cyc.length
        have hs_lt : s < cyc.length := Nat.mod_lt _ (by have := hcyc.three_le; omega)
        let rot := cyc.drop s ++ cyc.take s
        have hrot : SimpleCycle (G₀ ⊔ singleEdgeGraph u v huv) rot := hcyc.rotate s
        have hperm : rot.Perm cyc := by
          simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop s) (l₂ := cyc.take s)
        have hrot_len : rot.length = cyc.length := hperm.length_eq
        have hrot_head : rot[0]'(by omega) = cyc[s]'hs_lt := by
          have hd_ne : cyc.drop s ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
          have h1 : rot.head hrot.nonempty = (cyc.drop s).head hd_ne := List.head_append_of_ne_nil _
          rw [← List.head_eq_getElem hrot.nonempty, h1, List.head_eq_getElem hd_ne]
          simp
        have hrot_last : rot[rot.length - 1]'(by omega) = cyc[k]'hk := by
          by_cases hs0 : s = 0
          · have hk_eq : k = cyc.length - 1 := by
              have hle : k + 1 ≤ cyc.length := hk
              by_cases hlt' : k + 1 < cyc.length
              · have := Nat.mod_eq_of_lt hlt'
                dsimp [s] at hs0; omega
              · omega
            have hrot_eq : rot = cyc := by simp [rot, hs0]
            simp [hrot_eq, hk_eq]
          · have ht_ne : cyc.take s ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have hk_eq : s - 1 = k := by
              have hlt' : k + 1 < cyc.length := by
                by_contra hge
                have heq : k + 1 = cyc.length := by omega
                dsimp [s] at hs0; simp [heq] at hs0
              have := Nat.mod_eq_of_lt hlt'
              dsimp [s] at this ⊢; omega
            have h1 : rot.getLast hrot.nonempty = (cyc.take s).getLast ht_ne :=
              List.getLast_append_of_ne_nil _ ht_ne
            rw [← List.getLast_eq_getElem hrot.nonempty, h1, List.getLast_eq_getElem ht_ne]
            have htl : (cyc.take s).length = s := by simp; omega
            simp [htl, hk_eq]
        -- All internal edges `rot[i] ~ rot[i + 1]` (`0 ≤ i < rot.length - 1`) belong to `G₀`!
        have hrot_G₀ : SimplePath G₀ rot := by
          refine ⟨hrot.nonempty, hrot.nodup, adjChain_of_getElem rot fun i hi => ?_⟩
          have hadj1 := hrot.chain.getElem_adj i hi
          rcases hadj1 with h0 | h1
          · exact h0
          · exfalso
            have hends : (rot[0]'(by omega) = v ∧ rot[rot.length - 1]'(by omega) = u) ∨
                         (rot[0]'(by omega) = u ∧ rot[rot.length - 1]'(by omega) = v) := by
              rw [hrot_head, hrot_last]
              rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨h2', h1'⟩
              · exact Or.inr ⟨h2', h1'⟩
            have hlen4 : 4 ≤ rot.length := by omega
            rcases h1 with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩ <;> rcases hends with ⟨h0v, hlu⟩ | ⟨h0u, hlv⟩
            · have h_i : i = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans hlu.symm)
              omega
            · have h_i : i = 0 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans h0u.symm)
              have h_i1 : i + 1 = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                  (hi := hi) (hj := by omega)).1 (hiv.trans hlv.symm)
              omega
            · have h_i : i = 0 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans h0v.symm)
              have h_i1 : i + 1 = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                  (hi := hi) (hj := by omega)).1 (hiu.trans hlu.symm)
              omega
            · have h_i : i = rot.length - 1 :=
                (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                  (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans hlv.symm)
              omega
        rcases hpair with ⟨hku, hsv⟩ | ⟨hkv, hsu⟩
        · refine ⟨rot.reverse, hrot_G₀.reverse, ?_, ?_, by simp [hrot_len, hml]⟩
          · intro _; rw [List.head_reverse, List.getLast_eq_getElem, hrot_last]; exact hku
          · intro _; rw [List.getLast_reverse, List.head_eq_getElem, hrot_head]; exact hsv
        · refine ⟨rot, hrot_G₀, ?_, ?_, by omega⟩
          · intro _; rw [List.head_eq_getElem, hrot_head]; exact hsu
          · intro _; rw [List.getLast_eq_getElem, hrot_last]; exact hkv
    | succ rem' ih =>
      intro G₀ hrem hfree₀
      by_cases hadd : ∃ u v : V, ∃ huv : u ≠ v, ¬ G₀.Adj u v ∧
          ∀ l ∈ cycleLengths (G₀ ⊔ singleEdgeGraph u v huv), l < m
      · rcases hadd with ⟨u, v, huv, hnot, hfree₁⟩
        have hlt_card : G₀.edgeFinset.card < (G₀ ⊔ singleEdgeGraph u v huv).edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨edgeFinset_mono le_sup_left, fun heq => hnot ?_⟩
          have hmem : s(u, v) ∈ (G₀ ⊔ singleEdgeGraph u v huv).edgeFinset := by
            rw [mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [← heq, mem_edgeFinset] at hmem
          exact hmem
        let inst₀ : Fintype (G₀ ⊔ singleEdgeGraph u v huv).edgeSet := inferInstance
        have hsame : ∀ (i : Fintype (G₀ ⊔ singleEdgeGraph u v huv).edgeSet),
            (@edgeFinset V _ i).card = (@edgeFinset V _ inst₀).card := fun _ => by
          congr 2; exact Subsingleton.elim _ _
        obtain ⟨H, hG₁H, hHfree, hHmax⟩ := ih (G₀ ⊔ singleEdgeGraph u v huv)
          (by simp only [hsame] at hlt_card ⊢; omega) hfree₁
        exact ⟨H, le_sup_left.trans hG₁H, hHfree, hHmax⟩
      · -- Already maximal! Delegate to `rem = 0` logic? No, we can duplicate or factor — even simpler:
        -- Wait: when `¬ hadd`, `G₀` has NO addable edge, which works identically regardless of `rem`!
        -- Let's invoke `ih`? No, `hrem` doesn't guarantee `choose 2 - card ≤ rem'` unless `choose 2 - card ≤ rem'`!
        -- If `choose 2 - G₀.edgeFinset.card ≤ rem'`, `ih G₀` works!
        -- What if `(Fintype.card V).choose 2 - G₀.edgeFinset.card = rem' + 1`?
        -- Let's just prove the `¬ hadd` extraction as a standalone lemma `maximal_of_no_addable_edge` above!
        push Not at hadd
        refine ⟨G₀, le_rfl, hfree₀, fun u v huv hnot => ?_⟩
        obtain ⟨l, hl_mem, hml⟩ := hadd u v huv hnot
        rcases (mem_cycleLengths_iff_exists_simpleCycle _ l).1 hl_mem with ⟨cyc, hcyc, rfl⟩
        have hhas_uv : ∃ k : ℕ, ∃ hk : k < cyc.length,
            let nxt := (k + 1) % cyc.length
            let a := cyc[k]'hk
            let b := cyc[nxt]'(Nat.mod_lt _ (by have := hcyc.three_le; omega))
            (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          by_contra hno
          push Not at hno
          have hG₀_cyc : SimpleCycle G₀ cyc := by
            refine ⟨hcyc.three_le, hcyc.nodup, adjChain_of_getElem cyc fun i hi => ?_, fun hne => ?_⟩
            · rcases hcyc.chain.getElem_adj i hi with h0 | h1
              · exact h0
              · exfalso
                have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hi
                have hno_i := hno i (Nat.lt_of_succ_lt hi)
                dsimp only at hno_i
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_i (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_i (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
            · have hadj_c := hcyc.close hne
              rw [List.getLast_eq_getElem, List.head_eq_getElem] at hadj_c
              rcases hadj_c with h0 | h1
              · rwa [List.getLast_eq_getElem, List.head_eq_getElem]
              · exfalso
                have hlast_lt : cyc.length - 1 < cyc.length := by have := hcyc.three_le; omega
                have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
                  have : cyc.length - 1 + 1 = cyc.length := by have := hcyc.three_le; omega
                  simp [this]
                have hno_l := hno (cyc.length - 1) hlast_lt
                dsimp only at hno_l
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact hno_l (Or.inl ⟨ha, by simpa [hmod] using hb⟩)
                · exact hno_l (Or.inr ⟨ha, by simpa [hmod] using hb⟩)
          exact Nat.not_lt.2 hml (hfree₀ _ hG₀_cyc.mem_cycleLengths)
        rcases hhas_uv with ⟨k, hk, hpair⟩
        let s := (k + 1) % cyc.length
        have hs_lt : s < cyc.length := Nat.mod_lt _ (by have := hcyc.three_le; omega)
        let rot := cyc.drop s ++ cyc.take s
        have hrot : SimpleCycle (G₀ ⊔ singleEdgeGraph u v huv) rot := hcyc.rotate s
        have hperm : rot.Perm cyc := by
          simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop s) (l₂ := cyc.take s)
        have hrot_len : rot.length = cyc.length := hperm.length_eq
        have hrot_head : rot[0]'(by omega) = cyc[s]'hs_lt := by
          have hd_ne : cyc.drop s ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
          have h1 : rot.head hrot.nonempty = (cyc.drop s).head hd_ne := List.head_append_of_ne_nil _
          rw [← List.head_eq_getElem hrot.nonempty, h1, List.head_eq_getElem hd_ne]
          simp
        have hrot_last : rot[rot.length - 1]'(by omega) = cyc[k]'hk := by
          by_cases hs0 : s = 0
          · have hk_eq : k = cyc.length - 1 := by
              by_cases hlt' : k + 1 < cyc.length
              · have := Nat.mod_eq_of_lt hlt'
                dsimp [s] at hs0; omega
              · omega
            have hrot_eq : rot = cyc := by simp [rot, hs0]
            simp [hrot_eq, hk_eq]
          · have ht_ne : cyc.take s ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have hk_eq : s - 1 = k := by
              have hlt' : k + 1 < cyc.length := by
                by_contra hge
                have heq : k + 1 = cyc.length := by omega
                dsimp [s] at hs0; simp [heq] at hs0
              have := Nat.mod_eq_of_lt hlt'
              dsimp [s] at this ⊢; omega
            have h1 : rot.getLast hrot.nonempty = (cyc.take s).getLast ht_ne :=
              List.getLast_append_of_ne_nil _ ht_ne
            rw [← List.getLast_eq_getElem hrot.nonempty, h1, List.getLast_eq_getElem ht_ne]
            have htl : (cyc.take s).length = s := by simp; omega
            simp [htl, hk_eq]
        have hrot_G₀ : SimplePath G₀ rot := by
          refine ⟨hrot.nonempty, hrot.nodup, adjChain_of_getElem rot fun i hi => ?_⟩
          rcases hrot.chain.getElem_adj i hi with h0 | h1
          · exact h0
          · exfalso
            have hends : (rot[0]'(by omega) = v ∧ rot[rot.length - 1]'(by omega) = u) ∨
                         (rot[0]'(by omega) = u ∧ rot[rot.length - 1]'(by omega) = v) := by
              rw [hrot_head, hrot_last]
              rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨h2', h1'⟩
              · exact Or.inr ⟨h2', h1'⟩
            have hlen4 : 4 ≤ rot.length := by omega
            rcases h1 with ⟨hiu, hiv⟩ | ⟨hiv, hiu⟩ <;> rcases hends with ⟨h0v, hlu⟩ | ⟨h0u, hlv⟩
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans hlu.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiu.trans h0u.symm)
              have h_i1 := (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                (hi := hi) (hj := by omega)).1 (hiv.trans hlv.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := 0)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans h0v.symm)
              have h_i1 := (List.Nodup.getElem_inj_iff hrot.nodup (i := i + 1) (j := rot.length - 1)
                (hi := hi) (hj := by omega)).1 (hiu.trans hlu.symm); omega
            · have h_i := (List.Nodup.getElem_inj_iff hrot.nodup (i := i) (j := rot.length - 1)
                (hi := Nat.lt_of_succ_lt hi) (hj := by omega)).1 (hiv.trans hlv.symm); omega
        rcases hpair with ⟨hku, hsv⟩ | ⟨hkv, hsu⟩
        · refine ⟨rot.reverse, hrot_G₀.reverse, ?_, ?_, by simp [hrot_len, hml]⟩
          · intro _; rw [List.head_reverse, List.getLast_eq_getElem, hrot_last]; exact hku
          · intro _; rw [List.getLast_reverse, List.head_eq_getElem, hrot_head]; exact hsv
        · refine ⟨rot, hrot_G₀, ?_, ?_, by omega⟩
          · intro _; rw [List.head_eq_getElem, hrot_head]; exact hsu
          · intro _; rw [List.getLast_eq_getElem, hrot_last]; exact hkv
  exact step_ind ((Fintype.card V).choose 2 - G.edgeFinset.card) G le_rfl hfree

omit [DecidableEq V] in
/-- Existence of a maximum-length `SimplePath H P` from `X` to `Y` given at least one path of
length `≥ m₀`. -/
theorem exists_longest_simplePath_between (H : SimpleGraph V) (X Y : Set V) {m₀ : ℕ}
    (hex : ∃ P₀ : List V, SimplePath H P₀ ∧
      (∀ hne, P₀.head hne ∈ X) ∧ (∀ hne, P₀.getLast hne ∈ Y) ∧ m₀ ≤ P₀.length) :
    ∃ P : List V, SimplePath H P ∧
      (∀ hne, P.head hne ∈ X) ∧ (∀ hne, P.getLast hne ∈ Y) ∧ m₀ ≤ P.length ∧
      (∀ Q : List V, SimplePath H Q →
        (∀ hne, Q.head hne ∈ X) → (∀ hne, Q.getLast hne ∈ Y) → Q.length ≤ P.length) := by
  classical
  let Good (L : ℕ) : Prop :=
    ∃ P : List V, SimplePath H P ∧
      (∀ hne, P.head hne ∈ X) ∧ (∀ hne, P.getLast hne ∈ Y) ∧ P.length = L
  let S_len : Finset ℕ := (Finset.Icc 1 (Fintype.card V)).filter Good
  rcases hex with ⟨P₀, hP₀, hh₀, hl₀, hm₀⟩
  have hP₀_le : P₀.length ≤ Fintype.card V := hP₀.nodup.length_le_card
  have hP₀_pos : 1 ≤ P₀.length := List.length_pos_iff.2 hP₀.nonempty
  have hP₀_mem : P₀.length ∈ S_len :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hP₀_pos, hP₀_le⟩, P₀, hP₀, hh₀, hl₀, rfl⟩
  let L_max := S_len.max' ⟨P₀.length, hP₀_mem⟩
  have hL_mem : L_max ∈ S_len := Finset.max'_mem S_len ⟨P₀.length, hP₀_mem⟩
  rcases (Finset.mem_filter.1 hL_mem).2 with ⟨P, hP, hh, hl, hPlen⟩
  have hm_le : m₀ ≤ P.length := by
    rw [hPlen]
    exact le_trans hm₀ (Finset.le_max' S_len P₀.length hP₀_mem)
  refine ⟨P, hP, hh, hl, hm_le, fun Q hQ hQh hQl => ?_⟩
  have hQ_mem : Q.length ∈ S_len :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨List.length_pos_iff.2 hQ.nonempty,
      hQ.nodup.length_le_card⟩, Q, hQ, hQh, hQl, rfl⟩
  rw [hPlen]
  exact Finset.le_max' S_len Q.length hQ_mem

end TwoConnectedAndMaximal

section UnifiedKopylovPathLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
**Unified Kopylov Path-Cycle Contradiction Lemma:**
In a `2`-connected graph `H` with no cycle of length `≥ m` (`4 ≤ m`), no simple path `P` of length
`≥ m` can have `P[0]` adjacent to `≥ 2` internal vertices of `P`, `P[P.length - 1]` adjacent to
`≥ 2` internal vertices of `P`, and the sum of those internal neighbor counts `≥ m`.
-/
theorem unified_kopylov_path_contradiction {H : SimpleGraph V} [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {m : ℕ} (hm4 : 4 ≤ m)
    (hfree : ∀ l ∈ cycleLengths H, l < m)
    {P : List V} (hP : SimplePath H P) (hPlen : m ≤ P.length) :
    let A_idx := (Finset.Icc 1 (P.length - 2)).filter
      (fun j => if hj : j < P.length then H.Adj (P[0]'(by omega)) (P[j]'hj) else False)
    let B_idx := (Finset.Icc 1 (P.length - 2)).filter
      (fun i => if hi : i < P.length then H.Adj (P[P.length - 1]'(by omega)) (P[i]'hi) else False)
    ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) := by
  intro A_idx B_idx ⟨hA2, hB2, hABm⟩
  have hA_mem : ∀ j, j ∈ A_idx ↔ 1 ≤ j ∧ j ≤ P.length - 2 ∧
      ∃ hj : j < P.length, H.Adj (P[0]'(by omega)) (P[j]'hj) := by
    intro j
    simp only [A_idx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hj : j < P.length := by omega
      exact ⟨h1, h2, hj, by simpa [hj] using hif⟩
    · rintro ⟨h1, h2, hj, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hj, hadj]⟩
  have hB_mem : ∀ i, i ∈ B_idx ↔ 1 ≤ i ∧ i ≤ P.length - 2 ∧
      ∃ hi : i < P.length, H.Adj (P[P.length - 1]'(by omega)) (P[i]'hi) := by
    intro i
    simp only [B_idx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hi : i < P.length := by omega
      exact ⟨h1, h2, hi, by simpa [hi] using hif⟩
    · rintro ⟨h1, h2, hi, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hi, hadj]⟩
  -- Bound `j ≤ m - 2` for `j ∈ A_idx` and `P.length + 1 - m ≤ i` for `i ∈ B_idx`.
  have hA_ub : ∀ j ∈ A_idx, j ≤ m - 2 := by
    intro j hj
    rcases (hA_mem j).1 hj with ⟨hj1, hj2, hj_lt, hadj⟩
    by_contra hgt
    have hjm : m - 1 ≤ j := by omega
    let cyc := P.take (j + 1)
    have hcp : SimplePath H cyc := hP.take (by omega)
    have hclen : cyc.length = j + 1 := by simp [cyc]; omega
    have hcyc : SimpleCycle H cyc := by
      refine ⟨by omega, hcp.nodup, hcp.chain, fun hne => ?_⟩
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      have h0 : cyc[0]'(by omega) = P[0]'(by omega) := by simp [cyc]
      have hl : cyc[cyc.length - 1]'(by omega) = P[j]'hj_lt := by simp [cyc, hclen]
      rw [hl, h0]
      exact hadj.symm
    have := hfree _ hcyc.mem_cycleLengths
    omega
  have hB_lb : ∀ i ∈ B_idx, P.length + 1 - m ≤ i := by
    intro i hi
    rcases (hB_mem i).1 hi with ⟨hi1, hi2, hi_lt, hadj⟩
    by_contra hlt
    let cyc := P.drop i
    have hcp : SimplePath H cyc := hP.drop hi_lt
    have hclen : cyc.length = P.length - i := by simp [cyc]
    have hcyc : SimpleCycle H cyc := by
      refine ⟨by omega, hcp.nodup, hcp.chain, fun hne => ?_⟩
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      have h0 : cyc[0]'(by omega) = P[i]'hi_lt := by simp [cyc]
      have hl : cyc[cyc.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp [cyc, hclen]
        congr 1; omega
      rw [hl, h0]
      exact hadj
    have := hfree _ hcyc.mem_cycleLengths
    omega
  have hA_ne : A_idx.Nonempty := Finset.card_pos.1 (by omega)
  have hB_ne : B_idx.Nonempty := Finset.card_pos.1 (by omega)
  let a := A_idx.max' hA_ne
  let b := B_idx.min' hB_ne
  have ha_mem : a ∈ A_idx := Finset.max'_mem A_idx hA_ne
  have hb_mem : b ∈ B_idx := Finset.min'_mem B_idx hB_ne
  have ha_ge : A_idx.card ≤ a := by
    have hsub : A_idx ⊆ Finset.Icc 1 a := fun j hj =>
      Finset.mem_Icc.2 ⟨((hA_mem j).1 hj).1, Finset.le_max' A_idx j hj⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hb_le : b + B_idx.card ≤ P.length - 1 := by
    have hsub : B_idx ⊆ Finset.Icc b (P.length - 2) := fun i hi =>
      Finset.mem_Icc.2 ⟨Finset.min'_le B_idx i hi, ((hB_mem i).1 hi).2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  -- Split on `b < a` vs `a ≤ b`:
  by_cases hba : b < a
  · -- Case I (`b < a`): 4-line pigeonhole argument!
    let d := P.length + 1 - m
    let B₁ := B_idx.filter (· < a)
    let B₂ := B_idx.filter (a ≤ ·)
    have hB_union : B₁ ∪ B₂ = B_idx := by
      ext i
      by_cases hlt : i < a <;> simp [B₁, B₂, hlt, Nat.le_of_not_lt]
    have hB_disj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [B₁, B₂, Finset.mem_filter] at h1 h2; omega
    have hB_card : B₁.card + B₂.card = B_idx.card := by
      rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
    have hb_in_B₁ : b ∈ B₁ := Finset.mem_filter.2 ⟨hb_mem, hba⟩
    let b_star := B₁.max' ⟨b, hb_in_B₁⟩
    have hbs_mem_B₁ : b_star ∈ B₁ := Finset.max'_mem B₁ ⟨b, hb_in_B₁⟩
    have hbs_B : b_star ∈ B_idx := (Finset.mem_filter.1 hbs_mem_B₁).1
    have hbs_lt_a : b_star < a := (Finset.mem_filter.1 hbs_mem_B₁).2
    -- Helper: for any `i ∈ B_idx` and `j ∈ A_idx` with `i < j`, we cannot have `j - i ≤ d`!
    have hno_cross : ∀ i ∈ B_idx, ∀ j ∈ A_idx, i < j → d + 1 ≤ j - i := by
      intro i hi j hj hij
      by_contra hshort
      rcases (hB_mem i).1 hi with ⟨hi1, _, hi_lt, hadj_i⟩
      rcases (hA_mem j).1 hj with ⟨_, hj2, hj_lt, hadj_j⟩
      -- Build cycle `P[0 .. i] ++ (P[j .. L]).reverse` of length `(i + 1) + (P.length - j) ≥ m`!
      let pL := P.take (i + 1)
      let pR := (P.drop j).reverse
      have hpL : SimplePath H pL := hP.take (by omega)
      have hpR : SimplePath H pR := (hP.drop hj_lt).reverse
      have hpL_len : pL.length = i + 1 := by simp [pL]; omega
      have hpR_len : pR.length = P.length - j := by simp [pR]
      have hdisj_LR : pL.Disjoint pR := by
        rw [List.disjoint_left]
        intro x hxL hxR
        rw [List.mem_reverse] at hxR
        rcases List.mem_iff_getElem.1 hxL with ⟨r, hr, rfl⟩
        rcases List.mem_iff_getElem.1 hxR with ⟨s, hs, heq⟩
        have h1 : pL[r]'hr = P[r]'(by omega) := by simp [pL]
        have h2 : (P.drop j)[s]'hs = P[j + s]'(by simp at hs; omega) := by simp
        rw [h1, h2] at heq
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := r) (j := j + s)
          (hi := by omega) (hj := by simp at hs; omega)).1 heq.symm
        simp [hpL_len] at hr
        omega
      have hadj_mid : H.Adj (pL.getLast hpL.nonempty) (pR.head hpR.nonempty) := by
        rw [List.getLast_eq_getElem, List.head_reverse, List.getLast_eq_getElem]
        have h1 : pL[pL.length - 1]'(by omega) = P[i]'hi_lt := by simp [pL, hpL_len]
        have h2 : (P.drop j)[(P.drop j).length - 1]'(by simp; omega) = P[P.length - 1]'(by omega) := by
          simp; congr 1; omega
        rw [h1, h2]
        exact hadj_i.symm
      let cyc := pL ++ pR
      have hcp : SimplePath H cyc := hpL.append_adj hpR hdisj_LR hadj_mid
      have hcyc : SimpleCycle H cyc := by
        refine ⟨by simp [cyc, hpL_len, hpR_len]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
        rw [List.getLast_append_of_ne_nil _ hpR.nonempty, List.head_append_of_ne_nil hpL.nonempty]
        rw [List.getLast_reverse, List.head_eq_getElem, List.head_eq_getElem]
        have h1 : (P.drop j)[0]'(by simp; omega) = P[j]'hj_lt := by simp
        have h2 : pL[0]'(by omega) = P[0]'(by omega) := by simp [pL]
        rw [h1, h2]
        exact hadj_j.symm
      have := hfree _ hcyc.mem_cycleLengths
      simp [cyc, hpL_len, hpR_len] at this
      omega
    have hbs_gap : d + 1 ≤ a - b_star := hno_cross b_star hbs_B a ha_mem hbs_lt_a
    -- Inside `Finset.Icc 1 a` (size `a`), the three sets `A_idx`, `S₁ = (B₁.erase b_star).image (· + 1)`,
    -- and `S₂ = Finset.Icc (b_star + 1) (b_star + d)` are pairwise disjoint!
    let S₁ := (B₁.erase b_star).image (· + 1)
    let S₂ := Finset.Icc (b_star + 1) (b_star + d)
    have hA_sub : A_idx ⊆ Finset.Icc 1 a := fun j hj =>
      Finset.mem_Icc.2 ⟨((hA_mem j).1 hj).1, Finset.le_max' A_idx j hj⟩
    have hS₁_sub : S₁ ⊆ Finset.Icc 1 a := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      have hi_ne : i ≠ b_star := (Finset.mem_erase.1 hi).1
      have hi_B₁ : i ∈ B₁ := (Finset.mem_erase.1 hi).2
      have hi_le : i ≤ b_star := Finset.le_max' B₁ i hi_B₁
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hS₂_sub : S₂ ⊆ Finset.Icc 1 a := by
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    have hAS₁ : Disjoint A_idx S₁ := by
      rw [Finset.disjoint_left]
      intro j hjA hjS₁
      rcases Finset.mem_image.1 hjS₁ with ⟨i, hi, rfl⟩
      have hiB : i ∈ B_idx := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).1
      have := hno_cross i hiB (i + 1) hjA (by omega)
      omega
    have hAS₂ : Disjoint A_idx S₂ := by
      rw [Finset.disjoint_left]
      intro j hjA hjS₂
      rw [Finset.mem_Icc] at hjS₂
      have := hno_cross b_star hbs_B j hjA (by omega)
      omega
    have hS₁S₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.1 hx₁ with ⟨i, hi, rfl⟩
      have hi_ne : i ≠ b_star := (Finset.mem_erase.1 hi).1
      have hi_le : i ≤ b_star := Finset.le_max' B₁ i (Finset.mem_erase.1 hi).2
      rw [Finset.mem_Icc] at hx₂
      omega
    have hS₁_card : S₁.card = B₁.card - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_erase_of_mem hbs_mem_B₁]
    have hS₂_card : S₂.card = d := by
      simp [S₂]
    have hsum_a : A_idx.card + (B₁.card - 1) + d ≤ a := by
      have hu_sub : (A_idx ∪ S₁) ∪ S₂ ⊆ Finset.Icc 1 a :=
        Finset.union_subset (Finset.union_subset hA_sub hS₁_sub) hS₂_sub
      have hcard_u : ((A_idx ∪ S₁) ∪ S₂).card = A_idx.card + S₁.card + S₂.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAS₂, hS₁S₂⟩),
          Finset.card_union_of_disjoint hAS₁]
      have hle := Finset.card_le_card hu_sub
      rw [hcard_u, hS₁_card, hS₂_card, Nat.card_Icc] at hle
      omega
    have hB₂_card : B₂.card ≤ P.length - 1 - a := by
      have hsub2 : B₂ ⊆ Finset.Icc a (P.length - 2) := fun i hi =>
        Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hi).2, ((hB_mem i).1 (Finset.mem_filter.1 hi).1).2.1⟩
      have hle := Finset.card_le_card hsub2
      rw [Nat.card_Icc] at hle
      omega
    have hB₁_pos : 1 ≤ B₁.card := Finset.card_pos.2 ⟨b, hb_in_B₁⟩
    have ha_ub_P : a ≤ P.length - 2 := ((hA_mem a).1 ha_mem).2.1
    dsimp only [d] at hsum_a ⊢
    omega

  · -- Case II (`a ≤ b`): apply Two-Path Spine Stepping + Four-Piece Cycle Assembly!
    have hab : a ≤ b := Nat.le_of_not_lt hba
    have hb_lt1 : b + 1 < P.length := by omega
    let S : Finset V := (Finset.range (a + 1)).image
      (fun k => if hk : k < P.length then P[k]'hk else P[0]'(by omega))
    let T : Finset V := (Finset.Icc b (P.length - 1)).image
      (fun k => if hk : k < P.length then P[k]'hk else P[0]'(by omega))
    have hmem_S : ∀ z, z ∈ S ↔ ∃ k : ℕ, ∃ hk : k < P.length, k ≤ a ∧ P[k]'hk = z := by
      intro z
      simp only [S, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk_lt, hif⟩
        have hk : k < P.length := by omega
        exact ⟨k, hk, by omega, by simpa [hk] using hif⟩
      · rintro ⟨k, hk, hka, rfl⟩
        exact ⟨k, by omega, by simp [hk]⟩
    have hmem_T : ∀ z, z ∈ T ↔ ∃ k : ℕ, ∃ hk : k < P.length, b ≤ k ∧ P[k]'hk = z := by
      intro z
      simp only [T, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨k, ⟨hbk, hk2⟩, hif⟩
        have hk : k < P.length := by omega
        exact ⟨k, hk, hbk, by simpa [hk] using hif⟩
      · rintro ⟨k, hk, hbk, rfl⟩
        exact ⟨k, ⟨hbk, by omega⟩, by simp [hk]⟩
    -- Notice `a = b` (`S ∩ T = {P[a]}`) vs `a < b` (`Disjoint S T`):
    -- Wait: if `a = b`, we don't even need `assemble_four_piece_cycle` (just ONE bypass path avoiding `P[a]`!),
    -- OR we can handle `a = b` directly in 15 lines and `a < b` via `assemble_four_piece_cycle`!
    -- Wait: let's check BOTH!
    -- First build our left internal path builder (for ANY `α < a`, produces `L_S` in `S` from `P[α]` to `P[a]`
    -- of length `≥ A_idx.card + 1`) and right internal path builder (for ANY `β` with `b < β < P.length`,
    -- produces `L_T` in `T` from `P[b]` to `P[β]` of length `≥ B_idx.card + 1`)!
    have build_LS : ∀ (α : ℕ) (hα_lt : α < a),
        ∃ L_S : List V, SimplePath H L_S ∧ A_idx.card + 1 ≤ L_S.length ∧
          (∀ hne, L_S.head hne = P[α]'(by omega)) ∧
          (∀ hne, L_S.getLast hne = P[a]'(by omega)) ∧
          (∀ z ∈ L_S, z ∈ S) := by
      intro α hα_lt
      by_cases hα0 : α = 0
      · subst hα0
        obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
          simplePath_slice (G := H) hP (Nat.zero_le a) (by omega)
        refine ⟨(P.drop 0).take (a - 0 + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
        intro z hz
        rcases (hsl_m z).1 hz with ⟨k, hk, _, hka, rfl⟩
        exact (hmem_S _).2 ⟨k, hk, hka, rfl⟩
      · -- `1 ≤ α < a`: let `j₀ = (A_idx.filter (α < ·)).min'`, take `(P[0..α]).reverse ++ P[j₀..a]`!
        let A_hi := A_idx.filter (α < ·)
        have ha_hi : a ∈ A_hi := Finset.mem_filter.2 ⟨ha_mem, hα_lt⟩
        let j₀ := A_hi.min' ⟨a, ha_hi⟩
        have hj₀_hi : j₀ ∈ A_hi := Finset.min'_mem A_hi ⟨a, ha_hi⟩
        have hj₀_A : j₀ ∈ A_idx := (Finset.mem_filter.1 hj₀_hi).1
        have hα_j₀ : α < j₀ := (Finset.mem_filter.1 hj₀_hi).2
        have hj₀_a : j₀ ≤ a := Finset.le_max' A_idx j₀ hj₀_A
        rcases (hA_mem j₀).1 hj₀_A with ⟨_, _, hj₀_lt, hadj_j₀⟩
        obtain ⟨hp1, hp1_len, hp1_h, hp1_l, hp1_m⟩ :=
          simplePath_slice (G := H) hP (Nat.zero_le α) (by omega)
        obtain ⟨hp2, hp2_len, hp2_h, hp2_l, hp2_m⟩ :=
          simplePath_slice (G := H) hP hj₀_a (by omega)
        let s1 := ((P.drop 0).take (α - 0 + 1)).reverse
        let s2 := (P.drop j₀).take (a - j₀ + 1)
        have hs1 : SimplePath H s1 := hp1.reverse
        have hdisj_12 : s1.Disjoint s2 := by
          rw [List.disjoint_left]
          intro z hz1 hz2
          rw [List.mem_reverse] at hz1
          rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁α, rfl⟩
          rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hjk₂, _, heq⟩
          have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
          omega
        have hadj_12 : H.Adj (s1.getLast hs1.nonempty) (s2.head hp2.nonempty) := by
          rw [List.getLast_reverse, hp1_h hp1.nonempty, hp2_h hp2.nonempty]
          exact hadj_j₀
        let L_S := s1 ++ s2
        have hLS : SimplePath H L_S := hs1.append_adj hp2 hdisj_12 hadj_12
        -- Every `r ∈ A_idx` satisfies either `r ≤ α` (`P[r] ∈ s1`) or `j₀ ≤ r ≤ a` (`P[r] ∈ s2`), plus `P[0] ∈ s1`!
        have hcard_bound : A_idx.card + 1 ≤ L_S.length := by
          let idxSet : Finset ℕ := insert 0 A_idx
          have h0_not : 0 ∉ A_idx := fun h => by have := ((hA_mem 0).1 h).1; omega
          have hidx_card : idxSet.card = A_idx.card + 1 := Finset.card_insert_of_notMem h0_not
          let fP : ℕ → V := fun r => if hr : r < P.length then P[r]'hr else P[0]'(by omega)
          have hinj_on : Set.InjOn fP (idxSet : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < P.length := by
              rcases Finset.mem_insert.1 hr₁ with rfl | hA
              · omega
              · have := ((hA_mem r₁).1 hA).2.1; omega
            have h2 : r₂ < P.length := by
              rcases Finset.mem_insert.1 hr₂ with rfl | hA
              · omega
              · have := ((hA_mem r₂).1 hA).2.1; omega
            simp only [fP, h1, h2, ↓reduceDIte] at heq
            exact (List.Nodup.getElem_inj_iff hP.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
          have himg_sub : idxSet.image fP ⊆ L_S.toFinset := by
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
            rw [List.mem_toFinset, List.mem_append]
            rcases Finset.mem_insert.1 hr with rfl | hrA
            · left
              have h0_lt : 0 < P.length := by omega
              simp only [fP, h0_lt, ↓reduceDIte, s1, List.mem_reverse]
              exact (hp1_m _).2 ⟨0, h0_lt, le_refl 0, Nat.zero_le α, rfl⟩
            · have hr_lt : r < P.length := by have := ((hA_mem r).1 hrA).2.1; omega
              simp only [fP, hr_lt, ↓reduceDIte]
              by_cases hrα : r ≤ α
              · left
                rw [List.mem_reverse]
                exact (hp1_m _).2 ⟨r, hr_lt, Nat.zero_le r, hrα, rfl⟩
              · right
                have hjr : j₀ ≤ r := Finset.min'_le A_hi r (Finset.mem_filter.2 ⟨hrA, by omega⟩)
                have hra : r ≤ a := Finset.le_max' A_idx r hrA
                exact (hp2_m _).2 ⟨r, hr_lt, hjr, hra, rfl⟩
          rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLS.nodup]
          exact Finset.card_le_card himg_sub
        refine ⟨L_S, hLS, hcard_bound, ?_, ?_, ?_⟩
        · intro _; rw [List.head_append_of_ne_nil hs1.nonempty, List.head_reverse, hp1_l hp1.nonempty]
        · intro _; rw [List.getLast_append_of_ne_nil _ hp2.nonempty, hp2_l hp2.nonempty]
        · intro z hz
          rw [List.mem_append] at hz
          rcases hz with hz1 | hz2
          · rw [List.mem_reverse] at hz1
            rcases (hp1_m z).1 hz1 with ⟨k, hk, _, hka, rfl⟩
            exact (hmem_S _).2 ⟨k, hk, by omega, rfl⟩
          · rcases (hp2_m z).1 hz2 with ⟨k, hk, _, hka, rfl⟩
            exact (hmem_S _).2 ⟨k, hk, hka, rfl⟩

    have build_LT : ∀ (β : ℕ) (hβ_lo : b < β) (hβ_lt : β < P.length),
        ∃ L_T : List V, SimplePath H L_T ∧ B_idx.card + 1 ≤ L_T.length ∧
          (∀ hne, L_T.head hne = P[b]'(by omega)) ∧
          (∀ hne, L_T.getLast hne = P[β]'hβ_lt) ∧
          (∀ z ∈ L_T, z ∈ T) := by
      intro β hβ_lo hβ_lt
      by_cases hβL : β = P.length - 1
      · subst hβL
        obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
          simplePath_slice (G := H) hP (by omega : b ≤ P.length - 1) (by omega)
        refine ⟨(P.drop b).take (P.length - 1 - b + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
        intro z hz
        rcases (hsl_m z).1 hz with ⟨k, hk, hbk, _, rfl⟩
        exact (hmem_T _).2 ⟨k, hk, hbk, rfl⟩
      · let B_lo := B_idx.filter (· < β)
        have hb_lo : b ∈ B_lo := Finset.mem_filter.2 ⟨hb_mem, hβ_lo⟩
        let i₀ := B_lo.max' ⟨b, hb_lo⟩
        have hi₀_lo : i₀ ∈ B_lo := Finset.max'_mem B_lo ⟨b, hb_lo⟩
        have hi₀_B : i₀ ∈ B_idx := (Finset.mem_filter.1 hi₀_lo).1
        have hi₀_β : i₀ < β := (Finset.mem_filter.1 hi₀_lo).2
        have hb_i₀ : b ≤ i₀ := Finset.min'_le B_idx i₀ hi₀_B
        rcases (hB_mem i₀).1 hi₀_B with ⟨_, _, hi₀_lt, hadj_i₀⟩
        obtain ⟨hp1, _, hp1_h, hp1_l, hp1_m⟩ :=
          simplePath_slice (G := H) hP hb_i₀ hi₀_lt
        obtain ⟨hp2, _, hp2_h, hp2_l, hp2_m⟩ :=
          simplePath_slice (G := H) hP (by omega : β ≤ P.length - 1) (by omega)
        let t1 := (P.drop b).take (i₀ - b + 1)
        let t2 := ((P.drop β).take (P.length - 1 - β + 1)).reverse
        have ht2 : SimplePath H t2 := hp2.reverse
        have hdisj_12 : t1.Disjoint t2 := by
          rw [List.disjoint_left]
          intro z hz1 hz2
          rw [List.mem_reverse] at hz2
          rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁i, rfl⟩
          rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hβk₂, _, heq⟩
          have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
          omega
        have hadj_12 : H.Adj (t1.getLast hp1.nonempty) (t2.head ht2.nonempty) := by
          rw [hp1_l hp1.nonempty, List.head_reverse, hp2_l hp2.nonempty]
          exact hadj_i₀.symm
        let L_T := t1 ++ t2
        have hLT : SimplePath H L_T := hp1.append_adj ht2 hdisj_12 hadj_12
        have hcard_bound : B_idx.card + 1 ≤ L_T.length := by
          let idxSet : Finset ℕ := insert (P.length - 1) B_idx
          have hL_not : (P.length - 1) ∉ B_idx := fun h => by have := ((hB_mem _).1 h).2.1; omega
          have hidx_card : idxSet.card = B_idx.card + 1 := Finset.card_insert_of_notMem hL_not
          let fP : ℕ → V := fun r => if hr : r < P.length then P[r]'hr else P[0]'(by omega)
          have hinj_on : Set.InjOn fP (idxSet : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < P.length := by
              rcases Finset.mem_insert.1 hr₁ with rfl | hB
              · omega
              · have := ((hB_mem r₁).1 hB).2.1; omega
            have h2 : r₂ < P.length := by
              rcases Finset.mem_insert.1 hr₂ with rfl | hB
              · omega
              · have := ((hB_mem r₂).1 hB).2.1; omega
            simp only [fP, h1, h2, ↓reduceDIte] at heq
            exact (List.Nodup.getElem_inj_iff hP.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
          have himg_sub : idxSet.image fP ⊆ L_T.toFinset := by
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
            rw [List.mem_toFinset, List.mem_append]
            rcases Finset.mem_insert.1 hr with rfl | hrB
            · right
              have hL_lt : P.length - 1 < P.length := by omega
              simp only [fP, hL_lt, ↓reduceDIte, t2, List.mem_reverse]
              exact (hp2_m _).2 ⟨P.length - 1, hL_lt, by omega, le_rfl, rfl⟩
            · have hr_lt : r < P.length := by have := ((hB_mem r).1 hrB).2.1; omega
              simp only [fP, hr_lt, ↓reduceDIte]
              by_cases hrβ : β ≤ r
              · right
                rw [List.mem_reverse]
                exact (hp2_m _).2 ⟨r, hr_lt, hrβ, by omega, rfl⟩
              · left
                have hri : r ≤ i₀ := Finset.le_max' B_lo r (Finset.mem_filter.2 ⟨hrB, by omega⟩)
                have hbr : b ≤ r := Finset.min'_le B_idx r hrB
                exact (hp1_m _).2 ⟨r, hr_lt, hbr, hri, rfl⟩
          rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLT.nodup]
          exact Finset.card_le_card himg_sub
        refine ⟨L_T, hLT, hcard_bound, ?_, ?_, ?_⟩
        · intro _; rw [List.head_append_of_ne_nil hp1.nonempty, hp1_h hp1.nonempty]
        · intro _; rw [List.getLast_append_of_ne_nil _ ht2.nonempty, List.getLast_reverse, hp2_h hp2.nonempty]
        · intro z hz
          rw [List.mem_append] at hz
          rcases hz with hz1 | hz2
          · rcases (hp1_m z).1 hz1 with ⟨k, hk, hbk, _, rfl⟩
            exact (hmem_T _).2 ⟨k, hk, hbk, rfl⟩
          · rw [List.mem_reverse] at hz2
            rcases (hp2_m z).1 hz2 with ⟨k, hk, hβk, _, rfl⟩
            exact (hmem_T _).2 ⟨k, hk, by omega, rfl⟩

    -- Apply `exists_two_disjoint_paths_along_spine`:
    have haS : P[a]'(by omega) ∈ S := (hmem_S _).2 ⟨a, by omega, le_rfl, rfl⟩
    have hPS_disj : ∀ k : ℕ, (hk : k < P.length) → a < k → P[k]'hk ∉ S := by
      intro k hk hak hmem
      rcases (hmem_S _).1 hmem with ⟨k', hk', hk'a, heq⟩
      have := (List.Nodup.getElem_inj_iff hP.nodup (i := k') (j := k) (hi := hk') (hj := hk)).1 heq
      omega
    have hcut : ∀ q : ℕ, (hq_lo : a ≤ q) → (hq_hi : q ≤ b) →
        ∃ (w : List V) (hw : SimplePath H w) (k : ℕ) (hk : k < P.length),
          w.head hw.nonempty ∈ S.erase (P[q]'(by omega)) ∧
          q < k ∧ w.getLast hw.nonempty = P[k]'hk ∧ P[q]'(by omega) ∉ w := by
      intro q hq_lo hq_hi
      have h0_ne_q : P[0]'(by omega) ≠ P[q]'(by omega) :=
        (List.Nodup.getElem_inj_iff hP.nodup (i := 0) (j := q) (hi := by omega) (hj := by omega)).not.2 (by omega)
      have hL_ne_q : P[P.length - 1]'(by omega) ≠ P[q]'(by omega) :=
        (List.Nodup.getElem_inj_iff hP.nodup (i := P.length - 1) (j := q) (hi := by omega) (hj := by omega)).not.2 (by omega)
      obtain ⟨w, hw, hh, hl, hnot⟩ := h2c.2 (P[q]'(by omega)) (P[0]'(by omega)) (P[P.length - 1]'(by omega)) h0_ne_q hL_ne_q
      refine ⟨w, hw, P.length - 1, by omega, ?_, by omega, hl hw.nonempty, hnot⟩
      rw [hh hw.nonempty]
      exact Finset.mem_erase.2 ⟨h0_ne_q, (hmem_S _).2 ⟨0, by omega, by omega, rfl⟩⟩
    obtain ⟨u, β, hβ_lt, R_b, R_β, hRb, hRβ, huS, hbβ, hR_disj, hheads, hRb_last, hRβ_last,
      hRb_S, hRβ_S, hRb_P, hRβ_P⟩ :=
      exists_two_disjoint_paths_along_spine (G := H) hP hab hb_lt1 haS hPS_disj hcut
    rcases (hmem_S u).1 (Finset.mem_of_mem_erase huS) with ⟨α, hα_P, hα_le, hPα⟩
    have hα_lt : α < a := by
      by_contra hge
      have heq : α = a := by omega
      subst heq
      exact (Finset.mem_erase.1 huS).1 hPα.symm
    obtain ⟨L_S, hLS, hLS_card, hLS_h_fn, hLS_l, hLS_sub⟩ := build_LS α hα_lt
    have hLS_h : L_S.head hLS.nonempty = P[α]'(by omega) := hLS_h_fn hLS.nonempty
    obtain ⟨L_T, hLT, hLT_card, hLT_h_fn, hLT_l, hLT_sub⟩ := build_LT β hbβ hβ_lt
    have hLT_h : L_T.head hLT.nonempty = P[b]'(by omega) := hLT_h_fn hLT.nonempty
    -- Subcase II.1: `a < b` (`Disjoint S T` — apply `assemble_four_piece_cycle` directly!)
    by_cases hab_lt : a < b
    · have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro z hzS hzT
        rcases (hmem_S z).1 hzS with ⟨k₁, hk₁, hk₁a, rfl⟩
        rcases (hmem_T _).1 hzT with ⟨k₂, hk₂, hbk₂, heq⟩
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
        omega
      obtain ⟨cyc, hcyc, hcyc_len⟩ :=
        assemble_four_piece_cycle (G := H) hST hLS (by omega)
          (hLS_h.trans hPα) (hLS_l hLS.nonempty) hLS_sub
          hLT (by omega) hLT_h (hLT_l hLT.nonempty) hLT_sub
          hRb hRβ hR_disj hheads hRb_last hRβ_last hRb_S hRβ_S
          (fun z hz hzT => by
            rcases (hmem_T z).1 hzT with ⟨k, hk, hbk, rfl⟩
            have hkb := hRb_P k hk hbk hz
            subst hkb; rfl)
          (fun z hz hzT => by
            rcases (hmem_T z).1 hzT with ⟨k, hk, hbk, rfl⟩
            have hkβ := hRβ_P k hk hbk hz
            subst hkβ; rfl)
      have := hfree _ hcyc.mem_cycleLengths
      omega
    · -- Subcase II.2: `a = b`! Then `R_b.head = R_b.getLast = P[a]` (`R_b` is `[P[a]]`!), so
      -- `R_β` starts at `u = P[α]` and ends at `P[β]`, avoiding `P[a]` (`a < β`)!
      -- Splice `L_S` (`u → P[a]`), `L_T` (`P[a] → P[β]`), and `R_β.reverse` (`P[β] → u`)!
      have hab_eq : a = b := by omega
      have hPa_eq_Pb : P[a]'(by omega) = P[b]'(by omega) := by congr 1
      have hRb_head_pa : R_b.head hRb.nonempty = P[a]'(by omega) := by
        have hPaS : P[a]'(by omega) ∈ S := haS
        have hPa_in_Rb : P[a]'(by omega) ∈ R_b := by
          rw [hPa_eq_Pb, ← hRb_last]
          exact List.getLast_mem hRb.nonempty
        exact (hRb_S _ hPa_in_Rb hPaS).symm
      have hRβ_head_u : R_β.head hRβ.nonempty = u := by
        rcases hheads with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso
          exact (Finset.mem_erase.1 huS).1 (h1.symm.trans hRb_head_pa)
      -- `L_S` (`u → P[a]`) and `L_T` (`P[a] → P[β]`) overlap ONLY at `P[a]`!
      have hdisj_ST_a : L_S.dropLast.Disjoint L_T := by
        rw [List.disjoint_left]
        intro z hzS hzT
        have hz_in_S : z ∈ S := hLS_sub z (List.dropLast_sublist _ |>.subset hzS)
        have hz_in_T : z ∈ T := hLT_sub z hzT
        rcases (hmem_S z).1 hz_in_S with ⟨k₁, hk₁, hk₁a, rfl⟩
        rcases (hmem_T _).1 hz_in_T with ⟨k₂, hk₂, hbk₂, heq⟩
        have hk_eq := (List.Nodup.getElem_inj_iff hP.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
        have hk₁_eq_a : k₁ = a := by omega
        subst hk₁_eq_a
        have hnp := hLS.nodup
        rw [← List.dropLast_append_getLast hLS.nonempty, List.nodup_append] at hnp
        exact hnp.2.2 _ hzS _ (List.mem_singleton_self _) (hLS_l hLS.nonempty).symm
      let P_ST := L_S.dropLast ++ L_T
      have hPST : SimplePath H P_ST := hLS.splice hLT
        (((hLS_l hLS.nonempty).trans hPa_eq_Pb).trans hLT_h.symm) hdisj_ST_a
      have hPST_len : P_ST.length = L_S.length + L_T.length - 1 := by simp [P_ST]; omega
      have hLS_dl_ne : L_S.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hPST_head : P_ST.head hPST.nonempty = u := by
        rw [List.head_append_of_ne_nil hLS_dl_ne, List.head_eq_getElem, ← hPα, ← hLS_h, List.head_eq_getElem]
        simp
      have hPST_last : P_ST.getLast hPST.nonempty = P[β]'hβ_lt := by
        rw [List.getLast_append_of_ne_nil _ hLT.nonempty, hLT_l hLT.nonempty]
      -- Now close `P_ST` (`u → P[β]`, length `≥ m + 1`) with `R_β.reverse` (`P[β] → u`)!
      have hRβ_len2 : 2 ≤ R_β.length := by
        by_contra hlt
        have h1 : R_β.length = 1 := by have := List.length_pos_iff.2 hRβ.nonempty; omega
        have heq : u = P[β]'hβ_lt := by
          rw [← hRβ_head_u, ← hRβ_last, List.head_eq_getElem, List.getLast_eq_getElem]
          congr 1; omega
        rw [← hPα] at heq
        have := (List.Nodup.getElem_inj_iff hP.nodup (i := α) (j := β) (hi := hα_P) (hj := hβ_lt)).1 heq
        omega
      let R_rev := R_β.reverse
      have hRrev : SimplePath H R_rev := hRβ.reverse
      have hRrev_head : R_rev.head hRrev.nonempty = P[β]'hβ_lt := by
        simpa [R_rev, List.head_reverse] using hRβ_last
      have hRrev_last : R_rev.getLast hRrev.nonempty = u := by
        simpa [R_rev, List.getLast_reverse] using hRβ_head_u
      let R_tail := R_rev.take (R_rev.length - 1)
      have hRtail : SimplePath H R_tail := hRrev.take (by simp [R_rev]; omega)
      have hRtail_eq : R_tail = R_rev.dropLast := List.dropLast_eq_take.symm
      have hRtail_head : R_tail.head hRtail.nonempty = P[β]'hβ_lt := by
        rw [List.head_eq_getElem, ← hRrev_head, List.head_eq_getElem]
        simp [R_tail]
      have hRtail_not_u : u ∉ R_tail := by
        rw [hRtail_eq]
        have hnp := hRrev.nodup
        rw [← List.dropLast_append_getLast hRrev.nonempty, List.nodup_append] at hnp
        exact fun h => hnp.2.2 u h _ (List.mem_singleton_self _) hRrev_last.symm
      have hdisj_close : P_ST.dropLast.Disjoint R_tail := by
        rw [List.disjoint_left]
        intro z hz_pst hz_rt
        have hz_rβ : z ∈ R_β := List.mem_reverse.1 (hRtail_eq ▸ List.dropLast_sublist _ |>.subset hz_rt)
        have hz_ne_u : z ≠ u := fun h => hRtail_not_u (h ▸ hz_rt)
        have hz_ne_pβ : z ≠ P[β]'hβ_lt := by
          have hnp := hPST.nodup
          rw [← List.dropLast_append_getLast hPST.nonempty, List.nodup_append] at hnp
          exact fun h => hnp.2.2 z hz_pst _ (List.mem_singleton_self _) (h.trans hPST_last.symm)
        have hz_in : z ∈ P_ST := List.dropLast_sublist _ |>.subset hz_pst
        rw [List.mem_append] at hz_in
        rcases hz_in with hz_ls | hz_lt
        · exact hz_ne_u ((hRβ_S z hz_rβ (hLS_sub z (List.dropLast_sublist _ |>.subset hz_ls))).trans hRβ_head_u)
        · rcases (hmem_T z).1 (hLT_sub z hz_lt) with ⟨k, hk, hak, rfl⟩
          have hkβ := hRβ_P k hk hak hz_rβ
          subst hkβ
          exact hz_ne_pβ rfl
      let cyc := P_ST.dropLast ++ R_tail
      have hcp : SimplePath H cyc := hPST.splice hRtail (hPST_last.trans hRtail_head.symm) hdisj_close
      have hPST_dl_ne : P_ST.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp [hPST_len] at this; omega
      have hcyc : SimpleCycle H cyc := by
        refine ⟨by simp [cyc, R_tail, R_rev, hPST_len]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
        rw [List.getLast_append_of_ne_nil _ hRtail.nonempty,
          List.head_append_of_ne_nil hPST_dl_ne, List.head_eq_getElem]
        simp only [List.getElem_dropLast, ← List.head_eq_getElem hPST.nonempty, hPST_head]
        have hsplit : R_rev = R_tail ++ [u] := by
          rw [hRtail_eq, ← hRrev_last]
          exact (List.dropLast_append_getLast hRrev.nonempty).symm
        have hch := hRrev.chain
        rw [hsplit, adjChain_append] at hch
        simpa using hch.2.2 hRtail.nonempty (List.cons_ne_nil u [])
      have hclen : L_S.length + L_T.length - 1 ≤ cyc.length := by
        simp [cyc, R_tail, R_rev, hPST_len]; omega
      have := hfree _ hcyc.mem_cycleLengths
      omega

end UnifiedKopylovPathLemma

section DisintegrationAndMainBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges of `H` induced on `U : Finset V`. -/
def edgesIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ :=
  (H.induce (U : Set V)).edgeFinset.card

/-- Degree of `x` restricted to neighbors inside `U : Finset V`. -/
def degIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (x : V) : ℕ :=
  (U.filter (H.Adj x)).card

omit [DecidableEq V] in
theorem edgesIn_univ (H : SimpleGraph V) [DecidableRel H.Adj] :
    edgesIn H Finset.univ = H.edgeFinset.card := by
  classical
  unfold edgesIn
  let iso : H.induce (↑(Finset.univ : Finset V) : Set V) ≃g H :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, Finset.mem_univ x⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr iso.mapEdgeSet

omit [Fintype V] in
theorem edgesIn_erase (H : SimpleGraph V) [DecidableRel H.Adj] {U : Finset V} {v : V} (hv : v ∈ U) :
    edgesIn H (U.erase v) + degIn H U v = edgesIn H U := by
  classical
  unfold edgesIn degIn
  let HU := H.induce (U : Set V)
  let vU : (U : Set V) := ⟨v, hv⟩
  have h1 := card_edgeFinset_induce_compl_singleton HU vU
  have hdeg : HU.degree vU = (U.filter (H.Adj v)).card := by
    rw [← card_neighborFinset_eq_degree]
    let f : ↥(U : Set V) → V := Subtype.val
    have hinj : Function.Injective f := Subtype.coe_injective
    have himg : (HU.neighborFinset vU).image f = U.filter (H.Adj v) := by
      ext z
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨w, hwU⟩, hadj, rfl⟩
        exact ⟨hwU, hadj⟩
      · rintro ⟨hzU, hadj⟩
        exact ⟨⟨z, hzU⟩, hadj, rfl⟩
    rw [← Finset.card_image_of_injective _ hinj, himg]
  have hind : (HU.induce {x : (U : Set V) | x ≠ vU}).edgeFinset.card =
      (H.induce (↑(U.erase v) : Set V)).edgeFinset.card := by
    let eqv : {x : (U : Set V) | x ≠ vU} ≃ (↑(U.erase v) : Set V) :=
      { toFun := fun ⟨⟨x, hxU⟩, hne⟩ =>
          ⟨x, Finset.mem_erase.2 ⟨fun h => hne (Subtype.ext h), hxU⟩⟩
        invFun := fun ⟨x, hxE⟩ =>
          ⟨⟨x, Finset.mem_of_mem_erase hxE⟩, fun h => (Finset.mem_erase.1 hxE).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let iso : HU.induce {x : (U : Set V) | x ≠ vU} ≃g H.induce (↑(U.erase v) : Set V) :=
      { toEquiv := eqv
        map_rel_iff' := Iff.rfl }
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [← hind, ← hdeg, h1]

omit [Fintype V] [DecidableEq V] in
theorem edgesIn_le_choose_two (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    edgesIn H U ≤ U.card.choose 2 := by
  unfold edgesIn
  simpa [Fintype.card_coe] using
    (card_edgeFinset_le_card_choose_two (G := H.induce (U : Set V)))

omit [Fintype V] in
/-- Core-peeling lemma up to size `α + 1`: starting from `U` with `α + 1 ≤ U.card`, iteratively
deleting vertices of internal degree `≤ α` either reaches a subset of size `α + 1` or stops at an
`(α + 1)`-core `F` (with `∀ w ∉ F, w ∈ U → (F.filter (H.Adj w)).card ≤ α`). -/
theorem peel_to_alpha_core (H : SimpleGraph V) [DecidableRel H.Adj] (α : ℕ) :
    ∀ (U : Finset V), α + 1 ≤ U.card →
      (edgesIn H U ≤ (α + 1).choose 2 + α * (U.card - (α + 1))) ∨
      (∃ F : Finset V, F ⊆ U ∧ α + 2 ≤ F.card ∧
        (∀ x ∈ F, α + 1 ≤ degIn H F x) ∧
        (∀ w ∈ U, w ∉ F → degIn H F w ≤ α)) := by
  intro U hU_lo
  have hind : ∀ (steps : ℕ) (W : Finset V), W ⊆ U → W.card - (α + 1) ≤ steps → α + 1 ≤ W.card →
      (∀ w ∈ U, w ∉ W → ∀ F ⊆ W, degIn H F w ≤ α) →
      (edgesIn H W ≤ (α + 1).choose 2 + α * (W.card - (α + 1))) ∨
      (∃ F : Finset V, F ⊆ W ∧ α + 2 ≤ F.card ∧
        (∀ x ∈ F, α + 1 ≤ degIn H F x) ∧
        (∀ w ∈ U, w ∉ F → degIn H F w ≤ α)) := by
    intro steps
    induction steps with
    | zero =>
      intro W _ hst hW_lo _
      left
      have hW_eq : W.card = α + 1 := by omega
      simpa [hW_eq] using edgesIn_le_choose_two H W
    | succ steps' ih =>
      intro W hWU hst hW_lo hdel
      by_cases hW_eq : W.card = α + 1
      · left
        simpa [hW_eq] using edgesIn_le_choose_two H W
      · have hW_gt : α + 2 ≤ W.card := by omega
        by_cases hex_low : ∃ z ∈ W, degIn H W z ≤ α
        · rcases hex_low with ⟨z, hzW, hz_deg⟩
          let W' := W.erase z
          have hW'_card : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
          have hdel' : ∀ w ∈ U, w ∉ W' → ∀ F ⊆ W', degIn H F w ≤ α := by
            intro w hwU hwW' F hFW'
            by_cases hwz : w = z
            · subst hwz
              have hsub : F.filter (H.Adj w) ⊆ W.filter (H.Adj w) :=
                Finset.filter_subset_filter _ (hFW'.trans (Finset.erase_subset w W))
              exact le_trans (Finset.card_le_card hsub) hz_deg
            · have hwW : w ∉ W := fun h => hwW' (Finset.mem_erase.2 ⟨hwz, h⟩)
              exact hdel w hwU hwW F (hFW'.trans (Finset.erase_subset z W))
          rcases ih W' (Finset.Subset.trans (Finset.erase_subset z W) hWU)
            (by omega) (by omega) hdel' with hleft | ⟨F, hFW', hFc, hFdeg, hFout⟩
          · left
            have her := edgesIn_erase H hzW
            have hmul : α * (W.card - (α + 1)) = α * (W'.card - (α + 1)) + α := by
              have : W.card - (α + 1) = (W'.card - (α + 1)) + 1 := by omega
              rw [this, Nat.mul_add, Nat.mul_one]
            dsimp only [W'] at *
            omega
          · exact Or.inr ⟨F, hFW'.trans (Finset.erase_subset z W), hFc, hFdeg, hFout⟩
        · push Not at hex_low
          refine Or.inr ⟨W, Finset.Subset.refl W, hW_gt, hex_low, fun w hwU hwW => ?_⟩
          exact hdel w hwU hwW W (Finset.Subset.refl W)
  rcases hind (U.card - (α + 1)) U (Finset.Subset.refl U) le_rfl hU_lo
    (fun _ hwU hnot _ _ => absurd hwU hnot) with h1 | ⟨F, hFU, hFc, hFd, hFo⟩
  · exact Or.inl h1
  · exact Or.inr ⟨F, hFU, hFc, hFd, hFo⟩

omit [Fintype V] in
/-- Relative disintegration into a protected subset `Keep ⊆ U` with threshold `r`: either peels all
of `U \ Keep` (yielding `edgesIn H U ≤ edgesIn H Keep + r * (U.card - Keep.card)`) or stops at
`U' ⊃ Keep` where every `z ∈ U' \ Keep` has `r + 1 ≤ degIn H U' z`. -/
theorem peel_into_keep (H : SimpleGraph V) [DecidableRel H.Adj] (Keep : Finset V) (r : ℕ) :
    ∀ (U : Finset V), Keep ⊆ U →
      (edgesIn H U ≤ edgesIn H Keep + r * (U.card - Keep.card)) ∨
      (∃ U' : Finset V, Keep ⊆ U' ∧ U' ⊆ U ∧ (U' \ Keep).Nonempty ∧
        (∀ z ∈ U' \ Keep, r + 1 ≤ degIn H U' z)) := by
  intro U hKU
  have hind : ∀ (steps : ℕ) (W : Finset V), Keep ⊆ W → W ⊆ U → (W \ Keep).card ≤ steps →
      (edgesIn H W ≤ edgesIn H Keep + r * (W.card - Keep.card)) ∨
      (∃ U' : Finset V, Keep ⊆ U' ∧ U' ⊆ W ∧ (U' \ Keep).Nonempty ∧
        (∀ z ∈ U' \ Keep, r + 1 ≤ degIn H U' z)) := by
    intro steps
    induction steps with
    | zero =>
      intro W hKW _ hst
      left
      have hempty : W \ Keep = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hst)
      have hWK : W = Keep := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hempty) hKW
      simp [hWK]
    | succ steps' ih =>
      intro W hKW hWU hst
      by_cases hne : (W \ Keep).Nonempty
      · by_cases hex_low : ∃ z ∈ W \ Keep, degIn H W z ≤ r
        · rcases hex_low with ⟨z, hzWK, hz_deg⟩
          have hzW : z ∈ W := (Finset.mem_sdiff.1 hzWK).1
          have hzK : z ∉ Keep := (Finset.mem_sdiff.1 hzWK).2
          let W' := W.erase z
          have hKW' : Keep ⊆ W' := fun x hx =>
            Finset.mem_erase.2 ⟨fun h => hzK (h ▸ hx), hKW hx⟩
          have hsdiff_card : (W' \ Keep).card < (W \ Keep).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.erase_subset z W) (Finset.Subset.refl _), fun heq => ?_⟩
            have : z ∈ W' \ Keep := heq ▸ hzWK
            exact (Finset.notMem_erase z W) (Finset.mem_sdiff.1 this).1
          rcases ih W' hKW' (Finset.Subset.trans (Finset.erase_subset z W) hWU) (by omega) with
            hleft | ⟨U', hKU', hU'W', hU'ne, hU'deg⟩
          · left
            have her := edgesIn_erase H hzW
            have hK_le : Keep.card < W.card := by
              have hW_pos : 1 ≤ W.card := Finset.card_pos.2 ⟨z, hzW⟩
              have := Finset.card_le_card hKW'
              have hWc := Finset.card_erase_of_mem hzW
              dsimp only [W'] at *
              omega
            have hW'_c : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
            have hmul : r * (W.card - Keep.card) = r * (W'.card - Keep.card) + r := by
              have : W.card - Keep.card = (W'.card - Keep.card) + 1 := by rw [hW'_c]; omega
              rw [this, Nat.mul_add, Nat.mul_one]
            rw [hmul]
            dsimp only [W'] at *
            omega
          · exact Or.inr ⟨U', hKU', hU'W'.trans (Finset.erase_subset z W), hU'ne, hU'deg⟩
        · push Not at hex_low
          exact Or.inr ⟨W, hKW, Finset.Subset.refl W, hne, hex_low⟩
      · left
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        have hWK : W = Keep := Finset.Subset.antisymm hne hKW
        simp [hWK]
  rcases hind (U \ Keep).card U hKU (Finset.Subset.refl U) le_rfl with
    h1 | ⟨U', hKU', hU'U, hne, hdeg⟩
  · exact Or.inl h1
  · exact Or.inr ⟨U', hKU', hU'U, hne, hdeg⟩

/--
**Erdős–Gallai Circumference Theorem (1959):**
Every finite simple graph `G` on `n ≥ 1` vertices with no cycle of length `> c` (`c ≥ 2`) satisfies
`2 * G.edgeFinset.card ≤ c * (n - 1)`.
-/
theorem erdos_gallai_circumference :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
        ∀ (G : SimpleGraph W) [DecidableRel G.Adj] {c : ℕ}, 2 ≤ c →
          (∀ l ∈ cycleLengths G, l ≤ c) →
          2 * G.edgeFinset.card ≤ c * (n - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 W _ _ hcardW G _ c hc2 hfree
    by_cases hnc : n ≤ c
    · have hle : 2 * G.edgeFinset.card ≤ 2 * n.choose 2 := by
        have := card_edgeFinset_le_card_choose_two (G := G)
        rw [hcardW] at this
        omega
      rw [two_mul_choose_two] at hle
      exact le_trans hle (Nat.mul_le_mul_right (n - 1) hnc)
    · have hcn : c + 1 ≤ n := by omega
      have hn3 : 3 ≤ Fintype.card W := by omega
      by_cases h2c : IsTwoConnected G
      · -- `G` is `2`-connected on `n ≥ c + 1 ≥ 3` vertices!
        by_cases hlow : ∃ v : W, 2 * G.degree v ≤ c
        · rcases hlow with ⟨v, hv_deg⟩
          have hdel_eq := card_edgeFinset_induce_compl_singleton G v
          have hcard_sub : Fintype.card {x : W | x ≠ v} = n - 1 := by
            have heqv : {x : W | x ≠ v} ≃ ↑(Finset.univ.erase v) :=
              Equiv.subtypeEquivRight (fun x => by simp)
            rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, hcardW]
          have hfree_sub : ∀ l ∈ cycleLengths (G.induce {x : W | x ≠ v}), l ≤ c := fun l hl =>
            hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
          have hih := ih (n - 1) (by omega) (by omega) hcard_sub (G.induce {x : W | x ≠ v}) hc2 hfree_sub
          have hmul : c * (n - 1 - 1) + c = c * (n - 1) := by
            have : n - 1 = (n - 1 - 1) + 1 := by omega
            conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
          omega
        · -- Contradiction: `2`-connected `G` with `∀ v, c / 2 + 1 ≤ G.degree v` and `n ≥ c + 1` has a cycle `> c`!
          exfalso
          push Not at hlow
          have hmin_deg : ∀ v : W, c / 2 + 1 ≤ G.degree v := fun v => by
            have := hlow v; omega
          by_cases hc_eq2 : c = 2
          · -- `c = 2`: `∀ v, 2 ≤ G.degree v`. Longest simple path `P` in `G` closes a cycle of length `≥ 3 > 2`!
            subst hc_eq2
            have hex0 : Nonempty W := Fintype.card_pos_iff.1 (by omega)
            obtain ⟨w₀⟩ := hex0
            obtain ⟨P, hP, _, _, _, hPmax⟩ :=
              exists_longest_simplePath_between G Set.univ Set.univ (m₀ := 1)
                ⟨[w₀], SimplePath.singleton G w₀, fun _ => trivial, fun _ => trivial, by simp⟩
            let u₀ := P[0]'(List.length_pos_iff.2 hP.nonempty)
            have hnbr_in_P : ∀ z ∈ G.neighborFinset u₀, z ∈ P := by
              intro z hz
              rw [mem_neighborFinset] at hz
              by_contra hz_not
              let Q := z :: P
              have hQ : SimplePath G Q := by
                refine ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩, ?_⟩
                rw [adjChain_cons_iff]
                refine ⟨hP.chain, fun _ => ?_⟩
                rw [List.head_eq_getElem]
                exact hz.symm
              have hle := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
              simp [Q] at hle
            have hdeg2 : 2 ≤ (G.neighborFinset u₀).card := by
              rw [card_neighborFinset_eq_degree]; exact hmin_deg u₀
            -- `P.toFinset` contains `u₀` AND `G.neighborFinset u₀` (`≥ 2` vertices, disjoint from `{u₀}`),
            -- and every `z ∈ G.neighborFinset u₀` appears at some index `1 ≤ j < P.length`; the max index `j ≥ 2`!
            let A_idx := (Finset.Icc 1 (P.length - 1)).filter
              (fun j => if hj : j < P.length then G.Adj u₀ (P[j]'hj) else False)
            have hbij_sub : G.neighborFinset u₀ ⊆ A_idx.image
                (fun j => if hj : j < P.length then P[j]'hj else u₀) := by
              intro z hz
              have hzP := hnbr_in_P z hz
              rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
              have hadj : G.Adj u₀ (P[j]'hj) := (mem_neighborFinset G u₀ _).1 hz
              have hj_pos : 1 ≤ j := by
                by_contra hj0
                have h0 : j = 0 := by omega
                subst h0
                exact hadj.ne rfl
              rw [Finset.mem_image]
              refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj_pos, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
            have hA_card : 2 ≤ A_idx.card :=
              le_trans hdeg2 (le_trans (Finset.card_le_card hbij_sub) Finset.card_image_le)
            have hA_ne : A_idx.Nonempty := Finset.card_pos.1 (by omega)
            let j_max := A_idx.max' hA_ne
            have hj_mem : j_max ∈ A_idx := Finset.max'_mem A_idx hA_ne
            have hj_ge2 : 2 ≤ j_max := by
              have hsub : A_idx ⊆ Finset.Icc 1 j_max := fun j hj =>
                Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1, Finset.le_max' A_idx j hj⟩
              have := Finset.card_le_card hsub
              rw [Nat.card_Icc] at this
              omega
            have hj_lt : j_max < P.length := by
              have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj_mem).1).2; omega
            have hadj_jm : G.Adj u₀ (P[j_max]'hj_lt) := by
              have := (Finset.mem_filter.1 hj_mem).2
              simpa [hj_lt] using this
            let cyc := P.take (j_max + 1)
            have hcp : SimplePath G cyc := hP.take (by omega)
            have hclen : cyc.length = j_max + 1 := by simp [cyc]; omega
            have hcyc : SimpleCycle G cyc := by
              refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
              rw [List.getLast_eq_getElem, List.head_eq_getElem]
              have h0 : cyc[0]'(by omega) = u₀ := by simp [cyc, u₀]
              have hl : cyc[cyc.length - 1]'(by omega) = P[j_max]'hj_lt := by simp [cyc, hclen]
              rw [hl, h0]
              exact hadj_jm.symm
            have := hfree _ hcyc.mem_cycleLengths
            omega
          · -- `c ≥ 3`: `m := c + 1 ≥ 4`! Extend `G` to maximal `C_{≥ c + 1}`-free `H ≥ G`!
            have hm4 : 4 ≤ c + 1 := by omega
            obtain ⟨H, hGH, hHfree, hHmax⟩ :=
              exists_maximal_no_long_cycle G hm4 (fun l hl => Nat.lt_succ_of_le (hfree l hl))
            classical
            have hH2c : IsTwoConnected H := h2c.mono hGH
            -- `H` cannot be complete (`⊤`), otherwise a clique of size `n ≥ c + 1` gives `(c + 1) ∈ cycleLengths H`!
            have hnot_top : ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v := by
              by_contra hall
              push Not at hall
              have hclq : H.IsClique (↑(Finset.univ : Finset W) : Set W) :=
                fun x _ y _ hxy => hall x y hxy
              have hmem_c1 : c + 1 ∈ cycleLengths H :=
                mem_cycleLengths_of_cliqueFinset hclq (by omega) (by simp [hcardW]; omega)
              have := hHfree (c + 1) hmem_c1
              omega
            rcases hnot_top with ⟨u₁, v₁, huv₁, hnot_adj₁⟩
            obtain ⟨P₀, hP₀, _, _, hP₀_len⟩ := hHmax u₁ v₁ huv₁ hnot_adj₁
            obtain ⟨P, hP, _, _, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H Set.univ Set.univ ⟨P₀, hP₀, fun _ => trivial, fun _ => trivial, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := by
                refine ⟨by omega, hP.nodup, hP.chain, fun _ => ?_⟩
                rw [List.getLast_eq_getElem, List.head_eq_getElem]
                exact hadj.symm
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            have hA_ge : c / 2 + 1 ≤ A_idx.card := by
              have hdegH : c / 2 + 1 ≤ (H.neighborFinset x₀).card := by
                rw [card_neighborFinset_eq_degree]
                exact le_trans (hmin_deg x₀) (SimpleGraph.degree_le_of_le hGH)
              have hsub : H.neighborFinset x₀ ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                rw [mem_neighborFinset] at hz
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hz.symm⟩⟩
                  have := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj_ne0 : j ≠ 0 := fun h => by subst h; exact hz.ne rfl
                have hj_neL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hz
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hz]⟩, by simp [hj]⟩
              exact le_trans hdegH (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hB_ge : c / 2 + 1 ≤ B_idx.card := by
              have hdegH : c / 2 + 1 ≤ (H.neighborFinset xL).card := by
                rw [card_neighborFinset_eq_degree]
                exact le_trans (hmin_deg xL) (SimpleGraph.degree_le_of_le hGH)
              have hsub : H.neighborFinset xL ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                rw [mem_neighborFinset] at hz
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := P ++ [z]
                  have hdisj_Pz : P.Disjoint [z] := by
                    rw [List.disjoint_left]; intro w hwP hwz
                    simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                  have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                    (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hz)
                  have := hPmax Q hQ (fun _ => trivial) (fun _ => trivial)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi_ne0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hz.symm
                have hi_neL : i ≠ P.length - 1 := fun h => by subst h; exact hz.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hz]⟩, by simp [hi]⟩
              exact le_trans hdegH (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ c + 1 ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            exact hcontra_path ⟨by omega, by omega, by omega⟩
      · -- `¬ IsTwoConnected G`: split at cut-vertex `v`!
        obtain ⟨v, A, B, hAne, hBne, hvA, hvB, hdisj, huniv, hcross⟩ :=
          not_isTwoConnected_decomp G hn3 h2c
        have hsplit := card_edgeFinset_of_cutVertex G v A B hvA hvB hdisj huniv hcross
        have hA_pos : 1 ≤ A.card := Finset.card_pos.2 hAne
        have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
        have hsum_AB : A.card + B.card = n - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, huniv,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardW]
        have hcard_iA : Fintype.card (↑(insert v A) : Set W) = A.card + 1 := by
          simp [Finset.card_insert_of_notMem hvA]
        have hcard_iB : Fintype.card (↑(insert v B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hvB]
        have hihA := ih (A.card + 1) (by omega) (by omega) hcard_iA (G.induce (↑(insert v A) : Set W)) hc2
          (fun l hl => hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        have hihB := ih (B.card + 1) (by omega) (by omega) hcard_iB (G.induce (↑(insert v B) : Set W)) hc2
          (fun l hl => hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        simp only [Nat.add_sub_cancel] at hihA hihB
        have hadd_c : c * A.card + c * B.card = c * (n - 1) := by
          rw [← Nat.mul_add, hsum_AB]
        omega

/--
**Kopylov–Woodall Circumference Lower Bound:**
For every `k ≥ 0`, `n ≥ 2k + 3`, and `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card`, `G` contains a cycle of length at least `n - k`.
-/
theorem circumference_ge_sub :
    ∀ (n k : ℕ), 2 * k + 3 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        ∃ c ∈ cycleLengths G, n - k ≤ c := by
  -- Prove contrapositive by strong induction on `n` over arbitrary `W` with `Fintype.card W = n`:
  suffices hcontra : ∀ (n : ℕ),
      ∀ (k : ℕ), 2 * k + 3 ≤ n →
        ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n →
          ∀ (G : SimpleGraph W) [DecidableRel G.Adj],
            (∀ l ∈ cycleLengths G, l < n - k) →
            G.edgeFinset.card ≤ (n - k - 1).choose 2 + (k + 2).choose 2 by
    intro n k hn G _ hedge
    by_contra hno
    push Not at hno
    have hle := hcontra n k hn (Fintype.card_fin n) G hno
    unfold edgeThreshold at hedge
    omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn W _ _ hcardW G _ hfree
    let m := n - k
    by_cases hm3 : m ≤ 3
    · -- `n - k ≤ 3` and `n ≥ 2k + 3` forces `k = 0, n = 3`!
      have hk0 : k = 0 := by omega
      have hn3_eq : n = 3 := by omega
      subst hk0 hn3_eq
      -- `G` on 3 vertices with no cycle of length `< 3`? No, `l < 3` means `cycleLengths G = ∅`,
      -- so `G ≠ ⊤` (`e(G) < 3.choose 2 = 3`, i.e., `e(G) ≤ 2 = 2.choose 2 + 2.choose 2`)!
      have hbound : G.edgeFinset.card ≤ (3 : ℕ).choose 2 := by
        simpa [hcardW] using card_edgeFinset_le_card_choose_two (G := G)
      by_cases hlt3 : G.edgeFinset.card < 3
      · have : (3 - 0 - 1 : ℕ).choose 2 + (0 + 2 : ℕ).choose 2 = 2 := by decide
        omega
      · exfalso
        have hc3 : (3 : ℕ).choose 2 = 3 := by decide
        have heq3 : G.edgeFinset.card = 3 := by omega
        -- Every pair of distinct vertices in `W` (`|W| = 3`) is adjacent in `G`!
        have hclq : G.IsClique (↑(Finset.univ : Finset W) : Set W) := by
          intro x _ y _ hxy
          by_contra hnot
          have hssub : G.edgeFinset ⊂ (⊤ : SimpleGraph W).edgeFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨edgeFinset_mono le_top, fun heq => hnot ?_⟩
            have hmem : s(x, y) ∈ (⊤ : SimpleGraph W).edgeFinset := by
              rw [mem_edgeFinset]; exact hxy
            rw [← heq, mem_edgeFinset] at hmem
            exact hmem
          have hlt_top := Finset.card_lt_card hssub
          rw [card_edgeFinset_top_eq_card_choose_two, hcardW] at hlt_top
          have : (3 : ℕ).choose 2 = 3 := by decide
          omega
        have h3_mem : 3 ∈ cycleLengths G :=
          mem_cycleLengths_of_cliqueFinset hclq (by omega) (by simp [hcardW])
        have := hfree 3 h3_mem
        omega
    · have hm4 : 4 ≤ m := by omega
      have hn3 : 3 ≤ Fintype.card W := by omega
      by_cases h2c : IsTwoConnected G
      · -- `2`-connected Kopylov disintegration!
        obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_maximal_no_long_cycle G hm4 hfree
        classical
        have hH2c : IsTwoConnected H := h2c.mono hGH
        have hedge_le : G.edgeFinset.card ≤ H.edgeFinset.card :=
          Finset.card_le_card (edgeFinset_mono hGH)
        let α := (m - 1) / 2
        have hα1 : 1 ≤ α := by omega
        have hα_univ : α + 1 ≤ (Finset.univ : Finset W).card := by
          rw [Finset.card_univ, hcardW]; omega
        rcases peel_to_alpha_core H α Finset.univ hα_univ with h_empty | ⟨F, _, hF_lo, hF_deg, hF_out⟩
        · rw [edgesIn_univ, Finset.card_univ, hcardW] at h_empty
          have hsub_eq : n - (α + 1) = n - α - 1 := by omega
          rw [hsub_eq] at h_empty
          exact le_trans hedge_le (le_trans h_empty (kopylov_empty_core_le hn))
        · -- Step 1: `F` is a clique in `H`!
          have hF_clq : H.IsClique (F : Set W) := by
            intro u huF v hvF huv
            by_contra hnot_uv
            obtain ⟨P₀, hP₀, hh₀, hl₀, hP₀_len⟩ := hHmax u v huv hnot_uv
            obtain ⟨P, hP, hPh, hPl, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H (F : Set W) (F : Set W)
                ⟨P₀, hP₀, fun hne => by rw [hh₀ hne]; exact huF, fun hne => by rw [hl₀ hne]; exact hvF, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hx₀F : x₀ ∈ F := by simpa [x₀, List.head_eq_getElem] using hPh hP.nonempty
            have hxLF : xL ∈ F := by simpa [xL, List.getLast_eq_getElem] using hPl hP.nonempty
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := ⟨by omega, hP.nodup, hP.chain,
                fun _ => by rw [List.getLast_eq_getElem, List.head_eq_getElem]; exact hadj.symm⟩
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            have hA_ge : α + 1 ≤ A_idx.card := by
              have hsub : F.filter (H.Adj x₀) ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                have hzF : z ∈ F := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj x₀ z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj.symm⟩⟩
                  have := hPmax Q hQ (fun _ => hzF)
                    (fun _ => by rw [List.getLast_cons hP.nonempty]; exact hPl hP.nonempty)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj0 : j ≠ 0 := fun h => by subst h; exact hadj.ne rfl
                have hjL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hadj
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
              exact le_trans (hF_deg x₀ hx₀F) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hB_ge : α + 1 ≤ B_idx.card := by
              have hsub : F.filter (H.Adj xL) ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                have hzF : z ∈ F := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj xL z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := P ++ [z]
                  have hdisj_Pz : P.Disjoint [z] := by
                    rw [List.disjoint_left]; intro w hwP hwz
                    simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                  have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                    (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
                  have := hPmax Q hQ (fun _ => by rw [List.head_append_of_ne_nil hP.nonempty]; exact hPh hP.nonempty)
                    (fun _ => by simp [Q]; exact hzF)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hadj.symm
                have hiL : i ≠ P.length - 1 := fun h => by subst h; exact hadj.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hadj]⟩, by simp [hi]⟩
              exact le_trans (hF_deg xL hxLF) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            dsimp only [α, m] at hA_ge hB_ge hcontra_path hm4
            exact hcontra_path ⟨by omega, by omega, by omega⟩

          -- Step 2: `F.card ≤ m - 1` (since `F` is a clique in `C_{≥ m}`-free `H`), and disintegrate
          -- `Finset.univ \ F` into `Keep = F` with degree threshold `r = m - s`!
          let s := F.card
          have hs_le_m1 : s ≤ m - 1 := by
            by_contra hgt
            have hmem_m : m ∈ cycleLengths H :=
              mem_cycleLengths_of_cliqueFinset hF_clq (by omega) (by omega)
            have := hHfree m hmem_m
            omega
          let r := m - s
          rcases peel_into_keep H F r Finset.univ (Finset.subset_univ F) with
            hpeeled | ⟨U', hFU', _, hU'_ne, hU'_deg⟩
          · rw [edgesIn_univ, Finset.card_univ, hcardW] at hpeeled
            have hF_edges : edgesIn H F ≤ s.choose 2 := edgesIn_le_choose_two H F
            have hbound_s : s.choose 2 + (m - s) * (n - s) ≤ (n - k - 1).choose 2 + (k + 2).choose 2 := by
              have hslo : (n - k - 1) / 2 + 2 ≤ s := by
                have : (n - k - 1) = m - 1 := by omega
                rw [this]; exact hF_lo
              exact kopylov_clique_core_le hn hslo (by omega)
            dsimp only [r, s, m] at *
            exact le_trans hedge_le (le_trans (by omega) hbound_s)
          · -- Contradiction: `U' \ F` is nonempty with `∀ z ∈ U' \ F, m - s + 1 ≤ degIn H U' z`!
            exfalso
            rcases hU'_ne with ⟨w₀, hw₀_sd⟩
            have hw₀_notF : w₀ ∉ F := (Finset.mem_sdiff.1 hw₀_sd).2
            have hex_non : ∃ u₀ ∈ F, ¬ H.Adj u₀ w₀ := by
              by_contra hall_adj
              push Not at hall_adj
              have hfilt : F.filter (H.Adj w₀) = F :=
                Finset.filter_true_of_mem (fun u hu => (hall_adj u hu).symm)
              have hdeg_w := hF_out w₀ (Finset.mem_univ w₀) hw₀_notF
              unfold degIn at hdeg_w
              rw [hfilt] at hdeg_w
              change s ≤ α at hdeg_w
              omega
            rcases hex_non with ⟨u₀, hu₀F, hnot_u₀w₀⟩
            obtain ⟨P₀, hP₀, hh₀, hl₀, hP₀_len⟩ :=
              hHmax u₀ w₀ (fun h => hw₀_notF (h ▸ hu₀F)) hnot_u₀w₀
            obtain ⟨P, hP, hPh, hPl, hPlen, hPmax⟩ :=
              exists_longest_simplePath_between H (F : Set W) (↑(U' \ F) : Set W)
                ⟨P₀, hP₀, fun hne => by rw [hh₀ hne]; exact hu₀F,
                  fun hne => by rw [hl₀ hne]; exact hw₀_sd, hP₀_len⟩
            let x₀ := P[0]'(by omega)
            let xL := P[P.length - 1]'(by omega)
            have hx₀F : x₀ ∈ F := by simpa [x₀, List.head_eq_getElem] using hPh hP.nonempty
            have hxL_sd : xL ∈ U' \ F := by simpa [xL, List.getLast_eq_getElem] using hPl hP.nonempty
            have hnot_0L : ¬ H.Adj x₀ xL := by
              intro hadj
              have hcyc : SimpleCycle H P := ⟨by omega, hP.nodup, hP.chain,
                fun _ => by rw [List.getLast_eq_getElem, List.head_eq_getElem]; exact hadj.symm⟩
              have := hHfree _ hcyc.mem_cycleLengths
              omega
            let A_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun j => if hj : j < P.length then H.Adj x₀ (P[j]'hj) else False)
            let B_idx := (Finset.Icc 1 (P.length - 2)).filter
              (fun i => if hi : i < P.length then H.Adj xL (P[i]'hi) else False)
            -- `x₀ ∈ F` is adjacent to all `s - 1` vertices of `F.erase x₀`, every one of which lies on `P`!
            have hA_ge : s - 1 ≤ A_idx.card := by
              have hsub : F.erase x₀ ⊆ A_idx.image
                  (fun j => if hj : j < P.length then P[j]'hj else x₀) := by
                intro z hz
                have hzx₀ : z ≠ x₀ := (Finset.mem_erase.1 hz).1
                have hzF : z ∈ F := (Finset.mem_erase.1 hz).2
                have hadj : H.Adj x₀ z := hF_clq hx₀F hzF hzx₀.symm
                have hzP : z ∈ P := by
                  by_contra hz_not
                  let Q := z :: P
                  have hQ : SimplePath H Q := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                    (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj.symm⟩⟩
                  have := hPmax Q hQ (fun _ => hzF)
                    (fun _ => by rw [List.getLast_cons hP.nonempty]; exact hPl hP.nonempty)
                  simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨j, hj, rfl⟩
                have hj0 : j ≠ 0 := fun h => by subst h; exact hzx₀ rfl
                have hjL : j ≠ P.length - 1 := fun h => by subst h; exact hnot_0L hadj
                rw [Finset.mem_image]
                refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hj, hadj]⟩, by simp [hj]⟩
              have hcard_er : (F.erase x₀).card = s - 1 := Finset.card_erase_of_mem hx₀F
              rw [← hcard_er]
              exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
            -- Every neighbor `z ∈ U'` of `xL` also lies on `P`!
            have hB_ge : r + 1 ≤ B_idx.card := by
              have hsub : U'.filter (H.Adj xL) ⊆ B_idx.image
                  (fun i => if hi : i < P.length then P[i]'hi else xL) := by
                intro z hz
                have hzU' : z ∈ U' := (Finset.mem_filter.1 hz).1
                have hadj : H.Adj xL z := (Finset.mem_filter.1 hz).2
                have hzP : z ∈ P := by
                  by_contra hz_not
                  by_cases hzF : z ∈ F
                  · -- `z ∈ F` and `z ∉ P`: since `x₀ ∈ P`, `z ≠ x₀`, so `H.Adj z x₀` (as `F` is a clique),
                    -- making `z :: P` a `SimpleCycle H` of length `P.length + 1 ≥ m + 1`!
                    have hzx₀ : z ≠ x₀ := fun h => hz_not (h ▸ List.getElem_mem _)
                    have hadj_z0 : H.Adj z x₀ := hF_clq hzF hx₀F hzx₀
                    let cyc := z :: P
                    have hcp : SimplePath H cyc := ⟨List.cons_ne_nil z P, List.nodup_cons.2 ⟨hz_not, hP.nodup⟩,
                      (adjChain_cons_iff H).2 ⟨hP.chain, fun _ => by rw [List.head_eq_getElem]; exact hadj_z0⟩⟩
                    have hcyc : SimpleCycle H cyc := by
                      refine ⟨by simp [cyc]; omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
                      have hlast_c : cyc.getLast (List.cons_ne_nil z P) = xL := by
                        rw [List.getLast_cons hP.nonempty, List.getLast_eq_getElem]
                      rw [hlast_c, List.head_cons]
                      exact hadj
                    have := hHfree _ hcyc.mem_cycleLengths
                    simp [cyc] at this
                    omega
                  · -- `z ∈ U' \ F` and `z ∉ P`: appending `z` extends `P` with endpoint in `U' \ F`!
                    let Q := P ++ [z]
                    have hdisj_Pz : P.Disjoint [z] := by
                      rw [List.disjoint_left]; intro w hwP hwz
                      simp only [List.mem_singleton] at hwz; subst hwz; exact hz_not hwP
                    have hQ : SimplePath H Q := hP.append_adj (SimplePath.singleton H z) hdisj_Pz
                      (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
                    have := hPmax Q hQ
                      (fun _ => by rw [List.head_append_of_ne_nil hP.nonempty]; exact hPh hP.nonempty)
                      (fun _ => by simp [Q]; exact ⟨hzU', hzF⟩)
                    simp [Q] at this
                rcases List.mem_iff_getElem.1 hzP with ⟨i, hi, rfl⟩
                have hi0 : i ≠ 0 := fun h => by subst h; exact hnot_0L hadj.symm
                have hiL : i ≠ P.length - 1 := fun h => by subst h; exact hadj.ne rfl
                rw [Finset.mem_image]
                refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [hi, hadj]⟩, by simp [hi]⟩
              exact le_trans (hU'_deg xL hxL_sd) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
            have hcontra_path : ¬ (2 ≤ A_idx.card ∧ 2 ≤ B_idx.card ∧ m ≤ A_idx.card + B_idx.card) :=
              unified_kopylov_path_contradiction hH2c hm4 hHfree hP hPlen
            dsimp only [r, s, α, m] at hA_ge hB_ge hF_lo hs_le_m1 hcontra_path hm4
            exact hcontra_path ⟨by omega, by omega, by omega⟩
      · -- Non-`2`-connected cut-vertex split!
        obtain ⟨v, A, B, hAne, hBne, hvA, hvB, hdisj, huniv, hcross⟩ :=
          not_isTwoConnected_decomp G hn3 h2c
        have hsplit := card_edgeFinset_of_cutVertex G v A B hvA hvB hdisj huniv hcross
        have hA_pos : 1 ≤ A.card := Finset.card_pos.2 hAne
        have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
        have hsum_AB : A.card + B.card = n - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, huniv,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardW]
        have hcard_iA : Fintype.card (↑(insert v A) : Set W) = A.card + 1 := by
          simp [Finset.card_insert_of_notMem hvA]
        have hcard_iB : Fintype.card (↑(insert v B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hvB]
        have hfreeA : ∀ l ∈ cycleLengths (G.induce (↑(insert v A) : Set W)), l < m := fun l hl =>
          hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
        have hfreeB : ∀ l ∈ cycleLengths (G.induce (↑(insert v B) : Set W)), l < m := fun l hl =>
          hfree l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
        by_cases hA_big : m ≤ A.card + 1
        · let k₁ := k - B.card
          have hbk : B.card ≤ k := by omega
          have hnA : 2 * k₁ + 3 ≤ A.card + 1 := by omega
          have hmA : (A.card + 1) - k₁ = m := by omega
          have hihA := ih (A.card + 1) (by omega) k₁ hnA hcard_iA (G.induce (↑(insert v A) : Set W))
            (by rwa [hmA])
          rw [hmA] at hihA
          have htrivB : (G.induce (↑(insert v B) : Set W)).edgeFinset.card ≤ (B.card + 1).choose 2 := by
            simpa [Finset.card_insert_of_notMem hvB] using
              card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v B) : Set W))
          have hconv := choose_two_sub_split hB_pos hbk
          dsimp only [m, k₁] at hihA ⊢
          omega
        · by_cases hB_big : m ≤ B.card + 1
          · let k₂ := k - A.card
            have hak : A.card ≤ k := by omega
            have hnB : 2 * k₂ + 3 ≤ B.card + 1 := by omega
            have hmB : (B.card + 1) - k₂ = m := by omega
            have hihB := ih (B.card + 1) (by omega) k₂ hnB hcard_iB (G.induce (↑(insert v B) : Set W))
              (by rwa [hmB])
            rw [hmB] at hihB
            have htrivA : (G.induce (↑(insert v A) : Set W)).edgeFinset.card ≤ (A.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvA] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v A) : Set W))
            have hconv := choose_two_sub_split hA_pos hak
            dsimp only [m, k₂] at hihB ⊢
            omega
          · have htrivA : (G.induce (↑(insert v A) : Set W)).edgeFinset.card ≤ (A.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvA] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v A) : Set W))
            have htrivB : (G.induce (↑(insert v B) : Set W)).edgeFinset.card ≤ (B.card + 1).choose 2 := by
              simpa [Finset.card_insert_of_notMem hvB] using
                card_edgeFinset_le_card_choose_two (G := G.induce (↑(insert v B) : Set W))
            have hconv := choose_two_convex_wedge hn (x := A.card + 1) (y := B.card + 1)
              (by omega) (by omega) (by omega)
            omega

end DisintegrationAndMainBounds

end Erdos1012Proofs

end
end

/-! ### Upstream module `Erdos1012Proofs/BondyPancyclic.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Bondy's Weak Pancyclicity Theorem and Woodall's Pancyclic-Range Theorem (`BondyPancyclic.lean`)

Proves:
1. `pancyclic_of_consecutive_degree_sum` & `hamiltonian_pancyclic` (Bondy 1971, *Pancyclic graphs I*):
   every `c`-vertex Hamiltonian graph (`c ≥ 3`) with `c^2 < 4 * e(H)` contains a cycle of length `l`
   for every `3 ≤ l ≤ c`, established via a clean `(c - 4)`-element chord bijection.
2. `outside_cycle_edges_le`: for any maximum-length cycle `C` of length `c ≥ 3` in an `n`-vertex
   graph `G`, `2 * e(G) ≤ 2 * e(G[C]) + c * (n - c)`.
3. `woodall_pancyclic_main`, `erdos_1012_main`, `erdos_1012_ore`, and `erdos_1012_bondy`, completing
   every target theorem of `Challenge.lean`.
-/

section

open _root_.Finset _root_.SimpleGraph

namespace Erdos1012Proofs

section HamiltonianPancyclicity

variable {W : Type} [Fintype W] [DecidableEq W]

/--
**Bondy's Consecutive-Vertex Lemma (1971):**
If `H` on `c` vertices (`c ≥ 3`) has a Hamiltonian cycle `cyc` (`cyc.length = c`) whose first two
vertices satisfy `c + 1 ≤ H.degree cyc[0] + H.degree cyc[1]`, then `H` contains a cycle of every
length `l ∈ [3, c]`.
-/
theorem pancyclic_of_consecutive_degree_sum {H : SimpleGraph W} [DecidableRel H.Adj]
    {c : ℕ} (hcW : Fintype.card W = c)
    {cyc : List W} (hcyc : SimpleCycle H cyc) (hclen : cyc.length = c)
    (hdeg_sum : c + 1 ≤ H.degree (cyc[0]'(by have := hcyc.three_le; omega)) +
                        H.degree (cyc[1]'(by have := hcyc.three_le; omega)))
    {l : ℕ} (hl3 : 3 ≤ l) (hlc : l ≤ c) :
    l ∈ cycleLengths H := by
  have hc3 : 3 ≤ c := hclen ▸ hcyc.three_le
  by_cases hleq : l = c
  · subst hleq; rw [← hclen]; exact hcyc.mem_cycleLengths
  have hl_lt : l ≤ c - 1 := by omega
  have hc4 : 4 ≤ c := by omega
  let v₀ := cyc[0]'(by omega)
  let v₁ := cyc[1]'(by omega)
  -- Bijection `g : Fin c → W` given by `i ↦ cyc[i]`.
  let g : Fin c → W := fun i => cyc[i.val]'(hclen ▸ i.isLt)
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hcyc.nodup (i := i.val) (j := j.val)
      (hi := hclen ▸ i.isLt) (hj := hclen ▸ j.isLt)).1 hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hcW]⟩
  have hg_surj : Function.Surjective g := hg_bij.2
  -- Express `H.degree v₀` and `H.degree v₁` via index sets `A ⊆ [2, c - 2]` and `B ⊆ [3, c - 1]`.
  let A : Finset ℕ := (Finset.Icc 2 (c - 2)).filter
    (fun k => if hk : k < cyc.length then H.Adj v₀ (cyc[k]'hk) else False)
  let B : Finset ℕ := (Finset.Icc 3 (c - 1)).filter
    (fun b => if hb : b < cyc.length then H.Adj v₁ (cyc[b]'hb) else False)
  have hA_mem : ∀ k, k ∈ A ↔ 2 ≤ k ∧ k ≤ c - 2 ∧ ∃ hk : k < cyc.length, H.Adj v₀ (cyc[k]'hk) := by
    intro k
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hk : k < cyc.length := by omega
      exact ⟨h1, h2, hk, by simpa [hk] using hif⟩
    · rintro ⟨h1, h2, hk, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hk, hadj]⟩
  have hB_mem : ∀ b, b ∈ B ↔ 3 ≤ b ∧ b ≤ c - 1 ∧ ∃ hb : b < cyc.length, H.Adj v₁ (cyc[b]'hb) := by
    intro b
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hif⟩
      have hb : b < cyc.length := by omega
      exact ⟨h1, h2, hb, by simpa [hb] using hif⟩
    · rintro ⟨h1, h2, hb, hadj⟩
      exact ⟨⟨h1, h2⟩, by simp [hb, hadj]⟩
  have hadj_01 : H.Adj v₀ v₁ := hcyc.chain.getElem_adj 0 (by omega)
  have hadj_12 : H.Adj v₁ (cyc[2]'(by omega)) := hcyc.chain.getElem_adj 1 (by omega)
  have hadj_last0 : H.Adj (cyc[c - 1]'(by omega)) v₀ := by
    have hcl := hcyc.close hcyc.nonempty
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hcl
    have hsub : cyc[cyc.length - 1]'(by omega) = cyc[c - 1]'(by omega) := by congr 1; omega
    rwa [← hsub]
  have hdeg_v₀ : H.degree v₀ = 2 + A.card := by
    rw [← card_neighborFinset_eq_degree]
    let All₀ : Finset ℕ := insert 1 (insert (c - 1) A)
    have h1_not : 1 ∉ insert (c - 1) A := by
      simp only [Finset.mem_insert]
      rintro (h1 | h2)
      · omega
      · have := ((hA_mem 1).1 h2).1; omega
    have hc1_not : c - 1 ∉ A := fun h => by have := ((hA_mem _).1 h).2.1; omega
    have hAll₀_card : All₀.card = 2 + A.card := by
      dsimp [All₀]
      rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem hc1_not]
      omega
    let fC : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    have hinj₀ : Set.InjOn fC (All₀ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hlt₁ : k₁ < cyc.length := by
        simp only [All₀, Finset.mem_coe, Finset.mem_insert] at hk₁
        rcases hk₁ with rfl | rfl | hA
        · omega
        · omega
        · have := ((hA_mem k₁).1 hA).2.1; omega
      have hlt₂ : k₂ < cyc.length := by
        simp only [All₀, Finset.mem_coe, Finset.mem_insert] at hk₂
        rcases hk₂ with rfl | rfl | hA
        · omega
        · omega
        · have := ((hA_mem k₂).1 hA).2.1; omega
      simp only [fC, hlt₁, hlt₂, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hcyc.nodup (i := k₁) (j := k₂) (hi := hlt₁) (hj := hlt₂)).1 heq
    have himg₀ : All₀.image fC = H.neighborFinset v₀ := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simp only [All₀, Finset.mem_insert] at hk
        rcases hk with rfl | rfl | hkA
        · have h1 : 1 < cyc.length := by omega
          simpa [fC, h1] using hadj_01
        · have hc1 : c - 1 < cyc.length := by omega
          simpa [fC, hc1] using hadj_last0.symm
        · rcases (hA_mem k).1 hkA with ⟨_, _, hkl, hadj⟩
          simpa [fC, hkl] using hadj
      · intro hadj
        obtain ⟨⟨k, hk_c⟩, rfl⟩ := hg_surj w
        have hk_len : k < cyc.length := by omega
        have hk_ne0 : k ≠ 0 := fun h => by subst k; exact hadj.ne rfl
        refine ⟨k, ?_, by simp [fC, hk_len, g]⟩
        simp only [All₀, Finset.mem_insert]
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hkc1 : k = c - 1
          · exact Or.inr (Or.inl hkc1)
          · exact Or.inr (Or.inr ((hA_mem k).2 ⟨by omega, by omega, hk_len, hadj⟩))
    rw [← himg₀, Finset.card_image_of_injOn hinj₀, hAll₀_card]
  have hdeg_v₁ : H.degree v₁ = 2 + B.card := by
    rw [← card_neighborFinset_eq_degree]
    let All₁ : Finset ℕ := insert 0 (insert 2 B)
    have h0_not : 0 ∉ insert 2 B := by
      simp only [Finset.mem_insert]
      rintro (h1 | h2)
      · omega
      · have := ((hB_mem 0).1 h2).1; omega
    have h2_not : 2 ∉ B := fun h => by have := ((hB_mem 2).1 h).1; omega
    have hAll₁_card : All₁.card = 2 + B.card := by
      dsimp [All₁]
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h2_not]
      omega
    let fC : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    have hinj₁ : Set.InjOn fC (All₁ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hlt₁ : k₁ < cyc.length := by
        simp only [All₁, Finset.mem_coe, Finset.mem_insert] at hk₁
        rcases hk₁ with rfl | rfl | hB
        · omega
        · omega
        · have := ((hB_mem k₁).1 hB).2.1; omega
      have hlt₂ : k₂ < cyc.length := by
        simp only [All₁, Finset.mem_coe, Finset.mem_insert] at hk₂
        rcases hk₂ with rfl | rfl | hB
        · omega
        · omega
        · have := ((hB_mem k₂).1 hB).2.1; omega
      simp only [fC, hlt₁, hlt₂, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hcyc.nodup (i := k₁) (j := k₂) (hi := hlt₁) (hj := hlt₂)).1 heq
    have himg₁ : All₁.image fC = H.neighborFinset v₁ := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simp only [All₁, Finset.mem_insert] at hk
        rcases hk with rfl | rfl | hkB
        · have h0 : 0 < cyc.length := by omega
          simpa [fC, h0] using hadj_01.symm
        · have h2 : 2 < cyc.length := by omega
          simpa [fC, h2] using hadj_12
        · rcases (hB_mem k).1 hkB with ⟨_, _, hkl, hadj⟩
          simpa [fC, hkl] using hadj
      · intro hadj
        obtain ⟨⟨k, hk_c⟩, rfl⟩ := hg_surj w
        have hk_len : k < cyc.length := by omega
        have hk_ne1 : k ≠ 1 := fun h => by subst k; exact hadj.ne rfl
        refine ⟨k, ?_, by simp [fC, hk_len, g]⟩
        simp only [All₁, Finset.mem_insert]
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hk2 : k = 2
          · exact Or.inr (Or.inl hk2)
          · exact Or.inr (Or.inr ((hB_mem k).2 ⟨by omega, by omega, hk_len, hadj⟩))
    rw [← himg₁, Finset.card_image_of_injOn hinj₁, hAll₁_card]

  -- Suppose by contradiction `l ∉ cycleLengths H`!
  by_contra hmiss
  have hcyc_path : SimplePath H cyc := ⟨hcyc.nonempty, hcyc.nodup, hcyc.chain⟩
  -- Helper to verify a list of distinct indices `idxs : List ℕ` (`∀ k ∈ idxs, k < c`) forms an `l`-cycle!
  have mk_index_cycle : ∀ (idxs : List ℕ),
      idxs.length = l → idxs.Nodup → (hibound : ∀ k ∈ idxs, k < c) →
      (∀ i : ℕ, (hi : i < idxs.length) →
        let k₁ := idxs[i]'hi
        let k₂ := idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))
        H.Adj (cyc[k₁]'(by have := hibound _ (List.getElem_mem hi); omega))
              (cyc[k₂]'(by have := hibound _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega))); omega))) →
      False := by
    intro idxs hilen hinodup hibound hiadj
    let fIdx : ℕ → W := fun k => if hk : k < cyc.length then cyc[k]'hk else v₀
    let cl := idxs.map fIdx
    have hcl_len : cl.length = l := by simp [cl, hilen]
    have hcl_nodup : cl.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      dsimp only at heq
      have hi' : i < idxs.length := by simpa [cl] using hi
      have hj' : j < idxs.length := by simpa [cl] using hj
      have hk1 : idxs[i]'hi' < cyc.length := by have := hibound _ (List.getElem_mem hi'); omega
      have hk2 : idxs[j]'hj' < cyc.length := by have := hibound _ (List.getElem_mem hj'); omega
      have hget : cyc[idxs[i]'hi']'hk1 = cyc[idxs[j]'hj']'hk2 := by
        simpa [cl, fIdx, hk1, hk2] using heq
      have hk_eq := (List.Nodup.getElem_inj_iff hcyc.nodup (hi := hk1) (hj := hk2)).1 hget
      exact Fin.ext ((List.Nodup.getElem_inj_iff hinodup (hi := hi') (hj := hj')).1 hk_eq)
    have hcl_cyc : SimpleCycle H cl := by
      refine ⟨by omega, hcl_nodup, adjChain_of_getElem cl fun i hi => ?_, fun hne => ?_⟩
      · have hi' : i + 1 < idxs.length := by simpa [cl] using hi
        have hk1 : idxs[i]'(Nat.lt_of_succ_lt hi') < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.lt_of_succ_lt hi')); omega
        have hk2 : idxs[i + 1]'hi' < cyc.length := by
          have := hibound _ (List.getElem_mem hi'); omega
        have hk2_mod : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega))); omega
        have hmod : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt hi'
        have hadj := hiadj i (Nat.lt_of_succ_lt hi')
        dsimp only at hadj
        have h2_eq : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'hk2_mod =
            cyc[idxs[i + 1]'hi']'hk2 := by
          congr 1; simp [hmod]
        rw [h2_eq] at hadj
        simpa [cl, fIdx, hk1, hk2] using hadj
      · rw [List.getLast_eq_getElem, List.head_eq_getElem]
        have hlast_i : idxs.length - 1 < idxs.length := by omega
        have h0_i : 0 < idxs.length := by omega
        have hk1 : idxs[idxs.length - 1]'hlast_i < cyc.length := by
          have := hibound _ (List.getElem_mem hlast_i); omega
        have hk2 : idxs[0]'h0_i < cyc.length := by
          have := hibound _ (List.getElem_mem h0_i); omega
        have hk2_mod : idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) < cyc.length := by
          have := hibound _ (List.getElem_mem (Nat.mod_lt (idxs.length - 1 + 1) (by omega))); omega
        have hmod : (idxs.length - 1 + 1) % idxs.length = 0 := by
          have : idxs.length - 1 + 1 = idxs.length := by omega
          simp [this]
        have hadj := hiadj (idxs.length - 1) hlast_i
        dsimp only at hadj
        have h2_eq : cyc[idxs[(idxs.length - 1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'hk2_mod =
            cyc[idxs[0]'h0_i]'hk2 := by
          congr 1; simp [hmod]
        rw [h2_eq] at hadj
        have hcl_last : cl[cl.length - 1]'(by omega) = cyc[idxs[idxs.length - 1]'hlast_i]'hk1 := by
          simp [cl, fIdx, hk1]
        have hcl_0 : cl[0]'(by omega) = cyc[idxs[0]'h0_i]'hk2 := by
          simp [cl, fIdx, hk2]
        rw [hcl_last, hcl_0]
        exact hadj
    exact hmiss (hcl_len ▸ hcl_cyc.mem_cycleLengths)

  -- Helper for cycle edges on `cyc`: `|x - y| = 1` or `{x, y} = {0, c - 1}` gives `H.Adj cyc[x] cyc[y]`!
  have cyc_adj_of_consec : ∀ (x y : ℕ) (hx : x < cyc.length) (hy : y < cyc.length),
      (y = x + 1 ∨ x = y + 1 ∨ (x = 0 ∧ y = c - 1) ∨ (x = c - 1 ∧ y = 0)) →
      H.Adj (cyc[x]'hx) (cyc[y]'hy) := by
    intro x y hx hy hcond
    rcases hcond with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcyc.chain.getElem_adj x hy
    · exact (hcyc.chain.getElem_adj y hx).symm
    · exact hadj_last0.symm
    · exact hadj_last0

  -- 1. Single chord `l - 1 ∉ A`: `0 — 1 — ... — (l - 1) — 0`!
  have hl1_not_A : l - 1 ∉ A := by
    intro hmem
    rcases (hA_mem _).1 hmem with ⟨_, _, hkl, hadj⟩
    let idxs := List.range l
    apply mk_index_cycle idxs (List.length_range) (List.nodup_range)
      (fun k hk => by rw [List.mem_range] at hk; omega)
    intro i hi
    dsimp only
    by_cases hilt : i + 1 < l
    · have h1 : idxs[i]'hi = i := by simp [idxs]
      have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = i + 1 := by
        simp [idxs, Nat.mod_eq_of_lt hilt]
      apply cyc_adj_of_consec
      left
      rw [h1, h2]
    · have hi_eq : i = l - 1 := by simp [idxs] at hi; omega
      have h1 : idxs[i]'hi = l - 1 := by simp [idxs, hi_eq]
      have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
        have : i + 1 = l := by omega
        simp [idxs, this]
      have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[l - 1]'hkl := by congr 1
      have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₀ := by
        dsimp [v₀]; congr 1
      rw [heq1, heq2]
      exact hadj.symm

  -- 2. Single chord `c - l + 2 ∉ B`: `1 — 0 — (c - 1) — ... — (c - l + 2) — 1`!
  have hcl2_not_B : c - l + 2 ∉ B := by
    intro hmem
    rcases (hB_mem _).1 hmem with ⟨_, _, hbl, hadj⟩
    let tail_rev := ((List.range c).drop (c - l + 2)).reverse
    let idxs := [1, 0] ++ tail_rev
    have htr_len : tail_rev.length = l - 2 := by simp [tail_rev]; omega
    have hilen : idxs.length = l := by simp [idxs, htr_len]; omega
    have hinodup : idxs.Nodup := by
      have h10 : ([1, 0] : List ℕ).Nodup := by decide
      have htr_nd : tail_rev.Nodup :=
        List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _))
      refine List.nodup_append'.2 ⟨h10, htr_nd, ?_⟩
      rw [List.disjoint_left]
      intro x hx10 hxt
      simp only [tail_rev, List.mem_reverse] at hxt
      rcases List.mem_iff_getElem.1 hxt with ⟨r, hr, rfl⟩
      have hval : ((List.range c).drop (c - l + 2))[r]'hr = c - l + 2 + r := by simp
      rw [hval] at hx10
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx10
      omega
    have hibound : ∀ k ∈ idxs, k < c := by
      intro k hk
      simp only [idxs, tail_rev, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse] at hk
      rcases hk with (rfl | rfl) | hkt
      · omega
      · omega
      · exact List.mem_range.1 (List.mem_of_mem_drop hkt)
    apply mk_index_cycle idxs hilen hinodup hibound
    intro i hi
    dsimp only
    have hget_tr : ∀ r : ℕ, (hr : r < l - 2) → idxs[2 + r]'(by omega) = c - 1 - r := by
      intro r hr
      have h1 : idxs[2 + r]'(by omega) = tail_rev[r]'(by omega) := by
        have := List.getElem_append_right (as := [1, 0]) (bs := tail_rev) (i := 2 + r)
          (h₁ := by simp) (h₂ := by simp [htr_len]; omega)
        simpa [idxs] using this
      rw [h1]
      simp only [tail_rev, List.getElem_reverse, List.length_drop, List.length_range,
        List.getElem_drop, List.getElem_range]
      omega
    by_cases hi0 : i = 0
    · subst i
      have hm : (0 + 1) % idxs.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h0 : idxs[0]'hi = 1 := rfl
      have h1 : idxs[(0 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
        have : idxs[(0 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[1]'(by omega) := by
          congr 1
        rw [this]; rfl
      apply cyc_adj_of_consec; right; left
      rw [h0, h1]
    · by_cases hi1 : i = 1
      · subst i
        have hm : (1 + 1) % idxs.length = 2 := Nat.mod_eq_of_lt (by omega)
        apply cyc_adj_of_consec; right; right; left
        have h0 : idxs[1]'hi = 0 := rfl
        have h2 : idxs[2]'(by omega) = c - 1 := by simpa using hget_tr 0 (by omega)
        have h2' : idxs[(1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = c - 1 := by
          have : idxs[(1 + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[2]'(by omega) := by
            congr 1
          rw [this, h2]
        exact ⟨h0, h2'⟩
      · by_cases hilast : i = l - 1
        · have hm : (i + 1) % idxs.length = 0 := by
            rw [hilen]; have : i + 1 = l := by omega
            simp [this]
          have h1 : idxs[i]'hi = c - l + 2 := by
            have htr_l := hget_tr (l - 3) (by omega)
            have heq : idxs[i]'hi = idxs[2 + (l - 3)]'(by omega) := by congr 1; omega
            rw [heq, htr_l]; omega
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
            have heq : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
              congr 1
            rw [heq]; rfl
          have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[c - l + 2]'hbl := by congr 1
          have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
            dsimp [v₁]; congr 1
          rw [heq1, heq2]
          exact hadj.symm
        · -- Internal step `2 ≤ i < l - 1`: `c - 1 - (i - 2)` down to `c - 1 - (i - 1)`!
          have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          apply cyc_adj_of_consec; right; left
          have htr1 := hget_tr (i - 2) (by omega)
          have htr2 := hget_tr (i - 1) (by omega)
          have h1 : idxs[i]'hi = c - 1 - (i - 2) := by
            have : idxs[i]'hi = idxs[2 + (i - 2)]'(by omega) := by congr 1; omega
            rw [this, htr1]
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = c - 1 - (i - 1) := by
            have : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[2 + (i - 1)]'(by omega) := by
              congr 1; omega
            rw [this, htr2]
          rw [h1, h2]
          omega

  -- 3. Define Bondy's bijection `f : Dom → Cod` of size `c - 4`!
  let Dom : Finset ℕ := (Finset.Icc 2 (c - 2)).erase (l - 1)
  let Cod : Finset ℕ := (Finset.Icc 3 (c - 1)).erase (c - l + 2)
  let f : ℕ → ℕ := fun k => if k < l - 1 then k + c + 1 - l else k - l + 3
  have hA_Dom : A ⊆ Dom := fun k hk =>
    Finset.mem_erase.2 ⟨fun h => hl1_not_A (h ▸ hk),
      Finset.mem_Icc.2 ⟨((hA_mem k).1 hk).1, ((hA_mem k).1 hk).2.1⟩⟩
  have hB_Cod : B ⊆ Cod := fun b hb =>
    Finset.mem_erase.2 ⟨fun h => hcl2_not_B (h ▸ hb),
      Finset.mem_Icc.2 ⟨((hB_mem b).1 hb).1, ((hB_mem b).1 hb).2.1⟩⟩
  have hf_maps : ∀ k ∈ Dom, f k ∈ Cod := by
    intro k hk
    have hne : k ≠ l - 1 := (Finset.mem_erase.1 hk).1
    have hI : 2 ≤ k ∧ k ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk).2
    rw [Finset.mem_erase, Finset.mem_Icc]
    dsimp [f]
    split_ifs with hlt
    · refine ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩
  have hf_inj : Set.InjOn f (Dom : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hne₁ : k₁ ≠ l - 1 := (Finset.mem_erase.1 hk₁).1
    have hI₁ : 2 ≤ k₁ ∧ k₁ ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk₁).2
    have hne₂ : k₂ ≠ l - 1 := (Finset.mem_erase.1 hk₂).1
    have hI₂ : 2 ≤ k₂ ∧ k₂ ≤ c - 2 := Finset.mem_Icc.1 (Finset.mem_erase.1 hk₂).2
    dsimp [f] at heq
    split_ifs at heq with h1 h2 h2 <;> omega
  have hCod_card : Cod.card = c - 4 := by
    have hmem : c - l + 2 ∈ Finset.Icc 3 (c - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
    omega
  -- Verify `Disjoint (A.image f) B`:
  have hdisj_fAB : Disjoint (A.image f) B := by
    rw [Finset.disjoint_left]
    intro b hbf hbB
    rcases Finset.mem_image.1 hbf with ⟨k, hkA, rfl⟩
    have hkDom := hA_Dom hkA
    have hk_ne : k ≠ l - 1 := (Finset.mem_erase.1 hkDom).1
    rcases (hA_mem k).1 hkA with ⟨hk2, hkc2, hkl, hadj_0k⟩
    rcases (hB_mem (f k)).1 hbB with ⟨hf3, hfc1, hfl, hadj_1f⟩
    dsimp [f] at hadj_1f hfl hf3 hfc1
    by_cases hk_lt : k < l - 1
    · -- Case C3 (`2 ≤ k ≤ l - 2`, `b = k + c + 1 - l`):
      -- Cycle `[0] ++ ((range c).drop b).reverse ++ ((range (k + 1)).drop 1)` (`0 — (c-1) — ... — b — 1 — 2 — ... — k — 0`)!
      let b := k + c + 1 - l
      have hb_eq : (if k < l - 1 then k + c + 1 - l else k - l + 3) = b := by simp [hk_lt, b]
      have hb_lt_len : b < cyc.length := by rw [← hb_eq]; exact hfl
      have hadj_1b : H.Adj v₁ (cyc[b]'hb_lt_len) := by simpa [hb_eq] using hadj_1f
      let p_hi := ((List.range c).drop b).reverse
      let p_lo := (List.range (k + 1)).drop 1
      let idxs := ([0] ++ p_hi) ++ p_lo
      have hphi_len : p_hi.length = c - b := by simp [p_hi]
      have hplo_len : p_lo.length = k := by simp [p_lo]
      have hilen : idxs.length = l := by simp [idxs, hphi_len, hplo_len]; omega
      have hinodup : idxs.Nodup := by
        have hnd1 : ([0] ++ p_hi).Nodup := by
          refine List.nodup_append'.2 ⟨List.nodup_singleton 0,
            List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _)), ?_⟩
          rw [List.disjoint_left]
          intro x hx0 hxp
          simp only [List.mem_singleton] at hx0; subst x
          simp only [p_hi, List.mem_reverse] at hxp
          rcases List.mem_iff_getElem.1 hxp with ⟨r, hr, hget⟩
          simp at hget; omega
        refine List.nodup_append'.2 ⟨hnd1, (List.nodup_range).sublist (List.drop_sublist _ _), ?_⟩
        rw [List.disjoint_left]
        intro x hx1 hx2
        rcases List.mem_iff_getElem.1 hx2 with ⟨s, hs, rfl⟩
        have hs_lt : s < k := by simpa [p_lo] using hs
        have hval2 : p_lo[s]'hs = 1 + s := by simp [p_lo]
        rw [hval2, List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with h0 | hphi
        · omega
        · simp only [p_hi, List.mem_reverse] at hphi
          rcases List.mem_iff_getElem.1 hphi with ⟨r, hr, hget⟩
          simp at hget; omega
      have hibound : ∀ x ∈ idxs, x < c := by
        intro x hx
        simp only [idxs, p_hi, p_lo, List.mem_append, List.mem_singleton, List.mem_reverse] at hx
        rcases hx with (rfl | hx1) | hx2
        · omega
        · exact List.mem_range.1 (List.mem_of_mem_drop hx1)
        · have := List.mem_range.1 (List.mem_of_mem_drop hx2); omega
      apply mk_index_cycle idxs hilen hinodup hibound
      intro i hi
      dsimp only
      have hget_idx : ∀ r : ℕ, (hr : r < l) →
          idxs[r]'(by omega) =
            if r = 0 then 0
            else if r ≤ c - b then c - r
            else r - (c - b) := by
        intro r hr
        by_cases hr0 : r = 0
        · subst r; simp [idxs]
        · by_cases hr1 : r ≤ c - b
          · have h1 : idxs[r]'(by omega) = ([0] ++ p_hi)[r]'(by simp [hphi_len]; omega) :=
              List.getElem_append_left (by simp [hphi_len]; omega)
            have h2 : ([0] ++ p_hi)[r]'(by simp [hphi_len]; omega) = p_hi[r - 1]'(by omega) :=
              List.getElem_append_right (by simp; omega)
            rw [h1, h2]
            simp only [hr0, hr1, ↓reduceIte, p_hi, List.getElem_reverse, List.length_drop,
              List.length_range, List.getElem_drop, List.getElem_range]
            omega
          · have h1 : idxs[r]'(by omega) = p_lo[r - (c - b + 1)]'(by simp [hplo_len]; dsimp [b]; omega) := by
              have := List.getElem_append_right (as := [0] ++ p_hi) (bs := p_lo) (i := r)
                (h₁ := by simp [hphi_len]; omega)
                (h₂ := by simp [hphi_len, hplo_len]; dsimp [b] at *; omega)
              simpa [idxs, hphi_len] using this
            rw [h1]
            simp only [hr0, hr1, ↓reduceIte, p_lo, List.getElem_drop, List.getElem_range]
            omega
      by_cases hi_last : i = l - 1
      · have hm : (i + 1) % idxs.length = 0 := by
          rw [hilen]; have : i + 1 = l := by omega
          simp [this]
        have h1 : idxs[i]'hi = k := by
          rw [hget_idx i (by omega)]; dsimp only [b]; split_ifs <;> omega
        have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
          have heq0 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
            congr 1
          rw [heq0, hget_idx 0 (by omega)]; simp
        have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[k]'hkl := by congr 1
        have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₀ := by
          dsimp [v₀]; congr 1
        rw [heq1, heq2]
        exact hadj_0k.symm
      · have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have h_i := hget_idx i (by omega)
        have h_i1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
            if i + 1 = 0 then 0 else if i + 1 ≤ c - b then c - (i + 1) else i + 1 - (c - b) := by
          have heq1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
              idxs[i + 1]'(by omega) := by congr 1
          rw [heq1, hget_idx (i + 1) (by omega)]
        by_cases hi0 : i = 0
        · apply cyc_adj_of_consec; right; right; left
          refine ⟨by rw [h_i]; simp [hi0], ?_⟩
          have h1cb : 1 ≤ c - b := by dsimp [b]; omega
          rw [h_i1]
          simp [hi0, h1cb]
        · by_cases hi_cb : i = c - b
          · -- Transition `b` to `1`!
            have h1 : idxs[i]'hi = b := by
              have hcb_ne0 : c - b ≠ 0 := by omega
              rw [h_i]; simp only [hi_cb, hcb_ne0, le_rfl, ↓reduceIte]; dsimp [b]; omega
            have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
              have hnot_le : ¬ (c - b + 1 ≤ c - b) := by omega
              rw [h_i1]; simp [hi_cb, hnot_le]
            have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[b]'hb_lt_len := by congr 1
            have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
              dsimp [v₁]; congr 1
            rw [heq1, heq2]
            exact hadj_1b.symm
          · by_cases hi_lt_cb : i < c - b
            · apply cyc_adj_of_consec; right; left
              have hle1 : i ≤ c - b := Nat.le_of_lt hi_lt_cb
              have hle2 : i + 1 ≤ c - b := hi_lt_cb
              have hic : i + 1 ≤ c := by dsimp [b] at hi_lt_cb; omega
              rw [h_i, h_i1]
              simp only [hi0, hle1, hle2, Nat.succ_ne_zero, ↓reduceIte]
              omega
            · apply cyc_adj_of_consec; left
              have hnle1 : ¬ (i ≤ c - b) := by omega
              have hnle2 : ¬ (i + 1 ≤ c - b) := by omega
              have hgt1 : c - b ≤ i := by omega
              rw [h_i, h_i1]
              simp only [hi0, hnle1, hnle2, Nat.succ_ne_zero, ↓reduceIte]
              omega
    · -- Case C2 (`l ≤ k ≤ c - 2`, `b = k - l + 3`):
      -- Cycle `[0] ++ (((range (k + 1)).drop b).reverse) ++ [1]` (`0 — k — (k-1) — ... — b — 1 — 0`)!
      have hlk : l ≤ k := by omega
      let b := k - l + 3
      have hb_eq : (if k < l - 1 then k + c + 1 - l else k - l + 3) = b := by simp [hk_lt, b]
      have hb_lt_len : b < cyc.length := by rw [← hb_eq]; exact hfl
      have hadj_1b : H.Adj v₁ (cyc[b]'hb_lt_len) := by simpa [hb_eq] using hadj_1f
      let mid := ((List.range (k + 1)).drop b).reverse
      let idxs := ([0] ++ mid) ++ [1]
      have hmid_len : mid.length = l - 2 := by simp [mid, b]; omega
      have hilen : idxs.length = l := by simp [idxs, hmid_len]; omega
      have hinodup : idxs.Nodup := by
        have hnd1 : ([0] ++ mid).Nodup := by
          refine List.nodup_append'.2 ⟨List.nodup_singleton 0,
            List.nodup_reverse.2 ((List.nodup_range).sublist (List.drop_sublist _ _)), ?_⟩
          rw [List.disjoint_left]
          intro x hx0 hxm
          simp only [List.mem_singleton] at hx0; subst x
          simp only [mid, List.mem_reverse] at hxm
          rcases List.mem_iff_getElem.1 hxm with ⟨r, hr, hget⟩
          simp [b] at hget
        refine List.nodup_append'.2 ⟨hnd1, List.nodup_singleton 1, ?_⟩
        rw [List.disjoint_left]
        intro x hx1 hx2
        simp only [List.mem_singleton] at hx2; subst x
        rw [List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with h0 | hxm
        · omega
        · simp only [mid, List.mem_reverse] at hxm
          rcases List.mem_iff_getElem.1 hxm with ⟨r, hr, hget⟩
          simp [b] at hget; omega
      have hibound : ∀ x ∈ idxs, x < c := by
        intro x hx
        simp only [idxs, mid, List.mem_append, List.mem_singleton, List.mem_reverse] at hx
        rcases hx with (rfl | hxm) | rfl
        · omega
        · have := List.mem_range.1 (List.mem_of_mem_drop hxm); omega
        · omega
      apply mk_index_cycle idxs hilen hinodup hibound
      intro i hi
      dsimp only
      have hget_idx : ∀ r : ℕ, (hr : r < l) →
          idxs[r]'(by omega) =
            if r = 0 then 0 else if r = l - 1 then 1 else k + 1 - r := by
        intro r hr
        by_cases hr0 : r = 0
        · subst r; simp [idxs]
        · by_cases hrl : r = l - 1
          · subst r
            have h1 : idxs[l - 1]'(by omega) = ([1] : List ℕ)[0]'(by simp) := by
              have := List.getElem_append_right (as := [0] ++ mid) (bs := [1]) (i := l - 1)
                (h₁ := by simp [hmid_len]; omega)
                (h₂ := by simp [hmid_len]; omega)
              have hsub : l - 1 - ([0] ++ mid).length = 0 := by simp [hmid_len]; omega
              simpa [idxs, hsub] using this
            rw [h1]
            simp [hr0]
          · have h1 : idxs[r]'(by omega) = ([0] ++ mid)[r]'(by simp [hmid_len]; omega) :=
              List.getElem_append_left (by simp [hmid_len]; omega)
            have h2 : ([0] ++ mid)[r]'(by simp [hmid_len]; omega) = mid[r - 1]'(by omega) :=
              List.getElem_append_right (by simp; omega)
            rw [h1, h2]
            simp only [hr0, hrl, ↓reduceIte, mid, List.getElem_reverse, List.length_drop,
              List.length_range, List.getElem_drop, List.getElem_range]
            dsimp only [b]; omega
      by_cases hi_last : i = l - 1
      · have hm : (i + 1) % idxs.length = 0 := by
          rw [hilen]; have : i + 1 = l := by omega
          simp [this]
        apply cyc_adj_of_consec; right; left
        have h1 : idxs[i]'hi = 1 := by rw [hget_idx i (by omega)]; split_ifs <;> omega
        have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 0 := by
          have heq0 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = idxs[0]'(by omega) := by
            congr 1
          rw [heq0, hget_idx 0 (by omega)]; simp
        rw [h1, h2]
      · have hm : (i + 1) % idxs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have h_i := hget_idx i (by omega)
        have h_i1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
            if i + 1 = 0 then 0 else if i + 1 = l - 1 then 1 else k + 1 - (i + 1) := by
          have heq1 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) =
              idxs[i + 1]'(by omega) := by congr 1
          rw [heq1, hget_idx (i + 1) (by omega)]
        by_cases hi0 : i = 0
        · -- `0` to `k`!
          have h1 : idxs[i]'hi = 0 := by rw [h_i]; simp [hi0]
          have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = k := by
            have h1_ne : 1 ≠ l - 1 := by omega
            rw [h_i1]; simp [hi0, h1_ne]
          have heq1 : cyc[idxs[i]'hi]'(by omega) = v₀ := by dsimp [v₀]; congr 1
          have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = cyc[k]'hkl := by congr 1
          rw [heq1, heq2]
          exact hadj_0k
        · by_cases hi_l2 : i = l - 2
          · -- `b` to `1`!
            have h1 : idxs[i]'hi = b := by
              rw [h_i]; simp only [hi0, hi_last, ↓reduceIte]; dsimp [b]; omega
            have h2 : idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega)) = 1 := by
              have h_eq : i + 1 = l - 1 := by omega
              have hl1_ne0 : l - 1 ≠ 0 := by omega
              rw [h_i1]; simp [h_eq, hl1_ne0]
            have heq1 : cyc[idxs[i]'hi]'(by omega) = cyc[b]'hb_lt_len := by congr 1
            have heq2 : cyc[idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))]'(by omega) = v₁ := by
              dsimp [v₁]; congr 1
            rw [heq1, heq2]
            exact hadj_1b.symm
          · apply cyc_adj_of_consec; right; left
            have h_i1_ne : i + 1 ≠ l - 1 := by omega
            have hi_le_k : i + 1 ≤ k + 1 := by omega
            rw [h_i, h_i1]
            simp only [hi0, hi_last, h_i1_ne, Nat.succ_ne_zero, ↓reduceIte]
            omega

  -- Now `A.image f` and `B` are disjoint subsets of `Cod` (`Cod.card = c - 4`), and `f` is injective on `A ⊆ Dom`!
  have hfA_card : (A.image f).card = A.card :=
    Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.2 hA_Dom))
  have hunion_sub : A.image f ∪ B ⊆ Cod :=
    Finset.union_subset (fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      exact hf_maps k (hA_Dom hk)) hB_Cod
  have hsum_le : A.card + B.card ≤ c - 4 := by
    rw [← hfA_card, ← Finset.card_union_of_disjoint hdisj_fAB, ← hCod_card]
    exact Finset.card_le_card hunion_sub
  change c + 1 ≤ H.degree v₀ + H.degree v₁ at hdeg_sum
  rw [hdeg_v₀, hdeg_v₁] at hdeg_sum
  omega

/--
**Bondy's Hamiltonian Pancyclicity Theorem (1971):**
Every `c`-vertex simple graph (`c ≥ 3`) with a Hamiltonian cycle (`c ∈ cycleLengths H`) and
`c * c < 4 * H.edgeFinset.card` contains cycles of all lengths `l ∈ [3, c]`.
-/
theorem hamiltonian_pancyclic {H : SimpleGraph W} [DecidableRel H.Adj]
    {c : ℕ} (hcW : Fintype.card W = c) (hc_mem : c ∈ cycleLengths H)
    (hedges : c * c < 4 * H.edgeFinset.card)
    {l : ℕ} (hl3 : 3 ≤ l) (hlc : l ≤ c) :
    l ∈ cycleLengths H := by
  rcases (mem_cycleLengths_iff_exists_simpleCycle H c).1 hc_mem with ⟨cyc, hcyc, hclen⟩
  have hc3 : 3 ≤ c := hclen ▸ hcyc.three_le
  let g : Fin c → W := fun i => cyc[i.val]'(hclen ▸ i.isLt)
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hcyc.nodup (i := i.val) (j := j.val)
      (hi := hclen ▸ i.isLt) (hj := hclen ▸ j.isLt)).1 hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hcW]⟩
  let eqv : Fin c ≃ W := Equiv.ofBijective g hg_bij
  have hsum1 : ∑ i : Fin c, H.degree (g i) = 2 * H.edgeFinset.card := by
    have := Fintype.sum_equiv eqv (fun i => H.degree (g i)) (fun w => H.degree w) (fun _ => rfl)
    rw [this, SimpleGraph.sum_degrees_eq_twice_card_edges]
  let shift : Fin c ≃ Fin c :=
    { toFun := fun i => ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        by_cases hlt : i + 1 < c
        · rw [Nat.mod_eq_of_lt hlt]
          have : i + 1 + c - 1 = i + c := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i = c - 1 := by omega
          subst heq
          have h1 : c - 1 + 1 = c := by omega
          rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      right_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : c - 1 < c)]
          have h2 : c - 1 + 1 = c := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (i + c - 1) % c = i - 1 := by
            have : i + c - 1 = (i - 1) + c := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i - 1 + 1 = i := by omega
          rw [h2, Nat.mod_eq_of_lt hi] }
  have hsum2 : ∑ i : Fin c, H.degree (g (shift i)) = 2 * H.edgeFinset.card := by
    have := Fintype.sum_equiv shift (fun i => H.degree (g (shift i))) (fun j => H.degree (g j)) (fun _ => rfl)
    rw [this, hsum1]
  have hsum_pair : ∑ i : Fin c, c < ∑ i : Fin c, (H.degree (g i) + H.degree (g (shift i))) := by
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨k, _, hk_gt⟩ := Finset.exists_lt_of_sum_lt hsum_pair
  -- Rotate `cyc` by `k.val` so `rot[0] = g k` and `rot[1] = g (shift k)`!
  let rot := cyc.drop k.val ++ cyc.take k.val
  have hrot : SimpleCycle H rot := hcyc.rotate k.val
  have hperm : rot.Perm cyc := by
    simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop k.val) (l₂ := cyc.take k.val)
  have hrot_len : rot.length = c := hperm.length_eq.trans hclen
  have hrot0 : rot[0]'(by omega) = g k := by
    have h1 : rot[0]'(by omega) = (cyc.drop k.val)[0]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [h1]
    simp [g]
  have hrot1 : rot[1]'(by omega) = g (shift k) := by
    by_cases hk_last : k.val + 1 < c
    · have h1 : rot[1]'(by omega) = (cyc.drop k.val)[1]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      rw [h1]
      have hm : (k.val + 1) % c = k.val + 1 := Nat.mod_eq_of_lt hk_last
      dsimp [g, shift]
      simp only [List.getElem_drop]
      congr 1; omega
    · have hk_eq : k.val = c - 1 := by omega
      have h1 : rot[1]'(by omega) = (cyc.take k.val)[0]'(by simp; omega) := by
        have happ := List.getElem_append_right (as := cyc.drop k.val) (bs := cyc.take k.val) (i := 1)
          (h₁ := by simp [hclen, hk_eq]; omega) (h₂ := by simp [hclen, hk_eq]; omega)
        have hsub : 1 - (cyc.drop k.val).length = 0 := by simp [hclen, hk_eq]; omega
        dsimp only [rot]
        rw [happ]
        congr 1
      rw [h1]
      have hm : (k.val + 1) % c = 0 := by
        have : k.val + 1 = c := by omega
        simp [this]
      dsimp [g, shift]
      simp only [List.getElem_take]
      congr 1; omega
  apply pancyclic_of_consecutive_degree_sum hcW hrot hrot_len _ hl3 hlc
  rw [hrot0, hrot1]
  omega

end HamiltonianPancyclicity

/-- Any subset `S ⊆ Finset.Ico lo (lo + len)` with no consecutive integers `r, r + 1 ∈ S` satisfies
`2 * S.card ≤ len + 1`. -/
private theorem two_mul_card_indep_Ico_le :
    ∀ (len lo : ℕ) (S : Finset ℕ),
      S ⊆ Finset.Ico lo (lo + len) →
      (∀ r ∈ S, r + 1 ∉ S) →
      2 * S.card ≤ len + 1
  | 0, lo, S, hsub, _ => by
    have : S = ∅ := Finset.subset_empty.1 (by simpa using hsub)
    simp [this]
  | 1, lo, S, hsub, _ => by
    have hcard : S.card ≤ (Finset.Ico lo (lo + 1)).card := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  | len' + 2, lo, S, hsub, hindep => by
    let S_head := S.filter (· < lo + 2)
    let S_tail := S.filter (lo + 2 ≤ ·)
    have hu : S_head ∪ S_tail = S := by
      ext x
      by_cases hlt : x < lo + 2 <;> simp [S_head, S_tail, hlt, Nat.le_of_not_lt]
    have hd : Disjoint S_head S_tail := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_head, S_tail, Finset.mem_filter] at h1 h2; omega
    have hcard_split : S.card = S_head.card + S_tail.card := by
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hhead_le1 : S_head.card ≤ 1 := by
      have hsub_pair : S_head ⊆ {lo, lo + 1} := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
        have hx_lt : x < lo + 2 := (Finset.mem_filter.1 hx).2
        have hx_ge : lo ≤ x := (Finset.mem_Ico.1 (hsub hxS)).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      by_contra hgt1
      have hge2 : 2 ≤ S_head.card := by omega
      have hpair_card : ({lo, lo + 1} : Finset ℕ).card ≤ 2 := Finset.card_insert_le _ _
      have heq : S_head = {lo, lo + 1} :=
        Finset.eq_of_subset_of_card_le hsub_pair (by omega)
      have hlo : lo ∈ S := (Finset.mem_filter.1 (heq ▸ Finset.mem_insert_self lo {lo + 1})).1
      have hlo1 : lo + 1 ∈ S := (Finset.mem_filter.1 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact hindep lo hlo hlo1
    have htail_sub : S_tail ⊆ Finset.Ico (lo + 2) ((lo + 2) + len') := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
      have hx_lo : lo + 2 ≤ x := (Finset.mem_filter.1 hx).2
      have hx_hi : x < lo + (len' + 2) := (Finset.mem_Ico.1 (hsub hxS)).2
      exact Finset.mem_Ico.2 ⟨hx_lo, by omega⟩
    have htail_ind : ∀ r ∈ S_tail, r + 1 ∉ S_tail := fun r hr h1 =>
      hindep r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 h1).1
    have hih := two_mul_card_indep_Ico_le len' (lo + 2) S_tail htail_sub htail_ind
    omega

/--
**Bondy's Outside-Cycle Edge Bound (1971):**
If `cyc` is a maximum-length simple cycle of length `c` (`3 ≤ c`, `∀ l ∈ cycleLengths G, l ≤ c`) in
an `n`-vertex simple graph `G`, then `2 * G.edgeFinset.card ≤ 2 * edgesIn G cyc.toFinset + c * (n - c)`.
-/
theorem outside_cycle_edges_le :
    ∀ (rem : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj]
      {cyc : List W}, SimpleCycle G cyc →
      let c := cyc.length
      (∀ l ∈ cycleLengths G, l ≤ c) →
      Fintype.card W - c ≤ rem →
      2 * G.edgeFinset.card ≤ 2 * edgesIn G cyc.toFinset + c * (Fintype.card W - c) := by
  intro rem
  induction rem with
  | zero =>
    intro W _ _ G _ cyc hcyc c _ hrem
    have hC_card : cyc.toFinset.card = c := List.toFinset_card_of_nodup hcyc.nodup
    have hC_le : c ≤ Fintype.card W := by
      rw [← hC_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hW_eq_c : Fintype.card W = c := by omega
    have hC_univ : cyc.toFinset = Finset.univ :=
      Finset.eq_univ_of_card cyc.toFinset (hC_card.trans hW_eq_c.symm)
    rw [hC_univ, edgesIn_univ, hW_eq_c]
    simp
  | succ rem' ih =>
    intro W _ _ G _ cyc hcyc c hmax hrem
    have hc3 : 3 ≤ c := hcyc.three_le
    let C_set : Finset W := cyc.toFinset
    have hC_card : C_set.card = c := List.toFinset_card_of_nodup hcyc.nodup
    let n := Fintype.card W
    have hcn_le : c ≤ n := by
      dsimp [n]
      rw [← hC_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    by_cases hcn_eq : n = c
    · have hC_univ : C_set = Finset.univ :=
        Finset.eq_univ_of_card C_set (hC_card.trans hcn_eq.symm)
      change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
      rw [hC_univ, edgesIn_univ, hcn_eq]
      simp
    have hcn_lt : c < n := by omega
    let Out : Finset W := Finset.univ \ C_set
    have hOut_card : Out.card = n - c := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C_set), Finset.card_univ, hC_card]
    have hOut_ne : Out.Nonempty := Finset.card_pos.1 (by omega)

    -- Helper to apply IH on `G.induce (Keep : Set W)` whenever `C_set ⊆ Keep` and `Keep.card < n`!
    have apply_ih_on_keep : ∀ (Keep : Finset W), C_set ⊆ Keep → Keep.card < n →
        2 * edgesIn G Keep ≤ 2 * edgesIn G C_set + c * (Keep.card - c) := by
      intro Keep hCK hK_lt
      let GK := G.induce (Keep : Set W)
      -- Lift `cyc` into `↥(Keep : Set W)` via `List.attach`!
      have hcyc_in_K : ∀ x ∈ cyc, x ∈ Keep := fun x hx => hCK (List.mem_toFinset.2 hx)
      let cycK : List ↥(Keep : Set W) := cyc.attach.map (fun ⟨x, hx⟩ => ⟨x, hcyc_in_K x hx⟩)
      have hcycK_map : cycK.map Subtype.val = cyc := by
        simp [cycK, Function.comp_def]
      have hcycK_len : cycK.length = c := by simp [cycK]; rfl
      have hcycK : SimpleCycle GK cycK := by
        have hnd : cycK.Nodup := List.Nodup.of_map Subtype.val (hcycK_map ▸ hcyc.nodup)
        refine ⟨by omega, hnd, adjChain_of_getElem cycK fun i hi => ?_, fun hne => ?_⟩
        · have hi_c : i + 1 < cyc.length := by simpa [hcycK_len] using hi
          change G.Adj (cycK[i]'(Nat.lt_of_succ_lt hi)).val (cycK[i + 1]'hi).val
          have h1 : (cycK[i]'(Nat.lt_of_succ_lt hi)).val = cyc[i]'(Nat.lt_of_succ_lt hi_c) := by
            simp [cycK]
          have h2 : (cycK[i + 1]'hi).val = cyc[i + 1]'hi_c := by
            simp [cycK]
          rw [h1, h2]
          exact hcyc.chain.getElem_adj i hi_c
        · rw [List.getLast_eq_getElem, List.head_eq_getElem]
          change G.Adj (cycK[cycK.length - 1]'(by omega)).val (cycK[0]'(by omega)).val
          have h1 : (cycK[cycK.length - 1]'(by omega)).val = cyc[cyc.length - 1]'(by omega) := by
            simp [cycK]
          have h2 : (cycK[0]'(by omega)).val = cyc[0]'(by omega) := by
            simp [cycK]
          rw [h1, h2, ← List.getLast_eq_getElem hcyc.nonempty, ← List.head_eq_getElem hcyc.nonempty]
          exact hcyc.close hcyc.nonempty
      have hmaxK : ∀ l ∈ cycleLengths GK, l ≤ cycK.length := fun l hl => by
        rw [hcycK_len]
        exact hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl)
      have hK_card : Fintype.card ↥(Keep : Set W) = Keep.card := by simp
      have hih_K := ih GK hcycK hmaxK (by rw [hK_card, hcycK_len]; omega)
      -- Match `edgesIn GK cycK.toFinset = edgesIn G C_set`!
      have hedges_eq : edgesIn GK cycK.toFinset = edgesIn G C_set := by
        classical
        unfold edgesIn
        let eqv : ↥(↑(cycK.toFinset) : Set ↥(Keep : Set W)) ≃ ↥(C_set : Set W) :=
          { toFun := fun ⟨x, hx⟩ =>
              ⟨x.val, by
                simp only [Finset.mem_coe, List.mem_toFinset] at hx
                have : x.val ∈ cycK.map Subtype.val := List.mem_map_of_mem hx
                exact List.mem_toFinset.2 (hcycK_map ▸ this)⟩
            invFun := fun ⟨w, hw⟩ =>
              ⟨⟨w, hCK hw⟩, by
                simp only [Finset.mem_coe, List.mem_toFinset]
                have hw_map : w ∈ cycK.map Subtype.val := hcycK_map.symm ▸ List.mem_toFinset.1 hw
                rcases List.mem_map.1 hw_map with ⟨x, hx, hval⟩
                have : x = ⟨w, hCK hw⟩ := Subtype.ext hval
                rwa [← this]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let iso : GK.induce (↑(cycK.toFinset) : Set ↥(Keep : Set W)) ≃g G.induce (C_set : Set W) :=
          { toEquiv := eqv
            map_rel_iff' := Iff.rfl }
        rw [edgeFinset_card, edgeFinset_card]
        exact Fintype.card_congr iso.mapEdgeSet
      rw [hedges_eq, hK_card, hcycK_len] at hih_K
      exact hih_K

    -- Case 1: `∃ v ∈ Out, 2 * G.degree v ≤ c`!
    by_cases hlow : ∃ v ∈ Out, 2 * G.degree v ≤ c
    · rcases hlow with ⟨v, hvOut, hv_deg⟩
      have hv_notC : v ∉ C_set := (Finset.mem_sdiff.1 hvOut).2
      let Keep := Finset.univ.erase v
      have hCK : C_set ⊆ Keep := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hv_notC (h ▸ hx), Finset.mem_univ x⟩
      have hK_card : Keep.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hih_v := apply_ih_on_keep Keep hCK (by omega)
      have her := edgesIn_erase G (Finset.mem_univ v)
      rw [edgesIn_univ] at her
      have hdeg_eq : degIn G Finset.univ v = G.degree v := by
        unfold degIn
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      rw [hdeg_eq] at her
      have hmul : c * (n - 1 - c) + c = c * (n - c) := by
        have : n - c = (n - 1 - c) + 1 := by omega
        conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
      rw [hK_card] at hih_v
      dsimp only [Keep] at hih_v
      change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
      rw [← hmul]
      omega

    -- Case 2: Some nonempty `B ⊆ Out` has `≤ 1` neighbor outside `B`!
    let extNbr (B : Finset W) : Finset W :=
      (Finset.univ \ B).filter (fun z => ∃ x ∈ B, G.Adj x z)
    by_cases hcutB : ∃ B : Finset W, B.Nonempty ∧ B ⊆ Out ∧ (extNbr B).card ≤ 1
    · rcases hcutB with ⟨B, hBne, hBOut, hB_ext⟩
      have hB_pos : 1 ≤ B.card := Finset.card_pos.2 hBne
      have hBC_disj : Disjoint C_set B := by
        rw [Finset.disjoint_left]
        intro x hxC hxB
        exact (Finset.mem_sdiff.1 (hBOut hxB)).2 hxC
      let Keep := Finset.univ \ B
      have hCK : C_set ⊆ Keep := fun x hxC =>
        Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_left.1 hBC_disj hxC⟩
      have hK_card : Keep.card = n - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
      have hB_le : c ≤ Keep.card := le_trans (by rw [hC_card]) (Finset.card_le_card hCK)
      have hih_K := apply_ih_on_keep Keep hCK (by omega)
      by_cases hext0 : (extNbr B).card = 0
      · -- Disjoint cut `Keep ⊔ B`!
        have hempty : extNbr B = ∅ := Finset.card_eq_zero.1 hext0
        have hcross : ∀ a ∈ Keep, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hadj
          have hmem : a ∈ extNbr B := Finset.mem_filter.2 ⟨ha, b, hb, hadj.symm⟩
          simp [hempty] at hmem
        have hsplit := card_edgeFinset_of_disjoint_cut G Keep B
          sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.subset_univ B)) hcross
        have hcard_B : Fintype.card ↥(B : Set W) = B.card := by simp
        have hEG_B := erdos_gallai_circumference B.card hB_pos hcard_B
          (G.induce (B : Set W)) (c := c) (by omega)
          (fun l hl => hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        have hmul_B : c * (B.card - 1) ≤ c * B.card := Nat.mul_le_mul_left c (Nat.sub_le _ _)
        have hmul_add : c * (n - B.card - c) + c * B.card = c * (n - c) := by
          rw [← Nat.mul_add]
          congr 1; omega
        rw [hK_card] at hih_K
        change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
        unfold edgesIn at hih_K ⊢
        omega
      · -- Cut-vertex `w` with `extNbr B = {w}` (`w ∈ Keep = Finset.univ \ B`)!
        have hext1 : (extNbr B).card = 1 := by omega
        rcases Finset.card_eq_one.1 hext1 with ⟨w, hw_eq⟩
        have hw_mem : w ∈ extNbr B := hw_eq ▸ Finset.mem_singleton_self w
        have hw_Keep : w ∈ Keep := (Finset.mem_filter.1 hw_mem).1
        have hw_notB : w ∉ B := (Finset.mem_sdiff.1 hw_Keep).2
        let A_rest := Keep.erase w
        have hins_w : insert w A_rest = Keep := Finset.insert_erase hw_Keep
        have hw_notA : w ∉ A_rest := Finset.notMem_erase w Keep
        have hdisj_AB : Disjoint A_rest B :=
          Finset.disjoint_of_subset_left (Finset.erase_subset w Keep) sdiff_disjoint
        have huniv_AB : A_rest ∪ B = Finset.univ.erase w := by
          ext x
          simp only [A_rest, Keep, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hxw, _⟩ | hxB)
            · exact ⟨hxw, trivial⟩
            · exact ⟨fun h => hw_notB (h ▸ hxB), trivial⟩
          · rintro ⟨hxw, _⟩
            by_cases hxB : x ∈ B
            · exact Or.inr hxB
            · exact Or.inl ⟨hxw, hxB⟩
        have hcross_AB : ∀ a ∈ A_rest, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hadj
          have ha_Keep : a ∈ Keep := (Finset.mem_erase.1 ha).2
          have ha_ne_w : a ≠ w := (Finset.mem_erase.1 ha).1
          have ha_ext : a ∈ extNbr B := Finset.mem_filter.2 ⟨ha_Keep, b, hb, hadj.symm⟩
          rw [hw_eq, Finset.mem_singleton] at ha_ext
          exact ha_ne_w ha_ext
        have hsplit := card_edgeFinset_of_cutVertex G w A_rest B hw_notA hw_notB hdisj_AB huniv_AB hcross_AB
        rw [hins_w] at hsplit
        have hcard_wB : Fintype.card ↥(↑(insert w B) : Set W) = B.card + 1 := by
          simp [Finset.card_insert_of_notMem hw_notB]
        have hEG_wB := erdos_gallai_circumference (B.card + 1) (by omega) hcard_wB
          (G.induce (↑(insert w B) : Set W)) (c := c) (by omega)
          (fun l hl => hmax l (cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl))
        simp only [Nat.add_sub_cancel] at hEG_wB
        have hmul_add : c * (n - B.card - c) + c * B.card = c * (n - c) := by
          rw [← Nat.mul_add]
          congr 1; omega
        rw [hK_card] at hih_K
        change 2 * G.edgeFinset.card ≤ 2 * edgesIn G C_set + c * (n - c)
        unfold edgesIn at hih_K ⊢
        omega

    -- Case 3 (Contradiction!): Every `x ∈ Out` has `c + 1 ≤ 2 * G.degree x`, AND every nonempty
    -- `B ⊆ Out` has `2 ≤ (extNbr B).card`!
    · exfalso
      push Not at hlow hcutB
      -- First get at least one edge between `C_set` and `Out` by applying `hcutB Out`!
      have hOut_ext : 2 ≤ (extNbr Out).card := hcutB Out hOut_ne (Finset.Subset.refl Out)
      obtain ⟨y₀_init, hy₀_ext⟩ := Finset.card_pos.1 (by omega : 0 < (extNbr Out).card)
      have hy₀_C_init : y₀_init ∈ C_set := by
        have := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy₀_ext).1).2
        by_contra hnotC
        exact this (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnotC⟩)
      rcases (Finset.mem_filter.1 hy₀_ext).2 with ⟨y₁_init, hy₁_Out, hadj_init⟩
      -- Choose a MAXIMUM-LENGTH `SimplePath G Q` with `Q[0] ∈ C_set` and `Q[1..s] ⊆ Out`!
      classical
      let GoodTail (L : ℕ) : Prop :=
        ∃ Q : List W, SimplePath G Q ∧ 2 ≤ Q.length ∧ Q.length = L ∧
          (∀ hne, Q.head hne ∈ C_set) ∧
          (∀ k : ℕ, (hk : k < Q.length) → 1 ≤ k → Q[k]'hk ∈ Out)
      have hgood2 : GoodTail 2 := by
        let Q₀ := [y₀_init, y₁_init]
        have hne_01 : y₀_init ≠ y₁_init := fun h => (Finset.mem_sdiff.1 hy₁_Out).2 (h ▸ hy₀_C_init)
        have hQ₀ : SimplePath G Q₀ :=
          ⟨by simp [Q₀], by simp [Q₀, hne_01], ⟨hadj_init.symm, trivial⟩⟩
        refine ⟨Q₀, hQ₀, by simp [Q₀], by simp [Q₀], fun _ => hy₀_C_init, fun k hk hk1 => ?_⟩
        have hk_eq : k = 1 := by simp [Q₀] at hk; omega
        subst k; simpa [Q₀] using hy₁_Out
      let S_Q : Finset ℕ := (Finset.Icc 2 n).filter GoodTail
      have h2_mem : 2 ∈ S_Q := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_refl 2, by omega⟩, hgood2⟩
      let L_Q := S_Q.max' ⟨2, h2_mem⟩
      rcases (Finset.mem_filter.1 (Finset.max'_mem S_Q ⟨2, h2_mem⟩)).2 with
        ⟨Q, hQ, hQ2, hQlen_eq, hQ_head, hQ_tail⟩
      have hQmax : ∀ (Q' : List W), SimplePath G Q' → 2 ≤ Q'.length →
          (∀ hne, Q'.head hne ∈ C_set) →
          (∀ k : ℕ, (hk : k < Q'.length) → 1 ≤ k → Q'[k]'hk ∈ Out) →
          Q'.length ≤ Q.length := by
        intro Q' hQ' hQ'2 hh' ht'
        have hmem : Q'.length ∈ S_Q :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hQ'2, hQ'.nodup.length_le_card⟩,
            Q', hQ', hQ'2, rfl, hh', ht'⟩
        rw [hQlen_eq]
        exact Finset.le_max' S_Q Q'.length hmem

      let s := Q.length - 1
      have hs_pos : 1 ≤ s := by omega
      let y₀ := Q[0]'(by omega)
      let y_s := Q[s]'(by omega)
      have hy₀_C : y₀ ∈ C_set := by simpa [y₀, List.head_eq_getElem] using hQ_head hQ.nonempty
      have hys_Out : y_s ∈ Out := hQ_tail s (by omega) hs_pos
      -- Rotate `cyc` so `rot[0] = y₀` (`rot.toFinset = C_set`!).
      have hy₀_cyc : y₀ ∈ cyc := List.mem_toFinset.1 hy₀_C
      let idx₀ := cyc.idxOf y₀
      have hidx₀_lt : idx₀ < cyc.length := List.idxOf_lt_length_iff.2 hy₀_cyc
      let rot := cyc.drop idx₀ ++ cyc.take idx₀
      have hrot : SimpleCycle G rot := hcyc.rotate idx₀
      have hperm_rot : rot.Perm cyc := by
        simpa [rot, List.take_append_drop] using List.perm_append_comm (l₁ := cyc.drop idx₀) (l₂ := cyc.take idx₀)
      have hrot_len : rot.length = c := hperm_rot.length_eq
      have hrot_set : rot.toFinset = C_set := by
        ext x; simp [C_set, hperm_rot.mem_iff]
      have hrot0 : rot[0]'(by omega) = y₀ := by
        have h1 : rot[0]'(by omega) = (cyc.drop idx₀)[0]'(by simp [hidx₀_lt]) :=
          List.getElem_append_left (by simp [hidx₀_lt])
        rw [h1]; simp [idx₀]

      -- Every neighbor of `y_s` in `Out` lies in `{Q[1], ..., Q[s - 1]}`!
      let B_Q : Finset ℕ := (Finset.Icc 1 (s - 1)).filter
        (fun i => if hi : i < Q.length then G.Adj y_s (Q[i]'hi) else False)
      have hBQ_mem : ∀ i, i ∈ B_Q ↔ 1 ≤ i ∧ i ≤ s - 1 ∧ ∃ hi : i < Q.length, G.Adj y_s (Q[i]'hi) := by
        intro i
        simp only [B_Q, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hif⟩
          have hi : i < Q.length := by omega
          exact ⟨h1, h2, hi, by simpa [hi] using hif⟩
        · rintro ⟨h1, h2, hi, hadj⟩
          exact ⟨⟨h1, h2⟩, by simp [hi, hadj]⟩
      have hOut_nbrs_in_BQ : (Out.filter (G.Adj y_s)).card ≤ B_Q.card := by
        have hsub : Out.filter (G.Adj y_s) ⊆ B_Q.image
            (fun i => if hi : i < Q.length then Q[i]'hi else y_s) := by
          intro z hz
          have hzOut : z ∈ Out := (Finset.mem_filter.1 hz).1
          have hadj : G.Adj y_s z := (Finset.mem_filter.1 hz).2
          have hzQ : z ∈ Q := by
            by_contra hz_not
            let Q' := Q ++ [z]
            have hdisj_Qz : Q.Disjoint [z] := by
              rw [List.disjoint_left]; intro w hwQ hwz
              simp only [List.mem_singleton] at hwz; subst z; exact hz_not hwQ
            have hQ' : SimplePath G Q' := hQ.append_adj (SimplePath.singleton G z) hdisj_Qz
              (by rw [List.getLast_eq_getElem, List.head_singleton]; exact hadj)
            have hle := hQmax Q' hQ' (by simp [Q']; omega)
              (fun _ => by rw [List.head_append_of_ne_nil hQ.nonempty]; exact hQ_head hQ.nonempty)
              (fun k hk hk1 => by
                by_cases hkl : k < Q.length
                · have : Q'[k]'hk = Q[k]'hkl := List.getElem_append_left hkl
                  rw [this]; exact hQ_tail k hkl hk1
                · have hk_eq : k = Q.length := by simp [Q'] at hk; omega
                  subst k; simpa [Q'] using hzOut)
            simp [Q'] at hle
          rcases List.mem_iff_getElem.1 hzQ with ⟨i, hi, rfl⟩
          have hi_ne0 : i ≠ 0 := fun h => by
            subst i; exact (Finset.mem_sdiff.1 hzOut).2 hy₀_C
          have hi_nes : i ≠ s := fun h => by subst i; exact hadj.ne rfl
          rw [Finset.mem_image]
          refine ⟨i, (hBQ_mem i).2 ⟨by omega, by omega, hi, hadj⟩, by simp [hi]⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

      -- Bound `(C_set.filter (G.Adj y_s)).card` by analyzing indices `r ∈ Finset.range c` with `G.Adj y_s rot[r]`!
      let A_C : Finset ℕ := (Finset.Icc 1 (c - 1)).filter
        (fun r => if hr : r < rot.length then G.Adj y_s (rot[r]'hr) else False)
      have hAC_mem : ∀ r, r ∈ A_C ↔ 1 ≤ r ∧ r ≤ c - 1 ∧ ∃ hr : r < rot.length, G.Adj y_s (rot[r]'hr) := by
        intro r
        simp only [A_C, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hif⟩
          have hr : r < rot.length := by omega
          exact ⟨h1, h2, hr, by simpa [hr] using hif⟩
        · rintro ⟨h1, h2, hr, hadj⟩
          exact ⟨⟨h1, h2⟩, by simp [hr, hadj]⟩
      -- Any `r ∈ A_C` must satisfy `s + 1 ≤ r` and `r ≤ c - s - 1`, and `A_C` has no consecutive `r, r + 1`!
      have hrot_path : SimplePath G rot := ⟨hrot.nonempty, hrot.nodup, hrot.chain⟩
      have hAC_bounds : ∀ r ∈ A_C, s + 1 ≤ r ∧ r + s + 1 ≤ c := by
        intro r hrA
        rcases (hAC_mem r).1 hrA with ⟨hr1, hrc1, hr_lt, hadj_r⟩
        constructor
        · -- If `r ≤ s`, `Q ++ (rot.drop r)` (`y₀ — y_1 — ... — y_s — rot[r] — ... — rot[c - 1] — y₀`) has length `(s + 1) + (c - r) ≥ c + 1`!
          by_contra hlt_s
          let segC := rot.drop r
          have hsegC : SimplePath G segC := hrot_path.drop hr_lt
          have hdisj_Qseg : Q.Disjoint segC := by
            rw [List.disjoint_left]
            intro x hxQ hxS
            rcases List.mem_iff_getElem.1 hxQ with ⟨k, hk, rfl⟩
            by_cases hk0 : k = 0
            · subst k
              rcases List.mem_iff_getElem.1 hxS with ⟨t, ht, hget⟩
              have h1 : segC[t]'ht = rot[r + t]'(by simp [segC] at ht; omega) := by simp [segC]
              have hrot0' : rot[0]'(by omega) = Q[0]'(by omega) := hrot0
              rw [h1, ← hrot0'] at hget
              have := (List.Nodup.getElem_inj_iff hrot.nodup (i := r + t) (j := 0)
                (hi := by simp [segC] at ht; omega) (hj := by omega)).1 hget
              omega
            · have hxOut : Q[k]'hk ∈ Out := hQ_tail k hk (by omega)
              have hxC : Q[k]'hk ∈ C_set := hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hxS)
              exact (Finset.mem_sdiff.1 hxOut).2 hxC
          have hadj_join : G.Adj (Q.getLast hQ.nonempty) (segC.head hsegC.nonempty) := by
            rw [List.getLast_eq_getElem, List.head_eq_getElem]
            have h1 : Q[Q.length - 1]'(by omega) = y_s := rfl
            have h2 : segC[0]'(by simp [segC]; omega) = rot[r]'hr_lt := by simp [segC]
            rw [h1, h2]
            exact hadj_r
          let cyc_long := Q ++ segC
          have hcp : SimplePath G cyc_long := hQ.append_adj hsegC hdisj_Qseg hadj_join
          have hclen_long : cyc_long.length = (s + 1) + (c - r) := by
            simp [cyc_long, segC, hrot_len]; omega
          have hcyc_long : SimpleCycle G cyc_long := by
            refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
            rw [List.getLast_append_of_ne_nil _ hsegC.nonempty,
              List.head_append_of_ne_nil hQ.nonempty]
            have h1 : segC.getLast hsegC.nonempty = rot.getLast hrot.nonempty :=
              List.getLast_drop hsegC.nonempty
            have h2 : Q.head hQ.nonempty = rot.head hrot.nonempty := by
              rw [List.head_eq_getElem, List.head_eq_getElem, hrot0]
            rw [h1, h2]
            exact hrot.close hrot.nonempty
          have := hmax _ hcyc_long.mem_cycleLengths
          omega
        · -- If `c < r + s + 1`, `(rot.take (r + 1)) ++ (Q.drop 1).reverse` (`y₀ — ... — rot[r] — y_s — ... — y_1 — y₀`) has length `(r + 1) + s ≥ c + 1`!
          by_contra hgt_s
          let segC := rot.take (r + 1)
          let tailQ := (Q.drop 1).reverse
          have hsegC : SimplePath G segC := hrot_path.take (by omega)
          have htailQ : SimplePath G tailQ := (hQ.drop (by omega)).reverse
          have hdisj_segQ : segC.Disjoint tailQ := by
            rw [List.disjoint_left]
            intro x hxS hxT
            rw [List.mem_reverse] at hxT
            rcases List.mem_iff_getElem.1 hxT with ⟨t, ht, rfl⟩
            have hxOut : (Q.drop 1)[t]'ht ∈ Out := by
              have h1t : 1 + t < Q.length := by simp only [List.length_drop] at ht; omega
              have h1 : (Q.drop 1)[t]'ht = Q[1 + t]'h1t := by simp; congr 1; omega
              rw [h1]; exact hQ_tail (1 + t) h1t (by omega)
            have hxC : (Q.drop 1)[t]'ht ∈ C_set :=
              hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hxS)
            exact (Finset.mem_sdiff.1 hxOut).2 hxC
          have hadj_join : G.Adj (segC.getLast hsegC.nonempty) (tailQ.head htailQ.nonempty) := by
            rw [List.getLast_eq_getElem, List.head_reverse, List.getLast_eq_getElem]
            have hsl : segC.length = r + 1 := by simp [segC]; omega
            have h1 : segC[segC.length - 1]'(by omega) = rot[r]'hr_lt := by simp [segC, hsl]
            have h2 : (Q.drop 1)[(Q.drop 1).length - 1]'(by simp; omega) = y_s := by
              simp [y_s, s]; congr 1; omega
            rw [h1, h2]
            exact hadj_r.symm
          let cyc_long := segC ++ tailQ
          have hcp : SimplePath G cyc_long := hsegC.append_adj htailQ hdisj_segQ hadj_join
          have hclen_long : cyc_long.length = (r + 1) + s := by
            simp [cyc_long, segC, tailQ]; omega
          have hcyc_long : SimpleCycle G cyc_long := by
            refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
            rw [List.getLast_append_of_ne_nil _ htailQ.nonempty,
              List.head_append_of_ne_nil hsegC.nonempty, List.getLast_reverse,
              List.head_eq_getElem, List.head_eq_getElem]
            have h1 : (Q.drop 1)[0]'(by simp; omega) = Q[1]'(by omega) := by simp
            have h2 : segC[0]'(by simp [segC]; omega) = Q[0]'(by omega) := by simp [segC, hrot0, y₀]
            rw [h1, h2]
            exact (hQ.chain.getElem_adj 0 (by omega)).symm
          have := hmax _ hcyc_long.mem_cycleLengths
          omega

      have hAC_indep : ∀ r ∈ A_C, r + 1 ∉ A_C := by
        intro r hr1 hr2
        rcases (hAC_mem r).1 hr1 with ⟨_, _, hr_lt, hadj1⟩
        rcases (hAC_mem (r + 1)).1 hr2 with ⟨_, _, hr1_lt, hadj2⟩
        -- Insert `y_s` between `rot[r]` and `rot[r + 1]` to get a `(c + 1)`-cycle!
        let p1 := rot.take (r + 1)
        let p2 := rot.drop (r + 1)
        have hp1 : SimplePath G p1 := hrot_path.take (by omega)
        have hp2 : SimplePath G p2 := hrot_path.drop hr1_lt
        have hp1_ys : p1.Disjoint [y_s] := by
          rw [List.disjoint_left]; intro x hx1 hxy
          simp only [List.mem_singleton] at hxy; subst x
          exact (Finset.mem_sdiff.1 hys_Out).2 (hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hx1))
        have hp1y : SimplePath G (p1 ++ [y_s]) := hp1.append_adj (SimplePath.singleton G y_s) hp1_ys
          (by rw [List.getLast_eq_getElem, List.head_singleton]
              have hsl : p1.length = r + 1 := by simp [p1]; omega
              have h1 : p1[p1.length - 1]'(by omega) = rot[r]'hr_lt := by simp [p1, hsl]
              rw [h1]; exact hadj1.symm)
        have hp1y_p2 : (p1 ++ [y_s]).Disjoint p2 := by
          rw [List.disjoint_left]; intro x hx1 hx2
          rw [List.mem_append, List.mem_singleton] at hx1
          rcases hx1 with hxp1 | rfl
          · have hnd := hrot.nodup
            rw [← List.take_append_drop (r + 1) rot, List.nodup_append'] at hnd
            exact List.disjoint_left.1 hnd.2.2 hxp1 hx2
          · exact (Finset.mem_sdiff.1 hys_Out).2 (hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hx2))
        let cyc_ins := (p1 ++ [y_s]) ++ p2
        have hcp : SimplePath G cyc_ins := hp1y.append_adj hp2 hp1y_p2
          (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y_s []), List.getLast_singleton,
                List.head_eq_getElem]
              have h1 : p2[0]'(by simp [p2]; omega) = rot[r + 1]'hr1_lt := by simp [p2]
              rw [h1]; exact hadj2)
        have hclen_ins : cyc_ins.length = c + 1 := by
          have : p1.length + p2.length = c := by
            rw [← List.length_append, List.take_append_drop, hrot_len]
          simp [cyc_ins]; omega
        have hcyc_ins : SimpleCycle G cyc_ins := by
          refine ⟨by omega, hcp.nodup, hcp.chain, fun _ => ?_⟩
          rw [List.getLast_append_of_ne_nil _ hp2.nonempty,
            List.head_append_of_ne_nil hp1y.nonempty, List.head_append_of_ne_nil hp1.nonempty]
          rw [List.getLast_drop hp2.nonempty, List.head_take hp1.nonempty]
          exact hrot.close hrot.nonempty
        have := hmax _ hcyc_ins.mem_cycleLengths
        omega

      -- Relate `(C_set.filter (G.Adj y_s)).card` to `A_C.card` (`≤ 1 + A_C.card`)!
      have hC_nbrs_le : (C_set.filter (G.Adj y_s)).card ≤ 1 + A_C.card := by
        let AllC := insert 0 A_C
        have hsub : C_set.filter (G.Adj y_s) ⊆ AllC.image
            (fun r => if hr : r < rot.length then rot[r]'hr else y₀) := by
          intro z hz
          have hz_rot : z ∈ rot := List.mem_toFinset.1 (hrot_set.symm ▸ (Finset.mem_filter.1 hz).1)
          have hadj : G.Adj y_s z := (Finset.mem_filter.1 hz).2
          rcases List.mem_iff_getElem.1 hz_rot with ⟨r, hr, rfl⟩
          rw [Finset.mem_image]
          refine ⟨r, ?_, by simp [hr]⟩
          rw [Finset.mem_insert]
          by_cases hr0 : r = 0
          · exact Or.inl hr0
          · exact Or.inr ((hAC_mem r).2 ⟨by omega, by omega, hr, hadj⟩)
        have hcard_AllC : AllC.card ≤ 1 + A_C.card := by
          dsimp only [AllC]
          have := Finset.card_insert_le 0 A_C
          omega
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hcard_AllC)

      -- Split degree of `y_s` into `C_set` + `Out`!
      have hdeg_ys_split : G.degree y_s = (C_set.filter (G.Adj y_s)).card + (Out.filter (G.Adj y_s)).card := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
        have hu : C_set.filter (G.Adj y_s) ∪ Out.filter (G.Adj y_s) = Finset.univ.filter (G.Adj y_s) := by
          rw [← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ C_set)]
        have hd : Disjoint (C_set.filter (G.Adj y_s)) (Out.filter (G.Adj y_s)) :=
          Finset.disjoint_filter_filter disjoint_sdiff_self_right
        rw [← hu, Finset.card_union_of_disjoint hd]
      have hdeg_ys_lo : c + 1 ≤ 2 * G.degree y_s := hlow y_s hys_Out
      -- Show `A_C = ∅` (because if `2 * s ≤ c - 2`, `2 * A_C.card ≤ c - 2 * s` and `B_Q.card ≤ s - 1`
      -- give `2 * deg(y_s) ≤ c`, contradicting `c + 1 ≤ 2 * deg(y_s)`!)!
      have hBQ_le : B_Q.card ≤ s - 1 := by
        have hsub : B_Q ⊆ Finset.Icc 1 (s - 1) := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hAC_empty : A_C = ∅ := by
        by_cases h2s : 2 * s + 2 ≤ c
        · exfalso
          have hsub_ico : A_C ⊆ Finset.Ico (s + 1) ((s + 1) + (c - 2 * s - 1)) := by
            intro r hr
            have hb := hAC_bounds r hr
            exact Finset.mem_Ico.2 ⟨hb.1, by omega⟩
          have h2AC := two_mul_card_indep_Ico_le (c - 2 * s - 1) (s + 1) A_C hsub_ico hAC_indep
          omega
        · ext r
          simp only [Finset.notMem_empty, iff_false]
          intro hr
          have hb := hAC_bounds r hr
          omega
      have hC_le1 : (C_set.filter (G.Adj y_s)).card ≤ 1 := by
        simpa [hAC_empty] using hC_nbrs_le
      have hBQ_ge : c / 2 ≤ B_Q.card ∧ 1 ≤ B_Q.card := by omega

      -- Now `B_Q.card ≥ max 1 (c / 2)`! Let `i₀ := B_Q.min'`, apply `exists_two_disjoint_paths_along_spine`
      -- to `P := Q`, `S := C_set`, `a := 0`, `b := i₀`, and `assemble_four_piece_cycle`!
      have hBQ_ne : B_Q.Nonempty := Finset.card_pos.1 hBQ_ge.2
      let i₀ := B_Q.min' hBQ_ne
      have hi₀_mem : i₀ ∈ B_Q := Finset.min'_mem B_Q hBQ_ne
      have hi₀_pos : 1 ≤ i₀ := ((hBQ_mem i₀).1 hi₀_mem).1
      have hi₀_ub : i₀ + B_Q.card ≤ s := by
        have hsub : B_Q ⊆ Finset.Icc i₀ (s - 1) := fun i hi =>
          Finset.mem_Icc.2 ⟨Finset.min'_le B_Q i hi, ((hBQ_mem i).1 hi).2.1⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hi₀_lt1 : i₀ + 1 < Q.length := by omega
      have hQC_disj : ∀ k : ℕ, (hk : k < Q.length) → 0 < k → Q[k]'hk ∉ C_set := fun k hk hk0 =>
        (Finset.mem_sdiff.1 (hQ_tail k hk hk0)).2
      -- Prove `hcut` for `0 ≤ q ≤ i₀` using `hcutB` (`2 ≤ (extNbr Reach_s).card`)!
      have hcut_Q : ∀ q : ℕ, 0 ≤ q → (hq_hi : q ≤ i₀) →
          ∃ (w : List W) (hw : SimplePath G w) (k : ℕ) (hk : k < Q.length),
            w.head hw.nonempty ∈ C_set.erase (Q[q]'(by omega)) ∧
            q < k ∧ w.getLast hw.nonempty = Q[k]'hk ∧ Q[q]'(by omega) ∉ w := by
        intro q _ hq_hi
        let qv := Q[q]'(by omega)
        let Reach_s : Finset W := Out.filter (fun z =>
          ∃ (p : List W) (hp : SimplePath G p),
            p.head hp.nonempty = y_s ∧ p.getLast hp.nonempty = z ∧
            (∀ u ∈ p, u ∈ Out) ∧ qv ∉ p)
        have hys_ne_qv : y_s ≠ qv :=
          (List.Nodup.getElem_inj_iff hQ.nodup (i := s) (j := q)
            (hi := by omega) (hj := by omega)).not.2 (by omega)
        have hys_R : y_s ∈ Reach_s := by
          rw [Finset.mem_filter]
          refine ⟨hys_Out, [y_s], SimplePath.singleton G y_s, rfl, rfl, ?_, by simp [hys_ne_qv.symm]⟩
          intro u hu
          simp only [List.mem_singleton] at hu
          rwa [hu]
        have hR_sub : Reach_s ⊆ Out := Finset.filter_subset _ _
        have hR_ext2 : 2 ≤ (extNbr Reach_s).card := hcutB Reach_s ⟨y_s, hys_R⟩ hR_sub
        have hex_v : ((extNbr Reach_s).erase qv).Nonempty := by
          apply Finset.card_pos.1
          by_cases hqv_in : qv ∈ extNbr Reach_s
          · rw [Finset.card_erase_of_mem hqv_in]; omega
          · rw [Finset.erase_eq_of_notMem hqv_in]; omega
        rcases hex_v with ⟨v_ext, hv_er⟩
        have hv_ne_qv : v_ext ≠ qv := (Finset.mem_erase.1 hv_er).1
        have hv_ext : v_ext ∈ extNbr Reach_s := (Finset.mem_erase.1 hv_er).2
        have hv_notR : v_ext ∉ Reach_s := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv_ext).1).2
        rcases (Finset.mem_filter.1 hv_ext).2 with ⟨x_in, hx_R, hadj_xv⟩
        rcases (Finset.mem_filter.1 hx_R).2 with ⟨p, hp, hp_h, hp_l, hp_Out, hp_not_qv⟩
        have hv_not_p : v_ext ∉ p := by
          intro hvp
          let idx := p.idxOf v_ext
          have hidx : idx < p.length := List.idxOf_lt_length_iff.2 hvp
          let p' := p.take (idx + 1)
          have hp' : SimplePath G p' := hp.take (by omega)
          apply hv_notR
          rw [Finset.mem_filter]
          refine ⟨hp_Out v_ext hvp, p', hp', ?_, ?_,
            fun u hu => hp_Out u (List.mem_of_mem_take hu),
            fun hqv_p' => hp_not_qv (List.mem_of_mem_take hqv_p')⟩
          · rw [List.head_eq_getElem]
            have h0 : p'[0]'(by simp [p']; exact List.length_pos_iff.2 hp.nonempty) =
                p.head hp.nonempty := by simp [p', List.head_eq_getElem]
            exact h0.trans hp_h
          · have hp'_pos : 1 ≤ p'.length := by simp [p']; omega
            have hlen' : p'.length - 1 = idx := by simp [p']; omega
            rw [List.getLast_eq_getElem]
            have h1 : p'[p'.length - 1]'(by omega) = p'[idx]'(by simp [p']; omega) := by congr 1
            rw [h1]
            simp [p', idx]
        have hdisj_pv : p.Disjoint [v_ext] := by
          rw [List.disjoint_left]
          intro z hzp hzv
          simp only [List.mem_singleton] at hzv
          subst hzv
          exact hv_not_p hzp
        have hp_ext : SimplePath G (p ++ [v_ext]) :=
          hp.append_adj (SimplePath.singleton G v_ext) hdisj_pv (by simpa [hp_l] using hadj_xv)
        have hv_in_C : v_ext ∈ C_set := by
          by_contra hv_notC
          have hv_Out : v_ext ∈ Out := Finset.mem_sdiff.2 ⟨Finset.mem_univ v_ext, hv_notC⟩
          apply hv_notR
          rw [Finset.mem_filter]
          refine ⟨hv_Out, p ++ [v_ext], hp_ext,
            by rw [List.head_append_of_ne_nil hp.nonempty]; exact hp_h,
            by simp,
            fun u hu => ?_,
            by simp [hp_not_qv, hv_ne_qv.symm]⟩
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hup | rfl
          · exact hp_Out u hup
          · exact hv_Out
        let w := (p ++ [v_ext]).reverse
        have hw : SimplePath G w := hp_ext.reverse
        refine ⟨w, hw, s, by omega, ?_, by omega, ?_, ?_⟩
        · rw [List.head_reverse, List.getLast_append_of_ne_nil _ (List.cons_ne_nil v_ext []),
            List.getLast_singleton]
          exact Finset.mem_erase.2 ⟨hv_ne_qv, hv_in_C⟩
        · rw [List.getLast_reverse, List.head_append_of_ne_nil hp.nonempty, hp_h]
        · change qv ∉ w
          simp [w, hp_not_qv, hv_ne_qv.symm]

      -- Step along spine `Q` from `(0, C_set)` to `b = i₀`!
      obtain ⟨u, β, hβ_lt, R_b, R_β, hRb, hRβ, huC, hi₀_β, hR_disj, hheads, hRb_last, hRβ_last,
        hRb_C, hRβ_C, hRb_Q, hRβ_Q⟩ :=
        exists_two_disjoint_paths_along_spine (G := G) hQ (Nat.zero_le i₀) hi₀_lt1 hy₀_C hQC_disj hcut_Q

      -- Piece 1 (`L_S`): longer arc of `rot` from `u` to `y₀ = rot[0]` inside `C_set` (`length ≥ (c + 1) / 2 + 1`)!
      have hu_ne_y₀ : u ≠ y₀ := (Finset.mem_erase.1 huC).1
      have hu_in_rot : u ∈ rot := List.mem_toFinset.1 (hrot_set.symm ▸ (Finset.mem_erase.1 huC).2)
      let idx_u := rot.idxOf u
      have hidx_u_lt : idx_u < rot.length := List.idxOf_lt_length_iff.2 hu_in_rot
      have hrot_u : rot[idx_u]'hidx_u_lt = u := List.getElem_idxOf hidx_u_lt
      have hidx_u_pos : 1 ≤ idx_u := by
        by_contra h0
        have heq0 : idx_u = 0 := by omega
        have : rot[idx_u]'hidx_u_lt = rot[0]'(by omega) := by congr 1
        rw [hrot_u, hrot0] at this
        exact hu_ne_y₀ this
      have hLS_ex :
          ∃ L_S : List W, SimplePath G L_S ∧ (c + 1) / 2 + 1 ≤ L_S.length ∧
            (∀ hne, L_S.head hne = u) ∧ (∀ hne, L_S.getLast hne = y₀) ∧
            (∀ z ∈ L_S, z ∈ C_set) := by
        by_cases harc : (c + 1) / 2 ≤ idx_u
        · -- Reverse prefix `(rot.take (idx_u + 1)).reverse` (`length = idx_u + 1`)!
          let arc1 := (rot.take (idx_u + 1)).reverse
          have htk : SimplePath G (rot.take (idx_u + 1)) := hrot_path.take (by omega)
          have harc1 : SimplePath G arc1 := htk.reverse
          have hlen1 : arc1.length = idx_u + 1 := by simp [arc1]; omega
          refine ⟨arc1, harc1, by omega, ?_, ?_, ?_⟩
          · intro _
            rw [List.head_reverse, List.getLast_eq_getElem]
            have htk_l : (rot.take (idx_u + 1)).length - 1 = idx_u := by simp; omega
            have h1 : (rot.take (idx_u + 1))[(rot.take (idx_u + 1)).length - 1]'(by simp; omega) =
                (rot.take (idx_u + 1))[idx_u]'(by simp; omega) := by congr 1
            rw [h1, List.getElem_take]
            exact hrot_u
          · intro _
            rw [List.getLast_reverse, List.head_eq_getElem]
            simp [hrot0]
          · intro z hz
            rw [List.mem_reverse] at hz
            exact hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_take hz)
        · -- Suffix `(rot.drop idx_u) ++ [y₀]` (`length = c - idx_u + 1 ≥ (c + 1) / 2 + 1`)!
          let dr := rot.drop idx_u
          have hdr : SimplePath G dr := hrot_path.drop hidx_u_lt
          have hy₀_not_dr : y₀ ∉ dr := by
            intro hmem
            rcases List.mem_iff_getElem.1 hmem with ⟨t, ht, hget⟩
            have h1 : dr[t]'ht = rot[idx_u + t]'(by simp [dr] at ht; omega) := by simp [dr]
            rw [h1, ← hrot0] at hget
            have := (List.Nodup.getElem_inj_iff hrot.nodup (i := idx_u + t) (j := 0)
              (hi := by simp [dr] at ht; omega) (hj := by omega)).1 hget
            omega
          have hdisj_dr : dr.Disjoint [y₀] := by
            rw [List.disjoint_left]; intro z hzd hzy
            simp only [List.mem_singleton] at hzy; subst hzy; exact hy₀_not_dr hzd
          have hadj_dr : G.Adj (dr.getLast hdr.nonempty) y₀ := by
            have h1 : dr.getLast hdr.nonempty = rot.getLast hrot.nonempty :=
              List.getLast_drop hdr.nonempty
            have h2 : rot.head hrot.nonempty = y₀ := by rw [List.head_eq_getElem, hrot0]
            rw [h1, ← h2]
            exact hrot.close hrot.nonempty
          let arc2 := dr ++ [y₀]
          have harc2 : SimplePath G arc2 :=
            hdr.append_adj (SimplePath.singleton G y₀) hdisj_dr (by simpa using hadj_dr)
          have hlen2 : arc2.length = c - idx_u + 1 := by simp [arc2, dr, hrot_len]
          refine ⟨arc2, harc2, by omega, ?_, ?_, ?_⟩
          · intro _
            rw [List.head_append_of_ne_nil hdr.nonempty, List.head_eq_getElem]
            simp [dr, hrot_u]
          · intro _; simp [arc2]
          · intro z hz
            rw [List.mem_append, List.mem_singleton] at hz
            rcases hz with hzd | rfl
            · exact hrot_set ▸ List.mem_toFinset.2 (List.mem_of_mem_drop hzd)
            · exact hy₀_C
      obtain ⟨L_S, hLS, hLS_len, hLS_h, hLS_l, hLS_sub⟩ := hLS_ex

      -- Piece 2 (`L_T`): path inside `T_Q := {Q[k] | i₀ ≤ k ≤ s}` from `Q[i₀]` to `Q[β]` of length `≥ B_Q.card + 1`!
      let T_Q : Finset W := (Finset.Icc i₀ s).image
        (fun k => if hk : k < Q.length then Q[k]'hk else y₀)
      have hmem_TQ : ∀ z, z ∈ T_Q ↔ ∃ k : ℕ, ∃ hk : k < Q.length, i₀ ≤ k ∧ Q[k]'hk = z := by
        intro z
        simp only [T_Q, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨k, ⟨hik, hks⟩, hif⟩
          have hk : k < Q.length := by omega
          exact ⟨k, hk, hik, by simpa [hk] using hif⟩
        · rintro ⟨k, hk, hik, rfl⟩
          exact ⟨k, ⟨hik, by omega⟩, by simp [hk]⟩
      have hCT_disj : Disjoint C_set T_Q := by
        rw [Finset.disjoint_left]
        intro z hzC hzT
        rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
        exact hQC_disj k hk (by omega) hzC
      have hLT_ex :
          ∃ L_T : List W, SimplePath G L_T ∧ B_Q.card + 1 ≤ L_T.length ∧
            (∀ hne, L_T.head hne = Q[i₀]'(by omega)) ∧
            (∀ hne, L_T.getLast hne = Q[β]'hβ_lt) ∧
            (∀ z ∈ L_T, z ∈ T_Q) := by
        by_cases hβs : β = s
        · subst hβs
          obtain ⟨hsl, hsl_len, hsl_h, hsl_l, hsl_m⟩ :=
            simplePath_slice (G := G) hQ (by omega : i₀ ≤ s) (by omega)
          refine ⟨(Q.drop i₀).take (s - i₀ + 1), hsl, by omega, hsl_h, hsl_l, ?_⟩
          intro z hz
          rcases (hsl_m z).1 hz with ⟨k, hk, hik, _, rfl⟩
          exact (hmem_TQ _).2 ⟨k, hk, hik, rfl⟩
        · let B_lo := B_Q.filter (· < β)
          have hi₀_lo : i₀ ∈ B_lo := Finset.mem_filter.2 ⟨hi₀_mem, hi₀_β⟩
          let j_max := B_lo.max' ⟨i₀, hi₀_lo⟩
          have hjm_lo : j_max ∈ B_lo := Finset.max'_mem B_lo ⟨i₀, hi₀_lo⟩
          have hjm_B : j_max ∈ B_Q := (Finset.mem_filter.1 hjm_lo).1
          have hjm_β : j_max < β := (Finset.mem_filter.1 hjm_lo).2
          have hi₀_jm : i₀ ≤ j_max := Finset.min'_le B_Q j_max hjm_B
          rcases (hBQ_mem j_max).1 hjm_B with ⟨_, _, hjm_lt, hadj_jm⟩
          obtain ⟨hp1, _, hp1_h, hp1_l, hp1_m⟩ :=
            simplePath_slice (G := G) hQ hi₀_jm hjm_lt
          obtain ⟨hp2, _, hp2_h, hp2_l, hp2_m⟩ :=
            simplePath_slice (G := G) hQ (by omega : β ≤ s) (by omega)
          let t1 := (Q.drop i₀).take (j_max - i₀ + 1)
          let t2 := ((Q.drop β).take (s - β + 1)).reverse
          have ht2 : SimplePath G t2 := hp2.reverse
          have hdisj_12 : t1.Disjoint t2 := by
            rw [List.disjoint_left]
            intro z hz1 hz2
            rw [List.mem_reverse] at hz2
            rcases (hp1_m z).1 hz1 with ⟨k₁, hk₁, _, hk₁j, rfl⟩
            rcases (hp2_m _).1 hz2 with ⟨k₂, hk₂, hβk₂, _, heq⟩
            have := (List.Nodup.getElem_inj_iff hQ.nodup (i := k₁) (j := k₂) (hi := hk₁) (hj := hk₂)).1 heq.symm
            omega
          have hadj_12 : G.Adj (t1.getLast hp1.nonempty) (t2.head ht2.nonempty) := by
            rw [hp1_l hp1.nonempty, List.head_reverse, hp2_l hp2.nonempty]
            exact hadj_jm.symm
          let L_T := t1 ++ t2
          have hLT : SimplePath G L_T := hp1.append_adj ht2 hdisj_12 hadj_12
          have hcard_bound : B_Q.card + 1 ≤ L_T.length := by
            let idxSet : Finset ℕ := insert s B_Q
            have hs_not : s ∉ B_Q := fun h => by have := ((hBQ_mem s).1 h).2.1; omega
            have hidx_card : idxSet.card = B_Q.card + 1 := Finset.card_insert_of_notMem hs_not
            let fQ : ℕ → W := fun r => if hr : r < Q.length then Q[r]'hr else y₀
            have hinj_on : Set.InjOn fQ (idxSet : Set ℕ) := by
              intro r₁ hr₁ r₂ hr₂ heq
              have h1 : r₁ < Q.length := by
                rcases Finset.mem_insert.1 hr₁ with rfl | hB
                · omega
                · have := ((hBQ_mem r₁).1 hB).2.1; omega
              have h2 : r₂ < Q.length := by
                rcases Finset.mem_insert.1 hr₂ with rfl | hB
                · omega
                · have := ((hBQ_mem r₂).1 hB).2.1; omega
              simp only [fQ, h1, h2, ↓reduceDIte] at heq
              exact (List.Nodup.getElem_inj_iff hQ.nodup (i := r₁) (j := r₂) (hi := h1) (hj := h2)).1 heq
            have himg_sub : idxSet.image fQ ⊆ L_T.toFinset := by
              intro z hz
              rcases Finset.mem_image.1 hz with ⟨r, hr, rfl⟩
              rw [List.mem_toFinset, List.mem_append]
              rcases Finset.mem_insert.1 hr with rfl | hrB
              · right
                have hs_lt : s < Q.length := by omega
                simp only [fQ, hs_lt, ↓reduceDIte, t2, List.mem_reverse]
                exact (hp2_m _).2 ⟨s, hs_lt, by omega, le_rfl, rfl⟩
              · have hr_lt : r < Q.length := by have := ((hBQ_mem r).1 hrB).2.1; omega
                simp only [fQ, hr_lt, ↓reduceDIte]
                by_cases hrβ : β ≤ r
                · right
                  rw [List.mem_reverse]
                  exact (hp2_m _).2 ⟨r, hr_lt, hrβ, by omega, rfl⟩
                · left
                  have hrj : r ≤ j_max := Finset.le_max' B_lo r (Finset.mem_filter.2 ⟨hrB, by omega⟩)
                  have hir : i₀ ≤ r := Finset.min'_le B_Q r hrB
                  exact (hp1_m _).2 ⟨r, hr_lt, hir, hrj, rfl⟩
            rw [← hidx_card, ← Finset.card_image_of_injOn hinj_on, ← List.toFinset_card_of_nodup hLT.nodup]
            exact Finset.card_le_card himg_sub
          refine ⟨L_T, hLT, hcard_bound, ?_, ?_, ?_⟩
          · intro _; rw [List.head_append_of_ne_nil hp1.nonempty, hp1_h hp1.nonempty]
          · intro _; rw [List.getLast_append_of_ne_nil _ ht2.nonempty, List.getLast_reverse, hp2_h hp2.nonempty]
          · intro z hz
            rw [List.mem_append] at hz
            rcases hz with hz1 | hz2
            · rcases (hp1_m z).1 hz1 with ⟨k, hk, hik, _, rfl⟩
              exact (hmem_TQ _).2 ⟨k, hk, hik, rfl⟩
            · rw [List.mem_reverse] at hz2
              rcases (hp2_m z).1 hz2 with ⟨k, hk, hβk, _, rfl⟩
              exact (hmem_TQ _).2 ⟨k, hk, by omega, rfl⟩
      obtain ⟨L_T, hLT, hLT_len, hLT_h, hLT_l, hLT_sub⟩ := hLT_ex

      -- Assemble the four-piece cycle of length `≥ L_S.length + L_T.length ≥ c + 2 > c`!
      obtain ⟨cyc_new, hcyc_new, hcyc_new_len⟩ :=
        assemble_four_piece_cycle (G := G) hCT_disj hLS (by omega)
          (hLS_h hLS.nonempty) (hLS_l hLS.nonempty) hLS_sub
          hLT (by omega) (hLT_h hLT.nonempty) (hLT_l hLT.nonempty) hLT_sub
          hRb hRβ hR_disj hheads hRb_last hRβ_last hRb_C hRβ_C
          (fun z hz hzT => by
            rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
            have hki := hRb_Q k hk hik hz
            subst hki; rfl)
          (fun z hz hzT => by
            rcases (hmem_TQ z).1 hzT with ⟨k, hk, hik, rfl⟩
            have hkβ := hRβ_Q k hk hik hz
            subst hkβ; rfl)
      have hle_max := hmax _ hcyc_new.mem_cycleLengths
      omega

/-- Lifting a `SimpleCycle G cyc` to the induced subgraph `G.induce (cyc.toFinset : Set W)` yields
a Hamiltonian cycle of length `cyc.length`. -/
private theorem mem_cycleLengths_induce_toFinset {W : Type} [DecidableEq W]
    {G : SimpleGraph W} {cyc : List W} (hcyc : SimpleCycle G cyc) :
    cyc.length ∈ cycleLengths (G.induce (↑cyc.toFinset : Set W)) := by
  let S := cyc.toFinset
  have hin : ∀ x ∈ cyc, x ∈ S := fun x hx => List.mem_toFinset.2 hx
  let cycS : List ↥(S : Set W) := cyc.attach.map (fun ⟨x, hx⟩ => ⟨x, hin x hx⟩)
  have hmap : cycS.map Subtype.val = cyc := by simp [cycS, Function.comp_def]
  have hlen : cycS.length = cyc.length := by simp [cycS]
  have hnd : cycS.Nodup := List.Nodup.of_map Subtype.val (hmap ▸ hcyc.nodup)
  have hcycS : SimpleCycle (G.induce (S : Set W)) cycS := by
    refine ⟨by have := hcyc.three_le; omega, hnd, adjChain_of_getElem cycS fun i hi => ?_, fun _ => ?_⟩
    · have hi_c : i + 1 < cyc.length := by simpa [hlen] using hi
      change G.Adj (cycS[i]'(Nat.lt_of_succ_lt hi)).val (cycS[i + 1]'hi).val
      have h1 : (cycS[i]'(Nat.lt_of_succ_lt hi)).val = cyc[i]'(Nat.lt_of_succ_lt hi_c) := by simp [cycS]
      have h2 : (cycS[i + 1]'hi).val = cyc[i + 1]'hi_c := by simp [cycS]
      rw [h1, h2]
      exact hcyc.chain.getElem_adj i hi_c
    · rw [List.getLast_eq_getElem, List.head_eq_getElem]
      change G.Adj (cycS[cycS.length - 1]'(by have := hcyc.three_le; omega)).val
        (cycS[0]'(by have := hcyc.three_le; omega)).val
      have h1 : (cycS[cycS.length - 1]'(by have := hcyc.three_le; omega)).val =
          cyc[cyc.length - 1]'(by have := hcyc.three_le; omega) := by simp [cycS, hlen]
      have h2 : (cycS[0]'(by have := hcyc.three_le; omega)).val =
          cyc[0]'(by have := hcyc.three_le; omega) := by simp [cycS]
      rw [h1, h2, ← List.getLast_eq_getElem hcyc.nonempty, ← List.head_eq_getElem hcyc.nonempty]
      exact hcyc.close hcyc.nonempty
  rw [← hlen]
  exact hcycS.mem_cycleLengths

/--
**Woodall's Pancyclic-Range Theorem (1972):**
For all `k, n : ℕ` with `2 * k + 3 ≤ n`, every `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card` contains cycles of every length `l` with `3 ≤ l ≤ n - k`.
-/
theorem woodall_pancyclic_main {k n : ℕ} (hn : 2 * k + 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : edgeThreshold n k ≤ G.edgeFinset.card)
    {l : ℕ} (hl3 : 3 ≤ l) (hl_hi : l ≤ n - k) :
    l ∈ cycleLengths G := by
  classical
  obtain ⟨c₀, hc₀_mem, hc₀_ge⟩ := circumference_ge_sub n k hn G hedge
  let S_cyc : Finset ℕ := (Finset.Icc 3 n).filter (· ∈ cycleLengths G)
  have hc₀_in : c₀ ∈ S_cyc := by
    rcases (mem_cycleLengths_iff_exists_simpleCycle G c₀).1 hc₀_mem with ⟨cyc₀, hcyc₀, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcyc₀.three_le,
      by simpa using hcyc₀.nodup.length_le_card⟩, hc₀_mem⟩
  let c := S_cyc.max' ⟨c₀, hc₀_in⟩
  have hc_in : c ∈ S_cyc := Finset.max'_mem S_cyc ⟨c₀, hc₀_in⟩
  have hc_bounds : 3 ≤ c ∧ c ≤ n := Finset.mem_Icc.1 (Finset.mem_filter.1 hc_in).1
  have hc_mem : c ∈ cycleLengths G := (Finset.mem_filter.1 hc_in).2
  have hc_ge : n - k ≤ c := le_trans hc₀_ge (Finset.le_max' S_cyc c₀ hc₀_in)
  have hmax : ∀ m ∈ cycleLengths G, m ≤ c := by
    intro m hm
    rcases (mem_cycleLengths_iff_exists_simpleCycle G m).1 hm with ⟨cm, hcm, rfl⟩
    have hm_in : cm.length ∈ S_cyc :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcm.three_le,
        by simpa using hcm.nodup.length_le_card⟩, hm⟩
    exact Finset.le_max' S_cyc cm.length hm_in
  rcases (mem_cycleLengths_iff_exists_simpleCycle G c).1 hc_mem with ⟨cyc, hcyc, hclen⟩
  have hout := outside_cycle_edges_le (n - cyc.length) G hcyc
    (by simpa [hclen] using hmax) (by simp)
  rw [Fintype.card_fin, hclen] at hout
  have hdisc := four_mul_edgeThreshold_gt_bondy hn hc_bounds.2
  have h4_in : c * c < 4 * edgesIn G cyc.toFinset := by
    have h2nc : c ≤ 2 * n := by omega
    have h2 : c * (2 * n - c) = c * c + 2 * (c * (n - c)) := by
      zify [hc_bounds.2, h2nc]
      ring
    omega
  let HC := G.induce (↑cyc.toFinset : Set (Fin n))
  have hcard_HC : Fintype.card ↥(↑cyc.toFinset : Set (Fin n)) = c :=
    (Fintype.card_coe cyc.toFinset).trans ((List.toFinset_card_of_nodup hcyc.nodup).trans hclen)
  have hc_HC : c ∈ cycleLengths HC := by
    rw [← hclen]
    exact mem_cycleLengths_induce_toFinset hcyc
  have hedges_HC : c * c < 4 * HC.edgeFinset.card := by
    let inst₀ : Fintype HC.edgeSet := inferInstance
    have heq_ef : ∀ (i : Fintype HC.edgeSet),
        (@edgeFinset _ HC i).card = (@edgeFinset _ HC inst₀).card := fun _ => by
      congr 2; exact Subsingleton.elim _ _
    unfold edgesIn at h4_in
    dsimp only [HC] at inst₀ heq_ef ⊢
    simp only [heq_ef] at h4_in ⊢
    exact h4_in
  have hl_HC : l ∈ cycleLengths HC :=
    hamiltonian_pancyclic hcard_HC hc_HC hedges_HC hl3 (le_trans hl_hi hc_ge)
  exact cycleLengths_subset_of_injective Subtype.val Subtype.coe_injective (fun h => h) hl_HC

/--
**Erdős Problem #1012 (Erdős 1962 / Woodall 1972):**
For all `k : ℕ`, `n ≥ 1`, and `G : SimpleGraph (Fin n)` with
`edgeThreshold n k ≤ G.edgeFinset.card`, `n - k ∈ cycleLengths G`.
-/
theorem erdos_1012_main (k n : ℕ) (_hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedge : edgeThreshold n k ≤ G.edgeFinset.card) :
    n - k ∈ cycleLengths G := by
  by_cases h1 : n ≤ k + 2
  · exfalso
    have hmax_e : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using card_edgeFinset_le_card_choose_two (G := G)
    have hgt := edgeThreshold_gt_choose_two_of_le h1
    omega
  · by_cases h2 : n ≤ 2 * k + 2
    · obtain ⟨hn', hl3, hl_hi, heq_th⟩ := edgeThreshold_duality (by omega) h2
      exact woodall_pancyclic_main hn' G (by rwa [heq_th]) hl3 hl_hi
    · exact woodall_pancyclic_main (by omega) G hedge (by omega) le_rfl

end Erdos1012Proofs

end
end

/-! ### Upstream module `Erdos1012Proofs.lean` -/

/-! ### Upstream module `Solution.lean` -/

section
set_option autoImplicit false
/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Erdős Problem 1012 (`JSP-000842`): Edge Thresholds Forcing Long Cycles and Pancyclic Ranges (`Solution.lean`)

Discharges every theorem in `Challenge.lean` (`Erdos1012.erdos_1012.variants.woodall_pancyclic`,
`Erdos1012.erdos_1012`, `Erdos1012.erdos_1012.variants.ore`, `Erdos1012.erdos_1012.variants.bondy`,
and `Erdos1012.erdos_1012.variants.sharpness`) unconditionally in Lean `v4.36.0` over stock Mathlib
with verbatim public definitions (`SimpleGraph.cycleLengths` and `Erdos1012.edgeThreshold`).
-/

open _root_.SimpleGraph in
/-- `G.cycleLengths` is the set of lengths of the cycles in `G` (matching
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` verbatim). -/
def _root_.SimpleGraph.cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- The Erdős–Ore–Bondy–Woodall extremal edge threshold
`binom(n - k - 1, 2) + binom(k + 2, 2) + 1`. -/
def edgeThreshold (n k : ℕ) : ℕ :=
  (n - k - 1).choose 2 + (k + 2).choose 2 + 1

/--
**Complete Resolution of Erdős Problem 1012 (`JSP-000842`, `f(k) = 1`):**
For every `k ≥ 0`, every `n ≥ 1`, and every simple graph `G` on `n` vertices with at least
`binom(n - k - 1, 2) + binom(k + 2, 2) + 1` edges, `G` contains a cycle on `n - k` vertices
(vacuously for `n ≤ k + 2` where the threshold exceeds `binom(n, 2)`, via the `k' = n - k - 3`
duality from Woodall's theorem for `k + 3 ≤ n ≤ 2k + 2`, and directly for `n ≥ 2k + 3`).
-/
theorem erdos_1012 :
    ∀ (k n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        n - k ∈ G.cycleLengths :=
  Erdos1012Proofs.erdos_1012_main

end

#print axioms erdos_1012
-- 'Erdos1012.erdos_1012' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1012
