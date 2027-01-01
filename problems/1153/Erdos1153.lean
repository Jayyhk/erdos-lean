import Mathlib

namespace Erdos1153

/-
# Erdős Problem 1153

For $x_1,\ldots,x_n\in [-1,1]$ let
\[l_k(x)=\frac{\prod_{i\neq k}(x-x_i)}{\prod_{i\neq k}(x_k-x_i)},\]
which are such that $l_k(x_k)=1$ and $l_k(x_i)=0$ for $i\neq k$. Let
\[\lambda(x)=\sum_k \lvert l_k(x)\rvert.\]
Is it true that, for any fixed $-1\leq a<b\leq 1$,
\[\max_{x\in [a,b]}\lambda(x)> \left(\frac{2}{\pi}-o(1)\right)\log n?\]

The answer is **yes**, as Tao proved. `erdos_1153` proves it.

Formalised by Ethan Yang in `ethn-y/erdos-1153-lean` (`Solution.lean`); the 67 modules forming its
import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The final theorem `erdos_1153` restates upstream's `result`. No mathematical content is
changed.

Declarations that `erdos_1153` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos1153/Statement.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The statement of Erdős problem 1153

This file gives an independent, literal formalization of the problem.  A
`NodeFamily n` consists of exactly `n` pairwise distinct real interpolation
nodes in `[-1, 1]`.  The Lagrange fundamental functions and their associated
Lebesgue function are exposed below before the asymptotic target is stated.

The informal expression `o(1)` is represented by an epsilon/eventual
quantifier.  Its threshold may depend on the fixed interval and on epsilon,
but is chosen before the node family, so the assertion is uniform over all
node configurations.
-/

section

open _root_.Polynomial

noncomputable section

/-- An injectively enumerated family of exactly `n` nodes in `[-1, 1]`. -/
structure NodeFamily (n : ℕ) where
  point : Fin n → ℝ
  injective : Function.Injective point
  mem_Icc : ∀ i, point i ∈ Set.Icc (-1 : ℝ) 1

/-- The `k`th Lagrange fundamental polynomial for `nodes`. -/
def lagrangeBasis {n : ℕ} (nodes : NodeFamily n) (k : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ nodes.point k

/-- The source formula for the `k`th Lagrange fundamental function:

`∏ i ≠ k, (t - xᵢ) / (xₖ - xᵢ)`.
-/
def lagrangeFundamental {n : ℕ} (nodes : NodeFamily n) (k : Fin n)
    (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.erase k,
    (t - nodes.point i) / (nodes.point k - nodes.point i)

/-- `lagrangeBasis` is visibly the product of its normalized linear factors. -/
lemma lagrangeBasis_eq_product {n : ℕ} (nodes : NodeFamily n) (k : Fin n) :
    lagrangeBasis nodes k =
      ∏ i ∈ Finset.univ.erase k,
        (Polynomial.X - Polynomial.C (nodes.point i)) *
          Polynomial.C (nodes.point k - nodes.point i)⁻¹ := by
  classical
  simp only [lagrangeBasis, Lagrange.basis, Lagrange.basisDivisor]
  apply Finset.prod_congr rfl
  intro i _
  exact mul_comm _ _

/-- Evaluating the polynomial gives the literal fundamental-function formula. -/
lemma lagrangeBasis_eval {n : ℕ} (nodes : NodeFamily n) (k : Fin n) (t : ℝ) :
    (lagrangeBasis nodes k).eval t = lagrangeFundamental nodes k t := by
  classical
  rw [lagrangeBasis_eq_product]
  simp only [lagrangeFundamental, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

/-- A fundamental function is one at its own node. -/
@[simp]
lemma lagrangeBasis_eval_self {n : ℕ} (nodes : NodeFamily n) (k : Fin n) :
    (lagrangeBasis nodes k).eval (nodes.point k) = 1 := by
  simpa only [lagrangeBasis] using
    (Lagrange.eval_basis_self nodes.injective.injOn (Finset.mem_univ k))

/-- A fundamental function vanishes at every other node. -/
@[simp]
lemma lagrangeBasis_eval_of_ne {n : ℕ} (nodes : NodeFamily n) {j k : Fin n}
    (hjk : j ≠ k) :
    (lagrangeBasis nodes k).eval (nodes.point j) = 0 := by
  simpa only [lagrangeBasis] using
    (Lagrange.eval_basis_of_ne (s := Finset.univ) (v := nodes.point)
      (i := k) (j := j) hjk.symm (Finset.mem_univ j))

/-- The Lebesgue function associated to a node family. -/
def lebesgueFunction {n : ℕ} (nodes : NodeFamily n) (t : ℝ) : ℝ :=
  ∑ k : Fin n, |lagrangeFundamental nodes k t|

/-- Every Lagrange fundamental function is continuous. -/
lemma continuous_lagrangeFundamental {n : ℕ} (nodes : NodeFamily n) (k : Fin n) :
    Continuous (lagrangeFundamental nodes k) := by
  exact (lagrangeBasis nodes k).continuous.congr fun t => lagrangeBasis_eval nodes k t

/-- A finite sum of absolute values of fundamental functions is continuous. -/
lemma continuous_lebesgueFunction {n : ℕ} (nodes : NodeFamily n) :
    Continuous (lebesgueFunction nodes) := by
  classical
  exact continuous_finsetSum Finset.univ fun k _ =>
    (continuous_lagrangeFundamental nodes k).abs

/-- The supremum of the Lebesgue function on the closed interval `[a, b]`.
For the nonempty intervals used in `Target`, continuity makes this supremum a
maximum; using `sSup` keeps the statement independent of a chosen maximizer. -/
def lebesgueOn {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) : ℝ :=
  sSup (lebesgueFunction nodes '' Set.Icc a b)

/-- On a nonempty closed interval, `lebesgueOn` is attained by the Lebesgue
function and is an upper bound for every other value on that interval. -/
lemma exists_lebesgueOn_eq_and_ge {n : ℕ} (nodes : NodeFamily n) {a b : ℝ}
    (hab : a ≤ b) :
    ∃ t ∈ Set.Icc a b,
      lebesgueOn nodes a b = lebesgueFunction nodes t ∧
        ∀ u ∈ Set.Icc a b, lebesgueFunction nodes u ≤ lebesgueFunction nodes t := by
  simpa only [lebesgueOn] using
    (isCompact_Icc.exists_sSup_image_eq_and_ge (Set.nonempty_Icc.mpr hab)
      (continuous_lebesgueFunction nodes).continuousOn)

/-- The exact epsilon/eventual reading of Erdős problem 1153.

For every fixed nondegenerate `[a,b] ⊆ [-1,1]` and every positive `ε`, one
threshold works simultaneously for every sufficiently large cardinality and
every choice of distinct nodes.  The cast in `Real.log (n : ℝ)` makes explicit
that `n` is the cardinality of the indexing type `Fin n`.
-/
def Target : Prop :=
  ∀ a b : ℝ,
    -1 ≤ a → a < b → b ≤ 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 2 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ nodes : NodeFamily n,
          ∃ t ∈ Set.Icc a b,
            (2 / Real.pi - ε) * Real.log (n : ℝ) < lebesgueFunction nodes t

end

end

end

/-! ### Upstream module `Erdos1153/Basic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Basic facts about the Erdős 1153 interpolation objects

This module develops elementary consequences of the frozen statement
interface.  It does not introduce a second representation of nodes or of the
Lagrange and Lebesgue functions.
-/

noncomputable section

/-- Two node families with the same enumerating function are equal; the
remaining fields are propositions. -/
@[ext]
lemma NodeFamily.ext {n : ℕ} {x y : NodeFamily n} (h : x.point = y.point) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Distinct indices in a node family have distinct values. -/
lemma NodeFamily.point_ne {n : ℕ} (nodes : NodeFamily n) {i j : Fin n}
    (hij : i ≠ j) : nodes.point i ≠ nodes.point j :=
  fun h => hij (nodes.injective h)

/-- A Lagrange fundamental polynomial has exactly the expected natural
degree.  The presence of `k : Fin n` already implies `0 < n`. -/
lemma natDegree_lagrangeBasis {n : ℕ} (nodes : NodeFamily n) (k : Fin n) :
    (lagrangeBasis nodes k).natDegree = n - 1 := by
  simpa only [lagrangeBasis, Finset.card_univ, Fintype.card_fin] using
    (Lagrange.natDegree_basis nodes.injective.injOn (Finset.mem_univ k))

/-- Degree bound used by interpolation and uniqueness arguments. -/
lemma natDegree_lagrangeBasis_le {n : ℕ} (nodes : NodeFamily n) (k : Fin n) :
    (lagrangeBasis nodes k).natDegree ≤ n - 1 :=
  (natDegree_lagrangeBasis nodes k).le

end

end

/-! ### Upstream module `Erdos1153/NodeOrder.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Ordering and reindexing node families

The public `NodeFamily` remains permutation invariant.  This module supplies
an internal strictly increasing representation, together with checked
transport lemmas showing that Lagrange and Lebesgue data do not depend on the
enumeration.
-/

noncomputable section

namespace NodeFamily

/-- Reindex a node family by a permutation of `Fin n`. -/
def reindex {n : ℕ} (nodes : NodeFamily n) (e : Equiv.Perm (Fin n)) : NodeFamily n where
  point := nodes.point ∘ e
  injective := nodes.injective.comp e.injective
  mem_Icc i := nodes.mem_Icc (e i)

@[simp]
lemma reindex_point {n : ℕ} (nodes : NodeFamily n) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (nodes.reindex e).point i = nodes.point (e i) :=
  rfl

end NodeFamily

/-- Reindexing carries the fundamental function indexed by `k` to the
fundamental function indexed by `e k`. -/
lemma lagrangeFundamental_reindex {n : ℕ} (nodes : NodeFamily n)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (t : ℝ) :
    lagrangeFundamental (nodes.reindex e) k t =
      lagrangeFundamental nodes (e k) t := by
  classical
  simp only [lagrangeFundamental, NodeFamily.reindex_point]
  apply Finset.prod_equiv e
  · intro i
    simp
  · intro i _
    rfl

/-- The Lebesgue function is independent of the enumeration of its nodes. -/
lemma lebesgueFunction_reindex {n : ℕ} (nodes : NodeFamily n)
    (e : Equiv.Perm (Fin n)) (t : ℝ) :
    lebesgueFunction (nodes.reindex e) t = lebesgueFunction nodes t := by
  simp only [lebesgueFunction, lagrangeFundamental_reindex]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The interval supremum of the Lebesgue function is permutation invariant. -/
lemma lebesgueOn_reindex {n : ℕ} (nodes : NodeFamily n)
    (e : Equiv.Perm (Fin n)) (a b : ℝ) :
    lebesgueOn (nodes.reindex e) a b = lebesgueOn nodes a b := by
  simp only [lebesgueOn, lebesgueFunction_reindex]

/-- An internally ordered node family.  The public theorem will obtain this
from an arbitrary `NodeFamily` by the canonical sorting construction below. -/
structure OrderedNodes (n : ℕ) extends NodeFamily n where
  strictMono : StrictMono point

namespace OrderedNodes

/-- Earlier indices of an ordered family give strictly smaller nodes. -/
lemma point_lt {n : ℕ} (nodes : OrderedNodes n) {i j : Fin n} (hij : i < j) :
    nodes.point i < nodes.point j :=
  nodes.strictMono hij

/-- Every ordered node retains the lower endpoint bound. -/
lemma neg_one_le {n : ℕ} (nodes : OrderedNodes n) (i : Fin n) :
    (-1 : ℝ) ≤ nodes.point i :=
  (nodes.mem_Icc i).1

/-- Every ordered node retains the upper endpoint bound. -/
lemma le_one {n : ℕ} (nodes : OrderedNodes n) (i : Fin n) :
    nodes.point i ≤ (1 : ℝ) :=
  (nodes.mem_Icc i).2

end OrderedNodes

namespace NodeFamily

/-- The finite set underlying a node family. -/
def nodeFinset {n : ℕ} (nodes : NodeFamily n) : Finset ℝ :=
  Finset.univ.image nodes.point

@[simp]
lemma mem_nodeFinset {n : ℕ} (nodes : NodeFamily n) (x : ℝ) :
    x ∈ nodes.nodeFinset ↔ ∃ i : Fin n, nodes.point i = x := by
  simp [nodeFinset]

/-- Injectivity ensures that the set of nodes has cardinality exactly `n`. -/
@[simp]
lemma card_nodeFinset {n : ℕ} (nodes : NodeFamily n) : nodes.nodeFinset.card = n := by
  classical
  rw [nodeFinset, Finset.card_image_of_injOn nodes.injective.injOn,
    Finset.card_univ, Fintype.card_fin]

/-- The increasing enumeration of the underlying finite set of nodes. -/
def sortedPoint {n : ℕ} (nodes : NodeFamily n) : Fin n ↪o ℝ :=
  nodes.nodeFinset.orderEmbOfFin (card_nodeFinset nodes)

@[simp]
lemma sortedPoint_mem_nodeFinset {n : ℕ} (nodes : NodeFamily n) (i : Fin n) :
    nodes.sortedPoint i ∈ nodes.nodeFinset :=
  Finset.orderEmbOfFin_mem _ _ _

/-- Canonically sort an arbitrary node family into a strictly increasing one. -/
def sorted {n : ℕ} (nodes : NodeFamily n) : OrderedNodes n where
  point := nodes.sortedPoint
  injective := nodes.sortedPoint.injective
  mem_Icc i := by
    rcases (mem_nodeFinset nodes (nodes.sortedPoint i)).mp
      (sortedPoint_mem_nodeFinset nodes i) with ⟨j, hj⟩
    rw [← hj]
    exact nodes.mem_Icc j
  strictMono := nodes.sortedPoint.strictMono

/-- The original enumeration is equivalent to its finite range. -/
def rangeEquiv {n : ℕ} (nodes : NodeFamily n) : Fin n ≃ ↥nodes.nodeFinset :=
  Equiv.ofBijective
    (fun i => ⟨nodes.point i, (mem_nodeFinset nodes _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => nodes.injective (congrArg Subtype.val h), fun y => by
      rcases (mem_nodeFinset nodes y).mp y.property with ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The permutation which reads the original nodes in increasing order. -/
def sortingPerm {n : ℕ} (nodes : NodeFamily n) : Equiv.Perm (Fin n) :=
  nodes.nodeFinset.orderIsoOfFin (card_nodeFinset nodes) |>.toEquiv |>.trans
    nodes.rangeEquiv.symm

/-- Applying `sortingPerm` to the old enumeration gives the canonical sorted
enumeration pointwise. -/
lemma point_sortingPerm {n : ℕ} (nodes : NodeFamily n) (i : Fin n) :
    nodes.point (nodes.sortingPerm i) = nodes.sorted.point i := by
  exact congrArg Subtype.val
      (nodes.rangeEquiv.apply_symm_apply
        (nodes.nodeFinset.orderIsoOfFin (card_nodeFinset nodes) i))

/-- The canonical sorted family really is a reindexing, rather than a new set
of nodes. -/
lemma reindex_sortingPerm {n : ℕ} (nodes : NodeFamily n) :
    nodes.reindex nodes.sortingPerm = nodes.sorted.toNodeFamily := by
  apply NodeFamily.ext
  funext i
  exact point_sortingPerm nodes i

/-- Sorting preserves the full Lebesgue function. -/
lemma lebesgueFunction_sorted {n : ℕ} (nodes : NodeFamily n) (t : ℝ) :
    lebesgueFunction nodes.sorted.toNodeFamily t = lebesgueFunction nodes t := by
  rw [← reindex_sortingPerm nodes, lebesgueFunction_reindex]

/-- Sorting preserves every interval supremum of the Lebesgue function. -/
lemma lebesgueOn_sorted {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) :
    lebesgueOn nodes.sorted.toNodeFamily a b = lebesgueOn nodes a b := by
  rw [← reindex_sortingPerm nodes, lebesgueOn_reindex]

end NodeFamily

end

end

/-! ### Upstream module `Erdos1153/OrderedStatement.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Ordered form of the public Erdős 1153 statement

The proof architecture works with strictly increasing node families.  This
file records the exact ordered analogue of the frozen public `Target` and the
permutation-invariant transport back to arbitrary node enumerations.
-/

noncomputable section

/-- The exact ordered analogue of `Target`.

The interval, epsilon, and threshold quantifiers are unchanged; only the
uniform node-family quantifier is restricted to the canonical internal type
`OrderedNodes`.
-/
def OrderedTarget : Prop :=
  ∀ a b : ℝ,
    -1 ≤ a → a < b → b ≤ 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 2 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ nodes : OrderedNodes n,
          ∃ t ∈ Set.Icc a b,
            (2 / Real.pi - ε) * Real.log (n : ℝ) <
              lebesgueFunction nodes.toNodeFamily t

/-- Sorting transports the ordered statement to the frozen public target.

No quantitative loss occurs: sorting preserves the entire Lebesgue function
pointwise, and the threshold (including `2 ≤ N`) is reused verbatim.
-/
theorem target_of_orderedTarget (hordered : OrderedTarget) : Target := by
  intro a b ha hab hb ε hε
  obtain ⟨N, hN2, hN⟩ := hordered a b ha hab hb ε hε
  refine ⟨N, hN2, fun n hn nodes ↦ ?_⟩
  obtain ⟨t, ht, hlt⟩ := hN n hn nodes.sorted
  refine ⟨t, ht, ?_⟩
  rw [← nodes.lebesgueFunction_sorted t]
  exact hlt

end

end

/-! ### Upstream module `Erdos1153/Interpolation.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Lagrange interpolation and the Lebesgue inequality

Mathlib's checked `Lagrange.interpolate` operator is specialized here to the
frozen Erdős 1153 node representation.  The principal output is the
pointwise interpolation inequality with either an arbitrary common nodal
bound or the actual finite nodal maximum.
-/

section

open _root_.Polynomial

noncomputable section

/-- Every polynomial of degree below the number of nodes has its Lagrange
expansion. -/
lemma lagrangeExpansion {n : ℕ} (nodes : NodeFamily n) (p : ℝ[X])
    (hp : p.degree < n) :
    p = ∑ k : Fin n,
      Polynomial.C (p.eval (nodes.point k)) * lagrangeBasis nodes k := by
  have hp' : p.degree < (Finset.univ : Finset (Fin n)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hp
  simpa [lagrangeBasis] using
    (Lagrange.eq_interpolate (s := Finset.univ) nodes.injective.injOn hp')

/-- Pointwise form of the Lagrange expansion. -/
lemma eval_lagrangeExpansion {n : ℕ} (nodes : NodeFamily n) (p : ℝ[X])
    (hp : p.degree < n) (t : ℝ) :
    p.eval t = ∑ k : Fin n,
      p.eval (nodes.point k) * lagrangeFundamental nodes k t := by
  calc
    p.eval t =
        (∑ k : Fin n,
          Polynomial.C (p.eval (nodes.point k)) * lagrangeBasis nodes k).eval t :=
      congrArg (fun q : ℝ[X] => q.eval t) (lagrangeExpansion nodes p hp)
    _ = ∑ k : Fin n,
        p.eval (nodes.point k) * lagrangeFundamental nodes k t := by
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval]

/-- The fundamental interpolation inequality with an arbitrary common upper
bound for the absolute nodal values. -/
lemma abs_eval_le_mul_lebesgueFunction {n : ℕ} (nodes : NodeFamily n)
    (p : ℝ[X]) (hp : p.degree < n) (M t : ℝ)
    (hM : ∀ k : Fin n, |p.eval (nodes.point k)| ≤ M) :
    |p.eval t| ≤ M * lebesgueFunction nodes t := by
  rw [eval_lagrangeExpansion nodes p hp t]
  calc
    |∑ k : Fin n, p.eval (nodes.point k) * lagrangeFundamental nodes k t| ≤
        ∑ k : Fin n, |p.eval (nodes.point k) * lagrangeFundamental nodes k t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n,
        |p.eval (nodes.point k)| * |lagrangeFundamental nodes k t| := by
      simp only [abs_mul]
    _ ≤ ∑ k : Fin n, M * |lagrangeFundamental nodes k t| := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hM k) (abs_nonneg _)
    _ = M * lebesgueFunction nodes t := by
      rw [lebesgueFunction, Finset.mul_sum]

/-- In particular, nodal values bounded by one are controlled by the
Lebesgue function itself. -/
lemma abs_eval_le_lebesgueFunction {n : ℕ} (nodes : NodeFamily n)
    (p : ℝ[X]) (hp : p.degree < n) (t : ℝ)
    (hp_nodes : ∀ k : Fin n, |p.eval (nodes.point k)| ≤ 1) :
    |p.eval t| ≤ lebesgueFunction nodes t := by
  simpa only [one_mul] using
    abs_eval_le_mul_lebesgueFunction nodes p hp 1 t hp_nodes

end

end

end

/-! ### Upstream module `Erdos1153/CompactMax.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Compact-interval maximum conveniences

The frozen statement module already proves continuity, compact attainment,
and the strict-bound witness equivalence.  This file adds the order-theoretic
consequences and interpolation estimates that later proof modules consume.
-/

noncomputable section

/-- Every value on a nonempty closed interval is bounded by `lebesgueOn`. -/
lemma lebesgueFunction_le_lebesgueOn {n : ℕ} (nodes : NodeFamily n)
    {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc a b) :
    lebesgueFunction nodes t ≤ lebesgueOn nodes a b := by
  obtain ⟨u, hu, hsup, hmax⟩ := exists_lebesgueOn_eq_and_ge nodes hab
  rw [hsup]
  exact hmax t ht

/-- Enlarging a nonempty closed interval can only increase its Lebesgue
supremum. -/
lemma lebesgueOn_mono_Icc {n : ℕ} (nodes : NodeFamily n)
    {a b c d : ℝ} (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
    lebesgueOn nodes a b ≤ lebesgueOn nodes c d := by
  obtain ⟨t, ht, hsup, _⟩ := exists_lebesgueOn_eq_and_ge nodes hab
  rw [hsup]
  exact lebesgueFunction_le_lebesgueOn nodes (hca.trans (hab.trans hbd))
    ⟨hca.trans ht.1, ht.2.trans hbd⟩

end

end

/-! ### Upstream module `Erdos1153/Density/FixedInterval.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Polynomial growth from a fixed subinterval

This file proves the fixed-interval exponential growth estimate needed by the
damping argument.  The proof is elementary Lagrange interpolation at equally
spaced points; in particular it does not assume a Remez theorem.
-/

namespace Density

open _root_.Polynomial _root_.Finset _root_.Set

noncomputable section

/-- The `i`th of `d+1` equally spaced nodes in `[u,v]`.  This definition is
used only with `0 < d` and `i ≤ d`. -/
def equiNode (u v : ℝ) (d i : ℕ) : ℝ :=
  u + (v - u) * ((i : ℝ) / (d : ℝ))

lemma equiNode_sub_equiNode {u v : ℝ} {d i j : ℕ} (hd : 0 < d) :
    equiNode u v d i - equiNode u v d j =
      ((v - u) / d) * ((i : ℝ) - j) := by
  simp only [equiNode]
  field_simp
  ring

lemma equiNode_injOn {u v : ℝ} {d : ℕ} (hd : 0 < d) (huv : u < v) :
    Set.InjOn (equiNode u v d) (Finset.range (d + 1)) := by
  intro i _ j _ hij
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hscale : (v - u) / (d : ℝ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr huv.ne') hdR.ne'
  have hdiff : ((v - u) / d) * ((i : ℝ) - j) = 0 := by
    rw [← equiNode_sub_equiNode hd, hij, sub_self]
  have hcast : (i : ℝ) - j = 0 := by
    rcases mul_eq_zero.mp hdiff with hs | hij'
    · exact (hscale hs).elim
    · exact hij'
  have : (i : ℝ) = j := sub_eq_zero.mp hcast
  exact_mod_cast this

lemma equiNode_mem_Icc {u v : ℝ} {d i : ℕ} (hd : 0 < d)
    (huv : u ≤ v) (hi : i ≤ d) : equiNode u v d i ∈ Set.Icc u v := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hiR : (0 : ℝ) ≤ (i : ℝ) / d := div_nonneg (by positivity) hdR.le
  have hiOne : (i : ℝ) / d ≤ 1 := (div_le_one hdR).2 (by exact_mod_cast hi)
  constructor <;> simp only [equiNode]
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr huv) hiR)
  · nlinarith [mul_le_mul_of_nonneg_left hiOne (sub_nonneg.mpr huv)]

/-- The exact product of the integer spacings from the `i`th point of a
`d+1` point grid.  This is the factorial cancellation that keeps the
Lagrange estimate exponential rather than superexponential. -/
lemma prod_abs_cast_sub_eq_factorials {d i : ℕ} (hi : i ≤ d) :
    (∏ j ∈ (Finset.range (d + 1)).erase i, |(i : ℝ) - (j : ℝ)|) =
      (i.factorial : ℝ) * ((d - i).factorial : ℝ) := by
  have hunion : (Finset.range (d + 1)).erase i =
      Finset.range i ∪ Finset.Ioc i d := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ioc i d) := by
    exact Finset.disjoint_left.mpr fun j hjr hji =>
      (Nat.not_lt_of_ge (Finset.mem_Ioc.mp hji).1.le) (Finset.mem_range.mp hjr)
  have hleft : (∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)|) =
      (i.factorial : ℝ) := by
    calc
      (∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)|) =
          ∏ j ∈ Finset.range i, ((i - j : ℕ) : ℝ) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hji : j ≤ i := (Finset.mem_range.mp hj).le
            rw [abs_of_nonneg]
            · exact (Nat.cast_sub hji).symm
            · exact sub_nonneg.mpr (by exact_mod_cast hji)
      _ = ((∏ j ∈ Finset.range i, (i - j : ℕ)) : ℝ) := by
            exact_mod_cast rfl
      _ = (i.factorial : ℝ) := by
            norm_cast
            exact (Nat.descFactorial_eq_prod_range i i).symm.trans
              (Nat.descFactorial_self i)
  have hright : (∏ j ∈ Finset.Ioc i d, |(i : ℝ) - (j : ℝ)|) =
      ((d - i).factorial : ℝ) := by
    calc
      (∏ j ∈ Finset.Ioc i d, |(i : ℝ) - (j : ℝ)|) =
          ∏ j ∈ Finset.Ioc i d, ((j - i : ℕ) : ℝ) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hij : i ≤ j := (Finset.mem_Ioc.mp hj).1.le
            rw [abs_of_nonpos]
            · rw [Nat.cast_sub hij]
              ring
            · exact sub_nonpos.mpr (by exact_mod_cast hij)
      _ = ((∏ j ∈ Finset.Ioc i d, (j - i : ℕ)) : ℝ) := by
            exact_mod_cast rfl
      _ = ((d - i).factorial : ℝ) := by
            norm_cast
            rw [← Finset.Ico_add_one_add_one_eq_Ioc]
            rw [Finset.prod_Ico_eq_prod_range]
            have hcard : d + 1 - (i + 1) = d - i := by omega
            rw [hcard]
            calc
              (∏ k ∈ Finset.range (d - i), (i + 1 + k - i)) =
                  ∏ k ∈ Finset.range (d - i), (k + 1) := by
                    apply Finset.prod_congr rfl
                    intro k _
                    omega
              _ = (d - i).factorial := Finset.prod_range_add_one_eq_factorial _
  rw [hunion, Finset.prod_union hdisj, hleft, hright]

/-- The compact maximum of `|p|` on the closed interval `[u,v]`. -/
def polyMaxIcc (p : ℝ[X]) (u v : ℝ) : ℝ :=
  sSup ((fun x => |p.eval x|) '' Set.Icc u v)

/-- On a nonempty closed interval, `polyMaxIcc` is attained and dominates
every other value of `|p|` on that interval. -/
lemma exists_polyMaxIcc_eq_and_ge (p : ℝ[X]) {u v : ℝ} (huv : u ≤ v) :
    ∃ x ∈ Set.Icc u v,
      polyMaxIcc p u v = |p.eval x| ∧
        ∀ y ∈ Set.Icc u v, |p.eval y| ≤ |p.eval x| := by
  simpa only [polyMaxIcc] using
    (isCompact_Icc.exists_sSup_image_eq_and_ge (Set.nonempty_Icc.mpr huv)
      p.continuous.abs.continuousOn)

lemma abs_eval_le_polyMaxIcc (p : ℝ[X]) {u v x : ℝ} (huv : u ≤ v)
    (hx : x ∈ Set.Icc u v) : |p.eval x| ≤ polyMaxIcc p u v := by
  obtain ⟨z, hz, hmax, hge⟩ := exists_polyMaxIcc_eq_and_ge p huv
  rw [hmax]
  exact hge x hx

lemma polyMaxIcc_nonneg (p : ℝ[X]) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ polyMaxIcc p u v := by
  obtain ⟨x, hx, hmax, _⟩ := exists_polyMaxIcc_eq_and_ge p huv
  rw [hmax]
  positivity

/-- Evaluation of the `i`th Lagrange basis on the equispaced grid.  We keep
the source-transparent quotient product visible rather than hiding it behind
the polynomial API. -/
def equiBasisValue (u v : ℝ) (d i : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ (Finset.range (d + 1)).erase i,
    (t - equiNode u v d j) / (equiNode u v d i - equiNode u v d j)

lemma equiBasisValue_eq_eval_basis (u v : ℝ) (d i : ℕ) (t : ℝ) :
    equiBasisValue u v d i t =
      (Lagrange.basis (Finset.range (d + 1)) (equiNode u v d) i).eval t := by
  classical
  simp only [equiBasisValue, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- Lagrange interpolation of a degree-at-most-`d` polynomial on the
`d+1` equispaced points of `[u,v]`. -/
lemma eval_eq_sum_equiBasisValue {p : ℝ[X]} {u v t : ℝ} {d : ℕ}
    (hd : 0 < d) (huv : u < v) (hdeg : p.natDegree ≤ d) :
    p.eval t = ∑ i ∈ Finset.range (d + 1),
      p.eval (equiNode u v d i) * equiBasisValue u v d i t := by
  classical
  have hdegree : p.degree < (Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    calc
      p.degree ≤ (p.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ ≤ (d : WithBot ℕ) := by exact_mod_cast hdeg
      _ < ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self d
  have hp := Lagrange.eq_interpolate
    (s := Finset.range (d + 1)) (v := equiNode u v d) (f := p)
    (equiNode_injOn hd huv) hdegree
  have hpeval := congrArg (Polynomial.eval t) hp
  rw [hpeval]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _
  rw [equiBasisValue_eq_eval_basis]

lemma abs_sub_le_two_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |x - y| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Exact denominator size for the equispaced Lagrange basis. -/
lemma prod_abs_equiNode_sub_eq {u v : ℝ} {d i : ℕ} (hd : 0 < d)
    (huv : u < v) (hi : i ≤ d) :
    (∏ j ∈ (Finset.range (d + 1)).erase i,
      |equiNode u v d i - equiNode u v d j|) =
      ((v - u) / (d : ℝ)) ^ d *
        ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
  have himem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hscale : 0 < (v - u) / (d : ℝ) := div_pos (sub_pos.mpr huv) hdR
  calc
    (∏ j ∈ (Finset.range (d + 1)).erase i,
        |equiNode u v d i - equiNode u v d j|) =
        ∏ j ∈ (Finset.range (d + 1)).erase i,
          ((v - u) / (d : ℝ)) * |(i : ℝ) - (j : ℝ)| := by
            apply Finset.prod_congr rfl
            intro j _
            rw [equiNode_sub_equiNode hd, abs_mul, abs_of_pos hscale]
    _ = (∏ _j ∈ (Finset.range (d + 1)).erase i,
          ((v - u) / (d : ℝ))) *
        ∏ j ∈ (Finset.range (d + 1)).erase i, |(i : ℝ) - (j : ℝ)| := by
          rw [Finset.prod_mul_distrib]
    _ = ((v - u) / (d : ℝ)) ^ d *
        ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem himem,
            Finset.card_range, prod_abs_cast_sub_eq_factorials hi]
          simp

lemma abs_equiBasisValue_eq {u v t : ℝ} {d i : ℕ} (hd : 0 < d)
    (huv : u < v) (hi : i ≤ d) :
    |equiBasisValue u v d i t| =
      (∏ j ∈ (Finset.range (d + 1)).erase i,
        |t - equiNode u v d j|) /
      (((v - u) / (d : ℝ)) ^ d *
        ((i.factorial : ℝ) * ((d - i).factorial : ℝ))) := by
  simp only [equiBasisValue, abs_prod, abs_div, Finset.prod_div_distrib]
  rw [prod_abs_equiNode_sub_eq hd huv hi]

lemma prod_abs_sub_equiNode_le_two_pow {u v t : ℝ} {d i : ℕ}
    (hd : 0 < d) (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hi : i ≤ d) :
    (∏ j ∈ (Finset.range (d + 1)).erase i,
      |t - equiNode u v d j|) ≤ (2 : ℝ) ^ d := by
  have himem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  calc
    (∏ j ∈ (Finset.range (d + 1)).erase i,
        |t - equiNode u v d j|) ≤
        ∏ _j ∈ (Finset.range (d + 1)).erase i, (2 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro j _
            positivity
          · intro j hj
            have hjle : j ≤ d := Nat.le_of_lt_succ
              (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
            have hjJ := equiNode_mem_Icc hd huv.le hjle
            exact abs_sub_le_two_of_mem_Icc ht ⟨hu.trans hjJ.1, hjJ.2.trans hv⟩
    _ = (2 : ℝ) ^ d := by
      rw [Finset.prod_const, Finset.card_erase_of_mem himem, Finset.card_range]
      simp

lemma abs_equiBasisValue_le_factorial {u v t : ℝ} {d i : ℕ}
    (hd : 0 < d) (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hi : i ≤ d) :
    |equiBasisValue u v d i t| ≤
      (2 : ℝ) ^ d /
        (((v - u) / (d : ℝ)) ^ d *
          ((i.factorial : ℝ) * ((d - i).factorial : ℝ))) := by
  rw [abs_equiBasisValue_eq hd huv hi]
  apply div_le_div_of_nonneg_right
  · exact prod_abs_sub_equiNode_le_two_pow hd hu huv hv ht hi
  · have hscale : 0 < (v - u) / (d : ℝ) := by
      exact div_pos (sub_pos.mpr huv) (by exact_mod_cast hd)
    exact (mul_pos (pow_pos hscale d) (mul_pos (by positivity) (by positivity))).le

private lemma div_pow_factorial_cancel (q : ℝ) (hq : q ≠ 0) (d i : ℕ) :
    (2 : ℝ) ^ d /
        (q ^ d * ((i.factorial : ℝ) * ((d - i).factorial : ℝ))) =
      (((2 : ℝ) / q) ^ d / (d.factorial : ℝ)) *
        ((d.factorial : ℝ) /
          ((i.factorial : ℝ) * ((d - i).factorial : ℝ))) := by
  have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hfdi : ((d - i).factorial : ℝ) ≠ 0 := by positivity
  have hfd : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

/-- Each grid-basis value is controlled by its binomial coefficient. -/
lemma abs_equiBasisValue_le_choose {u v t : ℝ} {d i : ℕ}
    (hd : 0 < d) (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hi : i ≤ d) :
    |equiBasisValue u v d i t| ≤
      (((2 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)) *
        (d.choose i : ℝ) := by
  calc
    |equiBasisValue u v d i t| ≤
        (2 : ℝ) ^ d /
          (((v - u) / (d : ℝ)) ^ d *
            ((i.factorial : ℝ) * ((d - i).factorial : ℝ))) :=
      abs_equiBasisValue_le_factorial hd hu huv hv ht hi
    _ = (((2 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)) *
        (d.choose i : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have huv0 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
      have hfdi : ((d - i).factorial : ℝ) ≠ 0 := by positivity
      have hfd : (d.factorial : ℝ) ≠ 0 := by positivity
      let s : ℝ := (v - u) / (d : ℝ)
      have hs : s ≠ 0 := div_ne_zero huv0 hd0
      have hbase : (2 : ℝ) * d / (v - u) = 2 / s := by
        dsimp only [s]
        field_simp
      change (2 : ℝ) ^ d / (s ^ d * ((i.factorial : ℝ) *
          ((d - i).factorial : ℝ))) = _
      rw [hbase, Nat.cast_choose ℝ hi]
      exact div_pow_factorial_cancel s hs d i

/-- The explicit exponential base delivered by equispaced interpolation. -/
def fixedIntervalGrowthBase (u v : ℝ) : ℝ :=
  4 * Real.exp 1 / (v - u)

lemma pow_nat_div_factorial_le_exp (d : ℕ) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
  simpa using Real.pow_div_factorial_le_exp (x := (d : ℝ)) (by positivity) d

lemma scaled_pow_div_factorial_le_growthBase {u v : ℝ} (huv : u < v) (d : ℕ) :
    (((4 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)) ≤
      fixedIntervalGrowthBase u v ^ d := by
  have huv0 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have hfd : (d.factorial : ℝ) ≠ 0 := by positivity
  have hL : 0 < v - u := sub_pos.mpr huv
  have hnonneg : 0 ≤ ((4 : ℝ) / (v - u)) ^ d := by positivity
  calc
    (((4 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)) =
        ((4 : ℝ) / (v - u)) ^ d *
          ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
            field_simp
            ring
    _ ≤ ((4 : ℝ) / (v - u)) ^ d * Real.exp (d : ℝ) :=
      mul_le_mul_of_nonneg_left (pow_nat_div_factorial_le_exp d) hnonneg
    _ = fixedIntervalGrowthBase u v ^ d := by
      have hexp : Real.exp (d : ℝ) = Real.exp 1 ^ d := by
        simpa using (Real.exp_nat_mul (1 : ℝ) d)
      rw [hexp, ← mul_pow]
      congr 1
      simp only [fixedIntervalGrowthBase]
      field_simp

lemma sum_abs_equiBasisValue_le_growthBase {u v t : ℝ} {d : ℕ}
    (hd : 0 < d) (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ i ∈ Finset.range (d + 1), |equiBasisValue u v d i t|) ≤
      fixedIntervalGrowthBase u v ^ d := by
  let A : ℝ := ((2 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)
  calc
    (∑ i ∈ Finset.range (d + 1), |equiBasisValue u v d i t|) ≤
        ∑ i ∈ Finset.range (d + 1), A * (d.choose i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact abs_equiBasisValue_le_choose hd hu huv hv ht
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = A * (2 : ℝ) ^ d := by
      rw [← Finset.mul_sum]
      congr 1
      norm_cast
      exact Nat.sum_range_choose d
    _ = (((4 : ℝ) * d / (v - u)) ^ d / (d.factorial : ℝ)) := by
      dsimp only [A]
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      ring
    _ ≤ fixedIntervalGrowthBase u v ^ d :=
      scaled_pow_div_factorial_le_growthBase huv d

/-- Pointwise fixed-interval growth for a positive-degree polynomial.  The
right side uses the attained compact maximum on `[u,v]`. -/
lemma abs_eval_le_growthBase_pow_mul_polyMaxIcc_of_pos_natDegree
    {p : ℝ[X]} {u v t : ℝ} (hd : 0 < p.natDegree)
    (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval t| ≤ fixedIntervalGrowthBase u v ^ p.natDegree *
      polyMaxIcc p u v := by
  rw [eval_eq_sum_equiBasisValue hd huv le_rfl]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1),
        p.eval (equiNode u v p.natDegree i) *
          equiBasisValue u v p.natDegree i t| ≤
        ∑ i ∈ Finset.range (p.natDegree + 1),
          |p.eval (equiNode u v p.natDegree i) *
            equiBasisValue u v p.natDegree i t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
        |p.eval (equiNode u v p.natDegree i)| *
          |equiBasisValue u v p.natDegree i t| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
        polyMaxIcc p u v * |equiBasisValue u v p.natDegree i t| := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_right
          · apply abs_eval_le_polyMaxIcc p huv.le
            exact equiNode_mem_Icc hd huv.le
              (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          · positivity
    _ = polyMaxIcc p u v *
        ∑ i ∈ Finset.range (p.natDegree + 1),
          |equiBasisValue u v p.natDegree i t| := by
            rw [Finset.mul_sum]
    _ ≤ polyMaxIcc p u v * fixedIntervalGrowthBase u v ^ p.natDegree :=
      mul_le_mul_of_nonneg_left
        (sum_abs_equiBasisValue_le_growthBase hd hu huv hv ht)
        (polyMaxIcc_nonneg p huv.le)
    _ = fixedIntervalGrowthBase u v ^ p.natDegree * polyMaxIcc p u v :=
      mul_comm _ _

/-- Pointwise fixed-subinterval growth, including constant polynomials. -/
theorem abs_eval_le_growthBase_pow_mul_polyMaxIcc
    (p : ℝ[X]) {u v t : ℝ}
    (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval t| ≤ fixedIntervalGrowthBase u v ^ p.natDegree *
      polyMaxIcc p u v := by
  by_cases hd : p.natDegree = 0
  · have hlocal := abs_eval_le_polyMaxIcc p huv.le
      (x := u) (show u ∈ Set.Icc u v from ⟨le_rfl, huv.le⟩)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hlocal ⊢
    simpa [hd] using hlocal
  · exact abs_eval_le_growthBase_pow_mul_polyMaxIcc_of_pos_natDegree
      (Nat.pos_of_ne_zero hd) hu huv hv ht

end

end Density
end

/-! ### Upstream module `Erdos1153/Density/Damping.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The sparse-node damping polynomial

This module implements the explicit polynomial used in the sparse branch of
the fixed-interval argument.  All interval locations and damping constants
are concrete, so later asymptotic bookkeeping does not conceal a compactness
or separation choice.
-/

namespace Density

open _root_.Polynomial _root_.Finset _root_.Set

noncomputable section

/-! ## Explicit nested intervals -/

/-- Left endpoint of the central interval `J₀`. -/
def j0Left (a b : ℝ) : ℝ := (3 * a + b) / 4

/-- Right endpoint of the central interval `J₀`. -/
def j0Right (a b : ℝ) : ℝ := (a + 3 * b) / 4

/-- Left endpoint of the wider interval `J₁`. -/
def j1Left (a b : ℝ) : ℝ := (7 * a + b) / 8

/-- Right endpoint of the wider interval `J₁`. -/
def j1Right (a b : ℝ) : ℝ := (a + 7 * b) / 8

/-- The five endpoints are strictly nested whenever `a < b`. -/
lemma nested_interval_endpoints {a b : ℝ} (hab : a < b) :
    a < j1Left a b ∧ j1Left a b < j0Left a b ∧
      j0Left a b < j0Right a b ∧ j0Right a b < j1Right a b ∧
        j1Right a b < b := by
  simp only [j0Left, j0Right, j1Left, j1Right]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma j0_subset_j1 {a b : ℝ} (hab : a < b) :
    Set.Icc (j0Left a b) (j0Right a b) ⊆
      Set.Icc (j1Left a b) (j1Right a b) := by
  intro x hx
  exact ⟨(nested_interval_endpoints hab).2.1.le.trans hx.1,
    hx.2.trans (nested_interval_endpoints hab).2.2.2.1.le⟩

lemma j1_subset_Icc {a b : ℝ} (hab : a < b) :
    Set.Icc (j1Left a b) (j1Right a b) ⊆ Set.Icc a b := by
  intro x hx
  exact ⟨(nested_interval_endpoints hab).1.le.trans hx.1,
    hx.2.trans (nested_interval_endpoints hab).2.2.2.2.le⟩

lemma j0_subset_Icc {a b : ℝ} (hab : a < b) :
    Set.Icc (j0Left a b) (j0Right a b) ⊆ Set.Icc a b :=
  (j0_subset_j1 hab).trans (j1_subset_Icc hab)

/-- The separation from either endpoint of `J₀` to the corresponding
endpoint of `J₁` is exactly `(b-a)/8`. -/
lemma j0_j1_separation_left (a b : ℝ) :
    j0Left a b - j1Left a b = (b - a) / 8 := by
  simp only [j0Left, j1Left]
  ring

lemma j0_j1_separation_right (a b : ℝ) :
    j1Right a b - j0Right a b = (b - a) / 8 := by
  simp only [j0Right, j1Right]
  ring

/-! ## The product over nodes in `J₁` -/

/-- Indices of nodes lying in a closed interval. -/
def insideIndices {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => nodes.point i ∈ Set.Icc u v

@[simp]
lemma mem_insideIndices {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) (i : Fin n) :
    i ∈ insideIndices nodes u v ↔ nodes.point i ∈ Set.Icc u v := by
  simp [insideIndices]

lemma card_insideIndices_le {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) :
    (insideIndices nodes u v).card ≤ n := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

/-- Product of the linear factors belonging to the nodes in `[u,v]`. -/
def insidePolynomial {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) : ℝ[X] :=
  ∏ i ∈ insideIndices nodes u v, (Polynomial.X - Polynomial.C (nodes.point i))

lemma insidePolynomial_monic {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) :
    (insidePolynomial nodes u v).Monic := by
  exact Polynomial.monic_prod_X_sub_C nodes.point (insideIndices nodes u v)

lemma insidePolynomial_ne_zero {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) :
    insidePolynomial nodes u v ≠ 0 :=
  (insidePolynomial_monic nodes u v).ne_zero

@[simp]
lemma natDegree_insidePolynomial {n : ℕ} (nodes : NodeFamily n) (u v : ℝ) :
    (insidePolynomial nodes u v).natDegree = (insideIndices nodes u v).card := by
  simp only [insidePolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

/-- The product vanishes at every node used to construct it. -/
lemma insidePolynomial_eval_node_eq_zero {n : ℕ} (nodes : NodeFamily n)
    {u v : ℝ} {i : Fin n} (hi : i ∈ insideIndices nodes u v) :
    (insidePolynomial nodes u v).eval (nodes.point i) = 0 := by
  classical
  rw [insidePolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

/-- A nonzero real polynomial has a positive attained absolute maximum on a
nondegenerate compact interval. -/
lemma exists_positive_polyMaxIcc (p : ℝ[X]) (hp : p ≠ 0)
    {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Set.Icc u v,
      polyMaxIcc p u v = |p.eval x| ∧ p.eval x ≠ 0 ∧
        ∀ y ∈ Set.Icc u v, |p.eval y| ≤ |p.eval x| := by
  obtain ⟨x, hx, hmax, hge⟩ := exists_polyMaxIcc_eq_and_ge p huv.le
  have hex : ∃ y ∈ Set.Icc u v, p.eval y ≠ 0 := by
    by_contra h
    push Not at h
    have hinfinite : Set.Infinite {y : ℝ | p.IsRoot y} :=
      (Set.Icc_infinite huv).mono fun y hy => Polynomial.IsRoot.def.mpr (h y hy)
    exact hp (Polynomial.eq_zero_of_infinite_isRoot _ hinfinite)
  obtain ⟨y, hy, hyne⟩ := hex
  have hxne : p.eval x ≠ 0 := by
    intro hxzero
    have hypos : 0 < |p.eval y| := abs_pos.mpr hyne
    have hyle := hge y hy
    rw [hxzero, abs_zero] at hyle
    linarith
  exact ⟨x, hx, hmax, hxne, hge⟩

/-- The indices used in the sparse construction are precisely the nodes in
`J₁`. -/
def sparseIndices {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) : Finset (Fin n) :=
  insideIndices nodes (j1Left a b) (j1Right a b)

/-- The sparse-node product `Q`. -/
def sparsePolynomial {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) : ℝ[X] :=
  insidePolynomial nodes (j1Left a b) (j1Right a b)

@[simp]
lemma natDegree_sparsePolynomial {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) :
    (sparsePolynomial nodes a b).natDegree = (sparseIndices nodes a b).card := by
  simp only [sparsePolynomial, sparseIndices, natDegree_insidePolynomial]

lemma sparsePolynomial_eval_node_eq_zero {n : ℕ} (nodes : NodeFamily n)
    {a b : ℝ} {i : Fin n} (hi : i ∈ sparseIndices nodes a b) :
    (sparsePolynomial nodes a b).eval (nodes.point i) = 0 := by
  exact insidePolynomial_eval_node_eq_zero nodes hi

/-- The specialized positive-maximizer theorem used by damping. -/
lemma exists_sparsePolynomial_maximizer {n : ℕ} (nodes : NodeFamily n)
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Icc (j0Left a b) (j0Right a b),
      polyMaxIcc (sparsePolynomial nodes a b) (j0Left a b) (j0Right a b) =
          |(sparsePolynomial nodes a b).eval x| ∧
        (sparsePolynomial nodes a b).eval x ≠ 0 ∧
        ∀ y ∈ Set.Icc (j0Left a b) (j0Right a b),
          |(sparsePolynomial nodes a b).eval y| ≤
            |(sparsePolynomial nodes a b).eval x| := by
  exact exists_positive_polyMaxIcc (sparsePolynomial nodes a b)
    (insidePolynomial_ne_zero nodes (j1Left a b) (j1Right a b))
    (nested_interval_endpoints hab).2.2.1

/-! ## Uniform quadratic damping -/

/-- A fixed coefficient small enough to keep the damping factor nonnegative
on all of `[-1,1]`. -/
def dampingAlpha : ℝ := 1 / 8

/-- Uniform contraction bound outside `J₁`. -/
def dampingRho (a b : ℝ) : ℝ := 1 - (b - a) ^ 2 / 512

/-- The quadratic factor `1 - α (X-x*)²`. -/
def dampingFactor (xstar : ℝ) : ℝ[X] :=
  1 - Polynomial.C dampingAlpha * (Polynomial.X - Polynomial.C xstar) ^ 2

@[simp]
lemma dampingFactor_eval (xstar t : ℝ) :
    (dampingFactor xstar).eval t = 1 - dampingAlpha * (t - xstar) ^ 2 := by
  simp [dampingFactor]

lemma natDegree_dampingFactor_le (xstar : ℝ) :
    (dampingFactor xstar).natDegree ≤ 2 := by
  unfold dampingFactor
  calc
    (1 - Polynomial.C dampingAlpha * (Polynomial.X - Polynomial.C xstar) ^ 2).natDegree ≤
        max (1 : ℝ[X]).natDegree
          (Polynomial.C dampingAlpha * (Polynomial.X - Polynomial.C xstar) ^ 2).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 := by
      apply max_le
      · simp
      · calc
          (Polynomial.C dampingAlpha *
              (Polynomial.X - Polynomial.C xstar) ^ 2).natDegree ≤
              (Polynomial.C dampingAlpha).natDegree +
                ((Polynomial.X - Polynomial.C xstar) ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 0 + 2 * 1 := by
            apply Nat.add_le_add
            · simp
            · exact Polynomial.natDegree_pow_le.trans
                (Nat.mul_le_mul_left 2 (by simp))
          _ = 2 := by norm_num

lemma dampingRho_pos {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < dampingRho a b := by
  have hdelta_pos : 0 < b - a := sub_pos.mpr hab
  have hdelta_le : b - a ≤ 2 := by linarith
  have hsq : (b - a) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdelta_le)
      (show 0 ≤ 2 + (b - a) by linarith)]
  simp only [dampingRho]
  nlinarith

lemma dampingRho_lt_one {a b : ℝ} (hab : a < b) : dampingRho a b < 1 := by
  have hdelta : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  simp only [dampingRho]
  nlinarith

/-- On `[-1,1]`, the damping factor lies in `[0,1]`, uniformly for
`x* ∈ J₀`. -/
lemma dampingFactor_eval_mem_Icc {a b xstar t : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : xstar ∈ Set.Icc (j0Left a b) (j0Right a b))
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (dampingFactor xstar).eval t ∈ Set.Icc (0 : ℝ) 1 := by
  have hx_source : xstar ∈ Set.Icc (-1 : ℝ) 1 := by
    have hx_ab := j0_subset_Icc hab hx
    exact ⟨ha.trans hx_ab.1, hx_ab.2.trans hb⟩
  have hdiff_lo : -2 ≤ t - xstar := by linarith [ht.1, hx_source.2]
  have hdiff_hi : t - xstar ≤ 2 := by linarith [ht.2, hx_source.1]
  have hsq : (t - xstar) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - (t - xstar) by linarith)
      (show 0 ≤ 2 + (t - xstar) by linarith)]
  rw [dampingFactor_eval]
  constructor
  · simp only [dampingAlpha]
    nlinarith [sq_nonneg (t - xstar)]
  · have hsquare := sq_nonneg (t - xstar)
    simp only [dampingAlpha]
    nlinarith

/-- Outside `J₁`, the damping factor contracts by the fixed number
`dampingRho a b < 1`. -/
lemma abs_dampingFactor_eval_le_rho {a b xstar t : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : xstar ∈ Set.Icc (j0Left a b) (j0Right a b))
    (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hout : t ∉ Set.Icc (j1Left a b) (j1Right a b)) :
    |(dampingFactor xstar).eval t| ≤ dampingRho a b := by
  have hD := dampingFactor_eval_mem_Icc ha hab hb hx ht
  rw [abs_of_nonneg hD.1]
  have hsep : (b - a) / 8 ≤ |t - xstar| := by
    by_cases hleft : t < j1Left a b
    · have htx : t ≤ xstar :=
        le_trans hleft.le ((nested_interval_endpoints hab).2.1.le.trans hx.1)
      rw [abs_of_nonpos (sub_nonpos.mpr htx)]
      rw [← j0_j1_separation_left a b]
      linarith [hx.1, hleft]
    · have htleft : j1Left a b ≤ t := le_of_not_gt hleft
      have hright : j1Right a b < t := by
        by_contra h
        exact hout ⟨htleft, le_of_not_gt h⟩
      have hxt : xstar ≤ t :=
        le_trans (hx.2.trans (nested_interval_endpoints hab).2.2.2.1.le) hright.le
      rw [abs_of_nonneg (sub_nonneg.mpr hxt)]
      rw [← j0_j1_separation_right a b]
      linarith [hx.2, hright]
  have hsep0 : 0 ≤ (b - a) / 8 :=
    div_nonneg (sub_nonneg.mpr hab.le) (by norm_num)
  have hsq : ((b - a) / 8) ^ 2 ≤ (t - xstar) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hsep0 (abs_nonneg _) |>.2 hsep)
  rw [dampingFactor_eval]
  simp only [dampingAlpha, dampingRho]
  nlinarith

/-! ## The normalized damped product -/

/-- The integer exponent reserved for quadratic damping after using `m`
linear factors. -/
def dampingExponent (n m : ℕ) : ℕ := (n - 1 - m) / 2

lemma two_mul_dampingExponent_add_le {n m : ℕ} (hm : m ≤ n - 1) :
    2 * dampingExponent n m + m ≤ n - 1 := by
  unfold dampingExponent
  omega

/-- A source-readable sufficient condition for leaving `e` damping slots
after paying `K` slots for each of the `m` inside nodes. -/
lemma dampingBudget_of_slot_bound {n m K e : ℕ}
    (hslots : (2 * K + 1) * m + 2 * e ≤ n - 1) :
    K * m + e ≤ dampingExponent n m := by
  have hexpand : (2 * K + 1) * m + 2 * e =
      2 * (K * m + e) + m := by ring
  rw [hexpand] at hslots
  have hm : m ≤ n - 1 := by omega
  unfold dampingExponent
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have hsub : 2 * (K * m + e) ≤ n - 1 - m :=
    (le_tsub_iff_right hm).2 hslots
  simpa only [Nat.mul_comm] using hsub

/-- `D^d Q / Q(x*)`, written with a constant inverse to stay inside the
polynomial ring. -/
def dampedPolynomial (Q : ℝ[X]) (xstar : ℝ) (d : ℕ) : ℝ[X] :=
  (dampingFactor xstar) ^ d * Q * Polynomial.C (Q.eval xstar)⁻¹

@[simp]
lemma dampedPolynomial_eval (Q : ℝ[X]) (xstar t : ℝ) (d : ℕ) :
    (dampedPolynomial Q xstar d).eval t =
      (dampingFactor xstar).eval t ^ d * Q.eval t * (Q.eval xstar)⁻¹ := by
  simp [dampedPolynomial]

/-- The normalized damped polynomial equals one at its maximizing point. -/
lemma dampedPolynomial_eval_self (Q : ℝ[X]) {xstar : ℝ} (d : ℕ)
    (hx : Q.eval xstar ≠ 0) :
    (dampedPolynomial Q xstar d).eval xstar = 1 := by
  simp [dampedPolynomial_eval, hx]

/-- Every zero of `Q` remains a zero after damping. -/
lemma dampedPolynomial_eval_eq_zero_of_Q_eval_eq_zero (Q : ℝ[X])
    {xstar t : ℝ} (d : ℕ) (ht : Q.eval t = 0) :
    (dampedPolynomial Q xstar d).eval t = 0 := by
  simp [dampedPolynomial_eval, ht]

/-- Degree accounting before the concrete exponent is selected. -/
lemma natDegree_dampedPolynomial_le (Q : ℝ[X]) (xstar : ℝ) (d : ℕ) :
    (dampedPolynomial Q xstar d).natDegree ≤ 2 * d + Q.natDegree := by
  have hpow : ((dampingFactor xstar) ^ d).natDegree ≤ 2 * d := by
    calc
      ((dampingFactor xstar) ^ d).natDegree ≤
          d * (dampingFactor xstar).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d * 2 := Nat.mul_le_mul_left d (natDegree_dampingFactor_le xstar)
      _ = 2 * d := Nat.mul_comm _ _
  unfold dampedPolynomial
  calc
    (((dampingFactor xstar) ^ d * Q) * Polynomial.C (Q.eval xstar)⁻¹).natDegree ≤
        ((dampingFactor xstar) ^ d * Q).natDegree +
          (Polynomial.C (Q.eval xstar)⁻¹).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (((dampingFactor xstar) ^ d).natDegree + Q.natDegree) + 0 := by
      exact Nat.add_le_add Polynomial.natDegree_mul_le (by simp)
    _ ≤ (2 * d + Q.natDegree) + 0 := by omega
    _ = 2 * d + Q.natDegree := by omega

/-- Fixed-interval growth after normalization by the attained nonzero
maximum on `[u,v]`. -/
lemma abs_eval_mul_inv_le_growthBase_pow (Q : ℝ[X])
    {u v xstar t : ℝ} (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hxmax : polyMaxIcc Q u v = |Q.eval xstar|) (hxne : Q.eval xstar ≠ 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Q.eval t * (Q.eval xstar)⁻¹| ≤ fixedIntervalGrowthBase u v ^ Q.natDegree := by
  have hgrowth := abs_eval_le_growthBase_pow_mul_polyMaxIcc Q hu huv hv ht
  rw [hxmax] at hgrowth
  have hxabs : 0 < |Q.eval xstar| := abs_pos.mpr hxne
  calc
    |Q.eval t * (Q.eval xstar)⁻¹| = |Q.eval t| / |Q.eval xstar| := by
      simp only [abs_mul, abs_inv, div_eq_mul_inv]
    _ ≤ (fixedIntervalGrowthBase u v ^ Q.natDegree * |Q.eval xstar|) /
        |Q.eval xstar| :=
      div_le_div_of_nonneg_right hgrowth (abs_nonneg _)
    _ = fixedIntervalGrowthBase u v ^ Q.natDegree := by
      field_simp

/-- Outside `J₁`, the normalized damped product has the advertised product
decay: one factor `ρ^d` from damping and one fixed-interval growth factor for
each zero in `Q`. -/
lemma abs_dampedPolynomial_eval_le {Q : ℝ[X]} {a b xstar t : ℝ} {d : ℕ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : xstar ∈ Set.Icc (j0Left a b) (j0Right a b))
    (hxmax : polyMaxIcc Q (j0Left a b) (j0Right a b) = |Q.eval xstar|)
    (hxne : Q.eval xstar ≠ 0) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hout : t ∉ Set.Icc (j1Left a b) (j1Right a b)) :
    |(dampedPolynomial Q xstar d).eval t| ≤
      dampingRho a b ^ d *
        fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ^ Q.natDegree := by
  have hj0source :
      (-1 : ℝ) ≤ j0Left a b ∧ j0Right a b ≤ (1 : ℝ) := by
    exact ⟨ha.trans (j0_subset_Icc hab ⟨le_rfl,
      (nested_interval_endpoints hab).2.2.1.le⟩).1,
      (j0_subset_Icc hab ⟨(nested_interval_endpoints hab).2.2.1.le,
        le_rfl⟩).2.trans hb⟩
  have hnorm := abs_eval_mul_inv_le_growthBase_pow Q hj0source.1
    (nested_interval_endpoints hab).2.2.1 hj0source.2 hxmax hxne ht
  have hbase : 0 ≤ fixedIntervalGrowthBase (j0Left a b) (j0Right a b) := by
    exact (div_pos (mul_pos (by norm_num) (Real.exp_pos 1))
      (sub_pos.mpr (nested_interval_endpoints hab).2.2.1)).le
  have hD := abs_dampingFactor_eval_le_rho ha hab hb hx ht hout
  have hDpow : |(dampingFactor xstar).eval t| ^ d ≤ dampingRho a b ^ d :=
    pow_le_pow_left₀ (abs_nonneg _) hD d
  rw [dampedPolynomial_eval]
  calc
    |(dampingFactor xstar).eval t ^ d * Q.eval t * (Q.eval xstar)⁻¹| =
        |(dampingFactor xstar).eval t| ^ d *
          |Q.eval t * (Q.eval xstar)⁻¹| := by
      simp only [abs_mul, abs_pow]
      ring
    _ ≤ |(dampingFactor xstar).eval t| ^ d *
        fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ^ Q.natDegree :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ dampingRho a b ^ d *
        fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ^ Q.natDegree :=
      mul_le_mul_of_nonneg_right hDpow (pow_nonneg hbase _)

/-! ## The specialized sparse polynomial -/

/-- The fully specified polynomial used for a node family: `Q` is the
`J₁`-node product and `d = floor ((n-1-m)/2)`. -/
def sparseDampedPolynomial {n : ℕ} (nodes : NodeFamily n)
    (a b xstar : ℝ) : ℝ[X] :=
  dampedPolynomial (sparsePolynomial nodes a b) xstar
    (dampingExponent n (sparseIndices nodes a b).card)

@[simp]
lemma sparseDampedPolynomial_eval_self {n : ℕ} (nodes : NodeFamily n)
    {a b xstar : ℝ} (hxne : (sparsePolynomial nodes a b).eval xstar ≠ 0) :
    (sparseDampedPolynomial nodes a b xstar).eval xstar = 1 := by
  exact dampedPolynomial_eval_self _ _ hxne

/-- All nodes in `J₁` are exact zeros of the sparse damped polynomial. -/
lemma sparseDampedPolynomial_eval_inside_eq_zero {n : ℕ} (nodes : NodeFamily n)
    {a b xstar : ℝ} {i : Fin n} (hi : i ∈ sparseIndices nodes a b) :
    (sparseDampedPolynomial nodes a b xstar).eval (nodes.point i) = 0 := by
  exact dampedPolynomial_eval_eq_zero_of_Q_eval_eq_zero _ _
    (sparsePolynomial_eval_node_eq_zero nodes hi)

/-- Exact degree budget for the canonical sparse damping exponent. -/
lemma natDegree_sparseDampedPolynomial_le {n : ℕ} (nodes : NodeFamily n)
    {a b xstar : ℝ} (hm : (sparseIndices nodes a b).card ≤ n - 1) :
    (sparseDampedPolynomial nodes a b xstar).natDegree ≤ n - 1 := by
  calc
    (sparseDampedPolynomial nodes a b xstar).natDegree ≤
        2 * dampingExponent n (sparseIndices nodes a b).card +
          (sparsePolynomial nodes a b).natDegree :=
      natDegree_dampedPolynomial_le _ _ _
    _ = 2 * dampingExponent n (sparseIndices nodes a b).card +
        (sparseIndices nodes a b).card := by rw [natDegree_sparsePolynomial]
    _ ≤ n - 1 := two_mul_dampingExponent_add_le hm

/-- Every nodal value is bounded by the explicit sparse-decay expression.
Inside `J₁` it is zero; outside `J₁` the damping estimate applies. -/
lemma abs_sparseDampedPolynomial_eval_node_le {n : ℕ} (nodes : NodeFamily n)
    {a b xstar : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : xstar ∈ Set.Icc (j0Left a b) (j0Right a b))
    (hxmax : polyMaxIcc (sparsePolynomial nodes a b) (j0Left a b) (j0Right a b) =
      |(sparsePolynomial nodes a b).eval xstar|)
    (hxne : (sparsePolynomial nodes a b).eval xstar ≠ 0) (i : Fin n) :
    |(sparseDampedPolynomial nodes a b xstar).eval (nodes.point i)| ≤
      dampingRho a b ^ dampingExponent n (sparseIndices nodes a b).card *
        fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ^
          (sparseIndices nodes a b).card := by
  by_cases hi : i ∈ sparseIndices nodes a b
  · rw [sparseDampedPolynomial_eval_inside_eq_zero nodes hi, abs_zero]
    exact mul_nonneg (pow_nonneg (dampingRho_pos ha hab hb).le _)
      (pow_nonneg
        ((div_pos (mul_pos (by norm_num) (Real.exp_pos 1))
          (sub_pos.mpr (nested_interval_endpoints hab).2.2.1)).le) _)
  · have hout : nodes.point i ∉ Set.Icc (j1Left a b) (j1Right a b) := by
      simpa only [sparseIndices, mem_insideIndices] using hi
    simpa only [sparseDampedPolynomial, natDegree_sparsePolynomial] using
      (abs_dampedPolynomial_eval_le (Q := sparsePolynomial nodes a b)
        ha hab hb hx hxmax hxne (nodes.mem_Icc i) hout)

end

end Density
end

/-! ### Upstream module `Erdos1153/Density/Dichotomy.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Sparse-node alternative and the density/block interface

The sparse branch is completely proved here from the explicit damped
polynomial.  The final dense branch depends on the later block theorem, so the
last theorem accepts that branch as a plainly visible hypothesis rather than
postulating it globally.
-/

namespace Density

noncomputable section

/-- The exact upper bound for all nodal values of the sparse damped
polynomial. -/
def sparseDecay {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) : ℝ :=
  dampingRho a b ^ dampingExponent n (sparseIndices nodes a b).card *
    fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ^
      (sparseIndices nodes a b).card

lemma sparseDecay_pos {n : ℕ} (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < sparseDecay nodes a b := by
  have hbase : 0 < fixedIntervalGrowthBase (j0Left a b) (j0Right a b) :=
    div_pos (mul_pos (by norm_num) (Real.exp_pos 1))
      (sub_pos.mpr (nested_interval_endpoints hab).2.2.1)
  exact mul_pos (pow_pos (dampingRho_pos ha hab hb) _)
    (pow_pos hbase _)

/-- Natural-degree control implies the degree inequality consumed by
Lagrange interpolation. -/
lemma degree_sparseDampedPolynomial_lt {n : ℕ} (nodes : NodeFamily n)
    {a b xstar : ℝ} (hn : 0 < n)
    (hm : (sparseIndices nodes a b).card ≤ n - 1) :
    (sparseDampedPolynomial nodes a b xstar).degree < n := by
  calc
    (sparseDampedPolynomial nodes a b xstar).degree ≤
        ((sparseDampedPolynomial nodes a b xstar).natDegree : WithBot ℕ) :=
      Polynomial.degree_le_natDegree
    _ ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast natDegree_sparseDampedPolynomial_le nodes hm
    _ < (n : WithBot ℕ) := by
      exact_mod_cast Nat.pred_lt hn.ne'

/-- Package the positive maximizer, normalization, degree budget, and nodal
decay of the sparse polynomial in one checked interface. -/
lemma exists_sparseDampedPolynomial_data {n : ℕ} (nodes : NodeFamily n)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hm : (sparseIndices nodes a b).card ≤ n - 1) :
    ∃ xstar ∈ Set.Icc (j0Left a b) (j0Right a b),
      (sparseDampedPolynomial nodes a b xstar).eval xstar = 1 ∧
      (sparseDampedPolynomial nodes a b xstar).natDegree ≤ n - 1 ∧
      ∀ i : Fin n,
        |(sparseDampedPolynomial nodes a b xstar).eval (nodes.point i)| ≤
          sparseDecay nodes a b := by
  obtain ⟨xstar, hx, hxmax, hxne, _⟩ :=
    exists_sparsePolynomial_maximizer nodes hab
  refine ⟨xstar, hx, sparseDampedPolynomial_eval_self nodes hxne,
    natDegree_sparseDampedPolynomial_le nodes hm, ?_⟩
  intro i
  exact abs_sparseDampedPolynomial_eval_node_le nodes ha hab hb hx hxmax hxne i

/-- Fully checked sparse branch: if not all degree slots are consumed by
`J₁` nodes, the reciprocal of the explicit decay factor is attained as a
lower bound for the Lebesgue function at a point of `[a,b]`. -/
theorem exists_sparseDecay_inv_le_lebesgueFunction {n : ℕ}
    (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (hn : 0 < n)
    (hm : (sparseIndices nodes a b).card ≤ n - 1) :
    ∃ t ∈ Set.Icc a b,
      (sparseDecay nodes a b)⁻¹ ≤ lebesgueFunction nodes t := by
  obtain ⟨xstar, hx, hself, _, hnodes⟩ :=
    exists_sparseDampedPolynomial_data nodes ha hab hb hm
  have hdegree := degree_sparseDampedPolynomial_lt nodes (xstar := xstar) hn hm
  have hinterp := abs_eval_le_mul_lebesgueFunction nodes
    (sparseDampedPolynomial nodes a b xstar) hdegree
    (sparseDecay nodes a b) xstar hnodes
  rw [hself, abs_one] at hinterp
  refine ⟨xstar, j0_subset_Icc hab hx, ?_⟩
  exact (inv_le_iff_one_le_mul₀' (sparseDecay_pos nodes ha hab hb)).2 hinterp

/-- The fixed-interval growth constant can be absorbed by a sufficiently
large negative power of `ρ`.  This is the only Archimedean choice needed for
the sparse asymptotics. -/
lemma exists_growthBase_le_dampingRho_inv_pow {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ K : ℕ,
      fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
        (dampingRho a b)⁻¹ ^ K := by
  have hrho := dampingRho_pos ha hab hb
  have hinv : 1 < (dampingRho a b)⁻¹ :=
    (one_lt_inv₀ hrho).2 (dampingRho_lt_one hab)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
    (fixedIntervalGrowthBase (j0Left a b) (j0Right a b)) hinv
  exact ⟨K, hK.le⟩

/-- Exact scalar decay ledger.  If `K m + e` damping slots fit into `d`, and
`K` powers of `ρ⁻¹` dominate the fixed-interval growth base, then the entire
nodal bound is at most `ρ^e`. -/
lemma sparseDecay_le_dampingRho_pow {n K e : ℕ}
    (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hC : fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
      (dampingRho a b)⁻¹ ^ K)
    (hbudget : K * (sparseIndices nodes a b).card + e ≤
      dampingExponent n (sparseIndices nodes a b).card) :
    sparseDecay nodes a b ≤ dampingRho a b ^ e := by
  let m := (sparseIndices nodes a b).card
  let d := dampingExponent n m
  let ρ := dampingRho a b
  let C := fixedIntervalGrowthBase (j0Left a b) (j0Right a b)
  have hrho : 0 < ρ := dampingRho_pos ha hab hb
  have hrho_one : ρ ≤ 1 := (dampingRho_lt_one hab).le
  have hbase : 0 ≤ C := by
    exact (div_pos (mul_pos (by norm_num) (Real.exp_pos 1))
      (sub_pos.mpr (nested_interval_endpoints hab).2.2.1)).le
  have hC' : C ≤ ρ⁻¹ ^ K := by simpa only [C, ρ] using hC
  have hCpow : C ^ m ≤ (ρ⁻¹ ^ K) ^ m :=
    pow_le_pow_left₀ hbase hC' m
  have hbudget' : K * m + e ≤ d := by
    simpa only [m, d] using hbudget
  have hKm : K * m ≤ d := by omega
  have he : e ≤ d - K * m := by omega
  change ρ ^ d * C ^ m ≤ ρ ^ e
  calc
    ρ ^ d * C ^ m ≤ ρ ^ d * (ρ⁻¹ ^ K) ^ m :=
      mul_le_mul_of_nonneg_left hCpow (pow_nonneg hrho.le _)
    _ = ρ ^ (d - K * m) := by
      rw [← pow_mul, inv_pow, ← pow_sub₀ ρ hrho.ne' hKm]
    _ ≤ ρ ^ e := pow_le_pow_of_le_one hrho.le hrho_one he

/-- Sparse exponential alternative with an explicit natural exponent `e`.
The exponent is whatever remains after paying `K` damping slots per inside
node. -/
theorem exists_dampingRho_inv_pow_le_lebesgueFunction {n K e : ℕ}
    (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (hn : 0 < n)
    (hm : (sparseIndices nodes a b).card ≤ n - 1)
    (hC : fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
      (dampingRho a b)⁻¹ ^ K)
    (hbudget : K * (sparseIndices nodes a b).card + e ≤
      dampingExponent n (sparseIndices nodes a b).card) :
    ∃ t ∈ Set.Icc a b,
      (dampingRho a b)⁻¹ ^ e ≤ lebesgueFunction nodes t := by
  obtain ⟨t, ht, hlocal⟩ :=
    exists_sparseDecay_inv_le_lebesgueFunction nodes ha hab hb hn hm
  have hdecay := sparseDecay_le_dampingRho_pow nodes ha hab hb hC hbudget
  have hinv : (dampingRho a b ^ e)⁻¹ ≤ (sparseDecay nodes a b)⁻¹ := by
    simpa only [one_div] using
      (one_div_le_one_div (pow_pos (dampingRho_pos ha hab hb) e)
        (sparseDecay_pos nodes ha hab hb)).2 hdecay
  exact ⟨t, ht, by simpa only [inv_pow] using hinv.trans hlocal⟩

/-- Concrete exponential rate used by later asymptotic assembly: if the
inside-node count leaves `n/8` damping slots after paying for fixed-interval
growth, then the Lebesgue function is at least `ρ⁻(n/8)` somewhere in
`[a,b]`. -/
theorem exists_dampingRho_inv_pow_n_div_eight_le {n K : ℕ}
    (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (hn : 0 < n)
    (hm : (sparseIndices nodes a b).card ≤ n - 1)
    (hC : fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
      (dampingRho a b)⁻¹ ^ K)
    (hbudget : K * (sparseIndices nodes a b).card + n / 8 ≤
      dampingExponent n (sparseIndices nodes a b).card) :
    ∃ t ∈ Set.Icc a b,
      (dampingRho a b)⁻¹ ^ (n / 8) ≤ lebesgueFunction nodes t :=
  exists_dampingRho_inv_pow_le_lebesgueFunction nodes
    ha hab hb hn hm hC hbudget

/-- Source-facing cardinal form of the previous theorem.  The inequality
`(2K+1)m + 2⌊n/8⌋ ≤ n-1` is a concrete linear sparse-node cutoff and implies
the internal damping-slot budget. -/
theorem exists_dampingRho_inv_pow_n_div_eight_le_of_card_bound {n K : ℕ}
    (nodes : NodeFamily n) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (hn : 0 < n)
    (hm : (sparseIndices nodes a b).card ≤ n - 1)
    (hC : fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
      (dampingRho a b)⁻¹ ^ K)
    (hcard : (2 * K + 1) * (sparseIndices nodes a b).card +
      2 * (n / 8) ≤ n - 1) :
    ∃ t ∈ Set.Icc a b,
      (dampingRho a b)⁻¹ ^ (n / 8) ≤ lebesgueFunction nodes t := by
  apply exists_dampingRho_inv_pow_n_div_eight_le nodes ha hab hb hn hm hC
  exact dampingBudget_of_slot_bound hcard

end

end Density
end

/-! ### Upstream module `Erdos1153/Density/Asymptotic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Asymptotic closure of the sparse density alternative

For a fixed interval, this file makes one Archimedean choice `K` absorbing
the fixed-interval growth constant.  The integer `densityDenominator K`
then gives an exact partition of every inside-node count into:

* a sparse case which fits the checked damping degree budget, and
* a positive-density case, stated without rounding as
  `n < densityDenominator K * m`.

The sparse exponential lower bound is proved to exceed the exact logarithmic
threshold from `Erdos1153.Target` eventually.  The final assembly theorem
takes the genuinely dense conclusion as an explicit hypothesis.
-/

namespace Density

open _root_.Filter _root_.Set

noncomputable section

/-- The reciprocal density paid for one inside node after the fixed-interval
growth constant has been absorbed by `K` powers of the damping factor. -/
def densityDenominator (K : ℕ) : ℕ := 2 * (2 * K + 1)

@[simp]
lemma densityDenominator_pos (K : ℕ) : 0 < densityDenominator K := by
  simp [densityDenominator]

lemma two_le_densityDenominator (K : ℕ) : 2 ≤ densityDenominator K := by
  simp [densityDenominator]

/-- The exact natural-number sparse side of the density partition. -/
def SparseAt {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) (K : ℕ) : Prop :=
  densityDenominator K * (sparseIndices nodes a b).card ≤ n

/-- The complementary positive-density side.  Equivalently, the number of
inside nodes is strictly larger than `n / densityDenominator K`. -/
def DenseAt {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) (K : ℕ) : Prop :=
  n < densityDenominator K * (sparseIndices nodes a b).card

lemma sparseAt_or_denseAt {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) (K : ℕ) :
    SparseAt nodes a b K ∨ DenseAt nodes a b K := by
  exact le_or_gt _ _

lemma denseAt_iff_div_lt_card {n : ℕ} (nodes : NodeFamily n) (a b : ℝ) (K : ℕ) :
    DenseAt nodes a b K ↔
      n / densityDenominator K < (sparseIndices nodes a b).card := by
  rw [DenseAt, Nat.div_lt_iff_lt_mul (densityDenominator_pos K), mul_comm]

/-- Sparse density forces the basic `m ≤ n-1` degree condition once there
are at least two nodes. -/
lemma sparseAt_card_le_pred {n K : ℕ} (nodes : NodeFamily n) (a b : ℝ)
    (hn : 2 ≤ n) (hsparse : SparseAt nodes a b K) :
    (sparseIndices nodes a b).card ≤ n - 1 := by
  let m := (sparseIndices nodes a b).card
  have htwo : 2 * m ≤ densityDenominator K * m :=
    Nat.mul_le_mul_right m (two_le_densityDenominator K)
  have h2m : 2 * m ≤ n := htwo.trans hsparse
  omega

/-- The chosen sparse cutoff leaves both the fixed-growth payment and
`⌊n/8⌋` damping slots inside degree `n-1`. -/
lemma sparseAt_slot_bound {n K : ℕ} (nodes : NodeFamily n) (a b : ℝ)
    (hn : 4 ≤ n) (hsparse : SparseAt nodes a b K) :
    (2 * K + 1) * (sparseIndices nodes a b).card + 2 * (n / 8) ≤ n - 1 := by
  let m := (sparseIndices nodes a b).card
  have hsparse' : 2 * ((2 * K + 1) * m) ≤ n := by
    simpa only [SparseAt, densityDenominator, m, mul_assoc] using hsparse
  have hdiv : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
  change (2 * K + 1) * m + 2 * (n / 8) ≤ n - 1
  omega

/-- A geometric sequence with base greater than one eventually dominates
every fixed affine multiple `C * (8m+8)`. -/
lemma eventually_affine_lt_pow (r C : ℝ) (hr : 1 < r) (hC : 0 < C) :
    ∀ᶠ m : ℕ in Filter.atTop, C * (8 * (m : ℝ) + 8) < r ^ m := by
  have hsmall :=
    (@isLittleO_coe_const_pow_of_one_lt ℝ _ r hr).bound
      (c := (16 * C)⁻¹) (inv_pos.mpr (mul_pos (by norm_num) hC))
  have hlarge :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (16 * C)
  filter_upwards [hsmall, hlarge] with m hm hpow
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [Real.norm_eq_abs, abs_of_nonneg hmnonneg, Real.norm_eq_abs,
    abs_of_pos (pow_pos hrpos m)] at hm
  have hlinear : 8 * C * (m : ℝ) ≤ (r ^ m) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8 * C by positivity)
    calc
      8 * C * (m : ℝ) ≤ 8 * C * ((16 * C)⁻¹ * r ^ m) := hmul
      _ = (r ^ m) / 2 := by field_simp; ring
  have hconst : 8 * C < (r ^ m) / 2 := by nlinarith
  nlinarith

/-- Any fixed multiple of `log n` is eventually strictly smaller than the
geometric lower bound with exponent `⌊n/8⌋`. -/
lemma eventually_mul_log_lt_pow_div_eight (r C : ℝ) (hr : 1 < r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      C * Real.log (n : ℝ) < r ^ (n / 8) := by
  by_cases hC : 0 < C
  · have haffine := eventually_affine_lt_pow r C hr hC
    have hpull :=
      (Nat.tendsto_div_const_atTop (by norm_num : (8 : ℕ) ≠ 0)).eventually haffine
    filter_upwards [hpull, eventually_ge_atTop 2] with n hpow hn
    have hnpos : (0 : ℝ) < n := by positivity
    have hn_ne_one : (n : ℝ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
    have hlog : Real.log (n : ℝ) < (n : ℝ) :=
      (Real.log_lt_sub_one_of_pos hnpos hn_ne_one).trans (by linarith)
    have hnmod : n % 8 < 8 := Nat.mod_lt n (by norm_num)
    have hnlt : (n : ℝ) < 8 * (n / 8 : ℕ) + 8 := by
      exact_mod_cast (show n < 8 * (n / 8) + 8 by omega)
    exact (mul_lt_mul_of_pos_left hlog hC).trans
      ((mul_lt_mul_of_pos_left hnlt hC).trans hpow)
  · have hCnonpos : C ≤ 0 := le_of_not_gt hC
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hrpos : 0 < r := zero_lt_one.trans hr
    exact (mul_nonpos_of_nonpos_of_nonneg hCnonpos hlog).trans_lt
      (pow_pos hrpos _)

/-- For the actual damping base, the exact Erdős threshold is eventually
strictly below the checked sparse exponential lower bound. -/
lemma eventually_targetThreshold_lt_damping_pow {a b ε : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 / Real.pi - ε) * Real.log (n : ℝ) <
        (dampingRho a b)⁻¹ ^ (n / 8) := by
  exact eventually_mul_log_lt_pow_div_eight
    (dampingRho a b)⁻¹ (2 / Real.pi - ε)
    ((one_lt_inv₀ (dampingRho_pos ha hab hb)).2 (dampingRho_lt_one hab))

/-- One interval-dependent `K` and one eventual threshold partition every
node family into an already-solved exact Target witness or an exact
positive-density alternative. -/
theorem exists_sparse_target_or_dense {a b ε : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ K N : ℕ, 4 ≤ N ∧
      fixedIntervalGrowthBase (j0Left a b) (j0Right a b) ≤
        (dampingRho a b)⁻¹ ^ K ∧
      ∀ n : ℕ, N ≤ n → ∀ nodes : NodeFamily n,
        (∃ t ∈ Set.Icc a b,
          (2 / Real.pi - ε) * Real.log (n : ℝ) <
            lebesgueFunction nodes t) ∨
        DenseAt nodes a b K := by
  obtain ⟨K, hK⟩ := exists_growthBase_le_dampingRho_inv_pow ha hab hb
  have heventual := eventually_targetThreshold_lt_damping_pow (ε := ε) ha hab hb
  rw [Filter.eventually_atTop] at heventual
  obtain ⟨N₀, hN₀⟩ := heventual
  refine ⟨K, max 4 N₀, le_max_left _ _, hK, ?_⟩
  intro n hn nodes
  have hn4 : 4 ≤ n := (le_max_left 4 N₀).trans hn
  have hn₀ : N₀ ≤ n := (le_max_right 4 N₀).trans hn
  rcases sparseAt_or_denseAt nodes a b K with hsparse | hdense
  · left
    have hm := sparseAt_card_le_pred nodes a b (by omega) hsparse
    have hslots := sparseAt_slot_bound nodes a b hn4 hsparse
    obtain ⟨t, ht, hleb⟩ :=
      exists_dampingRho_inv_pow_n_div_eight_le_of_card_bound
        nodes ha hab hb (by omega) hm hK hslots
    exact ⟨t, ht, (hN₀ n hn₀).trans_le hleb⟩
  · exact Or.inr hdense

end

end Density
end

/-! ### Upstream module `Erdos1153/GapPolynomial.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Signed polynomials on nodal gaps

For strictly ordered interpolation nodes, every Lagrange fundamental function
has a constant sign on each closed nodal gap.  This file fixes one sign
convention and packages the polynomial which agrees with the Lebesgue
function on that gap.

The convention is source-compatible with the polynomials `F_i` in Section 2
of de Boor--Pinkus (1978): the coefficient of a cardinal polynomial is `-1`
once for every node strictly between its index and the gap, and `+1` at both
endpoints of the gap.  In particular, adjacent gap polynomials sum to twice
the cardinal polynomial at their common node.
-/

section

open _root_.Polynomial
noncomputable section

/-- The left node index of the gap indexed by `g : Fin (n - 1)`.

This explicit embedding avoids relying on the non-definitional equality
`n - 1 + 1 = n`. -/
def gapLeftIndex {n : ℕ} (g : Fin (n - 1)) : Fin n :=
  ⟨g.val, by omega⟩

/-- The right node index of the gap indexed by `g : Fin (n - 1)`. -/
def gapRightIndex {n : ℕ} (g : Fin (n - 1)) : Fin n :=
  ⟨g.val + 1, by omega⟩

@[simp]
lemma gapLeftIndex_val {n : ℕ} (g : Fin (n - 1)) :
    (gapLeftIndex g).val = g.val :=
  rfl

@[simp]
lemma gapRightIndex_val {n : ℕ} (g : Fin (n - 1)) :
    (gapRightIndex g).val = g.val + 1 :=
  rfl

lemma gapLeftIndex_lt_rightIndex {n : ℕ} (g : Fin (n - 1)) :
    gapLeftIndex g < gapRightIndex g := by
  simp [Fin.lt_def]

/-- The closed real interval belonging to a nodal gap. -/
def closedGap {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) : Set ℝ :=
  Set.Icc (nodes.point (gapLeftIndex g)) (nodes.point (gapRightIndex g))

/-- The open real interval belonging to a nodal gap. -/
def openGap {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) : Set ℝ :=
  Set.Ioo (nodes.point (gapLeftIndex g)) (nodes.point (gapRightIndex g))

lemma gap_left_lt_right {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    nodes.point (gapLeftIndex g) < nodes.point (gapRightIndex g) :=
  nodes.point_lt (gapLeftIndex_lt_rightIndex g)

lemma openGap_nonempty {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    (openGap nodes g).Nonempty :=
  Set.nonempty_Ioo.mpr (gap_left_lt_right nodes g)

/-- Whether the factor belonging to `j` contributes a negative sign to the
`k`th cardinal polynomial on gap `g`.

The two disjuncts say respectively that `j` lies between the gap and `k` on
the right, or between `k` and the gap on the left. -/
def gapNegative {n : ℕ} (g : Fin (n - 1)) (k j : Fin n) : Prop :=
  (j < k ∧ g.val < j.val) ∨ (k < j ∧ j.val ≤ g.val)

instance gapNegativeDecidable {n : ℕ} (g : Fin (n - 1)) (k j : Fin n) :
    Decidable (gapNegative g k j) := by
  unfold gapNegative
  infer_instance

/-- The sign of one normalized linear factor on a gap. -/
def gapSignFactor {n : ℕ} (g : Fin (n - 1)) (k j : Fin n) : ℝ :=
  if gapNegative g k j then -1 else 1

/-- The sign of the `k`th Lagrange fundamental function on gap `g`. -/
def gapCoefficient {n : ℕ} (g : Fin (n - 1)) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, gapSignFactor g k j

lemma gapSignFactor_eq_one_or_neg_one {n : ℕ} (g : Fin (n - 1)) (k j : Fin n) :
    gapSignFactor g k j = 1 ∨ gapSignFactor g k j = -1 := by
  simp only [gapSignFactor]
  split_ifs <;> simp

lemma gapCoefficient_eq_one_or_neg_one {n : ℕ} (g : Fin (n - 1)) (k : Fin n) :
    gapCoefficient g k = 1 ∨ gapCoefficient g k = -1 := by
  classical
  rw [gapCoefficient]
  generalize Finset.univ.erase k = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
      rw [Finset.prod_insert hjs]
      rcases gapSignFactor_eq_one_or_neg_one g k j with h | h <;>
        rcases ih with h' | h' <;> simp [h, h']

@[simp]
lemma abs_gapCoefficient {n : ℕ} (g : Fin (n - 1)) (k : Fin n) :
    |gapCoefficient g k| = 1 := by
  rcases gapCoefficient_eq_one_or_neg_one g k with h | h <;> simp [h]

lemma gapCoefficient_ne_zero {n : ℕ} (g : Fin (n - 1)) (k : Fin n) :
    gapCoefficient g k ≠ 0 := by
  intro h
  have habs := abs_gapCoefficient g k
  simp [h] at habs

private lemma prod_gapSignFactor_eq_pow_card_filter {n : ℕ}
    (g : Fin (n - 1)) (k : Fin n) (s : Finset (Fin n)) :
    (∏ j ∈ s, gapSignFactor g k j) =
      (-1 : ℝ) ^ (s.filter (gapNegative g k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
      simp only [Finset.prod_insert hjs, Finset.filter_insert, ih]
      by_cases hj : gapNegative g k j
      · have hjfilter : j ∉ s.filter (gapNegative g k) := by simp [hjs]
        simp [hj, hjfilter, gapSignFactor, pow_succ]
      · simp [hj, gapSignFactor]

private lemma negative_filter_eq_Ioc {n : ℕ} (g : Fin (n - 1)) (k : Fin n)
    (hkg : k.val ≤ g.val) :
    (Finset.univ.erase k).filter (gapNegative g k) =
      Finset.Ioc k (gapLeftIndex g) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_Ioc, gapNegative]
  constructor
  · rintro ⟨hjk, (⟨hjklt, hgj⟩ | ⟨hkj, hjg⟩)⟩
    · have : j.val < k.val := hjklt
      omega
    · exact ⟨hkj, by simpa only [Fin.le_iff_val_le_val, gapLeftIndex_val] using hjg⟩
  · rintro ⟨hkj, hjg⟩
    refine ⟨hkj.ne', Or.inr ⟨hkj, ?_⟩⟩
    simpa only [Fin.le_iff_val_le_val, gapLeftIndex_val] using hjg

private lemma negative_filter_eq_Ioo {n : ℕ} (g : Fin (n - 1)) (k : Fin n)
    (hgk : g.val < k.val) :
    (Finset.univ.erase k).filter (gapNegative g k) =
      Finset.Ioo (gapLeftIndex g) k := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_Ioo, gapNegative]
  constructor
  · rintro ⟨hjk, (⟨hjklt, hgj⟩ | ⟨hkj, hjg⟩)⟩
    · exact ⟨by simpa only [Fin.lt_def, gapLeftIndex_val] using hgj, hjklt⟩
    · have : k.val < j.val := hkj
      omega
  · rintro ⟨hgj, hjk⟩
    refine ⟨hjk.ne, Or.inl ⟨hjk, ?_⟩⟩
    simpa only [Fin.lt_def, gapLeftIndex_val] using hgj

/-- Closed form of the gap sign to the left of (or at) the left endpoint. -/
lemma gapCoefficient_of_le {n : ℕ} (g : Fin (n - 1)) (k : Fin n)
    (hkg : k.val ≤ g.val) :
    gapCoefficient g k = (-1 : ℝ) ^ (g.val - k.val) := by
  classical
  rw [gapCoefficient, prod_gapSignFactor_eq_pow_card_filter,
    negative_filter_eq_Ioc g k hkg, Fin.card_Ioc]
  rfl

/-- Closed form of the gap sign to the right of the left endpoint. -/
lemma gapCoefficient_of_lt {n : ℕ} (g : Fin (n - 1)) (k : Fin n)
    (hgk : g.val < k.val) :
    gapCoefficient g k = (-1 : ℝ) ^ (k.val - g.val - 1) := by
  classical
  rw [gapCoefficient, prod_gapSignFactor_eq_pow_card_filter,
    negative_filter_eq_Ioo g k hgk, Fin.card_Ioo]
  rfl

@[simp]
lemma gapCoefficient_left {n : ℕ} (g : Fin (n - 1)) :
    gapCoefficient g (gapLeftIndex g) = 1 := by
  rw [gapCoefficient_of_le]
  · simp
  · simp

@[simp]
lemma gapCoefficient_right {n : ℕ} (g : Fin (n - 1)) :
    gapCoefficient g (gapRightIndex g) = 1 := by
  rw [gapCoefficient_of_lt]
  · simp
  · simp

/-- Away from its own gap, the nodal values of a gap polynomial alternate in
sign.  This is the first sign pattern used in the source interlacing proof. -/
lemma gapCoefficient_right_eq_neg_left_of_ne {n : ℕ}
    (g h : Fin (n - 1)) (hhg : h ≠ g) :
    gapCoefficient g (gapRightIndex h) =
      -gapCoefficient g (gapLeftIndex h) := by
  rcases lt_or_gt_of_ne hhg with hhglt | hghlt
  · have hright_le : (gapRightIndex h).val ≤ g.val := by
      simp only [gapRightIndex_val]
      omega
    have hleft_le : (gapLeftIndex h).val ≤ g.val := by
      simp only [gapLeftIndex_val]
      omega
    rw [gapCoefficient_of_le g _ hright_le,
      gapCoefficient_of_le g _ hleft_le]
    have hexp : g.val - (gapLeftIndex h).val =
        (g.val - (gapRightIndex h).val) + 1 := by
      simp only [gapLeftIndex_val, gapRightIndex_val]
      omega
    rw [hexp, pow_succ]
    ring
  · have hgleft : g.val < (gapLeftIndex h).val := by
      simp only [gapLeftIndex_val]
      omega
    have hgright : g.val < (gapRightIndex h).val := by
      simp only [gapRightIndex_val]
      omega
    rw [gapCoefficient_of_lt g _ hgright,
      gapCoefficient_of_lt g _ hgleft]
    have hexp : (gapRightIndex h).val - g.val - 1 =
        ((gapLeftIndex h).val - g.val - 1) + 1 := by
      simp only [gapLeftIndex_val, gapRightIndex_val]
      omega
    rw [hexp, pow_succ]
    ring

/-- With at least three nodes, every gap sign vector contains a negative
coefficient.  The two-node exception is real: its Lebesgue function is
identically one on the only gap. -/
lemma exists_gapCoefficient_eq_neg_one {n : ℕ} (hn : 3 ≤ n) (g : Fin (n - 1)) :
    ∃ k : Fin n, gapCoefficient g k = -1 := by
  by_cases hg0 : g.val = 0
  · let k : Fin n := ⟨2, by omega⟩
    refine ⟨k, ?_⟩
    have hgk : g.val < k.val := by simp [k, hg0]
    rw [gapCoefficient_of_lt g k hgk]
    simp [k, hg0]
  · let k : Fin n := ⟨g.val - 1, by omega⟩
    refine ⟨k, ?_⟩
    have hkg : k.val ≤ g.val := by simp [k]
    rw [gapCoefficient_of_le g k hkg]
    have hexp : g.val - k.val = 1 := by
      simp only [k]
      omega
    rw [hexp]
    norm_num

/-- The signed interpolation polynomial which agrees with the Lebesgue
function on the gap. -/
def gapPolynomial {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) : ℝ[X] :=
  Lagrange.interpolate Finset.univ nodes.point (gapCoefficient g)

lemma gapPolynomial_eval_node {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1))
    (k : Fin n) :
    (gapPolynomial nodes g).eval (nodes.point k) = gapCoefficient g k := by
  simpa only [gapPolynomial] using
    (Lagrange.eval_interpolate_at_node (r := gapCoefficient g)
      nodes.injective.injOn (Finset.mem_univ k))

@[simp]
lemma gapPolynomial_eval_left {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).eval (nodes.point (gapLeftIndex g)) = 1 := by
  rw [gapPolynomial_eval_node, gapCoefficient_left]

@[simp]
lemma gapPolynomial_eval_right {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).eval (nodes.point (gapRightIndex g)) = 1 := by
  rw [gapPolynomial_eval_node, gapCoefficient_right]

lemma degree_gapPolynomial_le {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).degree ≤ (n - 1 : ℕ) := by
  simpa only [gapPolynomial, Finset.card_univ, Fintype.card_fin] using
    (Lagrange.degree_interpolate_le (s := Finset.univ) (r := gapCoefficient g)
      nodes.injective.injOn)

private lemma numerator_nonneg_of_le_gap {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {j : Fin n} {t : ℝ} (hjg : j.val ≤ g.val)
    (ht : t ∈ closedGap nodes g) :
    0 ≤ t - nodes.point j := by
  rw [sub_nonneg]
  exact (nodes.strictMono.monotone
    (Fin.le_iff_val_le_val.mpr (by simpa using hjg))).trans ht.1

private lemma numerator_nonpos_of_gap_lt {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {j : Fin n} {t : ℝ} (hgj : g.val < j.val)
    (ht : t ∈ closedGap nodes g) :
    t - nodes.point j ≤ 0 := by
  rw [sub_nonpos]
  exact ht.2.trans (nodes.strictMono.monotone
    (Fin.le_iff_val_le_val.mpr (by simp only [gapRightIndex_val]; omega)))

private lemma numerator_pos_of_le_gap {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {j : Fin n} {t : ℝ} (hjg : j.val ≤ g.val)
    (ht : t ∈ openGap nodes g) :
    0 < t - nodes.point j := by
  rw [sub_pos]
  exact (nodes.strictMono.monotone
    (Fin.le_iff_val_le_val.mpr (by simpa using hjg))).trans_lt ht.1

private lemma numerator_neg_of_gap_lt {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {j : Fin n} {t : ℝ} (hgj : g.val < j.val)
    (ht : t ∈ openGap nodes g) :
    t - nodes.point j < 0 := by
  rw [sub_neg]
  exact ht.2.trans_le (nodes.strictMono.monotone
    (Fin.le_iff_val_le_val.mpr (by simp only [gapRightIndex_val]; omega)))

private lemma denominator_pos_of_lt {n : ℕ} (nodes : OrderedNodes n) {j k : Fin n}
    (hjk : j < k) :
    0 < nodes.point k - nodes.point j := by
  rw [sub_pos]
  exact nodes.point_lt hjk

private lemma denominator_neg_of_lt {n : ℕ} (nodes : OrderedNodes n) {j k : Fin n}
    (hkj : k < j) :
    nodes.point k - nodes.point j < 0 := by
  rw [sub_neg]
  exact nodes.point_lt hkj

/-- Each normalized linear factor has the sign encoded by `gapSignFactor` on
the closed gap. -/
lemma gapSignFactor_mul_div_nonneg {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {k j : Fin n} (hjk : j ≠ k) {t : ℝ}
    (ht : t ∈ closedGap nodes g) :
    0 ≤ gapSignFactor g k j *
      ((t - nodes.point j) / (nodes.point k - nodes.point j)) := by
  by_cases hneg : gapNegative g k j
  · rw [gapSignFactor, ite_eq_left hneg, neg_one_mul]
    apply neg_nonneg.mpr
    rcases hneg with ⟨hjklt, hgj⟩ | ⟨hkj, hjg⟩
    · exact div_nonpos_of_nonpos_of_nonneg
        (numerator_nonpos_of_gap_lt nodes g hgj ht)
        (denominator_pos_of_lt nodes hjklt).le
    · exact div_nonpos_of_nonneg_of_nonpos
        (numerator_nonneg_of_le_gap nodes g hjg ht)
        (denominator_neg_of_lt nodes hkj).le
  · rw [gapSignFactor, ite_eq_right hneg, one_mul]
    rcases lt_or_gt_of_ne hjk with hjklt | hkj
    · have hjg : j.val ≤ g.val := by
        by_contra h
        apply hneg
        exact Or.inl ⟨hjklt, Nat.lt_of_not_ge h⟩
      exact div_nonneg
        (numerator_nonneg_of_le_gap nodes g hjg ht)
        (denominator_pos_of_lt nodes hjklt).le
    · have hgj : g.val < j.val := by
        by_contra h
        apply hneg
        exact Or.inr ⟨hkj, Nat.le_of_not_gt h⟩
      exact div_nonneg_of_nonpos
        (numerator_nonpos_of_gap_lt nodes g hgj ht)
        (denominator_neg_of_lt nodes hkj).le

/-- In the open gap none of the factors vanish, so the signed factor is
strictly positive. -/
lemma gapSignFactor_mul_div_pos {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {k j : Fin n} (hjk : j ≠ k) {t : ℝ}
    (ht : t ∈ openGap nodes g) :
    0 < gapSignFactor g k j *
      ((t - nodes.point j) / (nodes.point k - nodes.point j)) := by
  by_cases hneg : gapNegative g k j
  · rw [gapSignFactor, ite_eq_left hneg, neg_one_mul]
    apply neg_pos.mpr
    rcases hneg with ⟨hjklt, hgj⟩ | ⟨hkj, hjg⟩
    · exact div_neg_of_neg_of_pos
        (numerator_neg_of_gap_lt nodes g hgj ht)
        (denominator_pos_of_lt nodes hjklt)
    · exact div_neg_of_pos_of_neg
        (numerator_pos_of_le_gap nodes g hjg ht)
        (denominator_neg_of_lt nodes hkj)
  · rw [gapSignFactor, ite_eq_right hneg, one_mul]
    rcases lt_or_gt_of_ne hjk with hjklt | hkj
    · have hjg : j.val ≤ g.val := by
        by_contra h
        apply hneg
        exact Or.inl ⟨hjklt, Nat.lt_of_not_ge h⟩
      exact div_pos
        (numerator_pos_of_le_gap nodes g hjg ht)
        (denominator_pos_of_lt nodes hjklt)
    · have hgj : g.val < j.val := by
        by_contra h
        apply hneg
        exact Or.inr ⟨hkj, Nat.le_of_not_gt h⟩
      exact div_pos_of_neg_of_neg
        (numerator_neg_of_gap_lt nodes g hgj ht)
        (denominator_neg_of_lt nodes hkj)

/-- The signed fundamental function is nonnegative on its closed gap. -/
lemma gapCoefficient_mul_lagrangeFundamental_nonneg {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) (k : Fin n) {t : ℝ}
    (ht : t ∈ closedGap nodes g) :
    0 ≤ gapCoefficient g k * lagrangeFundamental nodes.toNodeFamily k t := by
  classical
  rw [gapCoefficient, lagrangeFundamental, ← Finset.prod_mul_distrib]
  exact Finset.prod_nonneg fun j hj =>
    gapSignFactor_mul_div_nonneg nodes g (Finset.mem_erase.mp hj).1 ht

/-- Strict signed positivity in the open gap. -/
lemma gapCoefficient_mul_lagrangeFundamental_pos {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) (k : Fin n) {t : ℝ}
    (ht : t ∈ openGap nodes g) :
    0 < gapCoefficient g k * lagrangeFundamental nodes.toNodeFamily k t := by
  classical
  rw [gapCoefficient, lagrangeFundamental, ← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun j hj =>
    gapSignFactor_mul_div_pos nodes g (Finset.mem_erase.mp hj).1 ht

/-- Absolute value removes exactly the coefficient selected for the gap. -/
lemma abs_lagrangeFundamental_eq_gapCoefficient_mul {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) (k : Fin n) {t : ℝ}
    (ht : t ∈ closedGap nodes g) :
    |lagrangeFundamental nodes.toNodeFamily k t| =
      gapCoefficient g k * lagrangeFundamental nodes.toNodeFamily k t := by
  calc
    |lagrangeFundamental nodes.toNodeFamily k t| =
        |gapCoefficient g k| * |lagrangeFundamental nodes.toNodeFamily k t| := by simp
    _ = |gapCoefficient g k * lagrangeFundamental nodes.toNodeFamily k t| :=
      (abs_mul _ _).symm
    _ = gapCoefficient g k * lagrangeFundamental nodes.toNodeFamily k t :=
      abs_of_nonneg (gapCoefficient_mul_lagrangeFundamental_nonneg nodes g k ht)

lemma gapPolynomial_eval_eq_sum {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) (t : ℝ) :
    (gapPolynomial nodes g).eval t =
      ∑ k : Fin n, gapCoefficient g k *
        lagrangeFundamental nodes.toNodeFamily k t := by
  classical
  simp only [gapPolynomial, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k _
  change gapCoefficient g k * (lagrangeBasis nodes.toNodeFamily k).eval t = _
  rw [lagrangeBasis_eval]

/-- The Lagrange fundamental functions form a partition of unity. -/
lemma sum_lagrangeFundamental_eq_one {n : ℕ} (nodes : OrderedNodes n)
    (hn : 0 < n) (t : ℝ) :
    ∑ k : Fin n, lagrangeFundamental nodes.toNodeFamily k t = 1 := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hbasis := Lagrange.sum_basis nodes.injective.injOn huniv
  have heval := congrArg (Polynomial.eval t) hbasis
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  calc
    ∑ k : Fin n, lagrangeFundamental nodes.toNodeFamily k t =
        ∑ k : Fin n, (Lagrange.basis Finset.univ nodes.point k).eval t := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← lagrangeBasis_eval]
      rfl
    _ = 1 := by simpa using heval

/-- On the whole closed nodal gap, the signed polynomial is the Lebesgue
function.  Endpoint inclusion is useful later when taking compact maxima. -/
lemma lebesgueFunction_eq_eval_gapPolynomial {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {t : ℝ} (ht : t ∈ closedGap nodes g) :
    lebesgueFunction nodes.toNodeFamily t = (gapPolynomial nodes g).eval t := by
  rw [lebesgueFunction, gapPolynomial_eval_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact abs_lagrangeFundamental_eq_gapCoefficient_mul nodes g k ht

/-- For at least three nodes the Lebesgue/gap polynomial is strictly greater
than one in the open gap.  The explicit cardinality hypothesis records the
genuine two-node exception. -/
lemma one_lt_eval_gapPolynomial_of_mem_openGap {n : ℕ} (nodes : OrderedNodes n)
    (hn : 3 ≤ n) (g : Fin (n - 1)) {t : ℝ} (ht : t ∈ openGap nodes g) :
    1 < (gapPolynomial nodes g).eval t := by
  obtain ⟨k, hcoeff⟩ := exists_gapCoefficient_eq_neg_one hn g
  let f : Fin n → ℝ := fun j => lagrangeFundamental nodes.toNodeFamily j t
  have hfk : f k < 0 := by
    have hpos := gapCoefficient_mul_lagrangeFundamental_pos nodes g k ht
    rw [hcoeff, neg_one_mul] at hpos
    exact neg_pos.mp hpos
  have hsum : ∑ j : Fin n, f j = 1 := by
    exact sum_lagrangeFundamental_eq_one nodes (by omega) t
  have hsumErase : ∑ j ∈ Finset.univ.erase k, f j = 1 - f k := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)] at hsum
    linarith
  have habsErase :
      |∑ j ∈ Finset.univ.erase k, f j| ≤
        ∑ j ∈ Finset.univ.erase k, |f j| :=
    Finset.abs_sum_le_sum_abs f (Finset.univ.erase k)
  have hlower : 1 - 2 * f k ≤ lebesgueFunction nodes.toNodeFamily t := by
    rw [lebesgueFunction, ← Finset.add_sum_erase Finset.univ
      (fun j => |f j|) (Finset.mem_univ k)]
    calc
      1 - 2 * f k = |f k| + |∑ j ∈ Finset.univ.erase k, f j| := by
        rw [abs_of_neg hfk, hsumErase, abs_of_pos (by linarith)]
        ring
      _ ≤ |f k| + ∑ j ∈ Finset.univ.erase k, |f j| :=
        add_le_add (le_refl _) habsErase
  rw [← lebesgueFunction_eq_eval_gapPolynomial nodes g
    ⟨ht.1.le, ht.2.le⟩]
  linarith

/-- The local Lebesgue height on the `g`th closed gap. -/
def gapHeight {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) : ℝ :=
  lebesgueOn nodes.toNodeFamily
    (nodes.point (gapLeftIndex g)) (nodes.point (gapRightIndex g))

/-- The compact gap height is attained by the signed gap polynomial. -/
lemma exists_gapHeight_eq_eval_gapPolynomial {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) :
    ∃ t ∈ closedGap nodes g,
      gapHeight nodes g = (gapPolynomial nodes g).eval t ∧
        ∀ u ∈ closedGap nodes g,
          (gapPolynomial nodes g).eval u ≤ (gapPolynomial nodes g).eval t := by
  obtain ⟨t, ht, heq, hmax⟩ := exists_lebesgueOn_eq_and_ge nodes.toNodeFamily
    (gap_left_lt_right nodes g).le
  refine ⟨t, ht, ?_, ?_⟩
  · rw [gapHeight, heq, ← lebesgueFunction_eq_eval_gapPolynomial nodes g ht]
  · intro u hu
    rw [← lebesgueFunction_eq_eval_gapPolynomial nodes g hu,
      ← lebesgueFunction_eq_eval_gapPolynomial nodes g ht]
    exact hmax u hu

end

end

end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/NodeSpace.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Endpoint-fixed node arrays

The polynomial part of de Boor--Pinkus fixes the first and last interpolation
nodes and varies the interior nodes in an open simplex.  This file records
that space without identifying it magically with Euclidean space.  The later
global-topology phase must construct and prove the required homeomorphism.

Our `EndpointArray d A B` has `d` interior nodes and therefore `d + 2` nodes
and `d + 1` nodal gaps.  It extends the project's ordered-node type, so all
nodes remain in `[-1,1]`, which is the application needed for Erdős 1153.
-/

namespace DeBoorPinkus

noncomputable section

/-- Interval hypotheses under which the project-level endpoint array exists.
The source assumes only `A < B`; the extra bounds are exactly those inherited
from the public `NodeFamily` used by Erdős 1153. -/
def AdmissibleInterval (A B : ℝ) : Prop :=
  (-1 : ℝ) ≤ A ∧ A < B ∧ B ≤ 1

/-- Index of the fixed left endpoint among `d + 2` nodes. -/
def endpointLeftIndex (d : ℕ) : Fin (d + 2) :=
  ⟨0, by omega⟩

/-- Index of the fixed right endpoint among `d + 2` nodes. -/
def endpointRightIndex (d : ℕ) : Fin (d + 2) :=
  Fin.last (d + 1)

/-- Index of interior coordinate `i` among the full endpoint-fixed array. -/
def interiorNodeIndex {d : ℕ} (i : Fin d) : Fin (d + 2) :=
  ⟨i.val + 1, by omega⟩

@[simp]
lemma endpointLeftIndex_val (d : ℕ) : (endpointLeftIndex d).val = 0 :=
  rfl

@[simp]
lemma endpointRightIndex_val (d : ℕ) : (endpointRightIndex d).val = d + 1 :=
  rfl

@[simp]
lemma interiorNodeIndex_val {d : ℕ} (i : Fin d) :
    (interiorNodeIndex i).val = i.val + 1 :=
  rfl

lemma endpointLeftIndex_lt_interior {d : ℕ} (i : Fin d) :
    endpointLeftIndex d < interiorNodeIndex i := by
  simp [Fin.lt_def]

lemma interior_lt_endpointRightIndex {d : ℕ} (i : Fin d) :
    interiorNodeIndex i < endpointRightIndex d := by
  simp [Fin.lt_def]

lemma interiorNodeIndex_strictMono {d : ℕ} :
    StrictMono (interiorNodeIndex : Fin d → Fin (d + 2)) := by
  intro i j hij
  simpa only [Fin.lt_def, interiorNodeIndex_val] using Nat.add_lt_add_right hij 1

/-- An ordered array with `d` interior nodes and fixed endpoint values `A,B`. -/
structure EndpointArray (d : ℕ) (A B : ℝ) extends OrderedNodes (d + 2) where
  left_endpoint : point (endpointLeftIndex d) = A
  right_endpoint : point (endpointRightIndex d) = B

namespace EndpointArray

/-- The interior-coordinate vector of an endpoint-fixed array. -/
def interior {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) : Fin d → ℝ :=
  fun i => nodes.point (interiorNodeIndex i)

@[simp]
lemma interior_apply {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (i : Fin d) :
    nodes.interior i = nodes.point (interiorNodeIndex i) :=
  rfl

lemma left_lt_interior {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (i : Fin d) :
    A < nodes.interior i := by
  calc
    A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
    _ < nodes.point (interiorNodeIndex i) :=
      nodes.strictMono (endpointLeftIndex_lt_interior i)
    _ = nodes.interior i := rfl

lemma interior_lt_right {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (i : Fin d) :
    nodes.interior i < B := by
  calc
    nodes.interior i = nodes.point (interiorNodeIndex i) := rfl
    _ < nodes.point (endpointRightIndex d) :=
      nodes.strictMono (interior_lt_endpointRightIndex i)
    _ = B := nodes.right_endpoint

lemma interior_strictMono {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    StrictMono nodes.interior :=
  nodes.strictMono.comp interiorNodeIndex_strictMono

lemma endpoints_lt {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) : A < B := by
  calc
    A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
    _ < nodes.point (endpointRightIndex d) := nodes.strictMono (by simp [Fin.lt_def])
    _ = B := nodes.right_endpoint

lemma neg_one_le_left {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    (-1 : ℝ) ≤ A := by
  rw [← nodes.left_endpoint]
  exact nodes.neg_one_le _

lemma right_le_one {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    B ≤ (1 : ℝ) := by
  rw [← nodes.right_endpoint]
  exact nodes.le_one _

lemma admissibleInterval {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    AdmissibleInterval A B :=
  ⟨nodes.neg_one_le_left, nodes.endpoints_lt, nodes.right_le_one⟩

/-- Gap height of an endpoint-fixed array.  There are `d + 1` such gaps. -/
def height {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (g : Fin (d + 1)) : ℝ :=
  gapHeight nodes.toOrderedNodes g

end EndpointArray

/-- The source's open simplex in interior-coordinate form. -/
def endpointNodeSpace (d : ℕ) (A B : ℝ) : Set (Fin d → ℝ) :=
  {u | (∀ i, A < u i) ∧ StrictMono u ∧ ∀ i, u i < B}

lemma EndpointArray.interior_mem_endpointNodeSpace {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    nodes.interior ∈ endpointNodeSpace d A B :=
  ⟨nodes.left_lt_interior, nodes.interior_strictMono, nodes.interior_lt_right⟩

/-- The source topology is the coordinate topology on the varying interior
nodes.  A later module must still prove that `interior` identifies
`EndpointArray` homeomorphically with the open simplex `endpointNodeSpace`. -/
instance endpointArrayTopologicalSpace (d : ℕ) (A B : ℝ) :
    TopologicalSpace (EndpointArray d A B) :=
  TopologicalSpace.induced EndpointArray.interior inferInstance

/-- The coordinate simplex is open.  This is the local-topology input; no
global Euclidean homeomorphism is claimed here. -/
lemma isOpen_endpointNodeSpace (d : ℕ) (A B : ℝ) :
    IsOpen (endpointNodeSpace d A B) := by
  have hopenLeft : IsOpen {u : Fin d → ℝ | ∀ i, A < u i} := by
    rw [show {u : Fin d → ℝ | ∀ i, A < u i} =
        ⋂ i : Fin d, {u | A < u i} by ext u; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hopenRight : IsOpen {u : Fin d → ℝ | ∀ i, u i < B} := by
    rw [show {u : Fin d → ℝ | ∀ i, u i < B} =
        ⋂ i : Fin d, {u | u i < B} by ext u; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hopenMono : IsOpen {u : Fin d → ℝ | StrictMono u} := by
    rw [show {u : Fin d → ℝ | StrictMono u} =
        ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_h : i < j), {u | u i < u j} by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _h => isOpen_lt (continuous_apply i) (continuous_apply j)
  rw [show endpointNodeSpace d A B =
      {u : Fin d → ℝ | ∀ i, A < u i} ∩
        ({u : Fin d → ℝ | StrictMono u} ∩ {u : Fin d → ℝ | ∀ i, u i < B}) by
    ext u
    simp [endpointNodeSpace]]
  exact hopenLeft.inter (hopenMono.inter hopenRight)

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/Collapse/Definition.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Consecutive block collapses

This file isolates the four pieces of index geometry used by the block
comparison: a full block, a block touching only the left endpoint, a block
touching only the right endpoint, and an interior block.  A supplied
`EndpointArray d 0 1` is inserted as an affine copy in a consecutive block
of `d + 2` nodes.  No equioscillation theorem is assumed here.

The full-block case is deliberately exceptional: preserving both extreme
nodes fixes the affine scale, so it is a replacement by the supplied pattern
rather than a small-scale limit.  In the other three cases the lemmas below
give explicit positive small-scale conditions.
-/

namespace Collapse

open Erdos1153.DeBoorPinkus

noncomputable section

/-- A consecutive block of `r` indices in `Fin n`, starting at `start`. -/
structure ConsecutiveBlock (n r : ℕ) where
  start : ℕ
  fits : start + r ≤ n

namespace ConsecutiveBlock

variable {n r : ℕ} (block : ConsecutiveBlock n r)

/-- The global index of a local block index. -/
def index (k : Fin r) : Fin n :=
  ⟨block.start + k.val, by
    have hk := k.isLt
    have hfit := block.fits
    omega⟩

@[simp]
lemma index_val (k : Fin r) : (block.index k).val = block.start + k.val :=
  rfl

lemma index_strictMono : StrictMono block.index := by
  intro i j hij
  simpa only [Fin.lt_def, index_val] using Nat.add_lt_add_left hij block.start

lemma index_injective : Function.Injective block.index :=
  block.index_strictMono.injective

/-- Membership in the consecutive global index interval. -/
def Mem (i : Fin n) : Prop :=
  block.start ≤ i.val ∧ i.val < block.start + r

instance memDecidable (i : Fin n) : Decidable (block.Mem i) :=
  by
    unfold Mem
    infer_instance

@[simp]
lemma mem_index (k : Fin r) : block.Mem (block.index k) := by
  simp [Mem]

/-- The local index associated to a global index known to lie in the block. -/
def localIndex (i : Fin n) (hi : block.Mem i) : Fin r :=
  ⟨i.val - block.start, by
    rcases hi with ⟨hile, hilt⟩
    omega⟩

@[simp]
lemma localIndex_val (i : Fin n) (hi : block.Mem i) :
    (block.localIndex i hi).val = i.val - block.start :=
  rfl

@[simp]
lemma localIndex_index (k : Fin r) :
    block.localIndex (block.index k) (block.mem_index k) = k := by
  apply Fin.ext
  simp

@[simp]
lemma index_localIndex (i : Fin n) (hi : block.Mem i) :
    block.index (block.localIndex i hi) = i := by
  apply Fin.ext
  simp only [index_val, localIndex_val]
  rcases hi with ⟨hile, hilt⟩
  omega

lemma localIndex_lt_localIndex {i j : Fin n} (hi : block.Mem i)
    (hj : block.Mem j) (hij : i < j) :
    block.localIndex i hi < block.localIndex j hj := by
  simp only [Fin.lt_def, localIndex_val]
  have hij' : i.val < j.val := hij
  rcases hi with ⟨hile, _⟩
  rcases hj with ⟨hjle, _⟩
  omega

/-- The fixed exterior indices. -/
def exterior : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬ block.Mem i

@[simp]
lemma mem_exterior (i : Fin n) : i ∈ block.exterior ↔ ¬ block.Mem i := by
  simp [exterior]

end ConsecutiveBlock

/-- The four geometrically distinct positions of a consecutive block. -/
inductive Placement where
  | full
  | leftEndpoint
  | rightEndpoint
  | interior
  deriving DecidableEq

/-- The endpoint equations and strict inequalities belonging to a placement. -/
def Placement.Valid {n r : ℕ} (place : Placement)
    (block : ConsecutiveBlock n r) : Prop :=
  match place with
  | .full => block.start = 0 ∧ block.start + r = n
  | .leftEndpoint => block.start = 0 ∧ block.start + r < n
  | .rightEndpoint => 0 < block.start ∧ block.start + r = n
  | .interior => 0 < block.start ∧ block.start + r < n

/-- Every fitted nonempty block lies in exactly one of the four endpoint
configurations. -/
lemma placement_classification {n r : ℕ} (block : ConsecutiveBlock n r) :
    Placement.Valid .full block ∨
      Placement.Valid .leftEndpoint block ∨
      Placement.Valid .rightEndpoint block ∨
      Placement.Valid .interior block := by
  by_cases hs : block.start = 0
  · by_cases he : block.start + r = n
    · exact Or.inl ⟨hs, he⟩
    · exact Or.inr (Or.inl ⟨hs, lt_of_le_of_ne block.fits he⟩)
  · have hspos : 0 < block.start := Nat.pos_of_ne_zero hs
    by_cases he : block.start + r = n
    · exact Or.inr (Or.inr (Or.inl ⟨hspos, he⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hspos, lt_of_le_of_ne block.fits he⟩))

/-- A block collapse with a supplied endpoint-containing pattern. -/
structure Spec (n d : ℕ) where
  nodes : OrderedNodes n
  block : ConsecutiveBlock n (d + 2)
  pattern : EndpointArray d 0 1
  placement : Placement
  placement_valid : placement.Valid block

namespace Spec

variable {n d : ℕ} (spec : Spec n d)

/-- The local left endpoint index. -/
def localLeft (_spec : Spec n d) : Fin (d + 2) := endpointLeftIndex d

/-- The local right endpoint index. -/
def localRight (_spec : Spec n d) : Fin (d + 2) := endpointRightIndex d

/-- The first global index of the block. -/
def firstIndex : Fin n := spec.block.index spec.localLeft

/-- The last global index of the block. -/
def lastIndex : Fin n := spec.block.index spec.localRight

/-- First index of the full array (well-defined because the block has at
least two nodes). -/
def globalLeft : Fin n :=
  ⟨0, by have hfit := spec.block.fits; omega⟩

/-- Last index of the full array. -/
def globalRight : Fin n :=
  ⟨n - 1, by have hfit := spec.block.fits; omega⟩

/-- The global gap belonging to a local pattern gap. -/
def gapIndex (g : Fin (d + 1)) : Fin (n - 1) :=
  ⟨spec.block.start + g.val, by
    have hg := g.isLt
    have hfit := spec.block.fits
    omega⟩

@[simp]
lemma firstIndex_val : spec.firstIndex.val = spec.block.start := by
  simp [firstIndex, localLeft]

@[simp]
lemma lastIndex_val : spec.lastIndex.val = spec.block.start + d + 1 := by
  simp [lastIndex, localRight, add_assoc]

@[simp]
lemma globalLeft_val : spec.globalLeft.val = 0 := rfl

@[simp]
lemma globalRight_val : spec.globalRight.val = n - 1 := rfl

@[simp]
lemma gapIndex_val (g : Fin (d + 1)) :
    (spec.gapIndex g).val = spec.block.start + g.val :=
  rfl

lemma gapLeftIndex_gapIndex (g : Fin (d + 1)) :
    gapLeftIndex (spec.gapIndex g) =
      spec.block.index (gapLeftIndex g) := by
  apply Fin.ext
  simp

lemma gapRightIndex_gapIndex (g : Fin (d + 1)) :
    gapRightIndex (spec.gapIndex g) =
      spec.block.index (gapRightIndex g) := by
  apply Fin.ext
  simp [add_assoc, add_left_comm, add_comm]

/-- The fixed point about which the affine pattern contracts.  Right-endpoint
blocks contract from their right endpoint; the other cases contract from the
left endpoint. -/
def anchor : ℝ :=
  match spec.placement with
  | .rightEndpoint => spec.nodes.point spec.lastIndex
  | _ => spec.nodes.point spec.firstIndex

/-- Pattern coordinates relative to the chosen anchor. -/
def offset (k : Fin (d + 2)) : ℝ :=
  match spec.placement with
  | .rightEndpoint => spec.pattern.point k - 1
  | _ => spec.pattern.point k

/-- The affine copy of the supplied pattern at positive scale `δ`. -/
def clusterPoint (δ : ℝ) (k : Fin (d + 2)) : ℝ :=
  spec.anchor + δ * spec.offset k

lemma pattern_point_nonneg (k : Fin (d + 2)) : 0 ≤ spec.pattern.point k := by
  calc
    0 = spec.pattern.point (endpointLeftIndex d) := spec.pattern.left_endpoint.symm
    _ ≤ spec.pattern.point k := spec.pattern.strictMono.monotone (Fin.zero_le k)

lemma pattern_point_le_one (k : Fin (d + 2)) : spec.pattern.point k ≤ 1 := by
  calc
    spec.pattern.point k ≤ spec.pattern.point (endpointRightIndex d) :=
      spec.pattern.strictMono.monotone (Fin.le_last k)
    _ = 1 := spec.pattern.right_endpoint

lemma offset_mem_Icc (k : Fin (d + 2)) : spec.offset k ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 := spec.pattern_point_nonneg k
  have h1 := spec.pattern_point_le_one k
  constructor
  · cases hplace : spec.placement <;> simp [offset, hplace] <;> linarith
  · cases hplace : spec.placement <;> simp [offset, hplace] <;> linarith

lemma offset_strictMono : StrictMono spec.offset := by
  intro i j hij
  cases hplace : spec.placement <;> simp only [offset, hplace]
  · exact spec.pattern.strictMono hij
  · exact spec.pattern.strictMono hij
  · exact sub_lt_sub_right (spec.pattern.strictMono hij) 1
  · exact spec.pattern.strictMono hij

lemma clusterPoint_strictMono {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (spec.clusterPoint δ) := by
  intro i j hij
  simp only [clusterPoint]
  simpa only [add_comm] using
    add_lt_add_left (mul_lt_mul_of_pos_left (spec.offset_strictMono hij) hδ) spec.anchor

@[simp]
lemma offset_localLeft :
    spec.offset spec.localLeft =
      if spec.placement = .rightEndpoint then -1 else 0 := by
  cases hplace : spec.placement <;>
    simp [offset, hplace, localLeft, spec.pattern.left_endpoint]

@[simp]
lemma offset_localRight : spec.offset spec.localRight =
    if spec.placement = .rightEndpoint then 0 else 1 := by
  cases hplace : spec.placement <;>
    simp [offset, hplace, localRight, spec.pattern.right_endpoint]

/-- Pointwise definition of the comparison array: exterior nodes are fixed
and block nodes are replaced by the affine pattern. -/
def point (δ : ℝ) (i : Fin n) : ℝ :=
  if hi : spec.block.Mem i then
    spec.clusterPoint δ (spec.block.localIndex i hi)
  else
    spec.nodes.point i

@[simp]
lemma point_index (δ : ℝ) (k : Fin (d + 2)) :
    spec.point δ (spec.block.index k) = spec.clusterPoint δ k := by
  simp [point]

lemma point_of_not_mem (δ : ℝ) {i : Fin n} (hi : ¬ spec.block.Mem i) :
    spec.point δ i = spec.nodes.point i := by
  simp [point, hi]

/-- Precisely the hypotheses needed to make the piecewise point function an
ordered node family.  The two separation clauses explicitly include the
moving bridge endpoints. -/
structure Admissible (δ : ℝ) : Prop where
  scale_pos : 0 < δ
  mem_Icc : ∀ k, spec.clusterPoint δ k ∈ Set.Icc (-1 : ℝ) 1
  left_separated : ∀ i : Fin n, i.val < spec.block.start →
    spec.nodes.point i < spec.clusterPoint δ spec.localLeft
  right_separated : ∀ i : Fin n, spec.block.start + d + 2 ≤ i.val →
    spec.clusterPoint δ spec.localRight < spec.nodes.point i

/-- The first fixed node to the right of a non-right-endpoint block. -/
def rightExteriorIndex (hright : spec.block.start + d + 2 < n) : Fin n :=
  ⟨spec.block.start + d + 2, hright⟩

/-- The last fixed node to the left of a block not touching the left endpoint. -/
def leftExteriorIndex (hleft : 0 < spec.block.start) : Fin n :=
  ⟨spec.block.start - 1, by
    have hfit := spec.block.fits
    omega⟩

@[simp]
lemma rightExteriorIndex_val (hright : spec.block.start + d + 2 < n) :
    (spec.rightExteriorIndex hright).val = spec.block.start + d + 2 :=
  rfl

@[simp]
lemma leftExteriorIndex_val (hleft : 0 < spec.block.start) :
    (spec.leftExteriorIndex hleft).val = spec.block.start - 1 :=
  rfl

/-- Explicit small-scale criterion for a left-anchored block (left endpoint
or interior). -/
lemma admissible_of_not_right {δ : ℝ}
    (hplace : spec.placement ≠ .rightEndpoint)
    (hright : spec.block.start + d + 2 < n)
    (hδ : 0 < δ)
    (hsmall : spec.anchor + δ < spec.nodes.point (spec.rightExteriorIndex hright)) :
    spec.Admissible δ := by
  have hanchor : spec.anchor = spec.nodes.point spec.firstIndex := by
    cases hp : spec.placement <;> simp_all [anchor]
  have hoff_nonneg : ∀ k, 0 ≤ spec.offset k := by
    intro k
    cases hp : spec.placement <;> simp_all [offset, spec.pattern_point_nonneg k]
  have hoff_le : ∀ k, spec.offset k ≤ 1 := by
    intro k
    cases hp : spec.placement <;> simp_all [offset, spec.pattern_point_le_one k]
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro k
    have hlower : spec.anchor ≤ spec.clusterPoint δ k := by
      simp only [clusterPoint]
      nlinarith [mul_nonneg hδ.le (hoff_nonneg k)]
    have hupper : spec.clusterPoint δ k ≤ spec.anchor + δ := by
      simp only [clusterPoint]
      nlinarith [mul_le_mul_of_nonneg_left (hoff_le k) hδ.le]
    constructor
    · exact (spec.nodes.neg_one_le spec.firstIndex).trans
        (by simpa only [hanchor] using hlower)
    · exact hupper.trans hsmall.le |>.trans (spec.nodes.le_one _)
  · intro i hi
    rw [clusterPoint, spec.offset_localLeft, ite_eq_right hplace, mul_zero, add_zero,
      hanchor]
    exact spec.nodes.strictMono (by simpa only [Fin.lt_def, spec.firstIndex_val] using hi)
  · intro i hi
    rw [clusterPoint, spec.offset_localRight, ite_eq_right hplace, mul_one]
    exact hsmall.trans_le (spec.nodes.strictMono.monotone (by
      simpa only [Fin.le_iff_val_le_val, spec.rightExteriorIndex_val] using hi))

/-- Every left-anchored nonterminal block is admissible at all sufficiently
small positive scales. -/
theorem exists_small_admissible_of_not_right
    (hplace : spec.placement ≠ .rightEndpoint)
    (hright : spec.block.start + d + 2 < n) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → spec.Admissible δ := by
  let η := spec.nodes.point (spec.rightExteriorIndex hright) - spec.anchor
  have hη : 0 < η := by
    dsimp only [η]
    rw [show spec.anchor = spec.nodes.point spec.firstIndex by
      cases hp : spec.placement <;> simp_all [anchor]]
    exact sub_pos.mpr (spec.nodes.strictMono (by
      simp only [Fin.lt_def, spec.firstIndex_val, spec.rightExteriorIndex_val]
      omega))
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  apply spec.admissible_of_not_right hplace hright hδ
  dsimp only [η] at hδη ⊢
  linarith

/-- Explicit small-scale criterion for a right-endpoint block. -/
lemma admissible_of_right {δ : ℝ}
    (hplace : spec.placement = .rightEndpoint)
    (hleft : 0 < spec.block.start)
    (hend : spec.block.start + d + 2 = n)
    (hδ : 0 < δ)
    (hsmall : spec.nodes.point (spec.leftExteriorIndex hleft) < spec.anchor - δ) :
    spec.Admissible δ := by
  have hanchor : spec.anchor = spec.nodes.point spec.lastIndex := by simp [anchor, hplace]
  have hoff_nonneg : ∀ k, -1 ≤ spec.offset k := fun k => (spec.offset_mem_Icc k).1
  have hoff_le : ∀ k, spec.offset k ≤ 0 := by
    intro k
    simp [offset, hplace]
    exact spec.pattern_point_le_one k
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro k
    have hlower : spec.anchor - δ ≤ spec.clusterPoint δ k := by
      simp only [clusterPoint]
      nlinarith [mul_le_mul_of_nonneg_left (hoff_nonneg k) hδ.le]
    have hupper : spec.clusterPoint δ k ≤ spec.anchor := by
      simp only [clusterPoint]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le (hoff_le k)]
    constructor
    · exact (spec.nodes.neg_one_le _).trans hsmall.le |>.trans hlower
    · exact hupper.trans (by simpa only [hanchor] using spec.nodes.le_one spec.lastIndex)
  · intro i hi
    rw [clusterPoint, spec.offset_localLeft, ite_eq_left hplace, mul_neg, mul_one]
    simpa only [sub_eq_add_neg] using
      (spec.nodes.strictMono.monotone (by
      simpa only [Fin.le_iff_val_le_val, spec.leftExteriorIndex_val] using
        (show i.val ≤ spec.block.start - 1 by omega))).trans_lt hsmall
  · intro i hi
    have : n ≤ i.val := by omega
    exact (Nat.not_lt_of_ge this i.isLt).elim

/-- Every right-endpoint block is admissible at all sufficiently small
positive scales. -/
theorem exists_small_admissible_of_right
    (hplace : spec.placement = .rightEndpoint)
    (hleft : 0 < spec.block.start)
    (hend : spec.block.start + d + 2 = n) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → spec.Admissible δ := by
  let η := spec.anchor - spec.nodes.point (spec.leftExteriorIndex hleft)
  have hη : 0 < η := by
    dsimp only [η]
    rw [show spec.anchor = spec.nodes.point spec.lastIndex by simp [anchor, hplace]]
    exact sub_pos.mpr (spec.nodes.strictMono (by
      simp only [Fin.lt_def, spec.leftExteriorIndex_val, spec.lastIndex_val]
      omega))
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  apply spec.admissible_of_right hplace hleft hend hδ
  dsimp only [η] at hδη ⊢
  linarith

lemma point_strictMono {δ : ℝ} (hδ : spec.Admissible δ) :
    StrictMono (spec.point δ) := by
  intro i j hij
  by_cases hi : spec.block.Mem i
  · by_cases hj : spec.block.Mem j
    · rw [show spec.point δ i = spec.clusterPoint δ (spec.block.localIndex i hi) by
          simp [point, hi],
        show spec.point δ j = spec.clusterPoint δ (spec.block.localIndex j hj) by
          simp [point, hj]]
      exact spec.clusterPoint_strictMono hδ.scale_pos
        (spec.block.localIndex_lt_localIndex hi hj hij)
    · have hjright : spec.block.start + d + 2 ≤ j.val := by
        simp only [ConsecutiveBlock.Mem] at hi hj
        omega
      rw [spec.point_of_not_mem δ hj]
      calc
        spec.point δ i =
            spec.clusterPoint δ (spec.block.localIndex i hi) := by simp [point, hi]
        _ ≤ spec.clusterPoint δ spec.localRight :=
          (spec.clusterPoint_strictMono hδ.scale_pos).monotone (Fin.le_last _)
        _ < spec.nodes.point j := hδ.right_separated j hjright
  · by_cases hj : spec.block.Mem j
    · have hileft : i.val < spec.block.start := by
        simp only [ConsecutiveBlock.Mem] at hi hj
        omega
      rw [spec.point_of_not_mem δ hi]
      calc
        spec.nodes.point i < spec.clusterPoint δ spec.localLeft :=
          hδ.left_separated i hileft
        _ ≤ spec.clusterPoint δ (spec.block.localIndex j hj) :=
          (spec.clusterPoint_strictMono hδ.scale_pos).monotone (Fin.zero_le _)
        _ = spec.point δ j := by simp [point, hj]
    · rw [spec.point_of_not_mem δ hi, spec.point_of_not_mem δ hj]
      exact spec.nodes.strictMono hij

/-- The resulting strictly ordered comparison array. -/
def orderedNodes (δ : ℝ) (hδ : spec.Admissible δ) : OrderedNodes n where
  point := spec.point δ
  injective := (spec.point_strictMono hδ).injective
  mem_Icc i := by
    by_cases hi : spec.block.Mem i
    · simpa [point, hi] using hδ.mem_Icc (spec.block.localIndex i hi)
    · simpa [point, hi] using spec.nodes.mem_Icc i
  strictMono := spec.point_strictMono hδ

@[simp]
lemma orderedNodes_point (δ : ℝ) (hδ : spec.Admissible δ) (i : Fin n) :
    (spec.orderedNodes δ hδ).point i = spec.point δ i :=
  rfl

/-- A left-anchored collapse fixes the first node of its block. -/
lemma first_point_fixed_of_not_right (δ : ℝ)
    (hplace : spec.placement ≠ .rightEndpoint) :
    spec.point δ spec.firstIndex = spec.nodes.point spec.firstIndex := by
  rw [show spec.firstIndex = spec.block.index spec.localLeft by rfl,
    spec.point_index]
  simp [clusterPoint, anchor, offset, firstIndex, localLeft,
    spec.pattern.left_endpoint]

/-- A right-endpoint collapse fixes the last node of its block. -/
lemma last_point_fixed_of_right (δ : ℝ)
    (hplace : spec.placement = .rightEndpoint) :
    spec.point δ spec.lastIndex = spec.nodes.point spec.lastIndex := by
  rw [show spec.lastIndex = spec.block.index spec.localRight by rfl,
    spec.point_index]
  simp [clusterPoint, anchor, offset, hplace, lastIndex, localRight,
    spec.pattern.right_endpoint]

/-- In each of the three genuinely collapsible cases, both extreme nodes of
the full array remain fixed for every scale. -/
lemma extreme_points_fixed_of_not_full (δ : ℝ)
    (hplace : spec.placement ≠ .full) :
    spec.point δ spec.globalLeft = spec.nodes.point spec.globalLeft ∧
      spec.point δ spec.globalRight = spec.nodes.point spec.globalRight := by
  cases hp : spec.placement
  · exact (hplace hp).elim
  · have hv : spec.block.start = 0 ∧ spec.block.start + d + 2 < n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    have hleft : spec.globalLeft = spec.firstIndex := by
      apply Fin.ext
      simp [hv.1]
    constructor
    · rw [hleft]
      exact spec.first_point_fixed_of_not_right δ (by simp [hp])
    · apply spec.point_of_not_mem
      simp only [ConsecutiveBlock.Mem, spec.globalRight_val]
      omega
  · have hv : 0 < spec.block.start ∧ spec.block.start + d + 2 = n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    have hright : spec.globalRight = spec.lastIndex := by
      apply Fin.ext
      simp only [spec.globalRight_val, spec.lastIndex_val]
      omega
    constructor
    · apply spec.point_of_not_mem
      simp only [ConsecutiveBlock.Mem, spec.globalLeft_val]
      omega
    · rw [hright]
      exact spec.last_point_fixed_of_right δ hp
  · have hv : 0 < spec.block.start ∧ spec.block.start + d + 2 < n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    constructor <;> apply spec.point_of_not_mem
    · simp only [ConsecutiveBlock.Mem, spec.globalLeft_val]
      omega
    · simp only [ConsecutiveBlock.Mem, spec.globalRight_val]
      omega

/-- In the full-block case, preserving both endpoints forces the unique
scale equal to the original endpoint distance. -/
def fullScale : ℝ := spec.nodes.point spec.lastIndex - spec.nodes.point spec.firstIndex

lemma fullScale_pos (_hfull : spec.placement = .full) : 0 < spec.fullScale := by
  unfold fullScale
  exact sub_pos.mpr (spec.nodes.strictMono (by simp [Fin.lt_def, firstIndex_val, lastIndex_val]))

lemma last_point_fixed_full (hfull : spec.placement = .full) :
    spec.point spec.fullScale spec.lastIndex = spec.nodes.point spec.lastIndex := by
  rw [show spec.lastIndex = spec.block.index spec.localRight by rfl,
    spec.point_index]
  simp [clusterPoint, anchor, offset, hfull, fullScale, firstIndex, lastIndex, localRight,
    spec.pattern.right_endpoint]

/-- The full block has one endpoint-preserving admissible scale, namely the
original endpoint distance.  It is not a small-scale family. -/
lemma admissible_full (hfull : spec.placement = .full) :
    spec.Admissible spec.fullScale := by
  have hv : spec.block.start = 0 ∧ spec.block.start + d + 2 = n := by
    simpa [Placement.Valid, hfull, Nat.add_assoc] using spec.placement_valid
  have hscale := spec.fullScale_pos hfull
  have hleft : spec.clusterPoint spec.fullScale spec.localLeft =
      spec.nodes.point spec.firstIndex := by
    rw [← spec.point_index]
    exact spec.first_point_fixed_of_not_right spec.fullScale (by simp [hfull])
  have hright : spec.clusterPoint spec.fullScale spec.localRight =
      spec.nodes.point spec.lastIndex := by
    rw [← spec.point_index]
    exact spec.last_point_fixed_full hfull
  refine ⟨hscale, ?_, ?_, ?_⟩
  · intro k
    have hkleft : spec.clusterPoint spec.fullScale spec.localLeft ≤
        spec.clusterPoint spec.fullScale k :=
      (spec.clusterPoint_strictMono hscale).monotone (Fin.zero_le k)
    have hkright : spec.clusterPoint spec.fullScale k ≤
        spec.clusterPoint spec.fullScale spec.localRight :=
      (spec.clusterPoint_strictMono hscale).monotone (Fin.le_last k)
    exact ⟨(spec.nodes.neg_one_le spec.firstIndex).trans (by rwa [hleft] at hkleft),
      hkright.trans (by rw [hright]; exact spec.nodes.le_one spec.lastIndex)⟩
  · intro i hi
    omega
  · intro i hi
    have : n ≤ i.val := by omega
    exact (Nat.not_lt_of_ge this i.isLt).elim

lemma extreme_points_fixed_full (hfull : spec.placement = .full) :
    spec.point spec.fullScale spec.globalLeft = spec.nodes.point spec.globalLeft ∧
      spec.point spec.fullScale spec.globalRight = spec.nodes.point spec.globalRight := by
  have hv : spec.block.start = 0 ∧ spec.block.start + d + 2 = n := by
    simpa [Placement.Valid, hfull, Nat.add_assoc] using spec.placement_valid
  have hleft : spec.globalLeft = spec.firstIndex := by
    apply Fin.ext
    simp [hv.1]
  have hright : spec.globalRight = spec.lastIndex := by
    apply Fin.ext
    simp only [spec.globalRight_val, spec.lastIndex_val]
    omega
  constructor
  · rw [hleft]
    exact spec.first_point_fixed_of_not_right spec.fullScale (by simp [hfull])
  · rw [hright]
    exact spec.last_point_fixed_full hfull

end Spec

end

end Collapse
end

/-! ### Upstream module `Erdos1153/Density/ConsecutiveBlock.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The central sparse indices form a consecutive block

For an ordered node family, the preimage of the interval `J₁` is an interval
of indices.  This file identifies its increasing `Finset` enumeration with
the literal offset enumeration used by `Collapse.ConsecutiveBlock`.
-/

namespace Density

open Erdos1153.Collapse

noncomputable section

/-- Membership in `sparseIndices` is order-convex for ordered nodes. -/
lemma sparseIndices_mem_of_between {n : ℕ} (nodes : OrderedNodes n) (a b : ℝ)
    {i j k : Fin n} (hi : i ∈ sparseIndices nodes.toNodeFamily a b)
    (hk : k ∈ sparseIndices nodes.toNodeFamily a b) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ sparseIndices nodes.toNodeFamily a b := by
  have hi' : nodes.point i ∈ Set.Icc (j1Left a b) (j1Right a b) := by
    simpa only [sparseIndices, mem_insideIndices] using hi
  have hk' : nodes.point k ∈ Set.Icc (j1Left a b) (j1Right a b) := by
    simpa only [sparseIndices, mem_insideIndices] using hk
  have hleft : nodes.point i ≤ nodes.point j := nodes.strictMono.monotone hij
  have hright : nodes.point j ≤ nodes.point k := nodes.strictMono.monotone hjk
  simpa only [sparseIndices, mem_insideIndices] using
    (show nodes.point j ∈ Set.Icc (j1Left a b) (j1Right a b) from
      ⟨hi'.1.trans hleft, hright.trans hk'.2⟩)

/-- A nonempty sparse index set is exactly the finite index interval between
its minimum and maximum. -/
lemma sparseIndices_eq_Icc_min'_max' {n : ℕ} (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty) :
    sparseIndices nodes.toNodeFamily a b =
      Finset.Icc
        ((sparseIndices nodes.toNodeFamily a b).min' hS)
        ((sparseIndices nodes.toNodeFamily a b).max' hS) := by
  let S := sparseIndices nodes.toNodeFamily a b
  ext i
  constructor
  · intro hi
    exact Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  · intro hi
    have hi' := Finset.mem_Icc.mp hi
    exact sparseIndices_mem_of_between nodes a b
      (S.min'_mem hS) (S.max'_mem hS) hi'.1 hi'.2

/-- The literal consecutive block occupied by a nonempty sparse index set. -/
noncomputable def sparseConsecutiveBlock {n : ℕ} (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty) :
    ConsecutiveBlock n (sparseIndices nodes.toNodeFamily a b).card where
  start := ((sparseIndices nodes.toNodeFamily a b).min' hS).val
  fits := by
    let S := sparseIndices nodes.toNodeFamily a b
    let lo := S.min' hS
    let hi := S.max' hS
    have hSI : S = Finset.Icc lo hi := sparseIndices_eq_Icc_min'_max' nodes a b hS
    have hcard : S.card = hi.val + 1 - lo.val := by
      rw [hSI, Fin.card_Icc]
    have hlohi : lo.val ≤ hi.val := by
      exact_mod_cast S.min'_le_max' hS
    have hhilt : hi.val < n := hi.isLt
    change lo.val + S.card ≤ n
    omega

@[simp]
lemma sparseConsecutiveBlock_start {n : ℕ} (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty) :
    (sparseConsecutiveBlock nodes a b hS).start =
      ((sparseIndices nodes.toNodeFamily a b).min' hS).val :=
  rfl

/-- Every literal block index belongs to the sparse index set. -/
lemma sparseConsecutiveBlock_index_mem {n : ℕ} (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (k : Fin (sparseIndices nodes.toNodeFamily a b).card) :
    (sparseConsecutiveBlock nodes a b hS).index k ∈
      sparseIndices nodes.toNodeFamily a b := by
  let S := sparseIndices nodes.toNodeFamily a b
  let lo := S.min' hS
  let hi := S.max' hS
  have hSI : S = Finset.Icc lo hi := sparseIndices_eq_Icc_min'_max' nodes a b hS
  have hcard : S.card = hi.val + 1 - lo.val := by
    rw [hSI, Fin.card_Icc]
  have hlohi : lo.val ≤ hi.val := by
    exact_mod_cast S.min'_le_max' hS
  change (sparseConsecutiveBlock nodes a b hS).index k ∈ S
  rw [hSI, Finset.mem_Icc]
  constructor
  · simp only [Fin.le_iff_val_le_val, Collapse.ConsecutiveBlock.index_val,
      sparseConsecutiveBlock_start]
    exact Nat.le_add_right lo.val k.val
  · simp only [Fin.le_iff_val_le_val, Collapse.ConsecutiveBlock.index_val,
      sparseConsecutiveBlock_start]
    have hk : k.val < S.card := by simpa only [S] using k.isLt
    change lo.val + k.val ≤ hi.val
    omega

/-- Every point indexed by the block lies in `J₁`.  In particular this
contains both endpoints of every internal block gap. -/
lemma sparseConsecutiveBlock_point_mem_j1 {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (k : Fin (sparseIndices nodes.toNodeFamily a b).card) :
    nodes.point ((sparseConsecutiveBlock nodes a b hS).index k) ∈
      Set.Icc (j1Left a b) (j1Right a b) := by
  simpa only [sparseIndices, mem_insideIndices] using
    sparseConsecutiveBlock_index_mem nodes a b hS k

/-- The closed hull between any two block nodes stays in `J₁`.  This
form is also useful when the chosen two nodes are not adjacent. -/
lemma sparseConsecutiveBlock_hull_subset_j1 {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (i j : Fin (sparseIndices nodes.toNodeFamily a b).card) :
    Set.Icc
        (nodes.point ((sparseConsecutiveBlock nodes a b hS).index i))
        (nodes.point ((sparseConsecutiveBlock nodes a b hS).index j)) ⊆
      Set.Icc (j1Left a b) (j1Right a b) := by
  intro x hx
  have hi := sparseConsecutiveBlock_point_mem_j1 nodes a b hS i
  have hj := sparseConsecutiveBlock_point_mem_j1 nodes a b hS j
  exact ⟨hi.1.trans hx.1, hx.2.trans hj.2⟩

/-- A local internal gap of the sparse block, regarded as the corresponding
global nodal gap. -/
def sparseConsecutiveBlockGapIndex {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) : Fin (n - 1) :=
  ⟨(sparseConsecutiveBlock nodes a b hS).start + g.val, by
    have hg := g.isLt
    have hfits := (sparseConsecutiveBlock nodes a b hS).fits
    omega⟩

@[simp]
lemma sparseConsecutiveBlockGapIndex_val {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) :
    (sparseConsecutiveBlockGapIndex nodes a b hS g).val =
      (sparseConsecutiveBlock nodes a b hS).start + g.val :=
  rfl

lemma gapLeftIndex_sparseConsecutiveBlockGapIndex {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) :
    gapLeftIndex (sparseConsecutiveBlockGapIndex nodes a b hS g) =
      (sparseConsecutiveBlock nodes a b hS).index (gapLeftIndex g) := by
  apply Fin.ext
  simp only [gapLeftIndex_val, sparseConsecutiveBlockGapIndex_val,
    Collapse.ConsecutiveBlock.index_val]

lemma gapRightIndex_sparseConsecutiveBlockGapIndex {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) :
    gapRightIndex (sparseConsecutiveBlockGapIndex nodes a b hS g) =
      (sparseConsecutiveBlock nodes a b hS).index (gapRightIndex g) := by
  apply Fin.ext
  simp only [gapRightIndex_val, sparseConsecutiveBlockGapIndex_val,
    Collapse.ConsecutiveBlock.index_val]
  omega

/-- Every internal closed nodal gap of the sparse block lies in `J₁`. -/
lemma sparseConsecutiveBlock_closedGap_subset_j1 {n : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) :
    closedGap nodes (sparseConsecutiveBlockGapIndex nodes a b hS g) ⊆
      Set.Icc (j1Left a b) (j1Right a b) := by
  rw [closedGap, gapLeftIndex_sparseConsecutiveBlockGapIndex,
    gapRightIndex_sparseConsecutiveBlockGapIndex]
  exact sparseConsecutiveBlock_hull_subset_j1 nodes a b hS
    (gapLeftIndex g) (gapRightIndex g)

/-- Every internal closed nodal gap of the sparse block lies in `[a,b]`. -/
lemma sparseConsecutiveBlock_closedGap_subset_Icc {n : ℕ}
    (nodes : OrderedNodes n) {a b : ℝ} (hab : a < b)
    (hS : (sparseIndices nodes.toNodeFamily a b).Nonempty)
    (g : Fin ((sparseIndices nodes.toNodeFamily a b).card - 1)) :
    closedGap nodes (sparseConsecutiveBlockGapIndex nodes a b hS g) ⊆
      Set.Icc a b :=
  (sparseConsecutiveBlock_closedGap_subset_j1 nodes a b hS g).trans
    (j1_subset_Icc hab)

end

end Density
end

/-! ### Upstream module `Erdos1153/Collapse/ClusterLimit.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Algebra and internal limits for a collapsed block

The factorization here is the literal one from the block-collapse proof.
For a clustered cardinal function, the factors over fixed exterior nodes
form `E(X) / E(yₖ)` and the remaining factors form the cardinal function of
the affine cluster.  Rescaling by the cluster diameter identifies the latter
factor exactly with the supplied endpoint pattern.
-/

namespace Collapse

open _root_.Polynomial _root_.Set
open Erdos1153.DeBoorPinkus
noncomputable section

namespace Spec

variable {n d : ℕ} (spec : Spec n d)

/-- Product over the fixed exterior nodes. -/
def exteriorPolynomial : ℝ[X] :=
  ∏ j ∈ spec.block.exterior, (Polynomial.X - Polynomial.C (spec.nodes.point j))

lemma exteriorPolynomial_eval (x : ℝ) :
    spec.exteriorPolynomial.eval x =
      ∏ j ∈ spec.block.exterior, (x - spec.nodes.point j) := by
  rw [exteriorPolynomial, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp

/-- The exterior factor in a clustered cardinal function. -/
def exteriorRatio (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  spec.exteriorPolynomial.eval x /
    spec.exteriorPolynomial.eval (spec.clusterPoint δ k)

/-- The product of normalized linear factors contributed by the cluster. -/
def clusterCardinal (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.erase k,
    (x - spec.clusterPoint δ l) /
      (spec.clusterPoint δ k - spec.clusterPoint δ l)

/-- The literal cardinal product of the full collapsed point family.  This
definition does not require ordering; `fullCardinal_eq_lagrangeFundamental`
below identifies it with the project Lebesgue interface once admissibility is
supplied. -/
def fullCardinal (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase (spec.block.index k),
    (x - spec.point δ j) /
      (spec.point δ (spec.block.index k) - spec.point δ j)

lemma exteriorRatio_eq_product (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) :
    spec.exteriorRatio δ k x =
      ∏ j ∈ spec.block.exterior,
        (x - spec.nodes.point j) /
          (spec.clusterPoint δ k - spec.nodes.point j) := by
  simp only [exteriorRatio, spec.exteriorPolynomial_eval, Finset.prod_div_distrib]

private lemma filter_not_mem_erase_index (k : Fin (d + 2)) :
    (Finset.univ.erase (spec.block.index k)).filter
        (fun j => ¬ spec.block.Mem j) = spec.block.exterior := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    ConsecutiveBlock.mem_exterior]
  constructor
  · exact fun h => h.2
  · intro hjnot
    refine ⟨?_, hjnot⟩
    intro hj
    apply hjnot
    rw [hj]
    exact spec.block.mem_index k

private lemma inside_filter_eq_image (k : Fin (d + 2)) :
    (Finset.univ.erase (spec.block.index k)).filter spec.block.Mem =
      (Finset.univ.erase k).image spec.block.index := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_image]
  constructor
  · rintro ⟨hjk, hjmem⟩
    refine ⟨spec.block.localIndex j hjmem, ?_, spec.block.index_localIndex j hjmem⟩
    intro hlocal
    apply hjk
    rw [← spec.block.index_localIndex j hjmem, hlocal]
  · rintro ⟨l, hlk, rfl⟩
    exact ⟨fun h => hlk (spec.block.index_injective h), spec.block.mem_index l⟩

private lemma inside_product_eq_clusterCardinal
    (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) :
    (∏ j ∈ (Finset.univ.erase (spec.block.index k)).filter spec.block.Mem,
      (x - spec.point δ j) /
        (spec.point δ (spec.block.index k) - spec.point δ j)) =
      spec.clusterCardinal δ k x := by
  classical
  unfold clusterCardinal
  rw [spec.inside_filter_eq_image k,
    Finset.prod_image spec.block.index_injective.injOn]
  apply Finset.prod_congr rfl
  intro l hl
  simp only [spec.point_index]

/-- Exact algebraic factorization of every clustered cardinal function into
the exterior ratio and the affine-cluster cardinal function. -/
theorem fullCardinal_factorization (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) :
    spec.fullCardinal δ k x =
      spec.exteriorRatio δ k x * spec.clusterCardinal δ k x := by
  classical
  let s := Finset.univ.erase (spec.block.index k)
  let p : Fin n → Prop := spec.block.Mem
  let f : Fin n → ℝ := fun j =>
    (x - spec.point δ j) /
      (spec.point δ (spec.block.index k) - spec.point δ j)
  rw [fullCardinal]
  change (∏ j ∈ s, f j) = _
  rw [← Finset.prod_filter_not_mul_prod_filter s p f]
  congr 1
  · rw [show s.filter (fun j => ¬p j) = spec.block.exterior by
        exact spec.filter_not_mem_erase_index k]
    rw [spec.exteriorRatio_eq_product]
    apply Finset.prod_congr rfl
    intro j hj
    have hjnot : ¬ spec.block.Mem j := by simpa using hj
    simp only [f]
    rw [spec.point_of_not_mem δ hjnot, spec.point_index]
  · exact spec.inside_product_eq_clusterCardinal δ k x

/-- The full product is the project fundamental function for every admissible
collapsed ordered array. -/
lemma fullCardinal_eq_lagrangeFundamental (δ : ℝ) (hδ : spec.Admissible δ)
    (k : Fin (d + 2)) (x : ℝ) :
    spec.fullCardinal δ k x =
      lagrangeFundamental (spec.orderedNodes δ hδ).toNodeFamily
        (spec.block.index k) x := by
  rfl

private lemma offset_sub_offset (k l : Fin (d + 2)) :
    spec.offset k - spec.offset l = spec.pattern.point k - spec.pattern.point l := by
  cases hplace : spec.placement <;> simp [offset, hplace]

/-- The real rescaled coordinate corresponding to a pattern coordinate.
Right-endpoint clusters use coordinates in `[-1,0]`; all other clusters use
coordinates in `[0,1]`. -/
def patternOffset (z : ℝ) : ℝ :=
  if spec.placement = .rightEndpoint then z - 1 else z

lemma patternOffset_monotone : Monotone spec.patternOffset := by
  intro x y hxy
  cases hplace : spec.placement <;> simp [patternOffset, hplace] <;> linarith

private lemma patternOffset_sub_offset (z : ℝ) (l : Fin (d + 2)) :
    spec.patternOffset z - spec.offset l = z - spec.pattern.point l := by
  cases hplace : spec.placement <;> simp [patternOffset, offset, hplace]

lemma patternOffset_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    spec.patternOffset z ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · cases hplace : spec.placement <;> simp [patternOffset, hplace] <;>
      linarith [hz.1, hz.2]
  · cases hplace : spec.placement <;> simp [patternOffset, hplace] <;>
      linarith [hz.1, hz.2]

/-- Rescaling the cluster interval removes the affine transformation exactly:
the cluster factor is the cardinal function of the supplied pattern. -/
theorem clusterCardinal_rescale (δ z : ℝ) (hδ : δ ≠ 0)
    (k : Fin (d + 2)) :
    spec.clusterCardinal δ k (spec.anchor + δ * spec.patternOffset z) =
      lagrangeFundamental spec.pattern.toNodeFamily k z := by
  classical
  unfold clusterCardinal lagrangeFundamental
  apply Finset.prod_congr rfl
  intro l hl
  have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
  have hkl : k ≠ l := fun h => hlk h.symm
  have hpat : spec.pattern.point k - spec.pattern.point l ≠ 0 := by
    intro h
    apply hkl
    apply spec.pattern.injective
    linarith
  rw [clusterPoint, clusterPoint]
  have hoff := spec.offset_sub_offset k l
  have hoffz := spec.patternOffset_sub_offset z l
  rw [show (spec.anchor + δ * spec.patternOffset z -
        (spec.anchor + δ * spec.offset l)) =
      δ * (spec.patternOffset z - spec.offset l) by ring,
    show (spec.anchor + δ * spec.offset k -
        (spec.anchor + δ * spec.offset l)) =
      δ * (spec.offset k - spec.offset l) by ring,
    hoffz, hoff, mul_div_mul_left _ _ hδ]

lemma anchor_ne_exterior {j : Fin n} (hj : j ∈ spec.block.exterior) :
    spec.anchor ≠ spec.nodes.point j := by
  have hjnot : ¬ spec.block.Mem j := by simpa using hj
  intro heq
  cases hplace : spec.placement
  · have hindex : spec.firstIndex = j := spec.nodes.injective (by
      simpa [anchor, hplace] using heq)
    apply hjnot
    rw [← hindex]
    exact spec.block.mem_index spec.localLeft
  · have hindex : spec.firstIndex = j := spec.nodes.injective (by
      simpa [anchor, hplace] using heq)
    apply hjnot
    rw [← hindex]
    exact spec.block.mem_index spec.localLeft
  · have hindex : spec.lastIndex = j := spec.nodes.injective (by
      simpa [anchor, hplace] using heq)
    apply hjnot
    rw [← hindex]
    exact spec.block.mem_index spec.localRight
  · have hindex : spec.firstIndex = j := spec.nodes.injective (by
      simpa [anchor, hplace] using heq)
    apply hjnot
    rw [← hindex]
    exact spec.block.mem_index spec.localLeft

lemma exteriorPolynomial_eval_anchor_ne_zero :
    spec.exteriorPolynomial.eval spec.anchor ≠ 0 := by
  rw [spec.exteriorPolynomial_eval, Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (spec.anchor_ne_exterior hj)

/-- The exterior ratio tends to one uniformly in the pattern coordinate and
in the finitely many clustered cardinal functions.  This is an explicit
epsilon estimate, not a postulated compact-convergence principle. -/
theorem uniform_exteriorRatio_tendsto_one :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ δ : ℝ, |δ| < η → ∀ z ∈ Set.Icc (0 : ℝ) 1,
        ∀ k : Fin (d + 2),
          |spec.exteriorRatio δ k
              (spec.anchor + δ * spec.patternOffset z) - 1| < ε := by
  intro ε hε
  let F : ℝ × ℝ → ℝ := fun q =>
    spec.exteriorPolynomial.eval (spec.anchor + q.1) /
      spec.exteriorPolynomial.eval (spec.anchor + q.2)
  have hnum : ContinuousAt
      (fun q : ℝ × ℝ => spec.exteriorPolynomial.eval (spec.anchor + q.1)) (0, 0) :=
    (spec.exteriorPolynomial.continuous.comp
      (continuous_const.add continuous_fst)).continuousAt
  have hden : ContinuousAt
      (fun q : ℝ × ℝ => spec.exteriorPolynomial.eval (spec.anchor + q.2)) (0, 0) :=
    (spec.exteriorPolynomial.continuous.comp
      (continuous_const.add continuous_snd)).continuousAt
  have hF : ContinuousAt F (0, 0) :=
    hnum.div hden (by simpa using spec.exteriorPolynomial_eval_anchor_ne_zero)
  obtain ⟨η, hη, hnear⟩ := (Metric.continuousAt_iff.mp hF) ε hε
  refine ⟨η, hη, ?_⟩
  intro δ hδ z hz k
  have hzoff := spec.patternOffset_mem_Icc hz
  have hkoff := spec.offset_mem_Icc k
  have hzabs : |spec.patternOffset z| ≤ 1 := by
    rw [abs_le]
    exact hzoff
  have hkabs : |spec.offset k| ≤ 1 := by
    rw [abs_le]
    exact hkoff
  have hpair : dist (δ * spec.patternOffset z, δ * spec.offset k) (0, 0) < η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · have h := (mul_le_mul_of_nonneg_left hzabs (abs_nonneg δ)).trans_lt
          (by simpa using hδ)
      simpa only [sub_zero, abs_mul] using h
    · have h := (mul_le_mul_of_nonneg_left hkabs (abs_nonneg δ)).trans_lt
          (by simpa using hδ)
      simpa only [sub_zero, abs_mul] using h
  have hout := hnear hpair
  have hFzero : F (0, 0) = 1 := by
    simp [F, spec.exteriorPolynomial_eval_anchor_ne_zero]
  simpa only [F, exteriorRatio, clusterPoint, hFzero, Real.dist_eq] using hout

/-- A fixed positive bound for every pattern cardinal function on `[0,1]`. -/
def patternBound : ℝ :=
  max 1 (lebesgueOn spec.pattern.toNodeFamily 0 1)

lemma patternBound_pos : 0 < spec.patternBound :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma abs_patternCardinal_le_patternBound (k : Fin (d + 2))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |lagrangeFundamental spec.pattern.toNodeFamily k z| ≤ spec.patternBound := by
  have hterm : |lagrangeFundamental spec.pattern.toNodeFamily k z| ≤
      lebesgueFunction spec.pattern.toNodeFamily z := by
    unfold lebesgueFunction
    exact Finset.single_le_sum
      (fun i _ => abs_nonneg (lagrangeFundamental spec.pattern.toNodeFamily i z))
      (Finset.mem_univ k)
  obtain ⟨t, ht, heq, hmax⟩ :=
    exists_lebesgueOn_eq_and_ge spec.pattern.toNodeFamily (by norm_num : (0 : ℝ) ≤ 1)
  exact hterm.trans ((hmax z hz).trans (by rw [← heq]; exact le_max_right _ _))

/-- Sum of the absolute values of only the clustered cardinal functions. -/
def clusterContribution (δ z : ℝ) : ℝ :=
  ∑ k : Fin (d + 2),
    |spec.fullCardinal δ k (spec.anchor + δ * spec.patternOffset z)|

/-- The clustered part of the full Lebesgue function converges uniformly to
the pattern Lebesgue function throughout the rescaled cluster. -/
theorem uniform_clusterContribution_tendsto_pattern :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ δ : ℝ, 0 < δ → δ < η → ∀ z ∈ Set.Icc (0 : ℝ) 1,
        |spec.clusterContribution δ z -
          lebesgueFunction spec.pattern.toNodeFamily z| < ε := by
  intro ε hε
  have hr : (0 : ℝ) < d + 2 := by positivity
  have hM := spec.patternBound_pos
  obtain ⟨η, hη, hratio⟩ := spec.uniform_exteriorRatio_tendsto_one
    (ε / ((d + 2 : ℝ) * spec.patternBound))
    (div_pos hε (mul_pos hr hM))
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη z hz
  have hδabs : |δ| < η := by simpa [abs_of_pos hδ]
  have hterm (k : Fin (d + 2)) :
      |spec.fullCardinal δ k (spec.anchor + δ * spec.patternOffset z) -
          lagrangeFundamental spec.pattern.toNodeFamily k z| <
        ε / (d + 2 : ℝ) := by
    have hR := hratio δ hδabs z hz k
    have hL := spec.abs_patternCardinal_le_patternBound k hz
    rw [spec.fullCardinal_factorization,
      spec.clusterCardinal_rescale δ z hδ.ne']
    rw [show spec.exteriorRatio δ k (spec.anchor + δ * spec.patternOffset z) *
        lagrangeFundamental spec.pattern.toNodeFamily k z -
        lagrangeFundamental spec.pattern.toNodeFamily k z =
        (spec.exteriorRatio δ k (spec.anchor + δ * spec.patternOffset z) - 1) *
          lagrangeFundamental spec.pattern.toNodeFamily k z by ring,
      abs_mul]
    calc
      |spec.exteriorRatio δ k (spec.anchor + δ * spec.patternOffset z) - 1| *
          |lagrangeFundamental spec.pattern.toNodeFamily k z| ≤
        |spec.exteriorRatio δ k (spec.anchor + δ * spec.patternOffset z) - 1| *
          spec.patternBound :=
        mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      _ < (ε / ((d + 2 : ℝ) * spec.patternBound)) * spec.patternBound :=
        mul_lt_mul_of_pos_right hR hM
      _ = ε / (d + 2 : ℝ) := by field_simp
  rw [clusterContribution, lebesgueFunction, ← Finset.sum_sub_distrib]
  calc
    |∑ k : Fin (d + 2),
        (|spec.fullCardinal δ k (spec.anchor + δ * spec.patternOffset z)| -
          |lagrangeFundamental spec.pattern.toNodeFamily k z|)| ≤
        ∑ k : Fin (d + 2),
          abs (|spec.fullCardinal δ k (spec.anchor + δ * spec.patternOffset z)| -
            |lagrangeFundamental spec.pattern.toNodeFamily k z|) :=
      Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _k : Fin (d + 2), ε / (d + 2 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ =>
        (abs_abs_sub_abs_le_abs_sub _ _).trans_lt (hterm k)
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat]
      field_simp

lemma patternOffset_point (k : Fin (d + 2)) :
    spec.patternOffset (spec.pattern.point k) = spec.offset k := by
  cases hplace : spec.placement <;> simp [patternOffset, offset, hplace]

/-- A rescaled point of a pattern gap lies in the corresponding global
cluster gap. -/
lemma rescaled_mem_closedGap (δ : ℝ) (hδ : spec.Admissible δ)
    (g : Fin (d + 1)) {z : ℝ}
    (hz : z ∈ closedGap spec.pattern.toOrderedNodes g) :
    spec.anchor + δ * spec.patternOffset z ∈
      closedGap (spec.orderedNodes δ hδ) (spec.gapIndex g) := by
  rw [closedGap, spec.gapLeftIndex_gapIndex, spec.gapRightIndex_gapIndex,
    orderedNodes_point, orderedNodes_point, spec.point_index, spec.point_index]
  constructor
  · rw [clusterPoint, ← spec.patternOffset_point (gapLeftIndex g)]
    simpa only [add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_left (spec.patternOffset_monotone hz.1)
        hδ.scale_pos.le) spec.anchor
  · rw [clusterPoint, ← spec.patternOffset_point (gapRightIndex g)]
    simpa only [add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_left (spec.patternOffset_monotone hz.2)
        hδ.scale_pos.le) spec.anchor

/-- Clustered cardinal functions form a nonnegative subsum of the full
Lebesgue function. -/
lemma clusterContribution_le_lebesgueFunction (δ : ℝ)
    (hδ : spec.Admissible δ) (z : ℝ) :
    spec.clusterContribution δ z ≤
      lebesgueFunction (spec.orderedNodes δ hδ).toNodeFamily
        (spec.anchor + δ * spec.patternOffset z) := by
  classical
  let x := spec.anchor + δ * spec.patternOffset z
  let s := Finset.univ.image spec.block.index
  have hsum :
      (∑ i ∈ s,
        |lagrangeFundamental (spec.orderedNodes δ hδ).toNodeFamily i x|) =
        spec.clusterContribution δ z := by
    rw [Finset.sum_image spec.block.index_injective.injOn]
    simp only [clusterContribution, x]
    apply Finset.sum_congr rfl
    intro k hk
    rw [spec.fullCardinal_eq_lagrangeFundamental]
  rw [← hsum, lebesgueFunction]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro i hi; simp)
    (fun i hi _ => abs_nonneg _)

/-- Any cluster contribution evaluated in a local pattern gap is bounded by
the corresponding global collapsed gap height. -/
lemma clusterContribution_le_gapHeight (δ : ℝ) (hδ : spec.Admissible δ)
    (g : Fin (d + 1)) {z : ℝ}
    (hz : z ∈ closedGap spec.pattern.toOrderedNodes g) :
    spec.clusterContribution δ z ≤
      gapHeight (spec.orderedNodes δ hδ) (spec.gapIndex g) := by
  let x := spec.anchor + δ * spec.patternOffset z
  have hx := spec.rescaled_mem_closedGap δ hδ g hz
  obtain ⟨t, ht, heq, hmax⟩ := exists_lebesgueOn_eq_and_ge
    (spec.orderedNodes δ hδ).toNodeFamily (gap_left_lt_right _ _).le
  calc
    spec.clusterContribution δ z ≤
        lebesgueFunction (spec.orderedNodes δ hδ).toNodeFamily x :=
      spec.clusterContribution_le_lebesgueFunction δ hδ z
    _ ≤ lebesgueFunction (spec.orderedNodes δ hδ).toNodeFamily t := hmax x hx
    _ = gapHeight (spec.orderedNodes δ hδ) (spec.gapIndex g) := by
      rw [gapHeight, heq]

/-- Checked internal-gap limit in the direction needed by block comparison:
every collapsed cluster gap is eventually at least the corresponding pattern
gap height minus an arbitrary positive error. -/
theorem eventually_pattern_gapHeight_sub_lt (g : Fin (d + 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        spec.pattern.height g - ε <
          gapHeight (spec.orderedNodes δ hδ) (spec.gapIndex g) := by
  obtain ⟨η, hη, hconv⟩ :=
    spec.uniform_clusterContribution_tendsto_pattern ε hε
  obtain ⟨z, hz, hheight, _⟩ :=
    exists_gapHeight_eq_eval_gapPolynomial spec.pattern.toOrderedNodes g
  have hleb : spec.pattern.height g =
      lebesgueFunction spec.pattern.toNodeFamily z := by
    rw [EndpointArray.height, hheight,
      ← lebesgueFunction_eq_eval_gapPolynomial spec.pattern.toOrderedNodes g hz]
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη hAdm
  have hclose := hconv δ hδ hδη z (by
    exact ⟨(spec.pattern_point_nonneg _).trans hz.1,
      hz.2.trans (spec.pattern_point_le_one _)⟩)
  have hlower : spec.pattern.height g - ε < spec.clusterContribution δ z := by
    rw [hleb]
    have := (abs_lt.mp hclose).1
    linarith
  exact hlower.trans_le (spec.clusterContribution_le_gapHeight δ hAdm g hz)

end Spec

end

end Collapse
end

/-! ### Upstream module `Erdos1153/Collapse/ExteriorGrowth.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Growth on exterior and bridge gaps

For a fixed point away from the cluster anchor and every fixed exterior node,
a clustered cardinal function has a nonzero continuous coefficient divided
by `δ^(d+1)`.  This file first proves that placement-independent fact, then
supplies explicit midpoint witnesses for left fixed gaps, the moving left
bridge, the moving right bridge, and right fixed gaps.

The full-block placement has no exterior gap and is excluded explicitly.
-/

namespace Collapse

noncomputable section

namespace Spec

variable {n d : ℕ} (spec : Spec n d)

/-- The nonzero pattern denominator of the `k`th clustered cardinal. -/
def clusterDenominator (k : Fin (d + 2)) : ℝ :=
  ∏ l ∈ Finset.univ.erase k, (spec.offset k - spec.offset l)

lemma clusterDenominator_ne_zero (k : Fin (d + 2)) :
    spec.clusterDenominator k ≠ 0 := by
  rw [clusterDenominator, Finset.prod_ne_zero_iff]
  intro l hl
  have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
  exact sub_ne_zero.mpr fun h => hlk (spec.offset_strictMono.injective h).symm

/-- Numerator contributed by the other clustered nodes at a fixed point. -/
def clusterNumerator (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.erase k, (x - spec.clusterPoint δ l)

/-- The coefficient left after extracting the pole `δ^-(d+1)`. -/
def blowupCoefficient (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  spec.exteriorRatio δ k x * spec.clusterNumerator δ k x /
    spec.clusterDenominator k

private lemma cluster_denominator_product (δ : ℝ) (k : Fin (d + 2)) :
    (∏ l ∈ Finset.univ.erase k,
      (spec.clusterPoint δ k - spec.clusterPoint δ l)) =
      δ ^ (d + 1) * spec.clusterDenominator k := by
  classical
  have hfactor (l : Fin (d + 2)) :
      spec.clusterPoint δ k - spec.clusterPoint δ l =
        δ * (spec.offset k - spec.offset l) := by
    simp only [clusterPoint]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  simp [clusterDenominator]

private lemma clusterCardinal_eq_numerator_div (δ : ℝ)
    (k : Fin (d + 2)) (x : ℝ) :
    spec.clusterCardinal δ k x =
      spec.clusterNumerator δ k x /
        (δ ^ (d + 1) * spec.clusterDenominator k) := by
  unfold Spec.clusterCardinal Spec.clusterNumerator
  rw [Finset.prod_div_distrib, spec.cluster_denominator_product]

/-- Exact pole extraction for a clustered cardinal function at a fixed
physical point. -/
theorem fullCardinal_eq_blowupCoefficient_div_pow
    (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) :
    spec.fullCardinal δ k x =
      spec.blowupCoefficient δ k x / δ ^ (d + 1) := by
  rw [spec.fullCardinal_factorization]
  rw [spec.clusterCardinal_eq_numerator_div]
  unfold blowupCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma continuousAt_exteriorRatio_zero (k : Fin (d + 2)) (x : ℝ) :
    ContinuousAt (fun δ => spec.exteriorRatio δ k x) 0 := by
  have hden : ContinuousAt
      (fun δ : ℝ => spec.exteriorPolynomial.eval (spec.clusterPoint δ k)) 0 :=
    spec.exteriorPolynomial.continuous.continuousAt.comp
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
  exact continuousAt_const.div hden (by
    simpa [clusterPoint] using spec.exteriorPolynomial_eval_anchor_ne_zero)

lemma continuousAt_clusterNumerator_zero (k : Fin (d + 2)) (x : ℝ) :
    ContinuousAt (fun δ => spec.clusterNumerator δ k x) 0 := by
  unfold clusterNumerator
  exact (continuous_finsetProd (Finset.univ.erase k) fun l hl =>
    continuous_const.sub
      (continuous_const.add (continuous_id.mul continuous_const))).continuousAt

lemma continuousAt_blowupCoefficient_zero (k : Fin (d + 2)) (x : ℝ) :
    ContinuousAt (fun δ => spec.blowupCoefficient δ k x) 0 := by
  unfold blowupCoefficient
  exact ((spec.continuousAt_exteriorRatio_zero k x).mul
    (spec.continuousAt_clusterNumerator_zero k x)).div_const _

lemma exteriorPolynomial_eval_ne_zero_of_away {x : ℝ}
    (hx : ∀ j ∈ spec.block.exterior, x ≠ spec.nodes.point j) :
    spec.exteriorPolynomial.eval x ≠ 0 := by
  rw [spec.exteriorPolynomial_eval, Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (hx j hj)

lemma clusterNumerator_zero_ne_zero (k : Fin (d + 2)) {x : ℝ}
    (hx : x ≠ spec.anchor) :
    spec.clusterNumerator 0 k x ≠ 0 := by
  rw [clusterNumerator, Finset.prod_ne_zero_iff]
  intro l hl
  simpa only [clusterPoint, zero_mul, add_zero, sub_ne_zero] using hx

lemma blowupCoefficient_zero_ne_zero (k : Fin (d + 2)) {x : ℝ}
    (hxanchor : x ≠ spec.anchor)
    (hxext : ∀ j ∈ spec.block.exterior, x ≠ spec.nodes.point j) :
    spec.blowupCoefficient 0 k x ≠ 0 := by
  unfold blowupCoefficient exteriorRatio
  apply div_ne_zero
  · apply mul_ne_zero
    · exact div_ne_zero (spec.exteriorPolynomial_eval_ne_zero_of_away hxext)
        (by simpa [clusterPoint] using spec.exteriorPolynomial_eval_anchor_ne_zero)
    · exact spec.clusterNumerator_zero_ne_zero k hxanchor
  · exact spec.clusterDenominator_ne_zero k

/-- A continuous nonzero coefficient divided by a positive power eventually
exceeds every prescribed finite bound in absolute value. -/
private theorem eventually_abs_div_pow_gt
    (f : ℝ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ContinuousAt f 0) (hf0 : f 0 ≠ 0) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      A < |f δ / δ ^ m| := by
  let c := |f 0| / 2
  have hc : 0 < c := div_pos (abs_pos.mpr hf0) (by norm_num)
  obtain ⟨η₁, hη₁, hfnear⟩ :=
    (Metric.continuousAt_iff.mp hf) c hc
  let B := max A 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right A 0]
  have hq : 0 < c / B := div_pos hc hB
  have hpowcont : ContinuousAt (fun δ : ℝ => δ ^ m) 0 := continuousAt_id.pow m
  obtain ⟨η₂, hη₂, hpownear⟩ :=
    (Metric.continuousAt_iff.mp hpowcont) (c / B) hq
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro δ hδ hδη
  have hδη₁ : dist δ 0 < η₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδη.trans_le (min_le_left _ _)
  have hδη₂ : dist δ 0 < η₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδη.trans_le (min_le_right _ _)
  have hfclose := hfnear hδη₁
  rw [Real.dist_eq] at hfclose
  have hflower : c < |f δ| := by
    have hrev := abs_sub_abs_le_abs_sub (f 0) (f δ)
    have : |f 0| - |f δ| < c := hrev.trans_lt (by simpa [abs_sub_comm] using hfclose)
    dsimp only [c] at this ⊢
    linarith
  have hpclose := hpownear hδη₂
  rw [Real.dist_eq, zero_pow hm.ne', sub_zero,
    abs_of_pos (pow_pos hδ m)] at hpclose
  have hBpow : B * δ ^ m < c := by
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp hpclose
  have hApow : A * δ ^ m < |f δ| :=
    (mul_le_mul_of_nonneg_right
      (show A ≤ B by dsimp [B]; linarith [le_max_left A 0])
      (pow_pos hδ m).le).trans_lt (hBpow.trans hflower)
  rw [abs_div, abs_of_pos (pow_pos hδ m), lt_div_iff₀ (pow_pos hδ m)]
  exact hApow

/-- Placement-independent exterior growth at a fixed point separated from
the limiting cluster and all fixed nodes. -/
theorem eventually_abs_fullCardinal_gt
    (k : Fin (d + 2)) {x : ℝ}
    (hxanchor : x ≠ spec.anchor)
    (hxext : ∀ j ∈ spec.block.exterior, x ≠ spec.nodes.point j)
    (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      A < |spec.fullCardinal δ k x| := by
  obtain ⟨η, hη, hbound⟩ := eventually_abs_div_pow_gt
    (fun δ => spec.blowupCoefficient δ k x) (d + 1) (by omega)
    (spec.continuousAt_blowupCoefficient_zero k x)
    (spec.blowupCoefficient_zero_ne_zero k hxanchor hxext) A
  exact ⟨η, hη, fun δ hδ hδη => by
    rw [spec.fullCardinal_eq_blowupCoefficient_div_pow]
    exact hbound δ hδ hδη⟩

/-- The four kinds of noncluster gap.  The bridge kinds are kept separate
because one of their endpoints moves with `δ`. -/
inductive ExteriorGapKind where
  | leftFixed
  | leftBridge
  | rightBridge
  | rightFixed
  deriving DecidableEq

/-- Index conditions defining the four exterior-gap kinds. -/
def ExteriorGapKind.Valid (kind : ExteriorGapKind) (g : Fin (n - 1)) : Prop :=
  match kind with
  | .leftFixed => g.val + 1 < spec.block.start
  | .leftBridge => g.val + 1 = spec.block.start
  | .rightBridge => g.val = spec.block.start + d + 1
  | .rightFixed => spec.block.start + d + 1 < g.val

/-- A gap is external to the `d+1` internal cluster gaps. -/
def IsExteriorGap (g : Fin (n - 1)) : Prop :=
  g.val < spec.block.start ∨ spec.block.start + d + 1 ≤ g.val

lemma exteriorGapKind_classification (g : Fin (n - 1))
    (hg : spec.IsExteriorGap g) :
    (ExteriorGapKind.leftFixed.Valid spec g) ∨
      (ExteriorGapKind.leftBridge.Valid spec g) ∨
      (ExteriorGapKind.rightBridge.Valid spec g) ∨
      (ExteriorGapKind.rightFixed.Valid spec g) := by
  change (g.val + 1 < spec.block.start) ∨
    (g.val + 1 = spec.block.start) ∨
    (g.val = spec.block.start + d + 1) ∨
    (spec.block.start + d + 1 < g.val)
  change g.val < spec.block.start ∨ spec.block.start + d + 1 ≤ g.val at hg
  rcases hg with hgleft | hgright
  · by_cases hbridge : g.val + 1 = spec.block.start
    · exact Or.inr (Or.inl hbridge)
    · exact Or.inl (by omega)
  · by_cases hbridge : g.val = spec.block.start + d + 1
    · exact Or.inr (Or.inr (Or.inl hbridge))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Arithmetic midpoint. -/
def midpoint (u v : ℝ) : ℝ := (u + v) / 2

lemma midpoint_mem_Ioo {u v : ℝ} (huv : u < v) :
    midpoint u v ∈ Set.Ioo u v := by
  constructor <;> unfold midpoint <;> linarith

/-- Midpoint of an original fixed nodal gap. -/
def fixedGapWitness (g : Fin (n - 1)) : ℝ :=
  midpoint (spec.nodes.point (gapLeftIndex g))
    (spec.nodes.point (gapRightIndex g))

/-- Midpoint of the limiting left bridge. -/
def leftBridgeWitness (g : Fin (n - 1)) : ℝ :=
  midpoint (spec.nodes.point (gapLeftIndex g)) spec.anchor

/-- Midpoint of the limiting right bridge. -/
def rightBridgeWitness (g : Fin (n - 1)) : ℝ :=
  midpoint spec.anchor (spec.nodes.point (gapRightIndex g))

lemma fixedGapWitness_mem_original_openGap (g : Fin (n - 1)) :
    spec.fixedGapWitness g ∈ openGap spec.nodes g :=
  midpoint_mem_Ioo (gap_left_lt_right spec.nodes g)

/-- No original node can equal the midpoint of one original nodal gap. -/
lemma fixedGapWitness_ne_node (g : Fin (n - 1)) (j : Fin n) :
    spec.fixedGapWitness g ≠ spec.nodes.point j := by
  have hw := spec.fixedGapWitness_mem_original_openGap g
  change spec.nodes.point (gapLeftIndex g) < spec.fixedGapWitness g ∧
    spec.fixedGapWitness g < spec.nodes.point (gapRightIndex g) at hw
  intro heq
  by_cases hj : j.val ≤ g.val
  · have hnode : spec.nodes.point j ≤ spec.nodes.point (gapLeftIndex g) :=
      spec.nodes.strictMono.monotone (by
        simpa only [Fin.le_iff_val_le_val, gapLeftIndex_val] using hj)
    rw [heq] at hw
    linarith
  · have hj' : g.val + 1 ≤ j.val := by omega
    have hnode : spec.nodes.point (gapRightIndex g) ≤ spec.nodes.point j :=
      spec.nodes.strictMono.monotone (by
        simpa only [Fin.le_iff_val_le_val, gapRightIndex_val] using hj')
    rw [heq] at hw
    linarith

lemma fixedGapWitness_ne_anchor (g : Fin (n - 1)) :
    spec.fixedGapWitness g ≠ spec.anchor := by
  cases hp : spec.placement
  · simpa [anchor, hp] using spec.fixedGapWitness_ne_node g spec.firstIndex
  · simpa [anchor, hp] using spec.fixedGapWitness_ne_node g spec.firstIndex
  · simpa [anchor, hp] using spec.fixedGapWitness_ne_node g spec.lastIndex
  · simpa [anchor, hp] using spec.fixedGapWitness_ne_node g spec.firstIndex

lemma fixedGapWitness_away_exterior (g : Fin (n - 1)) :
    ∀ j ∈ spec.block.exterior,
      spec.fixedGapWitness g ≠ spec.nodes.point j :=
  fun j _ => spec.fixedGapWitness_ne_node g j

lemma fixedGapWitness_mem_closedGap_of_leftFixed
    {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftFixed.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ) :
    spec.fixedGapWitness g ∈ closedGap (spec.orderedNodes δ hδ) g := by
  have hleft : ¬ spec.block.Mem (gapLeftIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapLeftIndex_val]
    change g.val + 1 < spec.block.start at hg
    omega
  have hright : ¬ spec.block.Mem (gapRightIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapRightIndex_val]
    change g.val + 1 < spec.block.start at hg
    omega
  have hw := spec.fixedGapWitness_mem_original_openGap g
  change spec.nodes.point (gapLeftIndex g) < spec.fixedGapWitness g ∧
    spec.fixedGapWitness g < spec.nodes.point (gapRightIndex g) at hw
  change spec.point δ (gapLeftIndex g) ≤ spec.fixedGapWitness g ∧
    spec.fixedGapWitness g ≤ spec.point δ (gapRightIndex g)
  rw [spec.point_of_not_mem δ hleft, spec.point_of_not_mem δ hright]
  exact ⟨hw.1.le, hw.2.le⟩

lemma fixedGapWitness_mem_closedGap_of_rightFixed
    {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightFixed.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ) :
    spec.fixedGapWitness g ∈ closedGap (spec.orderedNodes δ hδ) g := by
  have hleft : ¬ spec.block.Mem (gapLeftIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapLeftIndex_val]
    change spec.block.start + d + 1 < g.val at hg
    omega
  have hright : ¬ spec.block.Mem (gapRightIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapRightIndex_val]
    change spec.block.start + d + 1 < g.val at hg
    omega
  have hw := spec.fixedGapWitness_mem_original_openGap g
  change spec.nodes.point (gapLeftIndex g) < spec.fixedGapWitness g ∧
    spec.fixedGapWitness g < spec.nodes.point (gapRightIndex g) at hw
  change spec.point δ (gapLeftIndex g) ≤ spec.fixedGapWitness g ∧
    spec.fixedGapWitness g ≤ spec.point δ (gapRightIndex g)
  rw [spec.point_of_not_mem δ hleft, spec.point_of_not_mem δ hright]
  exact ⟨hw.1.le, hw.2.le⟩

lemma leftBridge_left_lt_anchor {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g) :
    spec.nodes.point (gapLeftIndex g) < spec.anchor := by
  change g.val + 1 = spec.block.start at hg
  cases hp : spec.placement
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).1
    omega
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .leftEndpoint spec.block by
        simpa [hp] using spec.placement_valid).1
    omega
  · rw [anchor, hp]
    exact spec.nodes.strictMono (by
      simp only [Fin.lt_def, gapLeftIndex_val, spec.lastIndex_val]
      omega)
  · rw [anchor, hp]
    exact spec.nodes.strictMono (by
      simp only [Fin.lt_def, gapLeftIndex_val, spec.firstIndex_val]
      omega)

lemma anchor_lt_rightBridge_right {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g) :
    spec.anchor < spec.nodes.point (gapRightIndex g) := by
  change g.val = spec.block.start + d + 1 at hg
  cases hp : spec.placement
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).2
    have := g.isLt
    omega
  · rw [anchor, hp]
    exact spec.nodes.strictMono (by
      simp only [Fin.lt_def, spec.firstIndex_val, gapRightIndex_val]
      omega)
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .rightEndpoint spec.block by
        simpa [hp] using spec.placement_valid).2
    have := g.isLt
    omega
  · rw [anchor, hp]
    exact spec.nodes.strictMono (by
      simp only [Fin.lt_def, spec.firstIndex_val, gapRightIndex_val]
      omega)

/-- Half the limiting left-bridge length. -/
def leftBridgeRadius (g : Fin (n - 1)) : ℝ :=
  (spec.anchor - spec.nodes.point (gapLeftIndex g)) / 2

lemma leftBridgeRadius_pos {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g) :
    0 < spec.leftBridgeRadius g := by
  unfold leftBridgeRadius
  exact div_pos (sub_pos.mpr (spec.leftBridge_left_lt_anchor hg)) (by norm_num)

/-- Half the limiting right-bridge length. -/
def rightBridgeRadius (g : Fin (n - 1)) : ℝ :=
  (spec.nodes.point (gapRightIndex g) - spec.anchor) / 2

lemma rightBridgeRadius_pos {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g) :
    0 < spec.rightBridgeRadius g := by
  unfold rightBridgeRadius
  exact div_pos (sub_pos.mpr (spec.anchor_lt_rightBridge_right hg)) (by norm_num)

lemma gapRightIndex_eq_firstIndex_of_leftBridge {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g) :
    gapRightIndex g = spec.firstIndex := by
  apply Fin.ext
  simp only [gapRightIndex_val, spec.firstIndex_val]
  exact hg

lemma gapLeftIndex_eq_lastIndex_of_rightBridge {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g) :
    gapLeftIndex g = spec.lastIndex := by
  apply Fin.ext
  simp only [gapLeftIndex_val, spec.lastIndex_val]
  exact hg

/-- At scales below half the limiting bridge length, the fixed midpoint is
still inside the moving left bridge. -/
lemma leftBridgeWitness_mem_openGap {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ)
    (hsmall : δ < spec.leftBridgeRadius g) :
    spec.leftBridgeWitness g ∈ openGap (spec.orderedNodes δ hδ) g := by
  have hleft : ¬ spec.block.Mem (gapLeftIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapLeftIndex_val]
    change g.val + 1 = spec.block.start at hg
    omega
  change spec.point δ (gapLeftIndex g) < spec.leftBridgeWitness g ∧
    spec.leftBridgeWitness g < spec.point δ (gapRightIndex g)
  rw [spec.point_of_not_mem δ hleft,
    spec.gapRightIndex_eq_firstIndex_of_leftBridge hg]
  have hmid := midpoint_mem_Ioo (spec.leftBridge_left_lt_anchor hg)
  change spec.nodes.point (gapLeftIndex g) < spec.leftBridgeWitness g ∧
    spec.leftBridgeWitness g < spec.anchor at hmid
  refine ⟨hmid.1, ?_⟩
  cases hp : spec.placement
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).1
    change g.val + 1 = spec.block.start at hg
    omega
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .leftEndpoint spec.block by
        simpa [hp] using spec.placement_valid).1
    change g.val + 1 = spec.block.start at hg
    omega
  · rw [show spec.firstIndex = spec.block.index spec.localLeft by rfl,
      spec.point_index]
    rw [clusterPoint, spec.offset_localLeft, ite_eq_left hp]
    unfold leftBridgeRadius at hsmall
    unfold leftBridgeWitness midpoint
    linarith
  · rw [spec.first_point_fixed_of_not_right δ (by simp [hp])]
    simpa [anchor, hp] using hmid.2

lemma leftBridgeWitness_mem_closedGap {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ)
    (hsmall : δ < spec.leftBridgeRadius g) :
    spec.leftBridgeWitness g ∈ closedGap (spec.orderedNodes δ hδ) g :=
  let hw := spec.leftBridgeWitness_mem_openGap hg δ hδ hsmall
  ⟨hw.1.le, hw.2.le⟩

/-- At scales below half the limiting bridge length, the fixed midpoint is
still inside the moving right bridge. -/
lemma rightBridgeWitness_mem_openGap {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ)
    (hsmall : δ < spec.rightBridgeRadius g) :
    spec.rightBridgeWitness g ∈ openGap (spec.orderedNodes δ hδ) g := by
  have hright : ¬ spec.block.Mem (gapRightIndex g) := by
    simp only [ConsecutiveBlock.Mem, gapRightIndex_val]
    change g.val = spec.block.start + d + 1 at hg
    omega
  change spec.point δ (gapLeftIndex g) < spec.rightBridgeWitness g ∧
    spec.rightBridgeWitness g < spec.point δ (gapRightIndex g)
  rw [spec.point_of_not_mem δ hright,
    spec.gapLeftIndex_eq_lastIndex_of_rightBridge hg]
  have hmid := midpoint_mem_Ioo (spec.anchor_lt_rightBridge_right hg)
  change spec.anchor < spec.rightBridgeWitness g ∧
    spec.rightBridgeWitness g < spec.nodes.point (gapRightIndex g) at hmid
  refine ⟨?_, hmid.2⟩
  cases hp : spec.placement
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).2
    change g.val = spec.block.start + d + 1 at hg
    have := g.isLt
    omega
  · rw [show spec.lastIndex = spec.block.index spec.localRight by rfl,
      spec.point_index]
    rw [clusterPoint, spec.offset_localRight, ite_eq_right (by simp [hp])]
    unfold rightBridgeRadius at hsmall
    unfold rightBridgeWitness midpoint
    linarith
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .rightEndpoint spec.block by
        simpa [hp] using spec.placement_valid).2
    change g.val = spec.block.start + d + 1 at hg
    have := g.isLt
    omega
  · rw [show spec.lastIndex = spec.block.index spec.localRight by rfl,
      spec.point_index]
    rw [clusterPoint, spec.offset_localRight, ite_eq_right (by simp [hp])]
    unfold rightBridgeRadius at hsmall
    unfold rightBridgeWitness midpoint
    linarith

lemma rightBridgeWitness_mem_closedGap {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g)
    (δ : ℝ) (hδ : spec.Admissible δ)
    (hsmall : δ < spec.rightBridgeRadius g) :
    spec.rightBridgeWitness g ∈ closedGap (spec.orderedNodes δ hδ) g :=
  let hw := spec.rightBridgeWitness_mem_openGap hg δ hδ hsmall
  ⟨hw.1.le, hw.2.le⟩

lemma leftBridgeWitness_ne_anchor {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g) :
    spec.leftBridgeWitness g ≠ spec.anchor := by
  have hw := midpoint_mem_Ioo (spec.leftBridge_left_lt_anchor hg)
  exact ne_of_lt hw.2

lemma rightBridgeWitness_ne_anchor {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g) :
    spec.rightBridgeWitness g ≠ spec.anchor := by
  have hw := midpoint_mem_Ioo (spec.anchor_lt_rightBridge_right hg)
  exact ne_of_gt hw.1

lemma leftBridgeWitness_away_exterior {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g) :
    ∀ j ∈ spec.block.exterior,
      spec.leftBridgeWitness g ≠ spec.nodes.point j := by
  intro j hj
  have hjnot : ¬ spec.block.Mem j := by simpa using hj
  have hmid := midpoint_mem_Ioo (spec.leftBridge_left_lt_anchor hg)
  change spec.nodes.point (gapLeftIndex g) < spec.leftBridgeWitness g ∧
    spec.leftBridgeWitness g < spec.anchor at hmid
  change g.val + 1 = spec.block.start at hg
  cases hp : spec.placement
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).1
    omega
  · have hv : spec.block.start = 0 :=
      (show Placement.Valid .leftEndpoint spec.block by
        simpa [hp] using spec.placement_valid).1
    omega
  · have hv : 0 < spec.block.start ∧ spec.block.start + d + 2 = n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    have hjleft : j.val < spec.block.start := by
      simp only [ConsecutiveBlock.Mem] at hjnot
      omega
    have hjle : j ≤ gapLeftIndex g := by
      simp only [Fin.le_iff_val_le_val, gapLeftIndex_val]
      omega
    exact ne_of_gt ((spec.nodes.strictMono.monotone hjle).trans_lt hmid.1)
  · have hv : 0 < spec.block.start ∧ spec.block.start + d + 2 < n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    by_cases hjleft : j.val < spec.block.start
    · have hjle : j ≤ gapLeftIndex g := by
        simp only [Fin.le_iff_val_le_val, gapLeftIndex_val]
        omega
      exact ne_of_gt ((spec.nodes.strictMono.monotone hjle).trans_lt hmid.1)
    · have hjright : spec.block.start + d + 2 ≤ j.val := by
        simp only [ConsecutiveBlock.Mem] at hjnot
        omega
      have hfirstj : spec.firstIndex < j := by
        simp only [Fin.lt_def, spec.firstIndex_val]
        omega
      have hanchorj : spec.anchor < spec.nodes.point j := by
        simpa [anchor, hp] using spec.nodes.strictMono hfirstj
      exact ne_of_lt (hmid.2.trans hanchorj)

lemma rightBridgeWitness_away_exterior {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g) :
    ∀ j ∈ spec.block.exterior,
      spec.rightBridgeWitness g ≠ spec.nodes.point j := by
  intro j hj
  have hjnot : ¬ spec.block.Mem j := by simpa using hj
  have hmid := midpoint_mem_Ioo (spec.anchor_lt_rightBridge_right hg)
  change spec.anchor < spec.rightBridgeWitness g ∧
    spec.rightBridgeWitness g < spec.nodes.point (gapRightIndex g) at hmid
  change g.val = spec.block.start + d + 1 at hg
  cases hp : spec.placement
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .full spec.block by simpa [hp] using spec.placement_valid).2
    have := g.isLt
    omega
  · have hv : spec.block.start = 0 ∧ spec.block.start + d + 2 < n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    have hjright : spec.block.start + d + 2 ≤ j.val := by
      simp only [ConsecutiveBlock.Mem] at hjnot
      omega
    have hrightle : gapRightIndex g ≤ j := by
      simp only [Fin.le_iff_val_le_val, gapRightIndex_val]
      omega
    exact ne_of_lt (hmid.2.trans_le (spec.nodes.strictMono.monotone hrightle))
  · have hv : spec.block.start + d + 2 = n :=
      (show Placement.Valid .rightEndpoint spec.block by
        simpa [hp] using spec.placement_valid).2
    have := g.isLt
    omega
  · have hv : 0 < spec.block.start ∧ spec.block.start + d + 2 < n := by
      simpa [Placement.Valid, hp, Nat.add_assoc] using spec.placement_valid
    by_cases hjleft : j.val < spec.block.start
    · have hjfirst : j < spec.firstIndex := by
        simp only [Fin.lt_def, spec.firstIndex_val]
        exact hjleft
      have hjanchor : spec.nodes.point j < spec.anchor := by
        simpa [anchor, hp] using spec.nodes.strictMono hjfirst
      exact ne_of_gt (hjanchor.trans hmid.1)
    · have hjright : spec.block.start + d + 2 ≤ j.val := by
        simp only [ConsecutiveBlock.Mem] at hjnot
        omega
      have hrightle : gapRightIndex g ≤ j := by
        simp only [Fin.le_iff_val_le_val, gapRightIndex_val]
        omega
      exact ne_of_lt (hmid.2.trans_le (spec.nodes.strictMono.monotone hrightle))

/-- A single clustered cardinal evaluated inside a collapsed gap is bounded
by that gap's Lebesgue height. -/
lemma abs_fullCardinal_le_gapHeight (δ : ℝ) (hδ : spec.Admissible δ)
    (g : Fin (n - 1)) (k : Fin (d + 2)) {x : ℝ}
    (hx : x ∈ closedGap (spec.orderedNodes δ hδ) g) :
    |spec.fullCardinal δ k x| ≤ gapHeight (spec.orderedNodes δ hδ) g := by
  rw [spec.fullCardinal_eq_lagrangeFundamental δ hδ]
  have hterm :
      |lagrangeFundamental (spec.orderedNodes δ hδ).toNodeFamily
          (spec.block.index k) x| ≤
        lebesgueFunction (spec.orderedNodes δ hδ).toNodeFamily x := by
    unfold lebesgueFunction
    exact Finset.single_le_sum
      (fun i _ => abs_nonneg (lagrangeFundamental
        (spec.orderedNodes δ hδ).toNodeFamily i x))
      (Finset.mem_univ (spec.block.index k))
  obtain ⟨t, ht, heq, hmax⟩ := exists_lebesgueOn_eq_and_ge
    (spec.orderedNodes δ hδ).toNodeFamily
    (gap_left_lt_right (spec.orderedNodes δ hδ) g).le
  rw [gapHeight, heq]
  exact hterm.trans (hmax x hx)

/-- Every clustered cardinal forces blowup on a fixed gap to the left of the
block.  Both endpoints of this gap remain fixed. -/
theorem eventually_leftFixed_gapHeight_gt {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftFixed.Valid spec g)
    (k : Fin (d + 2)) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        A < gapHeight (spec.orderedNodes δ hδ) g := by
  obtain ⟨η, hη, hgrowth⟩ := spec.eventually_abs_fullCardinal_gt k
    (spec.fixedGapWitness_ne_anchor g)
    (spec.fixedGapWitness_away_exterior g) A
  refine ⟨η, hη, ?_⟩
  intro δ hδpos hδη hδ
  exact (hgrowth δ hδpos hδη).trans_le
    (spec.abs_fullCardinal_le_gapHeight δ hδ g k
      (spec.fixedGapWitness_mem_closedGap_of_leftFixed hg δ hδ))

/-- Every clustered cardinal forces blowup on the moving bridge immediately
to the left of the block. -/
theorem eventually_leftBridge_gapHeight_gt {g : Fin (n - 1)}
    (hg : ExteriorGapKind.leftBridge.Valid spec g)
    (k : Fin (d + 2)) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        A < gapHeight (spec.orderedNodes δ hδ) g := by
  obtain ⟨η₀, hη₀, hgrowth⟩ := spec.eventually_abs_fullCardinal_gt k
    (spec.leftBridgeWitness_ne_anchor hg)
    (spec.leftBridgeWitness_away_exterior hg) A
  refine ⟨min η₀ (spec.leftBridgeRadius g),
    lt_min hη₀ (spec.leftBridgeRadius_pos hg), ?_⟩
  intro δ hδpos hδη hδ
  have hgrowth' := hgrowth δ hδpos (hδη.trans_le (min_le_left _ _))
  have hmem := spec.leftBridgeWitness_mem_closedGap hg δ hδ
    (hδη.trans_le (min_le_right _ _))
  exact hgrowth'.trans_le
    (spec.abs_fullCardinal_le_gapHeight δ hδ g k hmem)

/-- Every clustered cardinal forces blowup on the moving bridge immediately
to the right of the block. -/
theorem eventually_rightBridge_gapHeight_gt {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightBridge.Valid spec g)
    (k : Fin (d + 2)) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        A < gapHeight (spec.orderedNodes δ hδ) g := by
  obtain ⟨η₀, hη₀, hgrowth⟩ := spec.eventually_abs_fullCardinal_gt k
    (spec.rightBridgeWitness_ne_anchor hg)
    (spec.rightBridgeWitness_away_exterior hg) A
  refine ⟨min η₀ (spec.rightBridgeRadius g),
    lt_min hη₀ (spec.rightBridgeRadius_pos hg), ?_⟩
  intro δ hδpos hδη hδ
  have hgrowth' := hgrowth δ hδpos (hδη.trans_le (min_le_left _ _))
  have hmem := spec.rightBridgeWitness_mem_closedGap hg δ hδ
    (hδη.trans_le (min_le_right _ _))
  exact hgrowth'.trans_le
    (spec.abs_fullCardinal_le_gapHeight δ hδ g k hmem)

/-- Every clustered cardinal forces blowup on a fixed gap to the right of
the block.  Both endpoints of this gap remain fixed. -/
theorem eventually_rightFixed_gapHeight_gt {g : Fin (n - 1)}
    (hg : ExteriorGapKind.rightFixed.Valid spec g)
    (k : Fin (d + 2)) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        A < gapHeight (spec.orderedNodes δ hδ) g := by
  obtain ⟨η, hη, hgrowth⟩ := spec.eventually_abs_fullCardinal_gt k
    (spec.fixedGapWitness_ne_anchor g)
    (spec.fixedGapWitness_away_exterior g) A
  refine ⟨η, hη, ?_⟩
  intro δ hδpos hδη hδ
  exact (hgrowth δ hδpos hδη).trans_le
    (spec.abs_fullCardinal_le_gapHeight δ hδ g k
      (spec.fixedGapWitness_mem_closedGap_of_rightFixed hg δ hδ))

/-- Uniform case split for every non-full placement and every gap outside
the cluster's internal `d+1` gaps.  In fact the conclusion holds for every
choice of clustered cardinal `k`; the theorem records one explicitly.

The `hnotfull` argument is intentional: the small-scale collapse family is
only a comparison family in the three non-full placements. -/
theorem eventually_exteriorGap_gapHeight_gt
    (hnotfull : spec.placement ≠ .full) {g : Fin (n - 1)}
    (hg : spec.IsExteriorGap g) (k : Fin (d + 2)) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        A < gapHeight (spec.orderedNodes δ hδ) g := by
  have _ := hnotfull
  rcases spec.exteriorGapKind_classification g hg with
    hleft | hleftBridge | hrightBridge | hright
  · exact spec.eventually_leftFixed_gapHeight_gt hleft k A
  · exact spec.eventually_leftBridge_gapHeight_gt hleftBridge k A
  · exact spec.eventually_rightBridge_gapHeight_gt hrightBridge k A
  · exact spec.eventually_rightFixed_gapHeight_gt hright k A

end Spec

end

end Collapse
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Statement.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Exact de Boor--Pinkus theorem interfaces (unproved propositions)

This file fixes the statements that the later source formalization must
prove.  It does **not** assert them as theorems or axioms.  Each boss result is
a definition of a proposition; an eventual theorem must construct a term of
that proposition from the interlacing, Jacobian, boundary, and global
topology developed in subsequent modules.

With `d` interior nodes there are `d + 1` gap heights.  The source's map
`Γ` has `d` coordinates, formed by consecutive height differences.
-/

namespace DeBoorPinkus

noncomputable section

/-- Consecutive gap-height differences, the map called `Γ` in the plan and
`Γ`/`r` (depending on OCR) in source Theorem 1. -/
def gapDifference {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) : Fin d → ℝ :=
  fun i => nodes.height i.succ - nodes.height i.castSucc

/-- All gap heights of an endpoint-fixed array agree. -/
def Equioscillates {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) : Prop :=
  ∀ i j : Fin (d + 1), nodes.height i = nodes.height j

/-- Source Theorem 1 in the topology induced by the interior coordinates.

This is only a proposition definition.  In particular, no local-Jacobian
claim is being silently promoted to a global homeomorphism. -/
def GapDifferenceHomeomorphismStatement (d : ℕ) (A B : ℝ) : Prop :=
  AdmissibleInterval A B →
    IsHomeomorph (gapDifference : EndpointArray d A B → Fin d → ℝ)

/-- Exact coordinatewise comparison/rigidity statement from source Theorem 2.
The polarity is important: if every gap of `s` is no higher than the
corresponding gap of `t`, the arrays are equal. -/
def GapHeightLeRigidityStatement (d : ℕ) (A B : ℝ) : Prop :=
  ∀ s t : EndpointArray d A B,
    (∀ i : Fin (d + 1), s.height i ≤ t.height i) → s = t

/-- Exact existence and uniqueness interface for the equioscillating
endpoint array. -/
def ExistsUniqueEquioscillatingStatement (d : ℕ) (A B : ℝ) : Prop :=
  AdmissibleInterval A B →
    ∃! nodes : EndpointArray d A B, Equioscillates nodes

/-- The only source package consumed by the later block-collapse bridge.
Keeping it as a structure makes dependency status explicit: no inhabitant is
provided in this declaration file. -/
structure ComparisonPackage (d : ℕ) (A B : ℝ) : Prop where
  gapHeight_le_rigidity : GapHeightLeRigidityStatement d A B
  exists_unique_equioscillating : ExistsUniqueEquioscillatingStatement d A B

/-!
The eventual exported theorem surface, once proved, is deliberately reserved
to have the following shapes:

```lean
theorem gapDifference_homeomorph :
    GapDifferenceHomeomorphismStatement d A B

theorem gapHeight_le_rigidity :
    GapHeightLeRigidityStatement d A B

theorem exists_unique_equioscillating :
    ExistsUniqueEquioscillatingStatement d A B
```

No declaration with one of these theorem names appears here, so downstream
code cannot consume an unproved boss result.
-/

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/Collapse/Block.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Conditional localization for a collapsed consecutive block

This file consumes, but does not inhabit, the source-backed
`ComparisonPackage`.  It first transports its endpoint-array rigidity to two
ordered arrays with common extreme nodes.  It then combines the checked
internal-gap lower limit and exterior-gap growth estimates with a genuinely
moving comparison array.
-/

namespace Collapse

open Erdos1153.DeBoorPinkus

noncomputable section

/-- Finite conjunction of punctured-right-neighborhood estimates, retaining
an explicit positive radius. -/
private theorem eventually_all_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → ℝ → Prop)
    (hP : ∀ i ∈ s, ∃ η : ℝ, 0 < η ∧
      ∀ δ : ℝ, 0 < δ → δ < η → P i δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, by norm_num, ?_⟩
      intro δ hδ hδone i hi
      simp at hi
  | @insert a s ha ih =>
      obtain ⟨ηa, hηa, hPa⟩ := hP a (by simp)
      obtain ⟨ηs, hηs, hPs⟩ := ih (by
        intro i hi
        exact hP i (by simp [hi]))
      refine ⟨min ηa ηs, lt_min hηa hηs, ?_⟩
      intro δ hδ hδmin i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hPa δ hδ (hδmin.trans_le (min_le_left _ _))
      · exact hPs δ hδ (hδmin.trans_le (min_le_right _ _)) i hi

/-- Regard an ordered array as endpoint-fixed at propositionally equal
prescribed endpoints. -/
def endpointArrayOfCommonEndpoints {q : ℕ} (nodes : OrderedNodes (q + 2))
    (A B : ℝ)
    (hA : nodes.point (endpointLeftIndex q) = A)
    (hB : nodes.point (endpointRightIndex q) = B) : EndpointArray q A B where
  toOrderedNodes := nodes
  left_endpoint := hA
  right_endpoint := hB

/-- Exact transport of the de Boor--Pinkus coordinatewise rigidity interface
to ordered arrays with common endpoint values. -/
theorem orderedNodes_eq_of_gapHeight_le
    {q : ℕ} {A B : ℝ} (pkg : ComparisonPackage q A B)
    (s t : OrderedNodes (q + 2))
    (hsA : s.point (endpointLeftIndex q) = A)
    (hsB : s.point (endpointRightIndex q) = B)
    (htA : t.point (endpointLeftIndex q) = A)
    (htB : t.point (endpointRightIndex q) = B)
    (hle : ∀ g : Fin (q + 1), gapHeight s g ≤ gapHeight t g) :
    s = t := by
  let s' := endpointArrayOfCommonEndpoints s A B hsA hsB
  let t' := endpointArrayOfCommonEndpoints t A B htA htB
  have heq : s' = t' := pkg.gapHeight_le_rigidity s' t' (by
    intro g
    exact hle g)
  exact congrArg EndpointArray.toOrderedNodes heq

namespace Spec

variable {q d : ℕ} (spec : Spec (q + 2) d)

lemma globalLeft_eq_endpointLeft : spec.globalLeft = endpointLeftIndex q := by
  apply Fin.ext
  simp

lemma globalRight_eq_endpointRight : spec.globalRight = endpointRightIndex q := by
  apply Fin.ext
  simp

/-- The original full-array left endpoint used by the rigidity package. -/
def sourceLeft : ℝ := spec.nodes.point (endpointLeftIndex q)

/-- The original full-array right endpoint used by the rigidity package. -/
def sourceRight : ℝ := spec.nodes.point (endpointRightIndex q)

lemma collapsed_left_endpoint_of_not_full (δ : ℝ)
    (hnotfull : spec.placement ≠ .full) :
    spec.point δ (endpointLeftIndex q) = spec.sourceLeft := by
  have hfix := (spec.extreme_points_fixed_of_not_full δ hnotfull).1
  rw [spec.globalLeft_eq_endpointLeft] at hfix
  exact hfix

lemma collapsed_right_endpoint_of_not_full (δ : ℝ)
    (hnotfull : spec.placement ≠ .full) :
    spec.point δ (endpointRightIndex q) = spec.sourceRight := by
  have hfix := (spec.extreme_points_fixed_of_not_full δ hnotfull).2
  rw [spec.globalRight_eq_endpointRight] at hfix
  exact hfix

/-- The gaps internal to the consecutive block. -/
def IsInternalGap (g : Fin (q + 1)) : Prop :=
  spec.block.start ≤ g.val ∧ g.val < spec.block.start + d + 1

/-- Recover the local pattern gap from a global internal gap. -/
def localGapIndex (g : Fin (q + 1)) (hg : spec.IsInternalGap g) : Fin (d + 1) :=
  ⟨g.val - spec.block.start, by
    rcases hg with ⟨hleft, hright⟩
    omega⟩

lemma gapIndex_localGapIndex (g : Fin (q + 1)) (hg : spec.IsInternalGap g) :
    spec.gapIndex (spec.localGapIndex g hg) = g := by
  apply Fin.ext
  simp only [gapIndex_val, localGapIndex]
  rcases hg with ⟨hleft, hright⟩
  omega

lemma internal_or_exterior_gap (g : Fin (q + 1)) :
    spec.IsInternalGap g ∨ spec.IsExteriorGap g := by
  by_cases hleft : g.val < spec.block.start
  · exact Or.inr (Or.inl hleft)
  by_cases hright : g.val < spec.block.start + d + 1
  · exact Or.inl ⟨by omega, hright⟩
  · exact Or.inr (Or.inr (by omega))

/-- A convenient name for the common target height, represented by the first
pattern gap. -/
def patternHeight : ℝ := spec.pattern.height (0 : Fin (d + 1))

lemma pattern_height_eq (hequi : Equioscillates spec.pattern)
    (g : Fin (d + 1)) :
    spec.pattern.height g = spec.patternHeight :=
  hequi g 0

/-- If an original internal gap is strictly below the common pattern height,
the corresponding collapsed cluster gap is eventually strictly higher. -/
lemma eventually_internal_gapHeight_gt
    (hequi : Equioscillates spec.pattern) (g : Fin (d + 1))
    (hbelow : gapHeight spec.nodes (spec.gapIndex g) < spec.patternHeight) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ,
        gapHeight spec.nodes (spec.gapIndex g) <
          gapHeight (spec.orderedNodes δ hδ) (spec.gapIndex g) := by
  let ε := (spec.patternHeight - gapHeight spec.nodes (spec.gapIndex g)) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hbelow) (by norm_num)
  obtain ⟨η, hη, hconv⟩ := spec.eventually_pattern_gapHeight_sub_lt g ε hε
  refine ⟨η, hη, ?_⟩
  intro δ hδpos hδη hAdm
  have h := hconv δ hδpos hδη hAdm
  rw [spec.pattern_height_eq hequi g] at h
  dsimp only [ε] at h
  linarith

/-- Under the negation of the desired localization conclusion, every global
gap of the collapsed comparison array is eventually strictly higher than the
corresponding original gap.  Internal and exterior/bridge gaps use different
checked estimates. -/
theorem eventually_all_gapHeight_gt
    (hnotfull : spec.placement ≠ .full)
    (hequi : Equioscillates spec.pattern)
    (hbelow : ∀ g : Fin (d + 1),
      gapHeight spec.nodes (spec.gapIndex g) < spec.patternHeight) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ, ∀ g : Fin (q + 1),
        gapHeight spec.nodes g < gapHeight (spec.orderedNodes δ hδ) g := by
  let P : Fin (q + 1) → ℝ → Prop := fun g δ =>
    ∀ hδ : spec.Admissible δ,
      gapHeight spec.nodes g < gapHeight (spec.orderedNodes δ hδ) g
  have hP : ∀ g ∈ (Finset.univ : Finset (Fin (q + 1))),
      ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → P g δ := by
    intro g hg
    rcases spec.internal_or_exterior_gap g with hint | hext
    · let lgap := spec.localGapIndex g hint
      have hglobal : spec.gapIndex lgap = g := spec.gapIndex_localGapIndex g hint
      obtain ⟨η, hη, hbound⟩ := spec.eventually_internal_gapHeight_gt hequi lgap
        (by simpa only [hglobal] using hbelow lgap)
      refine ⟨η, hη, ?_⟩
      intro δ hδpos hδη hAdm
      simpa only [P, hglobal] using hbound δ hδpos hδη hAdm
    · obtain ⟨η, hη, hbound⟩ :=
        spec.eventually_exteriorGap_gapHeight_gt hnotfull hext
          (0 : Fin (d + 2)) (gapHeight spec.nodes g)
      refine ⟨η, hη, ?_⟩
      intro δ hδpos hδη hAdm
      exact hbound δ hδpos hδη hAdm
  obtain ⟨η, hη, hall⟩ := eventually_all_finset
    (Finset.univ : Finset (Fin (q + 1))) P hP
  refine ⟨η, hη, ?_⟩
  intro δ hδpos hδη hAdm g
  exact hall δ hδpos hδη g (Finset.mem_univ g) hAdm

lemma point_lastIndex_eq_anchor_add (δ : ℝ)
    (hplace : spec.placement ≠ .rightEndpoint) :
    spec.point δ spec.lastIndex = spec.anchor + δ := by
  rw [show spec.lastIndex = spec.block.index spec.localRight by rfl,
    spec.point_index, clusterPoint, spec.offset_localRight, ite_eq_right hplace]
  ring

lemma point_firstIndex_eq_anchor_sub (δ : ℝ)
    (hplace : spec.placement = .rightEndpoint) :
    spec.point δ spec.firstIndex = spec.anchor - δ := by
  rw [show spec.firstIndex = spec.block.index spec.localLeft by rfl,
    spec.point_index, clusterPoint, spec.offset_localLeft, ite_eq_left hplace]
  ring

/-- In every non-full placement the collapsed comparison genuinely differs
from the original array at all sufficiently small positive scales.  The
moving endpoint is the block's right endpoint in the left/interior cases and
its left endpoint in the right-endpoint case. -/
theorem eventually_collapsed_ne_source
    (hnotfull : spec.placement ≠ .full) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ hδ : spec.Admissible δ, spec.orderedNodes δ hδ ≠ spec.nodes := by
  cases hp : spec.placement
  · exact (hnotfull hp).elim
  · let η := spec.nodes.point spec.lastIndex - spec.anchor
    have hanchor : spec.anchor = spec.nodes.point spec.firstIndex := by simp [anchor, hp]
    have hη : 0 < η := by
      dsimp only [η]
      rw [hanchor]
      exact sub_pos.mpr (spec.nodes.strictMono (by
        simp only [Fin.lt_def, spec.firstIndex_val, spec.lastIndex_val]
        omega))
    refine ⟨η, hη, ?_⟩
    intro δ hδpos hδη hAdm heq
    have hpoint := congrArg
      (fun nodes : OrderedNodes (q + 2) => nodes.point spec.lastIndex) heq
    change spec.point δ spec.lastIndex = spec.nodes.point spec.lastIndex at hpoint
    rw [spec.point_lastIndex_eq_anchor_add δ (by simp [hp])] at hpoint
    dsimp only [η] at hδη
    linarith
  · let η := spec.anchor - spec.nodes.point spec.firstIndex
    have hanchor : spec.anchor = spec.nodes.point spec.lastIndex := by simp [anchor, hp]
    have hη : 0 < η := by
      dsimp only [η]
      rw [hanchor]
      exact sub_pos.mpr (spec.nodes.strictMono (by
        simp only [Fin.lt_def, spec.firstIndex_val, spec.lastIndex_val]
        omega))
    refine ⟨η, hη, ?_⟩
    intro δ hδpos hδη hAdm heq
    have hpoint := congrArg
      (fun nodes : OrderedNodes (q + 2) => nodes.point spec.firstIndex) heq
    change spec.point δ spec.firstIndex = spec.nodes.point spec.firstIndex at hpoint
    rw [spec.point_firstIndex_eq_anchor_sub δ hp] at hpoint
    dsimp only [η] at hδη
    linarith
  · let η := spec.nodes.point spec.lastIndex - spec.anchor
    have hanchor : spec.anchor = spec.nodes.point spec.firstIndex := by simp [anchor, hp]
    have hη : 0 < η := by
      dsimp only [η]
      rw [hanchor]
      exact sub_pos.mpr (spec.nodes.strictMono (by
        simp only [Fin.lt_def, spec.firstIndex_val, spec.lastIndex_val]
        omega))
    refine ⟨η, hη, ?_⟩
    intro δ hδpos hδη hAdm heq
    have hpoint := congrArg
      (fun nodes : OrderedNodes (q + 2) => nodes.point spec.lastIndex) heq
    change spec.point δ spec.lastIndex = spec.nodes.point spec.lastIndex at hpoint
    rw [spec.point_lastIndex_eq_anchor_add δ (by simp [hp])] at hpoint
    dsimp only [η] at hδη
    linarith

/-- Every non-full placement supplies admissible arrays at all sufficiently
small positive scales.  This restates the placement split in the common
shape used by the localization proof. -/
theorem eventually_admissible_of_not_full
    (hnotfull : spec.placement ≠ .full) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → spec.Admissible δ := by
  cases hp : spec.placement
  · exact (hnotfull hp).elim
  · have hv : Placement.Valid .leftEndpoint spec.block := by
      simpa [hp] using spec.placement_valid
    change spec.block.start = 0 ∧ spec.block.start + (d + 2) < q + 2 at hv
    exact spec.exists_small_admissible_of_not_right (by simp [hp]) hv.2
  · have hv : Placement.Valid .rightEndpoint spec.block := by
      simpa [hp] using spec.placement_valid
    change 0 < spec.block.start ∧ spec.block.start + (d + 2) = q + 2 at hv
    exact spec.exists_small_admissible_of_right hp hv.1 hv.2
  · have hv : Placement.Valid .interior spec.block := by
      simpa [hp] using spec.placement_valid
    change 0 < spec.block.start ∧ spec.block.start + (d + 2) < q + 2 at hv
    exact spec.exists_small_admissible_of_not_right (by simp [hp]) hv.2

/-- Conditional block localization for each genuine small-scale placement.
No comparison theorem is postulated here: `pkg` is the explicit unproved
source package supplied by the caller. -/
theorem exists_internal_gap_ge_patternHeight_of_not_full
    (pkg : ComparisonPackage q spec.sourceLeft spec.sourceRight)
    (hnotfull : spec.placement ≠ .full)
    (hequi : Equioscillates spec.pattern) :
    ∃ g : Fin (d + 1),
      spec.patternHeight ≤ gapHeight spec.nodes (spec.gapIndex g) := by
  by_contra hloc
  push Not at hloc
  obtain ⟨ηh, hηh, hheight⟩ := spec.eventually_all_gapHeight_gt
    hnotfull hequi hloc
  obtain ⟨ηm, hηm, hmove⟩ := spec.eventually_collapsed_ne_source hnotfull
  obtain ⟨ηa, hηa, hadm⟩ := spec.eventually_admissible_of_not_full hnotfull
  let η := min ηh (min ηm ηa)
  let δ := η / 2
  have hη : 0 < η := lt_min hηh (lt_min hηm hηa)
  have hδpos : 0 < δ := div_pos hη (by norm_num)
  have hδη : δ < η := by dsimp only [δ]; linarith
  have hδηh : δ < ηh := hδη.trans_le (min_le_left _ _)
  have hδηm : δ < ηm := hδη.trans_le
    ((min_le_right ηh (min ηm ηa)).trans (min_le_left ηm ηa))
  have hδηa : δ < ηa := hδη.trans_le
    ((min_le_right ηh (min ηm ηa)).trans (min_le_right ηm ηa))
  have hAdm : spec.Admissible δ := hadm δ hδpos hδηa
  have hle : ∀ g : Fin (q + 1),
      gapHeight spec.nodes g ≤ gapHeight (spec.orderedNodes δ hAdm) g :=
    fun g => (hheight δ hδpos hδηh hAdm g).le
  have heq : spec.nodes = spec.orderedNodes δ hAdm :=
    orderedNodes_eq_of_gapHeight_le pkg spec.nodes (spec.orderedNodes δ hAdm)
      rfl rfl
      (spec.collapsed_left_endpoint_of_not_full δ hnotfull)
      (spec.collapsed_right_endpoint_of_not_full δ hnotfull) hle
  exact hmove δ hδpos hδηm hAdm heq.symm

/-- Every global index belongs to a full block. -/
lemma block_mem_of_full (hfull : spec.placement = .full) (i : Fin (q + 2)) :
    spec.block.Mem i := by
  have hv : Placement.Valid .full spec.block := by
    simpa [hfull] using spec.placement_valid
  change spec.block.start ≤ i.val ∧ i.val < spec.block.start + (d + 2)
  rcases hv with ⟨hstart, hend⟩
  omega

/-- For a full placement the local-to-global block map is an equivalence. -/
def fullBlockIndexEquiv (hfull : spec.placement = .full) :
    Fin (d + 2) ≃ Fin (q + 2) :=
  Equiv.ofBijective spec.block.index
    ⟨spec.block.index_injective, fun i =>
      ⟨spec.block.localIndex i (spec.block_mem_of_full hfull i),
        spec.block.index_localIndex i (spec.block_mem_of_full hfull i)⟩⟩

lemma exterior_eq_empty_of_full (hfull : spec.placement = .full) :
    spec.block.exterior = ∅ := by
  ext i
  simp [spec.block_mem_of_full hfull i]

lemma exteriorRatio_eq_one_of_full (hfull : spec.placement = .full)
    (δ : ℝ) (k : Fin (d + 2)) (x : ℝ) :
    spec.exteriorRatio δ k x = 1 := by
  simp [exteriorRatio, exteriorPolynomial, spec.exterior_eq_empty_of_full hfull]

lemma fullCardinal_rescale_of_full (hfull : spec.placement = .full)
    (δ z : ℝ) (hδ : δ ≠ 0) (k : Fin (d + 2)) :
    spec.fullCardinal δ k (spec.anchor + δ * spec.patternOffset z) =
      lagrangeFundamental spec.pattern.toNodeFamily k z := by
  rw [spec.fullCardinal_factorization,
    spec.exteriorRatio_eq_one_of_full hfull,
    one_mul, spec.clusterCardinal_rescale δ z hδ]

/-- On a full block, affine rescaling identifies the entire collapsed
Lebesgue function with the supplied pattern Lebesgue function exactly. -/
lemma lebesgueFunction_rescale_of_full
    (hfull : spec.placement = .full) (δ z : ℝ) (hδ : spec.Admissible δ) :
    lebesgueFunction (spec.orderedNodes δ hδ).toNodeFamily
        (spec.anchor + δ * spec.patternOffset z) =
      lebesgueFunction spec.pattern.toNodeFamily z := by
  unfold lebesgueFunction
  let e := spec.fullBlockIndexEquiv hfull
  calc
    (∑ i : Fin (q + 2),
        |lagrangeFundamental (spec.orderedNodes δ hδ).toNodeFamily i
          (spec.anchor + δ * spec.patternOffset z)|) =
      ∑ k : Fin (d + 2),
        |lagrangeFundamental (spec.orderedNodes δ hδ).toNodeFamily (e k)
          (spec.anchor + δ * spec.patternOffset z)| := by
            exact (Fintype.sum_equiv e _ _ fun k => rfl).symm
    _ = ∑ k : Fin (d + 2),
        |spec.fullCardinal δ k
          (spec.anchor + δ * spec.patternOffset z)| := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [show e k = spec.block.index k by rfl,
              spec.fullCardinal_eq_lagrangeFundamental]
    _ = ∑ k : Fin (d + 2),
        |lagrangeFundamental spec.pattern.toNodeFamily k z| := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [spec.fullCardinal_rescale_of_full hfull δ z hδ.scale_pos.ne']

/-- Inverse affine coordinates on a full collapsed pattern gap. -/
lemma pattern_closedGap_of_full {g : Fin (d + 1)}
    (hfull : spec.placement = .full) (δ : ℝ) (hδ : spec.Admissible δ)
    {x : ℝ} (hx : x ∈ closedGap (spec.orderedNodes δ hδ) (spec.gapIndex g)) :
    let z := (x - spec.anchor) / δ
    z ∈ closedGap spec.pattern.toOrderedNodes g ∧
      spec.anchor + δ * spec.patternOffset z = x := by
  have hδpos := hδ.scale_pos
  rw [closedGap, spec.gapLeftIndex_gapIndex, spec.gapRightIndex_gapIndex,
    orderedNodes_point, orderedNodes_point, spec.point_index, spec.point_index,
    clusterPoint, clusterPoint] at hx
  simp only [offset, hfull] at hx
  dsimp only
  constructor
  · change spec.pattern.point (gapLeftIndex g) ≤ (x - spec.anchor) / δ ∧
      (x - spec.anchor) / δ ≤ spec.pattern.point (gapRightIndex g)
    constructor
    · apply (le_div_iff₀ hδpos).2
      linarith [hx.1]
    · apply (div_le_iff₀ hδpos).2
      linarith [hx.2]
  · simp [patternOffset, hfull]
    field_simp
    ring

/-- Exact affine invariance of each gap height in the full-block replacement.
Unlike the three genuine collapse placements, this uses the single
endpoint-preserving scale rather than a limit as `δ → 0`. -/
theorem full_gapHeight_eq_pattern_height
    (hfull : spec.placement = .full) (g : Fin (d + 1)) :
    gapHeight
        (spec.orderedNodes spec.fullScale (spec.admissible_full hfull))
        (spec.gapIndex g) = spec.pattern.height g := by
  let hAdm := spec.admissible_full hfull
  obtain ⟨x, hx, hcol, hcolmax⟩ := exists_lebesgueOn_eq_and_ge
    (spec.orderedNodes spec.fullScale hAdm).toNodeFamily
    (gap_left_lt_right (spec.orderedNodes spec.fullScale hAdm)
      (spec.gapIndex g)).le
  obtain ⟨z, hz, hpat, hpatmax⟩ := exists_lebesgueOn_eq_and_ge
    spec.pattern.toNodeFamily (gap_left_lt_right spec.pattern.toOrderedNodes g).le
  let z' := (x - spec.anchor) / spec.fullScale
  have hz' := spec.pattern_closedGap_of_full (g := g)
    hfull spec.fullScale hAdm hx
  have hscale := spec.fullScale_pos hfull
  have hforward := spec.rescaled_mem_closedGap spec.fullScale hAdm g hz
  apply le_antisymm
  · calc
      gapHeight (spec.orderedNodes spec.fullScale hAdm) (spec.gapIndex g) =
          lebesgueFunction (spec.orderedNodes spec.fullScale hAdm).toNodeFamily x := by
            rw [gapHeight, hcol]
      _ = lebesgueFunction spec.pattern.toNodeFamily z' := by
            rw [← hz'.2]
            exact spec.lebesgueFunction_rescale_of_full hfull spec.fullScale z' hAdm
      _ ≤ lebesgueFunction spec.pattern.toNodeFamily z := hpatmax z' hz'.1
      _ = spec.pattern.height g := by
            rw [EndpointArray.height, gapHeight, hpat]
  · calc
      spec.pattern.height g = lebesgueFunction spec.pattern.toNodeFamily z := by
            rw [EndpointArray.height, gapHeight, hpat]
      _ = lebesgueFunction (spec.orderedNodes spec.fullScale hAdm).toNodeFamily
          (spec.anchor + spec.fullScale * spec.patternOffset z) := by
            exact (spec.lebesgueFunction_rescale_of_full hfull spec.fullScale z hAdm).symm
      _ ≤ lebesgueFunction (spec.orderedNodes spec.fullScale hAdm).toNodeFamily x :=
            hcolmax _ hforward
      _ = gapHeight (spec.orderedNodes spec.fullScale hAdm) (spec.gapIndex g) := by
            rw [gapHeight, hcol]

/-- In a full placement, local pattern gaps enumerate all global gaps. -/
def fullGapIndexEquiv (hfull : spec.placement = .full) :
    Fin (d + 1) ≃ Fin (q + 1) :=
  Equiv.ofBijective spec.gapIndex ⟨by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simpa only [gapIndex_val] using Nat.add_left_cancel hval,
    by
      intro g
      have hv : Placement.Valid .full spec.block := by
        simpa [hfull] using spec.placement_valid
      have hint : spec.IsInternalGap g := by
        change spec.block.start ≤ g.val ∧
          g.val < spec.block.start + d + 1
        rcases hv with ⟨hstart, hend⟩
        have hglt := g.isLt
        omega
      exact ⟨spec.localGapIndex g hint,
        spec.gapIndex_localGapIndex g hint⟩⟩

lemma collapsed_left_endpoint_full (hfull : spec.placement = .full) :
    spec.point spec.fullScale (endpointLeftIndex q) = spec.sourceLeft := by
  have hfix := (spec.extreme_points_fixed_full hfull).1
  rw [spec.globalLeft_eq_endpointLeft] at hfix
  exact hfix

lemma collapsed_right_endpoint_full (hfull : spec.placement = .full) :
    spec.point spec.fullScale (endpointRightIndex q) = spec.sourceRight := by
  have hfix := (spec.extreme_points_fixed_full hfull).2
  rw [spec.globalRight_eq_endpointRight] at hfix
  exact hfix

/-- Under the contradictory assumption that all original full-block gaps lie
below the common pattern height, the endpoint-preserving full replacement is
genuinely a different ordered array. -/
lemma full_collapsed_ne_source_of_below
    (hfull : spec.placement = .full)
    (hequi : Equioscillates spec.pattern)
    (hbelow : ∀ g : Fin (d + 1),
      gapHeight spec.nodes (spec.gapIndex g) < spec.patternHeight) :
    spec.orderedNodes spec.fullScale (spec.admissible_full hfull) ≠ spec.nodes := by
  intro heq
  let g : Fin (d + 1) := 0
  have hheight := spec.full_gapHeight_eq_pattern_height hfull g
  rw [heq, spec.pattern_height_eq hequi g] at hheight
  exact (ne_of_lt (hbelow g)) hheight

/-- Conditional localization in the exceptional full-block placement.  Its
comparison scale is the unique endpoint-preserving `fullScale`, and affine
invariance replaces the small-scale convergence argument. -/
theorem exists_internal_gap_ge_patternHeight_of_full
    (pkg : ComparisonPackage q spec.sourceLeft spec.sourceRight)
    (hfull : spec.placement = .full)
    (hequi : Equioscillates spec.pattern) :
    ∃ g : Fin (d + 1),
      spec.patternHeight ≤ gapHeight spec.nodes (spec.gapIndex g) := by
  by_contra hloc
  push Not at hloc
  let hAdm := spec.admissible_full hfull
  have hle : ∀ g : Fin (q + 1),
      gapHeight spec.nodes g ≤
        gapHeight (spec.orderedNodes spec.fullScale hAdm) g := by
    intro g
    let lgap := (spec.fullGapIndexEquiv hfull).symm g
    have hindex : spec.gapIndex lgap = g :=
      (spec.fullGapIndexEquiv hfull).apply_symm_apply g
    have horig : gapHeight spec.nodes g < spec.patternHeight := by
      simpa only [hindex] using hloc lgap
    have hcollapsed :
        gapHeight (spec.orderedNodes spec.fullScale hAdm) g =
          spec.patternHeight := by
      rw [← hindex, spec.full_gapHeight_eq_pattern_height hfull lgap,
        spec.pattern_height_eq hequi lgap]
    linarith
  have heq : spec.nodes = spec.orderedNodes spec.fullScale hAdm :=
    orderedNodes_eq_of_gapHeight_le pkg spec.nodes
      (spec.orderedNodes spec.fullScale hAdm) rfl rfl
      (spec.collapsed_left_endpoint_full hfull)
      (spec.collapsed_right_endpoint_full hfull) hle
  exact spec.full_collapsed_ne_source_of_below hfull hequi hloc heq.symm

/-- Strong conditional block-localization theorem, with all four placements
dispatched explicitly.  The only hard external input is the caller-supplied
`ComparisonPackage`; no inhabitant is asserted in this file. -/
theorem exists_internal_gap_ge_patternHeight
    (pkg : ComparisonPackage q spec.sourceLeft spec.sourceRight)
    (hequi : Equioscillates spec.pattern) :
    ∃ g : Fin (d + 1),
      spec.patternHeight ≤ gapHeight spec.nodes (spec.gapIndex g) := by
  cases hp : spec.placement
  · exact spec.exists_internal_gap_ge_patternHeight_of_full pkg hp hequi
  · exact spec.exists_internal_gap_ge_patternHeight_of_not_full pkg
      (by simp [hp]) hequi
  · exact spec.exists_internal_gap_ge_patternHeight_of_not_full pkg
      (by simp [hp]) hequi
  · exact spec.exists_internal_gap_ge_patternHeight_of_not_full pkg
      (by simp [hp]) hequi

/-- Plan-facing spelling of the conditional block theorem. -/
theorem exists_block_gap_ge_equioscHeight
    (pkg : ComparisonPackage q spec.sourceLeft spec.sourceRight)
    (hequi : Equioscillates spec.pattern) :
    ∃ g : Fin (d + 1),
      spec.pattern.height (0 : Fin (d + 1)) ≤
        gapHeight spec.nodes (spec.gapIndex g) := by
  simpa only [patternHeight] using
    spec.exists_internal_gap_ge_patternHeight pkg hequi

end Spec

end

end Collapse
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/GapCritical.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Attained gap maxima and interior critical points

The compact maximum supplied by `gapHeight` is made into a named point here.
For at least three nodes, the strict interior inequality for the signed gap
polynomial forces every such chosen maximum away from the two endpoints.
Fermat's theorem then makes it a genuine derivative root.

For `n ≥ 4`, a private root in each other gap factors the polynomial into
real linear factors, with at most one final linear quotient.  Its logarithmic
derivative is therefore strictly decreasing on the root-free owning gap.
This proves the required uniqueness without assuming the downstream
cross-interlacing target.  The two-node case remains explicitly exceptional:
there the only gap polynomial is identically one, so every point is critical.
-/

namespace DeBoorPinkus

open _root_.Polynomial
open scoped _root_.Topology

noncomputable section

/-- A compact maximizer of the signed polynomial on its own closed gap. -/
def gapArgmax {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) : ℝ :=
  Classical.choose (exists_gapHeight_eq_eval_gapPolynomial nodes g)

lemma gapArgmax_mem_closedGap {n : ℕ} (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    gapArgmax nodes g ∈ closedGap nodes g :=
  (Classical.choose_spec (exists_gapHeight_eq_eval_gapPolynomial nodes g)).1

lemma gapHeight_eq_eval_gapArgmax {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) :
    gapHeight nodes g = (gapPolynomial nodes g).eval (gapArgmax nodes g) :=
  (Classical.choose_spec (exists_gapHeight_eq_eval_gapPolynomial nodes g)).2.1

lemma gapPolynomial_eval_le_gapArgmax {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) {t : ℝ} (ht : t ∈ closedGap nodes g) :
    (gapPolynomial nodes g).eval t ≤
      (gapPolynomial nodes g).eval (gapArgmax nodes g) :=
  (Classical.choose_spec (exists_gapHeight_eq_eval_gapPolynomial nodes g)).2.2 t ht

/-- For at least three nodes, the compact maximum lies strictly inside its
gap.  The cardinality hypothesis is sharp; see
`gapPolynomial_eq_one_of_two_nodes`. -/
lemma gapArgmax_mem_openGap {n : ℕ} (nodes : OrderedNodes n) (hn : 3 ≤ n)
    (g : Fin (n - 1)) :
    gapArgmax nodes g ∈ openGap nodes g := by
  obtain ⟨t, ht⟩ := openGap_nonempty nodes g
  have htgt : 1 < (gapPolynomial nodes g).eval t :=
    one_lt_eval_gapPolynomial_of_mem_openGap nodes hn g ht
  have hmaxgt : 1 < (gapPolynomial nodes g).eval (gapArgmax nodes g) :=
    htgt.trans_le (gapPolynomial_eval_le_gapArgmax nodes g ⟨ht.1.le, ht.2.le⟩)
  have hclosed := gapArgmax_mem_closedGap nodes g
  refine ⟨lt_of_le_of_ne hclosed.1 ?_, lt_of_le_of_ne hclosed.2 ?_⟩
  · intro heq
    rw [← heq, gapPolynomial_eval_left] at hmaxgt
    exact (lt_irrefl 1) hmaxgt
  · intro heq
    rw [heq, gapPolynomial_eval_right] at hmaxgt
    exact (lt_irrefl 1) hmaxgt

/-- Every chosen gap maximum is a derivative root once the gap has a genuine
interior maximum. -/
lemma gapPolynomial_derivative_eval_gapArgmax {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).derivative.eval (gapArgmax nodes g) = 0 := by
  let p : ℝ[X] := gapPolynomial nodes g
  have hopen := gapArgmax_mem_openGap nodes hn g
  have hmaxOn : IsMaxOn (fun t : ℝ => p.eval t) (closedGap nodes g)
      (gapArgmax nodes g) := by
    intro t ht
    exact gapPolynomial_eval_le_gapArgmax nodes g ht
  have hlocal : IsLocalMax (fun t : ℝ => p.eval t) (gapArgmax nodes g) :=
    hmaxOn.isLocalMax (Icc_mem_nhds hopen.1 hopen.2)
  simpa only [p] using hlocal.hasDerivAt_eq_zero (p.hasDerivAt (gapArgmax nodes g))

/-- In every nondegenerate (`n ≥ 3`) case the derivative polynomial itself
is nonzero.  This keeps membership in its finite real-root multiset honest. -/
lemma gapPolynomial_derivative_ne_zero {n : ℕ} (nodes : OrderedNodes n)
    (hn : 3 ≤ n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).derivative ≠ 0 := by
  intro hderiv
  obtain ⟨t, ht⟩ := openGap_nonempty nodes g
  have htgt := one_lt_eval_gapPolynomial_of_mem_openGap nodes hn g ht
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have heq := congrArg (Polynomial.eval t) hconst
  have heqLeft := congrArg
    (Polynomial.eval (nodes.point (gapLeftIndex g))) hconst
  simp only [Polynomial.eval_C] at heq heqLeft
  rw [gapPolynomial_eval_left] at heqLeft
  linarith

lemma gapArgmax_mem_derivative_roots {n : ℕ} (nodes : OrderedNodes n)
    (hn : 3 ≤ n) (g : Fin (n - 1)) :
    gapArgmax nodes g ∈ (gapPolynomial nodes g).derivative.roots := by
  rw [Polynomial.mem_roots (gapPolynomial_derivative_ne_zero nodes hn g)]
  exact gapPolynomial_derivative_eval_gapArgmax nodes hn g

/-! ### Real splitting and strict logarithmic concavity

This section is deliberately upstream of `Interlacing.lean`: that module
imports this one.  We therefore use private chosen roots in the other gaps,
rather than importing or assuming the later public root-placement API.
-/

private lemma gapPolynomial_ne_zero_critical {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    gapPolynomial nodes g ≠ 0 := by
  intro hzero
  have h := gapPolynomial_eval_left nodes g
  rw [hzero, Polynomial.eval_zero] at h
  norm_num at h

private abbrev CriticalOtherGapIndex {n : ℕ} (g : Fin (n - 1)) :=
  {h : Fin (n - 1) // h ≠ g}

@[simp]
private lemma card_criticalOtherGapIndex {n : ℕ} (g : Fin (n - 1)) :
    Fintype.card (CriticalOtherGapIndex g) = n - 2 := by
  classical
  change Fintype.card {h : Fin (n - 1) // ¬h = g} = n - 2
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin, Fintype.card_unique]
  omega

private theorem exists_criticalOtherGapRoot {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hhg : h ≠ g) :
    ∃ r ∈ openGap nodes h, (gapPolynomial nodes g).eval r = 0 := by
  let p : ℝ[X] := gapPolynomial nodes g
  let a : ℝ := nodes.point (gapLeftIndex h)
  let b : ℝ := nodes.point (gapRightIndex h)
  have hab : a ≤ b := (gap_left_lt_right nodes h).le
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) :=
    p.continuous.continuousOn
  have ha : p.eval a = gapCoefficient g (gapLeftIndex h) := by
    exact gapPolynomial_eval_node nodes g (gapLeftIndex h)
  have hb : p.eval b = -gapCoefficient g (gapLeftIndex h) := by
    simp only [p, b]
    rw [gapPolynomial_eval_node, gapCoefficient_right_eq_neg_left_of_ne g h hhg]
  rcases gapCoefficient_eq_one_or_neg_one g (gapLeftIndex h) with hc | hc
  · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo' hab hcont hz
  · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo hab hcont hz

private def criticalOtherGapRoot {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) (h : CriticalOtherGapIndex g) : ℝ :=
  Classical.choose (exists_criticalOtherGapRoot nodes g h.1 h.property)

private lemma criticalOtherGapRoot_mem_openGap {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1))
    (h : CriticalOtherGapIndex g) :
    criticalOtherGapRoot nodes g h ∈ openGap nodes h.1 :=
  (Classical.choose_spec
    (exists_criticalOtherGapRoot nodes g h.1 h.property)).1

private lemma gapPolynomial_eval_criticalOtherGapRoot {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1))
    (h : CriticalOtherGapIndex g) :
    (gapPolynomial nodes g).eval (criticalOtherGapRoot nodes g h) = 0 :=
  (Classical.choose_spec
    (exists_criticalOtherGapRoot nodes g h.1 h.property)).2

private lemma criticalOtherGapRoot_strictMono {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    StrictMono (criticalOtherGapRoot nodes g) := by
  intro h k hhk
  have hindex : gapRightIndex h.1 ≤ gapLeftIndex k.1 := by
    apply Fin.le_iff_val_le_val.mpr
    simp only [gapRightIndex_val, gapLeftIndex_val]
    have hval : h.1.val < k.1.val := hhk
    omega
  calc
    criticalOtherGapRoot nodes g h < nodes.point (gapRightIndex h.1) :=
      (criticalOtherGapRoot_mem_openGap nodes g h).2
    _ ≤ nodes.point (gapLeftIndex k.1) := nodes.strictMono.monotone hindex
    _ < criticalOtherGapRoot nodes g k :=
      (criticalOtherGapRoot_mem_openGap nodes g k).1

/-- Every gap polynomial splits over `ℝ`.  The proof uses one root in each
other nodal gap; after their product is divided out, the interpolation degree
budget leaves a quotient of degree at most one. -/
theorem gapPolynomial_splits {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) : (gapPolynomial nodes g).Splits := by
  classical
  let p : ℝ[X] := gapPolynomial nodes g
  let root : CriticalOtherGapIndex g → ℝ := criticalOtherGapRoot nodes g
  let D : ℝ[X] := ∏ h : CriticalOtherGapIndex g, (X - C (root h))
  have hrootInjective : Function.Injective root :=
    (criticalOtherGapRoot_strictMono nodes g).injective
  have hDvd : D ∣ p := by
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C hrootInjective
    · intro h
      rw [Polynomial.dvd_iff_isRoot]
      exact gapPolynomial_eval_criticalOtherGapRoot nodes g h
  obtain ⟨q, hq⟩ := hDvd
  have hDmonic : D.Monic := by
    change (∏ h ∈ (Finset.univ : Finset (CriticalOtherGapIndex g)),
      (X - C (root h))).Monic
    exact monic_prod_of_monic _ _ fun h _hh => monic_X_sub_C (root h)
  have hDsplits : D.Splits := by
    change (∏ h ∈ (Finset.univ : Finset (CriticalOtherGapIndex g)),
      (X - C (root h))).Splits
    exact Polynomial.Splits.prod fun h _hh => Polynomial.Splits.X_sub_C (root h)
  have hDne : D ≠ 0 := hDmonic.ne_zero
  have hp : p ≠ 0 := gapPolynomial_ne_zero_critical nodes g
  have hqne : q ≠ 0 := by
    intro hzero
    apply hp
    rw [hzero, mul_zero] at hq
    exact hq
  have hDdegree : D.natDegree = n - 2 := by
    change (∏ h ∈ (Finset.univ : Finset (CriticalOtherGapIndex g)),
      (X - C (root h))).natDegree = n - 2
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      card_criticalOtherGapIndex]
  have hpdegree : p.natDegree ≤ n - 1 := by
    have hdegree := degree_gapPolynomial_le nodes g
    rw [Polynomial.degree_eq_natDegree hp] at hdegree
    exact_mod_cast hdegree
  have hqdegree : q.natDegree ≤ 1 := by
    have hnat := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hDne hqne, hDdegree] at hnat
    have hn : 2 ≤ n := by
      have hsub : 0 < n - 1 := lt_of_le_of_lt (Nat.zero_le _) g.isLt
      omega
    omega
  change p.Splits
  rw [hq]
  exact hDsplits.mul (Polynomial.Splits.of_natDegree_le_one hqdegree)

private lemma gapPolynomial_root_not_mem_closedGap {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) (g : Fin (n - 1))
    {r : ℝ} (hr : r ∈ (gapPolynomial nodes g).roots) :
    r ∉ closedGap nodes g := by
  intro hrclosed
  have hroot : (gapPolynomial nodes g).eval r = 0 := by
    rw [← Polynomial.IsRoot]
    exact (Polynomial.mem_roots (gapPolynomial_ne_zero_critical nodes g)).mp hr
  by_cases hleft : r = nodes.point (gapLeftIndex g)
  · rw [hleft, gapPolynomial_eval_left] at hroot
    norm_num at hroot
  by_cases hright : r = nodes.point (gapRightIndex g)
  · rw [hright, gapPolynomial_eval_right] at hroot
    norm_num at hroot
  have hopen : r ∈ openGap nodes g :=
    ⟨lt_of_le_of_ne hrclosed.1 (Ne.symm hleft),
      lt_of_le_of_ne hrclosed.2 hright⟩
  have hpos := one_lt_eval_gapPolynomial_of_mem_openGap nodes hn g hopen
  linarith

private lemma reciprocal_sub_strictAnti {a b x y r : ℝ}
    (hxy : x < y) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hr : r < a ∨ b < r) :
    1 / (y - r) < 1 / (x - r) := by
  have hxr : x - r ≠ 0 := by
    rcases hr with hr | hr
    · exact ne_of_gt (sub_pos.mpr (hr.trans hx.1))
    · exact ne_of_lt (sub_neg.mpr (hx.2.trans hr))
  have hyr : y - r ≠ 0 := by
    rcases hr with hr | hr
    · exact ne_of_gt (sub_pos.mpr (hr.trans (hx.1.trans hxy)))
    · exact ne_of_lt (sub_neg.mpr (hy.2.trans hr))
  have hprod : 0 < (x - r) * (y - r) := by
    rcases hr with hr | hr
    · exact mul_pos (sub_pos.mpr (hr.trans hx.1))
        (sub_pos.mpr (hr.trans hy.1))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2.trans hr))
        (sub_neg.mpr (hy.2.trans hr))
  rw [← sub_pos]
  rw [show 1 / (x - r) - 1 / (y - r) =
      (y - x) / ((x - r) * (y - r)) by field_simp; ring]
  exact div_pos (sub_pos.mpr hxy) hprod

private lemma hasDerivAt_reciprocal_sub (x r : ℝ) (hxr : x ≠ r) :
    HasDerivAt (fun y : ℝ => 1 / (y - r)) (-1 / (x - r) ^ 2) x := by
  have hne : x - r ≠ 0 := sub_ne_zero.mpr hxr
  simpa only [one_div, id_eq, sub_eq_add_neg, add_comm] using!
    ((hasDerivAt_id x).sub_const r).inv hne

private lemma hasDerivAt_rootReciprocalSum (roots : Multiset ℝ) (x : ℝ)
    (hx : ∀ r ∈ roots, x ≠ r) :
    HasDerivAt
      (fun y : ℝ => (roots.map fun r => 1 / (y - r)).sum)
      ((roots.map fun r => -1 / (x - r) ^ 2).sum) x := by
  induction roots using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | cons r roots ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hasDerivAt_reciprocal_sub x r (hx r (by simp))).add
        (ih fun s hs => hx s (by simp [hs]))

/-- The logarithmic derivative `F'_g/F_g` is strictly decreasing throughout
the polynomial's own gap.  This is the root-budget form of the source's
critical-point argument. -/
theorem gapLogDerivative_strictAntiOn {n : ℕ} (nodes : OrderedNodes n)
    (hn : 4 ≤ n) (g : Fin (n - 1)) :
    StrictAntiOn
      (fun x => (gapPolynomial nodes g).derivative.eval x /
        (gapPolynomial nodes g).eval x)
      (openGap nodes g) := by
  intro x hx y hy hxy
  let p : ℝ[X] := gapPolynomial nodes g
  have hp : p ≠ 0 := gapPolynomial_ne_zero_critical nodes g
  have hsplit : p.Splits := gapPolynomial_splits nodes g
  have hpx : p.eval x ≠ 0 := ne_of_gt
    (zero_lt_one.trans (one_lt_eval_gapPolynomial_of_mem_openGap nodes
      (by omega) g hx))
  have hpy : p.eval y ≠ 0 := ne_of_gt
    (zero_lt_one.trans (one_lt_eval_gapPolynomial_of_mem_openGap nodes
      (by omega) g hy))
  change p.derivative.eval y / p.eval y < p.derivative.eval x / p.eval x
  rw [hsplit.eval_derivative_div_eval_of_ne_zero hpx,
    hsplit.eval_derivative_div_eval_of_ne_zero hpy]
  apply Multiset.sum_lt_sum
  · intro r hr
    apply (reciprocal_sub_strictAnti hxy hx hy ?_).le
    have hrout := gapPolynomial_root_not_mem_closedGap nodes (by omega) g hr
    simp only [closedGap, Set.mem_Icc, not_and_or, not_le] at hrout
    exact hrout
  · have hnat : p.natDegree ≠ 0 := by
      intro hzero
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hzero
      have hderiv : p.derivative = 0 := by rw [← hc]; simp
      exact (gapPolynomial_derivative_ne_zero nodes (by omega) g) hderiv
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (hsplit.roots_ne_zero hnat)
    refine ⟨r, hr, reciprocal_sub_strictAnti hxy hx hy ?_⟩
    have hrout := gapPolynomial_root_not_mem_closedGap nodes (by omega) g hr
    simp only [closedGap, Set.mem_Icc, not_and_or, not_le] at hrout
    exact hrout

/-- For `n ≥ 4`, every derivative zero in the polynomial's own open gap is
the chosen compact maximizer. -/
lemma eq_gapArgmax_of_derivative_eval_eq_zero {n : ℕ}
    (nodes : OrderedNodes n) (hn : 4 ≤ n) (g : Fin (n - 1))
    {r : ℝ} (hrgap : r ∈ openGap nodes g)
    (hr : (gapPolynomial nodes g).derivative.eval r = 0) :
    r = gapArgmax nodes g := by
  have harggap := gapArgmax_mem_openGap nodes (by omega) g
  have harg := gapPolynomial_derivative_eval_gapArgmax nodes (by omega) g
  have hanti := gapLogDerivative_strictAntiOn nodes hn g
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti hrgap harggap hlt
    simp only [hr, harg, zero_div] at hstrict
    exact (lt_irrefl 0) hstrict
  · have hstrict := hanti harggap hrgap hgt
    simp only [hr, harg, zero_div] at hstrict
    exact (lt_irrefl 0) hstrict

/-- Strict logarithmic concavity makes the critical point nondegenerate:
`F''_g(τ_g) < 0`.  This is stronger than uniqueness as a set-theoretic root
and is what makes division by `(X-τ_g)` retain a nonzero value at `τ_g`. -/
lemma gapPolynomial_secondDerivative_eval_gapArgmax_neg {n : ℕ}
    (nodes : OrderedNodes n) (hn : 4 ≤ n) (g : Fin (n - 1)) :
    (gapPolynomial nodes g).derivative.derivative.eval (gapArgmax nodes g) < 0 := by
  let p : ℝ[X] := gapPolynomial nodes g
  let τ : ℝ := gapArgmax nodes g
  have hτgap : τ ∈ openGap nodes g := gapArgmax_mem_openGap nodes (by omega) g
  have hpτpos : 0 < p.eval τ := zero_lt_one.trans
    (one_lt_eval_gapPolynomial_of_mem_openGap nodes (by omega) g hτgap)
  have hpτ : p.eval τ ≠ 0 := hpτpos.ne'
  have hcrit : p.derivative.eval τ = 0 := by
    exact gapPolynomial_derivative_eval_gapArgmax nodes (by omega) g
  have hsplit : p.Splits := gapPolynomial_splits nodes g
  have hrootNe : ∀ r ∈ p.roots, τ ≠ r := by
    intro r hr heq
    apply gapPolynomial_root_not_mem_closedGap nodes (by omega) g hr
    rw [← heq]
    exact gapArgmax_mem_closedGap nodes g
  have hsumDeriv := hasDerivAt_rootReciprocalSum p.roots τ hrootNe
  have hevent :
      (fun x : ℝ => p.derivative.eval x / p.eval x) =ᶠ[𝓝 τ]
        (fun x : ℝ => (p.roots.map fun r => 1 / (x - r)).sum) := by
    filter_upwards [Ioo_mem_nhds hτgap.1 hτgap.2] with x hx
    exact hsplit.eval_derivative_div_eval_of_ne_zero
      (ne_of_gt (zero_lt_one.trans
        (one_lt_eval_gapPolynomial_of_mem_openGap nodes (by omega) g hx)))
  have hquotDeriv : HasDerivAt
      (fun x : ℝ => p.derivative.eval x / p.eval x)
      (p.derivative.derivative.eval τ / p.eval τ) τ := by
    have hraw := (p.derivative.hasDerivAt τ).div (p.hasDerivAt τ) hpτ
    apply hraw.congr_deriv
    rw [hcrit]
    field_simp
    ring
  have hcoeff :
      p.derivative.derivative.eval τ / p.eval τ =
        (p.roots.map fun r => -1 / (τ - r) ^ 2).sum :=
    hquotDeriv.unique (hsumDeriv.congr_of_eventuallyEq hevent)
  have hroots : p.roots ≠ 0 := by
    have hnat : p.natDegree ≠ 0 := by
      intro hzero
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hzero
      have hderiv : p.derivative = 0 := by rw [← hc]; simp
      exact (gapPolynomial_derivative_ne_zero nodes (by omega) g) hderiv
    exact hsplit.roots_ne_zero hnat
  have hterm (r : ℝ) (hr : r ∈ p.roots) : -1 / (τ - r) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hrootNe r hr)))
  have hsumneg : (p.roots.map fun r => -1 / (τ - r) ^ 2).sum < 0 := by
    have hlt : (p.roots.map fun r => -1 / (τ - r) ^ 2).sum <
        (p.roots.map fun _r => (0 : ℝ)).sum := by
      apply Multiset.sum_lt_sum
      · intro r hr
        exact (hterm r hr).le
      · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots
        exact ⟨r, hr, hterm r hr⟩
    simpa using hlt
  have hratio : p.derivative.derivative.eval τ / p.eval τ < 0 := by
    rw [hcoeff]
    exact hsumneg
  rcases (div_neg_iff.mp hratio) with hbad | hneg
  · exact (not_lt_of_ge hpτpos.le hbad.2).elim
  · exact hneg.1

/-- Quotient of `F'_g` by the unique critical factor `(X - τ_g)`. -/
def gapDerivativeQuotient {n : ℕ} (nodes : OrderedNodes n)
    (g : Fin (n - 1)) : ℝ[X] :=
  (gapPolynomial nodes g).derivative /ₘ (X - C (gapArgmax nodes g))

/-- Exact factorization consumed by the source Lemma 2 sign table and the
Jacobian evaluation matrix. -/
lemma X_sub_C_gapArgmax_mul_gapDerivativeQuotient {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) (g : Fin (n - 1)) :
    (X - C (gapArgmax nodes g)) * gapDerivativeQuotient nodes g =
      (gapPolynomial nodes g).derivative := by
  exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
    (gapPolynomial_derivative_eval_gapArgmax nodes hn g)

lemma gapDerivativeQuotient_eval_gapArgmax {n : ℕ}
    (nodes : OrderedNodes n) (g : Fin (n - 1)) :
    (gapDerivativeQuotient nodes g).eval (gapArgmax nodes g) =
      (gapPolynomial nodes g).derivative.derivative.eval (gapArgmax nodes g) := by
  have h := congrArg (Polynomial.eval (gapArgmax nodes g))
    (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
      (gapPolynomial nodes g).derivative (gapArgmax nodes g))
  simpa [gapDerivativeQuotient] using h

lemma gapDerivativeQuotient_eval_gapArgmax_neg {n : ℕ}
    (nodes : OrderedNodes n) (hn : 4 ≤ n) (g : Fin (n - 1)) :
    (gapDerivativeQuotient nodes g).eval (gapArgmax nodes g) < 0 := by
  rw [gapDerivativeQuotient_eval_gapArgmax]
  exact gapPolynomial_secondDerivative_eval_gapArgmax_neg nodes hn g

/-- The critical quotient has the `≤ n-3` degree required by the source
Lemma 2/Jacobian matrix. -/
lemma natDegree_gapDerivativeQuotient_le_sub_three {n : ℕ}
    (nodes : OrderedNodes n) (hn : 4 ≤ n) (g : Fin (n - 1)) :
    (gapDerivativeQuotient nodes g).natDegree ≤ n - 3 := by
  have hp : gapPolynomial nodes g ≠ 0 := gapPolynomial_ne_zero_critical nodes g
  have hpdegree : (gapPolynomial nodes g).natDegree ≤ n - 1 := by
    have hdegree := degree_gapPolynomial_le nodes g
    rw [Polynomial.degree_eq_natDegree hp] at hdegree
    exact_mod_cast hdegree
  have hderivative :
      (gapPolynomial nodes g).derivative.natDegree ≤ n - 2 := by
    calc
      (gapPolynomial nodes g).derivative.natDegree ≤
          (gapPolynomial nodes g).natDegree - 1 :=
        Polynomial.natDegree_derivative_le _
      _ ≤ (n - 1) - 1 := Nat.sub_le_sub_right hpdegree 1
      _ = n - 2 := by omega
  rw [gapDerivativeQuotient,
    Polynomial.natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  calc
    (gapPolynomial nodes g).derivative.natDegree - 1 ≤ (n - 2) - 1 :=
      Nat.sub_le_sub_right hderivative 1
    _ = n - 3 := by omega

/-- With exactly three nodes the derivative is at most linear. -/
lemma natDegree_gapPolynomial_derivative_le_one_of_three_nodes
    (nodes : OrderedNodes 3) (g : Fin 2) :
    (gapPolynomial nodes g).derivative.natDegree ≤ 1 := by
  have hp : gapPolynomial nodes g ≠ 0 := by
    intro hzero
    have h := gapPolynomial_eval_left nodes g
    rw [hzero, Polynomial.eval_zero] at h
    norm_num at h
  have hpdegree : (gapPolynomial nodes g).natDegree ≤ 2 := by
    have hdegree := degree_gapPolynomial_le nodes g
    rw [Polynomial.degree_eq_natDegree hp] at hdegree
    exact_mod_cast hdegree
  exact (Polynomial.natDegree_derivative_le _).trans <| by omega

/-- The three-node case of the unique-critical-point claim: the chosen gap
maximizer is the derivative polynomial's unique real root, globally. -/
lemma eq_gapArgmax_of_derivative_eval_eq_zero_of_three_nodes
    (nodes : OrderedNodes 3) (g : Fin 2) {r : ℝ}
    (hr : (gapPolynomial nodes g).derivative.eval r = 0) :
    r = gapArgmax nodes g := by
  let dp : ℝ[X] := (gapPolynomial nodes g).derivative
  have hdp : dp ≠ 0 := gapPolynomial_derivative_ne_zero nodes (by norm_num) g
  have hrmem : r ∈ dp.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdp]
    exact hr
  have hamem : gapArgmax nodes g ∈ dp.roots.toFinset := by
    rw [Multiset.mem_toFinset]
    exact gapArgmax_mem_derivative_roots nodes (by norm_num) g
  by_contra hne
  have hpair : ({r, gapArgmax nodes g} : Finset ℝ) ⊆ dp.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrmem
    · exact hamem
  have hcard : 2 ≤ dp.roots.toFinset.card := by
    have := Finset.card_le_card hpair
    simpa [hne] using this
  have hdegree : dp.roots.toFinset.card ≤ 1 :=
    (Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' dp).trans
        (natDegree_gapPolynomial_derivative_le_one_of_three_nodes nodes g)
  omega

/-- In the two-node case the unique gap coefficient vector is constantly
one, hence the gap polynomial is the constant polynomial one. -/
lemma gapPolynomial_eq_one_of_two_nodes (nodes : OrderedNodes 2) (g : Fin 1) :
    gapPolynomial nodes g = 1 := by
  have hg : g = 0 := Subsingleton.elim _ _
  subst g
  have hcoeff : (gapCoefficient (0 : Fin 1) : Fin 2 → ℝ) = 1 := by
    funext k
    fin_cases k <;> simp [gapCoefficient_of_le, gapCoefficient_of_lt]
  rw [gapPolynomial, hcoeff]
  exact Lagrange.interpolate_one nodes.injective.injOn
    ⟨(0 : Fin 2), Finset.mem_univ _⟩

@[simp]
lemma gapPolynomial_derivative_eq_zero_of_two_nodes (nodes : OrderedNodes 2)
    (g : Fin 1) :
    (gapPolynomial nodes g).derivative = 0 := by
  rw [gapPolynomial_eq_one_of_two_nodes]
  simp

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Interlacing.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# First root-separation lemmas for the de Boor--Pinkus source kernel

Section 2 of de Boor--Pinkus begins its interlacing argument with the facts
that the signed polynomial for one gap changes sign across every other nodal
gap and its derivative vanishes in its own gap.  This file proves those
facts, strictly orders one root in every other gap, proves those selected
roots simple by making the source's implicit multiplicity/parity argument
explicit, and isolates the one remaining degree slot.  Exhaustion in the
degree-`n-2` branch is proved exactly; the degree-`n-1` branch and cross-
polynomial strict interlacing remain for the full source Lemmas 1 and 2.
-/

namespace DeBoorPinkus

noncomputable section

/-- Every point in an earlier open nodal gap lies before every point in a
later open nodal gap. -/
lemma openGap_point_lt_of_gap_lt {n : ℕ} (nodes : OrderedNodes n)
    {g h : Fin (n - 1)} (hgh : g < h) {x y : ℝ}
    (hx : x ∈ openGap nodes g) (hy : y ∈ openGap nodes h) :
    x < y := by
  have hindex : gapRightIndex g ≤ gapLeftIndex h := by
    apply Fin.le_iff_val_le_val.mpr
    simp only [gapRightIndex_val, gapLeftIndex_val]
    omega
  calc
    x < nodes.point (gapRightIndex g) := hx.2
    _ ≤ nodes.point (gapLeftIndex h) := nodes.strictMono.monotone hindex
    _ < y := hy.1

/-- Indices of all nodal gaps other than `g`. -/
abbrev OtherGapIndex {n : ℕ} (g : Fin (n - 1)) :=
  {h : Fin (n - 1) // h ≠ g}

@[simp]
lemma card_otherGapIndex {n : ℕ} (g : Fin (n - 1)) :
    Fintype.card (OtherGapIndex g) = n - 2 := by
  classical
  change Fintype.card {h : Fin (n - 1) // ¬h = g} = n - 2
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin, Fintype.card_unique]
  omega

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/CrossInterlacing.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Cross-polynomial root separation

This file follows the proof of de Boor--Pinkus, Section 2, Lemma 1.  For two
gap polynomials `F_g,F_h` with `g<h`, the source uses the two combinations

`F_g - (-1)^(h-g) F_h` and `F_g + (-1)^(h-g) F_h`.

The first vanishes at all nodal points outside the block and alternates at
the nodes inside it; the second has the complementary nodal pattern.  The
root counts, quotient parity, and resulting signs below prove equations
`(5a--f)` and their strict common-gap root order.
-/

namespace DeBoorPinkus

open _root_.Polynomial
noncomputable section

/-- The parity factor used by the source for a pair of gap indices. -/
def gapPairParity {n : ℕ} (g h : Fin (n - 1)) : ℝ :=
  (-1 : ℝ) ^ (h.val - g.val)

lemma gapPairParity_eq_one_or_neg_one {n : ℕ} (g h : Fin (n - 1)) :
    gapPairParity g h = 1 ∨ gapPairParity g h = -1 := by
  rw [gapPairParity]
  generalize h.val - g.val = m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      rcases ih with ih | ih <;> simp [ih]

@[simp]
lemma sq_gapPairParity {n : ℕ} (g h : Fin (n - 1)) :
    gapPairParity g h ^ 2 = 1 := by
  rcases gapPairParity_eq_one_or_neg_one g h with hp | hp <;> simp [hp]

/-- Coefficient relation underlying both source combinations. -/
lemma gapPairParity_mul_gapCoefficient {n : ℕ} (g h : Fin (n - 1))
    (hgh : g < h) (k : Fin n) :
    gapPairParity g h * gapCoefficient h k =
      if k.val ≤ g.val ∨ h.val < k.val then
        gapCoefficient g k
      else
        -gapCoefficient g k := by
  by_cases hkg : k.val ≤ g.val
  · have hkh : k.val ≤ h.val := hkg.trans hgh.le
    rw [ite_eq_left (Or.inl hkg), gapPairParity, gapCoefficient_of_le g k hkg,
      gapCoefficient_of_le h k hkh]
    have hexp : (h.val - g.val) + (h.val - k.val) =
        (g.val - k.val) + 2 * (h.val - g.val) := by omega
    rw [← pow_add, hexp, pow_add, pow_mul]
    norm_num
  · have hgk : g.val < k.val := Nat.lt_of_not_ge hkg
    by_cases hhk : h.val < k.val
    · rw [ite_eq_left (Or.inr hhk), gapPairParity,
        gapCoefficient_of_lt g k hgk, gapCoefficient_of_lt h k hhk]
      have hexp : (h.val - g.val) + (k.val - h.val - 1) =
          k.val - g.val - 1 := by omega
      rw [← pow_add, hexp]
    · have hkle : k.val ≤ h.val := Nat.le_of_not_gt hhk
      rw [ite_eq_right (by simp [hkg, hhk]), gapPairParity,
        gapCoefficient_of_lt g k hgk, gapCoefficient_of_le h k hkle]
      have hexp : (h.val - g.val) + (h.val - k.val) =
          (k.val - g.val - 1) + (2 * (h.val - k.val) + 1) := by omega
      rw [← pow_add, hexp, pow_add]
      have hodd : (-1 : ℝ) ^ (2 * (h.val - k.val) + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hodd]
      ring

/-- Source `G₁`: difference combination, zero outside the index block. -/
def gapDifferenceCombination {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) : ℝ[X] :=
  gapPolynomial nodes g - C (gapPairParity g h) * gapPolynomial nodes h

/-- Source `G₂`: sum combination, zero inside the index block. -/
def gapSumCombination {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) : ℝ[X] :=
  gapPolynomial nodes g + C (gapPairParity g h) * gapPolynomial nodes h

lemma gapDifferenceCombination_eval_node {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (k : Fin n) :
    (gapDifferenceCombination nodes g h).eval (nodes.point k) =
      if k.val ≤ g.val ∨ h.val < k.val then 0
      else 2 * gapCoefficient g k := by
  rw [gapDifferenceCombination, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, gapPolynomial_eval_node, gapPolynomial_eval_node,
    gapPairParity_mul_gapCoefficient g h hgh k]
  split_ifs <;> ring

lemma gapSumCombination_eval_node {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (k : Fin n) :
    (gapSumCombination nodes g h).eval (nodes.point k) =
      if k.val ≤ g.val ∨ h.val < k.val then 2 * gapCoefficient g k
      else 0 := by
  rw [gapSumCombination, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, gapPolynomial_eval_node, gapPolynomial_eval_node,
    gapPairParity_mul_gapCoefficient g h hgh k]
  split_ifs <;> ring

lemma degree_gapDifferenceCombination_le {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) :
    (gapDifferenceCombination nodes g h).degree ≤ (n - 1 : ℕ) := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · exact degree_gapPolynomial_le nodes g
  · exact (degree_mul_le _ _).trans <| by
      simpa using add_le_add degree_C_le (degree_gapPolynomial_le nodes h)

lemma degree_gapSumCombination_le {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) :
    (gapSumCombination nodes g h).degree ≤ (n - 1 : ℕ) := by
  apply (degree_add_le _ _).trans
  apply max_le
  · exact degree_gapPolynomial_le nodes g
  · exact (degree_mul_le _ _).trans <| by
      simpa using add_le_add degree_C_le (degree_gapPolynomial_le nodes h)

lemma gapDifferenceCombination_ne_zero {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) :
    gapDifferenceCombination nodes g h ≠ 0 := by
  let k : Fin n := gapRightIndex g
  have hinside : ¬(k.val ≤ g.val ∨ h.val < k.val) := by
    simp only [k, gapRightIndex_val]
    omega
  have heval := gapDifferenceCombination_eval_node nodes g h hgh k
  rw [ite_eq_right hinside] at heval
  intro hzero
  rw [hzero, Polynomial.eval_zero] at heval
  have hcoeff := gapCoefficient_ne_zero g k
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  exact (mul_ne_zero htwo hcoeff) heval.symm

/-- The difference combination has a root in every gap strictly between
`g` and `h`; these are the non-nodal roots in the source count for `G₁`. -/
theorem exists_gapDifferenceCombination_root_in_middleGap {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1))
    (hgh : g < h) (hgq : g < q) (hqh : q < h) :
    ∃ r ∈ openGap nodes q, (gapDifferenceCombination nodes g h).eval r = 0 := by
  let P : ℝ[X] := gapDifferenceCombination nodes g h
  let a : ℝ := nodes.point (gapLeftIndex q)
  let b : ℝ := nodes.point (gapRightIndex q)
  have hleftInside : ¬((gapLeftIndex q).val ≤ g.val ∨
      h.val < (gapLeftIndex q).val) := by
    simp only [gapLeftIndex_val]
    omega
  have hrightInside : ¬((gapRightIndex q).val ≤ g.val ∨
      h.val < (gapRightIndex q).val) := by
    simp only [gapRightIndex_val]
    omega
  have ha : P.eval a = 2 * gapCoefficient g (gapLeftIndex q) := by
    simpa only [P, a, ite_eq_right hleftInside] using
      gapDifferenceCombination_eval_node nodes g h hgh (gapLeftIndex q)
  have hb : P.eval b = -(2 * gapCoefficient g (gapLeftIndex q)) := by
    have hqg : q ≠ g := ne_of_gt hgq
    calc
      P.eval b = 2 * gapCoefficient g (gapRightIndex q) := by
        simpa only [P, b, ite_eq_right hrightInside] using
          gapDifferenceCombination_eval_node nodes g h hgh (gapRightIndex q)
      _ = -(2 * gapCoefficient g (gapLeftIndex q)) := by
        rw [gapCoefficient_right_eq_neg_left_of_ne g q hqg]
        ring
  have hab : a ≤ b := (gap_left_lt_right nodes q).le
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) :=
    P.continuous.continuousOn
  rcases gapCoefficient_eq_one_or_neg_one g (gapLeftIndex q) with hc | hc
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo' hab hcont hz
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo hab hcont hz

/-- The complete `n-1`-point root list for the difference combination:
outside the block use its nodal roots; inside use the IVT root in that gap. -/
def gapDifferenceRootPoint {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1)) : ℝ :=
  if hqg : q.val ≤ g.val then
    nodes.point (gapLeftIndex q)
  else if hhq : h.val ≤ q.val then
    nodes.point (gapRightIndex q)
  else
    Classical.choose (exists_gapDifferenceCombination_root_in_middleGap
      nodes g h q hgh (by omega) (by omega))

lemma gapDifferenceRootPoint_eq_left_of_le {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1))
    (hqg : q.val ≤ g.val) :
    gapDifferenceRootPoint nodes g h hgh q = nodes.point (gapLeftIndex q) := by
  simp [gapDifferenceRootPoint, hqg]

lemma gapDifferenceRootPoint_eq_right_of_le {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1))
    (hhq : h.val ≤ q.val) :
    gapDifferenceRootPoint nodes g h hgh q = nodes.point (gapRightIndex q) := by
  have hnqg : ¬q.val ≤ g.val := by omega
  simp [gapDifferenceRootPoint, hnqg, hhq]

lemma gapDifferenceRootPoint_mem_openGap_of_between {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : Fin (n - 1)) (hgq : g < q) (hqh : q < h) :
    gapDifferenceRootPoint nodes g h hgh q ∈ openGap nodes q := by
  have hnqg : ¬q.val ≤ g.val := by omega
  have hnhq : ¬h.val ≤ q.val := by omega
  simp only [gapDifferenceRootPoint, dite_eq_right hnqg, dite_eq_right hnhq]
  exact (Classical.choose_spec (exists_gapDifferenceCombination_root_in_middleGap
    nodes g h q hgh hgq hqh)).1

lemma gapDifferenceCombination_eval_rootPoint {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : Fin (n - 1)) :
    (gapDifferenceCombination nodes g h).eval
      (gapDifferenceRootPoint nodes g h hgh q) = 0 := by
  by_cases hqg : q.val ≤ g.val
  · rw [gapDifferenceRootPoint_eq_left_of_le nodes g h hgh q hqg,
      gapDifferenceCombination_eval_node nodes g h hgh]
    simp [hqg]
  · by_cases hhq : h.val ≤ q.val
    · rw [gapDifferenceRootPoint_eq_right_of_le nodes g h hgh q hhq,
        gapDifferenceCombination_eval_node nodes g h hgh]
      simp [hhq]
    · have hgq : g < q := by exact Fin.lt_def.mpr (Nat.lt_of_not_ge hqg)
      have hqh : q < h := by exact Fin.lt_def.mpr (Nat.lt_of_not_ge hhq)
      simp only [gapDifferenceRootPoint, dite_eq_right hqg, dite_eq_right hhq]
      exact (Classical.choose_spec (exists_gapDifferenceCombination_root_in_middleGap
        nodes g h q hgh hgq hqh)).2

lemma gapDifferenceRootPoint_mem_closedGap {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1)) :
    gapDifferenceRootPoint nodes g h hgh q ∈ closedGap nodes q := by
  by_cases hqg : q.val ≤ g.val
  · rw [gapDifferenceRootPoint_eq_left_of_le nodes g h hgh q hqg]
    exact ⟨le_rfl, (gap_left_lt_right nodes q).le⟩
  · by_cases hhq : h.val ≤ q.val
    · rw [gapDifferenceRootPoint_eq_right_of_le nodes g h hgh q hhq]
      exact ⟨(gap_left_lt_right nodes q).le, le_rfl⟩
    · have hgq : g < q := Fin.lt_def.mpr (Nat.lt_of_not_ge hqg)
      have hqh : q < h := Fin.lt_def.mpr (Nat.lt_of_not_ge hhq)
      have hopen := gapDifferenceRootPoint_mem_openGap_of_between
        nodes g h hgh q hgq hqh
      exact ⟨hopen.1.le, hopen.2.le⟩

lemma gapDifferenceRootPoint_lt_right_of_lt {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1))
    (hqh : q < h) :
    gapDifferenceRootPoint nodes g h hgh q < nodes.point (gapRightIndex q) := by
  by_cases hqg : q.val ≤ g.val
  · rw [gapDifferenceRootPoint_eq_left_of_le nodes g h hgh q hqg]
    exact gap_left_lt_right nodes q
  · have hgq : g < q := Fin.lt_def.mpr (Nat.lt_of_not_ge hqg)
    exact (gapDifferenceRootPoint_mem_openGap_of_between nodes g h hgh q hgq hqh).2

lemma left_lt_gapDifferenceRootPoint_of_lt {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : Fin (n - 1))
    (hgq : g < q) :
    nodes.point (gapLeftIndex q) < gapDifferenceRootPoint nodes g h hgh q := by
  by_cases hhq : h.val ≤ q.val
  · rw [gapDifferenceRootPoint_eq_right_of_le nodes g h hgh q hhq]
    exact gap_left_lt_right nodes q
  · have hqh : q < h := Fin.lt_def.mpr (Nat.lt_of_not_ge hhq)
    exact (gapDifferenceRootPoint_mem_openGap_of_between nodes g h hgh q hgq hqh).1

lemma gapDifferenceRootPoint_strictMono {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) :
    StrictMono (gapDifferenceRootPoint nodes g h hgh) := by
  intro q r hqr
  by_cases hqh : q < h
  · calc
      gapDifferenceRootPoint nodes g h hgh q < nodes.point (gapRightIndex q) :=
        gapDifferenceRootPoint_lt_right_of_lt nodes g h hgh q hqh
      _ ≤ nodes.point (gapLeftIndex r) := nodes.strictMono.monotone <| by
        apply Fin.le_iff_val_le_val.mpr
        simp only [gapRightIndex_val, gapLeftIndex_val]
        omega
      _ ≤ gapDifferenceRootPoint nodes g h hgh r :=
        (gapDifferenceRootPoint_mem_closedGap nodes g h hgh r).1
  · have hhq : h ≤ q := le_of_not_gt hqh
    have hgr : g < r := hgh.trans_le (hhq.trans hqr.le)
    calc
      gapDifferenceRootPoint nodes g h hgh q ≤ nodes.point (gapRightIndex q) :=
        (gapDifferenceRootPoint_mem_closedGap nodes g h hgh q).2
      _ ≤ nodes.point (gapLeftIndex r) := nodes.strictMono.monotone <| by
        apply Fin.le_iff_val_le_val.mpr
        simp only [gapRightIndex_val, gapLeftIndex_val]
        omega
      _ < gapDifferenceRootPoint nodes g h hgh r :=
        left_lt_gapDifferenceRootPoint_of_lt nodes g h hgh r hgr

lemma gapSumCombination_ne_zero {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) :
    gapSumCombination nodes g h ≠ 0 := by
  let k : Fin n := gapLeftIndex g
  have houtside : k.val ≤ g.val ∨ h.val < k.val := by
    exact Or.inl (by simp only [k, gapLeftIndex_val]; exact le_rfl)
  have heval := gapSumCombination_eval_node nodes g h hgh k
  rw [ite_eq_left houtside] at heval
  intro hzero
  rw [hzero, Polynomial.eval_zero] at heval
  have hcoeff := gapCoefficient_ne_zero g k
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  exact (mul_ne_zero htwo hcoeff) heval.symm

/-- The sum combination has a root in every nodal gap outside the closed
index block from `g` through `h`. -/
theorem exists_gapSumCombination_root_in_outerGap {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1))
    (hgh : g < h) (hq : q < g ∨ h < q) :
    ∃ r ∈ openGap nodes q, (gapSumCombination nodes g h).eval r = 0 := by
  let P : ℝ[X] := gapSumCombination nodes g h
  let a : ℝ := nodes.point (gapLeftIndex q)
  let b : ℝ := nodes.point (gapRightIndex q)
  have hleftOutside : (gapLeftIndex q).val ≤ g.val ∨
      h.val < (gapLeftIndex q).val := by
    rcases hq with hqg | hhq
    · exact Or.inl (by simp only [gapLeftIndex_val]; omega)
    · exact Or.inr (by simp only [gapLeftIndex_val]; omega)
  have hrightOutside : (gapRightIndex q).val ≤ g.val ∨
      h.val < (gapRightIndex q).val := by
    rcases hq with hqg | hhq
    · exact Or.inl (by simp only [gapRightIndex_val]; omega)
    · exact Or.inr (by simp only [gapRightIndex_val]; omega)
  have ha : P.eval a = 2 * gapCoefficient g (gapLeftIndex q) := by
    simpa only [P, a, ite_eq_left hleftOutside] using
      gapSumCombination_eval_node nodes g h hgh (gapLeftIndex q)
  have hb : P.eval b = -(2 * gapCoefficient g (gapLeftIndex q)) := by
    have hqg : q ≠ g := by rcases hq with hqg | hhq <;> omega
    calc
      P.eval b = 2 * gapCoefficient g (gapRightIndex q) := by
        simpa only [P, b, ite_eq_left hrightOutside] using
          gapSumCombination_eval_node nodes g h hgh (gapRightIndex q)
      _ = -(2 * gapCoefficient g (gapLeftIndex q)) := by
        rw [gapCoefficient_right_eq_neg_left_of_ne g q hqg]
        ring
  have hab : a ≤ b := (gap_left_lt_right nodes q).le
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) :=
    P.continuous.continuousOn
  rcases gapCoefficient_eq_one_or_neg_one g (gapLeftIndex q) with hc | hc
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo' hab hcont hz
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) := by
      rw [ha, hb, hc]
      norm_num
    exact intermediate_value_Ioo hab hcont hz

/-- A complete source-count list of `n-2` distinct roots of the sum
combination.  The omitted gap index is `h`: outside the block the entry is
an IVT root, while inside the block it is the right nodal endpoint. -/
def gapSumRootPoint {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : OtherGapIndex h) : ℝ :=
  if hqg : q.1 < g then
    Classical.choose (exists_gapSumCombination_root_in_outerGap
      nodes g h q.1 hgh (Or.inl hqg))
  else if hhq : h < q.1 then
    Classical.choose (exists_gapSumCombination_root_in_outerGap
      nodes g h q.1 hgh (Or.inr hhq))
  else
    nodes.point (gapRightIndex q.1)

lemma gapSumRootPoint_mem_openGap_of_outer {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : OtherGapIndex h) (hq : q.1 < g ∨ h < q.1) :
    gapSumRootPoint nodes g h hgh q ∈ openGap nodes q.1 := by
  rcases hq with hqg | hhq
  · simp only [gapSumRootPoint, dite_eq_left hqg]
    exact (Classical.choose_spec (exists_gapSumCombination_root_in_outerGap
      nodes g h q.1 hgh (Or.inl hqg))).1
  · have hnqg : ¬q.1 < g := by omega
    simp only [gapSumRootPoint, dite_eq_right hnqg, dite_eq_left hhq]
    exact (Classical.choose_spec (exists_gapSumCombination_root_in_outerGap
      nodes g h q.1 hgh (Or.inr hhq))).1

lemma gapSumRootPoint_eq_right_of_between {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : OtherGapIndex h) (hgq : g ≤ q.1) (hqh : q.1 < h) :
    gapSumRootPoint nodes g h hgh q = nodes.point (gapRightIndex q.1) := by
  have hnqg : ¬q.1 < g := not_lt.mpr hgq
  have hnhq : ¬h < q.1 := not_lt.mpr hqh.le
  simp [gapSumRootPoint, hnqg, hnhq]

lemma gapSumCombination_eval_rootPoint {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : OtherGapIndex h) :
    (gapSumCombination nodes g h).eval
      (gapSumRootPoint nodes g h hgh q) = 0 := by
  by_cases hqg : q.1 < g
  · simp only [gapSumRootPoint, dite_eq_left hqg]
    exact (Classical.choose_spec (exists_gapSumCombination_root_in_outerGap
      nodes g h q.1 hgh (Or.inl hqg))).2
  · by_cases hhq : h < q.1
    · simp only [gapSumRootPoint, dite_eq_right hqg, dite_eq_left hhq]
      exact (Classical.choose_spec (exists_gapSumCombination_root_in_outerGap
        nodes g h q.1 hgh (Or.inr hhq))).2
    · have hgq : g ≤ q.1 := le_of_not_gt hqg
      have hqh : q.1 < h := lt_of_le_of_ne (le_of_not_gt hhq) q.property
      rw [gapSumRootPoint_eq_right_of_between nodes g h hgh q hgq hqh,
        gapSumCombination_eval_node nodes g h hgh]
      apply ite_eq_right
      simp only [gapRightIndex_val]
      omega

lemma gapSumRootPoint_mem_closedGap {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (q : OtherGapIndex h) :
    gapSumRootPoint nodes g h hgh q ∈ closedGap nodes q.1 := by
  by_cases hqg : q.1 < g
  · have hopen := gapSumRootPoint_mem_openGap_of_outer
      nodes g h hgh q (Or.inl hqg)
    exact ⟨hopen.1.le, hopen.2.le⟩
  · by_cases hhq : h < q.1
    · have hopen := gapSumRootPoint_mem_openGap_of_outer
        nodes g h hgh q (Or.inr hhq)
      exact ⟨hopen.1.le, hopen.2.le⟩
    · have hgq : g ≤ q.1 := le_of_not_gt hqg
      have hqh : q.1 < h := lt_of_le_of_ne (le_of_not_gt hhq) q.property
      rw [gapSumRootPoint_eq_right_of_between nodes g h hgh q hgq hqh]
      exact ⟨(gap_left_lt_right nodes q.1).le, le_rfl⟩

lemma gapSumRootPoint_lt_right_of_outer {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : OtherGapIndex h) (hq : q.1 < g ∨ h < q.1) :
    gapSumRootPoint nodes g h hgh q < nodes.point (gapRightIndex q.1) :=
  (gapSumRootPoint_mem_openGap_of_outer nodes g h hgh q hq).2

lemma left_lt_gapSumRootPoint_of_g_le {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (q : OtherGapIndex h) (hgq : g ≤ q.1) :
    nodes.point (gapLeftIndex q.1) < gapSumRootPoint nodes g h hgh q := by
  by_cases hhq : h < q.1
  · exact (gapSumRootPoint_mem_openGap_of_outer
      nodes g h hgh q (Or.inr hhq)).1
  · have hqh : q.1 < h := lt_of_le_of_ne (le_of_not_gt hhq) q.property
    rw [gapSumRootPoint_eq_right_of_between nodes g h hgh q hgq hqh]
    exact gap_left_lt_right nodes q.1

lemma gapSumRootPoint_strictMono {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) :
    StrictMono (gapSumRootPoint nodes g h hgh) := by
  intro q r hqr
  have hqrval : q.1 < r.1 := hqr
  by_cases hqg : q.1 < g
  · calc
      gapSumRootPoint nodes g h hgh q < nodes.point (gapRightIndex q.1) :=
        gapSumRootPoint_lt_right_of_outer nodes g h hgh q (Or.inl hqg)
      _ ≤ nodes.point (gapLeftIndex r.1) := nodes.strictMono.monotone <| by
        apply Fin.le_iff_val_le_val.mpr
        simp only [gapRightIndex_val, gapLeftIndex_val]
        omega
      _ ≤ gapSumRootPoint nodes g h hgh r :=
        (gapSumRootPoint_mem_closedGap nodes g h hgh r).1
  · by_cases hhq : h < q.1
    · calc
        gapSumRootPoint nodes g h hgh q < nodes.point (gapRightIndex q.1) :=
          gapSumRootPoint_lt_right_of_outer nodes g h hgh q (Or.inr hhq)
        _ ≤ nodes.point (gapLeftIndex r.1) := nodes.strictMono.monotone <| by
          apply Fin.le_iff_val_le_val.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega
        _ ≤ gapSumRootPoint nodes g h hgh r :=
          (gapSumRootPoint_mem_closedGap nodes g h hgh r).1
    · have hgq : g ≤ q.1 := le_of_not_gt hqg
      have hqh : q.1 < h := lt_of_le_of_ne (le_of_not_gt hhq) q.property
      have hgr : g ≤ r.1 := hgq.trans hqrval.le
      rw [gapSumRootPoint_eq_right_of_between nodes g h hgh q hgq hqh]
      calc
        nodes.point (gapRightIndex q.1) ≤ nodes.point (gapLeftIndex r.1) :=
          nodes.strictMono.monotone <| by
            apply Fin.le_iff_val_le_val.mpr
            simp only [gapRightIndex_val, gapLeftIndex_val]
            omega
        _ < gapSumRootPoint nodes g h hgh r :=
          left_lt_gapSumRootPoint_of_g_le nodes g h hgh r hgr

lemma natDegree_gapSumCombination_le_sub_one {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h) :
    (gapSumCombination nodes g h).natDegree ≤ n - 1 := by
  have hdegree := degree_gapSumCombination_le nodes g h
  rw [Polynomial.degree_eq_natDegree
    (gapSumCombination_ne_zero nodes g h hgh)] at hdegree
  exact_mod_cast hdegree

private lemma neg_one_pow_card_filter_mul_prod_pos {α : Type*}
    [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hneg : ∀ x ∈ s, p x → f x < 0)
    (hpos : ∀ x ∈ s, ¬p x → 0 < f x) :
    0 < (-1 : ℝ) ^ (s.filter p).card * ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
      have ih' := ih (fun y hy => hneg y (Finset.mem_insert_of_mem hy))
        (fun y hy => hpos y (Finset.mem_insert_of_mem hy))
      by_cases hpx : p x
      · have hfx : f x < 0 := hneg x (Finset.mem_insert_self x s) hpx
        have hxfilter : x ∉ s.filter p := by simp [hxs]
        rw [Finset.filter_insert, ite_eq_left hpx,
          Finset.card_insert_of_notMem hxfilter, pow_succ,
          Finset.prod_insert hxs]
        nlinarith
      · have hfx : 0 < f x := hpos x (Finset.mem_insert_self x s) hpx
        rw [Finset.filter_insert, ite_eq_right hpx, Finset.prod_insert hxs]
        calc
          0 < ((-1 : ℝ) ^ (s.filter p).card * ∏ y ∈ s, f y) * f x :=
            mul_pos ih' hfx
          _ = (-1 : ℝ) ^ (s.filter p).card * (f x * ∏ y ∈ s, f y) := by ring

private lemma card_filter_middle_otherGapIndex {n : ℕ}
    (g h : Fin (n - 1)) :
    ((Finset.univ : Finset (OtherGapIndex h)).filter
      (fun q => g ≤ q.1 ∧ q.1 < h)).card = h.val - g.val := by
  let S := (Finset.univ : Finset (OtherGapIndex h)).filter
    (fun q => g ≤ q.1 ∧ q.1 < h)
  have himage : S.image (fun q => q.1) = Finset.Ico g h := by
    ext q
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨r, ⟨hgr, hrh⟩, rfl⟩
      exact ⟨hgr, hrh⟩
    · intro hq
      exact ⟨⟨q, ne_of_lt hq.2⟩, ⟨hq.1, hq.2⟩, rfl⟩
  calc
    S.card = (S.image (fun q => q.1)).card := by
      rw [Finset.card_image_of_injective S Subtype.val_injective]
    _ = (Finset.Ico g h).card := congrArg Finset.card himage
    _ = h.val - g.val := by simp

private lemma eval_ne_zero_of_natDegree_le_one_of_endpoint_product_pos
    (Q : ℝ[X]) {a b x : ℝ} (hdegree : Q.natDegree ≤ 1)
    (hprod : 0 < Q.eval a * Q.eval b) (hx : x ∈ Set.Ioo a b) :
    Q.eval x ≠ 0 := by
  intro hxzero
  have hxroot : Q.IsRoot x := hxzero
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hxroot
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.eval_zero] at hprod
    norm_num at hprod
  have hRne : R ≠ 0 := by
    intro hzero
    apply hQne
    rw [hzero, mul_zero] at hR
    exact hR
  have hRdegree : R.natDegree = 0 := by
    have hnat := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero x) hRne,
      natDegree_X_sub_C] at hnat
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hRdegree
  have hc : c ≠ 0 := by
    intro hc
    apply hQne
    simpa [hc] using hR
  have hQprodNeg : Q.eval a * Q.eval b < 0 := by
    rw [hR]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    calc
      (a - x) * c * ((b - x) * c) =
          ((a - x) * (b - x)) * c ^ 2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hx.1) (sub_pos.mpr hx.2))
        (sq_pos_of_ne_zero hc)
  exact hprod.not_gt hQprodNeg

private lemma eval_mul_eval_pos_of_no_root_between (P : ℝ[X])
    {a b : ℝ} (hab : a < b) (ha : P.eval a ≠ 0) (hb : P.eval b ≠ 0)
    (hroot : ∀ {x : ℝ}, x ∈ Set.Ioo a b → ¬P.IsRoot x) :
    0 < P.eval a * P.eval b := by
  have hprodne : P.eval a * P.eval b ≠ 0 := mul_ne_zero ha hb
  apply lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) hprodne.symm
  rcases mul_neg_iff.mp hneg with hsign | hsign
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) :=
      ⟨hsign.2, hsign.1⟩
    obtain ⟨x, hx, hxzero⟩ := intermediate_value_Ioo' hab.le
      P.continuous.continuousOn hz
    exact hroot hx hxzero
  · have hz : (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) := hsign
    obtain ⟨x, hx, hxzero⟩ := intermediate_value_Ioo hab.le
      P.continuous.continuousOn hz
    exact hroot hx hxzero

/-- Product of the `n-2` explicitly listed roots of the sum combination. -/
def gapSumRootProduct {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) : ℝ[X] :=
  ∏ k : OtherGapIndex h, (X - C (gapSumRootPoint nodes g h hgh k))

/-- Reusable checked factor data behind the source's parity argument. -/
structure GapSumFactorData {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) where
  quotient : ℝ[X]
  factor : gapSumCombination nodes g h =
    gapSumRootProduct nodes g h hgh * quotient
  quotient_ne_zero : quotient ≠ 0
  quotient_natDegree_le_one : quotient.natDegree ≤ 1
  quotient_endpoint_product_pos :
    0 < quotient.eval (nodes.point (gapLeftIndex g)) *
      quotient.eval (nodes.point (gapRightIndex h))

private theorem exists_gapSumFactorData {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) :
    Nonempty (GapSumFactorData nodes g h hgh) := by
  classical
  let P : ℝ[X] := gapSumCombination nodes g h
  let root : OtherGapIndex h → ℝ := gapSumRootPoint nodes g h hgh
  let D : ℝ[X] := gapSumRootProduct nodes g h hgh
  have hP : P ≠ 0 := gapSumCombination_ne_zero nodes g h hgh
  have hrootInjective : Function.Injective root :=
    (gapSumRootPoint_strictMono nodes g h hgh).injective
  have hDvd : D ∣ P := by
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C hrootInjective
    · intro k
      rw [Polynomial.dvd_iff_isRoot]
      exact gapSumCombination_eval_rootPoint nodes g h hgh k
  obtain ⟨Q, hQ⟩ := hDvd
  have hDmonic : D.Monic := by
    change (∏ k ∈ (Finset.univ : Finset (OtherGapIndex h)),
      (X - C (root k))).Monic
    exact monic_prod_of_monic _ _ fun k _hk => monic_X_sub_C (root k)
  have hDne : D ≠ 0 := hDmonic.ne_zero
  have hQne : Q ≠ 0 := by
    intro hzero
    apply hP
    rw [hzero, mul_zero] at hQ
    exact hQ
  have hDdegree : D.natDegree = n - 2 := by
    change (∏ k ∈ (Finset.univ : Finset (OtherGapIndex h)),
      (X - C (root k))).natDegree = n - 2
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      card_otherGapIndex]
  have hQdegree : Q.natDegree ≤ 1 := by
    have hnat := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hDne hQne, hDdegree] at hnat
    have hPdegree : P.natDegree ≤ n - 1 := by
      simpa only [P] using natDegree_gapSumCombination_le_sub_one nodes g h hgh
    have hn : 2 ≤ n := by
      have hsub : 0 < n - 1 := lt_of_le_of_lt (Nat.zero_le _) g.isLt
      omega
    omega
  let a : ℝ := nodes.point (gapLeftIndex g)
  let b : ℝ := nodes.point (gapRightIndex h)
  let pairValue : OtherGapIndex h → ℝ := fun k =>
    (a - root k) * (b - root k)
  let middle : OtherGapIndex h → Prop := fun k => g ≤ k.1 ∧ k.1 < h
  have hpairNeg : ∀ k : OtherGapIndex h, middle k → pairValue k < 0 := by
    intro k hk
    have hrootEq : root k = nodes.point (gapRightIndex k.1) := by
      simpa only [root] using gapSumRootPoint_eq_right_of_between
        nodes g h hgh k hk.1 hk.2
    have haroot : a < root k := by
      rw [hrootEq]
      apply nodes.strictMono
      apply Fin.lt_def.mpr
      simp only [gapLeftIndex_val, gapRightIndex_val]
      omega
    have hrootb : root k < b := by
      rw [hrootEq]
      apply nodes.strictMono
      apply Fin.lt_def.mpr
      simp only [gapRightIndex_val]
      omega
    dsimp only [pairValue]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr haroot) (sub_pos.mpr hrootb)
  have hpairPos : ∀ k : OtherGapIndex h, ¬middle k → 0 < pairValue k := by
    intro k hk
    have hkouter : k.1 < g ∨ h < k.1 := by
      by_cases hkg : k.1 < g
      · exact Or.inl hkg
      · right
        have hgk : g ≤ k.1 := le_of_not_gt hkg
        have hnotlt : ¬k.1 < h := fun hlt => hk ⟨hgk, hlt⟩
        exact lt_of_le_of_ne (le_of_not_gt hnotlt) k.property.symm
    rcases hkouter with hkg | hhk
    · have hroota : root k < a := by
        have hmem := gapSumRootPoint_mem_openGap_of_outer
          nodes g h hgh k (Or.inl hkg)
        have hindex : gapRightIndex k.1 ≤ gapLeftIndex g := by
          apply Fin.le_iff_val_le_val.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega
        calc
          root k < nodes.point (gapRightIndex k.1) := by simpa only [root] using hmem.2
          _ ≤ nodes.point (gapLeftIndex g) := nodes.strictMono.monotone hindex
          _ = a := rfl
      have hab : a < b := by
        apply nodes.strictMono
        apply Fin.lt_def.mpr
        simp only [gapLeftIndex_val, gapRightIndex_val]
        omega
      dsimp only [pairValue]
      exact mul_pos (sub_pos.mpr hroota) (sub_pos.mpr (hroota.trans hab))
    · have hbroot : b < root k := by
        have hmem := gapSumRootPoint_mem_openGap_of_outer
          nodes g h hgh k (Or.inr hhk)
        have hindex : gapRightIndex h ≤ gapLeftIndex k.1 := by
          apply Fin.le_iff_val_le_val.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega
        calc
          b = nodes.point (gapRightIndex h) := rfl
          _ ≤ nodes.point (gapLeftIndex k.1) := nodes.strictMono.monotone hindex
          _ < root k := by simpa only [root] using hmem.1
      have hab : a < b := by
        apply nodes.strictMono
        apply Fin.lt_def.mpr
        simp only [gapLeftIndex_val, gapRightIndex_val]
        omega
      dsimp only [pairValue]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans hbroot))
        (sub_neg.mpr hbroot)
  have hpairProduct :
      0 < gapPairParity g h * ∏ k : OtherGapIndex h, pairValue k := by
    have hsign := neg_one_pow_card_filter_mul_prod_pos
      (Finset.univ : Finset (OtherGapIndex h)) middle pairValue
      (fun k _hk => hpairNeg k) (fun k _hk => hpairPos k)
    rw [card_filter_middle_otherGapIndex g h] at hsign
    simpa [gapPairParity] using hsign
  have hDevalProduct : 0 < gapPairParity g h * (D.eval a * D.eval b) := by
    have heq : D.eval a * D.eval b = ∏ k : OtherGapIndex h, pairValue k := by
      simp only [D, gapSumRootProduct, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, pairValue, root]
      rw [← Finset.prod_mul_distrib]
    rw [heq]
    exact hpairProduct
  have hPa : P.eval a = 2 := by
    have houtside : (gapLeftIndex g).val ≤ g.val ∨
        h.val < (gapLeftIndex g).val := Or.inl (by simp)
    rw [show P = gapSumCombination nodes g h from rfl,
      gapSumCombination_eval_node nodes g h hgh, ite_eq_left houtside,
      gapCoefficient_of_le]
    · simp
    · simp
  have hPb : P.eval b = 2 * gapPairParity g h := by
    have houtside : (gapRightIndex h).val ≤ g.val ∨
        h.val < (gapRightIndex h).val := Or.inr (by simp)
    have hrel := gapPairParity_mul_gapCoefficient g h hgh (gapRightIndex h)
    have hhval : h.val < (gapRightIndex h).val := by simp
    rw [ite_eq_left houtside,
      gapCoefficient_of_lt h (gapRightIndex h) hhval] at hrel
    rw [show P = gapSumCombination nodes g h from rfl,
      gapSumCombination_eval_node nodes g h hgh, ite_eq_left houtside, hrel.symm]
    simp only [gapRightIndex_val]
    norm_num
  have hPevalProduct : 0 < gapPairParity g h * (P.eval a * P.eval b) := by
    rw [hPa, hPb]
    nlinarith [sq_gapPairParity g h]
  have hQevalProduct : 0 < Q.eval a * Q.eval b := by
    have hfactor : gapPairParity g h * (P.eval a * P.eval b) =
        (gapPairParity g h * (D.eval a * D.eval b)) * (Q.eval a * Q.eval b) := by
      rw [hQ]
      simp only [Polynomial.eval_mul]
      ring
    have hmul : 0 < (gapPairParity g h * (D.eval a * D.eval b)) *
        (Q.eval a * Q.eval b) := by rwa [← hfactor]
    rcases mul_pos_iff.mp hmul with hgood | hbad
    · exact hgood.2
    · exact (hDevalProduct.not_gt hbad.1).elim
  refine ⟨⟨Q, ?_, hQne, hQdegree, ?_⟩⟩
  · simpa only [P, D] using hQ
  · simpa only [a, b] using hQevalProduct

private lemma card_filter_between_otherGapIndex {n : ℕ}
    (h g u : Fin (n - 1)) (huh : u < h) :
    ((Finset.univ : Finset (OtherGapIndex h)).filter
      (fun k => g ≤ k.1 ∧ k.1 < u)).card = u.val - g.val := by
  let S := (Finset.univ : Finset (OtherGapIndex h)).filter
    (fun k => g ≤ k.1 ∧ k.1 < u)
  have himage : S.image (fun k => k.1) = Finset.Ico g u := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hgj, hju⟩, rfl⟩
      exact ⟨hgj, hju⟩
    · intro hk
      exact ⟨⟨k, ne_of_lt (hk.2.trans huh)⟩, ⟨hk.1, hk.2⟩, rfl⟩
  calc
    S.card = (S.image (fun k => k.1)).card := by
      rw [Finset.card_image_of_injective S Subtype.val_injective]
    _ = (Finset.Ico g u).card := congrArg Finset.card himage
    _ = u.val - g.val := by simp

/-- Source `(5f)` sign on every middle gap. -/
theorem gapSumCombination_sign_middleGap {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1)) (hgh : g < h)
    (hgq : g ≤ q) (hqh : q < h) {x : ℝ} (hx : x ∈ openGap nodes q) :
    0 < (-1 : ℝ) ^ (q.val - g.val) *
      (gapSumCombination nodes g h).eval x := by
  classical
  let data := Classical.choice (exists_gapSumFactorData nodes g h hgh)
  let Q : ℝ[X] := data.quotient
  let D : ℝ[X] := gapSumRootProduct nodes g h hgh
  let root : OtherGapIndex h → ℝ := gapSumRootPoint nodes g h hgh
  let a : ℝ := nodes.point (gapLeftIndex g)
  let b : ℝ := nodes.point (gapRightIndex h)
  have hax : a < x := by
    have hindex : gapLeftIndex g ≤ gapLeftIndex q := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [gapLeftIndex_val]
      omega
    exact lt_of_le_of_lt (nodes.strictMono.monotone hindex) hx.1
  have hxb : x < b := by
    have hindex : gapRightIndex q ≤ gapRightIndex h := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [gapRightIndex_val]
      omega
    exact hx.2.trans_le (nodes.strictMono.monotone hindex)
  have hQa : Q.eval a ≠ 0 :=
    left_ne_zero_of_mul (ne_of_gt data.quotient_endpoint_product_pos)
  have hQx : Q.eval x ≠ 0 :=
    eval_ne_zero_of_natDegree_le_one_of_endpoint_product_pos Q
      data.quotient_natDegree_le_one data.quotient_endpoint_product_pos
      ⟨hax, hxb⟩
  have hQax : 0 < Q.eval a * Q.eval x := by
    apply eval_mul_eval_pos_of_no_root_between Q hax hQa hQx
    intro z hz hzroot
    have hzne := eval_ne_zero_of_natDegree_le_one_of_endpoint_product_pos Q
      data.quotient_natDegree_le_one data.quotient_endpoint_product_pos
      ⟨hz.1, hz.2.trans hxb⟩
    exact hzne hzroot
  let pairValue : OtherGapIndex h → ℝ := fun k =>
    (a - root k) * (x - root k)
  let before : OtherGapIndex h → Prop := fun k => g ≤ k.1 ∧ k.1 < q
  have hpairNeg : ∀ k : OtherGapIndex h, before k → pairValue k < 0 := by
    intro k hk
    have hk_h : k.1 < h := hk.2.trans hqh
    have hrootEq : root k = nodes.point (gapRightIndex k.1) := by
      simpa only [root] using gapSumRootPoint_eq_right_of_between
        nodes g h hgh k hk.1 hk_h
    have haroot : a < root k := by
      rw [hrootEq]
      apply nodes.strictMono
      apply Fin.lt_def.mpr
      simp only [gapLeftIndex_val, gapRightIndex_val]
      omega
    have hrootx : root k < x := by
      rw [hrootEq]
      have hindex : gapRightIndex k.1 ≤ gapLeftIndex q := by
        apply Fin.le_iff_val_le_val.mpr
        simp only [gapRightIndex_val, gapLeftIndex_val]
        omega
      exact lt_of_le_of_lt (nodes.strictMono.monotone hindex) hx.1
    dsimp only [pairValue]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr haroot) (sub_pos.mpr hrootx)
  have hpairPos : ∀ k : OtherGapIndex h, ¬before k → 0 < pairValue k := by
    intro k hk
    by_cases hkg : k.1 < g
    · have hroota : root k < a := by
        have hmem := gapSumRootPoint_mem_openGap_of_outer
          nodes g h hgh k (Or.inl hkg)
        have hindex : gapRightIndex k.1 ≤ gapLeftIndex g := by
          apply Fin.le_iff_val_le_val.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega
        calc
          root k < nodes.point (gapRightIndex k.1) := by simpa only [root] using hmem.2
          _ ≤ nodes.point (gapLeftIndex g) := nodes.strictMono.monotone hindex
          _ = a := rfl
      dsimp only [pairValue]
      exact mul_pos (sub_pos.mpr hroota) (sub_pos.mpr (hroota.trans hax))
    · have hgk : g ≤ k.1 := le_of_not_gt hkg
      have hqk : q ≤ k.1 := by
        by_contra hnot
        exact hk ⟨hgk, lt_of_not_ge hnot⟩
      have hxroot : x < root k := by
        by_cases hhk : h < k.1
        · have hmem := gapSumRootPoint_mem_openGap_of_outer
            nodes g h hgh k (Or.inr hhk)
          have hindex : gapRightIndex q ≤ gapLeftIndex k.1 := by
            apply Fin.le_iff_val_le_val.mpr
            simp only [gapRightIndex_val, gapLeftIndex_val]
            omega
          calc
            x < nodes.point (gapRightIndex q) := hx.2
            _ ≤ nodes.point (gapLeftIndex k.1) := nodes.strictMono.monotone hindex
            _ < root k := by simpa only [root] using hmem.1
        · have hkh : k.1 < h :=
            lt_of_le_of_ne (le_of_not_gt hhk) k.property
          have hrootEq : root k = nodes.point (gapRightIndex k.1) := by
            simpa only [root] using gapSumRootPoint_eq_right_of_between
              nodes g h hgh k hgk hkh
          rw [hrootEq]
          have hindex : gapRightIndex q ≤ gapRightIndex k.1 := by
            apply Fin.le_iff_val_le_val.mpr
            simp only [gapRightIndex_val]
            omega
          exact hx.2.trans_le (nodes.strictMono.monotone hindex)
      dsimp only [pairValue]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hax.trans hxroot))
        (sub_neg.mpr hxroot)
  have hDax : 0 < (-1 : ℝ) ^ (q.val - g.val) * (D.eval a * D.eval x) := by
    have hsign := neg_one_pow_card_filter_mul_prod_pos
      (Finset.univ : Finset (OtherGapIndex h)) before pairValue
      (fun k _hk => hpairNeg k) (fun k _hk => hpairPos k)
    rw [card_filter_between_otherGapIndex h g q hqh] at hsign
    have heq : D.eval a * D.eval x = ∏ k : OtherGapIndex h, pairValue k := by
      simp only [D, gapSumRootProduct, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, pairValue, root]
      rw [← Finset.prod_mul_distrib]
    rw [heq]
    simpa using hsign
  have hPa : (gapSumCombination nodes g h).eval a = 2 := by
    have houtside : (gapLeftIndex g).val ≤ g.val ∨
        h.val < (gapLeftIndex g).val := Or.inl (by simp)
    rw [gapSumCombination_eval_node nodes g h hgh, ite_eq_left houtside,
      gapCoefficient_of_le]
    · simp
    · simp
  have hfactor : gapSumCombination nodes g h = D * Q := by
    simpa only [D, Q] using data.factor
  have htotal : 0 < (-1 : ℝ) ^ (q.val - g.val) *
      ((gapSumCombination nodes g h).eval a *
        (gapSumCombination nodes g h).eval x) := by
    rw [hfactor]
    simp only [Polynomial.eval_mul]
    nlinarith [mul_pos hDax hQax]
  rw [hPa] at htotal
  nlinarith

/-- Monic product over the exhaustive root list of the difference
combination. -/
def gapDifferenceRootProduct {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) : ℝ[X] :=
  ∏ q : Fin (n - 1), (X - C (gapDifferenceRootPoint nodes g h hgh q))

/-- Since the difference combination has exactly `n-1` roots and degree at
most `n-1`, it is a nonzero scalar multiple of its monic root product. -/
structure GapDifferenceFactorData {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) where
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  factor : gapDifferenceCombination nodes g h =
    gapDifferenceRootProduct nodes g h hgh * C scale

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/DerivativeInterlacing.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Derivative interlacing and the critical-quotient sign table

This file isolates source Lemma 2 of de Boor--Pinkus.  The critical points
`gapArgmax nodes g` are written in their actual nodal-gap order, and the
quotient `gapDerivativeQuotient nodes g = F'_g / (X - τ_g)` is kept in the
fixed sign convention of `GapCritical`.
-/

namespace DeBoorPinkus

open _root_.Polynomial
noncomputable section

/-- Critical points occur in strict nodal-gap order. -/
lemma gapArgmax_lt_of_gap_lt {n : ℕ} (nodes : OrderedNodes n)
    (hn : 3 ≤ n) {g h : Fin (n - 1)} (hgh : g < h) :
    gapArgmax nodes g < gapArgmax nodes h := by
  exact openGap_point_lt_of_gap_lt nodes hgh
    (gapArgmax_mem_openGap nodes hn g)
    (gapArgmax_mem_openGap nodes hn h)

lemma gapArgmax_strictMono {n : ℕ} (nodes : OrderedNodes n) (hn : 3 ≤ n) :
    StrictMono (gapArgmax nodes) :=
  fun _g _h hgh => gapArgmax_lt_of_gap_lt nodes hn hgh

/-- Off the removed critical point, quotient evaluation is exactly derivative
evaluation divided by the ordered critical-point displacement. -/
lemma gapDerivativeQuotient_eval_eq_derivative_div {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) (i j : Fin (n - 1)) (hij : j ≠ i) :
    (gapDerivativeQuotient nodes i).eval (gapArgmax nodes j) =
      (gapPolynomial nodes i).derivative.eval (gapArgmax nodes j) /
        (gapArgmax nodes j - gapArgmax nodes i) := by
  have hargne : gapArgmax nodes j - gapArgmax nodes i ≠ 0 := by
    rw [sub_ne_zero]
    exact (gapArgmax_strictMono nodes hn).injective.ne hij
  have hfactor := congrArg (Polynomial.eval (gapArgmax nodes j))
    (X_sub_C_gapArgmax_mul_gapDerivativeQuotient nodes hn i)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfactor
  rw [eq_div_iff hargne]
  calc
    (gapDerivativeQuotient nodes i).eval (gapArgmax nodes j) *
        (gapArgmax nodes j - gapArgmax nodes i) =
        (gapArgmax nodes j - gapArgmax nodes i) *
          (gapDerivativeQuotient nodes i).eval (gapArgmax nodes j) := by ring
    _ = (gapPolynomial nodes i).derivative.eval (gapArgmax nodes j) := hfactor

/-- The raw quotient sign table used by the Jacobian evaluation matrix.
The committed sign convention makes every diagonal entry negative.  Every
off-diagonal entry has checkerboard sign `(-1)^(i+j)`.

The finite Markov/Wronskian argument below inhabits this proposition for
every `n ≥ 4`; the separate constant-quotient proof handles `n = 3`. -/
def DerivativeQuotientSignTable {n : ℕ} (nodes : OrderedNodes n) : Prop :=
  (∀ i : Fin (n - 1),
    (gapDerivativeQuotient nodes i).eval (gapArgmax nodes i) < 0) ∧
  (∀ i j : Fin (n - 1), i ≠ j →
    0 < (-1 : ℝ) ^ (i.val + j.val) *
      (gapDerivativeQuotient nodes i).eval (gapArgmax nodes j))

/-- The derivative-evaluation form of the off-diagonal part of source
Lemma 2.  Splitting at `i<j` is intentional: the factor
`\tau_j-\tau_i` changes sign across the diagonal.

This is the exact finite Markov conclusion proved below from the source's
sum/difference root counts and a checked negative-squares Wronskian
identity. -/
def CrossDerivativeCriticalSignTable {n : ℕ}
    (nodes : OrderedNodes n) : Prop :=
  (∀ i j : Fin (n - 1), i < j →
    0 < (-1 : ℝ) ^ (i.val + j.val) *
      (gapPolynomial nodes i).derivative.eval (gapArgmax nodes j)) ∧
  (∀ i j : Fin (n - 1), j < i →
    (-1 : ℝ) ^ (i.val + j.val) *
      (gapPolynomial nodes i).derivative.eval (gapArgmax nodes j) < 0)

/-- Conversely, once the finite Markov derivative signs are known, division
by the ordered critical displacement gives the paper's quotient sign table.
The diagonal is supplied independently by strict concavity on the owning
gap. -/
theorem derivativeQuotientSignTable_of_crossDerivativeCriticalSignTable
    {n : ℕ} (nodes : OrderedNodes n) (hn : 4 ≤ n)
    (hcross : CrossDerivativeCriticalSignTable nodes) :
    DerivativeQuotientSignTable nodes := by
  constructor
  · exact fun i => gapDerivativeQuotient_eval_gapArgmax_neg nodes hn i
  · intro i j hij
    rw [gapDerivativeQuotient_eval_eq_derivative_div nodes (by omega) i j hij.symm]
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · simpa only [div_eq_mul_inv, mul_assoc] using
        div_pos (hcross.1 i j hijlt)
          (sub_pos.mpr (gapArgmax_lt_of_gap_lt nodes (by omega) hijlt))
    · simpa only [div_eq_mul_inv, mul_assoc] using
        div_pos_of_neg_of_neg (hcross.2 i j hjilt)
          (sub_neg.mpr (gapArgmax_lt_of_gap_lt nodes (by omega) hjilt))

/-! ### A finite Markov kernel via the two source combinations

For `D = F_g - ε F_h` and `S = F_g + ε F_h`, the checked roots of
`D` are exhaustive and simple.  The source `S`-roots lie one in every
interval between consecutive `D`-roots.  The following elementary
Lagrange/Wronskian kernel is the finite specialization needed here: if the
residues `S(d_k) / D'(d_k)` are positive, then

`D S' - D' S < 0`

on the whole real line.  This is the sum-of-negative-squares proof of the
Markov monotonicity assertion, not an imported interlacing theorem. -/

private def finiteRootProduct {m : ℕ} (d : Fin m → ℝ) : ℝ[X] :=
  ∏ k : Fin m, (X - C (d k))

private def finiteRootComplement {m : ℕ} (d : Fin m → ℝ)
    (k : Fin m) : ℝ[X] :=
  ∏ l ∈ (Finset.univ.erase k : Finset (Fin m)), (X - C (d l))

private lemma finiteRootProduct_eq_mul_complement {m : ℕ}
    (d : Fin m → ℝ) (k : Fin m) :
    finiteRootProduct d = (X - C (d k)) * finiteRootComplement d k := by
  classical
  rw [finiteRootProduct, Fintype.prod_eq_mul_prod_compl k]
  simp only [finiteRootComplement, Finset.compl_singleton]

private lemma finiteRootComplement_eval_self_ne_zero {m : ℕ}
    {d : Fin m → ℝ} (hd : Function.Injective d) (k : Fin m) :
    (finiteRootComplement d k).eval (d k) ≠ 0 := by
  classical
  simp only [finiteRootComplement, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
  exact sub_ne_zero.mpr (hd.ne hlk.symm)

private lemma finiteRootProduct_derivative_eval_root {m : ℕ}
    (d : Fin m → ℝ) (k : Fin m) :
    (finiteRootProduct d).derivative.eval (d k) =
      (finiteRootComplement d k).eval (d k) := by
  rw [finiteRootProduct_eq_mul_complement d k, Polynomial.derivative_mul]
  simp

/-- Cardinal basis attached to a finite strictly ordered root list, written
in the unnormalized complement-product form needed by the Wronskian
calculation. -/
private def finiteRootBasis {m : ℕ} (d : Fin m → ℝ)
    (k : Fin m) : ℝ[X] :=
  C ((finiteRootComplement d k).eval (d k))⁻¹ *
    finiteRootComplement d k

private lemma finiteRootBasis_eval_self {m : ℕ} {d : Fin m → ℝ}
    (hd : Function.Injective d) (k : Fin m) :
    (finiteRootBasis d k).eval (d k) = 1 := by
  rw [finiteRootBasis, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (finiteRootComplement_eval_self_ne_zero hd k)

private lemma finiteRootBasis_eval_of_ne {m : ℕ} {d : Fin m → ℝ}
    (k l : Fin m) (hlk : l ≠ k) :
    (finiteRootBasis d k).eval (d l) = 0 := by
  classical
  rw [finiteRootBasis, Polynomial.eval_mul, Polynomial.eval_C]
  suffices (finiteRootComplement d k).eval (d l) = 0 by rw [this, mul_zero]
  simp only [finiteRootComplement, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
  simp

private lemma finiteRootBasis_eq_lagrangeBasis {m : ℕ}
    {d : Fin m → ℝ} (hd : Function.Injective d) (k : Fin m) :
    finiteRootBasis d k = Lagrange.basis Finset.univ d k := by
  classical
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hd.injOn
  · have hEvalNe := finiteRootComplement_eval_self_ne_zero hd k
    have hComplementNe : finiteRootComplement d k ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.eval_zero] at hEvalNe
      exact hEvalNe rfl
    rw [finiteRootBasis, Polynomial.degree_mul,
      Polynomial.degree_C (inv_ne_zero hEvalNe), zero_add,
      Polynomial.degree_eq_natDegree hComplementNe,
      finiteRootComplement, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    exact_mod_cast Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one
  · have hdegree := Lagrange.degree_basis hd.injOn (Finset.mem_univ k)
    rw [hdegree, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.zero_lt_one
  · intro l _hl
    by_cases hlk : l = k
    · subst l
      rw [finiteRootBasis_eval_self hd]
      exact (Lagrange.eval_basis_self hd.injOn (Finset.mem_univ k)).symm
    · rw [finiteRootBasis_eval_of_ne k l hlk]
      exact (Lagrange.eval_basis_of_ne (Ne.symm hlk) (Finset.mem_univ l)).symm

private lemma finiteRootBasis_wronskian {m : ℕ} (d : Fin m → ℝ)
    (scale : ℝ) (k : Fin m) (x : ℝ) :
    ((finiteRootProduct d * C scale).eval x *
        (finiteRootBasis d k).derivative.eval x -
      (finiteRootProduct d * C scale).derivative.eval x *
        (finiteRootBasis d k).eval x) =
      -(scale * ((finiteRootComplement d k).eval (d k))⁻¹) *
        ((finiteRootComplement d k).eval x) ^ 2 := by
  rw [finiteRootProduct_eq_mul_complement d k]
  simp only [finiteRootBasis, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_zero,
    Polynomial.eval_one]
  ring

private lemma finiteRootScaledBasis_wronskian {m : ℕ}
    (d : Fin m → ℝ) (scale value : ℝ) (k : Fin m) (x : ℝ) :
    ((finiteRootProduct d * C scale).eval x *
        (C value * finiteRootBasis d k).derivative.eval x -
      (finiteRootProduct d * C scale).derivative.eval x *
        (C value * finiteRootBasis d k).eval x) =
      -(value * scale *
          ((finiteRootComplement d k).eval (d k))⁻¹) *
        ((finiteRootComplement d k).eval x) ^ 2 := by
  have hbase := finiteRootBasis_wronskian d scale k x
  calc
    (finiteRootProduct d * C scale).eval x *
          (C value * finiteRootBasis d k).derivative.eval x -
        (finiteRootProduct d * C scale).derivative.eval x *
          (C value * finiteRootBasis d k).eval x =
        value * ((finiteRootProduct d * C scale).eval x *
          (finiteRootBasis d k).derivative.eval x -
        (finiteRootProduct d * C scale).derivative.eval x *
          (finiteRootBasis d k).eval x) := by
            simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
              zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_C]
            ring
    _ = value * (-(scale *
          ((finiteRootComplement d k).eval (d k))⁻¹) *
        ((finiteRootComplement d k).eval x) ^ 2) := by rw [hbase]
    _ = -(value * scale *
          ((finiteRootComplement d k).eval (d k))⁻¹) *
        ((finiteRootComplement d k).eval x) ^ 2 := by ring

private def finiteRootInterpolant {m : ℕ} (d : Fin m → ℝ)
    (S : ℝ[X]) : ℝ[X] :=
  ∑ k : Fin m, C (S.eval (d k)) * finiteRootBasis d k

private lemma finiteRootInterpolant_eq_lagrange {m : ℕ}
    {d : Fin m → ℝ} (hd : Function.Injective d) (S : ℝ[X]) :
    finiteRootInterpolant d S =
      Lagrange.interpolate Finset.univ d (fun k => S.eval (d k)) := by
  classical
  rw [finiteRootInterpolant, Lagrange.interpolate_apply]
  simp only [finiteRootBasis_eq_lagrangeBasis hd]

private lemma finiteRootInterpolant_degree_lt {m : ℕ}
    {d : Fin m → ℝ} (hd : Function.Injective d) (S : ℝ[X]) :
    (finiteRootInterpolant d S).degree < m := by
  rw [finiteRootInterpolant_eq_lagrange hd]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (v := d)
      (fun k => S.eval (d k)) hd.injOn

private lemma finiteRootInterpolant_eval_root {m : ℕ}
    {d : Fin m → ℝ} (hd : Function.Injective d) (S : ℝ[X])
    (k : Fin m) :
    (finiteRootInterpolant d S).eval (d k) = S.eval (d k) := by
  rw [finiteRootInterpolant_eq_lagrange hd]
  exact Lagrange.eval_interpolate_at_node _ hd.injOn (Finset.mem_univ k)

private lemma exists_finiteRootComplement_eval_ne_zero {m : ℕ}
    (hm : 0 < m) {d : Fin m → ℝ} (hd : Function.Injective d) (x : ℝ) :
    ∃ k : Fin m, (finiteRootComplement d k).eval x ≠ 0 := by
  classical
  by_cases hx : ∃ k : Fin m, x = d k
  · obtain ⟨k, rfl⟩ := hx
    exact ⟨k, finiteRootComplement_eval_self_ne_zero hd k⟩
  · let k : Fin m := ⟨0, hm⟩
    refine ⟨k, ?_⟩
    simp only [finiteRootComplement, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro l _hl
    exact sub_ne_zero.mpr (fun heq => hx ⟨l, heq⟩)

/-- Finite V. A. Markov specialization in the form actually consumed below.
The proof is Lagrange interpolation modulo the exhaustive root product.
Every residue contributes a negative square, and at least one complementary
root product is nonzero at each real point. -/
private theorem finite_markov_wronskian_neg {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℝ) (hd : Function.Injective d) (scale : ℝ)
    (hscale : scale ≠ 0) (S : ℝ[X]) (hSdegree : S.natDegree ≤ m)
    (hresidue : ∀ k : Fin m,
      0 < S.eval (d k) *
        (finiteRootProduct d * C scale).derivative.eval (d k))
    (x : ℝ) :
    (finiteRootProduct d * C scale).eval x * S.derivative.eval x -
      (finiteRootProduct d * C scale).derivative.eval x * S.eval x < 0 := by
  classical
  let M : ℝ[X] := finiteRootProduct d
  let D : ℝ[X] := M * C scale
  let R : ℝ[X] := finiteRootInterpolant d S
  have hMmonic : M.Monic := by
    change (∏ k ∈ (Finset.univ : Finset (Fin m)), (X - C (d k))).Monic
    exact monic_prod_of_monic _ _ fun k _hk => monic_X_sub_C (d k)
  have hMne : M ≠ 0 := hMmonic.ne_zero
  have hMdegree : M.natDegree = m := by
    change (∏ k ∈ (Finset.univ : Finset (Fin m)),
      (X - C (d k))).natDegree = m
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
  have hRdegree : R.degree < m := by
    simpa only [R] using finiteRootInterpolant_degree_lt hd S
  have hRnatDegree : R.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_degree_le]
    exact hRdegree.le
  have hMdvd : M ∣ S - R := by
    change (∏ k : Fin m, (X - C (d k))) ∣ S - R
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C hd
    · intro k
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
        Polynomial.eval_sub]
      change S.eval (d k) - (finiteRootInterpolant d S).eval (d k) = 0
      rw [finiteRootInterpolant_eval_root hd S k, sub_self]
  obtain ⟨Q, hQ⟩ := hMdvd
  have hSRdegree : (S - R).natDegree ≤ m :=
    (Polynomial.natDegree_sub_le S R).trans (max_le hSdegree hRnatDegree)
  have hQdegree : Q.natDegree = 0 := by
    by_cases hQzero : Q = 0
    · simp [hQzero]
    · have hproduct : (M * Q).natDegree ≤ m := by
        rw [← hQ]
        exact hSRdegree
      rw [Polynomial.natDegree_mul hMne hQzero, hMdegree] at hproduct
      omega
  obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hQdegree
  have hSfactor : S = R + M * C q := by
    rw [← hq] at hQ
    calc
      S = (S - R) + R := by ring
      _ = M * C q + R := by rw [hQ]
      _ = R + M * C q := by ring
  have hWinvariant :
      D.eval x * S.derivative.eval x - D.derivative.eval x * S.eval x =
        D.eval x * R.derivative.eval x - D.derivative.eval x * R.eval x := by
    rw [hSfactor]
    dsimp only [D]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, mul_zero, add_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  let coefficient : Fin m → ℝ := fun k =>
    S.eval (d k) * scale *
      ((finiteRootComplement d k).eval (d k))⁻¹
  have hcoefficient : ∀ k : Fin m, 0 < coefficient k := by
    intro k
    let e : ℝ := (finiteRootComplement d k).eval (d k)
    have he : e ≠ 0 := finiteRootComplement_eval_self_ne_zero hd k
    have hderivative : D.derivative.eval (d k) = e * scale := by
      simp only [D, M, Polynomial.derivative_mul, Polynomial.derivative_C,
        mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C]
      rw [finiteRootProduct_derivative_eval_root]
    have hpositive : 0 < S.eval (d k) * (e * scale) := by
      rw [← hderivative]
      simpa only [D, M] using hresidue k
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have heq : coefficient k * e ^ 2 = S.eval (d k) * (e * scale) := by
      dsimp only [coefficient, e]
      field_simp
    nlinarith
  have hWsum :
      D.eval x * R.derivative.eval x - D.derivative.eval x * R.eval x =
        -∑ k : Fin m, coefficient k *
          ((finiteRootComplement d k).eval x) ^ 2 := by
    simp only [R, finiteRootInterpolant, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [finiteRootScaledBasis_wronskian]
    simp only [coefficient]
    ring
  have hsumPos : 0 < ∑ k : Fin m, coefficient k *
      ((finiteRootComplement d k).eval x) ^ 2 := by
    apply Finset.sum_pos'
    · intro k _hk
      exact mul_nonneg (hcoefficient k).le (sq_nonneg _)
    · obtain ⟨k, hk⟩ := exists_finiteRootComplement_eval_ne_zero hm hd x
      exact ⟨k, Finset.mem_univ k,
        mul_pos (hcoefficient k) (sq_pos_of_ne_zero hk)⟩
  rw [hWinvariant, hWsum]
  exact neg_neg_of_pos hsumPos

private lemma negOnePowFilter_mul_prod_pos {α : Type*}
    [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hneg : ∀ x ∈ s, p x → f x < 0)
    (hpos : ∀ x ∈ s, ¬p x → 0 < f x) :
    0 < (-1 : ℝ) ^ (s.filter p).card * ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
      have ih' := ih (fun y hy => hneg y (Finset.mem_insert_of_mem hy))
        (fun y hy => hpos y (Finset.mem_insert_of_mem hy))
      by_cases hpx : p x
      · have hfx : f x < 0 := hneg x (Finset.mem_insert_self x s) hpx
        have hxfilter : x ∉ s.filter p := by simp [hxs]
        rw [Finset.filter_insert, ite_eq_left hpx,
          Finset.card_insert_of_notMem hxfilter, pow_succ,
          Finset.prod_insert hxs]
        nlinarith
      · have hfx : 0 < f x := hpos x (Finset.mem_insert_self x s) hpx
        rw [Finset.filter_insert, ite_eq_right hpx, Finset.prod_insert hxs]
        calc
          0 < ((-1 : ℝ) ^ (s.filter p).card * ∏ y ∈ s, f y) * f x :=
            mul_pos ih' hfx
          _ = (-1 : ℝ) ^ (s.filter p).card *
              (f x * ∏ y ∈ s, f y) := by ring

private lemma card_filter_gt_erase_fin {m : ℕ} (k : Fin m) :
    (((Finset.univ.erase k : Finset (Fin m)).filter
      (fun l => k < l))).card = m - 1 - k.val := by
  have heq : (Finset.univ.erase k : Finset (Fin m)).filter
      (fun l => k < l) = Finset.Ioi k := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_Ioi]
    omega
  rw [heq]
  simp

/-- Sign of the derivative of a monic product at its `k`th strictly ordered
root. -/
private lemma finiteRootComplement_checkerboard_sign {m : ℕ}
    {d : Fin m → ℝ} (hd : StrictMono d) (k : Fin m) :
    0 < (-1 : ℝ) ^ (m - 1 - k.val) *
      (finiteRootComplement d k).eval (d k) := by
  classical
  have hsign := negOnePowFilter_mul_prod_pos
    (Finset.univ.erase k : Finset (Fin m)) (fun l => k < l)
    (fun l => d k - d l)
    (fun l _hl hkl => sub_neg.mpr (hd hkl))
    (fun l hl hnkl => by
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      exact sub_pos.mpr (hd (lt_of_le_of_ne (le_of_not_gt hnkl) hlk)))
  rw [card_filter_gt_erase_fin k] at hsign
  simpa only [finiteRootComplement, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hsign

/-- Public `CrossInterlacing` exposes the factor-data structure but keeps its
choice private.  Reconstruct the witness here so the Markov kernel can use
the actual leading scale without assuming it. -/
private theorem exists_markovGapDifferenceFactorData {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h) :
    Nonempty (GapDifferenceFactorData nodes g h hgh) := by
  classical
  let P : ℝ[X] := gapDifferenceCombination nodes g h
  let root : Fin (n - 1) → ℝ := gapDifferenceRootPoint nodes g h hgh
  let D : ℝ[X] := gapDifferenceRootProduct nodes g h hgh
  have hP : P ≠ 0 := gapDifferenceCombination_ne_zero nodes g h hgh
  have hrootInjective : Function.Injective root :=
    (gapDifferenceRootPoint_strictMono nodes g h hgh).injective
  have hDvd : D ∣ P := by
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C hrootInjective
    · intro q
      rw [Polynomial.dvd_iff_isRoot]
      exact gapDifferenceCombination_eval_rootPoint nodes g h hgh q
  obtain ⟨Q, hQ⟩ := hDvd
  have hDmonic : D.Monic := by
    change (∏ q ∈ (Finset.univ : Finset (Fin (n - 1))),
      (X - C (root q))).Monic
    exact monic_prod_of_monic _ _ fun q _hq => monic_X_sub_C (root q)
  have hDne : D ≠ 0 := hDmonic.ne_zero
  have hQne : Q ≠ 0 := by
    intro hzero
    apply hP
    rw [hzero, mul_zero] at hQ
    exact hQ
  have hDdegree : D.natDegree = n - 1 := by
    change (∏ q ∈ (Finset.univ : Finset (Fin (n - 1))),
      (X - C (root q))).natDegree = n - 1
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
  have hQdegree : Q.natDegree = 0 := by
    have hnat := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hDne hQne, hDdegree] at hnat
    have hPdegree : P.natDegree ≤ n - 1 := by
      have hdegree := degree_gapDifferenceCombination_le nodes g h
      rw [Polynomial.degree_eq_natDegree hP] at hdegree
      exact_mod_cast hdegree
    omega
  obtain ⟨c, hcQ⟩ := Polynomial.natDegree_eq_zero.mp hQdegree
  have hc : c ≠ 0 := by
    intro hzero
    apply hQne
    rw [← hcQ, hzero, C_0]
  refine ⟨⟨c, hc, ?_⟩⟩
  calc
    gapDifferenceCombination nodes g h = P := rfl
    _ = D * Q := hQ
    _ = gapDifferenceRootProduct nodes g h hgh * C c := by
      rw [← hcQ]

private lemma negOnePow_add_eq_sub {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ (b - a) := by
  have heq : a + b = (b - a) + 2 * a := by omega
  rw [heq, pow_add, pow_mul]
  norm_num

@[simp]
private lemma sq_negOnePow (a : ℕ) : ((-1 : ℝ) ^ a) ^ 2 = 1 := by
  rw [← pow_mul]
  have heq : a * 2 = 2 * a := by omega
  rw [heq, pow_mul]
  norm_num

/-- The source sum combination has the same checkerboard sign as the
derivative of the difference combination at every exhaustive difference
root. -/
private lemma gapSumCombination_eval_differenceRoot_checkerboard {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1)) (hgh : g < h) :
    0 < (-1 : ℝ) ^ (g.val + q.val) *
      (gapSumCombination nodes g h).eval
        (gapDifferenceRootPoint nodes g h hgh q) := by
  by_cases hqg : q.val ≤ g.val
  · rw [gapDifferenceRootPoint_eq_left_of_le nodes g h hgh q hqg,
      gapSumCombination_eval_node nodes g h hgh]
    have houtside : (gapLeftIndex q).val ≤ g.val ∨
        h.val < (gapLeftIndex q).val := Or.inl (by simpa using hqg)
    rw [ite_eq_left houtside,
      gapCoefficient_of_le g (gapLeftIndex q) (by simpa using hqg)]
    simp only [gapLeftIndex_val]
    have hparity : (-1 : ℝ) ^ (g.val + q.val) =
        (-1 : ℝ) ^ (g.val - q.val) := by
      simpa only [Nat.add_comm] using negOnePow_add_eq_sub hqg
    rw [hparity]
    nlinarith [sq_negOnePow (g.val - q.val)]
  · by_cases hhq : h.val ≤ q.val
    · rw [gapDifferenceRootPoint_eq_right_of_le nodes g h hgh q hhq,
        gapSumCombination_eval_node nodes g h hgh]
      have houtside : (gapRightIndex q).val ≤ g.val ∨
          h.val < (gapRightIndex q).val := Or.inr (by simp; omega)
      have hgk : g.val < (gapRightIndex q).val := by simp; omega
      rw [ite_eq_left houtside, gapCoefficient_of_lt g (gapRightIndex q) hgk]
      simp only [gapRightIndex_val]
      have hgq : g.val ≤ q.val := by omega
      have hexp : q.val + 1 - g.val - 1 = q.val - g.val := by omega
      rw [hexp]
      rw [negOnePow_add_eq_sub hgq]
      nlinarith [sq_negOnePow (q.val - g.val)]
    · have hgq : g < q := Fin.lt_def.mpr (by omega)
      have hqh : q < h := Fin.lt_def.mpr (by omega)
      have hmem := gapDifferenceRootPoint_mem_openGap_of_between
        nodes g h hgh q hgq hqh
      have hsign := gapSumCombination_sign_middleGap
        nodes g h q hgh hgq.le hqh hmem
      have hparity : (-1 : ℝ) ^ (g.val + q.val) =
          (-1 : ℝ) ^ (q.val - g.val) :=
        negOnePow_add_eq_sub hgq.le
      rwa [hparity]

private lemma card_filter_gt_fin {m : ℕ} (g : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter (fun q => g < q)).card =
      m - 1 - g.val := by
  have heq : (Finset.univ : Finset (Fin m)).filter (fun q => g < q) =
      Finset.Ioi g := by
    ext q
    simp
  rw [heq]
  simp

private lemma negOnePow_two_complements_eq_add {m : ℕ}
    (g q : Fin m) :
    (-1 : ℝ) ^ (m - 1 - g.val) * (-1 : ℝ) ^ (m - 1 - q.val) =
      (-1 : ℝ) ^ (g.val + q.val) := by
  have heq : (m - 1 - g.val) + (m - 1 - q.val) +
      (g.val + q.val) = 2 * (m - 1) := by omega
  have hproduct :
      ((-1 : ℝ) ^ (m - 1 - g.val) *
        (-1 : ℝ) ^ (m - 1 - q.val)) *
          (-1 : ℝ) ^ (g.val + q.val) = 1 := by
    rw [← pow_add, ← pow_add, heq, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (m - 1 - g.val) * (-1 : ℝ) ^ (m - 1 - q.val) =
        ((-1 : ℝ) ^ (m - 1 - g.val) *
          (-1 : ℝ) ^ (m - 1 - q.val)) * 1 := by ring
    _ = ((-1 : ℝ) ^ (m - 1 - g.val) *
          (-1 : ℝ) ^ (m - 1 - q.val)) *
        (((-1 : ℝ) ^ (g.val + q.val)) ^ 2) := by
          rw [sq_negOnePow]
    _ = ((((-1 : ℝ) ^ (m - 1 - g.val) *
          (-1 : ℝ) ^ (m - 1 - q.val)) *
        (-1 : ℝ) ^ (g.val + q.val)) *
          (-1 : ℝ) ^ (g.val + q.val)) := by ring
    _ = (-1 : ℝ) ^ (g.val + q.val) := by rw [hproduct]; ring

/-- Sign of the scalar multiplying the exhaustive difference-root product,
anchored by the source value `D(x_{g+1}) = 2`. -/
private lemma gapDifferenceScale_checkerboard {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (hgh : g < h)
    (data : GapDifferenceFactorData nodes g h hgh) :
    0 < (-1 : ℝ) ^ (n - 2 - g.val) * data.scale := by
  classical
  let root : Fin (n - 1) → ℝ := gapDifferenceRootPoint nodes g h hgh
  let M : ℝ[X] := finiteRootProduct root
  let y : ℝ := nodes.point (gapRightIndex g)
  have hfactor : gapDifferenceCombination nodes g h = M * C data.scale := by
    simpa only [M, root, finiteRootProduct, gapDifferenceRootProduct] using
      data.factor
  have hMySign : 0 < (-1 : ℝ) ^ (n - 2 - g.val) * M.eval y := by
    have hsign := negOnePowFilter_mul_prod_pos
      (Finset.univ : Finset (Fin (n - 1))) (fun q => g < q)
      (fun q => y - root q)
      (fun q _hq hgq => by
        have hleft : y ≤ nodes.point (gapLeftIndex q) := by
          apply nodes.strictMono.monotone
          apply Fin.le_iff_val_le_val.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega
        have hroot : nodes.point (gapLeftIndex q) < root q := by
          simpa only [root] using left_lt_gapDifferenceRootPoint_of_lt
            nodes g h hgh q hgq
        exact sub_neg.mpr (hleft.trans_lt hroot))
      (fun q _hq hngq => by
        have hqg : q.val ≤ g.val := by omega
        have hroot : root q = nodes.point (gapLeftIndex q) := by
          simpa only [root] using gapDifferenceRootPoint_eq_left_of_le
            nodes g h hgh q hqg
        change 0 < y - root q
        rw [hroot]
        exact sub_pos.mpr (nodes.strictMono (by
          apply Fin.lt_def.mpr
          simp only [gapRightIndex_val, gapLeftIndex_val]
          omega)))
    rw [card_filter_gt_fin g] at hsign
    simpa only [M, finiteRootProduct, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, root, y]
      using! hsign
  have hDy : (gapDifferenceCombination nodes g h).eval y = 2 := by
    rw [gapDifferenceCombination_eval_node nodes g h hgh]
    have hinside : ¬((gapRightIndex g).val ≤ g.val ∨
        h.val < (gapRightIndex g).val) := by
      simp only [gapRightIndex_val]
      omega
    rw [ite_eq_right hinside]
    simp
  have hMscale : M.eval y * data.scale = 2 := by
    rw [hfactor, Polynomial.eval_mul, Polynomial.eval_C] at hDy
    exact hDy
  have hsquare := sq_negOnePow (n - 2 - g.val)
  by_contra hnot
  have hle : (-1 : ℝ) ^ (n - 2 - g.val) * data.scale ≤ 0 :=
    le_of_not_gt hnot
  have hproduct := mul_nonpos_of_nonneg_of_nonpos hMySign.le hle
  have heq :
      ((-1 : ℝ) ^ (n - 2 - g.val) * M.eval y) *
          ((-1 : ℝ) ^ (n - 2 - g.val) * data.scale) =
        M.eval y * data.scale := by nlinarith
  rw [heq, hMscale] at hproduct
  norm_num at hproduct

private lemma gapDifference_derivative_eval_root_checkerboard {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1)) (hgh : g < h)
    (data : GapDifferenceFactorData nodes g h hgh) :
    0 < (-1 : ℝ) ^ (g.val + q.val) *
      (gapDifferenceCombination nodes g h).derivative.eval
        (gapDifferenceRootPoint nodes g h hgh q) := by
  let root : Fin (n - 1) → ℝ := gapDifferenceRootPoint nodes g h hgh
  let M : ℝ[X] := finiteRootProduct root
  let e : ℝ := (finiteRootComplement root q).eval (root q)
  have hfactor : gapDifferenceCombination nodes g h = M * C data.scale := by
    simpa only [M, root, finiteRootProduct, gapDifferenceRootProduct] using
      data.factor
  have hderivative :
      (gapDifferenceCombination nodes g h).derivative.eval (root q) =
        e * data.scale := by
    rw [hfactor]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
      mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C]
    rw [finiteRootProduct_derivative_eval_root]
  have hscale := gapDifferenceScale_checkerboard nodes g h hgh data
  have hcomplement :
      0 < (-1 : ℝ) ^ (n - 2 - q.val) * e := by
    simpa only [e, root] using! finiteRootComplement_checkerboard_sign
      (gapDifferenceRootPoint_strictMono nodes g h hgh) q
  have hparity := negOnePow_two_complements_eq_add
    (m := n - 1) g q
  rw [show n - 1 - 1 = n - 2 by omega] at hparity
  rw [hderivative, ← hparity]
  nlinarith [mul_pos hscale hcomplement]

private lemma gapDifference_sum_residue_pos {n : ℕ}
    (nodes : OrderedNodes n) (g h q : Fin (n - 1)) (hgh : g < h)
    (data : GapDifferenceFactorData nodes g h hgh) :
    0 < (gapSumCombination nodes g h).eval
        (gapDifferenceRootPoint nodes g h hgh q) *
      (gapDifferenceCombination nodes g h).derivative.eval
        (gapDifferenceRootPoint nodes g h hgh q) := by
  have hsum := gapSumCombination_eval_differenceRoot_checkerboard
    nodes g h q hgh
  have hderiv := gapDifference_derivative_eval_root_checkerboard
    nodes g h q hgh data
  have hsquare := sq_negOnePow (g.val + q.val)
  nlinarith [mul_pos hsum hderiv]

/-- The strict Wronskian form of the finite Markov theorem for the two
source combinations.  In particular it covers both possible degree cases
for `S`: the interpolation remainder removes a possible same-degree
exterior root automatically. -/
theorem gapCombination_wronskian_neg {n : ℕ} (nodes : OrderedNodes n)
    (g h : Fin (n - 1)) (hgh : g < h) (x : ℝ) :
    (gapDifferenceCombination nodes g h).eval x *
        (gapSumCombination nodes g h).derivative.eval x -
      (gapDifferenceCombination nodes g h).derivative.eval x *
        (gapSumCombination nodes g h).eval x < 0 := by
  let data := Classical.choice
    (exists_markovGapDifferenceFactorData nodes g h hgh)
  let root : Fin (n - 1) → ℝ := gapDifferenceRootPoint nodes g h hgh
  let M : ℝ[X] := finiteRootProduct root
  have hm : 0 < n - 1 := by
    have := g.isLt
    omega
  have hfactor : gapDifferenceCombination nodes g h = M * C data.scale := by
    simpa only [M, root, finiteRootProduct, gapDifferenceRootProduct] using
      data.factor
  have hmarkov := finite_markov_wronskian_neg hm root
    (gapDifferenceRootPoint_strictMono nodes g h hgh).injective
    data.scale data.scale_ne_zero (gapSumCombination nodes g h)
    (natDegree_gapSumCombination_le_sub_one nodes g h hgh)
    (fun q => by
      have hr := gapDifference_sum_residue_pos nodes g h q hgh data
      rw [hfactor] at hr
      simpa only [root] using hr) x
  rw [← hfactor] at hmarkov
  exact hmarkov

private lemma gapCombination_wronskian_eq_gapPolynomials {n : ℕ}
    (nodes : OrderedNodes n) (g h : Fin (n - 1)) (x : ℝ) :
    (gapDifferenceCombination nodes g h).eval x *
        (gapSumCombination nodes g h).derivative.eval x -
      (gapDifferenceCombination nodes g h).derivative.eval x *
        (gapSumCombination nodes g h).eval x =
      2 * gapPairParity g h *
        ((gapPolynomial nodes g).eval x *
            (gapPolynomial nodes h).derivative.eval x -
          (gapPolynomial nodes g).derivative.eval x *
            (gapPolynomial nodes h).eval x) := by
  simp only [gapDifferenceCombination, gapSumCombination,
    Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-- Source Lemma 2 in the exact oriented form required by the quotient sign
table.  The proof specializes the checked negative Wronskian at the two
ordered own-gap critical points. -/
theorem crossDerivativeCriticalSignTable {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) :
    CrossDerivativeCriticalSignTable nodes := by
  constructor
  · intro i j hij
    let x : ℝ := gapArgmax nodes j
    have hw := gapCombination_wronskian_neg nodes i j hij x
    rw [gapCombination_wronskian_eq_gapPolynomials] at hw
    have hjderiv := gapPolynomial_derivative_eval_gapArgmax nodes hn j
    have hjpos : 0 < (gapPolynomial nodes j).eval x := by
      exact zero_lt_one.trans (one_lt_eval_gapPolynomial_of_mem_openGap
        nodes hn j (gapArgmax_mem_openGap nodes hn j))
    have hprod : 0 < (gapPairParity i j *
        (gapPolynomial nodes i).derivative.eval x) *
          (gapPolynomial nodes j).eval x := by
      rw [show (gapPolynomial nodes j).derivative.eval x = 0 from hjderiv]
        at hw
      nlinarith
    have htarget : 0 < gapPairParity i j *
        (gapPolynomial nodes i).derivative.eval x := by
      rcases mul_pos_iff.mp hprod with hgood | hbad
      · exact hgood.1
      · exact (not_lt_of_ge hjpos.le hbad.2).elim
    have hparity : (-1 : ℝ) ^ (i.val + j.val) = gapPairParity i j := by
      rw [gapPairParity]
      exact negOnePow_add_eq_sub hij.le
    rwa [hparity]
  · intro i j hji
    let x : ℝ := gapArgmax nodes j
    have hw := gapCombination_wronskian_neg nodes j i hji x
    rw [gapCombination_wronskian_eq_gapPolynomials] at hw
    have hjderiv := gapPolynomial_derivative_eval_gapArgmax nodes hn j
    have hjpos : 0 < (gapPolynomial nodes j).eval x := by
      exact zero_lt_one.trans (one_lt_eval_gapPolynomial_of_mem_openGap
        nodes hn j (gapArgmax_mem_openGap nodes hn j))
    have hprod : (gapPairParity j i *
        (gapPolynomial nodes i).derivative.eval x) *
          (gapPolynomial nodes j).eval x < 0 := by
      rw [show (gapPolynomial nodes j).derivative.eval x = 0 from hjderiv]
        at hw
      nlinarith
    have htarget : gapPairParity j i *
        (gapPolynomial nodes i).derivative.eval x < 0 := by
      rcases mul_neg_iff.mp hprod with hgood | hbad
      · exact (not_lt_of_ge hjpos.le hgood.2).elim
      · exact hbad.1
    have hparity : (-1 : ℝ) ^ (i.val + j.val) = gapPairParity j i := by
      rw [gapPairParity, Nat.add_comm]
      exact negOnePow_add_eq_sub hji.le
    rwa [hparity]

/-- Complete general quotient sign table, including the diagonal supplied
by strict own-gap concavity. -/
theorem derivativeQuotientSignTable {n : ℕ}
    (nodes : OrderedNodes n) (hn : 4 ≤ n) :
    DerivativeQuotientSignTable nodes :=
  derivativeQuotientSignTable_of_crossDerivativeCriticalSignTable nodes hn
    (crossDerivativeCriticalSignTable nodes (by omega))

/-- In the three-node case the removed-critical-factor quotient is constant. -/
lemma natDegree_gapDerivativeQuotient_eq_zero_of_three_nodes
    (nodes : OrderedNodes 3) (i : Fin 2) :
    (gapDerivativeQuotient nodes i).natDegree = 0 := by
  rw [gapDerivativeQuotient,
    Polynomial.natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have hdegree := natDegree_gapPolynomial_derivative_le_one_of_three_nodes nodes i
  omega

/-- The three-node quotient has the same value at every point. -/
lemma gapDerivativeQuotient_eval_eq_of_three_nodes
    (nodes : OrderedNodes 3) (i : Fin 2) (x y : ℝ) :
    (gapDerivativeQuotient nodes i).eval x =
      (gapDerivativeQuotient nodes i).eval y := by
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp
    (natDegree_gapDerivativeQuotient_eq_zero_of_three_nodes nodes i)
  rw [← hc]
  simp

/-- For three nodes the constant critical quotient is strictly negative.
This is the complete low-dimensional (`d=1`) sign table. -/
lemma gapDerivativeQuotient_eval_neg_of_three_nodes
    (nodes : OrderedNodes 3) (i : Fin 2) (x : ℝ) :
    (gapDerivativeQuotient nodes i).eval x < 0 := by
  let p : ℝ[X] := gapPolynomial nodes i
  let a : ℝ := nodes.point (gapLeftIndex i)
  let τ : ℝ := gapArgmax nodes i
  have haτ : a < τ := (gapArgmax_mem_openGap nodes (by norm_num) i).1
  have hpa : p.eval a = 1 := by
    simpa only [p, a] using gapPolynomial_eval_left nodes i
  have hpτ : 1 < p.eval τ := by
    exact one_lt_eval_gapPolynomial_of_mem_openGap nodes (by norm_num) i
      (gapArgmax_mem_openGap nodes (by norm_num) i)
  obtain ⟨z, hz, hderiv⟩ := exists_deriv_eq_slope p.eval haτ
    p.continuous.continuousOn p.differentiable.differentiableOn
  have hslope : 0 < (p.eval τ - p.eval a) / (τ - a) :=
    div_pos (by rw [hpa]; linarith) (sub_pos.mpr haτ)
  have hdpz : 0 < p.derivative.eval z := by
    have hpderiv : deriv p.eval z = p.derivative.eval z := by
      simp only [Polynomial.deriv]
    rw [← hpderiv, hderiv]
    exact hslope
  have hfactor := congrArg (Polynomial.eval z)
    (X_sub_C_gapArgmax_mul_gapDerivativeQuotient nodes (by norm_num) i)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfactor
  have hzτ : z - τ < 0 := sub_neg.mpr hz.2
  have hqz : (gapDerivativeQuotient nodes i).eval z < 0 := by
    have hmul : 0 < (z - τ) * (gapDerivativeQuotient nodes i).eval z := by
      rwa [hfactor]
    rcases mul_pos_iff.mp hmul with hbad | hgood
    · exact (not_lt_of_ge hbad.1.le hzτ).elim
    · exact hgood.2
  rw [gapDerivativeQuotient_eval_eq_of_three_nodes nodes i x z]
  exact hqz

/-- Complete quotient sign table in the three-node (`d=1`) case. -/
theorem derivativeQuotientSignTable_three_nodes (nodes : OrderedNodes 3) :
    DerivativeQuotientSignTable nodes := by
  constructor
  · intro i
    exact gapDerivativeQuotient_eval_neg_of_three_nodes nodes i _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals
      exact gapDerivativeQuotient_eval_neg_of_three_nodes nodes _ _

/-- Uniform nondegenerate sign-table API.  The proof keeps the constant
`n = 3` quotient separate from the strict-concavity `n ≥ 4` branch. -/
theorem derivativeQuotientSignTable_of_three_le {n : ℕ}
    (nodes : OrderedNodes n) (hn : 3 ≤ n) :
    DerivativeQuotientSignTable nodes := by
  by_cases heq : n = 3
  · subst n
    exact derivativeQuotientSignTable_three_nodes nodes
  · exact derivativeQuotientSignTable nodes (by omega)

/-! ### The genuine two-node exception -/

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Simplex.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The endpoint-array simplex

This file supplies the global coordinate identification deliberately omitted
from `NodeSpace`.  An endpoint array is reconstructed from its `d` interior
coordinates, and the induced topology makes this reconstruction a
homeomorphism with the open ordered simplex.
-/

namespace DeBoorPinkus

noncomputable section

/-- Every full node index is the left endpoint, the right endpoint, or one
of the interior indices.  The statement remains valid when `d = 0`. -/
lemma endpoint_index_cases {d : ℕ} (k : Fin (d + 2)) :
    k = endpointLeftIndex d ∨ k = endpointRightIndex d ∨
      ∃ i : Fin d, k = interiorNodeIndex i := by
  by_cases hk0 : k.val = 0
  · exact Or.inl (Fin.ext hk0)
  by_cases hkLast : k.val = d + 1
  · exact Or.inr (Or.inl (Fin.ext hkLast))
  right
  right
  let i : Fin d := ⟨k.val - 1, by omega⟩
  exact ⟨i, Fin.ext (by simp [i]; omega)⟩

/-- Full node coordinate obtained by adjoining fixed endpoints to an
interior vector. -/
def endpointPoint {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (k : Fin (d + 2)) : ℝ :=
  if hkLeft : k = endpointLeftIndex d then A
  else if hkRight : k = endpointRightIndex d then B
  else u ⟨k.val - 1, by
    have hkPos : 0 < k.val := by
      by_contra hk
      have hk0 : k.val = 0 := Nat.eq_zero_of_not_pos hk
      exact hkLeft (Fin.ext hk0)
    have hkLt : k.val < d + 1 := by
      have := k.isLt
      have hkNe : k.val ≠ d + 1 := by
        intro hk
        exact hkRight (Fin.ext hk)
      omega
    omega⟩

@[simp]
lemma endpointPoint_left {d : ℕ} (A B : ℝ) (u : Fin d → ℝ) :
    endpointPoint A B u (endpointLeftIndex d) = A := by
  simp [endpointPoint]

@[simp]
lemma endpointPoint_right {d : ℕ} (A B : ℝ) (u : Fin d → ℝ) :
    endpointPoint A B u (endpointRightIndex d) = B := by
  have hne : endpointRightIndex d ≠ endpointLeftIndex d := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [endpointPoint, hne]

@[simp]
lemma endpointPoint_interior {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (i : Fin d) :
    endpointPoint A B u (interiorNodeIndex i) = u i := by
  have hleft : interiorNodeIndex i ≠ endpointLeftIndex d :=
    (endpointLeftIndex_lt_interior i).ne'
  have hright : interiorNodeIndex i ≠ endpointRightIndex d :=
    (interior_lt_endpointRightIndex i).ne
  simp only [endpointPoint, dite_eq_right hleft, dite_eq_right hright]
  congr 1

/-- Strict ordering of the adjoined full coordinate vector. -/
lemma endpointPoint_strictMono {d : ℕ} {A B : ℝ} {u : Fin d → ℝ}
    (hAB : A < B) (hu : u ∈ endpointNodeSpace d A B) :
    StrictMono (endpointPoint A B u) := by
  intro i j hij
  rcases endpoint_index_cases i with hi | hi | ⟨r, hi⟩
  · subst i
    rcases endpoint_index_cases j with hj | hj | ⟨s, hj⟩
    · subst j
      exact (lt_irrefl _ hij).elim
    · subst j
      simpa using hAB
    · subst j
      simpa using hu.1 s
  · subst i
    have : ¬endpointRightIndex d < j := by
      simp only [Fin.lt_def, endpointRightIndex_val]
      omega
    exact (this hij).elim
  · subst i
    rcases endpoint_index_cases j with hj | hj | ⟨s, hj⟩
    · subst j
      have : ¬interiorNodeIndex r < endpointLeftIndex d := by simp [Fin.lt_def]
      exact (this hij).elim
    · subst j
      simpa using hu.2.2 r
    · subst j
      have hrs : r < s := by
        change r.val + 1 < s.val + 1 at hij
        exact Fin.lt_def.mpr (Nat.add_lt_add_iff_right.mp hij)
      simpa using hu.2.1 hrs

/-- Every coordinate of the adjoined full vector remains in `[-1,1]`. -/
lemma endpointPoint_mem_Icc {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) {u : Fin d → ℝ}
    (hu : u ∈ endpointNodeSpace d A B) (k : Fin (d + 2)) :
    endpointPoint A B u k ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases endpoint_index_cases k with hk | hk | ⟨i, hk⟩
  · subst k
    rw [endpointPoint_left]
    exact ⟨hAB.1, le_trans hAB.2.1.le hAB.2.2⟩
  · subst k
    rw [endpointPoint_right]
    exact ⟨hAB.1.trans hAB.2.1.le, hAB.2.2⟩
  · subst k
    rw [endpointPoint_interior]
    exact ⟨hAB.1.trans (hu.1 i).le, (hu.2.2 i).le.trans hAB.2.2⟩

/-- Reconstruct an endpoint array from a point of the open coordinate
simplex. -/
def endpointArrayOfInterior {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B}) :
    EndpointArray d A B where
  point := endpointPoint A B u.1
  injective := (endpointPoint_strictMono hAB.2.1 u.2).injective
  mem_Icc := endpointPoint_mem_Icc hAB u.2
  strictMono := endpointPoint_strictMono hAB.2.1 u.2
  left_endpoint := endpointPoint_left A B u.1
  right_endpoint := endpointPoint_right A B u.1

@[simp]
lemma endpointArrayOfInterior_point {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (k : Fin (d + 2)) :
    (endpointArrayOfInterior hAB u).point k = endpointPoint A B u.1 k :=
  rfl

@[simp]
lemma interior_endpointArrayOfInterior {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B}) :
    (endpointArrayOfInterior hAB u).interior = u.1 := by
  funext i
  exact endpointPoint_interior A B u.1 i

/-- Endpoint arrays are extensional in their full point function. -/
lemma EndpointArray.ext {d : ℕ} {A B : ℝ} {x y : EndpointArray d A B}
    (h : ∀ k, x.point k = y.point k) : x = y := by
  cases x with
  | mk x hxLeft hxRight => cases x with
    | mk x hxMono =>
      cases y with
      | mk y hyLeft hyRight => cases y with
        | mk y hyMono =>
            simp only [EndpointArray.mk.injEq, OrderedNodes.mk.injEq,
              NodeFamily.ext_iff]
            exact funext h

/-- Interior coordinates determine the endpoint array. -/
lemma EndpointArray.ext_interior {d : ℕ} {A B : ℝ}
    {x y : EndpointArray d A B} (h : x.interior = y.interior) : x = y := by
  apply EndpointArray.ext
  intro k
  rcases endpoint_index_cases k with hk | hk | ⟨i, hk⟩
  · subst k
    rw [x.left_endpoint, y.left_endpoint]
  · subst k
    rw [x.right_endpoint, y.right_endpoint]
  · subst k
    exact congrFun h i

@[simp]
lemma endpointArrayOfInterior_interior {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) (nodes : EndpointArray d A B) :
    endpointArrayOfInterior hAB
      ⟨nodes.interior, nodes.interior_mem_endpointNodeSpace⟩ = nodes := by
  apply EndpointArray.ext_interior
  exact interior_endpointArrayOfInterior hAB _

/-- Exact equivalence between endpoint arrays and their interior-coordinate
open simplex. -/
def endpointArrayEquiv {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    EndpointArray d A B ≃
      {u : Fin d → ℝ // u ∈ endpointNodeSpace d A B} where
  toFun nodes := ⟨nodes.interior, nodes.interior_mem_endpointNodeSpace⟩
  invFun := endpointArrayOfInterior hAB
  left_inv := endpointArrayOfInterior_interior hAB
  right_inv u := Subtype.ext (interior_endpointArrayOfInterior hAB u)

/-- The induced topology on endpoint arrays makes the coordinate equivalence
a genuine homeomorphism. -/
def endpointArrayHomeomorph {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    EndpointArray d A B ≃ₜ
      {u : Fin d → ℝ // u ∈ endpointNodeSpace d A B} where
  toEquiv := endpointArrayEquiv hAB
  continuous_toFun := by
    exact Continuous.subtype_mk continuous_induced_dom _
  continuous_invFun := by
    rw [continuous_induced_rng]
    change Continuous (fun u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} ↦
      (endpointArrayOfInterior hAB u).interior)
    convert (continuous_subtype_val : Continuous
      (fun u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} ↦ u.1)) using 1
    funext u
    exact interior_endpointArrayOfInterior hAB u

/-! ## Positive spacings and log-ratio coordinates -/

/-- Positive `(d+1)`-tuples with prescribed total length. -/
def positiveSpacingSimplex (d : ℕ) (L : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {s | (∀ g, 0 < s g) ∧ ∑ g, s g = L}

/-- Softmax denominator with the last spacing used as reference. -/
def logRatioDenominator {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  1 + ∑ i, Real.exp (z i)

lemma logRatioDenominator_pos {d : ℕ} (z : Fin d → ℝ) :
    0 < logRatioDenominator z := by
  unfold logRatioDenominator
  positivity

/-- Inverse log-ratio spacings.  The final coordinate is the reference
weight `1`; the first `d` weights are `exp (z i)`. -/
def softmaxSpacing {d : ℕ} (L : ℝ) (z : Fin d → ℝ) :
    Fin (d + 1) → ℝ :=
  fun g ↦ Fin.lastCases
    (L / logRatioDenominator z)
    (fun i ↦ L * Real.exp (z i) / logRatioDenominator z) g

@[simp]
lemma softmaxSpacing_last {d : ℕ} (L : ℝ) (z : Fin d → ℝ) :
    softmaxSpacing L z (Fin.last d) = L / logRatioDenominator z := by
  simp [softmaxSpacing]

@[simp]
lemma softmaxSpacing_castSucc {d : ℕ} (L : ℝ) (z : Fin d → ℝ)
    (i : Fin d) :
    softmaxSpacing L z i.castSucc =
      L * Real.exp (z i) / logRatioDenominator z := by
  simp [softmaxSpacing]

lemma softmaxSpacing_pos {d : ℕ} {L : ℝ} (hL : 0 < L)
    (z : Fin d → ℝ) (g : Fin (d + 1)) :
    0 < softmaxSpacing L z g := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) g
  · rw [softmaxSpacing_last]
    exact div_pos hL (logRatioDenominator_pos z)
  · rw [softmaxSpacing_castSucc]
    exact div_pos (mul_pos hL (Real.exp_pos _)) (logRatioDenominator_pos z)

lemma sum_softmaxSpacing {d : ℕ} (L : ℝ) (z : Fin d → ℝ) :
    ∑ g, softmaxSpacing L z g = L := by
  rw [Fin.sum_univ_castSucc]
  simp only [softmaxSpacing_castSucc, softmaxSpacing_last]
  have hden : logRatioDenominator z ≠ 0 :=
    (logRatioDenominator_pos z).ne'
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  unfold logRatioDenominator at *
  field_simp
  ring

lemma softmaxSpacing_mem_positiveSpacingSimplex {d : ℕ} {L : ℝ}
    (hL : 0 < L) (z : Fin d → ℝ) :
    softmaxSpacing L z ∈ positiveSpacingSimplex d L :=
  ⟨softmaxSpacing_pos hL z, sum_softmaxSpacing L z⟩

/-- Logarithms of the first `d` spacings relative to the final spacing. -/
def spacingLogRatio {d : ℕ} (s : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.log (s i.castSucc / s (Fin.last d))

@[simp]
lemma spacingLogRatio_softmaxSpacing {d : ℕ} {L : ℝ} (hL : 0 < L)
    (z : Fin d → ℝ) :
    spacingLogRatio (softmaxSpacing L z) = z := by
  funext i
  unfold spacingLogRatio
  rw [softmaxSpacing_castSucc, softmaxSpacing_last]
  have hL0 : L ≠ 0 := hL.ne'
  have hden : logRatioDenominator z ≠ 0 :=
    (logRatioDenominator_pos z).ne'
  have hratio :
      (L * Real.exp (z i) / logRatioDenominator z) /
          (L / logRatioDenominator z) = Real.exp (z i) := by
    field_simp
  rw [hratio, Real.log_exp]

lemma exp_spacingLogRatio {d : ℕ} {s : Fin (d + 1) → ℝ}
    (hs : ∀ g, 0 < s g) (i : Fin d) :
    Real.exp (spacingLogRatio s i) = s i.castSucc / s (Fin.last d) := by
  unfold spacingLogRatio
  exact Real.exp_log (div_pos (hs _) (hs _))

lemma logRatioDenominator_spacingLogRatio {d : ℕ}
    {s : Fin (d + 1) → ℝ} (hs : ∀ g, 0 < s g) :
    logRatioDenominator (spacingLogRatio s) =
      (∑ g, s g) / s (Fin.last d) := by
  unfold logRatioDenominator
  simp_rw [exp_spacingLogRatio hs]
  rw [Fin.sum_univ_castSucc]
  have href : s (Fin.last d) ≠ 0 := (hs _).ne'
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  field_simp
  ring

@[simp]
lemma softmaxSpacing_spacingLogRatio {d : ℕ} {L : ℝ} (hL : 0 < L)
    (s : Fin (d + 1) → ℝ) (hs : ∀ g, 0 < s g)
    (hsum : ∑ g, s g = L) :
    softmaxSpacing L (spacingLogRatio s) = s := by
  funext g
  refine Fin.lastCases ?_ (fun i ↦ ?_) g
  · rw [softmaxSpacing_last,
      logRatioDenominator_spacingLogRatio hs, hsum]
    have hL0 : L ≠ 0 := hL.ne'
    have href : s (Fin.last d) ≠ 0 := (hs _).ne'
    field_simp
  · rw [softmaxSpacing_castSucc, exp_spacingLogRatio hs,
      logRatioDenominator_spacingLogRatio hs, hsum]
    have hL0 : L ≠ 0 := hL.ne'
    have href : s (Fin.last d) ≠ 0 := (hs _).ne'
    field_simp

/-- Positive normalized spacings are exactly log-ratio coordinates in
`Fin d → ℝ`. -/
def positiveSpacingLogRatioEquiv {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (Fin d → ℝ) ≃
      {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d L} where
  toFun z := ⟨softmaxSpacing L z, softmaxSpacing_mem_positiveSpacingSimplex hL z⟩
  invFun s := spacingLogRatio s.1
  left_inv := spacingLogRatio_softmaxSpacing hL
  right_inv s := Subtype.ext
    (softmaxSpacing_spacingLogRatio hL s.1 s.2.1 s.2.2)

lemma continuous_logRatioDenominator {d : ℕ} :
    Continuous (logRatioDenominator : (Fin d → ℝ) → ℝ) := by
  unfold logRatioDenominator
  exact continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).rexp)

lemma continuous_softmaxSpacing {d : ℕ} (L : ℝ) :
    Continuous (softmaxSpacing L : (Fin d → ℝ) → Fin (d + 1) → ℝ) := by
  apply continuous_pi
  intro g
  refine Fin.lastCases ?_ (fun i ↦ ?_) g
  · simpa only [softmaxSpacing_last] using!
      continuous_const.div continuous_logRatioDenominator
        (fun z ↦ (logRatioDenominator_pos z).ne')
  · simpa only [softmaxSpacing_castSucc] using!
      (continuous_const.mul (continuous_apply i).rexp).div
        continuous_logRatioDenominator
        (fun z ↦ (logRatioDenominator_pos z).ne')

lemma continuous_spacingLogRatio_positive {d : ℕ} {L : ℝ} :
    Continuous (fun s :
      {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d L} ↦
        spacingLogRatio s.1) := by
  apply continuous_pi
  intro i
  let X := {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d L}
  have hnum : Continuous (fun s : X ↦ s.1 i.castSucc) :=
    (continuous_apply i.castSucc).comp continuous_subtype_val
  have href : Continuous (fun s : X ↦ s.1 (Fin.last d)) :=
    (continuous_apply (Fin.last d)).comp continuous_subtype_val
  have hdiv : Continuous (fun s : X ↦ s.1 i.castSucc / s.1 (Fin.last d)) :=
    hnum.div href (fun s ↦ (s.2.1 _).ne')
  exact hdiv.log (fun s ↦ div_ne_zero (s.2.1 _).ne' (s.2.1 _).ne')

/-- Homeomorphism from Euclidean log-ratio coordinates to the positive
normalized spacing simplex. -/
def positiveSpacingLogRatioHomeomorph {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (Fin d → ℝ) ≃ₜ
      {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d L} where
  toEquiv := positiveSpacingLogRatioEquiv hL
  continuous_toFun := Continuous.subtype_mk (continuous_softmaxSpacing L) _
  continuous_invFun := continuous_spacingLogRatio_positive

/-! ## Endpoint arrays as normalized positive spacings -/

/-- Consecutive positive spacings of an endpoint array. -/
def endpointSpacing {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    Fin (d + 1) → ℝ :=
  fun g ↦ nodes.point (gapRightIndex g) - nodes.point (gapLeftIndex g)

lemma endpointSpacing_pos {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) :
    0 < endpointSpacing nodes g := by
  exact sub_pos.mpr (nodes.point_lt
    (gapLeftIndex_lt_rightIndex (n := d + 2) g))

lemma sum_endpointSpacing {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    ∑ g, endpointSpacing nodes g = B - A := by
  let f : ℕ → ℝ := fun i ↦
    nodes.point ⟨min i (d + 1), by omega⟩
  rw [Finset.sum_fin_eq_sum_range]
  have htel := Finset.sum_range_sub f (d + 1)
  rw [show f (d + 1) = nodes.point (endpointRightIndex d) by
      apply congrArg nodes.point
      apply Fin.ext
      simp [endpointRightIndex],
    show f 0 = nodes.point (endpointLeftIndex d) by
      apply congrArg nodes.point
      apply Fin.ext
      simp [endpointLeftIndex]] at htel
  calc
    (∑ i ∈ Finset.range (d + 1),
        if h : i < d + 1 then endpointSpacing nodes ⟨i, h⟩ else 0) =
        ∑ i ∈ Finset.range (d + 1), (f (i + 1) - f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < d + 1 := Finset.mem_range.mp hi
      rw [dite_eq_left hi']
      unfold endpointSpacing
      simp only [gapRightIndex, gapLeftIndex, f]
      congr 2
      · apply Fin.ext
        exact (Nat.min_eq_left (by omega)).symm
      · apply Fin.ext
        exact (Nat.min_eq_left hi'.le).symm
    _ = nodes.point (endpointRightIndex d) -
        nodes.point (endpointLeftIndex d) := htel
    _ = B - A := by rw [nodes.right_endpoint, nodes.left_endpoint]

lemma endpointSpacing_mem_positiveSpacingSimplex {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    endpointSpacing nodes ∈ positiveSpacingSimplex d (B - A) :=
  ⟨endpointSpacing_pos nodes, sum_endpointSpacing nodes⟩

/-- Cumulative full-node coordinate associated to a spacing vector. -/
def spacingPoint {d : ℕ} (A : ℝ) (s : Fin (d + 1) → ℝ)
    (k : Fin (d + 2)) : ℝ :=
  A + ∑ i ∈ Finset.range k.val,
    if hi : i < d + 1 then s ⟨i, hi⟩ else 0

@[simp]
lemma spacingPoint_left {d : ℕ} (A : ℝ) (s : Fin (d + 1) → ℝ) :
    spacingPoint A s (endpointLeftIndex d) = A := by
  simp [spacingPoint, endpointLeftIndex]

lemma spacingPoint_strictMono {d : ℕ} (A : ℝ) {s : Fin (d + 1) → ℝ}
    (hs : ∀ g, 0 < s g) :
    StrictMono (spacingPoint A s) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  change A + ∑ r ∈ Finset.range i.val,
      (if hr : r < d + 1 then s ⟨r, hr⟩ else 0) <
    A + ∑ r ∈ Finset.range (i.val + 1),
      (if hr : r < d + 1 then s ⟨r, hr⟩ else 0)
  rw [Finset.sum_range_succ, dite_eq_left i.isLt]
  calc
    A + ∑ r ∈ Finset.range i.val,
        (if hr : r < d + 1 then s ⟨r, hr⟩ else 0) <
        (A + ∑ r ∈ Finset.range i.val,
          (if hr : r < d + 1 then s ⟨r, hr⟩ else 0)) + s i :=
      lt_add_of_pos_right _ (hs i)
    _ = A + ((∑ r ∈ Finset.range i.val,
          if hr : r < d + 1 then s ⟨r, hr⟩ else 0) + s i) := by ring

@[simp]
lemma spacingPoint_right {d : ℕ} {A B : ℝ}
    {s : Fin (d + 1) → ℝ} (hsum : ∑ g, s g = B - A) :
    spacingPoint A s (endpointRightIndex d) = B := by
  unfold spacingPoint
  simp only [endpointRightIndex_val]
  rw [← Finset.sum_fin_eq_sum_range, hsum]
  ring

/-- Construct an endpoint array from positive spacings with total `B-A`. -/
def endpointArrayOfSpacings {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (s : {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)}) :
    EndpointArray d A B where
  point := spacingPoint A s.1
  injective := (spacingPoint_strictMono A s.2.1).injective
  mem_Icc k := by
    have hmono := (spacingPoint_strictMono A s.2.1).monotone
    constructor
    · calc
        (-1 : ℝ) ≤ A := hAB.1
        _ = spacingPoint A s.1 (endpointLeftIndex d) :=
          (spacingPoint_left A s.1).symm
        _ ≤ spacingPoint A s.1 k :=
          hmono (by simp [Fin.le_iff_val_le_val])
    · calc
        spacingPoint A s.1 k ≤ spacingPoint A s.1 (endpointRightIndex d) :=
          hmono (by
            apply Fin.le_iff_val_le_val.mpr
            simp only [endpointRightIndex_val]
            omega)
        _ = B := spacingPoint_right s.2.2
        _ ≤ 1 := hAB.2.2
  strictMono := spacingPoint_strictMono A s.2.1
  left_endpoint := spacingPoint_left A s.1
  right_endpoint := spacingPoint_right s.2.2

@[simp]
lemma endpointSpacing_endpointArrayOfSpacings {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (s : {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)}) :
    endpointSpacing (endpointArrayOfSpacings hAB s) = s.1 := by
  funext g
  unfold endpointSpacing endpointArrayOfSpacings spacingPoint
  simp only [gapRightIndex_val, gapLeftIndex_val]
  rw [Finset.sum_range_succ, dite_eq_left g.isLt]
  ring

lemma spacingPoint_endpointSpacing {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (k : Fin (d + 2)) :
    spacingPoint A (endpointSpacing nodes) k = nodes.point k := by
  let f : ℕ → ℝ := fun i ↦
    nodes.point ⟨min i (d + 1), by omega⟩
  have hk : k.val ≤ d + 1 := by omega
  have htel := Finset.sum_range_sub f k.val
  rw [show f k.val = nodes.point k by
      apply congrArg nodes.point
      apply Fin.ext
      simp [Nat.min_eq_left hk],
    show f 0 = nodes.point (endpointLeftIndex d) by
      apply congrArg nodes.point
      apply Fin.ext
      simp [endpointLeftIndex]] at htel
  unfold spacingPoint
  calc
    A + ∑ i ∈ Finset.range k.val,
          (if hi : i < d + 1 then endpointSpacing nodes ⟨i, hi⟩ else 0) =
      nodes.point (endpointLeftIndex d) +
        ∑ i ∈ Finset.range k.val,
          (if hi : i < d + 1 then endpointSpacing nodes ⟨i, hi⟩ else 0) := by
      exact congrArg (fun x ↦ x + ∑ i ∈ Finset.range k.val,
        if hi : i < d + 1 then endpointSpacing nodes ⟨i, hi⟩ else 0)
          nodes.left_endpoint.symm
    _ = nodes.point (endpointLeftIndex d) +
        ∑ i ∈ Finset.range k.val, (f (i + 1) - f i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hiMem
      have hiK : i < k.val := Finset.mem_range.mp hiMem
      have hi : i < d + 1 := lt_of_lt_of_le hiK hk
      rw [dite_eq_left hi]
      unfold endpointSpacing
      simp only [gapRightIndex, gapLeftIndex, f]
      congr 2
      · apply Fin.ext
        exact (Nat.min_eq_left (by omega)).symm
      · apply Fin.ext
        exact (Nat.min_eq_left hi.le).symm
    _ = nodes.point k := by rw [htel]; ring

@[simp]
lemma endpointArrayOfSpacings_endpointSpacing {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) (nodes : EndpointArray d A B) :
    endpointArrayOfSpacings hAB
      ⟨endpointSpacing nodes, endpointSpacing_mem_positiveSpacingSimplex nodes⟩ = nodes := by
  apply EndpointArray.ext
  exact spacingPoint_endpointSpacing nodes

/-- Exact equivalence between endpoint arrays and positive normalized
spacings. -/
def endpointArraySpacingEquiv {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    EndpointArray d A B ≃
      {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d (B - A)} where
  toFun nodes := ⟨endpointSpacing nodes,
    endpointSpacing_mem_positiveSpacingSimplex nodes⟩
  invFun := endpointArrayOfSpacings hAB
  left_inv := endpointArrayOfSpacings_endpointSpacing hAB
  right_inv s := Subtype.ext (endpointSpacing_endpointArrayOfSpacings hAB s)

lemma continuous_endpointArray_point {d : ℕ} {A B : ℝ}
    (k : Fin (d + 2)) :
    Continuous (fun nodes : EndpointArray d A B ↦ nodes.point k) := by
  rcases endpoint_index_cases k with hk | hk | ⟨i, hk⟩
  · subst k
    convert (continuous_const : Continuous (fun _ : EndpointArray d A B ↦ A)) using 1
    funext nodes
    exact nodes.left_endpoint
  · subst k
    convert (continuous_const : Continuous (fun _ : EndpointArray d A B ↦ B)) using 1
    funext nodes
    exact nodes.right_endpoint
  · subst k
    exact (continuous_apply i).comp
      (continuous_induced_dom : Continuous
        (fun nodes : EndpointArray d A B ↦ nodes.interior))

lemma continuous_endpointSpacing {d : ℕ} {A B : ℝ} :
    Continuous (endpointSpacing : EndpointArray d A B → Fin (d + 1) → ℝ) := by
  apply continuous_pi
  intro g
  exact (continuous_endpointArray_point (gapRightIndex g)).sub
    (continuous_endpointArray_point (gapLeftIndex g))

lemma continuous_endpointArrayOfSpacings {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    Continuous (endpointArrayOfSpacings (d := d) hAB) := by
  rw [continuous_induced_rng]
  change Continuous (fun s :
    {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)} ↦
      (endpointArrayOfSpacings hAB s).interior)
  apply continuous_pi
  intro i
  change Continuous (fun s :
    {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)} ↦
      spacingPoint A s.1 (interiorNodeIndex i))
  unfold spacingPoint
  apply continuous_const.add
  apply continuous_finsetSum
  intro r hr
  split_ifs with h
  · let k : Fin (d + 1) := ⟨r, h⟩
    have hc : Continuous (fun s :
        {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)} ↦
          s.1 k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact hc
  · exact continuous_const

/-- Endpoint arrays are homeomorphic to positive normalized spacings. -/
def endpointArraySpacingHomeomorph {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    EndpointArray d A B ≃ₜ
      {s : Fin (d + 1) → ℝ // s ∈ positiveSpacingSimplex d (B - A)} where
  toEquiv := endpointArraySpacingEquiv hAB
  continuous_toFun := Continuous.subtype_mk continuous_endpointSpacing _
  continuous_invFun := continuous_endpointArrayOfSpacings hAB

/-- Source-required global Euclidean homeomorphism, obtained by positive
spacings followed by log ratios against the final spacing. -/
def endpointArrayLogRatioHomeomorph {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    EndpointArray d A B ≃ₜ (Fin d → ℝ) :=
  (endpointArraySpacingHomeomorph hAB).trans
    (positiveSpacingLogRatioHomeomorph (sub_pos.mpr hAB.2.1)).symm

/-- Consequently, any two zero-dimensional endpoint arrays with the same
fixed endpoints are equal. -/
lemma endpointArray_zero_unique {A B : ℝ} (x y : EndpointArray 0 A B) :
    x = y := by
  apply EndpointArray.ext_interior
  exact Subsingleton.elim _ _

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Jacobian.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The endpoint-coordinate Jacobian

This file isolates the analytic and algebraic parts of the Jacobian argument
in de Boor--Pinkus.  The interpolation polynomial is first written on the
ambient space of interior coordinates.  The formula remains meaningful away
from the ordered simplex (it merely uses inverses of node differences), while
on the simplex it is definitionally the project's `gapPolynomial`.

The source's envelope calculation says that, at the unique critical point
`τ_g`, moving an interior node `t_j` changes the gap height by

`-F'_g(t_j) * l_j(τ_g)`.

The factorization `F'_g = (X - τ_g) Q_g` then rewrites this as a row factor,
the evaluation `Q_g(t_j)`, and a column factor.  Consequently every maximal
minor of the height Jacobian is the corresponding minor of the quotient
evaluation matrix times explicit nonzero diagonal factors.  Those algebraic
reductions are unconditional below.

The local implicit-function/envelope mechanism is also packaged without a
postulate: its hypotheses are ordinary Mathlib derivative judgments.  Thus a
later analytic proof can discharge exactly the two coordinate derivative
calculations without changing the downstream determinant argument.
-/

namespace DeBoorPinkus

open _root_.Polynomial
open scoped BigOperators _root_.Topology

noncomputable section

/-! ## The interpolation polynomial in ambient interior coordinates -/

/-- The `k`th cardinal polynomial after adjoining the fixed endpoints `A,B`
to an arbitrary ambient interior vector `u`. -/
def coordinateLagrangePolynomial {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (k : Fin (d + 2)) : ℝ[X] :=
  ∏ i ∈ Finset.univ.erase k,
    (X - C (endpointPoint A B u i)) *
      C (endpointPoint A B u k - endpointPoint A B u i)⁻¹

/-- The signed gap polynomial as a rational-polynomial expression in the
ambient interior coordinates. -/
def coordinateGapPolynomial {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (g : Fin (d + 1)) : ℝ[X] :=
  ∑ k : Fin (d + 2),
    C (gapCoefficient g k) * coordinateLagrangePolynomial A B u k

/-- Evaluation of the coordinate gap polynomial. -/
def coordinateGapValue {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (g : Fin (d + 1)) (x : ℝ) : ℝ :=
  (coordinateGapPolynomial A B u g).eval x

/-- The critical equation `F'_g(x)=0`, expressed in the same coordinates. -/
def coordinateCriticalValue {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (g : Fin (d + 1)) (x : ℝ) : ℝ :=
  (coordinateGapPolynomial A B u g).derivative.eval x

lemma coordinateLagrangePolynomial_eq {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (k : Fin (d + 2)) :
    coordinateLagrangePolynomial A B u.1 k =
      lagrangeBasis (endpointArrayOfInterior hAB u).toNodeFamily k := by
  rw [lagrangeBasis_eq_product]
  rfl

/-- On the ordered simplex the ambient coordinate formula is exactly the
committed signed gap polynomial, not merely an extension with the same nodal
values. -/
lemma coordinateGapPolynomial_eq {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) :
    coordinateGapPolynomial A B u.1 g =
      gapPolynomial (endpointArrayOfInterior hAB u).toOrderedNodes g := by
  classical
  simp only [coordinateGapPolynomial, gapPolynomial, Lagrange.interpolate_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [coordinateLagrangePolynomial_eq hAB u]
  rfl

lemma coordinateGapValue_eq {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    coordinateGapValue A B u.1 g x =
      (gapPolynomial (endpointArrayOfInterior hAB u).toOrderedNodes g).eval x := by
  rw [coordinateGapValue, coordinateGapPolynomial_eq hAB u]

lemma coordinateCriticalValue_eq {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    coordinateCriticalValue A B u.1 g x =
      (gapPolynomial (endpointArrayOfInterior hAB u).toOrderedNodes g).derivative.eval x := by
  rw [coordinateCriticalValue, coordinateGapPolynomial_eq hAB u]

/-- The gap height in the simplex chart. -/
def coordinateGapHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) : ℝ :=
  gapHeight (endpointArrayOfInterior hAB u).toOrderedNodes g

/-- The selected unique critical point in the simplex chart. -/
def coordinateGapArgmax {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) : ℝ :=
  gapArgmax (endpointArrayOfInterior hAB u).toOrderedNodes g

lemma coordinateGapHeight_eq_value_at_argmax {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) :
    coordinateGapHeight hAB u g =
      coordinateGapValue A B u.1 g (coordinateGapArgmax hAB u g) := by
  rw [coordinateGapHeight, coordinateGapArgmax, coordinateGapValue_eq hAB u]
  exact gapHeight_eq_eval_gapArgmax _ _

/-! ## The source factorization of the height differential -/

/-- Product `ω_u(x)=∏_k (x-t_k)` of all endpoint-adjoined node factors,
written as a value because only its values enter the Jacobian. -/
def coordinateNodalValue {d : ℕ} (A B : ℝ) (u : Fin d → ℝ) (x : ℝ) : ℝ :=
  ∏ k : Fin (d + 2), (x - endpointPoint A B u k)

/-- Barycentric denominator `∏_{k≠j}(t_j-t_k)` at an interior node. -/
def coordinateBasisDenominator {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  ∏ k ∈ Finset.univ.erase (interiorNodeIndex j),
    (endpointPoint A B u (interiorNodeIndex j) - endpointPoint A B u k)

lemma coordinateNodalValue_eq_mul_erase {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (j : Fin d) (x : ℝ) :
    coordinateNodalValue A B u x =
      (x - endpointPoint A B u (interiorNodeIndex j)) *
        ∏ k ∈ Finset.univ.erase (interiorNodeIndex j),
          (x - endpointPoint A B u k) := by
  classical
  exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin (d + 2)))
    (fun k => x - endpointPoint A B u k) (Finset.mem_univ _)).symm

lemma lagrangeFundamental_interior_eq {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (j : Fin d) (x : ℝ) :
    lagrangeFundamental (endpointArrayOfInterior hAB u).toNodeFamily
        (interiorNodeIndex j) x =
      (∏ k ∈ Finset.univ.erase (interiorNodeIndex j),
          (x - endpointPoint A B u.1 k)) *
        (coordinateBasisDenominator A B u.1 j)⁻¹ := by
  classical
  rw [lagrangeFundamental]
  simp only [endpointArrayOfInterior_point, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rfl

/-- The row factors in the source Jacobian reduction. -/
def gapJacobianRowFactor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) : ℝ :=
  coordinateNodalValue A B nodes.interior (gapArgmax nodes.toOrderedNodes g)

/-- The column factors in the source Jacobian reduction. -/
def gapJacobianColumnFactor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (j : Fin d) : ℝ :=
  (coordinateBasisDenominator A B nodes.interior j)⁻¹

/-- The quotient-evaluation matrix singled out in source Lemma 2.  It has
one row for every gap and one column for every moving interior node. -/
def gapQuotientEvaluationMatrix {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  fun g j => (gapDerivativeQuotient nodes.toOrderedNodes g).eval
    (nodes.point (interiorNodeIndex j))

/-- The factored matrix predicted for the differential of all gap heights. -/
def gapHeightJacobianModel {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  fun g j => gapJacobianRowFactor nodes g *
    gapQuotientEvaluationMatrix nodes g j * gapJacobianColumnFactor nodes j

lemma gapPolynomial_derivative_eval_interior_eq {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) (j : Fin d) :
    (gapPolynomial nodes.toOrderedNodes g).derivative.eval
        (nodes.point (interiorNodeIndex j)) =
      (nodes.point (interiorNodeIndex j) - gapArgmax nodes.toOrderedNodes g) *
        (gapDerivativeQuotient nodes.toOrderedNodes g).eval
          (nodes.point (interiorNodeIndex j)) := by
  have h := congrArg (Polynomial.eval (nodes.point (interiorNodeIndex j)))
    (X_sub_C_gapArgmax_mul_gapDerivativeQuotient nodes.toOrderedNodes
      (by have := j.isLt; omega) g)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] using h.symm

/-- Entrywise envelope formula after removing the critical factor.  This is
the algebraic heart of the Jacobian calculation; it does not assume that the
height map has already been differentiated. -/
lemma gapHeightJacobianModel_apply_eq {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) (j : Fin d) :
    gapHeightJacobianModel nodes g j =
      -(gapPolynomial nodes.toOrderedNodes g).derivative.eval
          (nodes.point (interiorNodeIndex j)) *
        lagrangeFundamental nodes.toNodeFamily (interiorNodeIndex j)
          (gapArgmax nodes.toOrderedNodes g) := by
  let hAB := nodes.admissibleInterval
  let u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} :=
    ⟨nodes.interior, nodes.interior_mem_endpointNodeSpace⟩
  have hnodes : endpointArrayOfInterior hAB u = nodes :=
    endpointArrayOfInterior_interior hAB nodes
  have hnodal := coordinateNodalValue_eq_mul_erase A B nodes.interior j
    (gapArgmax nodes.toOrderedNodes g)
  have hfund := lagrangeFundamental_interior_eq hAB u j
    (gapArgmax nodes.toOrderedNodes g)
  dsimp [u] at hfund
  rw [hnodes] at hfund
  rw [gapHeightJacobianModel, gapJacobianRowFactor,
    gapQuotientEvaluationMatrix, gapJacobianColumnFactor,
    gapPolynomial_derivative_eval_interior_eq, hfund, hnodal]
  simp only [endpointPoint_interior, EndpointArray.interior_apply]
  ring

/-! ## Maximal-minor reduction -/

/-- The maximal minor obtained by deleting row `omitted`. -/
def deletedRowMinor {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin d) ℝ)
    (omitted : Fin (d + 1)) : ℝ :=
  (M.submatrix omitted.succAbove id).det

/-- Every maximal height-Jacobian minor is the corresponding quotient-
evaluation minor times the explicit row and column products. -/
theorem deletedRowMinor_gapHeightJacobianModel {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (omitted : Fin (d + 1)) :
    deletedRowMinor (gapHeightJacobianModel nodes) omitted =
      (∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
        deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted *
          ∏ j : Fin d, gapJacobianColumnFactor nodes j := by
  let R : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun i => gapJacobianRowFactor nodes (omitted.succAbove i))
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    (gapQuotientEvaluationMatrix nodes).submatrix omitted.succAbove id
  let C : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (gapJacobianColumnFactor nodes)
  have hmatrix :
      (gapHeightJacobianModel nodes).submatrix omitted.succAbove id = R * Q * C := by
    ext i j
    simp [R, Q, C, gapHeightJacobianModel, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
  rw [deletedRowMinor, hmatrix, Matrix.det_mul, Matrix.det_mul]
  simp [R, Q, C, deletedRowMinor]

/-! ## The zero-dimensional/two-node exception -/

lemma coordinateCriticalValue_zero_dim {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin 0 → ℝ // v ∈ endpointNodeSpace 0 A B})
    (g : Fin 1) (x : ℝ) :
    coordinateCriticalValue A B u.1 g x = 0 := by
  rw [coordinateCriticalValue_eq hAB u,
    gapPolynomial_derivative_eq_zero_of_two_nodes]
  simp

lemma coordinateGapHeight_zero_dim {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin 0 → ℝ // v ∈ endpointNodeSpace 0 A B}) (g : Fin 1) :
    coordinateGapHeight hAB u g = 1 := by
  rw [coordinateGapHeight, gapHeight_eq_eval_gapArgmax,
    gapPolynomial_eq_one_of_two_nodes]
  simp

lemma gapHeightJacobianModel_zero_dim {A B : ℝ}
    (nodes : EndpointArray 0 A B) :
    gapHeightJacobianModel nodes = (0 : Matrix (Fin 1) (Fin 0) ℝ) := by
  ext g j
  exact Fin.elim0 j

lemma deletedRowMinor_zero_dim {A B : ℝ} (nodes : EndpointArray 0 A B)
    (omitted : Fin 1) :
    deletedRowMinor (gapHeightJacobianModel nodes) omitted = 1 := by
  rw [gapHeightJacobianModel_zero_dim]
  simp [deletedRowMinor]

/-! ## Checked implicit-function and envelope infrastructure

The analytic calculation is stated at the level at which Mathlib's Fréchet
calculus consumes it. `GapCoordinateDerivativesAt` records the two concrete
rational derivative computations for `coordinateGapPolynomial`. Everything
from that record through the implicit-function theorem, envelope cancellation,
and Jacobian entry formula is checked here; the final section constructs the
record directly from finite product differentiation and interpolation.
-/

/-- The coordinate value map on the product of ambient node coordinates and
the evaluation variable. -/
def coordinateGapValueMap {d : ℕ} (A B : ℝ) (g : Fin (d + 1)) :
    (Fin d → ℝ) × ℝ → ℝ :=
  fun z => coordinateGapValue A B z.1 g z.2

/-- The coordinate critical equation on that product. -/
def coordinateCriticalMap {d : ℕ} (A B : ℝ) (g : Fin (d + 1)) :
    (Fin d → ℝ) × ℝ → ℝ :=
  fun z => coordinateCriticalValue A B z.1 g z.2

/-- The vertical derivative of the critical equation at the chosen critical
point is `F''_g(τ_g)`. -/
def criticalVerticalCoefficient {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) : ℝ :=
  (gapPolynomial nodes.toOrderedNodes g).derivative.derivative.eval
    (gapArgmax nodes.toOrderedNodes g)

lemma criticalVerticalCoefficient_neg {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 2 ≤ d) (g : Fin (d + 1)) :
    criticalVerticalCoefficient nodes g < 0 := by
  exact gapPolynomial_secondDerivative_eval_gapArgmax_neg nodes.toOrderedNodes
    (by omega) g

/-- In the one-coordinate/three-node case the second derivative need not use
the `n ≥ 4` logarithmic-concavity argument: the first derivative is a
nonzero polynomial of degree at most one with a root at the maximizer. -/
lemma criticalVerticalCoefficient_ne_zero_of_one_coordinate {A B : ℝ}
    (nodes : EndpointArray 1 A B) (g : Fin 2) :
    criticalVerticalCoefficient nodes g ≠ 0 := by
  let dp : ℝ[X] := (gapPolynomial nodes.toOrderedNodes g).derivative
  have hdegree : dp.natDegree ≤ 1 :=
    natDegree_gapPolynomial_derivative_le_one_of_three_nodes
      nodes.toOrderedNodes g
  obtain ⟨a, b, hab⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdegree
  have hdp : dp ≠ 0 := gapPolynomial_derivative_ne_zero
    nodes.toOrderedNodes (by norm_num) g
  have hcrit : dp.eval (gapArgmax nodes.toOrderedNodes g) = 0 :=
    gapPolynomial_derivative_eval_gapArgmax nodes.toOrderedNodes
      (by norm_num) g
  change dp.derivative.eval (gapArgmax nodes.toOrderedNodes g) ≠ 0
  intro hsecond
  rw [hab] at hdp hcrit hsecond
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, mul_one,
    zero_add] at hsecond
  have ha : a = 0 := by simpa using hsecond
  rw [ha] at hdp hcrit
  simp at hdp hcrit
  exact hdp hcrit

/-- The vertical derivative is nonzero in every nonexceptional dimension.
This combines the elementary three-node case with strict negativity for at
least four nodes. -/
lemma criticalVerticalCoefficient_ne_zero {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (g : Fin (d + 1)) :
    criticalVerticalCoefficient nodes g ≠ 0 := by
  by_cases hd1 : d = 1
  · subst d
    exact criticalVerticalCoefficient_ne_zero_of_one_coordinate nodes g
  · exact ne_of_lt (criticalVerticalCoefficient_neg nodes (by omega) g)

lemma coordinateCriticalMap_eq_zero {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) :
    coordinateCriticalMap A B g (u.1, coordinateGapArgmax hAB u g) = 0 := by
  rw [coordinateCriticalMap, coordinateGapArgmax,
    coordinateCriticalValue_eq hAB u]
  exact gapPolynomial_derivative_eval_gapArgmax
    (endpointArrayOfInterior hAB u).toOrderedNodes (by omega) g

/-- The exact local coordinate-calculus obligations for one gap.  The
horizontal formula is the source's node-sensitivity identity; the vertical
formula for the value map is stationarity at `τ_g`. -/
structure GapCoordinateDerivativesAt {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) where
  criticalDifferential : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ
  valueDifferential : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ
  hasFDerivAt_critical : HasFDerivAt (coordinateCriticalMap A B g)
    criticalDifferential (u.1, coordinateGapArgmax hAB u g)
  contDiffAt_critical : ContDiffAt ℝ 1 (coordinateCriticalMap A B g)
    (u.1, coordinateGapArgmax hAB u g)
  critical_vertical :
    criticalDifferential.comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (criticalVerticalCoefficient (endpointArrayOfInterior hAB u) g)
  hasFDerivAt_value : HasFDerivAt (coordinateGapValueMap A B g)
    valueDifferential (u.1, coordinateGapArgmax hAB u g)
  value_vertical :
    valueDifferential.comp
      (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ) = 0
  value_horizontal_sensitivity : ∀ j : Fin d,
    (valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j 1) =
      -(gapPolynomial (endpointArrayOfInterior hAB u).toOrderedNodes g).derivative.eval
          ((endpointArrayOfInterior hAB u).point (interiorNodeIndex j)) *
        lagrangeFundamental (endpointArrayOfInterior hAB u).toNodeFamily
          (interiorNodeIndex j) (coordinateGapArgmax hAB u g)

private lemma continuousLinearMap_bijective_of_apply_one_ne_zero
    (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : Function.Bijective L := by
  have hformula (x : ℝ) : L x = x * L 1 := by
    calc
      L x = L (x • (1 : ℝ)) := by simp
      _ = x • L 1 := map_smul L x 1
      _ = x * L 1 := by simp [smul_eq_mul]
  constructor
  · intro x y hxy
    have hx := hformula x
    have hy := hformula y
    exact mul_right_cancel₀ h (hx.symm.trans (hxy.trans hy))
  · intro y
    refine ⟨y / L 1, ?_⟩
    rw [hformula]
    exact div_mul_cancel₀ y h

/-- Negative second derivative turns the checked coordinate derivative data
into Mathlib's implicit-function predicate. -/
lemma gapCriticalVerticalInvertible {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    ((fderiv ℝ (coordinateCriticalMap A B g) (u.1, coordinateGapArgmax hAB u g)).comp
      (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ)).IsInvertible := by
  rw [data.hasFDerivAt_critical.fderiv]
  let L := data.criticalDifferential.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ)
  have hb : Function.Bijective L := by
    unfold L
    rw [data.critical_vertical]
    apply continuousLinearMap_bijective_of_apply_one_ne_zero
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      one_smul]
    exact criticalVerticalCoefficient_ne_zero
      (endpointArrayOfInterior hAB u) hd g

  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- The local critical branch supplied by the implicit-function theorem. -/
def localGapCriticalPoint {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) : (Fin d → ℝ) → ℝ :=
  data.contDiffAt_critical.implicitFunction (by norm_num)
    (gapCriticalVerticalInvertible hAB u hd g data)

lemma localGapCriticalPoint_eq_at_base {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    localGapCriticalPoint hAB u hd g data u.1 = coordinateGapArgmax hAB u g := by
  exact data.contDiffAt_critical.implicitFunction_apply_self (by norm_num)
    (gapCriticalVerticalInvertible hAB u hd g data)

lemma contDiffAt_localGapCriticalPoint {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    ContDiffAt ℝ 1 (localGapCriticalPoint hAB u hd g data) u.1 :=
  data.contDiffAt_critical.contDiffAt_implicitFunction (by norm_num)
    (gapCriticalVerticalInvertible hAB u hd g data)

lemma eventually_coordinateCriticalMap_localGapCriticalPoint_eq_zero
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    ∀ᶠ v in 𝓝 u.1,
      coordinateCriticalMap A B g
        (v, localGapCriticalPoint hAB u hd g data v) = 0 := by
  have hevent :=
    data.contDiffAt_critical.eventually_apply_implicitFunction (by norm_num)
      (gapCriticalVerticalInvertible hAB u hd g data)
  rw [coordinateCriticalMap_eq_zero hAB u (by omega) g] at hevent
  exact hevent

/-- Pointwise identification of the IFT branch with the already-proved unique
own-gap critical point.  The explicit open-gap premise is the local geometric
condition used to select the source branch. -/
lemma localGapCriticalPoint_eq_gapArgmax_of_mem_openGap
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g)
    (v : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B})
    (hcritical : coordinateCriticalMap A B g
      (v.1, localGapCriticalPoint hAB u hd g data v.1) = 0)
    (hgap : localGapCriticalPoint hAB u hd g data v.1 ∈
      openGap (endpointArrayOfInterior hAB v).toOrderedNodes g) :
    localGapCriticalPoint hAB u hd g data v.1 =
      coordinateGapArgmax hAB v g := by
  have hderiv :
      (gapPolynomial (endpointArrayOfInterior hAB v).toOrderedNodes g).derivative.eval
        (localGapCriticalPoint hAB u hd g data v.1) = 0 := by
    rw [← coordinateCriticalValue_eq hAB v]
    exact hcritical
  by_cases hd1 : d = 1
  · subst d
    exact eq_gapArgmax_of_derivative_eval_eq_zero_of_three_nodes
      (endpointArrayOfInterior hAB v).toOrderedNodes g hderiv
  · exact eq_gapArgmax_of_derivative_eval_eq_zero
      (endpointArrayOfInterior hAB v).toOrderedNodes (by omega) g hgap hderiv

/-- Abstract envelope cancellation: when the vertical derivative of the
value vanishes, the derivative of `u ↦ F(u,τ(u))` is just the horizontal
partial derivative, independently of `Dτ`. -/
lemma hasFDerivAt_envelope_of_vertical_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {F' : E × ℝ →L[ℝ] ℝ} {τ : E → ℝ}
    {τ' : E →L[ℝ] ℝ} {u : E}
    (hF : HasFDerivAt F F' (u, τ u)) (hτ : HasFDerivAt τ τ' u)
    (hvertical : F'.comp (ContinuousLinearMap.inr ℝ E ℝ) = 0) :
    HasFDerivAt (fun v => F (v, τ v))
      (F'.comp (ContinuousLinearMap.inl ℝ E ℝ)) u := by
  have hpair : HasFDerivAt (fun v : E => (v, τ v))
      ((1 : E →L[ℝ] E).prod τ') u :=
    (hasFDerivAt_id u).prodMk hτ
  have hcomp := hF.comp u hpair
  have hmaps : F'.comp ((1 : E →L[ℝ] E).prod τ') =
      F'.comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    ext v
    have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L (τ' v)) hvertical
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      zero_apply] at hv
    change F' (v, τ' v) = F' (v, 0)
    rw [show (v, τ' v) = (v, 0) + (0, τ' v) by ext <;> simp]
    rw [map_add, hv, add_zero]
  rw [hmaps] at hcomp
  simpa only [Function.comp_apply] using! hcomp

/-- The local critical-value branch.  Near the base point it is the genuine
gap height once the preceding branch-identification lemma is applied. -/
def localGapCriticalHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) : (Fin d → ℝ) → ℝ :=
  fun v => coordinateGapValue A B v g
    (localGapCriticalPoint hAB u hd g data v)

private lemma continuous_endpointPoint_coordinate {d : ℕ} (A B : ℝ)
    (k : Fin (d + 2)) :
    Continuous (fun v : Fin d → ℝ => endpointPoint A B v k) := by
  unfold endpointPoint
  split
  · fun_prop
  · split
    · fun_prop
    · fun_prop

/-- The implicit branch remains in its owning moving gap near the base
array.  This supplies the geometric branch selection needed to use the
unique-critical-point theorem. -/
lemma eventually_localGapCriticalPoint_mem_coordinate_openGap
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    ∀ᶠ v in 𝓝 u.1,
      endpointPoint A B v (gapLeftIndex (n := d + 2) g) <
          localGapCriticalPoint hAB u hd g data v ∧
        localGapCriticalPoint hAB u hd g data v <
          endpointPoint A B v (gapRightIndex (n := d + 2) g) := by
  have hτcont : ContinuousAt (localGapCriticalPoint hAB u hd g data) u.1 :=
    (contDiffAt_localGapCriticalPoint hAB u hd g data).continuousAt
  have hopen := gapArgmax_mem_openGap
    (endpointArrayOfInterior hAB u).toOrderedNodes (by omega) g
  have hbaseLeft :
      endpointPoint A B u.1 (gapLeftIndex (n := d + 2) g) <
        localGapCriticalPoint hAB u hd g data u.1 := by
    rw [localGapCriticalPoint_eq_at_base hAB u hd g data]
    exact hopen.1
  have hbaseRight :
      localGapCriticalPoint hAB u hd g data u.1 <
        endpointPoint A B u.1 (gapRightIndex (n := d + 2) g) := by
    rw [localGapCriticalPoint_eq_at_base hAB u hd g data]
    exact hopen.2
  exact ((continuous_endpointPoint_coordinate A B
      (gapLeftIndex (n := d + 2) g)).continuousAt.eventually_lt
        hτcont hbaseLeft).and
    (hτcont.eventually_lt
      (continuous_endpointPoint_coordinate A B
        (gapRightIndex (n := d + 2) g)).continuousAt hbaseRight)

/-- Near the base point, the local critical-value branch is exactly the
compactly defined gap height for every ordered coordinate vector. -/
lemma eventually_localGapCriticalHeight_eq_coordinateGapHeight
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    ∀ᶠ v in 𝓝 u.1, ∀ hv : v ∈ endpointNodeSpace d A B,
      localGapCriticalHeight hAB u hd g data v =
        coordinateGapHeight hAB ⟨v, hv⟩ g := by
  filter_upwards
      [eventually_coordinateCriticalMap_localGapCriticalPoint_eq_zero
        hAB u hd g data,
       eventually_localGapCriticalPoint_mem_coordinate_openGap
        hAB u hd g data] with v hcritical hgap
  intro hv
  let v' : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B} := ⟨v, hv⟩
  have hgap' : localGapCriticalPoint hAB u hd g data v ∈
      openGap (endpointArrayOfInterior hAB v').toOrderedNodes g := hgap
  have harg := localGapCriticalPoint_eq_gapArgmax_of_mem_openGap
    hAB u hd g data v' hcritical hgap'
  rw [coordinateGapHeight_eq_value_at_argmax]
  change coordinateGapValue A B v g
      (localGapCriticalPoint hAB u hd g data v) =
    coordinateGapValue A B v g (coordinateGapArgmax hAB v' g)
  rw [harg]

/-- A total ambient extension of the genuine gap height.  Outside the open
simplex it uses the local critical-value expression; inside it is exactly
`gapHeight`. -/
def extendedCoordinateGapHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) (v : Fin d → ℝ) : ℝ := by
  classical
  exact if hv : v ∈ endpointNodeSpace d A B then
      coordinateGapHeight hAB ⟨v, hv⟩ g
    else localGapCriticalHeight hAB u hd g data v

lemma hasFDerivAt_localGapCriticalHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    HasFDerivAt (localGapCriticalHeight hAB u hd g data)
      (data.valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) u.1 := by
  have hτdiff : DifferentiableAt ℝ
      (localGapCriticalPoint hAB u hd g data) u.1 :=
    (contDiffAt_localGapCriticalPoint hAB u hd g data).differentiableAt
      (by norm_num)
  have hτ := hτdiff.hasFDerivAt
  have hvalue : HasFDerivAt (coordinateGapValueMap A B g)
      data.valueDifferential
      (u.1, localGapCriticalPoint hAB u hd g data u.1) := by
    rw [localGapCriticalPoint_eq_at_base hAB u hd g data]
    exact data.hasFDerivAt_value
  exact hasFDerivAt_envelope_of_vertical_eq_zero hvalue hτ data.value_vertical

/-- Conditional on the explicit coordinate derivative package, the actual
gap height has a differentiable ambient extension at every array with at
least one moving node. -/
lemma hasFDerivAt_extendedCoordinateGapHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1))
    (data : GapCoordinateDerivativesAt hAB u g) :
    HasFDerivAt (extendedCoordinateGapHeight hAB u hd g data)
      (data.valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) u.1 := by
  apply (hasFDerivAt_localGapCriticalHeight hAB u hd g data).congr_of_eventuallyEq
  have hspace : endpointNodeSpace d A B ∈ 𝓝 u.1 :=
    (isOpen_endpointNodeSpace d A B).mem_nhds u.2
  filter_upwards [hspace,
    eventually_localGapCriticalHeight_eq_coordinateGapHeight
      hAB u hd g data] with v hv heq
  rw [extendedCoordinateGapHeight, dite_eq_left hv]
  exact (heq hv).symm

/-! The only downstream sign input is named as a proposition.  Importantly,
this file does not construct an inhabitant of it. -/

/-- Cross-polynomial sign/interlacing must ultimately prove these quotient
evaluation minors nonzero. -/
def QuotientEvaluationMaximalMinorsNonzero {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Prop :=
  ∀ omitted : Fin (d + 1),
    deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted ≠ 0

/-! ## Discharging the coordinate-calculus interface -/

/-- One normalized scalar factor of a coordinate cardinal polynomial. -/
def coordinateLagrangeFactorValue {d : ℕ} (A B : ℝ) (u : Fin d → ℝ)
    (k i : Fin (d + 2)) (x : ℝ) : ℝ :=
  (x - endpointPoint A B u i) *
    (endpointPoint A B u k - endpointPoint A B u i)⁻¹

lemma coordinateLagrangePolynomial_eval_eq_prod_factor {d : ℕ}
    (A B : ℝ) (u : Fin d → ℝ) (k : Fin (d + 2)) (x : ℝ) :
    (coordinateLagrangePolynomial A B u k).eval x =
      ∏ i ∈ Finset.univ.erase k,
        coordinateLagrangeFactorValue A B u k i x := by
  simp only [coordinateLagrangePolynomial, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, coordinateLagrangeFactorValue]

@[fun_prop]
lemma differentiable_endpointPoint_coordinate {d : ℕ} (A B : ℝ)
    (k : Fin (d + 2)) :
    Differentiable ℝ (fun u : Fin d → ℝ => endpointPoint A B u k) := by
  unfold endpointPoint
  split
  · fun_prop
  · split <;> fun_prop

lemma endpointPoint_sub_ne_zero {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    {k i : Fin (d + 2)} (hki : k ≠ i) :
    endpointPoint A B u.1 k - endpointPoint A B u.1 i ≠ 0 := by
  exact sub_ne_zero.mpr
    ((endpointPoint_strictMono hAB.2.1 u.2).injective.ne hki)

lemma differentiableAt_coordinateLagrangeFactorValue {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    {k i : Fin (d + 2)} (hki : k ≠ i) (x : ℝ) :
    DifferentiableAt ℝ (fun z : (Fin d → ℝ) × ℝ =>
      coordinateLagrangeFactorValue A B z.1 k i z.2) (u.1, x) := by
  unfold coordinateLagrangeFactorValue
  apply DifferentiableAt.mul
  · exact differentiableAt_snd.sub
      ((differentiable_endpointPoint_coordinate A B i).differentiableAt.comp
        _ differentiableAt_fst)
  · apply DifferentiableAt.inv
    · exact ((differentiable_endpointPoint_coordinate A B k).differentiableAt.comp
          _ differentiableAt_fst).sub
        ((differentiable_endpointPoint_coordinate A B i).differentiableAt.comp
          _ differentiableAt_fst)
    · exact endpointPoint_sub_ne_zero hAB u hki

lemma differentiableAt_coordinateLagrangePolynomial_eval {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (k : Fin (d + 2)) (x : ℝ) :
    DifferentiableAt ℝ (fun z : (Fin d → ℝ) × ℝ =>
      (coordinateLagrangePolynomial A B z.1 k).eval z.2) (u.1, x) := by
  simp only [coordinateLagrangePolynomial_eval_eq_prod_factor]
  let fac : Fin (d + 2) → ((Fin d → ℝ) × ℝ) → ℝ :=
    fun i z => coordinateLagrangeFactorValue A B z.1 k i z.2
  have hfac : ∀ i ∈ Finset.univ.erase k,
      DifferentiableAt ℝ (fac i) (u.1, x) := by
    intro i hi
    exact differentiableAt_coordinateLagrangeFactorValue hAB u
      (Finset.mem_erase.mp hi).1.symm x
  have hprod := HasFDerivAt.finsetProd
    (g' := fun i => fderiv ℝ (fac i) (u.1, x))
    (fun i hi => (hfac i hi).hasFDerivAt)
  exact hprod.differentiableAt

lemma differentiableAt_coordinateGapValueMap {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    DifferentiableAt ℝ (coordinateGapValueMap A B g) (u.1, x) := by
  rw [show coordinateGapValueMap A B g = fun z =>
      ∑ k : Fin (d + 2), gapCoefficient g k *
        (coordinateLagrangePolynomial A B z.1 k).eval z.2 by
    funext z
    simp only [coordinateGapValueMap, coordinateGapValue,
      coordinateGapPolynomial, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]]
  have hsum := DifferentiableAt.sum (u := Finset.univ)
    (A := fun k (z : (Fin d → ℝ) × ℝ) => gapCoefficient g k *
      (coordinateLagrangePolynomial A B z.1 k).eval z.2)
    (fun k _ => (differentiableAt_const (c := gapCoefficient g k)).mul
      (differentiableAt_coordinateLagrangePolynomial_eval hAB u k x))
  convert hsum using 1
  funext z
  simp

/-- The derivative with respect to the evaluation variable of one cardinal
product, displayed as the product rule. -/
def coordinateLagrangeCriticalFormula {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (k : Fin (d + 2)) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase k,
    (∏ m ∈ (Finset.univ.erase k).erase i,
      coordinateLagrangeFactorValue A B u k m x) *
      (endpointPoint A B u k - endpointPoint A B u i)⁻¹

lemma hasDerivAt_coordinateLagrangeFactorValue_evaluation {d : ℕ}
    {A B : ℝ} {u : Fin d → ℝ} {k i : Fin (d + 2)} {x : ℝ} :
    HasDerivAt (fun y => coordinateLagrangeFactorValue A B u k i y)
      (endpointPoint A B u k - endpointPoint A B u i)⁻¹ x := by
  unfold coordinateLagrangeFactorValue
  convert! ((hasDerivAt_id x).sub_const
    (endpointPoint A B u i)).mul_const
      (endpointPoint A B u k - endpointPoint A B u i)⁻¹ using 1
  all_goals ring

lemma coordinateLagrangeCriticalFormula_eq {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (k : Fin (d + 2)) (x : ℝ) :
    (coordinateLagrangePolynomial A B u k).derivative.eval x =
      coordinateLagrangeCriticalFormula A B u k x := by
  have hp := (coordinateLagrangePolynomial A B u k).hasDerivAt x
  have hprod := HasDerivAt.finsetProd (x := x)
    (u := Finset.univ.erase k)
    (f := fun i y => coordinateLagrangeFactorValue A B u k i y)
    (f' := fun i => (endpointPoint A B u k - endpointPoint A B u i)⁻¹)
    (fun _i _ => hasDerivAt_coordinateLagrangeFactorValue_evaluation)
  have hprod' : HasDerivAt
      (fun y => ∏ i ∈ Finset.univ.erase k,
        coordinateLagrangeFactorValue A B u k i y)
      (coordinateLagrangeCriticalFormula A B u k x) x := by
    convert! hprod using 1
    funext y
    simp
  have heqfun :
      (fun y => (coordinateLagrangePolynomial A B u k).eval y) =
        fun y => ∏ i ∈ Finset.univ.erase k,
          coordinateLagrangeFactorValue A B u k i y := by
    funext y
    exact coordinateLagrangePolynomial_eval_eq_prod_factor A B u k y
  rw [heqfun] at hp
  exact hp.unique hprod'

def coordinateGapCriticalFormula {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (g : Fin (d + 1)) (x : ℝ) : ℝ :=
  ∑ k : Fin (d + 2), gapCoefficient g k *
    coordinateLagrangeCriticalFormula A B u k x

lemma coordinateGapCriticalFormula_eq {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (g : Fin (d + 1)) (x : ℝ) :
    coordinateCriticalValue A B u g x =
      coordinateGapCriticalFormula A B u g x := by
  simp only [coordinateCriticalValue, coordinateGapPolynomial,
    Polynomial.derivative_sum, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    coordinateGapCriticalFormula, coordinateLagrangeCriticalFormula_eq]

@[fun_prop]
lemma contDiff_endpointPoint_coordinate {d : ℕ} (n : WithTop ℕ∞)
    (A B : ℝ) (k : Fin (d + 2)) :
    ContDiff ℝ n (fun u : Fin d → ℝ => endpointPoint A B u k) := by
  unfold endpointPoint
  split
  · fun_prop
  · split <;> fun_prop

private lemma contDiffAt_finset_prod_scalar {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (s : Finset ι) (f : ι → E → ℝ) (z : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) z) :
    ContDiffAt ℝ n (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (x := z) (c := (1 : ℝ)))
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (by simp)).mul (ih (fun i hi => hf i (by simp [hi])))

private lemma contDiffAt_finset_sum_scalar {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (s : Finset ι) (f : ι → E → ℝ) (z : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) z) :
    ContDiffAt ℝ n (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (x := z) (c := (0 : ℝ)))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

lemma contDiffAt_coordinateLagrangeFactorValue {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    {k i : Fin (d + 2)} (hki : k ≠ i) (x : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun z : (Fin d → ℝ) × ℝ =>
      coordinateLagrangeFactorValue A B z.1 k i z.2) (u.1, x) := by
  unfold coordinateLagrangeFactorValue
  apply ContDiffAt.mul
  · exact contDiffAt_snd.sub
      ((contDiff_endpointPoint_coordinate n A B i).contDiffAt.comp
        (u.1, x) contDiffAt_fst)
  · apply ContDiffAt.inv
    · exact ((contDiff_endpointPoint_coordinate n A B k).contDiffAt.comp
          (u.1, x) contDiffAt_fst).sub
        ((contDiff_endpointPoint_coordinate n A B i).contDiffAt.comp
          (u.1, x) contDiffAt_fst)
    · exact endpointPoint_sub_ne_zero hAB u hki

lemma contDiffAt_coordinateLagrangeCriticalFormula {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (k : Fin (d + 2)) (x : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun z : (Fin d → ℝ) × ℝ =>
      coordinateLagrangeCriticalFormula A B z.1 k z.2) (u.1, x) := by
  unfold coordinateLagrangeCriticalFormula
  apply contDiffAt_finset_sum_scalar
  intro i hi
  apply ContDiffAt.mul
  · apply contDiffAt_finset_prod_scalar
    intro m hm
    exact contDiffAt_coordinateLagrangeFactorValue hAB u (by
      have hm' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      exact hm'.symm) x n
  · apply ContDiffAt.inv
    · exact ((contDiff_endpointPoint_coordinate n A B k).contDiffAt.comp
          (u.1, x) contDiffAt_fst).sub
        ((contDiff_endpointPoint_coordinate n A B i).contDiffAt.comp
          (u.1, x) contDiffAt_fst)
    · exact endpointPoint_sub_ne_zero hAB u
        (Finset.mem_erase.mp hi).1.symm

lemma contDiffAt_coordinateCriticalMap {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (coordinateCriticalMap A B g) (u.1, x) := by
  rw [show coordinateCriticalMap A B g = fun z =>
      ∑ k : Fin (d + 2), gapCoefficient g k *
        coordinateLagrangeCriticalFormula A B z.1 k z.2 by
    funext z
    exact coordinateGapCriticalFormula_eq A B z.1 g z.2]
  apply contDiffAt_finset_sum_scalar
  intro k _
  exact contDiffAt_const.mul
    (contDiffAt_coordinateLagrangeCriticalFormula hAB u k x n)

private lemma fderiv_comp_inr_eq_of_hasDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {u : E} {x c : ℝ}
    (hf : DifferentiableAt ℝ f (u, x))
    (hx : HasDerivAt (fun y => f (u, y)) c x) :
    (fderiv ℝ f (u, x)).comp (ContinuousLinearMap.inr ℝ E ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c := by
  have hcurve : HasFDerivAt (fun y : ℝ => (u, y))
      (ContinuousLinearMap.inr ℝ E ℝ) x := by
    convert! (hasFDerivAt_const (x := x) (c := u)).prodMk
      (hasFDerivAt_id x) using 1
  have hcomp := hf.hasFDerivAt.comp x hcurve
  exact hcomp.unique hx

lemma coordinateGapValueMap_fderiv_vertical {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    (fderiv ℝ (coordinateGapValueMap A B g) (u.1, x)).comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (coordinateCriticalValue A B u.1 g x) := by
  apply fderiv_comp_inr_eq_of_hasDeriv
    (differentiableAt_coordinateGapValueMap hAB u g x)
  change HasDerivAt (fun y => coordinateGapValue A B u.1 g y)
    (coordinateCriticalValue A B u.1 g x) x
  simpa only [coordinateGapValue, coordinateCriticalValue] using
    (coordinateGapPolynomial A B u.1 g).hasDerivAt x

lemma coordinateCriticalMap_fderiv_vertical {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    (fderiv ℝ (coordinateCriticalMap A B g) (u.1, x)).comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((coordinateGapPolynomial A B u.1 g).derivative.derivative.eval x) := by
  apply fderiv_comp_inr_eq_of_hasDeriv
    ((contDiffAt_coordinateCriticalMap hAB u g x 1).differentiableAt
      (by norm_num))
  change HasDerivAt (fun y => coordinateCriticalValue A B u.1 g y)
    ((coordinateGapPolynomial A B u.1 g).derivative.derivative.eval x) x
  simpa only [coordinateCriticalValue] using
    (coordinateGapPolynomial A B u.1 g).derivative.hasDerivAt x

/-! ### Moving one interior node -/

/-- Unit coordinate direction for the `j`th interior node. -/
def coordinateDirection {d : ℕ} (j : Fin d) : Fin d → ℝ := Pi.single j 1

/-- Affine line which moves only the `j`th interior node. -/
def coordinateShift {d : ℕ} (u : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    Fin d → ℝ :=
  u + s • coordinateDirection j

@[simp]
lemma coordinateShift_zero {d : ℕ} (u : Fin d → ℝ) (j : Fin d) :
    coordinateShift u j 0 = u := by
  ext i
  simp [coordinateShift]

lemma coordinateShift_apply_self {d : ℕ} (u : Fin d → ℝ)
    (j : Fin d) (s : ℝ) :
    coordinateShift u j s j = u j + s := by
  simp [coordinateShift, coordinateDirection]

lemma coordinateShift_apply_of_ne {d : ℕ} (u : Fin d → ℝ)
    {j i : Fin d} (hij : i ≠ j) (s : ℝ) :
    coordinateShift u j s i = u i := by
  simp [coordinateShift, coordinateDirection, hij]

/-- Velocity of a full endpoint-adjoined node under `coordinateShift`. -/
def coordinateNodeVelocity {d : ℕ} (j : Fin d) (k : Fin (d + 2)) : ℝ :=
  if k = interiorNodeIndex j then 1 else 0

lemma hasDerivAt_endpointPoint_coordinateShift {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (j : Fin d) (k : Fin (d + 2)) :
    HasDerivAt (fun s => endpointPoint A B (coordinateShift u j s) k)
      (coordinateNodeVelocity j k) 0 := by
  rcases endpoint_index_cases k with rfl | rfl | ⟨i, rfl⟩
  · simp only [endpointPoint_left]
    have hne : endpointLeftIndex d ≠ interiorNodeIndex j :=
      (endpointLeftIndex_lt_interior j).ne
    simpa [coordinateNodeVelocity, hne] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := A))
  · simp only [endpointPoint_right]
    have hne : endpointRightIndex d ≠ interiorNodeIndex j :=
      (interior_lt_endpointRightIndex j).ne'
    simpa [coordinateNodeVelocity, hne] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := B))
  · simp only [endpointPoint_interior]
    by_cases hij : i = j
    · subst i
      simp only [coordinateShift_apply_self]
      convert! (hasDerivAt_const (x := (0 : ℝ)) (c := u j)).add
        (hasDerivAt_id 0) using 1
      simp [coordinateNodeVelocity]
    · have hfun : (fun s => coordinateShift u j s i) = fun _ => u i := by
        funext s
        exact coordinateShift_apply_of_ne u hij s
      have hnode : interiorNodeIndex i ≠ interiorNodeIndex j :=
        interiorNodeIndex_strictMono.injective.ne hij
      rw [hfun]
      simpa [coordinateNodeVelocity, hnode] using
        (hasDerivAt_const (x := (0 : ℝ)) (c := u i))

lemma hasFDerivAt_coordinateShift {d : ℕ} (u : Fin d → ℝ) (j : Fin d) :
    HasFDerivAt (coordinateShift u j)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (coordinateDirection j)) 0 := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (coordinateDirection j)
  have h := (hasFDerivAt_const (x := (0 : ℝ)) (c := u)).add L.hasFDerivAt
  simpa [coordinateShift, L, smul_eq_mul, mul_comm] using h

/-- Polynomial form of one normalized factor. -/
def coordinateLagrangeFactorPolynomial {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (k i : Fin (d + 2)) : ℝ[X] :=
  (X - C (endpointPoint A B u i)) *
    C (endpointPoint A B u k - endpointPoint A B u i)⁻¹

/-- Directional derivative of one normalized factor when interior node `j`
moves.  This is the quotient rule written as a polynomial in `X`. -/
def coordinateLagrangeFactorPartialPolynomial {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (j : Fin d) (k i : Fin (d + 2)) : ℝ[X] :=
  (C (-(coordinateNodeVelocity j i) *
        (endpointPoint A B u k - endpointPoint A B u i)) -
      (X - C (endpointPoint A B u i)) *
        C (coordinateNodeVelocity j k - coordinateNodeVelocity j i)) *
    C (((endpointPoint A B u k - endpointPoint A B u i) ^ 2)⁻¹)

lemma coordinateLagrangeFactorPolynomial_eval {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (k i : Fin (d + 2)) (x : ℝ) :
    (coordinateLagrangeFactorPolynomial A B u k i).eval x =
      coordinateLagrangeFactorValue A B u k i x := by
  simp [coordinateLagrangeFactorPolynomial,
    coordinateLagrangeFactorValue]

lemma hasDerivAt_coordinateLagrangeFactor_coordinateShift {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (j : Fin d) {k i : Fin (d + 2)} (hki : k ≠ i) (x : ℝ) :
    HasDerivAt (fun s => coordinateLagrangeFactorValue A B
      (coordinateShift u.1 j s) k i x)
      ((coordinateLagrangeFactorPartialPolynomial A B u.1 j k i).eval x) 0 := by
  have hti := hasDerivAt_endpointPoint_coordinateShift A B u.1 j i
  have htk := hasDerivAt_endpointPoint_coordinateShift A B u.1 j k
  have hnum : HasDerivAt
      (fun s => x - endpointPoint A B (coordinateShift u.1 j s) i)
      (-(coordinateNodeVelocity j i)) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (c := x)).sub hti using 1
    all_goals simp [coordinateNodeVelocity]
  have hden : HasDerivAt
      (fun s => endpointPoint A B (coordinateShift u.1 j s) k -
        endpointPoint A B (coordinateShift u.1 j s) i)
      (coordinateNodeVelocity j k - coordinateNodeVelocity j i) 0 := by
    exact htk.sub hti
  have hne := endpointPoint_sub_ne_zero hAB u hki
  have hquot := hnum.div hden (by simpa using hne)
  convert! hquot using 1
  simp only [coordinateLagrangeFactorPartialPolynomial,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, coordinateShift_zero]
  field_simp [hne]

/-- Product-rule directional derivative of a coordinate cardinal polynomial. -/
def coordinateLagrangePartialPolynomial {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (j : Fin d) (k : Fin (d + 2)) : ℝ[X] :=
  ∑ i ∈ Finset.univ.erase k,
    coordinateLagrangeFactorPartialPolynomial A B u j k i *
      ∏ m ∈ (Finset.univ.erase k).erase i,
        coordinateLagrangeFactorPolynomial A B u k m

/-- Directional derivative polynomial of the signed gap polynomial. -/
def coordinateGapPartialPolynomial {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (g : Fin (d + 1)) (j : Fin d) : ℝ[X] :=
  ∑ k : Fin (d + 2), C (gapCoefficient g k) *
    coordinateLagrangePartialPolynomial A B u j k

lemma hasDerivAt_coordinateLagrange_coordinateShift {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (j : Fin d) (k : Fin (d + 2)) (x : ℝ) :
    HasDerivAt (fun s =>
      (coordinateLagrangePolynomial A B (coordinateShift u.1 j s) k).eval x)
      ((coordinateLagrangePartialPolynomial A B u.1 j k).eval x) 0 := by
  let fac : Fin (d + 2) → ℝ → ℝ := fun i s =>
    coordinateLagrangeFactorValue A B (coordinateShift u.1 j s) k i x
  have hprod := HasDerivAt.finsetProd (x := (0 : ℝ))
    (u := Finset.univ.erase k) (f := fac)
    (f' := fun i =>
      (coordinateLagrangeFactorPartialPolynomial A B u.1 j k i).eval x)
    (fun i hi => hasDerivAt_coordinateLagrangeFactor_coordinateShift
      hAB u j (Finset.mem_erase.mp hi).1.symm x)
  convert hprod using 1
  · funext s
    rw [coordinateLagrangePolynomial_eval_eq_prod_factor]
    simp [fac]
  · simp only [coordinateLagrangePartialPolynomial,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      fac, coordinateLagrangeFactorPolynomial_eval, smul_eq_mul,
      coordinateShift_zero]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma hasDerivAt_finset_sum_scalar {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (x := x) (c := (0 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      convert (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi]))) using 1

lemma hasDerivAt_coordinateGapValue_coordinateShift {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) (x : ℝ) :
    HasDerivAt (fun s => coordinateGapValue A B
      (coordinateShift u.1 j s) g x)
      ((coordinateGapPartialPolynomial A B u.1 g j).eval x) 0 := by
  rw [show (fun s => coordinateGapValue A B
      (coordinateShift u.1 j s) g x) =
      fun s => ∑ k : Fin (d + 2), gapCoefficient g k *
        (coordinateLagrangePolynomial A B
          (coordinateShift u.1 j s) k).eval x by
    funext s
    simp only [coordinateGapValue, coordinateGapPolynomial,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]]
  have hsum := hasDerivAt_finset_sum_scalar (s := Finset.univ)
    (f := fun k s => gapCoefficient g k *
      (coordinateLagrangePolynomial A B
        (coordinateShift u.1 j s) k).eval x)
    (f' := fun k => gapCoefficient g k *
      (coordinateLagrangePartialPolynomial A B u.1 j k).eval x)
    (fun k _ => (hasDerivAt_coordinateLagrange_coordinateShift
      hAB u j k x).const_mul (gapCoefficient g k))
  convert hsum using 1
  simp only [coordinateGapPartialPolynomial,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

private lemma fderiv_apply_inl_direction_eq_of_hasDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {u v : E} {x c : ℝ}
    (hf : DifferentiableAt ℝ f (u, x))
    (hv : HasFDerivAt (fun s : ℝ => u + s • v)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 0)
    (hx : HasDerivAt (fun s : ℝ => f (u + s • v, x)) c 0) :
    fderiv ℝ f (u, x) (v, 0) = c := by
  have hcurve : HasFDerivAt (fun s : ℝ => (u + s • v, x))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).prod
        (0 : ℝ →L[ℝ] ℝ)) 0 :=
    hv.prodMk (hasFDerivAt_const (x := (0 : ℝ)) (c := x))
  have hfbase : HasFDerivAt f (fderiv ℝ f (u, x))
      (u + (0 : ℝ) • v, x) := by
    simpa using hf.hasFDerivAt
  have hcomp := hfbase.comp 0 hcurve
  have hvalue := hcomp.unique (by
    simpa only [Function.comp_apply] using! hx)
  have happly := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hvalue
  simpa using happly

lemma coordinateGapValueMap_fderiv_horizontal_explicit {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) (x : ℝ) :
    fderiv ℝ (coordinateGapValueMap A B g) (u.1, x)
        (coordinateDirection j, 0) =
      (coordinateGapPartialPolynomial A B u.1 g j).eval x := by
  apply fderiv_apply_inl_direction_eq_of_hasDeriv
    (differentiableAt_coordinateGapValueMap hAB u g x)
  · simpa only [coordinateShift] using! hasFDerivAt_coordinateShift u.1 j
  · simpa only [coordinateGapValueMap, coordinateShift] using!
      hasDerivAt_coordinateGapValue_coordinateShift hAB u g j x

/-! ### Identification of the moving-node derivative -/

lemma eventually_coordinateShift_mem_endpointNodeSpace {d : ℕ}
    {A B : ℝ}
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B}) (j : Fin d) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      coordinateShift u.1 j s ∈ endpointNodeSpace d A B := by
  have hmem : endpointNodeSpace d A B ∈ 𝓝 (coordinateShift u.1 j 0) := by
    simpa using (isOpen_endpointNodeSpace d A B).mem_nhds u.2
  exact (hasFDerivAt_coordinateShift u.1 j).continuousAt.eventually hmem

lemma eventually_coordinateGapValue_shift_at_node {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) (k : Fin (d + 2)) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      coordinateGapValue A B (coordinateShift u.1 j s) g
        (endpointPoint A B (coordinateShift u.1 j s) k) =
          gapCoefficient g k := by
  filter_upwards [eventually_coordinateShift_mem_endpointNodeSpace u j] with s hs
  let v : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B} :=
    ⟨coordinateShift u.1 j s, hs⟩
  rw [coordinateGapValue_eq hAB v]
  exact gapPolynomial_eval_node
    (endpointArrayOfInterior hAB v).toOrderedNodes g k

/-- The directional derivative polynomial has the values forced by
differentiating the interpolation equations: it vanishes at every stationary
node and equals `-F'_g(t_j)` at the moving node. -/
lemma coordinateGapPartialPolynomial_eval_node {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) (k : Fin (d + 2)) :
    (coordinateGapPartialPolynomial A B u.1 g j).eval
        (endpointPoint A B u.1 k) =
      -(coordinateNodeVelocity j k) *
        (coordinateGapPolynomial A B u.1 g).derivative.eval
          (endpointPoint A B u.1 k) := by
  let t : ℝ := endpointPoint A B u.1 k
  let L := fderiv ℝ (coordinateGapValueMap A B g) (u.1, t)
  have hdiff := differentiableAt_coordinateGapValueMap hAB u g t
  have hpoint := hasDerivAt_endpointPoint_coordinateShift A B u.1 j k
  have hcurve : HasFDerivAt
      (fun s : ℝ => (coordinateShift u.1 j s,
        endpointPoint A B (coordinateShift u.1 j s) k))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (coordinateDirection j)).prod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (coordinateNodeVelocity j k))) 0 :=
    (hasFDerivAt_coordinateShift u.1 j).prodMk hpoint.hasFDerivAt
  have hbase : (coordinateShift u.1 j 0,
      endpointPoint A B (coordinateShift u.1 j 0) k) = (u.1, t) := by
    simp [t]
  have hFbase : HasFDerivAt (coordinateGapValueMap A B g) L
      (coordinateShift u.1 j 0,
        endpointPoint A B (coordinateShift u.1 j 0) k) := by
    rw [hbase]
    exact hdiff.hasFDerivAt
  have hcomp := hFbase.comp 0 hcurve
  have hevent :
      (fun s => coordinateGapValueMap A B g
        (coordinateShift u.1 j s,
          endpointPoint A B (coordinateShift u.1 j s) k)) =ᶠ[𝓝 0]
      (fun _ => gapCoefficient g k) := by
    simpa only [coordinateGapValueMap] using!
      eventually_coordinateGapValue_shift_at_node hAB u g j k
  have hzero : HasFDerivAt
      (fun s => coordinateGapValueMap A B g
        (coordinateShift u.1 j s,
          endpointPoint A B (coordinateShift u.1 j s) k))
      (0 : ℝ →L[ℝ] ℝ) 0 := by
    exact (hasFDerivAt_const (x := (0 : ℝ))
      (c := gapCoefficient g k)).congr_of_eventuallyEq hevent
  have hmaps := hcomp.unique hzero
  have happly := congrArg (fun M : ℝ →L[ℝ] ℝ => M 1) hmaps
  have hhorizontal := coordinateGapValueMap_fderiv_horizontal_explicit
    hAB u g j t
  have hverticalMap := coordinateGapValueMap_fderiv_vertical hAB u g t
  have hvertical := congrArg (fun M : ℝ →L[ℝ] ℝ =>
    M (coordinateNodeVelocity j k)) hverticalMap
  change L (coordinateDirection j, 0) =
      (coordinateGapPartialPolynomial A B u.1 g j).eval t at hhorizontal
  change L (0, coordinateNodeVelocity j k) =
      coordinateNodeVelocity j k *
        coordinateCriticalValue A B u.1 g t at hvertical
  have hsplit : L (coordinateDirection j, coordinateNodeVelocity j k) =
      L (coordinateDirection j, 0) +
        L (0, coordinateNodeVelocity j k) := by
    calc
      L (coordinateDirection j, coordinateNodeVelocity j k) =
          L ((coordinateDirection j, 0) +
            (0, coordinateNodeVelocity j k)) := by congr <;> simp
      _ = _ := map_add L _ _
  have happly' : L (coordinateDirection j, coordinateNodeVelocity j k) = 0 := by
    simpa using happly
  rw [hsplit, hhorizontal, hvertical] at happly'
  rw [coordinateCriticalValue] at happly'
  change (coordinateGapPartialPolynomial A B u.1 g j).eval t =
    -(coordinateNodeVelocity j k) *
      (coordinateGapPolynomial A B u.1 g).derivative.eval t
  linarith

lemma degree_coordinateLagrangeFactorPolynomial_le_one {d : ℕ}
    (A B : ℝ) (u : Fin d → ℝ) (k i : Fin (d + 2)) :
    (coordinateLagrangeFactorPolynomial A B u k i).degree ≤ 1 := by
  unfold coordinateLagrangeFactorPolynomial
  have hc : (C (endpointPoint A B u k - endpointPoint A B u i)⁻¹ :
      ℝ[X]).degree ≤ 0 := degree_C_le
  exact (degree_mul_le _ _).trans <| by
    simpa using add_le_add
      (degree_X_sub_C_le (R := ℝ) (endpointPoint A B u i)) hc

lemma degree_coordinateLagrangeFactorPartialPolynomial_le_one {d : ℕ}
    (A B : ℝ) (u : Fin d → ℝ) (j : Fin d)
    (k i : Fin (d + 2)) :
    (coordinateLagrangeFactorPartialPolynomial A B u j k i).degree ≤ 1 := by
  unfold coordinateLagrangeFactorPartialPolynomial
  apply (degree_mul_le _ _).trans
  have hcvel : (C (coordinateNodeVelocity j k -
      coordinateNodeVelocity j i) : ℝ[X]).degree ≤ 0 := degree_C_le
  have hmul : ((X - C (endpointPoint A B u i)) *
      C (coordinateNodeVelocity j k - coordinateNodeVelocity j i)).degree ≤ 1 :=
    (degree_mul_le _ _).trans <| by
      simpa using add_le_add
        (degree_X_sub_C_le (R := ℝ) (endpointPoint A B u i)) hcvel
  have hcfirst : (C (-(coordinateNodeVelocity j i) *
      (endpointPoint A B u k - endpointPoint A B u i)) : ℝ[X]).degree ≤ 0 :=
    degree_C_le
  have hsub : (C (-(coordinateNodeVelocity j i) *
        (endpointPoint A B u k - endpointPoint A B u i)) -
      (X - C (endpointPoint A B u i)) *
        C (coordinateNodeVelocity j k - coordinateNodeVelocity j i)).degree ≤ 1 :=
    (degree_sub_le _ _).trans <| by
      exact max_le (hcfirst.trans (by simp)) hmul
  have hclast :
      (C (((endpointPoint A B u k - endpointPoint A B u i) ^ 2)⁻¹) :
        ℝ[X]).degree ≤ 0 := degree_C_le
  simpa using add_le_add hsub hclast

lemma degree_coordinateLagrangePartialPolynomial_le {d : ℕ}
    (A B : ℝ) (u : Fin d → ℝ) (j : Fin d) (k : Fin (d + 2)) :
    (coordinateLagrangePartialPolynomial A B u j k).degree ≤
      (d + 1 : ℕ) := by
  classical
  unfold coordinateLagrangePartialPolynomial
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro i hi
  apply (degree_mul_le _ _).trans
  have hcard : ((Finset.univ.erase k).erase i).card = d := by
    rw [Finset.card_erase_of_mem hi,
      Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hprod :
      (∏ m ∈ (Finset.univ.erase k).erase i,
        coordinateLagrangeFactorPolynomial A B u k m).degree ≤ (d : ℕ) := by
    apply (degree_prod_le _ _).trans
    calc
      (∑ m ∈ (Finset.univ.erase k).erase i,
          (coordinateLagrangeFactorPolynomial A B u k m).degree) ≤
          ∑ _m ∈ (Finset.univ.erase k).erase i, (1 : WithBot ℕ) :=
        Finset.sum_le_sum fun m _ =>
          degree_coordinateLagrangeFactorPolynomial_le_one A B u k m
      _ = (d : ℕ) := by simp [hcard]
  simpa [Nat.cast_add, Nat.cast_one, add_comm] using
    add_le_add
      (degree_coordinateLagrangeFactorPartialPolynomial_le_one A B u j k i)
      hprod

lemma degree_coordinateGapPartialPolynomial_lt {d : ℕ} (A B : ℝ)
    (u : Fin d → ℝ) (g : Fin (d + 1)) (j : Fin d) :
    (coordinateGapPartialPolynomial A B u g j).degree < (d + 2 : ℕ) := by
  classical
  unfold coordinateGapPartialPolynomial
  have hle : (∑ k : Fin (d + 2), C (gapCoefficient g k) *
      coordinateLagrangePartialPolynomial A B u j k).degree ≤
      (d + 1 : ℕ) := by
    apply (degree_sum_le _ _).trans
    apply Finset.sup_le
    intro k _
    apply (degree_mul_le _ _).trans
    have hc : (C (gapCoefficient g k) : ℝ[X]).degree ≤ 0 := degree_C_le
    simpa using add_le_add hc
      (degree_coordinateLagrangePartialPolynomial_le A B u j k)
  exact hle.trans_lt (by
    rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    omega)

/-- The moving-node derivative is the source sensitivity polynomial
`-F'_g(t_j) l_j`.  The proof uses its derived nodal values and the degree
budget, rather than assuming the formula. -/
lemma coordinateGapPartialPolynomial_eq_sourceSensitivity {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) :
    coordinateGapPartialPolynomial A B u.1 g j =
      C (-(coordinateGapPolynomial A B u.1 g).derivative.eval
        (endpointPoint A B u.1 (interiorNodeIndex j))) *
        coordinateLagrangePolynomial A B u.1 (interiorNodeIndex j) := by
  classical
  let rhs : ℝ[X] :=
    C (-(coordinateGapPolynomial A B u.1 g).derivative.eval
      (endpointPoint A B u.1 (interiorNodeIndex j))) *
      coordinateLagrangePolynomial A B u.1 (interiorNodeIndex j)
  have hdegLeft : (coordinateGapPartialPolynomial A B u.1 g j).degree <
      ((Finset.univ : Finset (Fin (d + 2))).card : ℕ) := by
    simpa using degree_coordinateGapPartialPolynomial_lt A B u.1 g j
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (endpointPoint_strictMono hAB.2.1 u.2).injective.injOn hdegLeft
  · have hbasis := Lagrange.degree_basis
      (s := Finset.univ) (v := (endpointArrayOfInterior hAB u).point)
      (endpointArrayOfInterior hAB u).injective.injOn
      (Finset.mem_univ (interiorNodeIndex j))
    have hcoord : (coordinateLagrangePolynomial A B u.1
        (interiorNodeIndex j)).degree = (d + 1 : ℕ) := by
      rw [coordinateLagrangePolynomial_eq hAB u, lagrangeBasis]
      simpa using hbasis
    have hright : rhs.degree < (d + 2 : ℕ) := by
      unfold rhs
      apply (degree_mul_le _ _).trans_lt
      have hc : (C (-(coordinateGapPolynomial A B u.1 g).derivative.eval
          (endpointPoint A B u.1 (interiorNodeIndex j))) : ℝ[X]).degree ≤ 0 :=
        degree_C_le
      calc
        (C (-(coordinateGapPolynomial A B u.1 g).derivative.eval
              (endpointPoint A B u.1 (interiorNodeIndex j)))).degree +
            (coordinateLagrangePolynomial A B u.1
              (interiorNodeIndex j)).degree ≤
            0 + (d + 1 : ℕ) := add_le_add hc hcoord.le
        _ < (d + 2 : ℕ) := by
          rw [zero_add, Nat.cast_withBot, Nat.cast_withBot,
            WithBot.coe_lt_coe]
          omega
    simpa only [Finset.card_univ, Fintype.card_fin] using hright
  · intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      coordinateGapPartialPolynomial_eval_node hAB u g j k]
    by_cases hk : k = interiorNodeIndex j
    · subst k
      simp only [coordinateNodeVelocity]
      rw [coordinateLagrangePolynomial_eq hAB u]
      change _ = _ *
        (lagrangeBasis (endpointArrayOfInterior hAB u).toNodeFamily
          (interiorNodeIndex j)).eval
            ((endpointArrayOfInterior hAB u).point (interiorNodeIndex j))
      rw [lagrangeBasis_eval_self, mul_one]
      norm_num
    · rw [show coordinateNodeVelocity j k = 0 by
        simp [coordinateNodeVelocity, hk]]
      simp only [neg_zero, zero_mul]
      rw [coordinateLagrangePolynomial_eq hAB u]
      have heval :
          (lagrangeBasis (endpointArrayOfInterior hAB u).toNodeFamily
            (interiorNodeIndex j)).eval
              ((endpointArrayOfInterior hAB u).point k) = 0 :=
        lagrangeBasis_eval_of_ne _ hk
      change 0 = _ *
        (lagrangeBasis (endpointArrayOfInterior hAB u).toNodeFamily
          (interiorNodeIndex j)).eval
            ((endpointArrayOfInterior hAB u).point k)
      rw [heval, mul_zero]

lemma coordinateGapValueMap_fderiv_horizontal_source {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (j : Fin d) (x : ℝ) :
    fderiv ℝ (coordinateGapValueMap A B g) (u.1, x)
        (coordinateDirection j, 0) =
      -(coordinateGapPolynomial A B u.1 g).derivative.eval
          (endpointPoint A B u.1 (interiorNodeIndex j)) *
        (coordinateLagrangePolynomial A B u.1
          (interiorNodeIndex j)).eval x := by
  rw [coordinateGapValueMap_fderiv_horizontal_explicit hAB u g j x,
    coordinateGapPartialPolynomial_eq_sourceSensitivity hAB u g j,
    Polynomial.eval_mul, Polynomial.eval_C]

/-! ### The concrete derivative package and unconditional height Jacobian -/

/-- The formerly abstract coordinate derivative package, now constructed
from the finite product and interpolation calculations above. -/
def concreteGapCoordinateDerivativesAt {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) : GapCoordinateDerivativesAt hAB u g where
  criticalDifferential := fderiv ℝ (coordinateCriticalMap A B g)
    (u.1, coordinateGapArgmax hAB u g)
  valueDifferential := fderiv ℝ (coordinateGapValueMap A B g)
    (u.1, coordinateGapArgmax hAB u g)
  hasFDerivAt_critical :=
    ((contDiffAt_coordinateCriticalMap hAB u g
      (coordinateGapArgmax hAB u g) 1).differentiableAt
        (by norm_num)).hasFDerivAt
  contDiffAt_critical :=
    contDiffAt_coordinateCriticalMap hAB u g
      (coordinateGapArgmax hAB u g) 1
  critical_vertical := by
    rw [coordinateCriticalMap_fderiv_vertical hAB u g
      (coordinateGapArgmax hAB u g)]
    rw [coordinateGapPolynomial_eq hAB u]
    rfl
  hasFDerivAt_value :=
    (differentiableAt_coordinateGapValueMap hAB u g
      (coordinateGapArgmax hAB u g)).hasFDerivAt
  value_vertical := by
    rw [coordinateGapValueMap_fderiv_vertical hAB u g
      (coordinateGapArgmax hAB u g)]
    have hcrit : coordinateCriticalValue A B u.1 g
        (coordinateGapArgmax hAB u g) = 0 := by
      by_cases hd : d = 0
      · subst d
        exact coordinateCriticalValue_zero_dim hAB u g _
      · exact coordinateCriticalMap_eq_zero hAB u
          (Nat.one_le_iff_ne_zero.mpr hd) g
    rw [hcrit]
    ext
    simp
  value_horizontal_sensitivity := by
    intro j
    change fderiv ℝ (coordinateGapValueMap A B g)
      (u.1, coordinateGapArgmax hAB u g) (Pi.single j 1, 0) = _
    rw [show Pi.single j 1 = coordinateDirection j by rfl,
      coordinateGapValueMap_fderiv_horizontal_source hAB u g j
        (coordinateGapArgmax hAB u g)]
    rw [coordinateGapPolynomial_eq hAB u,
      coordinateLagrangePolynomial_eq hAB u, lagrangeBasis_eval]
    rfl

/-- Canonical ambient extension of the genuine compact gap height.  On the
open simplex it is definitionally the compact height, while its off-simplex
values merely provide a total domain for Fréchet differentiation. -/
def canonicalExtendedCoordinateGapHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) : (Fin d → ℝ) → ℝ :=
  extendedCoordinateGapHeight hAB u hd g
    (concreteGapCoordinateDerivativesAt hAB u g)

/-- Unconditional differentiability of a local ambient extension of the
coordinate gap height. -/
theorem hasFDerivAt_canonicalExtendedCoordinateGapHeight {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) :
    HasFDerivAt (canonicalExtendedCoordinateGapHeight hAB u hd g)
      ((concreteGapCoordinateDerivativesAt hAB u g).valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) u.1 :=
  hasFDerivAt_extendedCoordinateGapHeight hAB u hd g
    (concreteGapCoordinateDerivativesAt hAB u g)

/-- Unconditional Jacobian-entry formula for genuine coordinate gap heights.
The right-hand side is the already-factored quotient-evaluation model. -/
theorem canonicalCoordinateGapHeight_fderiv_basis_eq_model {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) (j : Fin d) :
    fderiv ℝ (canonicalExtendedCoordinateGapHeight hAB u hd g) u.1
        (Pi.single j 1) =
      gapHeightJacobianModel (endpointArrayOfInterior hAB u) g j := by
  rw [(hasFDerivAt_canonicalExtendedCoordinateGapHeight hAB u hd g).fderiv]
  exact ((concreteGapCoordinateDerivativesAt hAB u g).value_horizontal_sensitivity
    j).trans
      (gapHeightJacobianModel_apply_eq
        (endpointArrayOfInterior hAB u) g j).symm

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Minors.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Maximal quotient-evaluation minors

This file formalizes the last, genuinely linear-algebraic step in Lemma 2 of
de Boor--Pinkus.  The checkerboard signs of the critical quotients are not by
themselves a nonsingularity theorem.  The additional input used here is that
all quotient polynomials have degree at most `d - 1`: the source's alternating
sign construction would otherwise produce `d` distinct real zeros.
-/

namespace DeBoorPinkus

open _root_.Polynomial
noncomputable section

/-! ## The alternating-zero-count kernel -/

/-- A polynomial of degree strictly below `d` cannot change sign across all
`d` consecutive intervals cut out by `d+1` strictly ordered points. -/
private theorem eq_zero_of_eval_mul_next_neg {d : ℕ} (p : ℝ[X])
    (τ : Fin (d + 1) → ℝ) (hτ : StrictMono τ)
    (hdegree : p.natDegree < d)
    (hsign : ∀ j : Fin d,
      p.eval (τ j.castSucc) * p.eval (τ j.succ) < 0) :
    p = 0 := by
  classical
  have hexists (j : Fin d) :
      ∃ x ∈ Set.Ioo (τ j.castSucc) (τ j.succ), p.eval x = 0 := by
    have hab : τ j.castSucc ≤ τ j.succ :=
      (hτ Fin.castSucc_lt_succ).le
    have hcont : ContinuousOn (fun x => p.eval x)
        (Set.Icc (τ j.castSucc) (τ j.succ)) :=
      p.continuous.continuousOn
    rcases mul_neg_iff.mp (hsign j) with hj | hj
    · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval (τ j.succ))
          (p.eval (τ j.castSucc)) := ⟨hj.2, hj.1⟩
      exact intermediate_value_Ioo' hab hcont hz
    · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval (τ j.castSucc))
          (p.eval (τ j.succ)) := hj
      exact intermediate_value_Ioo hab hcont hz
  let r : Fin d → ℝ := fun j => Classical.choose (hexists j)
  have hr_mem (j : Fin d) : r j ∈ Set.Ioo (τ j.castSucc) (τ j.succ) :=
    (Classical.choose_spec (hexists j)).1
  have hr_eval (j : Fin d) : p.eval (r j) = 0 :=
    (Classical.choose_spec (hexists j)).2
  have hr_strictMono : StrictMono r := by
    intro i j hij
    have hij' : i.val + 1 ≤ j.val := by omega
    have hmiddle : τ i.succ ≤ τ j.castSucc := by
      apply hτ.monotone
      exact Fin.le_iff_val_le_val.mpr (by simpa using hij')
    exact ((hr_mem i).2.trans_le hmiddle).trans (hr_mem j).1
  let s : Finset ℝ := Finset.univ.image r
  have hs_card : s.card = d := by
    rw [Finset.card_image_of_injective _ hr_strictMono.injective,
      Finset.card_univ, Fintype.card_fin]
  apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero s
  · rw [hs_card]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr hdegree)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _hj, rfl⟩
    exact hr_eval j

/-! ## Signs of ordered nodal products -/

private lemma sq_negOnePow_v1 (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> norm_num

private lemma ordered_gap_nodalProduct_sign {n : ℕ} (t : Fin n → ℝ)
    (ht : StrictMono t) (g : Fin (n - 1)) {x : ℝ}
    (hx : t (gapLeftIndex g) < x ∧ x < t (gapRightIndex g)) :
    0 < (-1 : ℝ) ^ (n - 1 - g.val) * ∏ k : Fin n, (x - t k) := by
  classical
  let L : Finset (Fin n) := Finset.Iic (gapLeftIndex g)
  let U : Finset (Fin n) := Finset.Ioi (gapLeftIndex g)
  have hdis : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro k hkL hkU
    have hkle : k ≤ gapLeftIndex g := by simpa [L] using hkL
    have hgk : gapLeftIndex g < k := by simpa [U] using hkU
    exact (not_lt_of_ge hkle) hgk
  have hunion : L ∪ U = Finset.univ := by
    ext k
    simp only [L, U, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi,
      Finset.mem_univ, iff_true]
    exact le_or_gt k (gapLeftIndex g)
  have hleft : 0 < ∏ k ∈ L, (x - t k) := by
    apply Finset.prod_pos
    intro k hk
    have hkle : k ≤ gapLeftIndex g := by simpa [L] using hk
    exact sub_pos.mpr ((ht.monotone hkle).trans_lt hx.1)
  have hright : 0 < ∏ k ∈ U, (t k - x) := by
    apply Finset.prod_pos
    intro k hk
    have hgk : gapLeftIndex g < k := by simpa [U] using hk
    have hright_le : gapRightIndex g ≤ k := by
      apply Fin.le_iff_val_le_val.mpr
      change g.val + 1 ≤ k.val
      change g.val < k.val at hgk
      omega
    exact sub_pos.mpr (hx.2.trans_le (ht.monotone hright_le))
  have hprod : (∏ k : Fin n, (x - t k)) =
      (∏ k ∈ L, (x - t k)) * ∏ k ∈ U, (x - t k) := by
    rw [← Finset.prod_union hdis, hunion]
  have hright_sign : (∏ k ∈ U, (x - t k)) =
      (-1 : ℝ) ^ U.card * ∏ k ∈ U, (t k - x) := by
    simpa only [neg_sub] using
      (Finset.prod_neg (s := U) (fun k => t k - x))
  have hcard : U.card = n - 1 - g.val := by
    simp [U, gapLeftIndex_val]
  let s : ℝ := (-1 : ℝ) ^ (n - 1 - g.val)
  have hs : s ^ 2 = 1 := sq_negOnePow_v1 (n - 1 - g.val)
  have hboth : 0 <
      (∏ k ∈ L, (x - t k)) * ∏ k ∈ U, (t k - x) :=
    mul_pos hleft hright
  rw [hprod, hright_sign, hcard]
  change 0 < s * ((∏ k ∈ L, (x - t k)) *
    (s * ∏ k ∈ U, (t k - x)))
  rw [show s * ((∏ k ∈ L, (x - t k)) *
      (s * ∏ k ∈ U, (t k - x))) =
      (∏ k ∈ L, (x - t k)) * ∏ k ∈ U, (t k - x) by
    calc
      s * ((∏ k ∈ L, (x - t k)) *
          (s * ∏ k ∈ U, (t k - x))) =
          s ^ 2 * ((∏ k ∈ L, (x - t k)) *
            ∏ k ∈ U, (t k - x)) := by ring
      _ = _ := by rw [hs, one_mul]]
  exact hboth

private lemma ordered_basisDenominator_sign {n : ℕ} (t : Fin n → ℝ)
    (ht : StrictMono t) (r : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - r.val) *
      ∏ k ∈ Finset.univ.erase r, (t r - t k) := by
  classical
  let L : Finset (Fin n) := Finset.Iio r
  let U : Finset (Fin n) := Finset.Ioi r
  have hdis : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro k hkL hkU
    have hkr : k < r := by simpa [L] using hkL
    have hrk : r < k := by simpa [U] using hkU
    exact (not_lt_of_ge hkr.le) hrk
  have hunion : L ∪ U = Finset.univ.erase r := by
    ext k
    simp only [L, U, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      rcases h with h | h
      · exact ne_of_lt h
      · exact ne_of_gt h
    · intro h
      exact lt_or_gt_of_ne h
  have hleft : 0 < ∏ k ∈ L, (t r - t k) := by
    apply Finset.prod_pos
    intro k hk
    exact sub_pos.mpr (ht (by simpa [L] using hk))
  have hright : 0 < ∏ k ∈ U, (t k - t r) := by
    apply Finset.prod_pos
    intro k hk
    exact sub_pos.mpr (ht (by simpa [U] using hk))
  have hprod : (∏ k ∈ Finset.univ.erase r, (t r - t k)) =
      (∏ k ∈ L, (t r - t k)) * ∏ k ∈ U, (t r - t k) := by
    rw [← Finset.prod_union hdis, hunion]
  have hright_sign : (∏ k ∈ U, (t r - t k)) =
      (-1 : ℝ) ^ U.card * ∏ k ∈ U, (t k - t r) := by
    simpa only [neg_sub] using
      (Finset.prod_neg (s := U) (fun k => t k - t r))
  have hcard : U.card = n - 1 - r.val := by simp [U]
  let s : ℝ := (-1 : ℝ) ^ (n - 1 - r.val)
  have hs : s ^ 2 = 1 := sq_negOnePow_v1 (n - 1 - r.val)
  have hboth : 0 <
      (∏ k ∈ L, (t r - t k)) * ∏ k ∈ U, (t k - t r) :=
    mul_pos hleft hright
  rw [hprod, hright_sign, hcard]
  change 0 < s * ((∏ k ∈ L, (t r - t k)) *
    (s * ∏ k ∈ U, (t k - t r)))
  rw [show s * ((∏ k ∈ L, (t r - t k)) *
      (s * ∏ k ∈ U, (t k - t r))) =
      (∏ k ∈ L, (t r - t k)) * ∏ k ∈ U, (t k - t r) by
    calc
      s * ((∏ k ∈ L, (t r - t k)) *
          (s * ∏ k ∈ U, (t k - t r))) =
          s ^ 2 * ((∏ k ∈ L, (t r - t k)) *
            ∏ k ∈ U, (t k - t r)) := by ring
      _ = _ := by rw [hs, one_mul]]
  exact hboth

private lemma endpointPoint_eq_endpointArray_point {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (k : Fin (d + 2)) :
    endpointPoint A B nodes.interior k = nodes.point k := by
  let u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} :=
    ⟨nodes.interior, nodes.interior_mem_endpointNodeSpace⟩
  have harr := endpointArrayOfInterior_interior nodes.admissibleInterval nodes
  have hpoint := congrArg (fun z : EndpointArray d A B => z.point k) harr
  exact hpoint

/-- Exact row-factor sign: the nodal product at the `g`th gap maximum has
one negative factor for every node strictly to the right of that gap. -/
theorem gapJacobianRowFactor_parity_pos {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (g : Fin (d + 1)) :
    0 < (-1 : ℝ) ^ (d + 1 - g.val) * gapJacobianRowFactor nodes g := by
  rw [gapJacobianRowFactor, coordinateNodalValue]
  simp_rw [endpointPoint_eq_endpointArray_point nodes]
  have h := ordered_gap_nodalProduct_sign nodes.point nodes.strictMono g
    (gapArgmax_mem_openGap nodes.toOrderedNodes (by omega) g)
  simpa using h

/-- Exact column-factor sign.  The denominator at interior node `j` has one
negative factor for every node to its right, namely `d-j` factors; inversion
preserves that sign. -/
theorem gapJacobianColumnFactor_parity_pos {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (j : Fin d) :
    0 < (-1 : ℝ) ^ (d - j.val) * gapJacobianColumnFactor nodes j := by
  have hden := ordered_basisDenominator_sign nodes.point nodes.strictMono
    (interiorNodeIndex j)
  have hden' : 0 < (-1 : ℝ) ^ (d - j.val) *
      coordinateBasisDenominator A B nodes.interior j := by
    rw [coordinateBasisDenominator]
    simp_rw [endpointPoint_eq_endpointArray_point nodes]
    have hexp : d + 2 - 1 - (interiorNodeIndex j).val = d - j.val := by
      simp only [interiorNodeIndex_val]
      omega
    rw [hexp] at hden
    exact hden
  rw [gapJacobianColumnFactor]
  rcases neg_one_pow_eq_or ℝ (d - j.val) with hs | hs
  · rw [hs] at hden' ⊢
    simp only [one_mul] at hden' ⊢
    exact inv_pos.mpr hden'
  · rw [hs] at hden' ⊢
    simp only [neg_one_mul] at hden' ⊢
    have hneg : coordinateBasisDenominator A B nodes.interior j < 0 := by
      linarith
    exact neg_pos.mpr (inv_lt_zero.mpr hneg)

/-- The total sign contributed to a height-Jacobian minor by all retained row
factors and all column factors. -/
def heightMinorFactorParity (d : ℕ) (omitted : Fin (d + 1)) : ℝ :=
  (∏ i : Fin d, (-1 : ℝ) ^ (d + 1 - (omitted.succAbove i).val)) *
    ∏ j : Fin d, (-1 : ℝ) ^ (d - j.val)

/-- The explicit row/column factor parity collapses to the ordinary
row-deletion parity `(-1)^omitted`.  Pairing the retained row indexed by
`omitted.succAbove i` with column `i` makes each factor `-1` exactly for
`i < omitted`. -/
lemma heightMinorFactorParity_eq_negOnePow (d : ℕ)
    (omitted : Fin (d + 1)) :
    heightMinorFactorParity d omitted = (-1 : ℝ) ^ omitted.val := by
  classical
  let S : Finset (Fin d) :=
    Finset.univ.filter fun i => i.castSucc < omitted
  have hcard : S.card = omitted.val := by
    calc
      S.card = (Finset.Iio omitted).card := by
        apply Finset.card_bij (fun i _hi => i.castSucc)
        · intro i hi
          simpa [S] using (Finset.mem_filter.mp hi).2
        · intro i _hi j _hj hij
          exact Fin.castSucc_inj.mp hij
        · intro k hk
          have hko : k < omitted := by simpa using hk
          let i : Fin d := ⟨k.val, by
            have ho : omitted.val ≤ d := by omega
            exact lt_of_lt_of_le (Fin.lt_def.mp hko) ho⟩
          refine ⟨i, ?_, ?_⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, by simpa [i] using hko⟩
          · ext
            rfl
      _ = omitted.val := Fin.card_Iio omitted
  rw [heightMinorFactorParity, ← Finset.prod_mul_distrib]
  calc
    (∏ i : Fin d,
        (-1 : ℝ) ^ (d + 1 - (omitted.succAbove i).val) *
          (-1 : ℝ) ^ (d - i.val)) =
        ∏ i : Fin d, if i.castSucc < omitted then (-1 : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro i _hi
      by_cases hio : i.castSucc < omitted
      · rw [ite_eq_left hio, Fin.succAbove_of_castSucc_lt omitted i hio]
        simp only [Fin.val_castSucc]
        have hexp : d + 1 - i.val = (d - i.val) + 1 := by omega
        rw [hexp, pow_succ]
        have hs := sq_negOnePow_v1 (d - i.val)
        nlinarith
      · have hoi : omitted ≤ i.castSucc := le_of_not_gt hio
        rw [ite_eq_right hio, Fin.succAbove_of_le_castSucc omitted i hoi]
        simp only [Fin.val_succ]
        have hexp : d + 1 - (i.val + 1) = d - i.val := by omega
        rw [hexp]
        simpa only [pow_two] using sq_negOnePow_v1 (d - i.val)
    _ = (-1 : ℝ) ^ S.card := by
      rw [← Finset.prod_filter (s := Finset.univ)
        (fun i : Fin d => i.castSucc < omitted) (fun _ => (-1 : ℝ))]
      change (∏ _i ∈ S, (-1 : ℝ)) = (-1 : ℝ) ^ S.card
      simp
    _ = (-1 : ℝ) ^ omitted.val := by rw [hcard]

/-! ## The source normalization and its sign table -/

/-- Row normalization used in the proof following source equations (6)--(7).
The first quotient is negated; every later quotient receives its alternating
row sign.  Consequently all normalized quotients are positive at `τ₀`. -/
def sourceQuotientNormalizer {m : ℕ} (i : Fin (m + 1)) : ℝ :=
  if i = 0 then -1 else (-1 : ℝ) ^ i.val

lemma sourceQuotientNormalizer_ne_zero {m : ℕ} (i : Fin (m + 1)) :
    sourceQuotientNormalizer i ≠ 0 := by
  rw [sourceQuotientNormalizer]
  split
  · norm_num
  · exact pow_ne_zero _ (by norm_num)

lemma sourceQuotientNormalizer_sq {m : ℕ} (i : Fin (m + 1)) :
    sourceQuotientNormalizer i ^ 2 = 1 := by
  rw [sourceQuotientNormalizer]
  split
  · norm_num
  · exact sq_negOnePow_v1 i.val

/-- The normalized critical quotient polynomial. -/
def sourceNormalizedQuotient {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (i : Fin (d + 1)) : ℝ[X] :=
  C (sourceQuotientNormalizer i) *
    gapDerivativeQuotient nodes.toOrderedNodes i

lemma natDegree_sourceNormalizedQuotient_le {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 2 ≤ d) (i : Fin (d + 1)) :
    (sourceNormalizedQuotient nodes i).natDegree ≤ d - 1 := by
  have hq := natDegree_gapDerivativeQuotient_le_sub_three
    (n := d + 2) nodes.toOrderedNodes (by omega) i
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)

lemma sourceNormalizedQuotient_eval_first_pos {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (i : Fin (d + 1)) :
    0 < (sourceNormalizedQuotient nodes i).eval
      (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) := by
  have htable := derivativeQuotientSignTable_of_three_le
    nodes.toOrderedNodes (by omega)
  by_cases hi : i = 0
  · subst i
    simpa [sourceNormalizedQuotient, sourceQuotientNormalizer]
      using neg_pos.mpr (htable.1 ⟨0, by omega⟩)
  · have h := htable.2 i ⟨0, by omega⟩ hi
    simpa [sourceNormalizedQuotient, sourceQuotientNormalizer, hi,
      Polynomial.eval_mul, Polynomial.eval_C] using h

lemma sourceNormalizedQuotient_first_eval_later_sign {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (hj : j ≠ 0) :
    0 < (-1 : ℝ) ^ (j.val + 1) *
      (sourceNormalizedQuotient nodes 0).eval
        (gapArgmax nodes.toOrderedNodes j) := by
  have htable := derivativeQuotientSignTable_of_three_le
    nodes.toOrderedNodes (by omega)
  have h := htable.2 ⟨0, by omega⟩ j hj.symm
  simpa [sourceNormalizedQuotient, sourceQuotientNormalizer,
    Polynomial.eval_mul, Polynomial.eval_C, pow_succ] using h

lemma sourceNormalizedQuotient_offDiagonal_eval_sign {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) (hd : 1 ≤ d)
    (i j : Fin (d + 1)) (hi : i ≠ 0) (hij : i ≠ j) :
    0 < (-1 : ℝ) ^ j.val *
      (sourceNormalizedQuotient nodes i).eval
        (gapArgmax nodes.toOrderedNodes j) := by
  have htable := derivativeQuotientSignTable_of_three_le
    nodes.toOrderedNodes (by omega)
  have h := htable.2 i j hij
  simpa [sourceNormalizedQuotient, sourceQuotientNormalizer, hi,
    Polynomial.eval_mul, Polynomial.eval_C, pow_add, mul_assoc,
    mul_left_comm, mul_comm] using h

/-! ## The de Boor--Pinkus sign-variation relation argument -/

private def negativeLaterIndices {d : ℕ} (a : Fin (d + 1) → ℝ) :
    Finset (Fin (d + 1)) :=
  (Finset.univ.erase 0).filter fun i => a i < 0

private def positiveLaterIndices {d : ℕ} (a : Fin (d + 1) → ℝ) :
    Finset (Fin (d + 1)) :=
  (Finset.univ.erase 0).filter fun i => 0 < a i

private lemma sum_eq_first_add_negative_add_positive {d : ℕ}
    (a v : Fin (d + 1) → ℝ) :
    (∑ i, a i * v i) =
      a 0 * v 0 +
        ∑ i ∈ negativeLaterIndices a, a i * v i +
          ∑ i ∈ positiveLaterIndices a, a i * v i := by
  classical
  let I : Finset (Fin (d + 1)) := Finset.univ.erase 0
  let N := negativeLaterIndices a
  let P := positiveLaterIndices a
  have hNsub : N ⊆ I := Finset.filter_subset _ _
  have hPsub : P ⊆ I := Finset.filter_subset _ _
  have hdis : Disjoint N P := by
    refine Finset.disjoint_left.mpr ?_
    intro i hiN hiP
    have hneg : a i < 0 := (Finset.mem_filter.mp hiN).2
    have hpos : 0 < a i := (Finset.mem_filter.mp hiP).2
    linarith
  have hcover :
      (∑ i ∈ N ∪ P, a i * v i) = ∑ i ∈ I, a i * v i := by
    apply Finset.sum_subset (Finset.union_subset hNsub hPsub)
    intro i hiI hiNP
    have hiN : i ∉ N := fun h => hiNP (Finset.mem_union_left P h)
    have hiP : i ∉ P := fun h => hiNP (Finset.mem_union_right N h)
    have hnneg : ¬a i < 0 := by
      intro h
      exact hiN (Finset.mem_filter.mpr ⟨hiI, h⟩)
    have hnpos : ¬0 < a i := by
      intro h
      exact hiP (Finset.mem_filter.mpr ⟨hiI, h⟩)
    have hai : a i = 0 := le_antisymm (le_of_not_gt hnpos) (le_of_not_gt hnneg)
    simp [hai]
  rw [Finset.sum_union hdis] at hcover
  have herase := Finset.sum_erase_add Finset.univ (fun i => a i * v i)
    (Finset.mem_univ (0 : Fin (d + 1)))
  change (∑ i ∈ I, a i * v i) + a 0 * v 0 = ∑ i, a i * v i at herase
  rw [← herase, ← hcover]
  dsimp only [N, P]
  ring

/-- In any nonzero polynomial relation among the normalized quotients, every
coefficient is nonzero.  This is the precise source conclusion needed for
all row-deleted families: a relation missing one row is therefore trivial. -/
theorem sourceNormalizedQuotient_relation_sign_pattern {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) (hd : 2 ≤ d)
    (a : Fin (d + 1) → ℝ)
    (hrel : (∑ i, C (a i) * sourceNormalizedQuotient nodes i) = 0)
    (ha : a ≠ 0) :
    (0 < a 0 ∧ ∀ i, i ≠ 0 → a i < 0) ∨
      (a 0 < 0 ∧ ∀ i, i ≠ 0 → 0 < a i) := by
  classical
  let orient : ℝ := if 0 ≤ a 0 then 1 else -1
  let b : Fin (d + 1) → ℝ := fun i => orient * a i
  have horient : orient = 1 ∨ orient = -1 := by
    dsimp [orient]
    split <;> simp
  have horient_ne : orient ≠ 0 := by
    rcases horient with h | h <;> rw [h] <;> norm_num
  have hbfirst : 0 ≤ b 0 := by
    dsimp [b, orient]
    split_ifs with h
    · simpa using h
    · have hlt : a 0 < 0 := lt_of_not_ge h
      simp only [neg_one_mul]
      exact neg_nonneg.mpr hlt.le
  have hbne : b ≠ 0 := by
    intro hb
    apply ha
    funext i
    have hi := congrFun hb i
    dsimp [b] at hi
    exact (mul_eq_zero.mp hi).resolve_left horient_ne
  have hbrel : (∑ i, C (b i) * sourceNormalizedQuotient nodes i) = 0 := by
    calc
      (∑ i, C (b i) * sourceNormalizedQuotient nodes i) =
          C orient * (∑ i, C (a i) * sourceNormalizedQuotient nodes i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            simp only [b, map_mul]
            ring
      _ = 0 := by rw [hrel, mul_zero]
  have hbrel_eval (x : ℝ) :
      (∑ i, b i * (sourceNormalizedQuotient nodes i).eval x) = 0 := by
    have h := congrArg (Polynomial.eval x) hbrel
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_zero] using h
  let N := negativeLaterIndices b
  let P := positiveLaterIndices b
  have hN : N.Nonempty := by
    by_contra hNempty
    rw [Finset.not_nonempty_iff_eq_empty] at hNempty
    have hbnonneg (i : Fin (d + 1)) : 0 ≤ b i := by
      by_cases hi : i = 0
      · simpa [hi] using hbfirst
      · apply le_of_not_gt
        intro hneg
        have hiN : i ∈ N := by
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hneg⟩
        rw [hNempty] at hiN
        simp at hiN
    obtain ⟨i, hbi⟩ := Function.ne_iff.mp hbne
    have hbipos : 0 < b i := lt_of_le_of_ne (hbnonneg i) (Ne.symm hbi)
    have hterm_nonneg (k : Fin (d + 1)) :
        0 ≤ b k * (sourceNormalizedQuotient nodes k).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) :=
      mul_nonneg (hbnonneg k)
        (sourceNormalizedQuotient_eval_first_pos nodes (by omega) k).le
    have hterm_pos :
        0 < b i * (sourceNormalizedQuotient nodes i).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) :=
      mul_pos hbipos
        (sourceNormalizedQuotient_eval_first_pos nodes (by omega) i)
    have hsumpos : 0 <
        ∑ k, b k * (sourceNormalizedQuotient nodes k).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) := by
      rw [Finset.sum_pos_iff_of_nonneg (fun k _hk => hterm_nonneg k)]
      exact ⟨i, Finset.mem_univ i, hterm_pos⟩
    rw [hbrel_eval] at hsumpos
    exact (lt_irrefl 0) hsumpos
  -- The source's auxiliary polynomial: first row plus all negatively
  -- weighted later rows.
  let f : ℝ[X] := C (b 0) * sourceNormalizedQuotient nodes 0 +
    ∑ i ∈ N, C (b i) * sourceNormalizedQuotient nodes i
  have hf_eval (x : ℝ) : f.eval x =
      b 0 * (sourceNormalizedQuotient nodes 0).eval x +
        ∑ i ∈ N, b i * (sourceNormalizedQuotient nodes i).eval x := by
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
  have hf_eval_eq_neg_pos (x : ℝ) : f.eval x =
      -∑ i ∈ P, b i * (sourceNormalizedQuotient nodes i).eval x := by
    have hsplit := sum_eq_first_add_negative_add_positive b
      (fun i => (sourceNormalizedQuotient nodes i).eval x)
    have hzero := hbrel_eval x
    change (∑ i, b i * (sourceNormalizedQuotient nodes i).eval x) =
      b 0 * (sourceNormalizedQuotient nodes 0).eval x +
        ∑ i ∈ N, b i * (sourceNormalizedQuotient nodes i).eval x +
          ∑ i ∈ P, b i * (sourceNormalizedQuotient nodes i).eval x at hsplit
    rw [hf_eval]
    linarith
  have hNmem {i : Fin (d + 1)} (hi : i ∈ N) : i ≠ 0 ∧ b i < 0 := by
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1,
      (Finset.mem_filter.mp hi).2⟩
  have hPmem {i : Fin (d + 1)} (hi : i ∈ P) : i ≠ 0 ∧ 0 < b i := by
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1,
      (Finset.mem_filter.mp hi).2⟩
  have hfzero : f = 0 := by
    by_cases hP : P.Nonempty
    · have hf_sign (j : Fin (d + 1)) :
          0 < (-1 : ℝ) ^ (j.val + 1) * f.eval
            (gapArgmax nodes.toOrderedNodes j) := by
        by_cases hj0 : j = 0
        · subst j
          have hsumpos : 0 < ∑ i ∈ P,
              b i * (sourceNormalizedQuotient nodes i).eval
                (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) := by
            apply Finset.sum_pos
            · intro i hi
              exact mul_pos (hPmem hi).2
                (sourceNormalizedQuotient_eval_first_pos nodes (by omega) i)
            · exact hP
          rw [hf_eval_eq_neg_pos]
          simpa using hsumpos
        · by_cases hjP : j ∈ P
          · have hfirst : 0 ≤
                b 0 * ((-1 : ℝ) ^ (j.val + 1) *
                  (sourceNormalizedQuotient nodes 0).eval
                    (gapArgmax nodes.toOrderedNodes j)) :=
              mul_nonneg hbfirst
                (sourceNormalizedQuotient_first_eval_later_sign
                  nodes (by omega) j hj0).le
            have hNsum : 0 < ∑ i ∈ N,
                (-1 : ℝ) ^ (j.val + 1) *
                  (b i * (sourceNormalizedQuotient nodes i).eval
                    (gapArgmax nodes.toOrderedNodes j)) := by
              apply Finset.sum_pos
              · intro i hi
                have hine := (hNmem hi).1
                have hibneg := (hNmem hi).2
                have hij : i ≠ j := by
                  intro hij
                  subst i
                  linarith [hibneg, (hPmem hjP).2]
                have hq := sourceNormalizedQuotient_offDiagonal_eval_sign
                  nodes (by omega) i j hine hij
                calc
                  0 < (-b i) * ((-1 : ℝ) ^ j.val *
                      (sourceNormalizedQuotient nodes i).eval
                        (gapArgmax nodes.toOrderedNodes j)) :=
                    mul_pos (neg_pos.mpr hibneg) hq
                  _ = (-1 : ℝ) ^ (j.val + 1) *
                      (b i * (sourceNormalizedQuotient nodes i).eval
                        (gapArgmax nodes.toOrderedNodes j)) := by
                    rw [pow_succ]
                    ring
              · exact hN
            rw [hf_eval]
            calc
              0 < b 0 * ((-1 : ℝ) ^ (j.val + 1) *
                    (sourceNormalizedQuotient nodes 0).eval
                      (gapArgmax nodes.toOrderedNodes j)) +
                  ∑ i ∈ N, (-1 : ℝ) ^ (j.val + 1) *
                    (b i * (sourceNormalizedQuotient nodes i).eval
                      (gapArgmax nodes.toOrderedNodes j)) :=
                add_pos_of_nonneg_of_pos hfirst hNsum
              _ = (-1 : ℝ) ^ (j.val + 1) *
                  (b 0 * (sourceNormalizedQuotient nodes 0).eval
                      (gapArgmax nodes.toOrderedNodes j) +
                    ∑ i ∈ N, b i *
                      (sourceNormalizedQuotient nodes i).eval
                        (gapArgmax nodes.toOrderedNodes j)) := by
                rw [← Finset.mul_sum]
                ring
          · have hjnotpos : ¬0 < b j := by
              intro hjpos
              exact hjP (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩, hjpos⟩)
            have hPsum : 0 < ∑ i ∈ P,
                (-1 : ℝ) ^ (j.val + 1) *
                  (-(b i * (sourceNormalizedQuotient nodes i).eval
                    (gapArgmax nodes.toOrderedNodes j))) := by
              apply Finset.sum_pos
              · intro i hi
                have hine := (hPmem hi).1
                have hibpos := (hPmem hi).2
                have hij : i ≠ j := by
                  intro hij
                  subst i
                  exact hjnotpos hibpos
                have hq := sourceNormalizedQuotient_offDiagonal_eval_sign
                  nodes (by omega) i j hine hij
                calc
                  0 < b i * ((-1 : ℝ) ^ j.val *
                      (sourceNormalizedQuotient nodes i).eval
                        (gapArgmax nodes.toOrderedNodes j)) := mul_pos hibpos hq
                  _ = (-1 : ℝ) ^ (j.val + 1) *
                      (-(b i * (sourceNormalizedQuotient nodes i).eval
                        (gapArgmax nodes.toOrderedNodes j))) := by
                    rw [pow_succ]
                    ring
              · exact hP
            rw [hf_eval_eq_neg_pos]
            calc
              0 < ∑ i ∈ P, (-1 : ℝ) ^ (j.val + 1) *
                  (-(b i * (sourceNormalizedQuotient nodes i).eval
                    (gapArgmax nodes.toOrderedNodes j))) := hPsum
              _ = (-1 : ℝ) ^ (j.val + 1) *
                  (-∑ i ∈ P, b i *
                    (sourceNormalizedQuotient nodes i).eval
                      (gapArgmax nodes.toOrderedNodes j)) := by
                rw [← Finset.mul_sum]
                congr 1
                rw [← Finset.sum_neg_distrib]
      apply eq_zero_of_eval_mul_next_neg f
          (gapArgmax nodes.toOrderedNodes)
          (gapArgmax_strictMono nodes.toOrderedNodes (by omega))
      · have hfirstDegree :
            (C (b 0) * sourceNormalizedQuotient nodes 0).natDegree ≤ d - 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans
            (natDegree_sourceNormalizedQuotient_le nodes hd 0)
        have hsumDegree :
            (∑ i ∈ N, C (b i) * sourceNormalizedQuotient nodes i).natDegree ≤
              d - 1 := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro i hi
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            (natDegree_sourceNormalizedQuotient_le nodes hd i)
        exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)
      · intro j
        have hleft := hf_sign j.castSucc
        have hright := hf_sign j.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at hleft hright
        rw [show j.val + 1 + 1 = (j.val + 1) + 1 by omega, pow_succ] at hright
        nlinarith [sq_negOnePow_v1 (j.val + 1)]
    · apply Polynomial.funext
      have heval : ∀ x : ℝ, f.eval x = 0 := by
        intro x
        rw [hf_eval_eq_neg_pos]
        rw [Finset.not_nonempty_iff_eq_empty.mp hP]
        simp
      intro x
      simpa using heval x
  have hPempty : P = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hP
    have hsumpos : 0 < ∑ i ∈ P,
        b i * (sourceNormalizedQuotient nodes i).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) := by
      apply Finset.sum_pos
      · intro i hi
        exact mul_pos (hPmem hi).2
          (sourceNormalizedQuotient_eval_first_pos nodes (by omega) i)
      · exact hP
    have hf0 := congrArg
      (fun p : ℝ[X] => p.eval (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩)) hfzero
    have hf0' : f.eval (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) = 0 := by
      simpa only [Polynomial.eval_zero] using hf0
    rw [hf_eval_eq_neg_pos] at hf0'
    linarith
  have hblater (i : Fin (d + 1)) (hi0 : i ≠ 0) : b i ≠ 0 := by
    intro hbi
    have hiP : i ∉ P := by rw [hPempty]; simp
    have hibnonpos : b i ≤ 0 := by
      apply le_of_not_gt
      intro hpos
      exact hiP (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, hpos⟩)
    have hiN : i ∉ N := by
      intro hiN
      exact (hNmem hiN).2.ne hbi
    have hfirst : 0 ≤ b 0 * ((-1 : ℝ) ^ (i.val + 1) *
        (sourceNormalizedQuotient nodes 0).eval
          (gapArgmax nodes.toOrderedNodes i)) :=
      mul_nonneg hbfirst
        (sourceNormalizedQuotient_first_eval_later_sign
          nodes (by omega) i hi0).le
    have hNsum : 0 < ∑ k ∈ N, (-1 : ℝ) ^ (i.val + 1) *
        (b k * (sourceNormalizedQuotient nodes k).eval
          (gapArgmax nodes.toOrderedNodes i)) := by
      apply Finset.sum_pos
      · intro k hk
        have hk0 := (hNmem hk).1
        have hkbneg := (hNmem hk).2
        have hki : k ≠ i := by
          intro hki
          subst k
          exact hiN hk
        have hq := sourceNormalizedQuotient_offDiagonal_eval_sign
          nodes (by omega) k i hk0 hki
        calc
          0 < (-b k) * ((-1 : ℝ) ^ i.val *
              (sourceNormalizedQuotient nodes k).eval
                (gapArgmax nodes.toOrderedNodes i)) :=
            mul_pos (neg_pos.mpr hkbneg) hq
          _ = (-1 : ℝ) ^ (i.val + 1) *
              (b k * (sourceNormalizedQuotient nodes k).eval
                (gapArgmax nodes.toOrderedNodes i)) := by
            rw [pow_succ]
            ring
      · exact hN
    have hfpos : 0 < (-1 : ℝ) ^ (i.val + 1) *
        f.eval (gapArgmax nodes.toOrderedNodes i) := by
      rw [hf_eval]
      calc
        0 < b 0 * ((-1 : ℝ) ^ (i.val + 1) *
              (sourceNormalizedQuotient nodes 0).eval
                (gapArgmax nodes.toOrderedNodes i)) +
            ∑ k ∈ N, (-1 : ℝ) ^ (i.val + 1) *
              (b k * (sourceNormalizedQuotient nodes k).eval
                (gapArgmax nodes.toOrderedNodes i)) :=
          add_pos_of_nonneg_of_pos hfirst hNsum
        _ = (-1 : ℝ) ^ (i.val + 1) *
            (b 0 * (sourceNormalizedQuotient nodes 0).eval
                (gapArgmax nodes.toOrderedNodes i) +
              ∑ k ∈ N, b k * (sourceNormalizedQuotient nodes k).eval
                (gapArgmax nodes.toOrderedNodes i)) := by
          rw [← Finset.mul_sum]
          ring
    rw [hfzero] at hfpos
    simp at hfpos
  have hbzero : b 0 ≠ 0 := by
    intro hb0
    have hNsumneg :
        ∑ i ∈ N, b i * (sourceNormalizedQuotient nodes i).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) < 0 := by
      apply Finset.sum_neg
      · intro i hi
        exact mul_neg_of_neg_of_pos (hNmem hi).2
          (sourceNormalizedQuotient_eval_first_pos nodes (by omega) i)
      · exact hN
    have hsplit := sum_eq_first_add_negative_add_positive b
      (fun i => (sourceNormalizedQuotient nodes i).eval
        (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩))
    change (∑ i, b i * (sourceNormalizedQuotient nodes i).eval
        (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩)) =
      b 0 * (sourceNormalizedQuotient nodes 0).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) +
        ∑ i ∈ N, b i * (sourceNormalizedQuotient nodes i).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) +
        ∑ i ∈ P, b i * (sourceNormalizedQuotient nodes i).eval
          (gapArgmax nodes.toOrderedNodes ⟨0, by omega⟩) at hsplit
    rw [hbrel_eval, hb0, hPempty] at hsplit
    simp at hsplit
    exact (ne_of_lt hNsumneg) hsplit.symm
  have hbfirstpos : 0 < b 0 := lt_of_le_of_ne hbfirst (Ne.symm hbzero)
  have hblaterneg (i : Fin (d + 1)) (hi : i ≠ 0) : b i < 0 := by
    have hnonpos : b i ≤ 0 := by
      apply le_of_not_gt
      intro hpos
      have hiP : i ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hpos⟩
      rw [hPempty] at hiP
      simp at hiP
    exact lt_of_le_of_ne hnonpos (hblater i hi)
  rcases horient with horient | horient
  · left
    constructor
    · simpa [b, horient] using hbfirstpos
    · intro i hi
      simpa [b, horient] using hblaterneg i hi
  · right
    constructor
    · have := hbfirstpos
      simp only [b, horient, neg_one_mul] at this
      linarith
    · intro i hi
      have := hblaterneg i hi
      simp only [b, horient, neg_one_mul] at this
      linarith

theorem sourceNormalizedQuotient_relation_coeff_ne_zero {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) (hd : 2 ≤ d)
    (a : Fin (d + 1) → ℝ)
    (hrel : (∑ i, C (a i) * sourceNormalizedQuotient nodes i) = 0)
    (ha : a ≠ 0) :
    ∀ i, a i ≠ 0 := by
  rcases sourceNormalizedQuotient_relation_sign_pattern nodes hd a hrel ha with
    h | h
  · intro i
    by_cases hi : i = 0
    · subst i
      exact ne_of_gt h.1
    · exact ne_of_lt (h.2 i hi)
  · intro i
    by_cases hi : i = 0
    · subst i
      exact ne_of_lt h.1
    · exact ne_of_gt (h.2 i hi)

/-! ## From the relation theorem to maximal minors -/

/-- Transpose-oriented evaluation matrix for the normalized polynomials in
the row-deleted family.  Rows are interior nodes and columns are retained gap
quotients. -/
def normalizedDeletedQuotientEvaluationMatrix {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (omitted : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j i => (sourceNormalizedQuotient nodes (omitted.succAbove i)).eval
    (nodes.point (interiorNodeIndex j))

theorem normalizedDeletedQuotientEvaluationMatrix_det_ne_zero {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) (hd : 2 ≤ d)
    (omitted : Fin (d + 1)) :
    (normalizedDeletedQuotientEvaluationMatrix nodes omitted).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hcne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let p : ℝ[X] := ∑ i : Fin d,
    C (c i) * sourceNormalizedQuotient nodes (omitted.succAbove i)
  have hpdegree : p.natDegree < d := by
    have hle : p.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_sourceNormalizedQuotient_le nodes hd _)
    omega
  have hp_eval (j : Fin d) : p.eval (nodes.point (interiorNodeIndex j)) = 0 := by
    have hj := congrFun hc j
    simp only [normalizedDeletedQuotientEvaluationMatrix, Matrix.mulVec,
      dotProduct, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Pi.zero_apply] at hj ⊢
    simpa only [mul_comm] using hj
  let s : Finset ℝ := Finset.univ.image
    (fun j : Fin d => nodes.point (interiorNodeIndex j))
  have hxinj : Function.Injective
      (fun j : Fin d => nodes.point (interiorNodeIndex j)) :=
    nodes.strictMono.injective.comp interiorNodeIndex_strictMono.injective
  have hs_card : s.card = d := by
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ,
      Fintype.card_fin]
  have hpzero : p = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    · rw [hs_card]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr hpdegree)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _hj, rfl⟩
      exact hp_eval j
  let a : Fin (d + 1) → ℝ :=
    Fin.succAboveCases (α := fun _ => ℝ) omitted 0 c
  have harel :
      (∑ i, C (a i) * sourceNormalizedQuotient nodes i) = 0 := by
    rw [Fin.sum_univ_succAbove
      (fun i => C (a i) * sourceNormalizedQuotient nodes i) omitted]
    simp [a]
    exact hpzero
  have hane : a ≠ 0 := by
    intro ha
    apply hcne
    funext i
    have hi := congrFun ha (omitted.succAbove i)
    simpa [a] using hi
  have hall := sourceNormalizedQuotient_relation_coeff_ne_zero
    nodes hd a harel hane omitted
  exact hall (by simp [a])

/-- Row normalization is exactly diagonal scaling of the transposed deleted
quotient-evaluation matrix. -/
lemma normalizedDeletedQuotientEvaluationMatrix_transpose_factorization
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B)
    (omitted : Fin (d + 1)) :
    (normalizedDeletedQuotientEvaluationMatrix nodes omitted).transpose =
      Matrix.diagonal
        (fun i => sourceQuotientNormalizer (omitted.succAbove i)) *
      (gapQuotientEvaluationMatrix nodes).submatrix omitted.succAbove id := by
  ext i j
  simp [normalizedDeletedQuotientEvaluationMatrix, sourceNormalizedQuotient,
    gapQuotientEvaluationMatrix, Matrix.diagonal_mul]

theorem deletedRowMinor_gapQuotientEvaluationMatrix_ne_zero_of_two_le
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (hd : 2 ≤ d)
    (omitted : Fin (d + 1)) :
    deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted ≠ 0 := by
  have hnormalized :=
    normalizedDeletedQuotientEvaluationMatrix_det_ne_zero nodes hd omitted
  have hfactor := congrArg Matrix.det
    (normalizedDeletedQuotientEvaluationMatrix_transpose_factorization
      nodes omitted)
  rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal] at hfactor
  have hnormalizer :
      (∏ i : Fin d, sourceQuotientNormalizer (omitted.succAbove i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _hi => sourceQuotientNormalizer_ne_zero _
  rw [deletedRowMinor]
  intro hminor
  rw [hminor, mul_zero] at hfactor
  exact hnormalized hfactor

theorem quotientEvaluationMaximalMinorsNonzero {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    QuotientEvaluationMaximalMinorsNonzero nodes := by
  intro omitted
  by_cases hd0 : d = 0
  · subst d
    simp [deletedRowMinor]
  by_cases hd1 : d = 1
  · subst d
    rw [deletedRowMinor]
    have hentry := gapDerivativeQuotient_eval_neg_of_three_nodes
      nodes.toOrderedNodes (omitted.succAbove 0)
        (nodes.point (interiorNodeIndex 0))
    simpa [gapQuotientEvaluationMatrix, Matrix.det_fin_one] using
      (ne_of_lt hentry)
  · exact deletedRowMinor_gapQuotientEvaluationMatrix_ne_zero_of_two_le
      nodes (by omega) omitted

/-! ## Coherent signs of all row-deleted minors -/

/-- The signed maximal minor which occurs in the usual left-kernel cofactor
vector of a `(d+1)×d` matrix. -/
def gapQuotientCofactor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (i : Fin (d + 1)) : ℝ :=
  (-1 : ℝ) ^ i.val *
    deletedRowMinor (gapQuotientEvaluationMatrix nodes) i

/-- Square augmentation of the quotient matrix by a duplicate of column
`j`.  Its determinant vanishes, and expansion down column zero gives the
cofactor relation. -/
private def duplicateQuotientColumnMatrix {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (j : Fin d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i k => Fin.cases (gapQuotientEvaluationMatrix nodes i j)
    (fun k' => gapQuotientEvaluationMatrix nodes i k') k

lemma gapQuotientCofactor_evaluation_sum_eq_zero {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (j : Fin d) :
    ∑ i : Fin (d + 1), gapQuotientCofactor nodes i *
      gapQuotientEvaluationMatrix nodes i j = 0 := by
  let M := duplicateQuotientColumnMatrix nodes j
  have hcols : ∀ i, M i 0 = M i j.succ := by
    intro i
    simp [M, duplicateQuotientColumnMatrix]
  have hne : (0 : Fin (d + 1)) ≠ j.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hdet : M.det = 0 := Matrix.det_zero_of_column_eq hne hcols
  have hexpand := Matrix.det_succ_column M (0 : Fin (d + 1))
  rw [hdet] at hexpand
  have hminor (i : Fin (d + 1)) :
      (M.submatrix i.succAbove (0 : Fin (d + 1)).succAbove).det =
        deletedRowMinor (gapQuotientEvaluationMatrix nodes) i := by
    rw [deletedRowMinor]
    congr 1
  simp only [Fin.val_zero, Nat.add_zero, M, duplicateQuotientColumnMatrix,
    Fin.cases_zero, hminor] at hexpand
  simpa [gapQuotientCofactor, mul_assoc, mul_left_comm, mul_comm] using
    hexpand.symm

theorem gapQuotientCofactor_polynomial_relation {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 2 ≤ d) :
    (∑ i : Fin (d + 1), C (gapQuotientCofactor nodes i) *
      gapDerivativeQuotient nodes.toOrderedNodes i) = 0 := by
  let p : ℝ[X] := ∑ i : Fin (d + 1), C (gapQuotientCofactor nodes i) *
    gapDerivativeQuotient nodes.toOrderedNodes i
  have hpdegree : p.natDegree < d := by
    have hle : p.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (by
          have hq := natDegree_gapDerivativeQuotient_le_sub_three
            (n := d + 2) nodes.toOrderedNodes (by omega) i
          omega)
    omega
  let s : Finset ℝ := Finset.univ.image
    (fun j : Fin d => nodes.point (interiorNodeIndex j))
  have hxinj : Function.Injective
      (fun j : Fin d => nodes.point (interiorNodeIndex j)) :=
    nodes.strictMono.injective.comp interiorNodeIndex_strictMono.injective
  have hs_card : s.card = d := by
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ,
      Fintype.card_fin]
  change p = 0
  apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero s
  · rw [hs_card]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr hpdegree)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _hj, rfl⟩
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    exact gapQuotientCofactor_evaluation_sum_eq_zero nodes j

/-- The source relation theorem applied to the cofactor relation.  In raw
row convention, the cofactor coefficients alternate strictly. -/
theorem gapQuotientCofactor_alternating_sign {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 2 ≤ d) :
    (∀ i : Fin (d + 1),
      (-1 : ℝ) ^ i.val * gapQuotientCofactor nodes i < 0) ∨
    (∀ i : Fin (d + 1),
      0 < (-1 : ℝ) ^ i.val * gapQuotientCofactor nodes i) := by
  let a : Fin (d + 1) → ℝ := fun i =>
    sourceQuotientNormalizer i * gapQuotientCofactor nodes i
  have hrel : (∑ i, C (a i) * sourceNormalizedQuotient nodes i) = 0 := by
    calc
      (∑ i, C (a i) * sourceNormalizedQuotient nodes i) =
          ∑ i, C (gapQuotientCofactor nodes i) *
            gapDerivativeQuotient nodes.toOrderedNodes i := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [sourceNormalizedQuotient]
        have hs := sourceQuotientNormalizer_sq i
        change C (sourceQuotientNormalizer i * gapQuotientCofactor nodes i) *
            (C (sourceQuotientNormalizer i) *
              gapDerivativeQuotient nodes.toOrderedNodes i) = _
        rw [← mul_assoc, ← map_mul]
        congr 2
        calc
          sourceQuotientNormalizer i * gapQuotientCofactor nodes i *
              sourceQuotientNormalizer i =
              gapQuotientCofactor nodes i *
                sourceQuotientNormalizer i ^ 2 := by ring
          _ = gapQuotientCofactor nodes i := by rw [hs, mul_one]
      _ = 0 := gapQuotientCofactor_polynomial_relation nodes hd
  have hane : a ≠ 0 := by
    intro ha
    have h0 := congrFun ha (0 : Fin (d + 1))
    have hc0 := quotientEvaluationMaximalMinorsNonzero nodes (0 : Fin (d + 1))
    have hcofactor0 : gapQuotientCofactor nodes 0 ≠ 0 := by
      simpa [gapQuotientCofactor] using hc0
    dsimp [a] at h0
    exact hcofactor0 ((mul_eq_zero.mp h0).resolve_left
      (sourceQuotientNormalizer_ne_zero 0))
  rcases sourceNormalizedQuotient_relation_sign_pattern nodes hd a hrel hane with
    hneg | hpos
  · left
    intro i
    by_cases hi : i = 0
    · subst i
      dsimp [a, sourceQuotientNormalizer] at hneg
      simpa using hneg.1
    · have hi' := hneg.2 i hi
      dsimp [a, sourceQuotientNormalizer] at hi'
      rw [ite_eq_right hi] at hi'
      exact hi'
  · right
    intro i
    by_cases hi : i = 0
    · subst i
      dsimp [a, sourceQuotientNormalizer] at hpos
      simpa using hpos.1
    · have hi' := hpos.2 i hi
      dsimp [a, sourceQuotientNormalizer] at hi'
      rw [ite_eq_right hi] at hi'
      exact hi'

/-- All raw row-deleted quotient-evaluation minors have one coherent strict
sign.  This is stronger than pointwise nonvanishing and is the orientation
input needed by the consecutive-gap-difference Jacobian. -/
theorem gapQuotientEvaluation_deletedRowMinors_coherent_sign {d : ℕ}
    {A B : ℝ} (nodes : EndpointArray d A B) :
    (∀ omitted : Fin (d + 1),
      deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted < 0) ∨
    (∀ omitted : Fin (d + 1),
      0 < deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted) := by
  by_cases hd0 : d = 0
  · subst d
    right
    intro omitted
    simp [deletedRowMinor]
  by_cases hd1 : d = 1
  · subst d
    left
    intro omitted
    rw [deletedRowMinor]
    simpa [gapQuotientEvaluationMatrix, Matrix.det_fin_one] using
      gapDerivativeQuotient_eval_neg_of_three_nodes nodes.toOrderedNodes
        (omitted.succAbove 0) (nodes.point (interiorNodeIndex 0))
  · rcases gapQuotientCofactor_alternating_sign nodes (by omega) with
      hneg | hpos
    · left
      intro omitted
      have h := hneg omitted
      rw [gapQuotientCofactor] at h
      nlinarith [sq_negOnePow_v1 omitted.val]
    · right
      intro omitted
      have h := hpos omitted
      rw [gapQuotientCofactor] at h
      nlinarith [sq_negOnePow_v1 omitted.val]

/-! ## Transfer to the height Jacobian and consecutive differences -/

/-- The explicit diagonal row/column factor multiplying a quotient minor has
the row-deletion sign `(-1)^omitted`. -/
theorem gapHeightMinor_diagonalFactor_parity_pos {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d)
    (omitted : Fin (d + 1)) :
    0 < (-1 : ℝ) ^ omitted.val *
      ((∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
        ∏ j : Fin d, gapJacobianColumnFactor nodes j) := by
  have hrow : 0 < ∏ i : Fin d,
      ((-1 : ℝ) ^ (d + 1 - (omitted.succAbove i).val) *
        gapJacobianRowFactor nodes (omitted.succAbove i)) := by
    apply Finset.prod_pos
    intro i _hi
    exact gapJacobianRowFactor_parity_pos nodes hd _
  have hcol : 0 < ∏ j : Fin d,
      ((-1 : ℝ) ^ (d - j.val) * gapJacobianColumnFactor nodes j) := by
    apply Finset.prod_pos
    intro j _hj
    exact gapJacobianColumnFactor_parity_pos nodes j
  have hboth := mul_pos hrow hcol
  rw [← heightMinorFactorParity_eq_negOnePow d omitted]
  simpa [heightMinorFactorParity, Finset.prod_mul_distrib, mul_assoc,
    mul_left_comm, mul_comm] using hboth

/-- Coherent orientation of all height-Jacobian maximal minors.  The
row-deletion cofactor signs, rather than the bare minors, are equal: they are
all strictly negative or all strictly positive. -/
def AlternatingHeightMaximalMinorSigns {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Prop :=
  (∀ omitted : Fin (d + 1),
      (-1 : ℝ) ^ omitted.val *
        deletedRowMinor (gapHeightJacobianModel nodes) omitted < 0) ∨
  (∀ omitted : Fin (d + 1),
      0 < (-1 : ℝ) ^ omitted.val *
        deletedRowMinor (gapHeightJacobianModel nodes) omitted)

theorem alternatingHeightMaximalMinorSigns {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    AlternatingHeightMaximalMinorSigns nodes := by
  by_cases hd0 : d = 0
  · subst d
    right
    intro omitted
    simp [deletedRowMinor_zero_dim]
  have hd : 1 ≤ d := by omega
  rcases gapQuotientEvaluation_deletedRowMinors_coherent_sign nodes with
    hqneg | hqpos
  · left
    intro omitted
    rw [deletedRowMinor_gapHeightJacobianModel]
    have hfactor := gapHeightMinor_diagonalFactor_parity_pos nodes hd omitted
    have hq := hqneg omitted
    calc
      (-1 : ℝ) ^ omitted.val *
          ((∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
            deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted *
              ∏ j : Fin d, gapJacobianColumnFactor nodes j) =
          ((-1 : ℝ) ^ omitted.val *
            ((∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
              ∏ j : Fin d, gapJacobianColumnFactor nodes j)) *
            deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted := by ring
      _ < 0 := mul_neg_of_pos_of_neg hfactor hq
  · right
    intro omitted
    rw [deletedRowMinor_gapHeightJacobianModel]
    have hfactor := gapHeightMinor_diagonalFactor_parity_pos nodes hd omitted
    have hq := hqpos omitted
    calc
      0 < ((-1 : ℝ) ^ omitted.val *
            ((∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
              ∏ j : Fin d, gapJacobianColumnFactor nodes j)) *
            deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted :=
        mul_pos hfactor hq
      _ = (-1 : ℝ) ^ omitted.val *
          ((∏ i : Fin d, gapJacobianRowFactor nodes (omitted.succAbove i)) *
            deletedRowMinor (gapQuotientEvaluationMatrix nodes) omitted *
              ∏ j : Fin d, gapJacobianColumnFactor nodes j) := by ring

/-- Adjoin a leading column of ones to the rectangular height Jacobian.  Its
first-column cofactors are exactly the signed height maximal minors. -/
def augmentedGapHeightJacobianMatrix {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i k => Fin.cases 1 (fun j => gapHeightJacobianModel nodes i j) k

/-- The augmented determinant has the common strict cofactor sign. -/
theorem augmentedGapHeightJacobianMatrix_det_sign {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    (augmentedGapHeightJacobianMatrix nodes).det < 0 ∨
      0 < (augmentedGapHeightJacobianMatrix nodes).det := by
  have hexpand := Matrix.det_succ_column_zero
    (augmentedGapHeightJacobianMatrix nodes)
  simp only [augmentedGapHeightJacobianMatrix, Fin.cases_zero, mul_one] at hexpand
  rcases alternatingHeightMaximalMinorSigns nodes with hneg | hpos
  · left
    rw [hexpand]
    apply Finset.sum_neg
    · intro i _hi
      exact hneg i
    · exact Finset.univ_nonempty
  · right
    rw [hexpand]
    apply Finset.sum_pos
    · intro i _hi
      exact hpos i
    · exact Finset.univ_nonempty

theorem augmentedGapHeightJacobianMatrix_det_ne_zero {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    (augmentedGapHeightJacobianMatrix nodes).det ≠ 0 := by
  rcases augmentedGapHeightJacobianMatrix_det_sign nodes with h | h
  · exact ne_of_lt h
  · exact ne_of_gt h

/-- The actual consecutive-row-difference matrix is nonsingular.  The proof
uses the augmented determinant: a kernel vector for all consecutive
differences would make all height-row evaluations equal, hence extend to a
nonzero kernel vector of the augmented matrix. -/
theorem gapHeightJacobianModel_consecutiveDifference_det_ne_zero
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    Matrix.det (fun i j : Fin d =>
      gapHeightJacobianModel nodes i.succ j -
        gapHeightJacobianModel nodes i.castSucc j) ≠ 0 := by
  classical
  intro hdet
  let D : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    gapHeightJacobianModel nodes i.succ j -
      gapHeightJacobianModel nodes i.castSucc j
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show D.det = 0 from hdet)
  let rowValue : Fin (d + 1) → ℝ := fun i =>
    ∑ j : Fin d, gapHeightJacobianModel nodes i j * v j
  have hadj (i : Fin d) : rowValue i.succ = rowValue i.castSucc := by
    have hi := congrFun hv i
    simp only [D, Matrix.mulVec, dotProduct, Pi.zero_apply, rowValue] at hi ⊢
    simp_rw [sub_mul] at hi
    rw [Finset.sum_sub_distrib] at hi
    linarith
  have hconst (i : Fin (d + 1)) : rowValue i = rowValue 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hadj i).trans ih
  let w : Fin (d + 1) → ℝ :=
    Fin.cases (-(rowValue 0)) v
  have hwne : w ≠ 0 := by
    intro hw
    apply hvne
    funext j
    have hj := congrFun hw j.succ
    simpa [w] using hj
  have hAw : (augmentedGapHeightJacobianMatrix nodes).mulVec w = 0 := by
    funext i
    rw [show (augmentedGapHeightJacobianMatrix nodes).mulVec w i =
        -(rowValue 0) + rowValue i by
      simp [Matrix.mulVec, dotProduct, augmentedGapHeightJacobianMatrix,
        w, Fin.sum_univ_succ, rowValue]]
    rw [hconst i]
    simp
  have hA0 : (augmentedGapHeightJacobianMatrix nodes).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwne, hAw⟩
  exact (augmentedGapHeightJacobianMatrix_det_ne_zero nodes) hA0

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Boundary.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The de Boor--Pinkus boundary kernel

Lemma 4 of de Boor--Pinkus (1978) considers two consecutive nodal gaps, the
upper of which collapses while the lower stays nondegenerate.  At the midpoint
of the lower gap, every cardinal function dominates its value throughout the
collapsing gap by one common factor tending to infinity.  Summing absolute
values compares the two gap heights and forces the corresponding coordinate
of `gapDifference` to tend to minus infinity.

This file isolates the exact, source-faithful implication from common-point
cardinal domination to gap-height divergence.  In particular, it does **not**
use the tempting but false shortcut that the ratio of the two cardinal
polynomials belonging to colliding nodes must diverge; that ratio can tend to
`-1`.
-/

namespace DeBoorPinkus

open _root_.Filter

noncomputable section

/-! ## Transport and summation -/

/-- Exact product transport of a cardinal function between two nonnodal
points.  This is the algebraic identity used in the displayed estimate in
source Lemma 4; importantly, it transports one cardinal function between two
points, rather than comparing two cardinal functions at colliding nodes. -/
lemma lagrangeFundamental_eval_transport {n : ℕ} (nodes : NodeFamily n)
    (k : Fin n) {x y : ℝ}
    (hx : ∀ j : Fin n, j ≠ k → x ≠ nodes.point j) :
    lagrangeFundamental nodes k y =
      lagrangeFundamental nodes k x *
        ∏ j ∈ Finset.univ.erase k,
          ((y - nodes.point j) / (x - nodes.point j)) := by
  classical
  unfold lagrangeFundamental
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hxj : x - nodes.point j ≠ 0 := sub_ne_zero.mpr (hx j hjk)
  field_simp

/-- Absolute-value form of `lagrangeFundamental_eval_transport`. -/
lemma abs_lagrangeFundamental_eval_transport {n : ℕ} (nodes : NodeFamily n)
    (k : Fin n) {x y : ℝ}
    (hx : ∀ j : Fin n, j ≠ k → x ≠ nodes.point j) :
    |lagrangeFundamental nodes k y| =
      |lagrangeFundamental nodes k x| *
        ∏ j ∈ Finset.univ.erase k,
          |(y - nodes.point j) / (x - nodes.point j)| := by
  rw [lagrangeFundamental_eval_transport nodes k hx, abs_mul,
    Finset.abs_prod]

/-- A common pointwise cardinal amplification survives summation and hence
amplifies the whole Lebesgue function. -/
lemma mul_le_lebesgueFunction_of_cardinal_domination {n : ℕ}
    (nodes : NodeFamily n) {K x y : ℝ}
    (hdom : ∀ k : Fin n,
      K * |lagrangeFundamental nodes k x| ≤
        |lagrangeFundamental nodes k y|) :
    K * lebesgueFunction nodes x ≤ lebesgueFunction nodes y := by
  classical
  simp only [lebesgueFunction, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hdom k

/-! ## Compact gap maxima -/

/-- Every endpoint-array Lebesgue function is at least one. -/
lemma one_le_lebesgueFunction_endpointArray {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (x : ℝ) :
    1 ≤ lebesgueFunction nodes.toNodeFamily x := by
  have hsum :
      ∑ k : Fin (d + 2),
        lagrangeFundamental nodes.toNodeFamily k x = 1 :=
    sum_lagrangeFundamental_eq_one nodes.toOrderedNodes (by omega) x
  calc
    1 = |∑ k : Fin (d + 2),
        lagrangeFundamental nodes.toNodeFamily k x| := by rw [hsum, abs_one]
    _ ≤ ∑ k : Fin (d + 2),
        |lagrangeFundamental nodes.toNodeFamily k x| := Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueFunction nodes.toNodeFamily x := rfl

/-- A gap height bounds the Lebesgue function at every point of its closed
gap. -/
lemma lebesgueFunction_le_height {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) {x : ℝ}
    (hx : x ∈ closedGap nodes.toOrderedNodes g) :
    lebesgueFunction nodes.toNodeFamily x ≤ nodes.height g := by
  obtain ⟨t, ht, heq, hmax⟩ :=
    exists_lebesgueOn_eq_and_ge nodes.toNodeFamily
      (gap_left_lt_right nodes.toOrderedNodes g).le
  exact (hmax x hx).trans_eq heq.symm

/-- Every compact gap height is at least one. -/
lemma one_le_height {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (g : Fin (d + 1)) :
    1 ≤ nodes.height g := by
  exact (one_le_lebesgueFunction_endpointArray nodes
    (nodes.point (gapLeftIndex g))).trans
      (lebesgueFunction_le_height nodes g
      ⟨le_rfl, (gap_left_lt_right nodes.toOrderedNodes g).le⟩)

/-- With at least three nodes, every gap height is strictly greater than one.
This ensures that a maximizer cannot be either nodal endpoint. -/
lemma one_lt_height {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (g : Fin (d + 1)) :
    1 < nodes.height g := by
  obtain ⟨x, hx⟩ := openGap_nonempty nodes.toOrderedNodes g
  have hxClosed : x ∈ closedGap nodes.toOrderedNodes g := ⟨hx.1.le, hx.2.le⟩
  have hpoly := one_lt_eval_gapPolynomial_of_mem_openGap
    nodes.toOrderedNodes (by omega) g hx
  rw [← lebesgueFunction_eq_eval_gapPolynomial nodes.toOrderedNodes g hxClosed] at hpoly
  exact hpoly.trans_le (lebesgueFunction_le_height nodes g hxClosed)

/-- For an endpoint array with an interior node, the compact maximum on each
gap is attained in its open interior. -/
lemma exists_height_eq_lebesgueFunction_mem_openGap {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (g : Fin (d + 1)) :
    ∃ x ∈ openGap nodes.toOrderedNodes g,
      nodes.height g = lebesgueFunction nodes.toNodeFamily x := by
  obtain ⟨x, hx, heq, _hmax⟩ :=
    exists_lebesgueOn_eq_and_ge nodes.toNodeFamily
      (gap_left_lt_right nodes.toOrderedNodes g).le
  have hheight : 1 < nodes.height g := one_lt_height nodes hd g
  have hleft : x ≠ nodes.point (gapLeftIndex g) := by
    intro h
    subst x
    have hclosed : nodes.point (gapLeftIndex g) ∈ closedGap nodes.toOrderedNodes g :=
      ⟨le_rfl, (gap_left_lt_right nodes.toOrderedNodes g).le⟩
    have hvalue : lebesgueFunction nodes.toNodeFamily
        (nodes.point (gapLeftIndex g)) = 1 := by
      rw [lebesgueFunction_eq_eval_gapPolynomial nodes.toOrderedNodes g hclosed,
        gapPolynomial_eval_left]
    have heq' : nodes.height g = lebesgueFunction nodes.toNodeFamily
        (nodes.point (gapLeftIndex g)) := heq
    rw [heq', hvalue] at hheight
    exact (lt_irrefl 1 hheight)
  have hright : x ≠ nodes.point (gapRightIndex g) := by
    intro h
    subst x
    have hclosed : nodes.point (gapRightIndex g) ∈ closedGap nodes.toOrderedNodes g :=
      ⟨(gap_left_lt_right nodes.toOrderedNodes g).le, le_rfl⟩
    have hvalue : lebesgueFunction nodes.toNodeFamily
        (nodes.point (gapRightIndex g)) = 1 := by
      rw [lebesgueFunction_eq_eval_gapPolynomial nodes.toOrderedNodes g hclosed,
        gapPolynomial_eval_right]
    have heq' : nodes.height g = lebesgueFunction nodes.toNodeFamily
        (nodes.point (gapRightIndex g)) := heq
    rw [heq', hvalue] at hheight
    exact (lt_irrefl 1 hheight)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 hleft.symm,
    lt_of_le_of_ne hx.2 hright⟩, heq⟩

/-! ## The finite-radius boundary estimate -/

/-- The exact cardinal-domination premise extracted from source Lemma 4 for
two consecutive gaps.  `y` is the source's fixed point `t-hat` in the lower
gap; the quantifier over `x` is uniform over the collapsing upper gap.

This is a definition, not an assertion that the source's product estimate has
already been discharged. -/
def AdjacentCardinalAmplification {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) (K : ℝ) : Prop :=
  ∃ y ∈ closedGap nodes.toOrderedNodes q.castSucc,
    ∀ x ∈ openGap nodes.toOrderedNodes q.succ,
      ∀ k : Fin (d + 2),
        K * |lagrangeFundamental nodes.toNodeFamily k x| ≤
          |lagrangeFundamental nodes.toNodeFamily k y|

/-- Midpoint of the noncollapsing lower neighbor used in source Lemma 4. -/
def boundaryMidpoint {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) : ℝ :=
  (nodes.point (gapLeftIndex q.castSucc) +
    nodes.point (gapRightIndex q.castSucc)) / 2

/-- The explicit finite-radius amplification obtained from the source product
argument.  We use the fixed interval length `B - A` in the harmless bounded
factors, rather than the slightly sharper local two-gap length printed in the
paper. -/
def boundaryAmplification {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) : ℝ :=
  (endpointSpacing nodes q.castSucc /
      (2 * endpointSpacing nodes q.succ)) *
    (endpointSpacing nodes q.castSucc / (2 * (B - A))) ^ d

lemma boundary_common_index {d : ℕ} (q : Fin d) :
    gapRightIndex (n := d + 2) q.castSucc =
      gapLeftIndex (n := d + 2) q.succ := by
  apply Fin.ext
  rfl

lemma boundaryMidpoint_mem_lowerGap {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) :
    boundaryMidpoint nodes q ∈ closedGap nodes.toOrderedNodes q.castSucc := by
  have h := gap_left_lt_right nodes.toOrderedNodes q.castSucc
  constructor <;> unfold boundaryMidpoint <;> linarith

/-- A point in the open upper gap is not any interpolation node. -/
lemma upperGap_point_ne_node {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) (j : Fin (d + 2)) :
    x ≠ nodes.point j := by
  intro heq
  by_cases hj : j.val ≤ q.val + 1
  · have hjCommon : j ≤ gapLeftIndex q.succ := by
      change j.val ≤ q.val + 1
      exact hj
    have := (nodes.strictMono.monotone hjCommon).trans_lt hx.1
    rw [heq] at this
    exact (lt_irrefl _ this)
  · have hrightj : gapRightIndex q.succ ≤ j := by
      change q.val + 2 ≤ j.val
      omega
    have := hx.2.trans_le (nodes.strictMono.monotone hrightj)
    rw [heq] at this
    exact (lt_irrefl _ this)

/-- Every node is at least half of the lower-gap length away from its
midpoint.  Adjacency is what makes this uniform in the node index. -/
lemma half_lowerSpacing_le_midpoint_distance {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) (j : Fin (d + 2)) :
    endpointSpacing nodes q.castSucc / 2 ≤
      |boundaryMidpoint nodes q - nodes.point j| := by
  have hgap := gap_left_lt_right nodes.toOrderedNodes q.castSucc
  by_cases hj : j.val ≤ q.val
  · have hjleft : j ≤ gapLeftIndex q.castSucc := by
      change j.val ≤ q.val
      exact hj
    have hpoint := nodes.strictMono.monotone hjleft
    have hnonneg : 0 ≤ boundaryMidpoint nodes q - nodes.point j := by
      unfold boundaryMidpoint
      linarith
    rw [abs_of_nonneg hnonneg]
    unfold endpointSpacing boundaryMidpoint
    linarith
  · have hcommonj : gapRightIndex q.castSucc ≤ j := by
      change q.val + 1 ≤ j.val
      omega
    have hpoint := nodes.strictMono.monotone hcommonj
    have hnonpos : boundaryMidpoint nodes q - nodes.point j ≤ 0 := by
      unfold boundaryMidpoint
      linarith
    rw [abs_of_nonpos hnonpos]
    unfold endpointSpacing boundaryMidpoint
    linarith

/-- Distances between an upper-gap point and any endpoint-array node are
bounded by the fixed interval length. -/
lemma upperGap_distance_le_intervalLength {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) (j : Fin (d + 2)) :
    |x - nodes.point j| ≤ B - A := by
  have hAj : A ≤ nodes.point j := by
    calc
      A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
      _ ≤ nodes.point j := nodes.strictMono.monotone (by
        simp [endpointLeftIndex])
  have hjB : nodes.point j ≤ B := by
    calc
      nodes.point j ≤ nodes.point (endpointRightIndex d) :=
        nodes.strictMono.monotone (by
          change j.val ≤ d + 1
          omega)
      _ = B := nodes.right_endpoint
  have hAx : A < x := by
    calc
      A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
      _ ≤ nodes.point (gapLeftIndex q.succ) :=
        nodes.strictMono.monotone (by simp [endpointLeftIndex])
      _ < x := hx.1
  have hxB : x < B := by
    calc
      x < nodes.point (gapRightIndex q.succ) := hx.2
      _ ≤ nodes.point (endpointRightIndex d) :=
        nodes.strictMono.monotone (by
          simp [Fin.le_iff_val_le_val, endpointRightIndex])
      _ = B := nodes.right_endpoint
  rw [abs_le]
  constructor <;> linarith

private lemma half_div_le_div_of_bounds {L D a b : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D) (hb : 0 < b)
    (ha : L / 2 ≤ a) (hbD : b ≤ D) :
    L / (2 * D) ≤ a / b := by
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hD) hb]
  have h₁ : L * b ≤ L * D := mul_le_mul_of_nonneg_left hbD hL
  have h₂ : (2 * D) * (L / 2) ≤ (2 * D) * a :=
    mul_le_mul_of_nonneg_left ha (mul_pos (by norm_num) hD).le
  nlinarith

/-- Uniform bounded-factor estimate in the source product. -/
lemma boundary_base_le_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) (j : Fin (d + 2)) :
    endpointSpacing nodes q.castSucc / (2 * (B - A)) ≤
      |(boundaryMidpoint nodes q - nodes.point j) /
        (x - nodes.point j)| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.castSucc).le
  · exact sub_pos.mpr nodes.endpoints_lt
  · exact abs_pos.mpr (sub_ne_zero.mpr (upperGap_point_ne_node nodes q hx j))
  · exact half_lowerSpacing_le_midpoint_distance nodes q j
  · exact upperGap_distance_le_intervalLength nodes q hx j

/-- The factor belonging to the common node contains the full reciprocal
collapsing-spacing growth. -/
lemma boundary_ratio_le_common_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) :
    endpointSpacing nodes q.castSucc /
        (2 * endpointSpacing nodes q.succ) ≤
      |(boundaryMidpoint nodes q -
          nodes.point (gapRightIndex q.castSucc)) /
        (x - nodes.point (gapRightIndex q.castSucc))| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.castSucc).le
  · exact endpointSpacing_pos nodes q.succ
  · exact abs_pos.mpr (sub_ne_zero.mpr
      (upperGap_point_ne_node nodes q hx (gapRightIndex q.castSucc)))
  · exact half_lowerSpacing_le_midpoint_distance nodes q
      (gapRightIndex q.castSucc)
  · rw [boundary_common_index q]
    rw [abs_of_pos (sub_pos.mpr hx.1)]
    unfold endpointSpacing
    linarith [hx.2]

/-- The factor belonging to the right endpoint of the collapsing gap has the
same reciprocal-spacing lower bound. -/
lemma boundary_ratio_le_upperRight_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) :
    endpointSpacing nodes q.castSucc /
        (2 * endpointSpacing nodes q.succ) ≤
      |(boundaryMidpoint nodes q - nodes.point (gapRightIndex q.succ)) /
        (x - nodes.point (gapRightIndex q.succ))| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.castSucc).le
  · exact endpointSpacing_pos nodes q.succ
  · exact abs_pos.mpr (sub_ne_zero.mpr
      (upperGap_point_ne_node nodes q hx (gapRightIndex q.succ)))
  · exact half_lowerSpacing_le_midpoint_distance nodes q (gapRightIndex q.succ)
  · rw [abs_of_neg (sub_neg.mpr hx.2)]
    unfold endpointSpacing
    linarith [hx.1]

/-- For every cardinal row, at least one of the two factors adjacent to the
collapsing gap survives deletion of that cardinal's own node. -/
lemma exists_boundary_ratio_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) (k : Fin (d + 2)) :
    ∃ r ∈ Finset.univ.erase k,
      endpointSpacing nodes q.castSucc /
          (2 * endpointSpacing nodes q.succ) ≤
        |(boundaryMidpoint nodes q - nodes.point r) /
          (x - nodes.point r)| := by
  by_cases hk : gapRightIndex q.castSucc = k
  · refine ⟨gapRightIndex q.succ, ?_,
      boundary_ratio_le_upperRight_factor nodes q hx⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    apply (gapLeftIndex_lt_rightIndex (n := d + 2) q.succ).ne
    rw [← boundary_common_index q, hk, h]
  · exact ⟨gapRightIndex q.castSucc, by simp [hk],
      boundary_ratio_le_common_factor nodes q hx⟩

/-- Product form of the displayed estimate in source Lemma 4.  One of the
two collision factors supplies the reciprocal upper spacing; the other `d`
factors are bounded below using the fixed interval length. -/
lemma boundaryAmplification_le_factorProduct {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.succ) (k : Fin (d + 2)) :
    boundaryAmplification nodes q ≤
      ∏ j ∈ Finset.univ.erase k,
        |(boundaryMidpoint nodes q - nodes.point j) /
          (x - nodes.point j)| := by
  classical
  let s : Finset (Fin (d + 2)) := Finset.univ.erase k
  let f : Fin (d + 2) → ℝ := fun j ↦
    |(boundaryMidpoint nodes q - nodes.point j) / (x - nodes.point j)|
  let c : ℝ := endpointSpacing nodes q.castSucc / (2 * (B - A))
  let R : ℝ := endpointSpacing nodes q.castSucc /
    (2 * endpointSpacing nodes q.succ)
  obtain ⟨r, hrs, hrR⟩ := exists_boundary_ratio_factor nodes q hx k
  have hc : ∀ j ∈ s, c ≤ f j := by
    intro j _hj
    exact boundary_base_le_factor nodes q hx j
  have hc0 : 0 ≤ c := by
    exact div_nonneg (endpointSpacing_pos nodes q.castSucc).le
      (mul_nonneg (by norm_num) (sub_pos.mpr nodes.endpoints_lt).le)
  have hpow : c ^ (s.erase r).card ≤ ∏ j ∈ s.erase r, f j := by
    have h := Finset.prod_le_prod₀ (s := s.erase r)
      (f := fun _ ↦ c) (g := f)
      (fun _ _ ↦ hc0)
      (fun j hj ↦ hc j (Finset.mem_of_mem_erase hj))
    simpa using h
  have hcard : (s.erase r).card = d := by
    have hrs' : r ∈ s := hrs
    simp only [s, Finset.card_erase_of_mem hrs', Finset.card_erase_of_mem
      (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have hpow' : c ^ d ≤ ∏ j ∈ s.erase r, f j := by
    rwa [hcard] at hpow
  have hrR' : R ≤ f r := hrR
  have hprod : R * c ^ d ≤ ∏ j ∈ s, f j := by
    calc
      R * c ^ d ≤ f r * c ^ d :=
        mul_le_mul_of_nonneg_right hrR' (pow_nonneg hc0 d)
      _ ≤ f r * ∏ j ∈ s.erase r, f j :=
        mul_le_mul_of_nonneg_left hpow' (abs_nonneg _)
      _ = ∏ j ∈ s, f j := Finset.mul_prod_erase s f hrs
  simpa only [boundaryAmplification, s, f, c, R] using hprod

/-- The explicit source product estimate supplies the precise common
cardinal amplification premise needed by the finite-radius height lemma. -/
theorem adjacentCardinalAmplification_boundaryAmplification
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (q : Fin d) :
    AdjacentCardinalAmplification nodes q (boundaryAmplification nodes q) := by
  refine ⟨boundaryMidpoint nodes q, boundaryMidpoint_mem_lowerGap nodes q, ?_⟩
  intro x hx k
  have hxnodes : ∀ j : Fin (d + 2), j ≠ k → x ≠ nodes.point j := by
    intro j _hjk
    exact upperGap_point_ne_node nodes q hx j
  have htransport := abs_lagrangeFundamental_eval_transport nodes.toNodeFamily k
    (x := x) (y := boundaryMidpoint nodes q) hxnodes
  rw [htransport]
  have hprod := boundaryAmplification_le_factorProduct nodes q hx k
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hprod
    (abs_nonneg (lagrangeFundamental nodes.toNodeFamily k x))

/-- Quantitative amplification tends to infinity when the upper spacing
collapses and its lower neighbor is eventually bounded below. -/
theorem tendsto_boundaryAmplification_atTop_of_upperSpacing
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B) (q : Fin d)
    (hzero : Tendsto (fun m ↦ endpointSpacing (nodes m) q.succ)
      atTop (nhds 0))
    {delta : ℝ} (hdelta : 0 < delta)
    (hlower : ∀ᶠ m in atTop,
      delta ≤ endpointSpacing (nodes m) q.castSucc) :
    Tendsto (fun m ↦ boundaryAmplification (nodes m) q) atTop atTop := by
  let C : ℝ := (delta / 2) * (delta / (2 * (B - A))) ^ d
  have hD : 0 < B - A := sub_pos.mpr (nodes 0).endpoints_lt
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hpositive : ∀ᶠ m in atTop,
      endpointSpacing (nodes m) q.succ ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun m ↦ endpointSpacing_pos (nodes m) q.succ
  have hGT : Tendsto (fun m ↦ endpointSpacing (nodes m) q.succ)
      atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpositive⟩
  have hinv : Tendsto
      (fun m ↦ (endpointSpacing (nodes m) q.succ)⁻¹) atTop atTop :=
    hGT.inv_tendsto_nhdsGT_zero
  have hCinv : Tendsto
      (fun m ↦ C * (endpointSpacing (nodes m) q.succ)⁻¹) atTop atTop :=
    hinv.const_mul_atTop hC
  apply tendsto_atTop_mono' atTop _ hCinv
  filter_upwards [hlower] with m hm
  have hLowerPos : 0 < endpointSpacing (nodes m) q.castSucc :=
    endpointSpacing_pos (nodes m) q.castSucc
  have hUpperPos : 0 < endpointSpacing (nodes m) q.succ :=
    endpointSpacing_pos (nodes m) q.succ
  have hbase : delta / (2 * (B - A)) ≤
      endpointSpacing (nodes m) q.castSucc / (2 * (B - A)) := by
    exact div_le_div_of_nonneg_right hm (mul_nonneg (by norm_num) hD.le)
  have hpow : (delta / (2 * (B - A))) ^ d ≤
      (endpointSpacing (nodes m) q.castSucc / (2 * (B - A))) ^ d := by
    exact pow_le_pow_left₀ (by positivity) hbase d
  have hhalf : delta / 2 ≤ endpointSpacing (nodes m) q.castSucc / 2 := by
    linarith
  have hinner : (delta / 2) * (delta / (2 * (B - A))) ^ d ≤
      (endpointSpacing (nodes m) q.castSucc / 2) *
        (endpointSpacing (nodes m) q.castSucc / (2 * (B - A))) ^ d := by
    exact mul_le_mul hhalf hpow (by positivity) (by positivity)
  dsimp only [C]
  rw [boundaryAmplification, div_eq_mul_inv]
  calc
    (delta / 2 * (delta / (2 * (B - A))) ^ d) *
        (endpointSpacing (nodes m) q.succ)⁻¹ ≤
      ((endpointSpacing (nodes m) q.castSucc / 2) *
        (endpointSpacing (nodes m) q.castSucc / (2 * (B - A))) ^ d) *
          (endpointSpacing (nodes m) q.succ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinner (inv_nonneg.mpr hUpperPos.le)
    _ = (endpointSpacing (nodes m) q.castSucc *
          (2 * endpointSpacing (nodes m) q.succ)⁻¹) *
        (endpointSpacing (nodes m) q.castSucc / (2 * (B - A))) ^ d := by
      field_simp

/-- Source Lemma 4's analytic heart in finite-radius form: a common cardinal
amplification `K ≥ 1` forces the upper-minus-lower gap-height coordinate to
be at most `1 - K`. -/
theorem gapDifference_le_one_sub_of_adjacentCardinalAmplification
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (q : Fin d) {K : ℝ}
    (hK : 1 ≤ K) (hamp : AdjacentCardinalAmplification nodes q K) :
    gapDifference nodes q ≤ 1 - K := by
  rcases hamp with ⟨y, hy, hdom⟩
  obtain ⟨x, hx, heq⟩ :=
    exists_height_eq_lebesgueFunction_mem_openGap nodes (by
      have := q.isLt
      omega) q.succ
  have hsum :
      K * lebesgueFunction nodes.toNodeFamily x ≤
        lebesgueFunction nodes.toNodeFamily y :=
    mul_le_lebesgueFunction_of_cardinal_domination nodes.toNodeFamily
      (hdom x hx)
  have hlower :
      lebesgueFunction nodes.toNodeFamily y ≤ nodes.height q.castSucc :=
    lebesgueFunction_le_height nodes q.castSucc hy
  have hupper : nodes.height q.succ = lebesgueFunction nodes.toNodeFamily x := by
    exact heq
  have hone : 1 ≤ nodes.height q.succ := one_le_height nodes q.succ
  unfold gapDifference
  rw [hupper] at hone ⊢
  nlinarith

/-- A sequence-level finite-radius form of the source boundary argument.
Once amplifications tend to infinity, the norm of the selected coordinate of
the gap-difference map tends to infinity. -/
theorem tendsto_norm_gapDifference_atTop_of_amplification
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B) (q : Fin d)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (hamp : ∀ m, AdjacentCardinalAmplification (nodes m) q (K m)) :
    Tendsto (fun m ↦ ‖gapDifference (nodes m) q‖) atTop atTop := by
  refine tendsto_atTop.2 fun R ↦ ?_
  filter_upwards [hK.eventually (eventually_ge_atTop (max 1 (R + 1)))] with m hm
  have hKm : 1 ≤ K m := le_trans (le_max_left _ _) hm
  have hgap := gapDifference_le_one_sub_of_adjacentCardinalAmplification
    (nodes m) q hKm (hamp m)
  rw [Real.norm_eq_abs]
  have hneg : gapDifference (nodes m) q ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  have hR : R + 1 ≤ K m := le_trans (le_max_right _ _) hm
  linarith

/-! ## The reflected, right-neighbor estimate -/

/-- Cardinal amplification when the lower gap collapses and the upper gap is
the surviving neighbor. -/
def RightAdjacentCardinalAmplification {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) (K : ℝ) : Prop :=
  ∃ y ∈ closedGap nodes.toOrderedNodes q.succ,
    ∀ x ∈ openGap nodes.toOrderedNodes q.castSucc,
      ∀ k : Fin (d + 2),
        K * |lagrangeFundamental nodes.toNodeFamily k x| ≤
          |lagrangeFundamental nodes.toNodeFamily k y|

/-- Midpoint of the surviving upper neighbor. -/
def rightBoundaryMidpoint {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) : ℝ :=
  (nodes.point (gapLeftIndex q.succ) +
    nodes.point (gapRightIndex q.succ)) / 2

/-- Reflected amplification factor. -/
def rightBoundaryAmplification {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) : ℝ :=
  (endpointSpacing nodes q.succ /
      (2 * endpointSpacing nodes q.castSucc)) *
    (endpointSpacing nodes q.succ / (2 * (B - A))) ^ d

lemma rightBoundaryMidpoint_mem_upperGap {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) :
    rightBoundaryMidpoint nodes q ∈ closedGap nodes.toOrderedNodes q.succ := by
  have h := gap_left_lt_right nodes.toOrderedNodes q.succ
  constructor <;> unfold rightBoundaryMidpoint <;> linarith

lemma lowerGap_point_ne_node {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) (j : Fin (d + 2)) :
    x ≠ nodes.point j := by
  intro heq
  by_cases hj : j.val ≤ q.val
  · have hjleft : j ≤ gapLeftIndex q.castSucc := by
      change j.val ≤ q.val
      exact hj
    have := (nodes.strictMono.monotone hjleft).trans_lt hx.1
    rw [heq] at this
    exact (lt_irrefl _ this)
  · have hrightj : gapRightIndex q.castSucc ≤ j := by
      change q.val + 1 ≤ j.val
      omega
    have := hx.2.trans_le (nodes.strictMono.monotone hrightj)
    rw [heq] at this
    exact (lt_irrefl _ this)

lemma half_upperSpacing_le_rightMidpoint_distance {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) (j : Fin (d + 2)) :
    endpointSpacing nodes q.succ / 2 ≤
      |rightBoundaryMidpoint nodes q - nodes.point j| := by
  have hgap := gap_left_lt_right nodes.toOrderedNodes q.succ
  by_cases hj : j.val ≤ q.val + 1
  · have hjleft : j ≤ gapLeftIndex q.succ := by
      change j.val ≤ q.val + 1
      exact hj
    have hpoint := nodes.strictMono.monotone hjleft
    have hnonneg : 0 ≤ rightBoundaryMidpoint nodes q - nodes.point j := by
      unfold rightBoundaryMidpoint
      linarith
    rw [abs_of_nonneg hnonneg]
    unfold endpointSpacing rightBoundaryMidpoint
    linarith
  · have hrightj : gapRightIndex q.succ ≤ j := by
      change q.val + 2 ≤ j.val
      omega
    have hpoint := nodes.strictMono.monotone hrightj
    have hnonpos : rightBoundaryMidpoint nodes q - nodes.point j ≤ 0 := by
      unfold rightBoundaryMidpoint
      linarith
    rw [abs_of_nonpos hnonpos]
    unfold endpointSpacing rightBoundaryMidpoint
    linarith

lemma lowerGap_distance_le_intervalLength {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) (j : Fin (d + 2)) :
    |x - nodes.point j| ≤ B - A := by
  have hAj : A ≤ nodes.point j := by
    calc
      A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
      _ ≤ nodes.point j := nodes.strictMono.monotone (by
        simp [endpointLeftIndex])
  have hjB : nodes.point j ≤ B := by
    calc
      nodes.point j ≤ nodes.point (endpointRightIndex d) :=
        nodes.strictMono.monotone (by
          change j.val ≤ d + 1
          omega)
      _ = B := nodes.right_endpoint
  have hAx : A < x := by
    calc
      A = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
      _ ≤ nodes.point (gapLeftIndex q.castSucc) :=
        nodes.strictMono.monotone (by simp [endpointLeftIndex])
      _ < x := hx.1
  have hxB : x < B := by
    calc
      x < nodes.point (gapRightIndex q.castSucc) := hx.2
      _ ≤ nodes.point (endpointRightIndex d) :=
        nodes.strictMono.monotone (by
          simp [Fin.le_iff_val_le_val, endpointRightIndex])
      _ = B := nodes.right_endpoint
  rw [abs_le]
  constructor <;> linarith

lemma rightBoundary_base_le_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) (j : Fin (d + 2)) :
    endpointSpacing nodes q.succ / (2 * (B - A)) ≤
      |(rightBoundaryMidpoint nodes q - nodes.point j) /
        (x - nodes.point j)| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.succ).le
  · exact sub_pos.mpr nodes.endpoints_lt
  · exact abs_pos.mpr (sub_ne_zero.mpr (lowerGap_point_ne_node nodes q hx j))
  · exact half_upperSpacing_le_rightMidpoint_distance nodes q j
  · exact lowerGap_distance_le_intervalLength nodes q hx j

lemma rightBoundary_ratio_le_common_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) :
    endpointSpacing nodes q.succ /
        (2 * endpointSpacing nodes q.castSucc) ≤
      |(rightBoundaryMidpoint nodes q -
          nodes.point (gapRightIndex q.castSucc)) /
        (x - nodes.point (gapRightIndex q.castSucc))| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.succ).le
  · exact endpointSpacing_pos nodes q.castSucc
  · exact abs_pos.mpr (sub_ne_zero.mpr
      (lowerGap_point_ne_node nodes q hx (gapRightIndex q.castSucc)))
  · exact half_upperSpacing_le_rightMidpoint_distance nodes q
      (gapRightIndex q.castSucc)
  · rw [abs_of_neg (sub_neg.mpr hx.2)]
    unfold endpointSpacing
    linarith [hx.1]

lemma rightBoundary_ratio_le_lowerLeft_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) :
    endpointSpacing nodes q.succ /
        (2 * endpointSpacing nodes q.castSucc) ≤
      |(rightBoundaryMidpoint nodes q -
          nodes.point (gapLeftIndex q.castSucc)) /
        (x - nodes.point (gapLeftIndex q.castSucc))| := by
  rw [abs_div]
  apply half_div_le_div_of_bounds
  · exact (endpointSpacing_pos nodes q.succ).le
  · exact endpointSpacing_pos nodes q.castSucc
  · exact abs_pos.mpr (sub_ne_zero.mpr
      (lowerGap_point_ne_node nodes q hx (gapLeftIndex q.castSucc)))
  · exact half_upperSpacing_le_rightMidpoint_distance nodes q
      (gapLeftIndex q.castSucc)
  · rw [abs_of_pos (sub_pos.mpr hx.1)]
    unfold endpointSpacing
    linarith [hx.2]

lemma exists_rightBoundary_ratio_factor {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) (k : Fin (d + 2)) :
    ∃ r ∈ Finset.univ.erase k,
      endpointSpacing nodes q.succ /
          (2 * endpointSpacing nodes q.castSucc) ≤
        |(rightBoundaryMidpoint nodes q - nodes.point r) /
          (x - nodes.point r)| := by
  by_cases hk : gapRightIndex q.castSucc = k
  · refine ⟨gapLeftIndex q.castSucc, ?_,
      rightBoundary_ratio_le_lowerLeft_factor nodes q hx⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    apply (gapLeftIndex_lt_rightIndex (n := d + 2) q.castSucc).ne
    rw [h, hk]
  · exact ⟨gapRightIndex q.castSucc, by simp [hk],
      rightBoundary_ratio_le_common_factor nodes q hx⟩

lemma rightBoundaryAmplification_le_factorProduct {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (q : Fin d) {x : ℝ}
    (hx : x ∈ openGap nodes.toOrderedNodes q.castSucc) (k : Fin (d + 2)) :
    rightBoundaryAmplification nodes q ≤
      ∏ j ∈ Finset.univ.erase k,
        |(rightBoundaryMidpoint nodes q - nodes.point j) /
          (x - nodes.point j)| := by
  classical
  let s : Finset (Fin (d + 2)) := Finset.univ.erase k
  let f : Fin (d + 2) → ℝ := fun j ↦
    |(rightBoundaryMidpoint nodes q - nodes.point j) / (x - nodes.point j)|
  let c : ℝ := endpointSpacing nodes q.succ / (2 * (B - A))
  let R : ℝ := endpointSpacing nodes q.succ /
    (2 * endpointSpacing nodes q.castSucc)
  obtain ⟨r, hrs, hrR⟩ := exists_rightBoundary_ratio_factor nodes q hx k
  have hc : ∀ j ∈ s, c ≤ f j := by
    intro j _hj
    exact rightBoundary_base_le_factor nodes q hx j
  have hc0 : 0 ≤ c := by
    exact div_nonneg (endpointSpacing_pos nodes q.succ).le
      (mul_nonneg (by norm_num) (sub_pos.mpr nodes.endpoints_lt).le)
  have hpow : c ^ (s.erase r).card ≤ ∏ j ∈ s.erase r, f j := by
    have h := Finset.prod_le_prod₀ (s := s.erase r)
      (f := fun _ ↦ c) (g := f)
      (fun _ _ ↦ hc0)
      (fun j hj ↦ hc j (Finset.mem_of_mem_erase hj))
    simpa using h
  have hcard : (s.erase r).card = d := by
    have hrs' : r ∈ s := hrs
    simp only [s, Finset.card_erase_of_mem hrs', Finset.card_erase_of_mem
      (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have hpow' : c ^ d ≤ ∏ j ∈ s.erase r, f j := by rwa [hcard] at hpow
  have hprod : R * c ^ d ≤ ∏ j ∈ s, f j := by
    calc
      R * c ^ d ≤ f r * c ^ d :=
        mul_le_mul_of_nonneg_right hrR (pow_nonneg hc0 d)
      _ ≤ f r * ∏ j ∈ s.erase r, f j :=
        mul_le_mul_of_nonneg_left hpow' (abs_nonneg _)
      _ = ∏ j ∈ s, f j := Finset.mul_prod_erase s f hrs
  simpa only [rightBoundaryAmplification, s, f, c, R] using hprod

theorem rightAdjacentCardinalAmplification_rightBoundaryAmplification
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (q : Fin d) :
    RightAdjacentCardinalAmplification nodes q
      (rightBoundaryAmplification nodes q) := by
  refine ⟨rightBoundaryMidpoint nodes q, rightBoundaryMidpoint_mem_upperGap nodes q, ?_⟩
  intro x hx k
  have hxnodes : ∀ j : Fin (d + 2), j ≠ k → x ≠ nodes.point j := by
    intro j _hjk
    exact lowerGap_point_ne_node nodes q hx j
  have htransport := abs_lagrangeFundamental_eval_transport nodes.toNodeFamily k
    (x := x) (y := rightBoundaryMidpoint nodes q) hxnodes
  rw [htransport]
  have hprod := rightBoundaryAmplification_le_factorProduct nodes q hx k
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hprod
    (abs_nonneg (lagrangeFundamental nodes.toNodeFamily k x))

/-- Reflected finite-radius height separation. -/
theorem gapDifference_ge_sub_one_of_rightAdjacentCardinalAmplification
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (q : Fin d) {K : ℝ}
    (hK : 1 ≤ K) (hamp : RightAdjacentCardinalAmplification nodes q K) :
    K - 1 ≤ gapDifference nodes q := by
  rcases hamp with ⟨y, hy, hdom⟩
  obtain ⟨x, hx, heq⟩ :=
    exists_height_eq_lebesgueFunction_mem_openGap nodes (by
      have := q.isLt
      omega) q.castSucc
  have hsum : K * lebesgueFunction nodes.toNodeFamily x ≤
      lebesgueFunction nodes.toNodeFamily y :=
    mul_le_lebesgueFunction_of_cardinal_domination nodes.toNodeFamily (hdom x hx)
  have hupp : lebesgueFunction nodes.toNodeFamily y ≤ nodes.height q.succ :=
    lebesgueFunction_le_height nodes q.succ hy
  have hlower : nodes.height q.castSucc = lebesgueFunction nodes.toNodeFamily x := heq
  have hone : 1 ≤ nodes.height q.castSucc := one_le_height nodes q.castSucc
  unfold gapDifference
  rw [hlower] at hone ⊢
  nlinarith

theorem tendsto_rightBoundaryAmplification_atTop_of_lowerSpacing
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B) (q : Fin d)
    (hzero : Tendsto (fun m ↦ endpointSpacing (nodes m) q.castSucc)
      atTop (nhds 0))
    {delta : ℝ} (hdelta : 0 < delta)
    (hupper : ∀ᶠ m in atTop, delta ≤ endpointSpacing (nodes m) q.succ) :
    Tendsto (fun m ↦ rightBoundaryAmplification (nodes m) q) atTop atTop := by
  let C : ℝ := (delta / 2) * (delta / (2 * (B - A))) ^ d
  have hD : 0 < B - A := sub_pos.mpr (nodes 0).endpoints_lt
  have hC : 0 < C := by dsimp [C]; positivity
  have hpositive : ∀ᶠ m in atTop,
      endpointSpacing (nodes m) q.castSucc ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun m ↦ endpointSpacing_pos (nodes m) q.castSucc
  have hGT : Tendsto (fun m ↦ endpointSpacing (nodes m) q.castSucc)
      atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpositive⟩
  have hinv : Tendsto (fun m ↦ (endpointSpacing (nodes m) q.castSucc)⁻¹)
      atTop atTop := hGT.inv_tendsto_nhdsGT_zero
  have hCinv : Tendsto
      (fun m ↦ C * (endpointSpacing (nodes m) q.castSucc)⁻¹) atTop atTop :=
    hinv.const_mul_atTop hC
  apply tendsto_atTop_mono' atTop _ hCinv
  filter_upwards [hupper] with m hm
  have hLowerPos : 0 < endpointSpacing (nodes m) q.castSucc :=
    endpointSpacing_pos (nodes m) q.castSucc
  have hUpperPos : 0 < endpointSpacing (nodes m) q.succ :=
    endpointSpacing_pos (nodes m) q.succ
  have hbase : delta / (2 * (B - A)) ≤
      endpointSpacing (nodes m) q.succ / (2 * (B - A)) := by
    exact div_le_div_of_nonneg_right hm (mul_nonneg (by norm_num) hD.le)
  have hpow : (delta / (2 * (B - A))) ^ d ≤
      (endpointSpacing (nodes m) q.succ / (2 * (B - A))) ^ d := by
    exact pow_le_pow_left₀ (by positivity) hbase d
  have hhalf : delta / 2 ≤ endpointSpacing (nodes m) q.succ / 2 := by linarith
  have hinner : (delta / 2) * (delta / (2 * (B - A))) ^ d ≤
      (endpointSpacing (nodes m) q.succ / 2) *
        (endpointSpacing (nodes m) q.succ / (2 * (B - A))) ^ d := by
    exact mul_le_mul hhalf hpow (by positivity) (by positivity)
  dsimp only [C]
  rw [rightBoundaryAmplification, div_eq_mul_inv]
  calc
    (delta / 2 * (delta / (2 * (B - A))) ^ d) *
        (endpointSpacing (nodes m) q.castSucc)⁻¹ ≤
      ((endpointSpacing (nodes m) q.succ / 2) *
        (endpointSpacing (nodes m) q.succ / (2 * (B - A))) ^ d) *
          (endpointSpacing (nodes m) q.castSucc)⁻¹ :=
      mul_le_mul_of_nonneg_right hinner (inv_nonneg.mpr hLowerPos.le)
    _ = (endpointSpacing (nodes m) q.succ *
          (2 * endpointSpacing (nodes m) q.castSucc)⁻¹) *
        (endpointSpacing (nodes m) q.succ / (2 * (B - A))) ^ d := by
      field_simp

theorem tendsto_norm_gapDifference_atTop_of_rightAmplification
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B) (q : Fin d)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (hamp : ∀ m, RightAdjacentCardinalAmplification (nodes m) q (K m)) :
    Tendsto (fun m ↦ ‖gapDifference (nodes m) q‖) atTop atTop := by
  refine tendsto_atTop.2 fun R ↦ ?_
  filter_upwards [hK.eventually (eventually_ge_atTop (max 1 (R + 1)))] with m hm
  have hKm : 1 ≤ K m := le_trans (le_max_left _ _) hm
  have hgap := gapDifference_ge_sub_one_of_rightAdjacentCardinalAmplification
    (nodes m) q hKm (hamp m)
  rw [Real.norm_eq_abs]
  have hpos : 0 ≤ gapDifference (nodes m) q := by linarith
  rw [abs_of_nonneg hpos]
  have hR : R + 1 ≤ K m := le_trans (le_max_right _ _) hm
  linarith

/-! ## Boundary/properness interfaces -/

/-- Sequential escape when an upper gap collapses while its immediate lower
neighbor remains nondegenerate. -/
def LeftNeighborBoundaryEscapeStatement (d : ℕ) (A B : ℝ) : Prop :=
  ∀ (nodes : ℕ → EndpointArray d A B) (q : Fin d),
    Tendsto (fun m ↦ endpointSpacing (nodes m) q.succ) atTop (nhds 0) →
    (∃ δ > 0, ∀ᶠ m in atTop, δ ≤ endpointSpacing (nodes m) q.castSucc) →
    Tendsto (fun m ↦ ‖gapDifference (nodes m) q‖) atTop atTop

/-- Reflected sequential escape: the lower gap collapses while its immediate
upper neighbor remains nondegenerate.  This is deliberately a proposition,
not an asserted theorem; it is the exact remaining mirror estimate. -/
def RightNeighborBoundaryEscapeStatement (d : ℕ) (A B : ℝ) : Prop :=
  ∀ (nodes : ℕ → EndpointArray d A B) (q : Fin d),
    Tendsto (fun m ↦ endpointSpacing (nodes m) q.castSucc) atTop (nhds 0) →
    (∃ δ > 0, ∀ᶠ m in atTop, δ ≤ endpointSpacing (nodes m) q.succ) →
    Tendsto (fun m ↦ ‖gapDifference (nodes m) q‖) atTop atTop

/-- The left-neighbor boundary escape statement is completely discharged by
the explicit product estimate.  This includes collapse of the right endpoint
gap; the reflected right-neighbor case is the remaining ingredient for an
all-faces properness theorem. -/
theorem boundaryEscape_leftNeighbor (d : ℕ) (A B : ℝ) :
    LeftNeighborBoundaryEscapeStatement d A B := by
  intro nodes q hzero hdelta
  rcases hdelta with ⟨delta, hdelta, hlower⟩
  have hK := tendsto_boundaryAmplification_atTop_of_upperSpacing
    nodes q hzero hdelta hlower
  exact tendsto_norm_gapDifference_atTop_of_amplification nodes q
    (fun m ↦ boundaryAmplification (nodes m) q) hK
    (fun m ↦ adjacentCardinalAmplification_boundaryAmplification (nodes m) q)

/-- Reflected right-neighbor escape, proved by transporting every cardinal
function from the collapsing lower gap to the midpoint of the surviving upper
gap. -/
theorem boundaryEscape_rightNeighbor (d : ℕ) (A B : ℝ) :
    RightNeighborBoundaryEscapeStatement d A B := by
  intro nodes q hzero hdelta
  rcases hdelta with ⟨delta, hdelta, hupper⟩
  have hK := tendsto_rightBoundaryAmplification_atTop_of_lowerSpacing
    nodes q hzero hdelta hupper
  exact tendsto_norm_gapDifference_atTop_of_rightAmplification nodes q
    (fun m ↦ rightBoundaryAmplification (nodes m) q) hK
    (fun m ↦ rightAdjacentCardinalAmplification_rightBoundaryAmplification
      (nodes m) q)

/-! ## Selection from a limiting boundary spacing profile -/

/-- A nonnegative finite chain containing both a zero and a positive entry
has an adjacent zero/positive transition. -/
lemma exists_adjacent_zero_positive {d : ℕ} (s : Fin (d + 1) → ℝ)
    (hs : ∀ g, 0 ≤ s g) (hzero : ∃ g, s g = 0) (hpos : ∃ g, 0 < s g) :
    ∃ q : Fin d,
      (0 < s q.castSucc ∧ s q.succ = 0) ∨
        (s q.castSucc = 0 ∧ 0 < s q.succ) := by
  induction d with
  | zero =>
      obtain ⟨z, hz⟩ := hzero
      obtain ⟨p, hp⟩ := hpos
      have hz0 : z = 0 := Fin.eq_zero z
      have hp0 : p = 0 := Fin.eq_zero p
      rw [hz0] at hz
      rw [hp0, hz] at hp
      exact (lt_irrefl 0 hp).elim
  | succ d ih =>
      let tail : Fin (d + 1) → ℝ := fun i ↦ s i.succ
      by_cases h0 : s 0 = 0
      · by_cases h1 : s (Fin.succ 0) = 0
        · have htailZero : ∃ g, tail g = 0 := ⟨0, h1⟩
          obtain ⟨p, hp⟩ := hpos
          have hp0 : p ≠ 0 := by
            intro hpzero
            subst p
            rw [h0] at hp
            exact (lt_irrefl 0 hp)
          obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.mpr hp0
          have htailPos : ∃ g, 0 < tail g := ⟨p', hp⟩
          obtain ⟨q, hq⟩ := ih tail (fun g ↦ hs g.succ) htailZero htailPos
          refine ⟨q.succ, ?_⟩
          simpa [tail] using hq
        · refine ⟨0, Or.inr ⟨h0, ?_⟩⟩
          exact lt_of_le_of_ne (hs (Fin.succ 0)) (Ne.symm h1)
      · have h0pos : 0 < s 0 := lt_of_le_of_ne (hs 0) (Ne.symm h0)
        by_cases h1 : s (Fin.succ 0) = 0
        · exact ⟨0, Or.inl ⟨h0pos, h1⟩⟩
        · have htailPos : ∃ g, 0 < tail g :=
            ⟨0, lt_of_le_of_ne (hs (Fin.succ 0)) (Ne.symm h1)⟩
          obtain ⟨z, hz⟩ := hzero
          have hz0 : z ≠ 0 := by
            intro hzzero
            subst z
            exact h0 hz
          obtain ⟨z', rfl⟩ := Fin.exists_succ_eq.mpr hz0
          have htailZero : ∃ g, tail g = 0 := ⟨z', hz⟩
          obtain ⟨q, hq⟩ := ih tail (fun g ↦ hs g.succ) htailZero htailPos
          refine ⟨q.succ, ?_⟩
          simpa [tail] using hq

/-- Coordinatewise convergence of the positive spacing vectors to a genuine
boundary profile forces one fixed adjacent coordinate of `gapDifference` to
escape.  This is a whole-sequence result because the boundary profile itself
is assumed to be the whole-sequence limit. -/
theorem exists_coordinate_escape_of_boundarySpacingProfile
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B)
    (s : Fin (d + 1) → ℝ)
    (hconv : ∀ g, Tendsto (fun m ↦ endpointSpacing (nodes m) g) atTop (nhds (s g)))
    (hs : ∀ g, 0 ≤ s g) (hzero : ∃ g, s g = 0) (hpos : ∃ g, 0 < s g) :
    ∃ q : Fin d,
      Tendsto (fun m ↦ ‖gapDifference (nodes m) q‖) atTop atTop := by
  obtain ⟨q, hq⟩ := exists_adjacent_zero_positive s hs hzero hpos
  refine ⟨q, ?_⟩
  rcases hq with hleft | hright
  · have hzero' : Tendsto (fun m ↦ endpointSpacing (nodes m) q.succ)
        atTop (nhds 0) := by simpa [hleft.2] using hconv q.succ
    have hevent : ∀ᶠ m in atTop,
        s q.castSucc / 2 ≤ endpointSpacing (nodes m) q.castSucc :=
      ((hconv q.castSucc).eventually_const_lt (half_lt_self hleft.1)).mono
        fun _ h ↦ h.le
    exact boundaryEscape_leftNeighbor d A B nodes q hzero'
      ⟨s q.castSucc / 2, half_pos hleft.1, hevent⟩
  · have hzero' : Tendsto (fun m ↦ endpointSpacing (nodes m) q.castSucc)
        atTop (nhds 0) := by simpa [hright.1] using hconv q.castSucc
    have hevent : ∀ᶠ m in atTop,
        s q.succ / 2 ≤ endpointSpacing (nodes m) q.succ :=
      ((hconv q.succ).eventually_const_lt (half_lt_self hright.2)).mono
        fun _ h ↦ h.le
    exact boundaryEscape_rightNeighbor d A B nodes q hzero'
      ⟨s q.succ / 2, half_pos hright.2, hevent⟩

/-- The norm of the full finite gap-difference vector escapes whenever one
fixed coordinate does. -/
theorem tendsto_norm_gapDifference_atTop_of_boundarySpacingProfile
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B)
    (s : Fin (d + 1) → ℝ)
    (hconv : ∀ g, Tendsto (fun m ↦ endpointSpacing (nodes m) g) atTop (nhds (s g)))
    (hs : ∀ g, 0 ≤ s g) (hzero : ∃ g, s g = 0) (hpos : ∃ g, 0 < s g) :
    Tendsto (fun m ↦ ‖gapDifference (nodes m)‖) atTop atTop := by
  obtain ⟨q, hq⟩ := exists_coordinate_escape_of_boundarySpacingProfile
    nodes s hconv hs hzero hpos
  exact tendsto_atTop_mono
    (fun m ↦ norm_le_pi_norm (gapDifference (nodes m)) q) hq

/-! ## Compact spacing extraction and the precise sequential residue -/

/-- Closed coordinate box containing every spacing vector. -/
def closedSpacingBox (d : ℕ) (A B : ℝ) : Set (Fin (d + 1) → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc 0 (B - A)

lemma isCompact_closedSpacingBox (d : ℕ) (A B : ℝ) :
    IsCompact (closedSpacingBox d A B) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma endpointSpacing_mem_closedSpacingBox {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) :
    endpointSpacing nodes ∈ closedSpacingBox d A B := by
  intro g _hg
  constructor
  · exact (endpointSpacing_pos nodes g).le
  · calc
      endpointSpacing nodes g ≤ ∑ i, endpointSpacing nodes i :=
        Finset.single_le_sum
          (fun i _ ↦ (endpointSpacing_pos nodes i).le) (Finset.mem_univ g)
      _ = B - A := sum_endpointSpacing nodes

/-- Every endpoint-array sequence has a subsequence whose complete spacing
vector converges in the closed simplex. -/
theorem exists_convergent_spacing_subsequence
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B) :
    ∃ (s : Fin (d + 1) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ g, Tendsto (fun m ↦ endpointSpacing (nodes (φ m)) g)
        atTop (nhds (s g))) ∧
      (∀ g, 0 ≤ s g) ∧
      ∑ g, s g = B - A := by
  obtain ⟨s, hsbox, φ, hφ, hlim⟩ :=
    (isCompact_closedSpacingBox d A B).tendsto_subseq
      (fun m ↦ endpointSpacing_mem_closedSpacingBox (nodes m))
  have hcoord : ∀ g, Tendsto (fun m ↦ endpointSpacing (nodes (φ m)) g)
      atTop (nhds (s g)) := by
    intro g
    have h := (tendsto_pi_nhds.mp hlim) g
    simpa only [Function.comp_apply] using h
  have hsumlim : Tendsto
      (fun m ↦ ∑ g, endpointSpacing (nodes (φ m)) g)
      atTop (nhds (∑ g, s g)) :=
    tendsto_finsetSum Finset.univ fun g _ ↦ hcoord g
  have hsumlim' : Tendsto (fun _ : ℕ ↦ B - A)
      atTop (nhds (∑ g, s g)) := by
    simpa only [sum_endpointSpacing] using hsumlim
  have hsum : ∑ g, s g = B - A :=
    tendsto_nhds_unique hsumlim' tendsto_const_nhds
  exact ⟨s, φ, hφ, hcoord, fun g ↦ (hsbox g (Set.mem_univ g)).1, hsum⟩

/-- A sequence has no convergent subsequence in the open endpoint-array
space.  This is a sequential escape hypothesis, not yet a topological
properness assertion. -/
def HasNoConvergentEndpointSubsequence {d : ℕ} {A B : ℝ}
    (nodes : ℕ → EndpointArray d A B) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ limit : EndpointArray d A B,
    ¬ Tendsto (fun m ↦ nodes (φ m)) atTop (nhds limit)

/-- Under sequential escape from the open simplex, compact spacing
extraction necessarily lands on its boundary.  If every limiting spacing
were positive, the committed spacing homeomorphism would reconstruct a
convergent endpoint-array subsequence. -/
theorem exists_boundary_spacing_subsequence_of_noConvergentEndpointSubsequence
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B)
    (hno : HasNoConvergentEndpointSubsequence nodes) :
    ∃ (s : Fin (d + 1) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ g, Tendsto (fun m ↦ endpointSpacing (nodes (φ m)) g)
        atTop (nhds (s g))) ∧
      (∀ g, 0 ≤ s g) ∧ (∃ g, s g = 0) ∧ (∃ g, 0 < s g) := by
  obtain ⟨s, φ, hφ, hconv, hs, hsum⟩ := exists_convergent_spacing_subsequence nodes
  have hzero : ∃ g, s g = 0 := by
    by_contra h
    push Not at h
    have hspos : ∀ g, 0 < s g := fun g ↦ lt_of_le_of_ne (hs g) (Ne.symm (h g))
    let σ : {v : Fin (d + 1) → ℝ // v ∈ positiveSpacingSimplex d (B - A)} :=
      ⟨s, hspos, hsum⟩
    have hsub : Tendsto
        (fun m ↦ ⟨endpointSpacing (nodes (φ m)),
          endpointSpacing_mem_positiveSpacingSimplex (nodes (φ m))⟩)
        atTop (nhds σ) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_pi_nhds.mpr hconv
    have hAB : AdmissibleInterval A B := (nodes 0).admissibleInterval
    have hnodes :=
      ((endpointArraySpacingHomeomorph hAB).continuous_invFun.tendsto σ).comp hsub
    have hnodes' : Tendsto (fun m ↦ nodes (φ m)) atTop
        (nhds (endpointArrayOfSpacings hAB σ)) := by
      change Tendsto
        (fun m ↦ endpointArrayOfSpacings hAB
          ⟨endpointSpacing (nodes (φ m)),
            endpointSpacing_mem_positiveSpacingSimplex (nodes (φ m))⟩)
        atTop (nhds (endpointArrayOfSpacings hAB σ)) at hnodes
      simpa only [endpointArrayOfSpacings_endpointSpacing] using hnodes
    exact hno φ hφ (endpointArrayOfSpacings hAB σ) hnodes'
  have hpos : ∃ g, 0 < s g := by
    have hp := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun g _ ↦ hs g)).mp (by
        rw [hsum]
        exact sub_pos.mpr (nodes 0).endpoints_lt)
    obtain ⟨g, _hgmem, hg⟩ := hp
    exact ⟨g, hg⟩
  exact ⟨s, φ, hφ, hconv, hs, hzero, hpos⟩

/-- What the compactness reduction proves without any further uniformity
argument: every endpoint-array sequence with no convergent open-simplex
subsequence has a subsequence along which the full gap-difference norm tends
to infinity. -/
theorem exists_subsequence_tendsto_norm_gapDifference_atTop
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B)
    (hno : HasNoConvergentEndpointSubsequence nodes) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ ‖gapDifference (nodes (φ m))‖) atTop atTop := by
  obtain ⟨s, φ, hφ, hconv, hs, hzero, hpos⟩ :=
    exists_boundary_spacing_subsequence_of_noConvergentEndpointSubsequence nodes hno
  exact ⟨φ, hφ,
    tendsto_norm_gapDifference_atTop_of_boundarySpacingProfile
      (fun m ↦ nodes (φ m)) s hconv hs hzero hpos⟩

/-- Sequential properness kernel: if a sequence has no convergent subsequence
in the open endpoint-array simplex, then the norm of its full gap-difference
vector tends to infinity along the whole sequence.  The proof upgrades the
subsequential boundary result by applying it to any hypothetical frequently
bounded subsequence. -/
theorem tendsto_norm_gapDifference_atTop_of_noConvergentEndpointSubsequence
    {d : ℕ} {A B : ℝ} (nodes : ℕ → EndpointArray d A B)
    (hno : HasNoConvergentEndpointSubsequence nodes) :
    Tendsto (fun m ↦ ‖gapDifference (nodes m)‖) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  by_contra hR
  have hfreq : ∃ᶠ m in atTop, ¬ R ≤ ‖gapDifference (nodes m)‖ := by
    exact Filter.not_eventually.mp hR
  obtain ⟨φ, hφ, hbound⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hnoφ : HasNoConvergentEndpointSubsequence (fun m ↦ nodes (φ m)) := by
    intro ψ hψ limit hlim
    apply hno (φ ∘ ψ) (hφ.comp hψ) limit
    simpa only [Function.comp_apply] using hlim
  obtain ⟨ψ, _hψ, hescape⟩ :=
    exists_subsequence_tendsto_norm_gapDifference_atTop
      (fun m ↦ nodes (φ m)) hnoφ
  have hevent := hescape.eventually_ge_atTop R
  obtain ⟨m, hm⟩ := hevent.exists
  exact hbound (ψ m) hm

/-- The genuine topological properness target.  It is kept as a proposition:
upgrading the checked sequential escape theorem to `IsProperMap` additionally
requires the continuity of the gap-height map and the appropriate
metrizable/locally compact properness bridge. -/
def GapDifferenceTopologicalPropernessStatement (d : ℕ) (A B : ℝ) : Prop :=
  IsProperMap (gapDifference : EndpointArray d A B → Fin d → ℝ)

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Properness.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# From sequential boundary escape to properness

`Boundary` proves that every endpoint-array sequence with no convergent
subsequence has gap-difference norm tending to infinity.  This file supplies
the standard finite-dimensional topological bridge: conditional only on
continuity of `gapDifference`, compact target sets have compact preimages.

The proof does not identify sequential escape with properness by fiat.  It
uses the committed Euclidean homeomorphism of the endpoint-array simplex,
proves sequential compactness of the image of each compact preimage, and then
uses metrizability of the finite-dimensional function space.
-/

namespace DeBoorPinkus

open _root_.Filter _root_.Topology

noncomputable section

/-- A compact set in the finite-dimensional target has a uniform norm
bound.  This small wrapper keeps the contradiction in the properness proof
explicit. -/
lemma exists_norm_bound_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) :
    ∃ C : ℝ, ∀ y ∈ K, ‖y‖ ≤ C :=
  (isBounded_iff_forall_norm_le (s := K)).mp hK.isBounded

/-- Conditional compact-preimage bridge for `gapDifference`.

Continuity is used only to show that the limit of a convergent endpoint-array
subsequence remains in the preimage of the closed compact target set.  The
existence of the subsequence comes from the checked sequential boundary
escape theorem in `Boundary`. -/
theorem isCompact_preimage_gapDifference_of_continuous
    {d : ℕ} {A B : ℝ}
    (hcont : Continuous
      (gapDifference : EndpointArray d A B → Fin d → ℝ))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsCompact
      ((gapDifference : EndpointArray d A B → Fin d → ℝ) ⁻¹' K) := by
  classical
  let S : Set (EndpointArray d A B) :=
    (gapDifference : EndpointArray d A B → Fin d → ℝ) ⁻¹' K
  by_cases hSne : S.Nonempty
  · let base : EndpointArray d A B := hSne.some
    have hAB : AdmissibleInterval A B := base.admissibleInterval
    let e : EndpointArray d A B ≃ₜ (Fin d → ℝ) :=
      endpointArrayLogRatioHomeomorph hAB
    have himageSeq : IsSeqCompact (e '' S) := by
      intro z hz
      let nodes : ℕ → EndpointArray d A B := fun m ↦ e.symm (z m)
      have hnodesMem : ∀ m, nodes m ∈ S := by
        intro m
        obtain ⟨x, hxS, hx⟩ := hz m
        have hnodes : nodes m = x := by
          apply e.injective
          simp only [nodes, Homeomorph.apply_symm_apply, hx]
        simpa only [hnodes] using hxS
      have hnotNo : ¬ HasNoConvergentEndpointSubsequence nodes := by
        intro hno
        have hescape :=
          tendsto_norm_gapDifference_atTop_of_noConvergentEndpointSubsequence
            nodes hno
        obtain ⟨C, hC⟩ := exists_norm_bound_of_isCompact hK
        obtain ⟨m, hm⟩ := (hescape.eventually_ge_atTop (C + 1)).exists
        have hmem : gapDifference (nodes m) ∈ K := hnodesMem m
        linarith [hC (gapDifference (nodes m)) hmem]
      unfold HasNoConvergentEndpointSubsequence at hnotNo
      push Not at hnotNo
      obtain ⟨φ, hφ, limit, hlim⟩ := hnotNo
      have hlimitS : limit ∈ S := by
        apply hK.isClosed.mem_of_tendsto
          ((hcont.tendsto limit).comp hlim)
        exact Eventually.of_forall fun m ↦ hnodesMem (φ m)
      refine ⟨e limit, ⟨limit, hlimitS, rfl⟩, φ, hφ, ?_⟩
      have heLim := (e.continuous.tendsto limit).comp hlim
      convert heLim using 1
      funext m
      exact (e.apply_symm_apply (z (φ m))).symm
    have himageCompact : IsCompact (e '' S) := himageSeq.isCompact
    have hSCompact : IsCompact S := e.isCompact_image.mp himageCompact
    exact hSCompact
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    change IsCompact S
    rw [hSempty]
    exact isCompact_empty

/-- The promised one-line packaging: once continuity of gap heights (and
hence of `gapDifference`) is available, the de Boor--Pinkus difference map is
proper. -/
theorem gapDifference_isProperMap_of_continuous
    {d : ℕ} {A B : ℝ}
    (hcont : Continuous
      (gapDifference : EndpointArray d A B → Fin d → ℝ)) :
    IsProperMap
      (gapDifference : EndpointArray d A B → Fin d → ℝ) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, ?_⟩
  intro K hK
  exact isCompact_preimage_gapDifference_of_continuous hcont hK

/-- Ordinary proposition interface for the only remaining input.  No
inhabitant is asserted here; the active height/Jacobian lane may discharge it
without changing the properness proof. -/
def GapDifferenceContinuityStatement (d : ℕ) (A B : ℝ) : Prop :=
  Continuous (gapDifference : EndpointArray d A B → Fin d → ℝ)

/-- Continuity-to-properness packaging in the exact project-level proposition
language reserved by `Boundary`. -/
theorem gapDifference_topologicalProperness_of_continuity
    {d : ℕ} {A B : ℝ} :
    GapDifferenceContinuityStatement d A B →
      GapDifferenceTopologicalPropernessStatement d A B :=
  gapDifference_isProperMap_of_continuous

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/GlobalHomeomorph.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The global-topology step in the de Boor--Pinkus argument

This file isolates the standard global inversion theorem needed after the
Jacobian and boundary arguments.  A proper local homeomorphism of a
finite-dimensional real vector space is a covering map.  Its image is both
open and closed, hence (because the target is connected) it is surjective.
A covering of a simply connected target by a connected total space has one
sheet, so the map is a homeomorphism.

The proof below spells out all three bridges.  In particular, it does not
replace properness by local injectivity or assume the desired global
bijectivity under another name.
-/

namespace DeBoorPinkus

open _root_.Function _root_.Topology

noncomputable section

/-! ## Proper local homeomorphisms are covering maps -/

/-- A proper local homeomorphism between Hausdorff spaces is a covering map.

Properness makes the map closed and makes each point fiber compact.  The
local charts make the fiber discrete; a compact discrete subset is finite,
which is precisely the finite-fiber input to Mathlib's evenly-covered
neighborhood constructor. -/
theorem isCoveringMap_of_isLocalHomeomorph_of_isProperMap
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [T2Space X] {f : E → X}
    (hloc : IsLocalHomeomorph f) (hproper : IsProperMap f) :
    IsCoveringMap f := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro x hx
    have hdisc : IsDiscrete (f ⁻¹' {x}) :=
      IsDiscrete.of_openPartialHomeomorph f Set.Subset.rfl fun e he ↦ by
        obtain ⟨φ, heφ, hφ⟩ := hloc e
        exact ⟨φ, heφ, hφ.symm⟩
    exact (hproper.isCompact_preimage isCompact_singleton).finite hdisc
  · intro e he
    obtain ⟨φ, heφ, hφ⟩ := hloc e
    exact ⟨φ, heφ, hφ⟩

/-! ## A connected covering of a simply connected space has one sheet -/

/-- A surjective covering map from a preconnected space to a nonempty,
simply connected, locally path-connected space is a homeomorphism.

The inverse is the unique lift of the identity map through the covering.  To
check the other inverse law, compare `s ∘ f` with the identity as two lifts
of `f`; connectedness of the total space and equality at the chosen basepoint
give equality everywhere. -/
theorem IsCoveringMap.isHomeomorph_of_surjective
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] [Nonempty X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : E → X} (hcover : IsCoveringMap f) (hsurj : Surjective f) :
    IsHomeomorph f := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨e₀, he₀⟩ := hsurj x₀
  let fid : C(X, X) := ContinuousMap.id X
  obtain ⟨s, hs, _⟩ :=
    hcover.existsUnique_continuousMap_lifts fid x₀ e₀ (by simpa [fid] using he₀)
  obtain ⟨hs₀, hfs⟩ := hs
  have hsf : (s : X → E) ∘ f = id := by
    refine hcover.eq_of_comp_eq
      (s.continuous.comp hcover.continuous) continuous_id ?_ e₀ ?_
    · funext e
      have hright := congrFun hfs (f e)
      simpa [fid, Function.comp_def] using hright
    · simpa [he₀] using hs₀
  rw [isHomeomorph_iff_exists_inverse]
  refine ⟨hcover.continuous, s, ?_, ?_, s.continuous⟩
  · intro e
    exact congrFun hsf e
  · intro x
    have hright := congrFun hfs x
    simpa [fid, Function.comp_def] using hright

/-! ## Euclidean global inversion -/

/-- The zero-dimensional case is completely elementary: `Fin 0 → ℝ` is a
singleton, so every local homeomorphism from it to itself is bijective. -/
theorem fin_zero_isHomeomorph_of_isLocalHomeomorph
    {f : (Fin 0 → ℝ) → (Fin 0 → ℝ)}
    (hloc : IsLocalHomeomorph f) : IsHomeomorph f := by
  have hinj : Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
  have hsurj : Surjective f := fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  exact (hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩).isHomeomorph

/-- A proper local homeomorphism of `Fin d → ℝ` is a global
homeomorphism.  The `d = 0` singleton case is dispatched explicitly; positive
dimensions use the covering-space argument. -/
theorem euclidean_isHomeomorph_of_isLocalHomeomorph_of_isProperMap
    {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hloc : IsLocalHomeomorph f) (hproper : IsProperMap f) :
    IsHomeomorph f := by
  cases d with
  | zero => exact fin_zero_isHomeomorph_of_isLocalHomeomorph hloc
  | succ d =>
    have hcover : IsCoveringMap f :=
      isCoveringMap_of_isLocalHomeomorph_of_isProperMap hloc hproper
    have hrangeOpen : IsOpen (Set.range f) := by
      simpa only [Set.image_univ] using hloc.isOpenMap Set.univ isOpen_univ
    have hrangeClosed : IsClosed (Set.range f) := hproper.isClosed_range
    have hrangeNonempty : (Set.range f).Nonempty :=
      ⟨f 0, 0, rfl⟩
    have hrange : Set.range f = Set.univ :=
      IsClopen.eq_univ ⟨hrangeClosed, hrangeOpen⟩ hrangeNonempty
    exact IsCoveringMap.isHomeomorph_of_surjective hcover
      (Set.range_eq_univ.mp hrange)

/-! ## Transporting the de Boor--Pinkus difference map -/

/-- The gap-difference map written in the global spacing/log-ratio chart. -/
def transportedGapDifference {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    (Fin d → ℝ) → (Fin d → ℝ) :=
  gapDifference ∘ (endpointArrayLogRatioHomeomorph hAB).symm

/-- Local-homeomorphism transport from endpoint arrays to the global
Euclidean chart. -/
theorem isLocalHomeomorph_transportedGapDifference
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (hloc : IsLocalHomeomorph
      (gapDifference : EndpointArray d A B → Fin d → ℝ)) :
    IsLocalHomeomorph (transportedGapDifference (d := d) hAB) := by
  exact hloc.comp (endpointArrayLogRatioHomeomorph (d := d) hAB).symm.isLocalHomeomorph

/-- Properness transport from endpoint arrays to the global Euclidean
chart. -/
theorem isProperMap_transportedGapDifference
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (hproper : IsProperMap
      (gapDifference : EndpointArray d A B → Fin d → ℝ)) :
    IsProperMap (transportedGapDifference (d := d) hAB) := by
  exact hproper.comp (endpointArrayLogRatioHomeomorph (d := d) hAB).symm.isProperMap

/-- The exact global-topology packaging needed by the source theorem.  Once
the Jacobian lane supplies local homeomorphism and the boundary lane supplies
properness, no further global hypothesis is needed. -/
theorem gapDifference_isHomeomorph_of_localHomeomorph_of_proper
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (hloc : IsLocalHomeomorph
      (gapDifference : EndpointArray d A B → Fin d → ℝ))
    (hproper : IsProperMap
      (gapDifference : EndpointArray d A B → Fin d → ℝ)) :
    IsHomeomorph
      (gapDifference : EndpointArray d A B → Fin d → ℝ) := by
  have htransport : IsHomeomorph (transportedGapDifference (d := d) hAB) :=
    euclidean_isHomeomorph_of_isLocalHomeomorph_of_isProperMap
      (isLocalHomeomorph_transportedGapDifference hAB hloc)
      (isProperMap_transportedGapDifference hAB hproper)
  have hchart : IsHomeomorph (endpointArrayLogRatioHomeomorph (d := d) hAB) :=
    (endpointArrayLogRatioHomeomorph (d := d) hAB).isHomeomorph
  have hcomp := htransport.comp hchart
  simpa only [transportedGapDifference, Function.comp_assoc,
    Homeomorph.symm_comp_self, Function.id_comp] using! hcomp

/-- Ordinary proposition interface for the remaining local input.  No
inhabitant is asserted here. -/
def GapDifferenceLocalHomeomorphStatement (d : ℕ) (A B : ℝ) : Prop :=
  IsLocalHomeomorph
    (gapDifference : EndpointArray d A B → Fin d → ℝ)

/-- Project-level packaging into the reserved homeomorphism statement. -/
theorem gapDifference_homeomorphismStatement_of_localHomeomorph_of_proper
    {d : ℕ} {A B : ℝ}
    (hloc : GapDifferenceLocalHomeomorphStatement d A B)
    (hproper : GapDifferenceTopologicalPropernessStatement d A B) :
    GapDifferenceHomeomorphismStatement d A B := by
  intro hAB
  exact gapDifference_isHomeomorph_of_localHomeomorph_of_proper hAB hloc hproper

/-- Continuity plus the local-homeomorphism input suffices, using the checked
sequential boundary-escape-to-properness theorem. -/
theorem gapDifference_homeomorphismStatement_of_localHomeomorph_of_continuous
    {d : ℕ} {A B : ℝ}
    (hloc : GapDifferenceLocalHomeomorphStatement d A B)
    (hcont : GapDifferenceContinuityStatement d A B) :
    GapDifferenceHomeomorphismStatement d A B :=
  gapDifference_homeomorphismStatement_of_localHomeomorph_of_proper hloc
    (gapDifference_topologicalProperness_of_continuity hcont)

/-- Final one-input topology interface.  A local homeomorphism is already
continuous, so the committed boundary-escape bridge supplies properness and
the global inversion theorem supplies the reserved source statement. -/
theorem gapDifference_homeomorphismStatement_of_localHomeomorph
    {d : ℕ} {A B : ℝ}
    (hloc : GapDifferenceLocalHomeomorphStatement d A B) :
    GapDifferenceHomeomorphismStatement d A B :=
  gapDifference_homeomorphismStatement_of_localHomeomorph_of_continuous
    hloc hloc.continuous

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Comparison.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Equioscillation and coordinatewise comparison

The first part of this file is unconditional: a global homeomorphism for the
gap-difference map has a unique zero, and zero consecutive differences are
exactly equioscillation.

The second part isolates the one source input not yet delivered by the
Jacobian/interlacing lane.  De Boor--Pinkus use the coherent signs of the
maximal height-Jacobian minors twice:

* lift the straight segment in the coordinates consisting of all heights
  except the first; the first height moves strictly in the opposite
  direction;
* lift the diagonal decreasing ray in those coordinates until the first
  gap difference crosses a prescribed lower value.

`GapHeightPathRayOrientationStatement` records exactly those two oriented
lift conclusions, including the actual continuous lifted paths.  It is an
ordinary proposition and no inhabitant is asserted here.  The full
coordinatewise rigidity theorem and the project `ComparisonPackage` are
proved below from that single orientation input and the already-checked
global homeomorphism.
-/

namespace DeBoorPinkus

open _root_.Function _root_.Topology unitInterval

noncomputable section

/-! ## Consecutive differences and equioscillation -/

/-- The coordinates used by source Theorem 2: all gap heights except the
first one. -/
def tailGapHeight {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Fin d → ℝ :=
  fun i ↦ nodes.height i.succ

/-- Vanishing consecutive height differences are equivalent to equality of
all gap heights. -/
theorem equioscillates_iff_gapDifference_eq_zero
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    Equioscillates nodes ↔
      gapDifference nodes = (0 : Fin d → ℝ) := by
  constructor
  · intro heq
    funext i
    simp only [gapDifference, Pi.zero_apply, sub_eq_zero]
    exact heq i.succ i.castSucc
  · intro hzero
    have hadj (i : Fin d) :
        nodes.height i.succ = nodes.height i.castSucc := by
      have hi := congrFun hzero i
      simpa only [gapDifference, Pi.zero_apply, sub_eq_zero] using hi
    have hbase (i : Fin (d + 1)) :
        nodes.height i = nodes.height (0 : Fin (d + 1)) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
          exact (hadj i).trans ih
    intro i j
    exact (hbase i).trans (hbase j).symm

/-- Source Theorem 1 immediately gives the unique equioscillating endpoint
array as the unique inverse image of the zero difference vector. -/
theorem existsUniqueEquioscillating_of_gapDifferenceHomeomorphism
    {d : ℕ} {A B : ℝ}
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B) :
    ExistsUniqueEquioscillatingStatement d A B := by
  intro hAB
  let hglobal := hhomeomorph hAB
  obtain ⟨nodes, hnodes⟩ := hglobal.surjective (0 : Fin d → ℝ)
  refine ⟨nodes, (equioscillates_iff_gapDifference_eq_zero nodes).2 hnodes, ?_⟩
  intro other hother
  apply hglobal.injective
  rw [(equioscillates_iff_gapDifference_eq_zero other).1 hother, hnodes]

/-! ## The exact coherent-orientation continuation input -/

/-- The source-faithful output required from coherent maximal-minor signs.

For positive dimension, `lift_increasingSegment` is the lift of the affine
segment in `(height 1, ..., height d)` and records strict decrease of
`height 0`.  `lift_decreasingRay_to_firstDifference` is the finite initial
piece of the diagonal decreasing ray, stopped when its first consecutive
difference reaches the prescribed smaller value.  Both fields expose the
continuous lifted curve and its exact coordinate formula; neither assumes
coordinatewise rigidity or injectivity of a height-coordinate projection.
-/
structure GapHeightPathRayOrientationStatement (d : ℕ) (A B : ℝ) : Prop where
  lift_increasingSegment :
    ∀ (_hd : 1 ≤ d) (s : EndpointArray d A B) (y : Fin d → ℝ),
      (∀ i, tailGapHeight s i ≤ y i) →
      y ≠ tailGapHeight s →
      ∃ g : C(I, EndpointArray d A B),
        g 0 = s ∧
        (∀ u i,
          tailGapHeight (g u) i =
            (1 - (u : ℝ)) * tailGapHeight s i + (u : ℝ) * y i) ∧
        StrictAnti (fun u : I ↦ (g u).height (0 : Fin (d + 1)))
  lift_decreasingRay_to_firstDifference :
    ∀ (hd : 1 ≤ d) (r : EndpointArray d A B) (c : ℝ),
      c < gapDifference r ⟨0, hd⟩ →
      ∃ α : ℝ, 0 < α ∧
        ∃ g : C(I, EndpointArray d A B),
          g 0 = r ∧
          (∀ u i,
            tailGapHeight (g u) i =
              tailGapHeight r i - (u : ℝ) * α) ∧
          gapDifference (g 1) ⟨0, hd⟩ = c

/-- Endpoint form of the increasing-segment lift. -/
theorem exists_tail_eq_and_height_zero_lt_of_le_of_ne
    {d : ℕ} {A B : ℝ}
    (horient : GapHeightPathRayOrientationStatement d A B)
    (hd : 1 ≤ d) (s : EndpointArray d A B) (y : Fin d → ℝ)
    (hle : ∀ i, tailGapHeight s i ≤ y i)
    (hne : y ≠ tailGapHeight s) :
    ∃ r : EndpointArray d A B,
      tailGapHeight r = y ∧
        r.height (0 : Fin (d + 1)) < s.height (0 : Fin (d + 1)) := by
  obtain ⟨g, hgzero, hgtail, hganti⟩ :=
    horient.lift_increasingSegment hd s y hle hne
  refine ⟨g 1, ?_, ?_⟩
  · funext i
    simpa using hgtail 1 i
  · have hzeroOne : (0 : I) < 1 := zero_lt_one
    have hstrict := hganti hzeroOne
    simpa only [hgzero] using hstrict

/-! ## Difference reconstruction after a diagonal tail shift -/

/-- If every noninitial height is shifted by the same amount and the first
height difference is fixed separately, then the entire consecutive-
difference vector is fixed. -/
lemma gapDifference_eq_of_tail_eq_sub_and_zero_eq
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    {q t : EndpointArray d A B} {α : ℝ}
    (htail : ∀ i, tailGapHeight q i = tailGapHeight t i - α)
    (hzero : gapDifference q ⟨0, hd⟩ =
      gapDifference t ⟨0, hd⟩) :
    gapDifference q = gapDifference t := by
  let i₀ : Fin d := ⟨0, hd⟩
  funext i
  by_cases hi : i = i₀
  · simpa only [hi] using hzero
  · have hiVal : i.val ≠ 0 := by
      intro hval
      apply hi
      apply Fin.ext
      simpa only [i₀] using hval
    let j : Fin d := ⟨i.val - 1, by omega⟩
    have hjsucc : j.succ = i.castSucc := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    rw [gapDifference, gapDifference]
    have hright := htail i
    have hleft := htail j
    simp only [tailGapHeight] at hright hleft
    rw [hjsucc] at hleft
    linarith

/-! ## Coordinatewise rigidity -/

/-- De Boor--Pinkus Theorem 2 from the global difference homeomorphism and
the exact coherent-minor path/ray orientation input. -/
theorem gapHeightLeRigidity_of_homeomorphism_of_pathRayOrientation
    {d : ℕ} {A B : ℝ}
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (horient : GapHeightPathRayOrientationStatement d A B) :
    GapHeightLeRigidityStatement d A B := by
  intro s t hle
  by_cases hd : d = 0
  · subst d
    exact endpointArray_zero_unique s t
  have hdpos : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, hdpos⟩
  by_contra hst
  have htailCases : tailGapHeight s = tailGapHeight t ∨
      tailGapHeight s ≠ tailGapHeight t := eq_or_ne _ _
  obtain ⟨r, hrtail, hrzero⟩ :
      ∃ r : EndpointArray d A B,
        tailGapHeight r = tailGapHeight t ∧
          r.height (0 : Fin (d + 1)) < t.height (0 : Fin (d + 1)) := by
    rcases htailCases with htailEq | htailNe
    · refine ⟨s, htailEq, ?_⟩
      have hzeroLe := hle (0 : Fin (d + 1))
      exact lt_of_le_of_ne hzeroLe fun heq ↦ by
        apply hst
        apply (hhomeomorph s.admissibleInterval).injective
        apply gapDifference_eq_of_tail_eq_sub_and_zero_eq
          (hd := hdpos) (α := 0)
        · intro i
          have htail := congrFun htailEq i
          simpa using htail
        · rw [gapDifference, gapDifference]
          have htail := congrFun htailEq i₀
          simp only [tailGapHeight] at htail
          change s.height i₀.succ - s.height i₀.castSucc =
            t.height i₀.succ - t.height i₀.castSucc
          have hi₀cast : i₀.castSucc = (0 : Fin (d + 1)) := by
            apply Fin.ext
            rfl
          rw [hi₀cast, heq]
          exact congrArg (fun z ↦ z - t.height (0 : Fin (d + 1))) htail
    · have htailLe : ∀ i, tailGapHeight s i ≤ tailGapHeight t i := by
        intro i
        exact hle i.succ
      obtain ⟨r, hrtail, hrs⟩ :=
        exists_tail_eq_and_height_zero_lt_of_le_of_ne
          horient hdpos s (tailGapHeight t) htailLe htailNe.symm
      exact ⟨r, hrtail, hrs.trans_le (hle (0 : Fin (d + 1)))⟩
  have hfirst : gapDifference t i₀ < gapDifference r i₀ := by
    rw [gapDifference, gapDifference]
    have htail0 := congrFun hrtail i₀
    simp only [tailGapHeight] at htail0
    have hi₀cast : i₀.castSucc = (0 : Fin (d + 1)) := by
      apply Fin.ext
      rfl
    rw [hi₀cast]
    linarith
  obtain ⟨α, hα, g, hgzero, hgtail, hgfirst⟩ :=
    horient.lift_decreasingRay_to_firstDifference hdpos r
      (gapDifference t i₀) hfirst
  let q : EndpointArray d A B := g 1
  have hqtail : ∀ i, tailGapHeight q i = tailGapHeight t i - α := by
    intro i
    have hpath := hgtail 1 i
    calc
      tailGapHeight q i = tailGapHeight r i - α := by simpa [q] using hpath
      _ = tailGapHeight t i - α := by rw [congrFun hrtail i]
  have hqzero : gapDifference q i₀ = gapDifference t i₀ := by
    simpa [q] using hgfirst
  have hqdiff : gapDifference q = gapDifference t :=
    gapDifference_eq_of_tail_eq_sub_and_zero_eq hdpos hqtail hqzero
  have hqt : q = t :=
    (hhomeomorph t.admissibleInterval).injective hqdiff
  have hshift := hqtail i₀
  rw [hqt] at hshift
  linarith

/-! ## Project packaging -/

/-- Construct the complete comparison package from source Theorem 1 and the
single remaining coherent-orientation continuation input. -/
theorem comparisonPackage_of_homeomorphism_of_pathRayOrientation
    {d : ℕ} {A B : ℝ}
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (horient : GapHeightPathRayOrientationStatement d A B) :
    ComparisonPackage d A B where
  gapHeight_le_rigidity :=
    gapHeightLeRigidity_of_homeomorphism_of_pathRayOrientation
      hhomeomorph horient
  exists_unique_equioscillating :=
    existsUniqueEquioscillating_of_gapDifferenceHomeomorphism hhomeomorph

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Orientation.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Local coherent orientation for the de Boor--Pinkus comparison paths

This file moves strictly below the path/ray contract in `Comparison`.
First it records coherent signs of the maximal height-Jacobian minors and
derives the source's Cramer-rule sign (equation (8)).  It then gives the
smallest continuation-ready local input: around every endpoint array, the
tail-height map has a convex local-homeomorphism chart and height zero is
strictly order-reversing in that chart.

From this genuinely local input we prove that the tail-height map is a local
homeomorphism and construct every chart-contained affine lift, including
strict opposite motion of height zero.  A generic compact-continuation
theorem then glues the unique local branches.  Compact height slabs handle
the increasing segment; for the decreasing ray, failure to cross a prescribed
first difference bounds height zero and gives the same compact continuation.
The resulting theorem inhabits the exact path/ray interface from `Comparison`.
-/

namespace DeBoorPinkus

open _root_.Filter _root_.Function _root_.Topology unitInterval
noncomputable section

/-! ## Coherent deleted-minor signs and source equation (8) -/

/-- Cramer's-rule coefficient for height zero as a function of tail height
coordinate `k`.  With zero-based indices, source `J_{k+2}` is the minor
obtained by deleting row `k.succ`, while `J_1` deletes row zero. -/
def heightZeroCramerCoefficient {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) (hd : 1 ≤ d) (k : Fin d) : ℝ :=
  (-1 : ℝ) ^ (k.val + 2) *
    deletedRowMinor (gapHeightJacobianModel nodes) k.succ /
      deletedRowMinor (gapHeightJacobianModel nodes) ⟨0, by omega⟩

/-- Exact coherent orientation of all maximal height-Jacobian minors.

The extra exponent `omitted.val + 1` converts the project's zero-based gap
index to the source's one-based `J_k`.  The common sign is required to
be `±1`, so this proposition contains both nonvanishing and the coherent
relative signs used in equation (8). -/
def CoherentHeightMaximalMinorSigns {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Prop :=
  ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
    ∀ omitted : Fin (d + 1),
      0 < sign * (-1 : ℝ) ^ (omitted.val + 1) *
        deletedRowMinor (gapHeightJacobianModel nodes) omitted

/-- Coherent signs in particular make every maximal minor nonzero. -/
theorem deletedRowMinor_ne_zero_of_coherentSigns
    {d : ℕ} {A B : ℝ} {nodes : EndpointArray d A B}
    (hsigns : CoherentHeightMaximalMinorSigns nodes)
    (omitted : Fin (d + 1)) :
    deletedRowMinor (gapHeightJacobianModel nodes) omitted ≠ 0 := by
  obtain ⟨sign, hsignValue, hsign⟩ := hsigns
  intro hzero
  have h := hsign omitted
  rw [hzero, mul_zero] at h
  linarith

/-- Source equation (8): every Cramer coefficient expressing the omitted
height as a function of the other heights is strictly negative. -/
theorem heightZeroCramerCoefficient_neg_of_coherentSigns
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns nodes) (k : Fin d) :
    heightZeroCramerCoefficient nodes hd k < 0 := by
  obtain ⟨sign, hsignValue, hsign⟩ := hsigns
  let D₀ : ℝ := deletedRowMinor (gapHeightJacobianModel nodes) ⟨0, by omega⟩
  let Dk : ℝ := deletedRowMinor (gapHeightJacobianModel nodes) k.succ
  let sk : ℝ := (-1 : ℝ) ^ (k.val + 2)
  have h₀ : 0 < sign * (-1 : ℝ) * D₀ := by
    simpa only [D₀, Fin.val_zero, zero_add, pow_one] using
      hsign (⟨0, by omega⟩ : Fin (d + 1))
  have hk : 0 < sign * sk * Dk := by
    simpa only [Dk, sk, Fin.val_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hsign k.succ
  have hsignSq : sign * sign = 1 := by
    rcases hsignValue with rfl | rfl <;> norm_num
  have hsignD₀ : sign * D₀ < 0 := by nlinarith
  have hsignSkDk : 0 < sign * (sk * Dk) := by
    nlinarith
  have hprod : sk * Dk * D₀ < 0 := by
    have hmul := mul_neg_of_pos_of_neg hsignSkDk hsignD₀
    calc
      sk * Dk * D₀ = (sign * (sk * Dk)) * (sign * D₀) := by
        symm
        calc
          (sign * (sk * Dk)) * (sign * D₀) =
              (sign * sign) * (sk * Dk * D₀) := by ring
          _ = sk * Dk * D₀ := by rw [hsignSq, one_mul]
      _ < 0 := hmul
  have hD₀ : D₀ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h₀
    linarith
  have hD₀sq : 0 < D₀ ^ 2 := sq_pos_of_ne_zero hD₀
  rw [heightZeroCramerCoefficient]
  change sk * Dk / D₀ < 0
  rw [show sk * Dk / D₀ = (sk * Dk * D₀) / D₀ ^ 2 by
    field_simp]
  exact div_neg_of_neg_of_pos hprod hD₀sq

/-! ## The smallest local analytic/orientation input -/

/-- One convex tail-height chart carrying the integrated form of equation
(8).  The strict order reversal is local: it is asserted only for comparable
points in this chart's convex target. -/
structure OrientedTailHeightChart {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) where
  chart : OpenPartialHomeomorph (EndpointArray d A B) (Fin d → ℝ)
  mem_source : nodes ∈ chart.source
  chart_eq :
    (tailGapHeight : EndpointArray d A B → Fin d → ℝ) = chart
  convex_target : Convex ℝ chart.target
  height_zero_strictAnti : ∀ {y z : Fin d → ℝ},
    y ∈ chart.target → z ∈ chart.target →
      (∀ i, y i ≤ z i) → y ≠ z →
        (chart.symm z).height (0 : Fin (d + 1)) <
          (chart.symm y).height (0 : Fin (d + 1))

/-- Ordinary proposition reserved for the exact remaining local analytic
input.  Continuity of height zero follows from the same envelope derivative
calculation as the Jacobian.  `oriented_chart` is the inverse-function
theorem plus coherent Cramer signs, shrunk to a convex target neighborhood.
-/
def TailHeightLocalOrientationStatement (d : ℕ) (A B : ℝ) : Prop :=
  Continuous
    (fun nodes : EndpointArray d A B ↦
      nodes.height (0 : Fin (d + 1))) ∧
    ∀ (_hd : 1 ≤ d) (nodes : EndpointArray d A B),
      Nonempty (OrientedTailHeightChart nodes)

/-- The local oriented charts make the tail-height map a genuine local
homeomorphism. -/
theorem tailGapHeight_isLocalHomeomorph_of_localOrientation
    {d : ℕ} {A B : ℝ}
    (hlocal : TailHeightLocalOrientationStatement d A B) (hd : 1 ≤ d) :
    IsLocalHomeomorph
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ) := by
  intro nodes
  let e := (hlocal.2 hd nodes).some
  exact ⟨e.chart, e.mem_source, e.chart_eq⟩

/-- Consequently all tail heights vary continuously. -/
theorem continuous_tailGapHeight_of_localOrientation
    {d : ℕ} {A B : ℝ}
    (hlocal : TailHeightLocalOrientationStatement d A B) (hd : 1 ≤ d) :
    Continuous
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ) :=
  (tailGapHeight_isLocalHomeomorph_of_localOrientation hlocal hd).continuous

lemma OrientedTailHeightChart.tail_mem_target
    {d : ℕ} {A B : ℝ} {nodes : EndpointArray d A B}
    (e : OrientedTailHeightChart nodes) :
    tailGapHeight nodes ∈ e.chart.target := by
  rw [e.chart_eq]
  exact e.chart.map_source e.mem_source

@[simp]
lemma OrientedTailHeightChart.symm_tail_eq
    {d : ℕ} {A B : ℝ} {nodes : EndpointArray d A B}
    (e : OrientedTailHeightChart nodes) :
    e.chart.symm (tailGapHeight nodes) = nodes := by
  rw [e.chart_eq]
  exact e.chart.left_inv e.mem_source

/-! ## Checked local affine lifting -/

/-! ## Source-oriented local steps based at an endpoint array -/

/-! ## Compactness kernel for maximal continuation -/

/-- Reconstruct consecutive differences from height zero and the tail-height
vector. -/
def differenceOfBaseTail {d : ℕ} (z : ℝ × (Fin d → ℝ)) : Fin d → ℝ :=
  fun i ↦ if hi : i.val = 0 then z.2 i - z.1
    else z.2 i - z.2 ⟨i.val - 1, by omega⟩

lemma continuous_differenceOfBaseTail {d : ℕ} :
    Continuous (differenceOfBaseTail :
      ℝ × (Fin d → ℝ) → Fin d → ℝ) := by
  apply continuous_pi
  intro i
  unfold differenceOfBaseTail
  split_ifs
  · fun_prop
  · fun_prop

lemma differenceOfBaseTail_height_eq_gapDifference
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    differenceOfBaseTail
      (nodes.height (0 : Fin (d + 1)), tailGapHeight nodes) =
        gapDifference nodes := by
  funext i
  unfold differenceOfBaseTail gapDifference
  split_ifs with hi
  · have hcast : i.castSucc = (0 : Fin (d + 1)) := by
      apply Fin.ext
      exact hi
    rw [hcast]
    rfl
  · let j : Fin d := ⟨i.val - 1, by omega⟩
    have hjsucc : j.succ = i.castSucc := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    simp only [tailGapHeight]
    rw [hjsucc]

/-- Endpoint arrays whose tail vector lies in `K` and whose first height lies
in `[a,b]`. -/
def tailHeightSlab {d : ℕ} {A B : ℝ}
    (K : Set (Fin d → ℝ)) (a b : ℝ) : Set (EndpointArray d A B) :=
  {nodes | tailGapHeight nodes ∈ K ∧
    nodes.height (0 : Fin (d + 1)) ∈ Set.Icc a b}

/-- The compactness fact used at every finite maximal-lift endpoint.

The proof is deliberately routed through the global difference
homeomorphism.  On the slab, `(height 0, tailHeight)` lies in the compact box
`[a,b] × K`; `differenceOfBaseTail` maps this box to a bounded set containing
all gap-difference vectors.  The slab is closed, so its image under the
homeomorphism is closed and bounded in finite-dimensional Euclidean space. -/
theorem isCompact_tailHeightSlab
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d) (hAB : AdmissibleInterval A B)
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (a b : ℝ) :
    IsCompact (tailHeightSlab (A := A) (B := B) K a b) := by
  let e : EndpointArray d A B ≃ₜ (Fin d → ℝ) :=
    (hhomeomorph hAB).homeomorph gapDifference
  let box : Set (ℝ × (Fin d → ℝ)) := Set.Icc a b ×ˢ K
  have hbox : IsCompact box := isCompact_Icc.prod hK
  have hslabClosed :
      IsClosed (tailHeightSlab (A := A) (B := B) K a b) := by
    have htail : Continuous
        (tailGapHeight : EndpointArray d A B → Fin d → ℝ) :=
      continuous_tailGapHeight_of_localOrientation hlocal hd
    exact (hK.isClosed.preimage htail).inter
      (isClosed_Icc.preimage hlocal.1)
  have himageClosed :
      IsClosed (e '' tailHeightSlab (A := A) (B := B) K a b) :=
    e.isClosedMap _ hslabClosed
  have hboundContainer :=
    (hbox.image continuous_differenceOfBaseTail).isBounded
  have himageSubset :
      e '' tailHeightSlab (A := A) (B := B) K a b ⊆
        differenceOfBaseTail '' box := by
    rintro y ⟨nodes, hnodes, rfl⟩
    refine ⟨(nodes.height (0 : Fin (d + 1)), tailGapHeight nodes), ?_, ?_⟩
    · exact ⟨hnodes.2, hnodes.1⟩
    · exact differenceOfBaseTail_height_eq_gapDifference nodes
  have himageBounded :=
    hboundContainer.subset himageSubset
  have himageCompact :
      IsCompact (e '' tailHeightSlab (A := A) (B := B) K a b) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨himageClosed, himageBounded⟩
  exact e.isCompact_image.mp himageCompact

/-- Sequential form of the compact slab, ready for the endpoint step in a
maximal-lift argument. -/
theorem exists_convergent_subsequence_of_tailHeightSlab
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d) (hAB : AdmissibleInterval A B)
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (a b : ℝ)
    (nodes : ℕ → EndpointArray d A B)
    (hnodes : ∀ n, nodes n ∈ tailHeightSlab K a b) :
    ∃ limit ∈ tailHeightSlab K a b, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (nodes ∘ phi) atTop (𝓝 limit) := by
  let e : EndpointArray d A B ≃ₜ (Fin d → ℝ) :=
    endpointArrayLogRatioHomeomorph hAB
  have hslab : IsCompact (tailHeightSlab (A := A) (B := B) K a b) :=
    isCompact_tailHeightSlab hd hAB hhomeomorph hlocal hK a b
  have himage : IsCompact (e '' tailHeightSlab (A := A) (B := B) K a b) :=
    hslab.image e.continuous
  obtain ⟨z, hz, phi, hphi, htend⟩ := himage.isSeqCompact
    (fun n ↦ ⟨nodes n, hnodes n, rfl⟩)
  refine ⟨e.symm z, ?_, phi, hphi, ?_⟩
  · obtain ⟨limit, hlimit, rfl⟩ := hz
    simpa only [e.symm_apply_apply] using hlimit
  · have hpull := (e.symm.continuous.tendsto z).comp htend
    convert hpull using 1
    funext n
    simp

/-! ## Generic compact continuation for a local homeomorphism -/

/-- A lift of the prefix `[0,u]` of a real-parameterized curve.  Keeping the
domain as an ambient real function makes restriction and chart-local gluing
literal, while continuity is required only on the relevant closed interval. -/
structure PrefixLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : E → X) (gamma : ℝ → X) (e0 : E) (u : ℝ) where
  toFun : ℝ → E
  continuousOn : ContinuousOn toFun (Set.Icc 0 u)
  zero_eq : toFun 0 = e0
  map_eq : Set.EqOn (f ∘ toFun) gamma (Set.Icc 0 u)

namespace PrefixLift

instance {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {gamma : ℝ → X} {e0 : E} {u : ℝ} :
    CoeFun (PrefixLift f gamma e0 u) (fun _ ↦ ℝ → E) :=
  ⟨PrefixLift.toFun⟩

/-- The constant lift of a zero-length prefix. -/
def zero {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {gamma : ℝ → X} {e0 : E} (hzero : f e0 = gamma 0) :
    PrefixLift f gamma e0 0 where
  toFun := fun _ ↦ e0
  continuousOn := continuous_const.continuousOn
  zero_eq := rfl
  map_eq := by
    intro t ht
    have ht0 : t = 0 := by exact le_antisymm ht.2 ht.1
    subst t
    exact hzero

/-- Restricting a prefix lift to an earlier nonnegative endpoint. -/
def restrict {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {gamma : ℝ → X} {e0 : E} {u v : ℝ}
    (L : PrefixLift f gamma e0 u) (_hv : 0 ≤ v) (hvu : v ≤ u) :
    PrefixLift f gamma e0 v where
  toFun := L
  continuousOn := L.continuousOn.mono fun _ ht ↦
    ⟨ht.1, ht.2.trans hvu⟩
  zero_eq := L.zero_eq
  map_eq := by
    intro t ht
    exact L.map_eq ⟨ht.1, ht.2.trans hvu⟩

/-- Extend a prefix inside one local-homeomorphism chart.  On the overlap the
old lift and the chart inverse agree by the left inverse law, so this is an
actual continuous gluing rather than an independent choice of branch. -/
def appendChart {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {gamma : ℝ → X} {e0 : E} {u v : ℝ}
    (L : PrefixLift f gamma e0 u) (hu : 0 ≤ u) (_huv : u ≤ v)
    (chart : OpenPartialHomeomorph E X) (hsource : L u ∈ chart.source)
    (hchart : f = chart) (hgamma : Continuous gamma)
    (htarget : ∀ t ∈ Set.Icc u v, gamma t ∈ chart.target) :
    PrefixLift f gamma e0 v where
  toFun t := if t ≤ u then L t else chart.symm (gamma t)
  continuousOn := by
    apply ContinuousOn.if (p := fun t : ℝ ↦ t ≤ u)
    · intro t ht
      have htEq : t = u := by
        have htfront := ht.2
        change t ∈ frontier (Set.Iic u) at htfront
        simpa using htfront
      subst t
      have hmap : f (L u) = gamma u :=
        L.map_eq ⟨hu, le_rfl⟩
      calc
        L u = chart.symm (chart (L u)) := (chart.left_inv hsource).symm
        _ = chart.symm (f (L u)) :=
          congrArg chart.symm (congrFun hchart (L u)).symm
        _ = chart.symm (gamma u) := by rw [hmap]
    · apply L.continuousOn.mono
      rintro t ⟨ht, htclosure⟩
      have htu : t ≤ u := by
        change t ∈ closure (Set.Iic u) at htclosure
        rwa [closure_Iic] at htclosure
      exact ⟨ht.1, htu⟩
    · apply chart.continuousOn_invFun.comp hgamma.continuousOn
      rintro t ⟨ht, htclosure⟩
      have hut : u ≤ t := by
        rw [show {a : ℝ | ¬ a ≤ u} = Set.Ioi u by ext; simp] at htclosure
        rwa [closure_Ioi] at htclosure
      exact htarget t ⟨hut, ht.2⟩
  zero_eq := by
    simp only [ite_eq_left hu, L.zero_eq]
  map_eq := by
    intro t ht
    by_cases htu : t ≤ u
    · simp only [Function.comp_apply, ite_eq_left htu]
      exact L.map_eq ⟨ht.1, htu⟩
    · simp only [Function.comp_apply, ite_eq_right htu]
      rw [hchart]
      exact chart.right_inv (htarget t ⟨le_of_not_ge htu, ht.2⟩)

end PrefixLift

/-- Compact-continuation theorem for local homeomorphisms.

Every finite prefix has a unique branch because the total space is
Hausdorff and the map is locally injective.  Reachable prefix lengths form
an open set by `PrefixLift.appendChart`.  Sequential compactness of the set
containing every reachable endpoint makes that set closed: endpoints along
a convergent sequence of prefix lengths have a convergent subsequence, and
one final chart glues in the limiting prefix.  Connectedness of `[0,T]` then
gives a lift of the entire curve. -/
theorem exists_prefixLift_of_isLocalHomeomorph_of_seqCompact
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [T2Space X]
    {f : E → X} {gamma : ℝ → X} {e0 : E} {T : ℝ}
    (hloc : IsLocalHomeomorph f) (hgamma : Continuous gamma)
    (hT : 0 ≤ T) (hzero : f e0 = gamma 0)
    {K : Set E} (hK : IsSeqCompact K)
    (hendpoint : ∀ {u : ℝ}, u ∈ Set.Icc 0 T →
      ∀ L : PrefixLift f gamma e0 u, L u ∈ K) :
    Nonempty (PrefixLift f gamma e0 T) := by
  let Q := {u : ℝ // u ∈ Set.Icc 0 T}
  let S : Set Q := {u | Nonempty (PrefixLift f gamma e0 u.1)}
  have hSseq : IsSeqClosed S := by
    intro q p hq hp
    let L : ∀ n, PrefixLift f gamma e0 (q n).1 :=
      fun n ↦ (hq n).some
    let endpoint : ℕ → E := fun n ↦ L n (q n).1
    have hendpointK : ∀ n, endpoint n ∈ K := by
      intro n
      exact hendpoint (q n).2 (L n)
    obtain ⟨e, heK, phi, hphi, hephi⟩ := hK hendpointK
    have hqphi : Tendsto (fun n ↦ (q (phi n)).1) atTop (𝓝 p.1) := by
      exact (continuous_subtype_val.tendsto p).comp (hp.comp hphi.tendsto_atTop)
    have hmapEndpoint : ∀ n, f (endpoint n) = gamma (q n).1 := by
      intro n
      exact (L n).map_eq ⟨(q n).2.1, le_rfl⟩
    have hfe : f e = gamma p.1 := by
      have hleft := (hloc.continuous.tendsto e).comp hephi
      have hright := (hgamma.tendsto p.1).comp hqphi
      have hright' : Tendsto (fun n ↦ f (endpoint (phi n))) atTop
          (𝓝 (gamma p.1)) := by
        convert hright using 1
        funext n
        exact hmapEndpoint (phi n)
      exact tendsto_nhds_unique hleft hright'
    obtain ⟨chart, hesource, hchart⟩ := hloc e
    have hgammaTarget : gamma p.1 ∈ chart.target := by
      rw [← hfe, hchart]
      exact chart.map_source hesource
    have hopenPreimage : IsOpen (gamma ⁻¹' chart.target) :=
      chart.open_target.preimage hgamma
    obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hopenPreimage
      p.1 hgammaTarget
    by_cases habove : ∃ n, p.1 ≤ (q n).1
    · obtain ⟨n, hn⟩ := habove
      exact ⟨(L n).restrict p.2.1 hn⟩
    · have hbelow : ∀ n, (q n).1 < p.1 := by
        intro n
        exact lt_of_not_ge fun h ↦ habove ⟨n, h⟩
      have heventSource : ∀ᶠ n in atTop, endpoint (phi n) ∈ chart.source :=
        hephi.eventually (chart.open_source.mem_nhds hesource)
      have heventBall : ∀ᶠ n in atTop,
          (q (phi n)).1 ∈ Metric.ball p.1 eps :=
        hqphi.eventually (Metric.ball_mem_nhds p.1 heps)
      obtain ⟨n, hnsource, hnball⟩ :=
        (heventSource.and heventBall).exists
      have htarget : ∀ t ∈ Set.Icc (q (phi n)).1 p.1,
          gamma t ∈ chart.target := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, Real.dist_eq] at hnball ⊢
        have hleft := hbelow (phi n)
        have habsLeft : |(q (phi n)).1 - p.1| = p.1 - (q (phi n)).1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hleft.le)]
          ring
        have habs : |t - p.1| = p.1 - t := by
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          ring
        rw [habsLeft] at hnball
        rw [habs]
        have hqt := ht.1
        linarith
      exact ⟨(L (phi n)).appendChart (q (phi n)).2.1
        (hbelow (phi n)).le chart hnsource hchart hgamma htarget⟩
  have hSclosed : IsClosed S := hSseq.isClosed
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let L : PrefixLift f gamma e0 q.1 := hq.some
    obtain ⟨chart, hsource, hchart⟩ := hloc (L q.1)
    have hmap : f (L q.1) = gamma q.1 :=
      L.map_eq ⟨q.2.1, le_rfl⟩
    have hgammaTarget : gamma q.1 ∈ chart.target := by
      exact hmap ▸ (congrFun hchart (L q.1)).symm ▸
        chart.map_source hsource
    have hopenPreimage : IsOpen (gamma ⁻¹' chart.target) :=
      chart.open_target.preimage hgamma
    obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hopenPreimage
      q.1 hgammaTarget
    let V : Set Q := {r | r.1 < q.1 + eps}
    have hVopen : IsOpen V := by
      exact isOpen_lt continuous_subtype_val continuous_const
    have hqV : q ∈ V := by
      dsimp only [V]
      exact lt_add_of_pos_right q.1 heps
    apply Filter.mem_of_superset (hVopen.mem_nhds hqV)
    intro r hr
    by_cases hrq : r.1 ≤ q.1
    · exact ⟨L.restrict r.2.1 hrq⟩
    · have hqr : q.1 ≤ r.1 := le_of_not_ge hrq
      have htarget : ∀ t ∈ Set.Icc q.1 r.1,
          gamma t ∈ chart.target := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |t - q.1| = t - q.1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        rw [habs]
        have hrv : r.1 < q.1 + eps := hr
        have htr := ht.2
        linarith
      exact ⟨L.appendChart q.2.1 hqr chart hsource hchart hgamma htarget⟩
  have hSnonempty : S.Nonempty := by
    let q0 : Q := ⟨0, ⟨le_rfl, hT⟩⟩
    exact ⟨q0, ⟨PrefixLift.zero hzero⟩⟩
  let _ : PreconnectedSpace Q :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hSuniv : S = Set.univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ hSnonempty
  let qT : Q := ⟨T, ⟨hT, le_rfl⟩⟩
  have hqT : qT ∈ S := by rw [hSuniv]; exact Set.mem_univ _
  exact hqT

/-! ## Applying compact continuation to the oriented tail-height map -/

/-- The real-parameter version of `tailLine`. -/
def realTailLine {d : ℕ} (y z : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ (1 - t) * y i + t * z i

lemma continuous_realTailLine {d : ℕ} (y z : Fin d → ℝ) :
    Continuous (realTailLine y z) := by
  unfold realTailLine
  fun_prop

/-- A lifted increasing affine tail prefix cannot finish above its initial
height zero.  The extreme-value proof is the formal version of the source's
monotonicity sentence: if a maximum occurred at positive time, a sufficiently
close point immediately to its left would lie in the same oriented chart and
have strictly larger height zero. -/
theorem PrefixLift.heightZero_endpoint_le_of_realTailLine
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    (s : EndpointArray d A B) (y : Fin d → ℝ)
    (hle : ∀ i, tailGapHeight s i ≤ y i)
    (hne : y ≠ tailGapHeight s) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (L : PrefixLift
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
      (realTailLine (tailGapHeight s) y) s u) :
    (L u).height (0 : Fin (d + 1)) ≤
      s.height (0 : Fin (d + 1)) := by
  let H : ℝ → ℝ := fun t ↦ (L t).height (0 : Fin (d + 1))
  have hHcont : ContinuousOn H (Set.Icc 0 u) := by
    exact hlocal.1.comp_continuousOn L.continuousOn
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, hu.1⟩⟩ hHcont
  by_contra hnot
  have hendGt : H 0 < H u := by
    simpa only [H, L.zero_eq] using lt_of_not_ge hnot
  have htGt : H 0 < H t := hendGt.trans_le (hmax ⟨hu.1, le_rfl⟩)
  have htpos : 0 < t := by
    exact lt_of_le_of_ne ht.1 fun htzero ↦ by
      subst t
      exact (lt_irrefl _ htGt).elim
  let e := (hlocal.2 hd (L t)).some
  have hpre : L ⁻¹' e.chart.source ∈ 𝓝[Set.Icc 0 u] t :=
    (L.continuousOn t ht).preimage_mem_nhdsWithin
      (e.chart.open_source.mem_nhds e.mem_source)
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let delta : ℝ := min (t / 2) (eps / 2)
  let r : ℝ := t - delta
  have hdelta : 0 < delta := by
    exact lt_min (half_pos htpos) (half_pos heps)
  have hdeltat : delta < t :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self htpos)
  have hdeltaeps : delta < eps :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self heps)
  have hrlt : r < t := by dsimp only [r]; linarith
  have hrmem : r ∈ Set.Icc 0 u := by
    constructor
    · dsimp only [r]
      linarith
    · exact hrlt.le.trans ht.2
  have hrball : r ∈ Metric.ball t eps := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |r - t| = delta := by
      dsimp only [r]
      rw [show t - delta - t = -delta by ring, abs_neg,
        abs_of_pos hdelta]
    rw [habs]
    exact hdeltaeps
  have hrsource : L r ∈ e.chart.source :=
    hball ⟨hrball, hrmem⟩
  have htailR : tailGapHeight (L r) =
      realTailLine (tailGapHeight s) y r :=
    L.map_eq hrmem
  have htailT : tailGapHeight (L t) =
      realTailLine (tailGapHeight s) y t :=
    L.map_eq ht
  have htailLe : ∀ i, tailGapHeight (L r) i ≤
      tailGapHeight (L t) i := by
    intro i
    rw [htailR, htailT]
    unfold realTailLine
    have hi := hle i
    nlinarith
  have hex : ∃ i, tailGapHeight s i < y i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact le_antisymm (h i) (hle i)
  obtain ⟨i0, hi0⟩ := hex
  have htailNe : tailGapHeight (L r) ≠ tailGapHeight (L t) := by
    intro heq
    have hi := congrFun heq i0
    rw [htailR, htailT] at hi
    unfold realTailLine at hi
    nlinarith
  have htailEqChartR : tailGapHeight (L r) = e.chart (L r) :=
    congrFun e.chart_eq (L r)
  have htailRtarget : tailGapHeight (L r) ∈ e.chart.target := by
    exact htailEqChartR.symm ▸ e.chart.map_source hrsource
  have hdecrease := e.height_zero_strictAnti
    htailRtarget e.tail_mem_target htailLe htailNe
  have hsymmR : e.chart.symm (tailGapHeight (L r)) = L r := by
    exact (congrArg e.chart.symm htailEqChartR).trans
      (e.chart.left_inv hrsource)
  rw [hsymmR, e.symm_tail_eq] at hdecrease
  exact (not_lt_of_ge (hmax hrmem) hdecrease).elim

/-- Reparameterize a subinterval of an affine-tail prefix back to `[0,1]`.
The new target curve is definitionally the affine segment between the two
actual endpoint tail vectors. -/
def PrefixLift.reparamRealTailLine
    {d : ℕ} {A B : ℝ} {s : EndpointArray d A B}
    {y : Fin d → ℝ} {u a b : ℝ}
    (L : PrefixLift
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
      (realTailLine (tailGapHeight s) y) s u)
    (ha : a ∈ Set.Icc 0 u) (hb : b ∈ Set.Icc 0 u) (hab : a ≤ b) :
    PrefixLift
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
      (realTailLine (tailGapHeight (L a)) (tailGapHeight (L b)))
      (L a) 1 where
  toFun t := L ((1 - t) * a + t * b)
  continuousOn := by
    apply L.continuousOn.comp (by fun_prop)
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1, hb.2]
  zero_eq := by simp
  map_eq := by
    intro t ht
    have hw : (1 - t) * a + t * b ∈ Set.Icc 0 u := by
      constructor <;> nlinarith [ht.1, ht.2, ha.1, hb.2]
    have hmain := L.map_eq hw
    have hleft := L.map_eq ha
    have hright := L.map_eq hb
    simp only [Function.comp_apply] at hmain hleft hright ⊢
    funext i
    have hmaini := congrFun hmain i
    have hlefti := congrFun hleft i
    have hrighti := congrFun hright i
    unfold realTailLine at hmaini hlefti hrighti ⊢
    rw [hmaini, hlefti, hrighti]
    ring

/-- Strict form of the endpoint estimate for a positive-length increasing
tail prefix.  A short first piece lies in the initial oriented chart and
strictly lowers height zero; the non-strict extreme-value estimate applied to
the remaining reparameterized suffix preserves that strict loss. -/
theorem PrefixLift.heightZero_endpoint_lt_of_realTailLine
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    (s : EndpointArray d A B) (y : Fin d → ℝ)
    (hle : ∀ i, tailGapHeight s i ≤ y i)
    (hne : y ≠ tailGapHeight s) {u : ℝ} (hu0 : 0 < u) (_hu1 : u ≤ 1)
    (L : PrefixLift
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
      (realTailLine (tailGapHeight s) y) s u) :
    (L u).height (0 : Fin (d + 1)) <
      s.height (0 : Fin (d + 1)) := by
  let e := (hlocal.2 hd s).some
  have hpre : L ⁻¹' e.chart.source ∈ 𝓝[Set.Icc 0 u] 0 :=
    (L.continuousOn 0 ⟨le_rfl, hu0.le⟩).preimage_mem_nhdsWithin
      (e.chart.open_source.mem_nhds (by simpa [L.zero_eq] using e.mem_source))
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let delta : ℝ := min (u / 2) (eps / 2)
  have hdelta : 0 < delta :=
    lt_min (half_pos hu0) (half_pos heps)
  have hdeltau : delta < u :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu0)
  have hdeltaeps : delta < eps :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self heps)
  have hdeltamem : delta ∈ Set.Icc 0 u := ⟨hdelta.le, hdeltau.le⟩
  have hdeltaball : delta ∈ Metric.ball (0 : ℝ) eps := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hdelta]
    exact hdeltaeps
  have hdeltasource : L delta ∈ e.chart.source :=
    hball ⟨hdeltaball, hdeltamem⟩
  have htailZero : tailGapHeight (L 0) = tailGapHeight s := by
    rw [L.zero_eq]
  have htailDelta : tailGapHeight (L delta) =
      realTailLine (tailGapHeight s) y delta :=
    L.map_eq hdeltamem
  have htailLe : ∀ i, tailGapHeight s i ≤ tailGapHeight (L delta) i := by
    intro i
    rw [htailDelta]
    unfold realTailLine
    have hi := hle i
    nlinarith
  have hex : ∃ i, tailGapHeight s i < y i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact le_antisymm (h i) (hle i)
  obtain ⟨i0, hi0⟩ := hex
  have htailNe : tailGapHeight s ≠ tailGapHeight (L delta) := by
    intro heq
    have hi := congrFun heq i0
    rw [htailDelta] at hi
    unfold realTailLine at hi
    nlinarith
  have htailDeltaTarget : tailGapHeight (L delta) ∈ e.chart.target := by
    have heq : tailGapHeight (L delta) = e.chart (L delta) :=
      congrFun e.chart_eq (L delta)
    exact heq.symm ▸ e.chart.map_source hdeltasource
  have hfirst := e.height_zero_strictAnti e.tail_mem_target
    htailDeltaTarget htailLe htailNe
  have hsymmDelta : e.chart.symm (tailGapHeight (L delta)) = L delta := by
    have heq : tailGapHeight (L delta) = e.chart (L delta) :=
      congrFun e.chart_eq (L delta)
    exact (congrArg e.chart.symm heq).trans
      (e.chart.left_inv hdeltasource)
  rw [e.symm_tail_eq, hsymmDelta] at hfirst
  let M := L.reparamRealTailLine hdeltamem ⟨hu0.le, le_rfl⟩ hdeltau.le
  have htailU : tailGapHeight (L u) =
      realTailLine (tailGapHeight s) y u :=
    L.map_eq ⟨hu0.le, le_rfl⟩
  have hsuffixLe : ∀ i, tailGapHeight (L delta) i ≤
      tailGapHeight (L u) i := by
    intro i
    rw [htailDelta, htailU]
    unfold realTailLine
    have hi := hle i
    nlinarith
  have hsuffixNe : tailGapHeight (L u) ≠ tailGapHeight (L delta) := by
    intro heq
    have hi := congrFun heq i0
    rw [htailU, htailDelta] at hi
    unfold realTailLine at hi
    nlinarith
  have hsuffix := M.heightZero_endpoint_le_of_realTailLine hd hlocal
    (L delta) (tailGapHeight (L u)) hsuffixLe hsuffixNe
    (u := 1) ⟨zero_le_one, le_rfl⟩
  have hfinal := hsuffix.trans_lt hfirst
  change (L ((1 - (1 : ℝ)) * delta + (1 : ℝ) * u)).height
      (0 : Fin (d + 1)) < s.height (0 : Fin (d + 1)) at hfinal
  simpa using hfinal

/-- The globally continued increasing affine-tail lift, including the
source-required strict antitonicity of height zero. -/
theorem exists_increasingSegment_lift_of_homeomorphism_of_localOrientation
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    (s : EndpointArray d A B) (y : Fin d → ℝ)
    (hle : ∀ i, tailGapHeight s i ≤ y i)
    (hne : y ≠ tailGapHeight s) :
    ∃ g : C(I, EndpointArray d A B),
      g 0 = s ∧
      (∀ u i, tailGapHeight (g u) i =
        (1 - (u : ℝ)) * tailGapHeight s i + (u : ℝ) * y i) ∧
      StrictAnti (fun u : I ↦
        (g u).height (0 : Fin (d + 1))) := by
  let _ : T2Space (EndpointArray d A B) :=
    (endpointArrayLogRatioHomeomorph s.admissibleInterval).isEmbedding.t2Space
  let gamma : ℝ → (Fin d → ℝ) := realTailLine (tailGapHeight s) y
  let K : Set (EndpointArray d A B) := tailHeightSlab
    (segment ℝ (tailGapHeight s) y) 1
      (s.height (0 : Fin (d + 1)))
  have hsegment : IsCompact (segment ℝ (tailGapHeight s) y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hKseq : IsSeqCompact K := by
    intro nodes hnodes
    exact exists_convergent_subsequence_of_tailHeightSlab hd
      s.admissibleInterval hhomeomorph hlocal hsegment 1
        (s.height (0 : Fin (d + 1))) nodes hnodes
  have hloc := tailGapHeight_isLocalHomeomorph_of_localOrientation hlocal hd
  have hgamma : Continuous gamma := continuous_realTailLine _ _
  have hzero : tailGapHeight s = gamma 0 := by
    funext i
    simp [gamma, realTailLine]
  have hendpoint : ∀ {u : ℝ}, u ∈ Set.Icc 0 1 →
      ∀ L : PrefixLift
        (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
        gamma s u, L u ∈ K := by
    intro u hu L
    constructor
    · have htail : tailGapHeight (L u) = gamma u :=
        L.map_eq ⟨hu.1, le_rfl⟩
      rw [htail]
      rw [segment_eq_image_lineMap]
      refine ⟨u, hu, ?_⟩
      funext i
      simp only [gamma, realTailLine, AffineMap.lineMap_apply_module,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · constructor
      · exact one_le_height (L u) (0 : Fin (d + 1))
      · exact L.heightZero_endpoint_le_of_realTailLine hd hlocal s y hle hne hu
  obtain ⟨L⟩ := exists_prefixLift_of_isLocalHomeomorph_of_seqCompact
    hloc hgamma (T := 1) zero_le_one hzero hKseq hendpoint
  let g : C(I, EndpointArray d A B) :=
    ⟨fun u ↦ L u, continuousOn_iff_continuous_domRestrict.mp L.continuousOn⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · exact L.zero_eq
  · intro u i
    have hmap := L.map_eq u.2
    have hi := congrFun hmap i
    simpa only [Function.comp_apply, gamma, realTailLine] using! hi
  · intro u v huv
    have huMem : (u : ℝ) ∈ Set.Icc 0 1 := u.2
    have hvMem : (v : ℝ) ∈ Set.Icc 0 1 := v.2
    let M := L.reparamRealTailLine huMem hvMem huv.le
    have htailU : tailGapHeight (L (u : ℝ)) = gamma (u : ℝ) :=
      L.map_eq huMem
    have htailV : tailGapHeight (L (v : ℝ)) = gamma (v : ℝ) :=
      L.map_eq hvMem
    have htailLe : ∀ i, tailGapHeight (L (u : ℝ)) i ≤
        tailGapHeight (L (v : ℝ)) i := by
      intro i
      rw [htailU, htailV]
      dsimp only [gamma, realTailLine]
      have hi := hle i
      nlinarith [show (u : ℝ) < (v : ℝ) from huv]
    have hex : ∃ i, tailGapHeight s i < y i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact le_antisymm (h i) (hle i)
    obtain ⟨i0, hi0⟩ := hex
    have htailNe : tailGapHeight (L (v : ℝ)) ≠
        tailGapHeight (L (u : ℝ)) := by
      intro heq
      have hi := congrFun heq i0
      rw [htailU, htailV] at hi
      dsimp only [gamma, realTailLine] at hi
      nlinarith [show (u : ℝ) < (v : ℝ) from huv]
    have hstrict := M.heightZero_endpoint_lt_of_realTailLine hd hlocal
      (L (u : ℝ)) (tailGapHeight (L (v : ℝ))) htailLe htailNe
      (u := 1) zero_lt_one (by rfl)
    change (L ((1 - (1 : ℝ)) * (u : ℝ) + (1 : ℝ) * (v : ℝ))).height
      (0 : Fin (d + 1)) <
        (L (u : ℝ)).height (0 : Fin (d + 1)) at hstrict
    norm_num at hstrict
    exact hstrict

/-- The source's diagonal decreasing tail ray, with real time parameter. -/
def decreasingTailRay {d : ℕ} (y : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ y i - t

lemma continuous_decreasingTailRay {d : ℕ} (y : Fin d → ℝ) :
    Continuous (decreasingTailRay y) := by
  unfold decreasingTailRay
  fun_prop

/-- Stop and reparameterize a decreasing-ray prefix once its first
consecutive difference has fallen to the prescribed level.  The intermediate
value theorem supplies the first required time; positivity follows because
the initial difference is strictly larger. -/
theorem exists_stopped_decreasingRay_of_prefix_endpoint_le
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (r : EndpointArray d A B) (c : ℝ)
    (hc : c < gapDifference r ⟨0, hd⟩)
    {u : ℝ} (hu : 0 ≤ u)
    (L : PrefixLift
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
      (decreasingTailRay (tailGapHeight r)) r u)
    (hend : gapDifference (L u) ⟨0, hd⟩ ≤ c) :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∃ g : C(I, EndpointArray d A B),
        g 0 = r ∧
        (∀ v i, tailGapHeight (g v) i =
          tailGapHeight r i - (v : ℝ) * alpha) ∧
        gapDifference (g 1) ⟨0, hd⟩ = c := by
  let F : ℝ → ℝ := fun t ↦ gapDifference (L t) ⟨0, hd⟩
  have hFcont : ContinuousOn F (Set.Icc 0 u) := by
    have hdiffCont :=
      (hhomeomorph r.admissibleInterval).continuous.comp_continuousOn
        L.continuousOn
    simpa only [F, Function.comp_def] using
      (continuous_apply ⟨0, hd⟩).comp_continuousOn hdiffCont
  have hFzero : F 0 = gapDifference r ⟨0, hd⟩ := by
    simp only [F, L.zero_eq]
  have hcIcc : c ∈ Set.Icc (F u) (F 0) := by
    exact ⟨hend, by simpa only [hFzero] using hc.le⟩
  obtain ⟨alpha, halphaMem, halphaEq⟩ :=
    intermediate_value_Icc' hu hFcont hcIcc
  have halpha : 0 < alpha := by
    exact lt_of_le_of_ne halphaMem.1 fun hzero ↦ by
      subst alpha
      rw [hFzero] at halphaEq
      exact (ne_of_gt hc) halphaEq
  let g : C(I, EndpointArray d A B) :=
    ⟨fun v ↦ L ((v : ℝ) * alpha), by
      apply L.continuousOn.comp_continuous
      · fun_prop
      · intro v
        exact ⟨mul_nonneg v.2.1 halpha.le,
          (mul_le_of_le_one_left halpha.le v.2.2).trans halphaMem.2⟩⟩
  refine ⟨alpha, halpha, g, ?_, ?_, ?_⟩
  · change L ((0 : ℝ) * alpha) = r
    rw [zero_mul, L.zero_eq]
  · intro v i
    have htime : (v : ℝ) * alpha ∈ Set.Icc 0 u :=
      ⟨mul_nonneg v.2.1 halpha.le,
        (mul_le_of_le_one_left halpha.le v.2.2).trans halphaMem.2⟩
    have hmap := L.map_eq htime
    have hi := congrFun hmap i
    simpa only [Function.comp_apply, decreasingTailRay, g] using! hi
  · change gapDifference (L ((1 : ℝ) * alpha)) ⟨0, hd⟩ = c
    simpa only [one_mul, F] using halphaEq

/-- Global continuation of the decreasing diagonal ray until its first
difference reaches any prescribed lower value.  Under the negation of such a
stopped lift, every reachable prefix has first difference `> c`; hence height
zero is bounded above by `tail₀(r)-c`, while all tail vectors remain in a
fixed compact segment.  Compact continuation reaches a time at which the
elementary bound `height ≥ 1` forces the first difference below `c`, and the
preceding stopping lemma gives the contradiction. -/
theorem exists_decreasingRay_to_firstDifference_of_homeomorphism_of_localOrientation
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (hlocal : TailHeightLocalOrientationStatement d A B)
    (r : EndpointArray d A B) (c : ℝ)
    (hc : c < gapDifference r ⟨0, hd⟩) :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∃ g : C(I, EndpointArray d A B),
        g 0 = r ∧
        (∀ v i, tailGapHeight (g v) i =
          tailGapHeight r i - (v : ℝ) * alpha) ∧
        gapDifference (g 1) ⟨0, hd⟩ = c := by
  let i0 : Fin d := ⟨0, hd⟩
  let T : ℝ := tailGapHeight r i0 - c
  have hi0cast : i0.castSucc = (0 : Fin (d + 1)) := by
    apply Fin.ext
    rfl
  have honeR : 1 ≤ r.height (0 : Fin (d + 1)) :=
    one_le_height r (0 : Fin (d + 1))
  have hdiffR : gapDifference r i0 =
      tailGapHeight r i0 - r.height (0 : Fin (d + 1)) := by
    rw [gapDifference, tailGapHeight, hi0cast]
  have hT : 0 < T := by
    rw [hdiffR] at hc
    dsimp only [T]
    linarith
  by_contra hno
  push Not at hno
  let _ : T2Space (EndpointArray d A B) :=
    (endpointArrayLogRatioHomeomorph r.admissibleInterval).isEmbedding.t2Space
  let gamma : ℝ → (Fin d → ℝ) := decreasingTailRay (tailGapHeight r)
  let tailEnd : Fin d → ℝ := gamma T
  let K : Set (EndpointArray d A B) := tailHeightSlab
    (segment ℝ (tailGapHeight r) tailEnd) 1 T
  have hsegment : IsCompact (segment ℝ (tailGapHeight r) tailEnd) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hKseq : IsSeqCompact K := by
    intro nodes hnodes
    exact exists_convergent_subsequence_of_tailHeightSlab hd
      r.admissibleInterval hhomeomorph hlocal hsegment 1 T nodes hnodes
  have hloc := tailGapHeight_isLocalHomeomorph_of_localOrientation hlocal hd
  have hgamma : Continuous gamma := continuous_decreasingTailRay _
  have hzero : tailGapHeight r = gamma 0 := by
    funext i
    simp [gamma, decreasingTailRay]
  have hendpoint : ∀ {u : ℝ}, u ∈ Set.Icc 0 T →
      ∀ L : PrefixLift
        (tailGapHeight : EndpointArray d A B → Fin d → ℝ)
        gamma r u, L u ∈ K := by
    intro u hu L
    have htail : tailGapHeight (L u) = gamma u :=
      L.map_eq ⟨hu.1, le_rfl⟩
    have hdiff : gapDifference (L u) i0 =
        tailGapHeight (L u) i0 -
          (L u).height (0 : Fin (d + 1)) := by
      rw [gapDifference, tailGapHeight, hi0cast]
    have hdiffGt : c < gapDifference (L u) i0 := by
      by_contra hleDiff
      have hstopped := exists_stopped_decreasingRay_of_prefix_endpoint_le
        hd hhomeomorph r c hc hu.1 L (le_of_not_gt hleDiff)
      obtain ⟨alpha, halpha, g, hg0, hgtail, hgend⟩ := hstopped
      exact hno alpha halpha g hg0 hgtail hgend
    constructor
    · rw [htail]
      rw [segment_eq_image_lineMap]
      refine ⟨u / T, ?_, ?_⟩
      · constructor
        · exact div_nonneg hu.1 hT.le
        · exact (div_le_one hT).2 hu.2
      · funext i
        simp only [tailEnd, gamma, decreasingTailRay,
          AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp
        ring
    · constructor
      · exact one_le_height (L u) (0 : Fin (d + 1))
      · rw [hdiff, htail] at hdiffGt
        have hgammaUi : gamma u i0 = tailGapHeight r i0 - u := rfl
        rw [hgammaUi] at hdiffGt
        dsimp only [T]
        have hu0 := hu.1
        linarith
  obtain ⟨L⟩ := exists_prefixLift_of_isLocalHomeomorph_of_seqCompact
    hloc hgamma hT.le hzero hKseq hendpoint
  have htailFinal : tailGapHeight (L T) = gamma T :=
    L.map_eq ⟨hT.le, le_rfl⟩
  have hdiffFinal : gapDifference (L T) i0 =
      tailGapHeight (L T) i0 -
        (L T).height (0 : Fin (d + 1)) := by
    rw [gapDifference, tailGapHeight, hi0cast]
  have honeFinal : 1 ≤ (L T).height (0 : Fin (d + 1)) :=
    one_le_height (L T) (0 : Fin (d + 1))
  have hfinalLe : gapDifference (L T) i0 ≤ c := by
    rw [hdiffFinal, htailFinal]
    dsimp only [gamma, decreasingTailRay, T]
    linarith
  obtain ⟨alpha, halpha, g, hg0, hgtail, hgend⟩ :=
    exists_stopped_decreasingRay_of_prefix_endpoint_le
      hd hhomeomorph r c hc hT.le L hfinalLe
  exact hno alpha halpha g hg0 hgtail hgend

/-- The complete source path/ray orientation interface, derived from the
global gap-difference homeomorphism and the single local coherent-orientation
input.  No global path or ray is included among the assumptions. -/
theorem gapHeightPathRayOrientation_of_homeomorphism_of_localOrientation
    {d : ℕ} {A B : ℝ}
    (hhomeomorph : GapDifferenceHomeomorphismStatement d A B)
    (hlocal : TailHeightLocalOrientationStatement d A B) :
    GapHeightPathRayOrientationStatement d A B where
  lift_increasingSegment hd s y hle hne :=
    exists_increasingSegment_lift_of_homeomorphism_of_localOrientation
      hd hhomeomorph hlocal s y hle hne
  lift_decreasingRay_to_firstDifference hd r c hc :=
    exists_decreasingRay_to_firstDifference_of_homeomorphism_of_localOrientation
      hd hhomeomorph hlocal r c hc

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/SignBridge.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Sign-convention bridge for the height-Jacobian maximal minors

`Minors` proves that the zero-based row cofactors
`(-1)^omitted * deletedRowMinor` all have one strict sign.  `Orientation`
uses the source's one-based exponent `(-1)^(omitted+1)` and records the
remaining common sign explicitly as `±1`.  This file proves that these are
the same orientation statement, including dimension zero.
-/

namespace DeBoorPinkus

noncomputable section

/-- Convert the unconditional alternating-cofactor convention from
`Minors` to the explicit `±1`, one-based convention used by `Orientation`.

If all zero-based cofactors are negative, the witness is `+1`; if they are
positive, the witness is `-1`.  The proof is dimension-free, so the unique
minor in dimension zero is handled without a separate vacuous case. -/
theorem coherentHeightMaximalMinorSigns_of_alternating
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B)
    (h : AlternatingHeightMaximalMinorSigns nodes) :
    CoherentHeightMaximalMinorSigns nodes := by
  rcases h with hneg | hpos
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro omitted
    have hstrict := neg_pos.mpr (hneg omitted)
    calc
      0 < -((-1 : ℝ) ^ omitted.val *
          deletedRowMinor (gapHeightJacobianModel nodes) omitted) := hstrict
      _ = (1 : ℝ) * (-1 : ℝ) ^ (omitted.val + 1) *
          deletedRowMinor (gapHeightJacobianModel nodes) omitted := by
        rw [pow_succ]
        ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro omitted
    calc
      0 < (-1 : ℝ) ^ omitted.val *
          deletedRowMinor (gapHeightJacobianModel nodes) omitted :=
        hpos omitted
      _ = (-1 : ℝ) * (-1 : ℝ) ^ (omitted.val + 1) *
          deletedRowMinor (gapHeightJacobianModel nodes) omitted := by
        rw [pow_succ]
        ring

/-- Unconditional coherent maximal-minor orientation in the canonical
`Orientation` convention. -/
theorem coherentHeightMaximalMinorSigns_unconditional
    {d : ℕ} {A B : ℝ} (nodes : EndpointArray d A B) :
    CoherentHeightMaximalMinorSigns nodes :=
  coherentHeightMaximalMinorSigns_of_alternating nodes
    (alternatingHeightMaximalMinorSigns nodes)

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/LocalHomeomorph.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The local homeomorphism of consecutive gap-height differences

This file passes from the checked coordinate derivative of each individual
gap height to the source map

`Γ_i = h_{i+1} - h_i`.

Continuity is unconditional.  The sole algebraic input to the inverse
function theorem is isolated as nonvanishing of the determinant of the
explicit consecutive-row-difference matrix.  No inhabitant of that
proposition is asserted here; it is the output expected from the coherent
maximal-minor sign argument.
-/

namespace DeBoorPinkus

open _root_.Filter _root_.Function _root_.Topology

noncomputable section

/-! ## The explicit Jacobian model -/

/-- Consecutive row differences of the checked gap-height Jacobian. -/
def gapDifferenceJacobianModel {d : ℕ} {A B : ℝ}
    (nodes : EndpointArray d A B) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => gapHeightJacobianModel nodes i.succ j -
    gapHeightJacobianModel nodes i.castSucc j

/-- The exact algebraic residue of the local-homeomorphism argument.
It is deliberately a proposition, not an assumed theorem. -/
def GapDifferenceJacobianDeterminantCondition (d : ℕ) (A B : ℝ) : Prop :=
  ∀ nodes : EndpointArray d A B,
    Matrix.det (gapDifferenceJacobianModel nodes) ≠ 0

/-! ## `C¹` regularity of the local critical-value extension -/

private lemma contDiffAt_finset_sum_scalar_v3 {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (s : Finset ι) (f : ι → E → ℝ) (z : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) z) :
    ContDiffAt ℝ n (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (x := z) (c := (0 : ℝ)))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

private lemma contDiffAt_finset_prod_scalar_v2 {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (s : Finset ι) (f : ι → E → ℝ) (z : E)
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) z) :
    ContDiffAt ℝ n (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (x := z) (c := (1 : ℝ)))
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (by simp)).mul (ih (fun i hi => hf i (by simp [hi])))

/-- The rational coordinate gap-value map is `C¹` at every simplex point
and every evaluation point. -/
lemma contDiffAt_coordinateGapValueMap {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (g : Fin (d + 1)) (x : ℝ) :
    ContDiffAt ℝ 1 (coordinateGapValueMap A B g) (u.1, x) := by
  rw [show coordinateGapValueMap A B g = fun z =>
      ∑ k : Fin (d + 2), gapCoefficient g k *
        (coordinateLagrangePolynomial A B z.1 k).eval z.2 by
    funext z
    simp only [coordinateGapValueMap, coordinateGapValue,
      coordinateGapPolynomial, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]]
  apply contDiffAt_finset_sum_scalar_v3
  intro k _
  exact contDiffAt_const.mul (by
    simp only [coordinateLagrangePolynomial_eval_eq_prod_factor]
    let fac : Fin (d + 2) → ((Fin d → ℝ) × ℝ) → ℝ :=
      fun i z => coordinateLagrangeFactorValue A B z.1 k i z.2
    have hfac : ∀ i ∈ Finset.univ.erase k,
        ContDiffAt ℝ 1 (fac i) (u.1, x) := by
      intro i hi
      exact contDiffAt_coordinateLagrangeFactorValue hAB u
        (Finset.mem_erase.mp hi).1.symm x 1
    exact contDiffAt_finset_prod_scalar_v2 1 (Finset.univ.erase k) fac
      (u.1, x) hfac)

/-- The genuine local critical-value branch is `C¹` at its base point. -/
lemma contDiffAt_localGapCriticalHeight_concrete {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) :
    ContDiffAt ℝ 1
      (localGapCriticalHeight hAB u hd g
        (concreteGapCoordinateDerivativesAt hAB u g)) u.1 := by
  let data := concreteGapCoordinateDerivativesAt hAB u g
  have hpair : ContDiffAt ℝ 1
      (fun v : Fin d → ℝ =>
        (v, localGapCriticalPoint hAB u hd g data v)) u.1 :=
    contDiffAt_id.prodMk
      (contDiffAt_localGapCriticalPoint hAB u hd g data)
  have hvalue : ContDiffAt ℝ 1 (coordinateGapValueMap A B g)
      (u.1, localGapCriticalPoint hAB u hd g data u.1) := by
    rw [localGapCriticalPoint_eq_at_base hAB u hd g data]
    exact contDiffAt_coordinateGapValueMap hAB u g
      (coordinateGapArgmax hAB u g)
  simpa only [localGapCriticalHeight, coordinateGapValueMap,
    Function.comp_def] using! hvalue.comp u.1 hpair

/-- The canonical ambient extension used for differentiation is `C¹` at
its base point. -/
lemma contDiffAt_canonicalExtendedCoordinateGapHeight {d : ℕ}
    {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) :
    ContDiffAt ℝ 1
      (canonicalExtendedCoordinateGapHeight hAB u hd g) u.1 := by
  let data := concreteGapCoordinateDerivativesAt hAB u g
  apply (contDiffAt_localGapCriticalHeight_concrete hAB u hd g).congr_of_eventuallyEq
  have hspace : endpointNodeSpace d A B ∈ 𝓝 u.1 :=
    (isOpen_endpointNodeSpace d A B).mem_nhds u.2
  filter_upwards [hspace,
    eventually_localGapCriticalHeight_eq_coordinateGapHeight
      hAB u hd g data] with v hv heq
  rw [canonicalExtendedCoordinateGapHeight, extendedCoordinateGapHeight,
    dite_eq_left hv]
  exact (heq hv).symm

/-! ## Continuity of genuine gap heights -/

lemma continuous_coordinateGapHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) (g : Fin (d + 1)) :
    Continuous (fun u : {v : Fin d → ℝ //
      v ∈ endpointNodeSpace d A B} => coordinateGapHeight hAB u g) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hd0 : d = 0
  · subst d
    have heq : (fun v : {w : Fin 0 → ℝ //
        w ∈ endpointNodeSpace 0 A B} => coordinateGapHeight hAB v g) =
        fun _ => (1 : ℝ) := by
      funext v
      exact coordinateGapHeight_zero_dim hAB v g
    rw [heq]
    exact continuousAt_const
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hamb :=
      (hasFDerivAt_canonicalExtendedCoordinateGapHeight hAB u hd g).continuousAt
    have hcomp := hamb.comp continuousAt_subtype_val
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [] with v
    change coordinateGapHeight hAB v g =
      canonicalExtendedCoordinateGapHeight hAB u hd g v.1
    rw [canonicalExtendedCoordinateGapHeight, extendedCoordinateGapHeight,
      dite_eq_left v.2]

/-- Each compactly defined gap height is continuous in the induced endpoint
array topology. -/
theorem continuous_endpointArray_height_of_admissible {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) (g : Fin (d + 1)) :
    Continuous (fun nodes : EndpointArray d A B => nodes.height g) := by
  let H : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} → ℝ :=
    fun u => coordinateGapHeight hAB u g
  have hH : Continuous H := continuous_coordinateGapHeight hAB g
  have heq : (fun nodes : EndpointArray d A B => nodes.height g) =
      H ∘ endpointArrayHomeomorph hAB := by
    funext nodes
    change nodes.height g = coordinateGapHeight hAB
      ⟨nodes.interior, nodes.interior_mem_endpointNodeSpace⟩ g
    rw [coordinateGapHeight, endpointArrayOfInterior_interior]
    rfl
  rw [heq]
  exact hH.comp (endpointArrayHomeomorph hAB).continuous

/-- Each gap height is continuous for arbitrary endpoint parameters.  At a
point of the domain, the endpoint array itself supplies the required
admissible-interval witness; if the domain is empty there are no points to
check. -/
theorem continuous_endpointArray_height {d : ℕ} {A B : ℝ}
    (g : Fin (d + 1)) :
    Continuous (fun nodes : EndpointArray d A B => nodes.height g) := by
  rw [continuous_iff_continuousAt]
  intro nodes
  exact (continuous_endpointArray_height_of_admissible
    nodes.admissibleInterval g).continuousAt

/-! ## The ambient derivative of consecutive differences -/

/-- A total ambient representative of `Γ` based at one simplex point. -/
def canonicalExtendedCoordinateGapDifference {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) : (Fin d → ℝ) → Fin d → ℝ :=
  fun v i =>
    canonicalExtendedCoordinateGapHeight hAB u hd i.succ v -
      canonicalExtendedCoordinateGapHeight hAB u hd i.castSucc v

/-- Its checked differential, formed before choosing any matrix
coordinates. -/
def gapDifferenceDifferentialAt {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (_hd : 1 ≤ d) : (Fin d → ℝ) →L[ℝ] Fin d → ℝ :=
  ContinuousLinearMap.pi fun i =>
    (concreteGapCoordinateDerivativesAt hAB u i.succ).valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ) -
      (concreteGapCoordinateDerivativesAt hAB u i.castSucc).valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)

theorem hasFDerivAt_canonicalExtendedCoordinateGapDifference
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    HasFDerivAt (canonicalExtendedCoordinateGapDifference hAB u hd)
      (gapDifferenceDifferentialAt hAB u hd) u.1 := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (hasFDerivAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.succ).sub
    (hasFDerivAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.castSucc)

theorem contDiffAt_canonicalExtendedCoordinateGapDifference
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    ContDiffAt ℝ 1 (canonicalExtendedCoordinateGapDifference hAB u hd) u.1 := by
  rw [contDiffAt_pi]
  intro i
  exact (contDiffAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.succ).sub
    (contDiffAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.castSucc)

/-- Every coordinate entry of the differential is literally the difference
of the two consecutive rows of `gapHeightJacobianModel`. -/
theorem gapDifferenceDifferentialAt_basis_eq_model
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (i j : Fin d) :
    gapDifferenceDifferentialAt hAB u hd (Pi.single j 1) i =
      gapDifferenceJacobianModel (endpointArrayOfInterior hAB u) i j := by
  change
    ((concreteGapCoordinateDerivativesAt hAB u i.succ).valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j 1) -
      ((concreteGapCoordinateDerivativesAt hAB u i.castSucc).valueDifferential.comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j 1) = _
  rw [← (hasFDerivAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.succ).fderiv,
    ← (hasFDerivAt_canonicalExtendedCoordinateGapHeight
      hAB u hd i.castSucc).fderiv,
    canonicalCoordinateGapHeight_fderiv_basis_eq_model,
    canonicalCoordinateGapHeight_fderiv_basis_eq_model]
  rfl

/-- Matrix form of the preceding entrywise derivative theorem. -/
theorem gapDifferenceDifferentialAt_toMatrix_eq_model
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    LinearMap.toMatrix' (gapDifferenceDifferentialAt hAB u hd).toLinearMap =
      gapDifferenceJacobianModel (endpointArrayOfInterior hAB u) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  exact gapDifferenceDifferentialAt_basis_eq_model hAB u hd i j

/-- Therefore the determinant condition is exactly invertibility of the
actual ambient differential consumed by the inverse function theorem. -/
theorem gapDifferenceDifferentialAt_det_ne_zero
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hdet : Matrix.det
      (gapDifferenceJacobianModel (endpointArrayOfInterior hAB u)) ≠ 0) :
    (gapDifferenceDifferentialAt hAB u hd).det ≠ 0 := by
  change LinearMap.det (gapDifferenceDifferentialAt hAB u hd).toLinearMap ≠ 0
  rw [← LinearMap.det_toMatrix',
    gapDifferenceDifferentialAt_toMatrix_eq_model hAB u hd]
  exact hdet

/-! ## Restriction to the open simplex and inverse function theorem -/

/-- The genuine source map in the open-simplex chart. -/
def coordinateGapDifference {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} → Fin d → ℝ :=
  fun v => gapDifference (endpointArrayOfInterior hAB v)

lemma canonicalExtendedCoordinateGapDifference_eq_coordinate
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u v : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    canonicalExtendedCoordinateGapDifference hAB u hd v.1 =
      coordinateGapDifference hAB v := by
  funext i
  simp only [canonicalExtendedCoordinateGapDifference,
    canonicalExtendedCoordinateGapHeight, extendedCoordinateGapHeight,
    dite_eq_left v.2, coordinateGapDifference, gapDifference,
    coordinateGapHeight]
  rfl

/-- On the positive-dimensional simplex, the determinant condition gives
a local homeomorphism by the finite-dimensional `C¹` inverse function
theorem. -/
theorem isLocalHomeomorph_coordinateGapDifference_of_determinant
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B) (hd : 1 ≤ d)
    (hdet : GapDifferenceJacobianDeterminantCondition d A B) :
    IsLocalHomeomorph (coordinateGapDifference (d := d) hAB) := by
  apply IsLocalHomeomorph.mk
  intro u
  let F := canonicalExtendedCoordinateGapDifference hAB u hd
  let L := gapDifferenceDifferentialAt hAB u hd
  have hLdet : L.det ≠ 0 :=
    gapDifferenceDifferentialAt_det_ne_zero hAB u hd
      (hdet (endpointArrayOfInterior hAB u))
  let eL : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    L.toContinuousLinearEquivOfDetNeZero hLdet
  have hFderiv : HasFDerivAt F (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u.1 := by
    change HasFDerivAt (canonicalExtendedCoordinateGapDifference hAB u hd)
      (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u.1
    rw [show (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) = L by
      exact L.coe_toContinuousLinearEquivOfDetNeZero hLdet]
    exact hasFDerivAt_canonicalExtendedCoordinateGapDifference hAB u hd
  have hFcont : ContDiffAt ℝ 1 F u.1 :=
    contDiffAt_canonicalExtendedCoordinateGapDifference hAB u hd
  let e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    hFcont.toOpenPartialHomeomorph F hFderiv (by norm_num)
  have hue : u.1 ∈ e.source :=
    hFcont.mem_toOpenPartialHomeomorph_source hFderiv (by norm_num)
  let S : TopologicalSpace.Opens (Fin d → ℝ) :=
    ⟨endpointNodeSpace d A B, isOpen_endpointNodeSpace d A B⟩
  have hS : Nonempty S := ⟨u⟩
  let es : OpenPartialHomeomorph S (Fin d → ℝ) := e.subtypeRestr hS
  refine ⟨es, ?_, ?_⟩
  · simpa only [es, OpenPartialHomeomorph.subtypeRestr_source,
      Set.mem_preimage] using hue
  · intro v _hv
    change coordinateGapDifference hAB v = F v.1
    exact (canonicalExtendedCoordinateGapDifference_eq_coordinate
      hAB u v hd).symm

/-! ## Endpoint arrays, including dimension zero -/

private theorem isLocalHomeomorph_gapDifference_zero
    {A B : ℝ} (hAB : AdmissibleInterval A B) :
    IsLocalHomeomorph
      (gapDifference : EndpointArray 0 A B → Fin 0 → ℝ) := by
  let u0 : Fin 0 → ℝ := fun i => Fin.elim0 i
  have hu0 : u0 ∈ endpointNodeSpace 0 A B := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · exact fun i => Fin.elim0 i
  let S := {u : Fin 0 → ℝ // u ∈ endpointNodeSpace 0 A B}
  let _ : Unique S := {
    default := ⟨u0, hu0⟩
    uniq := fun v => Subtype.ext (Subsingleton.elim _ _) }
  let e0 : S ≃ₜ (Fin 0 → ℝ) :=
    Homeomorph.homeomorphOfUnique S (Fin 0 → ℝ)
  let e : EndpointArray 0 A B ≃ₜ (Fin 0 → ℝ) :=
    (endpointArrayHomeomorph hAB).trans e0
  have heq : (gapDifference : EndpointArray 0 A B → Fin 0 → ℝ) = e := by
    funext nodes
    exact Subsingleton.elim _ _
  rw [heq]
  exact e.isLocalHomeomorph

/-- Shortest checked route from the explicit determinant condition to the
canonical unconditional local-homeomorphism statement.  At each array, that
array supplies its own admissible-interval witness.  Thus arbitrary `A,B`,
including an empty endpoint-array domain, are handled honestly.  The `d = 0`
branch is discharged without invoking a positive-dimensional critical-point
theorem. -/
theorem gapDifference_localHomeomorphStatement_of_determinant
    (d : ℕ) (A B : ℝ)
    (hdet : GapDifferenceJacobianDeterminantCondition d A B) :
    GapDifferenceLocalHomeomorphStatement d A B := by
  intro nodes
  let hAB : AdmissibleInterval A B := nodes.admissibleInterval
  by_cases hd0 : d = 0
  · subst d
    exact (isLocalHomeomorph_gapDifference_zero hAB) nodes
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hcoord :=
      isLocalHomeomorph_coordinateGapDifference_of_determinant hAB hd hdet
    have hchart := (endpointArrayHomeomorph (d := d) hAB).isLocalHomeomorph
    have hcomp := hcoord.comp hchart
    have heq :
        (gapDifference : EndpointArray d A B → Fin d → ℝ) =
          coordinateGapDifference hAB ∘ endpointArrayHomeomorph hAB := by
      funext r
      change gapDifference r = gapDifference
        (endpointArrayOfInterior hAB
          ⟨r.interior, r.interior_mem_endpointNodeSpace⟩)
      rw [endpointArrayOfInterior_interior]
    rw [heq]
    exact hcomp nodes

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/TopologyPackage.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Unconditional topology package for the gap-difference map

This file closes the de Boor--Pinkus topology chain.  The coherent-minor
argument proves the explicit Jacobian determinant condition; the committed
inverse-function and properness arguments then promote that condition first
to a local homeomorphism and finally to the canonical global homeomorphism
statement.
-/

namespace DeBoorPinkus

noncomputable section

/-- The explicit consecutive-difference Jacobian is nonsingular at every
endpoint array. -/
theorem gapDifference_jacobianDeterminantCondition
    (d : ℕ) (A B : ℝ) :
    GapDifferenceJacobianDeterminantCondition d A B := by
  intro nodes
  simpa only [gapDifferenceJacobianModel] using!
    gapHeightJacobianModel_consecutiveDifference_det_ne_zero nodes

/-- The gap-difference map is unconditionally a local homeomorphism. -/
theorem gapDifference_localHomeomorphStatement
    (d : ℕ) (A B : ℝ) :
    GapDifferenceLocalHomeomorphStatement d A B :=
  gapDifference_localHomeomorphStatement_of_determinant d A B
    (gapDifference_jacobianDeterminantCondition d A B)

/-- The canonical global homeomorphism statement for the gap-difference
map, obtained from local inversion and the committed properness theorem. -/
theorem gapDifference_homeomorphismStatement
    (d : ℕ) (A B : ℝ) :
    GapDifferenceHomeomorphismStatement d A B :=
  gapDifference_homeomorphismStatement_of_localHomeomorph
    (gapDifference_localHomeomorphStatement d A B)

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/OrientedCharts.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Oriented local charts for the tail-height map

This file supplies the analytic input isolated by `Orientation.lean`.  The
tail heights have the height-Jacobian with row zero deleted.  Coherent signs
make this square differential invertible; the inverse function theorem then
gives a chart.  Cramer's rule identifies every partial derivative of the
omitted height with the strictly negative coefficient recorded in
`heightZeroCramerCoefficient`.  Integrating those derivatives along a line
segment in a convex target proves the required strict order reversal.
-/

namespace DeBoorPinkus

open _root_.Filter _root_.Function _root_.Topology
open scoped BigOperators _root_.Matrix

noncomputable section

/-! ## The tail-height differential -/

/-- An ambient representative of all heights except height zero. -/
def canonicalExtendedCoordinateTailHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) : (Fin d → ℝ) → Fin d → ℝ :=
  fun v i => canonicalExtendedCoordinateGapHeight hAB u hd i.succ v

/-- The differential of the ambient tail-height representative. -/
def tailHeightDifferentialAt {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (_hd : 1 ≤ d) : (Fin d → ℝ) →L[ℝ] Fin d → ℝ :=
  ContinuousLinearMap.pi fun i =>
    (concreteGapCoordinateDerivativesAt hAB u i.succ).valueDifferential.comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)

theorem hasFDerivAt_canonicalExtendedCoordinateTailHeight
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    HasFDerivAt (canonicalExtendedCoordinateTailHeight hAB u hd)
      (tailHeightDifferentialAt hAB u hd) u.1 := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact hasFDerivAt_canonicalExtendedCoordinateGapHeight hAB u hd i.succ

theorem contDiffAt_canonicalExtendedCoordinateTailHeight
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    ContDiffAt ℝ 1 (canonicalExtendedCoordinateTailHeight hAB u hd) u.1 := by
  rw [contDiffAt_pi]
  intro i
  exact contDiffAt_canonicalExtendedCoordinateGapHeight hAB u hd i.succ

theorem tailHeightDifferentialAt_basis_eq_model
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (i j : Fin d) :
    tailHeightDifferentialAt hAB u hd (Pi.single j 1) i =
      gapHeightJacobianModel (endpointArrayOfInterior hAB u) i.succ j := by
  change
    ((concreteGapCoordinateDerivativesAt hAB u i.succ).valueDifferential.comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j 1) = _
  rw [← (hasFDerivAt_canonicalExtendedCoordinateGapHeight
    hAB u hd i.succ).fderiv]
  exact canonicalCoordinateGapHeight_fderiv_basis_eq_model hAB u hd i.succ j

theorem tailHeightDifferentialAt_toMatrix_eq_deletedZero
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    LinearMap.toMatrix' (tailHeightDifferentialAt hAB u hd).toLinearMap =
      (gapHeightJacobianModel (endpointArrayOfInterior hAB u)).submatrix
        (0 : Fin (d + 1)).succAbove id := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simpa using tailHeightDifferentialAt_basis_eq_model hAB u hd i j

theorem tailHeightDifferentialAt_det_eq_deletedZero
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    (tailHeightDifferentialAt hAB u hd).det =
      deletedRowMinor (gapHeightJacobianModel
        (endpointArrayOfInterior hAB u)) (0 : Fin (d + 1)) := by
  change LinearMap.det (tailHeightDifferentialAt hAB u hd).toLinearMap = _
  rw [← LinearMap.det_toMatrix',
    tailHeightDifferentialAt_toMatrix_eq_deletedZero hAB u hd]
  rfl

theorem tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    (tailHeightDifferentialAt hAB u hd).det ≠ 0 := by
  rw [tailHeightDifferentialAt_det_eq_deletedZero hAB u hd]
  exact deletedRowMinor_ne_zero_of_coherentSigns hsigns _

/-! ## The deleted-row Cramer identity -/

private lemma updateRow_tailMatrix_eq_permuted_deletedRow
    {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin d) ℝ) (k : Fin d) :
    (H.submatrix (0 : Fin (d + 1)).succAbove id).updateRow k (H 0) =
      (H.submatrix k.succ.succAbove id).submatrix k.cycleRange id := by
  let _ : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  ext i j
  by_cases hik : i = k
  · subst i
    simp
  · by_cases hil : i < k
    · rw [Matrix.updateRow_ne hik]
      simp only [Matrix.submatrix_apply, id_eq, Fin.zero_succAbove]
      rw [Fin.cycleRange_of_lt hil]
      rw [Fin.succAbove_succ_of_le k (i + 1) (by
        apply Fin.le_def.mpr
        rw [Fin.val_add_one_of_lt' (by omega)]
        omega)]
      apply congrArg (fun q => H q j)
      apply Fin.ext
      rw [Fin.val_castSucc, Fin.val_succ,
        Fin.val_add_one_of_lt' (by omega)]
    · have hki : k < i := lt_of_le_of_ne (le_of_not_gt hil) (Ne.symm hik)
      rw [Matrix.updateRow_ne hik]
      simp only [Matrix.submatrix_apply, id_eq, Fin.zero_succAbove]
      rw [Fin.cycleRange_of_gt hki]
      rw [Fin.succAbove_succ_of_lt k i hki]

/-- Replacing row `k` of the tail matrix by row zero is the deleted-`k+1`
minor, with exactly the row-cycle sign used in source equation (8). -/
theorem det_updateRow_tailMatrix
    {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin d) ℝ) (k : Fin d) :
    ((H.submatrix (0 : Fin (d + 1)).succAbove id).updateRow k (H 0)).det =
      (-1 : ℝ) ^ (k.val + 2) * deletedRowMinor H k.succ := by
  rw [updateRow_tailMatrix_eq_permuted_deletedRow H k, Matrix.det_permute]
  simp only [Fin.sign_cycleRange, deletedRowMinor]
  norm_num [pow_add]

/-! ## Cramer's rule for the omitted height -/

/-- The differential of height zero at an ordered coordinate vector. -/
def heightZeroDifferentialAt {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B}) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  (concreteGapCoordinateDerivativesAt hAB u (0 : Fin (d + 1))).valueDifferential.comp
    (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)

theorem heightZeroDifferentialAt_basis_eq_model
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (j : Fin d) :
    heightZeroDifferentialAt hAB u (Pi.single j 1) =
      gapHeightJacobianModel (endpointArrayOfInterior hAB u) 0 j := by
  change
    ((concreteGapCoordinateDerivativesAt hAB u 0).valueDifferential.comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j 1) = _
  rw [← (hasFDerivAt_canonicalExtendedCoordinateGapHeight
    hAB u hd 0).fderiv]
  exact canonicalCoordinateGapHeight_fderiv_basis_eq_model hAB u hd 0 j

private lemma continuousLinearEquiv_symm_apply_eq_nonsingInv_mulVec
    {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) (hdet : L.det ≠ 0)
    (v : Fin d → ℝ) :
    (L.toContinuousLinearEquivOfDetNeZero hdet).symm v =
      ((LinearMap.toMatrix' L.toLinearMap)⁻¹) *ᵥ v := by
  let eL := L.toContinuousLinearEquivOfDetNeZero hdet
  apply eL.injective
  change L (eL.symm v) = L
    (((LinearMap.toMatrix' L.toLinearMap)⁻¹) *ᵥ v)
  rw [show L (eL.symm v) = v by
    change eL (eL.symm v) = v
    exact eL.apply_symm_apply v]
  symm
  calc
    L (((LinearMap.toMatrix' L.toLinearMap)⁻¹) *ᵥ v) =
        LinearMap.toMatrix' L.toLinearMap *ᵥ
          (((LinearMap.toMatrix' L.toLinearMap)⁻¹) *ᵥ v) :=
      (LinearMap.toMatrix'_mulVec L.toLinearMap _).symm
    _ = ((LinearMap.toMatrix' L.toLinearMap) *
          (LinearMap.toMatrix' L.toLinearMap)⁻¹) *ᵥ v := by
      rw [Matrix.mulVec_mulVec]
    _ = v := by
      rw [Matrix.mul_nonsing_inv]
      · exact Matrix.one_mulVec v
      · exact isUnit_iff_ne_zero.mpr (by
          rw [LinearMap.det_toMatrix']
          exact hdet)

/-- The actual inverse-chart partial derivative of height zero is the
source's deleted-minor quotient. -/
theorem heightZeroDifferential_comp_tailInverse_basis
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) (k : Fin d) :
    (heightZeroDifferentialAt hAB u).comp
        ((tailHeightDifferentialAt hAB u hd).toContinuousLinearEquivOfDetNeZero
          (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
            hAB u hd hsigns)).symm.toContinuousLinearMap
        (Pi.single k 1) =
      heightZeroCramerCoefficient (endpointArrayOfInterior hAB u) hd k := by
  let H := gapHeightJacobianModel (endpointArrayOfInterior hAB u)
  let T := H.submatrix (0 : Fin (d + 1)).succAbove id
  let L := tailHeightDifferentialAt hAB u hd
  let D := heightZeroDifferentialAt hAB u
  have hLdet : L.det ≠ 0 :=
    tailHeightDifferentialAt_det_ne_zero_of_coherentSigns hAB u hd hsigns
  have hT : LinearMap.toMatrix' L.toLinearMap = T := by
    exact tailHeightDifferentialAt_toMatrix_eq_deletedZero hAB u hd
  have hTdet : T.det ≠ 0 := by
    rw [← hT, LinearMap.det_toMatrix']
    exact hLdet
  have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet
  have hD : ∀ j : Fin d, D (Pi.single j 1) = H 0 j := by
    intro j
    exact heightZeroDifferentialAt_basis_eq_model hAB u hd j
  have hinv :
      (L.toContinuousLinearEquivOfDetNeZero hLdet).symm (Pi.single k 1) =
        (T⁻¹) *ᵥ Pi.single k 1 := by
    rw [continuousLinearEquiv_symm_apply_eq_nonsingInv_mulVec L hLdet]
    rw [hT]
  change D ((L.toContinuousLinearEquivOfDetNeZero hLdet).symm
    (Pi.single k 1)) = _
  rw [hinv]
  have hD_apply (v : Fin d → ℝ) : D v = H 0 ⬝ᵥ v := by
    have hv : v = ∑ i : Fin d,
        (v i) • (Pi.single i (1 : ℝ) : Fin d → ℝ) :=
      pi_eq_sum_univ' v
    calc
      D v = D (∑ i : Fin d,
          (v i) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := congrArg D hv
      _ = ∑ i, v i * H 0 i := by
        simp only [map_sum, map_smul, smul_eq_mul, hD]
      _ = H 0 ⬝ᵥ v := by
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hD_apply, Matrix.dotProduct_mulVec, dotProduct_single_one]
  have hcramer := Matrix.det_smul_inv_vecMul_eq_cramer_transpose
    T (H 0) hTunit
  have hcramerK := congrFun hcramer k
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply] at hcramerK
  rw [det_updateRow_tailMatrix H k] at hcramerK
  rw [heightZeroCramerCoefficient]
  change (H 0 ᵥ* T⁻¹) k =
    (-1) ^ (k.val + 2) * deletedRowMinor H k.succ /
      deletedRowMinor H 0
  have hTdetMinor : T.det = deletedRowMinor H 0 := rfl
  rw [← hTdetMinor]
  apply (eq_div_iff hTdet).2
  nlinarith

/-! ## The genuine tail map on the open simplex -/

/-- Tail gap heights in the interior-coordinate chart. -/
def coordinateTailHeight {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B) :
    {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} → Fin d → ℝ :=
  fun v => tailGapHeight (endpointArrayOfInterior hAB v)

lemma canonicalExtendedCoordinateTailHeight_eq_coordinate
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u v : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    canonicalExtendedCoordinateTailHeight hAB u hd v.1 =
      coordinateTailHeight hAB v := by
  funext i
  simp only [canonicalExtendedCoordinateTailHeight,
    canonicalExtendedCoordinateGapHeight, extendedCoordinateGapHeight,
    dite_eq_left v.2, coordinateTailHeight, tailGapHeight,
    coordinateGapHeight]
  rfl

lemma canonicalExtendedCoordinateGapHeight_eq_coordinate
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u v : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) (g : Fin (d + 1)) :
    canonicalExtendedCoordinateGapHeight hAB u hd g v.1 =
      coordinateGapHeight hAB v g := by
  simp only [canonicalExtendedCoordinateGapHeight,
    extendedCoordinateGapHeight, dite_eq_left v.2]

/-- Although the inverse-function chart is constructed from an ambient
representative based at one point, at every other simplex point its
derivative is the point's own concrete tail differential. -/
theorem hasFDerivAt_canonicalTailHeight_at_simplexPoint
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (base x : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    HasFDerivAt (canonicalExtendedCoordinateTailHeight hAB base hd)
      (tailHeightDifferentialAt hAB x hd) x.1 := by
  apply (hasFDerivAt_canonicalExtendedCoordinateTailHeight
    hAB x hd).congr_of_eventuallyEq
  have hspace : endpointNodeSpace d A B ∈ 𝓝 x.1 :=
    (isOpen_endpointNodeSpace d A B).mem_nhds x.2
  filter_upwards [hspace] with v hv
  let v' : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B} := ⟨v, hv⟩
  exact (canonicalExtendedCoordinateTailHeight_eq_coordinate
    hAB base v' hd).trans
      (canonicalExtendedCoordinateTailHeight_eq_coordinate hAB x v' hd).symm

/-- The analogous base-independence for the omitted height. -/
theorem hasFDerivAt_canonicalHeightZero_at_simplexPoint
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (base x : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d) :
    HasFDerivAt (canonicalExtendedCoordinateGapHeight hAB base hd 0)
      (heightZeroDifferentialAt hAB x) x.1 := by
  apply (hasFDerivAt_canonicalExtendedCoordinateGapHeight
    hAB x hd 0).congr_of_eventuallyEq
  have hspace : endpointNodeSpace d A B ∈ 𝓝 x.1 :=
    (isOpen_endpointNodeSpace d A B).mem_nhds x.2
  filter_upwards [hspace] with v hv
  let v' : {w : Fin d → ℝ // w ∈ endpointNodeSpace d A B} := ⟨v, hv⟩
  exact (canonicalExtendedCoordinateGapHeight_eq_coordinate
    hAB base v' hd 0).trans
      (canonicalExtendedCoordinateGapHeight_eq_coordinate hAB x v' hd 0).symm

theorem heightZeroDifferential_comp_tailInverse_apply
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) (w : Fin d → ℝ) :
    (heightZeroDifferentialAt hAB u).comp
        ((tailHeightDifferentialAt hAB u hd).toContinuousLinearEquivOfDetNeZero
          (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
            hAB u hd hsigns)).symm.toContinuousLinearMap w =
      ∑ k, w k * heightZeroCramerCoefficient
        (endpointArrayOfInterior hAB u) hd k := by
  let C := (heightZeroDifferentialAt hAB u).comp
    ((tailHeightDifferentialAt hAB u hd).toContinuousLinearEquivOfDetNeZero
      (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
        hAB u hd hsigns)).symm.toContinuousLinearMap
  have hw : w = ∑ k : Fin d,
      (w k) • (Pi.single k (1 : ℝ) : Fin d → ℝ) := pi_eq_sum_univ' w
  change C w = _
  calc
    C w = C (∑ k : Fin d,
        (w k) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) := congrArg C hw
    _ = ∑ k, w k * C (Pi.single k 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [heightZeroDifferential_comp_tailInverse_basis hAB u hd hsigns k]

theorem heightZeroDifferential_comp_tailInverse_neg
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u))
    {w : Fin d → ℝ} (hw : ∀ k, 0 ≤ w k) (hw0 : w ≠ 0) :
    (heightZeroDifferentialAt hAB u).comp
        ((tailHeightDifferentialAt hAB u hd).toContinuousLinearEquivOfDetNeZero
          (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
            hAB u hd hsigns)).symm.toContinuousLinearMap w < 0 := by
  rw [heightZeroDifferential_comp_tailInverse_apply hAB u hd hsigns w]
  have hex : ∃ k, 0 < w k := by
    by_contra hn
    push Not at hn
    apply hw0
    funext k
    exact le_antisymm (hn k) (hw k)
  obtain ⟨k0, hk0⟩ := hex
  have hnonpos : ∀ k, w k * heightZeroCramerCoefficient
      (endpointArrayOfInterior hAB u) hd k ≤ 0 := by
    intro k
    exact mul_nonpos_of_nonneg_of_nonpos (hw k)
      (heightZeroCramerCoefficient_neg_of_coherentSigns
        _ hd hsigns k).le
  have hstrict : w k0 * heightZeroCramerCoefficient
      (endpointArrayOfInterior hAB u) hd k0 < 0 :=
    mul_neg_of_pos_of_neg hk0
      (heightZeroCramerCoefficient_neg_of_coherentSigns
        _ hd hsigns k0)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k0)]
  have herase : ∑ k ∈ Finset.univ.erase k0,
      w k * heightZeroCramerCoefficient
        (endpointArrayOfInterior hAB u) hd k ≤ 0 := by
    exact Finset.sum_nonpos fun k _ => hnonpos k
  linarith

/-! ## Differential of height zero through an ambient inverse chart -/

private theorem hasFDerivAt_heightZero_through_ambientInverse
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (base : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (e : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (he : (e : (Fin d → ℝ) → Fin d → ℝ) =
      canonicalExtendedCoordinateTailHeight hAB base hd)
    {y : Fin d → ℝ} (hy : y ∈ e.target)
    (hyspace : e.symm y ∈ endpointNodeSpace d A B)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB ⟨e.symm y, hyspace⟩)) :
    HasFDerivAt
      (fun q => canonicalExtendedCoordinateGapHeight hAB
        ⟨e.symm y, hyspace⟩ hd 0 (e.symm q))
      ((heightZeroDifferentialAt hAB ⟨e.symm y, hyspace⟩).comp
        (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
          (tailHeightDifferentialAt hAB ⟨e.symm y, hyspace⟩ hd)
            (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
              hAB ⟨e.symm y, hyspace⟩ hd hsigns)).symm.toContinuousLinearMap) y := by
  let u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} :=
    ⟨e.symm y, hyspace⟩
  let L := tailHeightDifferentialAt hAB u hd
  have hLdet : L.det ≠ 0 :=
    tailHeightDifferentialAt_det_ne_zero_of_coherentSigns hAB u hd hsigns
  let eL := L.toContinuousLinearEquivOfDetNeZero hLdet
  have heDeriv : HasFDerivAt e (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ)
      (e.symm y) := by
    rw [he]
    change HasFDerivAt (canonicalExtendedCoordinateTailHeight hAB base hd)
      (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u.1
    rw [show (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) = L by
      exact L.coe_toContinuousLinearEquivOfDetNeZero hLdet]
    exact hasFDerivAt_canonicalTailHeight_at_simplexPoint hAB base u hd
  have heInv : HasFDerivAt e.symm
      (eL.symm : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) y :=
    e.hasFDerivAt_symm hy heDeriv
  have hzero := hasFDerivAt_canonicalHeightZero_at_simplexPoint
    hAB u u hd
  exact hzero.comp y heInv

/-! ## The inverse-function chart and its simplex restriction -/

/-- The ambient inverse-function chart based at one endpoint array. -/
def ambientTailHeightChart {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ) := by
  let L := tailHeightDifferentialAt hAB u hd
  have hLdet : L.det ≠ 0 :=
    tailHeightDifferentialAt_det_ne_zero_of_coherentSigns hAB u hd hsigns
  let eL := L.toContinuousLinearEquivOfDetNeZero hLdet
  have hderiv : HasFDerivAt
      (canonicalExtendedCoordinateTailHeight hAB u hd)
      (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u.1 := by
    rw [show (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) = L by
      exact L.coe_toContinuousLinearEquivOfDetNeZero hLdet]
    exact hasFDerivAt_canonicalExtendedCoordinateTailHeight hAB u hd
  exact ContDiffAt.toOpenPartialHomeomorph
    (canonicalExtendedCoordinateTailHeight hAB u hd)
    (contDiffAt_canonicalExtendedCoordinateTailHeight hAB u hd)
    hderiv (by norm_num)

@[simp]
theorem ambientTailHeightChart_coe {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    (ambientTailHeightChart hAB u hd hsigns :
      (Fin d → ℝ) → Fin d → ℝ) =
      canonicalExtendedCoordinateTailHeight hAB u hd := by
  simp only [ambientTailHeightChart]
  apply ContDiffAt.toOpenPartialHomeomorph_coe

theorem mem_ambientTailHeightChart_source {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    u.1 ∈ (ambientTailHeightChart hAB u hd hsigns).source := by
  let L := tailHeightDifferentialAt hAB u hd
  have hLdet : L.det ≠ 0 :=
    tailHeightDifferentialAt_det_ne_zero_of_coherentSigns hAB u hd hsigns
  let eL := L.toContinuousLinearEquivOfDetNeZero hLdet
  have hderiv : HasFDerivAt
      (canonicalExtendedCoordinateTailHeight hAB u hd)
      (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u.1 := by
    rw [show (eL : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) = L by
      exact L.coe_toContinuousLinearEquivOfDetNeZero hLdet]
    exact hasFDerivAt_canonicalExtendedCoordinateTailHeight hAB u hd
  simpa only [ambientTailHeightChart] using
    (ContDiffAt.mem_toOpenPartialHomeomorph_source
      (contDiffAt_canonicalExtendedCoordinateTailHeight hAB u hd)
      hderiv (by norm_num))

/-- Restriction of the ambient IFT chart to the ordered open simplex. -/
def simplexTailHeightChart {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    OpenPartialHomeomorph
      {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} (Fin d → ℝ) :=
  let S : TopologicalSpace.Opens (Fin d → ℝ) :=
    ⟨endpointNodeSpace d A B, isOpen_endpointNodeSpace d A B⟩
  (ambientTailHeightChart hAB u hd hsigns).subtypeRestr
    (show Nonempty S from ⟨u⟩)

theorem mem_simplexTailHeightChart_source {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    u ∈ (simplexTailHeightChart hAB u hd hsigns).source := by
  simpa only [simplexTailHeightChart,
    OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using
      mem_ambientTailHeightChart_source hAB u hd hsigns

@[simp]
theorem simplexTailHeightChart_coe {d : ℕ} {A B : ℝ}
    (hAB : AdmissibleInterval A B)
    (u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsigns : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u)) :
    (simplexTailHeightChart hAB u hd hsigns :
      {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} → Fin d → ℝ) =
      coordinateTailHeight hAB := by
  funext v
  rw [show (simplexTailHeightChart hAB u hd hsigns :
      {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} → Fin d → ℝ) v =
      (ambientTailHeightChart hAB u hd hsigns) v.1 by rfl]
  rw [ambientTailHeightChart_coe]
  exact canonicalExtendedCoordinateTailHeight_eq_coordinate hAB u v hd

private theorem hasFDerivAt_coordinateHeightZero_through_simplexInverse
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (base : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsignsAll : ∀ nodes : EndpointArray d A B,
      CoherentHeightMaximalMinorSigns nodes)
    (hbase : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB base))
    {y : Fin d → ℝ}
    (hy : y ∈ (simplexTailHeightChart hAB base hd hbase).target) :
    let uy := (simplexTailHeightChart hAB base hd hbase).symm y
    HasFDerivAt
      (fun q => coordinateGapHeight hAB
        ((simplexTailHeightChart hAB base hd hbase).symm q) 0)
      ((heightZeroDifferentialAt hAB uy).comp
        (ContinuousLinearEquiv.toContinuousLinearMap
          (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
            (tailHeightDifferentialAt hAB uy hd)
            (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns
              hAB uy hd (hsignsAll (endpointArrayOfInterior hAB uy)))).symm)) y := by
  dsimp only
  let e := ambientTailHeightChart hAB base hd hbase
  let es := simplexTailHeightChart hAB base hd hbase
  let uy := es.symm y
  have hyAmbient : y ∈ e.target := by
    exact OpenPartialHomeomorph.subtypeRestr_target_subset e
      (show Nonempty {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} from ⟨base⟩) hy
  have hval : uy.1 = e.symm y := by
    change (Subtype.val ∘ es.symm) y = e.symm y
    exact e.subtypeRestr_symm_apply
      (show Nonempty {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} from ⟨base⟩) hy
  have hyspace : e.symm y ∈ endpointNodeSpace d A B := by
    rw [← hval]
    exact uy.2
  let ue : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} :=
    ⟨e.symm y, hyspace⟩
  have hue : ue = uy := Subtype.ext hval.symm
  have hderiv := hasFDerivAt_heightZero_through_ambientInverse
    hAB base hd e (ambientTailHeightChart_coe hAB base hd hbase)
    hyAmbient hyspace (hsignsAll (endpointArrayOfInterior hAB ue))
  have hevent : ∀ᶠ q in 𝓝 y, q ∈ es.target :=
    es.open_target.mem_nhds hy
  have heq :
      (fun q => coordinateGapHeight hAB (es.symm q) 0) =ᶠ[𝓝 y]
        (fun q => canonicalExtendedCoordinateGapHeight hAB ue hd 0 (e.symm q)) := by
    filter_upwards [hevent] with q hq
    have hqval : (es.symm q).1 = e.symm q := by
      change (Subtype.val ∘ es.symm) q = e.symm q
      exact e.subtypeRestr_symm_apply
        (show Nonempty {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} from ⟨base⟩) hq
    rw [← hqval]
    exact (canonicalExtendedCoordinateGapHeight_eq_coordinate
      hAB ue (es.symm q) hd 0).symm
  have hout := hderiv.congr_of_eventuallyEq heq
  convert hout using 1
  congr 3
  exact hue.symm
  congr 2
  exact hue.symm

/-! ## Integrating the negative Cramer partials -/

private theorem coordinateHeightZero_strictAntiOn_convexTarget
    {d : ℕ} {A B : ℝ} (hAB : AdmissibleInterval A B)
    (base : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B})
    (hd : 1 ≤ d)
    (hsignsAll : ∀ nodes : EndpointArray d A B,
      CoherentHeightMaximalMinorSigns nodes)
    (hbase : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB base))
    {V : Set (Fin d → ℝ)}
    (hVconvex : Convex ℝ V)
    (hV : V ⊆ (simplexTailHeightChart hAB base hd hbase).target)
    {y z : Fin d → ℝ} (hy : y ∈ V) (hz : z ∈ V)
    (hyz : ∀ i, y i ≤ z i) (hyzNe : y ≠ z) :
    coordinateGapHeight hAB
        ((simplexTailHeightChart hAB base hd hbase).symm z) 0 <
      coordinateGapHeight hAB
        ((simplexTailHeightChart hAB base hd hbase).symm y) 0 := by
  let es := simplexTailHeightChart hAB base hd hbase
  let φ : ℝ → ℝ := fun t =>
    coordinateGapHeight hAB (es.symm (AffineMap.lineMap y z t)) 0
  let w : Fin d → ℝ := z - y
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    exact sub_nonneg.mpr (hyz i)
  have hw0 : w ≠ 0 := by
    intro hwzero
    apply hyzNe
    exact (sub_eq_zero.mp hwzero).symm
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      AffineMap.lineMap y z t ∈ V :=
    hVconvex.lineMap_mem hy hz ht
  have hpathDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ
        (((heightZeroDifferentialAt hAB
            (es.symm (AffineMap.lineMap y z t))).comp
          (ContinuousLinearEquiv.toContinuousLinearMap
            (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
              (tailHeightDifferentialAt hAB
                (es.symm (AffineMap.lineMap y z t)) hd)
              (tailHeightDifferentialAt_det_ne_zero_of_coherentSigns hAB
                (es.symm (AffineMap.lineMap y z t)) hd
                (hsignsAll (endpointArrayOfInterior hAB
                  (es.symm (AffineMap.lineMap y z t)))))).symm)) w) t := by
    have houter :=
      hasFDerivAt_coordinateHeightZero_through_simplexInverse
        hAB base hd hsignsAll hbase
          (hV (hline t ht))
    have hcomp := houter.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := y) (b := z) (x := t))
    simpa only [φ, es, Function.comp_def, w] using hcomp
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hpathDeriv t ht).continuousAt.continuousWithinAt
  have hderivNeg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv φ t < 0 := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hpathDeriv t htIcc).deriv]
    exact heightZeroDifferential_comp_tailInverse_neg hAB
      (es.symm (AffineMap.lineMap y z t)) hd
      (hsignsAll (endpointArrayOfInterior hAB
        (es.symm (AffineMap.lineMap y z t)))) hw hw0
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    hcont hderivNeg
  have h01 := hanti (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one
  simpa only [φ, es, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using h01

/-! ## Assembly of the canonical oriented chart -/

/-- Coherent maximal-minor signs construct the local oriented chart required
by `Orientation.lean`.  The target is explicitly shrunk to a norm ball, so
its convexity is kernel-visible. -/
theorem nonempty_orientedTailHeightChart_of_coherentSigns
    {d : ℕ} {A B : ℝ} (hd : 1 ≤ d)
    (hsignsAll : ∀ nodes : EndpointArray d A B,
      CoherentHeightMaximalMinorSigns nodes)
    (nodes : EndpointArray d A B) :
    Nonempty (OrientedTailHeightChart nodes) := by
  let hAB : AdmissibleInterval A B := nodes.admissibleInterval
  let u : {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} :=
    (endpointArrayHomeomorph hAB) nodes
  have huNodes : endpointArrayOfInterior hAB u = nodes := by
    exact (endpointArrayHomeomorph hAB).symm_apply_apply nodes
  have hbase : CoherentHeightMaximalMinorSigns
      (endpointArrayOfInterior hAB u) := by
    rw [huNodes]
    exact hsignsAll nodes
  let es := simplexTailHeightChart hAB u hd hbase
  have huSource : u ∈ es.source :=
    mem_simplexTailHeightChart_source hAB u hd hbase
  let center : Fin d → ℝ := coordinateTailHeight hAB u
  have hcenter : center ∈ es.target := by
    have hmapped := es.map_source huSource
    change coordinateTailHeight hAB u ∈ es.target
    rw [← simplexTailHeightChart_coe hAB u hd hbase]
    exact hmapped
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp es.open_target center hcenter
  let ball : Set (Fin d → ℝ) := Metric.ball center r
  let esSmall : OpenPartialHomeomorph
      {v : Fin d → ℝ // v ∈ endpointNodeSpace d A B} (Fin d → ℝ) :=
    (es.symm.restrOpen ball Metric.isOpen_ball).symm
  have hesSmallTarget : esSmall.target = ball := by
    change es.target ∩ ball = ball
    exact Set.inter_eq_right.mpr hball
  have hcenterBall : center ∈ ball := Metric.mem_ball_self hr
  have hcenterSmallTarget : center ∈ esSmall.target := by
    rw [hesSmallTarget]
    exact hcenterBall
  have huSmallSource : u ∈ esSmall.source := by
    have hmapped := esSmall.map_target hcenterSmallTarget
    have hinv : esSmall.symm center = u := by
      change (es.symm.restrOpen ball Metric.isOpen_ball) center = u
      change es.symm center = u
      have hcenterEq : es u = center := by
        change es u = coordinateTailHeight hAB u
        exact congrFun (simplexTailHeightChart_coe hAB u hd hbase) u
      rw [← hcenterEq]
      exact es.left_inv huSource
    rwa [hinv] at hmapped
  let chart : OpenPartialHomeomorph (EndpointArray d A B) (Fin d → ℝ) :=
    (endpointArrayHomeomorph hAB).transOpenPartialHomeomorph esSmall
  have hnodesSource : nodes ∈ chart.source := by
    change nodes ∈ (Homeomorph.transOpenPartialHomeomorph
      (endpointArrayHomeomorph hAB) esSmall).source
    rw [Homeomorph.transOpenPartialHomeomorph_source]
    change u ∈ esSmall.source
    exact huSmallSource
  have hchartEq :
      (tailGapHeight : EndpointArray d A B → Fin d → ℝ) = chart := by
    funext x
    change tailGapHeight x = esSmall ((endpointArrayHomeomorph hAB) x)
    change tailGapHeight x = es ((endpointArrayHomeomorph hAB) x)
    rw [simplexTailHeightChart_coe]
    change tailGapHeight x = tailGapHeight
      (endpointArrayOfInterior hAB ((endpointArrayHomeomorph hAB) x))
    congr 1
    exact (endpointArrayHomeomorph hAB).symm_apply_apply x |>.symm
  have hchartTarget : chart.target = ball := by
    change (Homeomorph.transOpenPartialHomeomorph
      (endpointArrayHomeomorph hAB) esSmall).target = ball
    rw [Homeomorph.transOpenPartialHomeomorph_target, hesSmallTarget]
  have hconvex : Convex ℝ chart.target := by
    rw [hchartTarget]
    exact convex_ball center r
  refine ⟨{
    chart := chart
    mem_source := hnodesSource
    chart_eq := hchartEq
    convex_target := hconvex
    height_zero_strictAnti := ?_ }⟩
  intro y z hy hz hyz hyzNe
  have hyBall : y ∈ ball := by rwa [← hchartTarget]
  have hzBall : z ∈ ball := by rwa [← hchartTarget]
  have hstrict := coordinateHeightZero_strictAntiOn_convexTarget
    hAB u hd hsignsAll hbase (convex_ball center r) hball
      hyBall hzBall hyz hyzNe
  change (chart.symm z).height 0 < (chart.symm y).height 0
  change (endpointArrayOfInterior hAB (esSmall.symm z)).height 0 <
    (endpointArrayOfInterior hAB (esSmall.symm y)).height 0
  change coordinateGapHeight hAB (esSmall.symm z) 0 <
    coordinateGapHeight hAB (esSmall.symm y) 0
  change coordinateGapHeight hAB (es.symm z) 0 <
    coordinateGapHeight hAB (es.symm y) 0
  exact hstrict

/-- The local orientation proposition isolated by `Orientation.lean` is a
theorem of the ordinary coherent-sign input.  Height-zero continuity is
unconditional; for `d = 0` the chart clause is vacuous because it quantifies
an impossible witness `1 ≤ 0`. -/
theorem tailHeightLocalOrientationStatement_of_coherentSigns
    (d : ℕ) (A B : ℝ)
    (hsignsAll : ∀ nodes : EndpointArray d A B,
      CoherentHeightMaximalMinorSigns nodes) :
    TailHeightLocalOrientationStatement d A B := by
  refine ⟨continuous_endpointArray_height (0 : Fin (d + 1)), ?_⟩
  intro hd nodes
  exact nonempty_orientedTailHeightChart_of_coherentSigns hd hsignsAll nodes

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/DeBoorPinkus/Package.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Unconditional de Boor--Pinkus package

This module is the final assembly layer for the endpoint-fixed comparison
theory.  The interlacing/minor computation supplies coherent orientation,
the topology package supplies the global gap-difference homeomorphism, and
the oriented local charts supply the path and ray lifts.  No additional
hypothesis is introduced here.
-/

namespace DeBoorPinkus

noncomputable section

/-- The tail-height map has coherently oriented local charts at every
endpoint array. -/
theorem tailHeightLocalOrientationStatement (d : ℕ) (A B : ℝ) :
    TailHeightLocalOrientationStatement d A B :=
  tailHeightLocalOrientationStatement_of_coherentSigns d A B
    coherentHeightMaximalMinorSigns_unconditional

/-- The global increasing-segment and decreasing-ray lifts, with their
source-faithful height-zero orientation. -/
theorem gapHeightPathRayOrientationStatement (d : ℕ) (A B : ℝ) :
    GapHeightPathRayOrientationStatement d A B :=
  gapHeightPathRayOrientation_of_homeomorphism_of_localOrientation
    (gapDifference_homeomorphismStatement d A B)
    (tailHeightLocalOrientationStatement d A B)

/-- The unconditional comparison package used by the block-collapse
argument. -/
theorem comparisonPackage (d : ℕ) (A B : ℝ) :
    ComparisonPackage d A B :=
  comparisonPackage_of_homeomorphism_of_pathRayOrientation
    (gapDifference_homeomorphismStatement d A B)
    (gapHeightPathRayOrientationStatement d A B)

/-- Smoke theorem: the package contains the unique equioscillating endpoint
array asserted by source Theorem 1. -/
theorem existsUniqueEquioscillatingStatement (d : ℕ) (A B : ℝ) :
    ExistsUniqueEquioscillatingStatement d A B :=
  (comparisonPackage d A B).exists_unique_equioscillating

end

end DeBoorPinkus
end

/-! ### Upstream module `Erdos1153/Collapse/BlockAdapter.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Arbitrary-cardinality wrapper for block localization

The core collapse theorem is naturally parameterized by a full array of
cardinality `q+2` and a block pattern with `d+2` nodes.  Dense-block
applications instead begin with arbitrary cardinalities `n,m` together with
proofs `2 ≤ n` and `2 ≤ m`.  This file performs exactly those two
reparameterizations, dispatches the four placements, and exposes the global
gap index as `block.start + g.val`.
-/

namespace Collapse

open Erdos1153.DeBoorPinkus

noncomputable section

namespace ConsecutiveBlock

/-- The global nodal gap corresponding to a local gap of a consecutive
block. -/
def gapIndex {n m : ℕ} (block : ConsecutiveBlock n m)
    (g : Fin (m - 1)) : Fin (n - 1) :=
  ⟨block.start + g.val, by
    have hg := g.isLt
    have hfit := block.fits
    omega⟩

end ConsecutiveBlock

/-- Once a placement is supplied, the unconditional de Boor--Pinkus package
and the checked `Spec` theorem give the desired internal block gap. -/
private theorem exists_blockGap_ge_equioscHeight_of_placement
    {q d : ℕ} (nodes : OrderedNodes (q + 2))
    (block : ConsecutiveBlock (q + 2) (d + 2))
    (pattern : EndpointArray d 0 1) (hequi : Equioscillates pattern)
    (place : Placement) (hplace : place.Valid block) :
    ∃ g : Fin (d + 1),
      pattern.height (0 : Fin (d + 1)) ≤
        gapHeight nodes (block.gapIndex g) := by
  let spec : Spec (q + 2) d :=
    { nodes := nodes
      block := block
      pattern := pattern
      placement := place
      placement_valid := hplace }
  obtain ⟨g, hg⟩ := spec.exists_block_gap_ge_equioscHeight
    (comparisonPackage q spec.sourceLeft spec.sourceRight) hequi
  refine ⟨g, ?_⟩
  simpa only [Spec.gapIndex, ConsecutiveBlock.gapIndex, spec] using hg

/-- General block-localization API.

For any consecutive `m`-node block in an ordered `n`-node array, an
equioscillating normalized `m`-node pattern forces one of the original
internal block gaps to have height at least the common pattern height.  The
returned global gap is literally indexed by `block.start + g.val`.
-/
theorem exists_consecutiveBlock_gap_ge_equioscHeight
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (nodes : OrderedNodes n) (block : ConsecutiveBlock n m)
    (pattern : EndpointArray (m - 2) 0 1)
    (hequi : Equioscillates pattern) :
    ∃ g : Fin (m - 1),
      pattern.height (⟨0, by omega⟩ : Fin ((m - 2) + 1)) ≤
        gapHeight nodes (block.gapIndex g) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n = q + 2 :=
    ⟨n - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = d + 2 :=
    ⟨m - 2, by omega⟩
  subst n
  subst m
  rcases placement_classification block with hfull | hleft | hright | hinterior
  · exact exists_blockGap_ge_equioscHeight_of_placement
      nodes block pattern hequi .full hfull
  · exact exists_blockGap_ge_equioscHeight_of_placement
      nodes block pattern hequi .leftEndpoint hleft
  · exact exists_blockGap_ge_equioscHeight_of_placement
      nodes block pattern hequi .rightEndpoint hright
  · exact exists_blockGap_ge_equioscHeight_of_placement
      nodes block pattern hequi .interior hinterior

end

end Collapse
end

/-! ### Upstream module `Erdos1153/Density/DenseBlockWitness.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# A finite witness from the dense alternative

The central indices of an ordered array form a literal consecutive block.
When the density alternative holds and its denominator is no larger than the
ambient cardinality, that block has at least two nodes.  The unconditional
de Boor--Pinkus package therefore supplies a normalized equioscillating
pattern of the matching cardinality, and the arbitrary-block collapse
adapter places its common height below the height of an actual gap of the
original array.

This file turns that gap-height conclusion into a pointwise witness in the
original interval.  The last step uses compact attainment on the *same*
original nodal gap and the checked containment of every central-block gap in
`[a,b]`.
-/

namespace Density

open Erdos1153.Collapse
open Erdos1153.DeBoorPinkus

noncomputable section

/-- Under the dense alternative, once one density denominator fits in the
ambient cardinality, the central block contains at least two nodes. -/
lemma two_le_card_sparseIndices_of_dense {n K : ℕ}
    (nodes : OrderedNodes n) (a b : ℝ)
    (hden : densityDenominator K ≤ n)
    (hdense : DenseAt nodes.toNodeFamily a b K) :
    2 ≤ (sparseIndices nodes.toNodeFamily a b).card := by
  rw [denseAt_iff_div_lt_card] at hdense
  have hone : 1 ≤ n / densityDenominator K := by
    apply (Nat.le_div_iff_mul_le (densityDenominator_pos K)).2
    simpa only [one_mul] using hden
  omega

/-- The finite dense-block witness used by the asymptotic assembly.

Writing `m` for the number of central indices, the returned endpoint array
has exactly `m` nodes (`m - 2` interior nodes), is equioscillating, and its
common gap height is attained from below by the original Lebesgue function at
some point of `[a,b]`. -/
theorem exists_equioscillatingPattern_denseBlockWitness {n K : ℕ}
    (nodes : OrderedNodes n) {a b : ℝ} (hab : a < b)
    (hden : densityDenominator K ≤ n)
    (hdense : DenseAt nodes.toNodeFamily a b K) :
    let m := (sparseIndices nodes.toNodeFamily a b).card
    ∃ pattern : EndpointArray (m - 2) 0 1,
      Equioscillates pattern ∧
        ∃ t ∈ Set.Icc a b,
          pattern.height (⟨0, by omega⟩ : Fin ((m - 2) + 1)) ≤
            lebesgueFunction nodes.toNodeFamily t := by
  let m := (sparseIndices nodes.toNodeFamily a b).card
  have hm : 2 ≤ m := by
    exact two_le_card_sparseIndices_of_dense nodes a b hden hdense
  have hn : 2 ≤ n := (two_le_densityDenominator K).trans hden
  have hS : (sparseIndices nodes.toNodeFamily a b).Nonempty := by
    exact Finset.card_pos.mp (by simpa only [m] using (show 0 < m by omega))
  obtain ⟨pattern, hequi, _hunique⟩ :=
    existsUniqueEquioscillatingStatement (m - 2) 0 1
      (by norm_num [AdmissibleInterval])
  refine ⟨pattern, hequi, ?_⟩
  obtain ⟨g, hg⟩ := exists_consecutiveBlock_gap_ge_equioscHeight
    hn hm nodes (sparseConsecutiveBlock nodes a b hS) pattern hequi
  let globalGap : Fin (n - 1) :=
    (sparseConsecutiveBlock nodes a b hS).gapIndex g
  have hglobal :
      globalGap = sparseConsecutiveBlockGapIndex nodes a b hS g := by
    apply Fin.ext
    rfl
  obtain ⟨t, htgap, hgap, _hmax⟩ :=
    exists_lebesgueOn_eq_and_ge nodes.toNodeFamily
      (gap_left_lt_right nodes globalGap).le
  have htclosed : t ∈ closedGap nodes globalGap := by
    simpa only [closedGap] using htgap
  have htIcc : t ∈ Set.Icc a b := by
    rw [hglobal] at htclosed
    exact sparseConsecutiveBlock_closedGap_subset_Icc nodes hab hS g htclosed
  refine ⟨t, htIcc, ?_⟩
  have hgap' :
      gapHeight nodes globalGap = lebesgueFunction nodes.toNodeFamily t := by
    simpa only [gapHeight, closedGap] using hgap
  have hg' :
      pattern.height (⟨0, by omega⟩ : Fin ((m - 2) + 1)) ≤
        gapHeight nodes globalGap := by
    simpa only [globalGap] using hg
  exact hg'.trans_eq hgap'

end

end Density
end

/-! ### Upstream module `Erdos1153/Density/DenseAsymptoticTools.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Uniform arithmetic for the dense fixed-interval branch

The positive-density relation

`n < densityDenominator K * m`

forces `m` to grow uniformly with `n`.  This file records both the resulting
eventual cardinality bounds and the fixed multiplicative change of logarithm
needed when a block theorem is stated in terms of `m` rather than `n`.
-/

namespace Density

open _root_.Filter

noncomputable section

/-- Under a fixed positive-density relation, the dense cardinality eventually
exceeds every prescribed fixed natural threshold, uniformly in `m`. -/
theorem eventually_fixedThreshold_lt_of_dense (K T : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ,
      n < densityDenominator K * m → T < m := by
  filter_upwards [eventually_ge_atTop (densityDenominator K * T)] with n hn
  intro m hdense
  by_contra hm
  have hmle : m ≤ T := Nat.le_of_not_gt hm
  have hmul : densityDenominator K * m ≤ densityDenominator K * T :=
    Nat.mul_le_mul_left (densityDenominator K) hmle
  omega

/-- A fixed real constant is eventually smaller than any positive multiple
of the natural logarithm of a natural number. -/
lemma eventually_const_lt_pos_mul_log_nat (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, C < δ * Real.log (n : ℝ) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop (C / δ)] with n hn
  simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hn

/-- Replacing `log n` by the logarithm of any cardinality satisfying the
fixed dense relation costs less than half of `ε` eventually.  The bound is
uniform in `m`; `m ≤ n` is included in the interface used by the block
application, although the lower dense relation alone proves this direction. -/
theorem eventually_dense_log_comparison (K : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hεlt : ε < 2 / Real.pi) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ,
      n < densityDenominator K * m → m ≤ n →
        (2 / Real.pi - ε) * Real.log (n : ℝ) <
          (2 / Real.pi - ε / 2) * Real.log (m : ℝ) := by
  let D : ℕ := densityDenominator K
  let c' : ℝ := 2 / Real.pi - ε / 2
  have hDposNat : 0 < D := by
    simpa only [D] using densityDenominator_pos K
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDposNat
  have hc'pos : 0 < c' := by
    dsimp only [c']
    nlinarith
  have hpay := eventually_const_lt_pos_mul_log_nat
    (c' * Real.log (D : ℝ)) (ε / 2) (by positivity)
  filter_upwards [hpay, eventually_ge_atTop 1] with n hpayn hn
  intro m hdense _hmn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdenseReal : (n : ℝ) < (D : ℝ) * (m : ℝ) := by
    exact_mod_cast hdense
  have hquotlt : (n : ℝ) / (D : ℝ) < (m : ℝ) := by
    rw [div_lt_iff₀ hDpos]
    simpa only [mul_comm] using hdenseReal
  have hquotpos : (0 : ℝ) < (n : ℝ) / (D : ℝ) :=
    div_pos hnpos hDpos
  have hloglt :
      Real.log (n : ℝ) - Real.log (D : ℝ) < Real.log (m : ℝ) := by
    have := Real.log_lt_log hquotpos hquotlt
    rwa [Real.log_div (ne_of_gt hnpos) (ne_of_gt hDpos)] at this
  have hscaled :
      c' * (Real.log (n : ℝ) - Real.log (D : ℝ)) <
        c' * Real.log (m : ℝ) :=
    mul_lt_mul_of_pos_left hloglt hc'pos
  dsimp only [c'] at hpayn hscaled ⊢
  nlinarith

/-- The two uniform dense-branch consequences packaged at one eventual
threshold.  The natural threshold `T` can in particular be instantiated by
`2` or by any fixed threshold required by an equioscillating-height lemma. -/
theorem eventually_dense_cardinality_and_log (K T : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hεlt : ε < 2 / Real.pi) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ,
      n < densityDenominator K * m → m ≤ n →
        T < m ∧
          (2 / Real.pi - ε) * Real.log (n : ℝ) <
            (2 / Real.pi - ε / 2) * Real.log (m : ℝ) := by
  filter_upwards [eventually_fixedThreshold_lt_of_dense K T,
    eventually_dense_log_comparison K hε hεlt] with n hthreshold hlog
  intro m hdense hmn
  exact ⟨hthreshold m hdense, hlog m hdense hmn⟩

end

end Density
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyParameters.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Finite parameter selection for the sharp energy constant

The normalized energy coefficient tends to one when the geometric ratio
`q` tends down to one, the two integer divisors tend to infinity, and the
harmonic loss `eta` tends down to zero.  This file makes that selection
fully explicit, with no asymptotic or node-theoretic input.
-/

namespace ClassicalBound

noncomputable section

/-- For every positive error, the four elementary losses in the energy
argument can be chosen so that the resulting coefficient is strictly above
`2 / pi - eps`.

The witnesses in the proof are `q = 1 + delta`, `eta = delta`, and equal
natural divisors larger than `delta⁻¹`, where
`delta = min (1/4) (eps*pi/12)`.
-/
theorem exists_energy_parameters (eps : ℝ) (heps : 0 < eps) :
    ∃ (q : ℝ) (R L : ℕ) (eta : ℝ),
      1 < q ∧ 1 ≤ R ∧ 1 < L ∧ 0 < eta ∧ eta < 1 ∧
      2 * ((1 - (R : ℝ)⁻¹) ^ 2 / (q * Real.pi)) *
          (1 - (L : ℝ)⁻¹) ^ 2 * (1 - eta) >
        2 / Real.pi - eps := by
  let delta : ℝ := min (1 / 4 : ℝ) (eps * Real.pi / 12)
  have hepspi : 0 < eps * Real.pi := mul_pos heps Real.pi_pos
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_quarter : delta ≤ (1 / 4 : ℝ) := by
    exact min_le_left _ _
  have hdelta_budget : delta ≤ eps * Real.pi / 12 := by
    exact min_le_right _ _
  have hdelta_one : delta < 1 := hdelta_quarter.trans_lt (by norm_num)
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt delta⁻¹
  let N : ℕ := M + 2
  have hN : delta⁻¹ < (N : ℝ) := by
    dsimp [N]
    norm_num only [Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hNpos : 0 < (N : ℝ) := by
    dsimp [N]
    positivity
  have hNone : 1 ≤ N := by
    dsimp [N]
    omega
  have hNtwo : 1 < N := by
    dsimp [N]
    omega
  let a : ℝ := (N : ℝ)⁻¹
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha_delta : a < delta := by
    dsimp [a]
    exact (inv_lt_comm₀ hdelta hNpos).1 hN
  have ha_quarter : a < (1 / 4 : ℝ) :=
    ha_delta.trans_le hdelta_quarter

  let A : ℝ := (1 - a) ^ 2
  let w : ℝ := 1 - 2 * delta
  let ratio : ℝ := (1 - delta) / (1 + delta)
  have hu : 0 ≤ 1 - 2 * a := by nlinarith
  have hw : 0 ≤ w := by
    dsimp [w]
    nlinarith
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have huA : 1 - 2 * a ≤ A := by
    dsimp [A]
    nlinarith [sq_nonneg a]
  have hratio : w ≤ ratio := by
    dsimp [w, ratio]
    apply (le_div_iff₀ (by linarith : 0 < 1 + delta)).2
    nlinarith [sq_nonneg delta]
  have hratio_nonneg : 0 ≤ ratio := by
    dsimp [ratio]
    exact div_nonneg (sub_nonneg.mpr hdelta_one.le)
      (by linarith : 0 ≤ 1 + delta)

  have hfirst :
      1 - 4 * a ≤ (1 - 2 * a) * (1 - 2 * a) := by
    nlinarith [sq_nonneg a]
  have hsecond :
      1 - 4 * a - 2 * delta ≤ (1 - 4 * a) * w := by
    dsimp [w]
    nlinarith [mul_nonneg ha.le hdelta.le]
  have hproduct_loss :
      1 - 4 * a - 2 * delta ≤
        (1 - 2 * a) * (1 - 2 * a) * w := by
    exact hsecond.trans (mul_le_mul_of_nonneg_right hfirst hw)
  have hsquares :
      (1 - 2 * a) * (1 - 2 * a) ≤ A * A := by
    calc
      (1 - 2 * a) * (1 - 2 * a) ≤ A * (1 - 2 * a) :=
        mul_le_mul_of_nonneg_right huA hu
      _ ≤ A * A := mul_le_mul_of_nonneg_left huA hA
  have hnormalized :
      1 - 4 * a - 2 * delta ≤ A * A * ratio := by
    calc
      1 - 4 * a - 2 * delta ≤
          (1 - 2 * a) * (1 - 2 * a) * w := hproduct_loss
      _ ≤ A * A * w := mul_le_mul_of_nonneg_right hsquares hw
      _ ≤ A * A * ratio :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hA hA)
  have hloss : 4 * a + 2 * delta < eps * Real.pi / 2 := by
    have hsmall : 4 * a + 2 * delta < 6 * delta := by
      nlinarith
    have hbudget : 6 * delta ≤ eps * Real.pi / 2 := by
      nlinarith
    exact hsmall.trans_le hbudget
  have hnormalized_strict :
      1 - eps * Real.pi / 2 < A * A * ratio := by
    nlinarith

  refine ⟨1 + delta, N, N, delta, by linarith, hNone, hNtwo,
    hdelta, hdelta_one, ?_⟩
  have hexpression :
      2 * ((1 - ((N : ℝ))⁻¹) ^ 2 / ((1 + delta) * Real.pi)) *
          (1 - ((N : ℝ))⁻¹) ^ 2 * (1 - delta) =
        (2 / Real.pi) * (A * A * ratio) := by
    dsimp [A, a, ratio]
    have hdeltaDen : (1 + delta) ≠ 0 := by linarith
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp [hdeltaDen, hNne, Real.pi_ne_zero]
  rw [hexpression]
  have hcoefficient : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hmul := mul_lt_mul_of_pos_left hnormalized_strict hcoefficient
  have hbaseline :
      (2 / Real.pi) * (1 - eps * Real.pi / 2) =
        2 / Real.pi - eps := by
    field_simp [Real.pi_ne_zero]
  rwa [hbaseline] at hmul

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/Statement.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The sharp classical full-interval bound: statement and certificate interface

This file records the exact Phase 4 proposition without asserting it as a
theorem.  It also gives a checked polynomial certificate which is sufficient
to prove any one of its finite-`n` inequalities.

The distinction is intentional.  The pinned Tao paper cites the classical
Bernstein--Erdős--Turán lower bounds, but does not contain their proofs.
-/

namespace ClassicalBound

noncomputable section

/-- The desired sharp lower bound for one cardinality and one node family. -/
def FullIntervalAt {n : ℕ} (nodes : NodeFamily n) (ε : ℝ) : Prop :=
  (2 / Real.pi - ε) * Real.log (n : ℝ) < lebesgueOn nodes (-1) 1

/-- The exact uniform epsilon/eventual classical full-interval proposition.

The threshold is chosen before `n` and before the node family.  Thus it is
uniform over every family of exactly `n` distinct nodes in `[-1,1]`.
-/
def FullIntervalEventual : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ nodes : NodeFamily n,
      FullIntervalAt nodes ε

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/Mesoscopic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Exact norming polynomials and the harmonic scale

The classical sharp proof must produce logarithmic mass from mesoscopic
indices.  This file formalizes two source-transparent pieces of that route:

* the exact dual/norming polynomial for the Lebesgue function; and
* the elementary comparison `log n ≤ H_(n-1)`.

No lower bound for arbitrary nodes is assumed here.
-/

namespace ClassicalBound

noncomputable section

/-- A `±1` sign chosen so that `interpolationSign x * x = |x|`.
We choose `+1` at zero; this makes every nodal value have absolute value
exactly one. -/
def interpolationSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

@[simp]
lemma abs_interpolationSign (x : ℝ) : |interpolationSign x| = 1 := by
  unfold interpolationSign
  split_ifs <;> norm_num

lemma interpolationSign_mul_self (x : ℝ) : interpolationSign x * x = |x| := by
  unfold interpolationSign
  split_ifs with hx
  · simp [abs_of_nonneg hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [abs_of_nonpos hx']

/-- The real-valued harmonic scale used by mesoscopic row sums. -/
def realHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/Sharp.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Algebraic spine of a sharp classical bound

This file develops the source-free barycentric identities needed by the
classical Bernstein--Erdős--Turán route.  The central object is the monic
nodal polynomial.  Away from the nodes, the Lebesgue function is exactly its
absolute value times a reciprocal derivative-distance row.

The final universal harmonic lower bound is not asserted here.  Its missing
content is a genuine finite geometric dichotomy: either a normalized
reciprocal row has harmonic mass at a point where the nodal polynomial is
large, or the failure of that clock estimate must itself force a large
cardinal polynomial.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- The monic degree-`n` polynomial whose roots are exactly the nodes. -/
def nodalPolynomial {n : ℕ} (nodes : NodeFamily n) : ℝ[X] :=
  Lagrange.nodal Finset.univ nodes.point

/-- At a simple node, the derivative of the nodal polynomial is the product
of all the remaining differences. -/
lemma derivative_nodalPolynomial_eval_node {n : ℕ} (nodes : NodeFamily n)
    (k : Fin n) :
    (nodalPolynomial nodes).derivative.eval (nodes.point k) =
      ∏ j ∈ Finset.univ.erase k, (nodes.point k - nodes.point j) := by
  rw [nodalPolynomial,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k),
    Lagrange.eval_nodal]

/-- Node injectivity makes every nodal derivative nonzero. -/
lemma derivative_nodalPolynomial_eval_node_ne_zero {n : ℕ}
    (nodes : NodeFamily n) (k : Fin n) :
    (nodalPolynomial nodes).derivative.eval (nodes.point k) ≠ 0 := by
  rw [derivative_nodalPolynomial_eval_node, Finset.prod_ne_zero_iff]
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (nodes.point_ne hjk.symm)

/-- Polynomial barycentric form before evaluation. -/
lemma lagrangeBasis_eq_C_derivative_inv_mul_nodal_erase {n : ℕ}
    (nodes : NodeFamily n) (k : Fin n) :
    lagrangeBasis nodes k =
      Polynomial.C
          ((nodalPolynomial nodes).derivative.eval (nodes.point k))⁻¹ *
        Lagrange.nodal (Finset.univ.erase k) nodes.point := by
  change Lagrange.basis Finset.univ nodes.point k = _
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ k),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ k),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k)]
  rfl

/-- Derivative of a cardinal polynomial at a different node, expressed only
through the two nodal derivatives and the node separation. -/
lemma derivative_lagrangeBasis_eval_of_ne {n : ℕ} (nodes : NodeFamily n)
    {j k : Fin n} (hjk : j ≠ k) :
    (lagrangeBasis nodes k).derivative.eval (nodes.point j) =
      (nodalPolynomial nodes).derivative.eval (nodes.point j) *
        ((nodalPolynomial nodes).derivative.eval (nodes.point k))⁻¹ *
          (nodes.point j - nodes.point k)⁻¹ := by
  let q : ℝ[X] := Lagrange.nodal (Finset.univ.erase k) nodes.point
  have hjmem : j ∈ Finset.univ.erase k := by
    exact Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  have hdiff : nodes.point j - nodes.point k ≠ 0 :=
    sub_ne_zero.mpr (nodes.point_ne hjk)
  have hfactor :
      (nodalPolynomial nodes).derivative.eval (nodes.point j) =
        (nodes.point j - nodes.point k) * q.derivative.eval (nodes.point j) := by
    rw [nodalPolynomial,
      Lagrange.nodal_eq_mul_nodal_erase (s := Finset.univ)
        (v := nodes.point) (Finset.mem_univ k)]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, one_mul, q]
    rw [Lagrange.eval_nodal_at_node hjmem, zero_add]
  have hq : q.derivative.eval (nodes.point j) =
      (nodalPolynomial nodes).derivative.eval (nodes.point j) *
        (nodes.point j - nodes.point k)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hdiff).2
    rw [mul_comm]
    exact hfactor.symm
  rw [lagrangeBasis_eq_C_derivative_inv_mul_nodal_erase,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C, hq]
  ring

/-- Reciprocal derivative identity for two different cardinal polynomials.
This is the exact algebraic cancellation used in classical clock/defect
arguments. -/
lemma derivative_lagrangeBasis_mul_swap {n : ℕ} (nodes : NodeFamily n)
    {j k : Fin n} (hjk : j ≠ k) :
    (lagrangeBasis nodes k).derivative.eval (nodes.point j) *
        (lagrangeBasis nodes j).derivative.eval (nodes.point k) =
      -((nodes.point j - nodes.point k) ^ 2)⁻¹ := by
  rw [derivative_lagrangeBasis_eval_of_ne nodes hjk,
    derivative_lagrangeBasis_eval_of_ne nodes hjk.symm]
  have hjderiv := derivative_nodalPolynomial_eval_node_ne_zero nodes j
  have hkderiv := derivative_nodalPolynomial_eval_node_ne_zero nodes k
  have hjkpoint : nodes.point j - nodes.point k ≠ 0 :=
    sub_ne_zero.mpr (nodes.point_ne hjk)
  have hkjpoint : nodes.point k - nodes.point j ≠ 0 :=
    sub_ne_zero.mpr (nodes.point_ne hjk.symm)
  field_simp
  ring

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/PairEnergy.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Clipped pair energy and derivative-row polynomials

This file isolates the finite algebraic half of a classical sharp
Bernstein--Erdős--Turán argument.  For every interpolation node `x_j`, the
polynomial `signedDerivativeRowPolynomial nodes j` assigns to the other
nodes the signs of the corresponding cross derivatives.  Its derivative at
`x_j` is therefore the full absolute derivative-row mass.

The final estimate in this file is conditional on the explicitly stated
pointwise clipped Bernstein inequality, applied only to these concrete row
polynomials.  No analytic Bernstein theorem is asserted here.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- The exact positive endpoint floor compatible with the cubic
Chebyshev-coefficient derivative estimate

`|p'| ≤ M * d * (d + 1) * (2 * d + 1) / 3`.

Multiplying that estimate by this floor leaves precisely `d * M`. -/
def cubicChebyshevFloor (d : ℕ) : ℝ :=
  3 / (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ))

lemma cubicChebyshevFloor_pos (d : ℕ) : 0 < cubicChebyshevFloor d := by
  unfold cubicChebyshevFloor
  positivity

lemma cubicChebyshevFloor_nonneg (d : ℕ) : 0 ≤ cubicChebyshevFloor d :=
  (cubicChebyshevFloor_pos d).le

/-- Exact cancellation with the cubic derivative factor. -/
lemma cubicChebyshevFloor_mul_cubicDerivativeFactor (d : ℕ) :
    cubicChebyshevFloor d *
        ((d : ℝ) * ((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / 3) =
      (d : ℝ) := by
  unfold cubicChebyshevFloor
  have h₁ : (((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h₂ : (((2 * d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp

/-- For positive degrees, the exact floor is bounded below by a simple
inverse-square scale. -/
lemma inv_two_mul_sq_le_cubicChebyshevFloor {d : ℕ} (hd : 1 ≤ d) :
    (2 * (d : ℝ) ^ 2)⁻¹ ≤ cubicChebyshevFloor d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdenpos :
      0 < (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) := by
    positivity
  have hlargepos : 0 < 6 * (d : ℝ) ^ 2 := by positivity
  have hdenle :
      (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) ≤
        6 * (d : ℝ) ^ 2 := by
    push_cast
    nlinarith
  calc
    (2 * (d : ℝ) ^ 2)⁻¹ = 3 / (6 * (d : ℝ) ^ 2) := by
      field_simp
      ring
    _ ≤ 3 / (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) := by
      apply (div_le_div_iff₀ hlargepos hdenpos).2
      nlinarith
    _ = cubicChebyshevFloor d := rfl

/-- The arcsine scale with its endpoint degeneration clipped at the exact
positive cubic-Chebyshev floor. -/
def clippedArcsineScale (d : ℕ) (x : ℝ) : ℝ :=
  max (Real.sqrt (1 - x ^ 2)) (cubicChebyshevFloor d)

lemma clippedArcsineScale_nonneg (d : ℕ) (x : ℝ) :
    0 ≤ clippedArcsineScale d x := by
  exact (Real.sqrt_nonneg _).trans (le_max_left _ _)

lemma clippedArcsineScale_pos (d : ℕ) (x : ℝ) :
    0 < clippedArcsineScale d x := by
  exact (cubicChebyshevFloor_pos d).trans_le (le_max_right _ _)

/-- The sign attached to the `k`th cardinal derivative in the row based at
`x_j`. -/
def derivativeRowSign {n : ℕ} (nodes : OrderedNodes n) (j k : Fin n) : ℝ :=
  interpolationSign
    ((lagrangeBasis nodes.toNodeFamily k).derivative.eval (nodes.point j))

/-- The signed derivative-row polynomial based at `x_j`:

`P_j = ∑_{k ≠ j} sign(ℓ_k'(x_j)) ℓ_k`.
-/
def signedDerivativeRowPolynomial {n : ℕ} (nodes : OrderedNodes n)
    (j : Fin n) : ℝ[X] :=
  ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
    Polynomial.C (derivativeRowSign nodes j k) *
      lagrangeBasis nodes.toNodeFamily k

lemma natDegree_signedDerivativeRowPolynomial_le {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) :
    (signedDerivativeRowPolynomial nodes j).natDegree ≤ n - 1 := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (natDegree_lagrangeBasis_le nodes.toNodeFamily k)

lemma degree_signedDerivativeRowPolynomial_lt {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) :
    (signedDerivativeRowPolynomial nodes j).degree < n := by
  by_cases hp : signedDerivativeRowPolynomial nodes j = 0
  · simp [hp]
  · rw [← Polynomial.natDegree_lt_iff_degree_lt hp]
    have hn : 0 < n := Fin.pos j
    exact (natDegree_signedDerivativeRowPolynomial_le nodes j).trans_lt (by omega)

@[simp]
lemma signedDerivativeRowPolynomial_eval_self {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) :
    (signedDerivativeRowPolynomial nodes j).eval (nodes.point j) = 0 := by
  classical
  simp only [signedDerivativeRowPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_eq_zero
  intro k hk
  have hjk : j ≠ k := by
    exact (Finset.mem_erase.mp hk).1.symm
  rw [lagrangeBasis_eval_of_ne nodes.toNodeFamily hjk, mul_zero]

lemma signedDerivativeRowPolynomial_eval_of_ne {n : ℕ}
    (nodes : OrderedNodes n) {j m : Fin n} (hmj : m ≠ j) :
    (signedDerivativeRowPolynomial nodes j).eval (nodes.point m) =
      derivativeRowSign nodes j m := by
  classical
  simp only [signedDerivativeRowPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single m]
  · rw [lagrangeBasis_eval_self, mul_one]
  · intro k hk hkm
    have hmk : m ≠ k := hkm.symm
    rw [lagrangeBasis_eval_of_ne nodes.toNodeFamily hmk, mul_zero]
  · intro hmnot
    exact (hmnot (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩)).elim

lemma abs_signedDerivativeRowPolynomial_eval_node_le_one {n : ℕ}
    (nodes : OrderedNodes n) (j m : Fin n) :
    |(signedDerivativeRowPolynomial nodes j).eval (nodes.point m)| ≤ 1 := by
  by_cases hmj : m = j
  · subst m
    simp
  · rw [signedDerivativeRowPolynomial_eval_of_ne nodes hmj,
      derivativeRowSign, abs_interpolationSign]

lemma abs_signedDerivativeRowPolynomial_eval_le_lebesgueFunction {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) (t : ℝ) :
    |(signedDerivativeRowPolynomial nodes j).eval t| ≤
      lebesgueFunction nodes.toNodeFamily t := by
  exact abs_eval_le_lebesgueFunction nodes.toNodeFamily
    (signedDerivativeRowPolynomial nodes j)
    (degree_signedDerivativeRowPolynomial_lt nodes j) t
    (abs_signedDerivativeRowPolynomial_eval_node_le_one nodes j)

lemma abs_signedDerivativeRowPolynomial_eval_le_lebesgueOn {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(signedDerivativeRowPolynomial nodes j).eval t| ≤
      lebesgueOn nodes.toNodeFamily (-1) 1 := by
  exact (abs_signedDerivativeRowPolynomial_eval_le_lebesgueFunction nodes j t).trans
    (lebesgueFunction_le_lebesgueOn nodes.toNodeFamily (by norm_num) ht)

lemma signedDerivativeRowPolynomial_derivative_eval_self {n : ℕ}
    (nodes : OrderedNodes n) (j : Fin n) :
    (signedDerivativeRowPolynomial nodes j).derivative.eval (nodes.point j) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
        |(lagrangeBasis nodes.toNodeFamily k).derivative.eval (nodes.point j)| := by
  classical
  simp only [signedDerivativeRowPolynomial, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k hk
  exact interpolationSign_mul_self _

/-- The pointwise analytic input needed by the finite argument.  It is
deliberately a proposition, not an asserted theorem: a proof must supply the
clipped Bernstein estimate for the particular polynomial, degree, point, and
full-interval norm displayed here. -/
def PointwiseClippedBernsteinAt (d : ℕ) (p : ℝ[X]) (x M : ℝ) : Prop :=
  1 ≤ d →
    p.natDegree ≤ d →
    x ∈ Set.Icc (-1 : ℝ) 1 →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M) →
    clippedArcsineScale d x * |p.derivative.eval x| ≤ (d : ℝ) * M

/-- The symmetric contribution of one distinct pair to the clipped energy. -/
def clippedPairWeight (d : ℕ) {n : ℕ} (nodes : OrderedNodes n)
    (j k : Fin n) : ℝ :=
  Real.sqrt
      (clippedArcsineScale d (nodes.point j) *
        clippedArcsineScale d (nodes.point k)) *
    |nodes.point j - nodes.point k|⁻¹

/-- One directed entry in a clipped absolute derivative row. -/
def clippedDerivativeRowEntry (d : ℕ) {n : ℕ} (nodes : OrderedNodes n)
    (j k : Fin n) : ℝ :=
  clippedArcsineScale d (nodes.point j) *
    |(lagrangeBasis nodes.toNodeFamily k).derivative.eval (nodes.point j)|

/-- Half the sum over ordered distinct pairs, hence one copy of every
unordered pair.  The pair weight is the geometric mean of the two clipped
arcsine scales divided by the node separation. -/
def clippedPairEnergy (d : ℕ) {n : ℕ} (nodes : OrderedNodes n) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ j : Fin n,
    ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
      clippedPairWeight d nodes j k

/-- AM--GM together with the exact cross-derivative product identity turns
one symmetric pair-energy term into the two directed derivative entries. -/
lemma two_mul_clippedPairWeight_le_rowEntries {d n : ℕ}
    (nodes : OrderedNodes n) {j k : Fin n} (hjk : j ≠ k) :
    2 * clippedPairWeight d nodes j k ≤
      clippedDerivativeRowEntry d nodes j k +
        clippedDerivativeRowEntry d nodes k j := by
  let sj := clippedArcsineScale d (nodes.point j)
  let sk := clippedArcsineScale d (nodes.point k)
  let Aj := |(lagrangeBasis nodes.toNodeFamily k).derivative.eval (nodes.point j)|
  let Ak := |(lagrangeBasis nodes.toNodeFamily j).derivative.eval (nodes.point k)|
  let r := Real.sqrt (sj * sk) * |nodes.point j - nodes.point k|⁻¹
  have hsj : 0 ≤ sj := clippedArcsineScale_nonneg _ _
  have hsk : 0 ≤ sk := clippedArcsineScale_nonneg _ _
  have hcross : Aj * Ak = (|nodes.point j - nodes.point k| ^ 2)⁻¹ := by
    dsimp only [Aj, Ak]
    rw [← abs_mul, derivative_lagrangeBasis_mul_swap nodes.toNodeFamily hjk]
    simp only [abs_neg, abs_inv, abs_pow]
  have hr_sq : r ^ 2 = (sj * Aj) * (sk * Ak) := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hsj hsk), inv_pow, ← hcross]
    ring
  change 2 * r ≤ sj * Aj + sk * Ak
  exact two_mul_le_add_of_sq_le_mul
    (mul_nonneg hsj (abs_nonneg _))
    (mul_nonneg hsk (abs_nonneg _)) hr_sq.le

/-- Swapping the two indices preserves a complete off-diagonal double sum. -/
private lemma sum_erase_swap {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f k j) =
      ∑ j : Fin n, ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f j k := by
  classical
  calc
    (∑ j : Fin n,
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f k j) =
        ∑ j : Fin n, ((∑ k : Fin n, f k j) - f j j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact eq_sub_of_add_eq
        (Finset.sum_erase_add Finset.univ (fun k ↦ f k j)
          (Finset.mem_univ j))
    _ = (∑ j : Fin n, ∑ k : Fin n, f k j) - ∑ j : Fin n, f j j := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin n, ∑ k : Fin n, f j k) - ∑ j : Fin n, f j j := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ((∑ k : Fin n, f j k) - f j j) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ j : Fin n,
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (eq_sub_of_add_eq
        (Finset.sum_erase_add Finset.univ (fun k ↦ f j k)
          (Finset.mem_univ j))).symm

/-- The total clipped pair energy is bounded by the full directed clipped
derivative mass.  This statement is entirely finite algebra. -/
lemma two_mul_clippedPairEnergy_le_derivativeRows {d n : ℕ}
    (nodes : OrderedNodes n) :
    2 * clippedPairEnergy d nodes ≤
      ∑ j : Fin n,
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
          clippedDerivativeRowEntry d nodes j k := by
  classical
  let E : ℝ := ∑ j : Fin n,
    ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
      clippedPairWeight d nodes j k
  let R : ℝ := ∑ j : Fin n,
    ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
      clippedDerivativeRowEntry d nodes j k
  have hpairs : 2 * E ≤ R + R := by
    dsimp only [E, R]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      (∑ j : Fin n,
          ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
            2 * clippedPairWeight d nodes j k) ≤
          ∑ j : Fin n,
            ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
              (clippedDerivativeRowEntry d nodes j k +
                clippedDerivativeRowEntry d nodes k j) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        exact two_mul_clippedPairWeight_le_rowEntries nodes
          (Finset.mem_erase.mp hk).1.symm
      _ = (∑ j : Fin n,
              ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
                clippedDerivativeRowEntry d nodes j k) +
            ∑ j : Fin n,
              ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
                clippedDerivativeRowEntry d nodes k j := by
        simp only [Finset.sum_add_distrib]
      _ = (∑ j : Fin n,
              ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
                clippedDerivativeRowEntry d nodes j k) +
            ∑ j : Fin n,
              ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
                clippedDerivativeRowEntry d nodes j k := by
        rw [sum_erase_swap]
  have hE : E ≤ R := by linarith
  change 2 * ((2 : ℝ)⁻¹ * E) ≤ R
  calc
    2 * ((2 : ℝ)⁻¹ * E) = E := by ring
    _ ≤ R := hE

/-- A pointwise clipped Bernstein estimate for every concrete signed row
polynomial bounds the clipped pair energy.  The dimension hypothesis makes
the polynomial degree `n - 1` a genuinely positive clipping degree.

Everything except `hBernstein` is finite interpolation algebra. -/
theorem two_mul_clippedPairEnergy_le_of_pointwiseClippedBernstein
    {n : ℕ} (nodes : OrderedNodes n) (hn : 2 ≤ n)
    (hBernstein : ∀ j : Fin n,
      PointwiseClippedBernsteinAt (n - 1)
        (signedDerivativeRowPolynomial nodes j) (nodes.point j)
        (lebesgueOn nodes.toNodeFamily (-1) 1)) :
    2 * clippedPairEnergy (n - 1) nodes ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        lebesgueOn nodes.toNodeFamily (-1) 1 := by
  classical
  have hd : 1 ≤ n - 1 := by omega
  have hrow (j : Fin n) :
      clippedArcsineScale (n - 1) (nodes.point j) *
          (∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
            |(lagrangeBasis nodes.toNodeFamily k).derivative.eval
              (nodes.point j)|) ≤
        ((n - 1 : ℕ) : ℝ) * lebesgueOn nodes.toNodeFamily (-1) 1 := by
    have h := hBernstein j hd
      (natDegree_signedDerivativeRowPolynomial_le nodes j)
      (nodes.mem_Icc j)
      (fun t ht ↦ abs_signedDerivativeRowPolynomial_eval_le_lebesgueOn
        nodes j ht)
    rw [signedDerivativeRowPolynomial_derivative_eval_self] at h
    rw [abs_of_nonneg (Finset.sum_nonneg fun k hk ↦ abs_nonneg _)] at h
    exact h
  calc
    2 * clippedPairEnergy (n - 1) nodes ≤
        ∑ j : Fin n,
          ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
            clippedDerivativeRowEntry (n - 1) nodes j k :=
      two_mul_clippedPairEnergy_le_derivativeRows nodes
    _ = ∑ j : Fin n,
        clippedArcsineScale (n - 1) (nodes.point j) *
          (∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
            |(lagrangeBasis nodes.toNodeFamily k).derivative.eval
              (nodes.point j)|) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      rfl
    _ ≤ ∑ _j : Fin n,
        ((n - 1 : ℕ) : ℝ) * lebesgueOn nodes.toNodeFamily (-1) 1 := by
      exact Finset.sum_le_sum fun j hj ↦ hrow j
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        lebesgueOn nodes.toNodeFamily (-1) 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/Clock.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Pair transport and defect bookkeeping for a classical clock argument

The sharp classical proof needs more than the weighted Bernstein estimate:
it must retain the slack in the actual nodal derivatives when the nodes are
badly distributed.  This file proves the pairwise identities that permit
that bookkeeping without introducing an unproved phase coordinate.
-/

end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyGeometry.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Finite spacing energy on an interval

This file isolates the elementary geometry behind a clipped pair-energy
argument.  For a fixed step r, every elementary adjacent gap occurs in at
most r of the spans x (i + r) - x i.  The exact boundary-sum identity below
records that overlap count.  Engel's form of Cauchy--Schwarz then gives the
sharp reciprocal-span lower bound

    (m - r)^2 / (r * h)

for m strictly ordered points in an interval of length at most h.

No asymptotic energy estimate is asserted here.
-/

namespace ClassicalBound

noncomputable section

/-- Left endpoint of an r-step pair among m indexed points. -/
def stepLeftIndex {m r : ℕ} (i : Fin (m - r)) : Fin m :=
  ⟨i.val, by omega⟩

/-- Right endpoint of an r-step pair among m indexed points. -/
def stepRightIndex {m r : ℕ} (i : Fin (m - r)) : Fin m :=
  ⟨i.val + r, by omega⟩

@[simp]
lemma stepLeftIndex_val {m r : ℕ} (i : Fin (m - r)) :
    (stepLeftIndex i).val = i.val :=
  rfl

@[simp]
lemma stepRightIndex_val {m r : ℕ} (i : Fin (m - r)) :
    (stepRightIndex i).val = i.val + r :=
  rfl

lemma stepLeftIndex_lt_stepRightIndex {m r : ℕ} (hr : 0 < r)
    (i : Fin (m - r)) :
    stepLeftIndex i < stepRightIndex i := by
  simp [Fin.lt_def, hr]

/-- The span between two points whose indices differ by r. -/
def stepSpan {m r : ℕ} (x : Fin m → ℝ) (i : Fin (m - r)) : ℝ :=
  x (stepRightIndex i) - x (stepLeftIndex i)

lemma stepSpan_pos {m r : ℕ} (x : Fin m → ℝ) (hx : StrictMono x)
    (hr : 0 < r) (i : Fin (m - r)) :
    0 < stepSpan x i := by
  exact sub_pos.mpr (hx (stepLeftIndex_lt_stepRightIndex hr i))

/-- Pure finite-sum form of the fixed-step overlap count. -/
private lemma sum_range_step_eq_boundary (f : ℕ → ℝ) {m r : ℕ}
    (hrm : r ≤ m) :
    (∑ i ∈ Finset.range (m - r), (f (i + r) - f i)) =
      ∑ j ∈ Finset.range r, (f (m - r + j) - f j) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hsub : m - r + r = m := Nat.sub_add_cancel hrm
  have hright :
      (∑ i ∈ Finset.range (m - r), f (i + r)) =
        ∑ j ∈ Finset.Ico r m, f j := by
    rw [← Nat.Ico_zero_eq_range]
    simpa [Nat.add_comm, hsub] using Finset.sum_Ico_add f 0 (m - r) r
  have htop :
      (∑ j ∈ Finset.range r, f (m - r + j)) =
        ∑ j ∈ Finset.Ico (m - r) m, f j := by
    rw [← Nat.Ico_zero_eq_range]
    have hsub' : r + (m - r) = m := by omega
    simpa [Nat.add_comm, hsub, hsub'] using Finset.sum_Ico_add f 0 r (m - r)
  rw [hright, htop, ← Nat.Ico_zero_eq_range]
  rw [Finset.sum_Ico_eq_sub _ hrm]
  rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le m r)]
  rw [Finset.sum_Ico_eq_sub _ (Nat.zero_le (m - r))]
  simp only [Finset.range_zero, Finset.sum_empty]
  ring

/-- Exact boundary form of the fixed-step overlap count.

The sum of all r-step spans is the sum of the last r point values minus
the sum of the first r point values.  This identity does not require the
points to be ordered.
-/
lemma sum_stepSpan_eq_boundary {m r : ℕ} (x : Fin m → ℝ)
    (hrm : r ≤ m) :
    (∑ i : Fin (m - r), stepSpan x i) =
      ∑ j : Fin r,
        (x ⟨m - r + j.val, by omega⟩ - x ⟨j.val, by omega⟩) := by
  by_cases hm : m = 0
  · subst m
    have : r = 0 := Nat.eq_zero_of_le_zero hrm
    subst r
    simp
  let f : ℕ → ℝ := fun j ↦ x ⟨min j (m - 1), by omega⟩
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  calc
    (∑ i ∈ Finset.range (m - r),
        if hi : i < m - r then stepSpan x ⟨i, hi⟩ else 0) =
        ∑ i ∈ Finset.range (m - r), (f (i + r) - f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < m - r := Finset.mem_range.mp hi
      rw [dite_eq_left hi']
      simp only [stepSpan, stepRightIndex, stepLeftIndex, f]
      congr 2
      · apply Fin.ext
        simp only
        exact (Nat.min_eq_left (by omega)).symm
      · apply Fin.ext
        simp only
        exact (Nat.min_eq_left (by omega)).symm
    _ = ∑ j ∈ Finset.range r, (f (m - r + j) - f j) :=
      sum_range_step_eq_boundary f hrm
    _ = ∑ j ∈ Finset.range r,
        if hj : j < r then
          (x ⟨m - r + j, by omega⟩ - x ⟨j, by omega⟩)
        else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < r := Finset.mem_range.mp hj
      rw [dite_eq_left hj']
      simp only [f]
      congr 2
      · apply Fin.ext
        simp only
        exact Nat.min_eq_left (by omega)
      · apply Fin.ext
        simp only
        exact Nat.min_eq_left (by omega)

/-- Fixed-step overlap bound.  If every point lies in [A,B], the total
length of all r-step spans is at most r * (B-A). -/
lemma sum_stepSpan_le_mul_intervalLength {m r : ℕ} (x : Fin m → ℝ)
    (hrm : r ≤ m) {A B : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B) :
    (∑ i : Fin (m - r), stepSpan x i) ≤ (r : ℝ) * (B - A) := by
  rw [sum_stepSpan_eq_boundary x hrm]
  calc
    (∑ j : Fin r,
        (x ⟨m - r + j.val, by omega⟩ - x ⟨j.val, by omega⟩)) ≤
        ∑ _j : Fin r, (B - A) := by
      apply Finset.sum_le_sum
      intro j _
      exact sub_le_sub (hxIcc _).2 (hxIcc _).1
    _ = (r : ℝ) * (B - A) := by
      simp
      ring

/-- The sharp finite fixed-step reciprocal-spacing inequality.

For m strictly ordered real points in an interval of length at most h,
and 0 < r < m, the reciprocal mass of the m-r spans of step r is at
least (m-r)^2 / (r*h).
-/
theorem sq_sub_div_mul_length_le_sum_stepSpan_inv {m r : ℕ}
    (x : Fin m → ℝ) (hx : StrictMono x) (hr : 0 < r) (hrm : r < m)
    {A B h : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B)
    (hh : 0 < h) (hinterval : B - A ≤ h) :
    (((m - r : ℕ) : ℝ) ^ 2) / ((r : ℝ) * h) ≤
      ∑ i : Fin (m - r), (stepSpan x i)⁻¹ := by
  have hspan : ∀ i : Fin (m - r), 0 < stepSpan x i := stepSpan_pos x hx hr
  have hsumpos : 0 < ∑ i : Fin (m - r), stepSpan x i := by
    exact Finset.sum_pos' (fun i _ ↦ (hspan i).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hspan _⟩
  have hsumle : (∑ i : Fin (m - r), stepSpan x i) ≤ (r : ℝ) * h := by
    calc
      (∑ i : Fin (m - r), stepSpan x i) ≤ (r : ℝ) * (B - A) :=
        sum_stepSpan_le_mul_intervalLength x hrm.le hxIcc
      _ ≤ (r : ℝ) * h := by
        exact mul_le_mul_of_nonneg_left hinterval (Nat.cast_nonneg r)
  have hrh : 0 < (r : ℝ) * h := mul_pos (Nat.cast_pos.mpr hr) hh
  have htitu := Finset.sq_sum_div_le_sum_sq_div
    (Finset.univ : Finset (Fin (m - r))) (fun _ ↦ (1 : ℝ))
      (g := fun i ↦ stepSpan x i) (fun i _ ↦ hspan i)
  have hcard : (∑ _i : Fin (m - r), (1 : ℝ)) = ((m - r : ℕ) : ℝ) := by
    simp
  have hone :
      (∑ i : Fin (m - r), (1 : ℝ) ^ 2 / stepSpan x i) =
        ∑ i : Fin (m - r), (stepSpan x i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i _
    simp [div_eq_mul_inv]
  rw [hcard, hone] at htitu
  calc
    (((m - r : ℕ) : ℝ) ^ 2) / ((r : ℝ) * h) ≤
        (((m - r : ℕ) : ℝ) ^ 2) /
          (∑ i : Fin (m - r), stepSpan x i) := by
      apply (div_le_div_iff₀ hrh hsumpos).2
      exact mul_le_mul_of_nonneg_left hsumle
        (sq_nonneg (((m - r : ℕ) : ℝ)))
    _ ≤ ∑ i : Fin (m - r), (stepSpan x i)⁻¹ := htitu

/-- The geometric-mean weight assigned to an r-step pair. -/
def stepGeometricWeight {m r : ℕ} (scale : Fin m → ℝ)
    (i : Fin (m - r)) : ℝ :=
  Real.sqrt (scale (stepLeftIndex i) * scale (stepRightIndex i))

/-- Fixed-step portion of the scale-weighted pair energy. -/
def stepPairEnergy {m r : ℕ} (x scale : Fin m → ℝ) : ℝ :=
  ∑ i : Fin (m - r), stepGeometricWeight scale i * (stepSpan x i)⁻¹

lemma le_stepGeometricWeight_of_le_scale {m r : ℕ} (scale : Fin m → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hscale : ∀ i, a ≤ scale i)
    (i : Fin (m - r)) :
    a ≤ stepGeometricWeight scale i := by
  have hleft : 0 ≤ scale (stepLeftIndex i) := ha.trans (hscale _)
  have hsq : a ^ 2 ≤ scale (stepLeftIndex i) * scale (stepRightIndex i) := by
    simpa [pow_two] using
      (mul_le_mul (hscale (stepLeftIndex i)) (hscale (stepRightIndex i))
        ha hleft)
  calc
    a = Real.sqrt (a ^ 2) := by simp [Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
    _ ≤ Real.sqrt (scale (stepLeftIndex i) * scale (stepRightIndex i)) :=
      Real.sqrt_le_sqrt hsq
    _ = stepGeometricWeight scale i := rfl

/-- Local fixed-step energy bound for a bin on which every clipped scale is
bounded below by a.

This is deliberately a finite single-step statement: summing it over a
chosen set of steps, or embedding those pairs into a global unordered-pair
energy, is separate bookkeeping.
-/
theorem mul_sq_sub_div_mul_length_le_stepPairEnergy {m r : ℕ}
    (x scale : Fin m → ℝ) (hx : StrictMono x) (hr : 0 < r) (hrm : r < m)
    {A B h a : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B)
    (hh : 0 < h) (hinterval : B - A ≤ h) (ha : 0 ≤ a)
    (hscale : ∀ i, a ≤ scale i) :
    a * ((((m - r : ℕ) : ℝ) ^ 2) / ((r : ℝ) * h)) ≤
      stepPairEnergy (r := r) x scale := by
  have hspacing := sq_sub_div_mul_length_le_sum_stepSpan_inv
    x hx hr hrm hxIcc hh hinterval
  calc
    a * ((((m - r : ℕ) : ℝ) ^ 2) / ((r : ℝ) * h)) ≤
        a * ∑ i : Fin (m - r), (stepSpan x i)⁻¹ :=
      mul_le_mul_of_nonneg_left hspacing ha
    _ = ∑ i : Fin (m - r), a * (stepSpan x i)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin (m - r),
        stepGeometricWeight scale i * (stepSpan x i)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (le_stepGeometricWeight_of_le_scale scale ha hscale i)
        (inv_nonneg.mpr (stepSpan_pos x hx hr i).le)
    _ = stepPairEnergy (r := r) x scale := rfl

/-- The complete weighted pair energy inside one ordered bin, decomposed
uniquely by positive index separation.  Thus every pair of distinct indices
with the smaller index first occurs once. -/
def localPairEnergy {m : ℕ} (x scale : Fin m → ℝ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 m, stepPairEnergy (r := r) x scale

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyEmbedding.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Embedding local pair energies into the global energy

The global clipped energy was deliberately defined as half of an ordered
off-diagonal sum, which is convenient for derivative-row estimates.  Local
spacing geometry instead enumerates every pair once by its positive index
separation.  This file proves that these are the same finite pair sum and
that any strictly increasing selection of nodes contributes at most the
global energy.
-/

namespace ClassicalBound

noncomputable section

/-- Every strictly ordered pair of indices, represented once. -/
def strictIndexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.offDiag).filter fun p ↦ p.1 < p.2

@[simp]
lemma mem_strictIndexPairs {n : ℕ} (p : Fin n × Fin n) :
    p ∈ strictIndexPairs n ↔ p.1 < p.2 := by
  rw [strictIndexPairs, Finset.mem_filter, Finset.mem_offDiag]
  simp only [Finset.mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨ne_of_lt h, h⟩

/-- The dependent finite set which flattens an outer index together with a
distinct inner index. -/
private def offDiagonalSigma (n : ℕ) : Finset (Σ _j : Fin n, Fin n) :=
  Finset.univ.sigma fun j ↦ (Finset.univ : Finset (Fin n)).erase j

/-- A nested erase sum is exactly a flat sum over all ordered distinct
pairs. -/
private lemma sum_erase_eq_sum_offDiag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ j : Fin n,
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f j k) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 := by
  classical
  have hflatten :
      (∑ q ∈ offDiagonalSigma n, f q.1 q.2) =
        ∑ j : Fin n,
          ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, f j k := by
    rw [offDiagonalSigma, Finset.sum_sigma]
  rw [← hflatten]
  apply Finset.sum_bij (fun q hq ↦ (q.1, q.2))
  · intro q hq
    rw [Finset.mem_offDiag]
    have hmem := Finset.mem_sigma.mp hq
    exact ⟨Finset.mem_univ _, Finset.mem_univ _,
      (Finset.mem_erase.mp hmem.2).1.symm⟩
  · intro q hq q' hq' heq
    cases q with
    | mk j k =>
      cases q' with
      | mk j' k' =>
        simp only at heq
        cases heq
        rfl
  · intro p hp
    refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    rw [offDiagonalSigma, Finset.mem_sigma]
    have hmem := Finset.mem_offDiag.mp hp
    exact ⟨Finset.mem_univ _,
      Finset.mem_erase.mpr ⟨hmem.2.2.symm, Finset.mem_univ _⟩⟩
  · intro q hq
    rfl

/-- For a symmetric summand, the ordered off-diagonal sum consists of two
copies of the strictly ordered sum. -/
private lemma sum_offDiag_eq_two_mul_sum_strict {n : ℕ}
    (f : Fin n → Fin n → ℝ) (hsymm : ∀ j k, f j k = f k j) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2) =
      2 * ∑ p ∈ strictIndexPairs n, f p.1 p.2 := by
  classical
  let off := (Finset.univ : Finset (Fin n)).offDiag
  let upper := off.filter fun p ↦ p.1 < p.2
  let lower := off.filter fun p ↦ ¬ p.1 < p.2
  have hlower :
      (∑ p ∈ lower, f p.1 p.2) = ∑ p ∈ upper, f p.1 p.2 := by
    apply Finset.sum_bij (fun p hp ↦ (p.2, p.1))
    · intro p hp
      simp only [lower, upper, off, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, lt_of_le_of_ne (not_lt.mp hp.2) hp.1.symm⟩
    · intro p hp q hq heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [lower, upper, off, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, not_lt.mpr hp.2.le⟩
    · intro p hp
      simpa only using hsymm p.1 p.2
  calc
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2) =
        (∑ p ∈ upper, f p.1 p.2) + ∑ p ∈ lower, f p.1 p.2 := by
      exact (Finset.sum_filter_add_sum_filter_not off
        (fun p : Fin n × Fin n ↦ p.1 < p.2) (fun p ↦ f p.1 p.2)).symm
    _ = (∑ p ∈ upper, f p.1 p.2) +
        ∑ p ∈ upper, f p.1 p.2 := by rw [hlower]
    _ = 2 * ∑ p ∈ strictIndexPairs n, f p.1 p.2 := by
      change _ = 2 * ∑ p ∈ upper, f p.1 p.2
      ring

lemma clippedPairWeight_comm {d n : ℕ} (nodes : OrderedNodes n)
    (j k : Fin n) :
    clippedPairWeight d nodes j k = clippedPairWeight d nodes k j := by
  rw [clippedPairWeight, clippedPairWeight]
  congr 1
  · rw [mul_comm]
  · rw [abs_sub_comm]

/-- The global clipped energy is one sum over strictly ordered index pairs;
the factor one-half in its row-oriented definition disappears exactly. -/
theorem clippedPairEnergy_eq_sum_strictIndexPairs {d n : ℕ}
    (nodes : OrderedNodes n) :
    clippedPairEnergy d nodes =
      ∑ p ∈ strictIndexPairs n,
        clippedPairWeight d nodes p.1 p.2 := by
  rw [clippedPairEnergy, sum_erase_eq_sum_offDiag]
  rw [sum_offDiag_eq_two_mul_sum_strict
    (fun j k ↦ clippedPairWeight d nodes j k)
    (clippedPairWeight_comm nodes)]
  ring

/-- The one-copy weight of a local strictly ordered pair. -/
def localPairWeight {m : ℕ} (x scale : Fin m → ℝ) (i j : Fin m) : ℝ :=
  Real.sqrt (scale i * scale j) * |x i - x j|⁻¹

/-- The dependent finite set used by `localPairEnergy`: a positive step and
the left endpoint of a pair having that step. -/
private def stepPairSigma (m : ℕ) : Finset (Σ r : ℕ, Fin (m - r)) :=
  (Finset.Ico 1 m).sigma fun _r ↦ Finset.univ

/-- Convert a positive-step occurrence into its strictly ordered pair. -/
private def stepSigmaToPair {m : ℕ} (q : Σ r : ℕ, Fin (m - r)) :
    Fin m × Fin m :=
  (stepLeftIndex q.2, stepRightIndex q.2)

/-- The separation enumeration used by `localPairEnergy` contains each
strictly ordered pair exactly once. -/
theorem localPairEnergy_eq_sum_strictIndexPairs {m : ℕ}
    (x scale : Fin m → ℝ) (hx : StrictMono x) :
    localPairEnergy x scale =
      ∑ p ∈ strictIndexPairs m, localPairWeight x scale p.1 p.2 := by
  classical
  have hflatten :
      (∑ q ∈ stepPairSigma m,
          stepGeometricWeight scale q.2 * (stepSpan x q.2)⁻¹) =
        localPairEnergy x scale := by
    rw [stepPairSigma, Finset.sum_sigma]
    rfl
  rw [← hflatten]
  apply Finset.sum_bij (fun q hq ↦ stepSigmaToPair q)
  · intro q hq
    rw [mem_strictIndexPairs]
    have hmem := Finset.mem_sigma.mp hq
    exact stepLeftIndex_lt_stepRightIndex (Finset.mem_Ico.mp hmem.1).1 q.2
  · intro q hq q' hq' heq
    cases q with
    | mk r i =>
      cases q' with
      | mk s k =>
        have hleft := congrArg (fun p : Fin m × Fin m ↦ p.1.val) heq
        have hright := congrArg (fun p : Fin m × Fin m ↦ p.2.val) heq
        simp only [stepSigmaToPair, stepLeftIndex_val,
          stepRightIndex_val] at hleft hright
        have hrs : r = s := by omega
        subst s
        rw [Sigma.mk.inj_iff]
        exact ⟨rfl, heq_of_eq (Fin.ext hleft)⟩
  · intro p hp
    have hp' : p.1 < p.2 := (mem_strictIndexPairs p).mp hp
    let r : ℕ := p.2.val - p.1.val
    have hr : 0 < r := by
      simp only [r]
      omega
    have hrm : r < m := by
      simp only [r]
      omega
    let i : Fin (m - r) := ⟨p.1.val, by
      simp only [r]
      omega⟩
    refine ⟨⟨r, i⟩, ?_, ?_⟩
    · rw [stepPairSigma, Finset.mem_sigma]
      exact ⟨Finset.mem_Ico.mpr ⟨hr, hrm⟩, Finset.mem_univ _⟩
    · apply Prod.ext <;> apply Fin.ext
      · rfl
      · simp only [stepSigmaToPair, stepRightIndex_val, i, r]
        omega
  · intro q hq
    have hmem := Finset.mem_sigma.mp hq
    have hr : 0 < q.1 := (Finset.mem_Ico.mp hmem.1).1
    have hlt : x (stepLeftIndex q.2) < x (stepRightIndex q.2) :=
      hx (stepLeftIndex_lt_stepRightIndex hr q.2)
    rw [localPairWeight, stepSigmaToPair, stepGeometricWeight, stepSpan]
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]

lemma clippedPairWeight_nonneg {d n : ℕ} (nodes : OrderedNodes n)
    (j k : Fin n) :
    0 ≤ clippedPairWeight d nodes j k := by
  exact mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (abs_nonneg _))

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ArcsineBins.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Angle-bin geometry for the clipped arcsine scale

The constant-sensitive part of a geometric bin construction is most
transparent in the angle coordinate x = cos theta.  On the half-angle,
the square-root scale is sin theta, and a bin whose endpoint scales differ
by at most a factor q satisfies

    (x_left - x_right) / scale_left ≤ q (theta_right - theta_left).

The angle widths telescope, giving q*pi/2 on one half and q*pi after
reflection.  This file proves that exact kernel and the scale-oscillation
property for any finite endpoint sequence satisfying the geometric ratio.

Constructing a particular geometric endpoint sequence and bounding its
cardinality by a logarithm are deliberately separate from these analytic
facts.
-/

namespace ClassicalBound

noncomputable section

/-- The clipped scale is even. -/
lemma clippedArcsineScale_neg (d : ℕ) (x : ℝ) :
    clippedArcsineScale d (-x) = clippedArcsineScale d x := by
  simp [clippedArcsineScale]

/-- In the angle coordinate the unclipped square-root scale is exactly
the sine. -/
lemma clippedArcsineScale_cos {d : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    clippedArcsineScale d (Real.cos θ) =
      max (Real.sin θ) (cubicChebyshevFloor d) := by
  rw [clippedArcsineScale, ← Real.sin_eq_sqrt_one_sub_cos_sq hθ0 hθpi]

/-- Sharp elementary angle estimate for one cosine interval. -/
lemma cos_sub_cos_le_sin_mul_sub {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ Real.pi / 2) (huv : u ≤ v) :
    Real.cos u - Real.cos v ≤ Real.sin v * (v - u) := by
  have hmid_le : Real.sin ((u + v) / 2) ≤ Real.sin v := by
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hv (by linarith)
  have hdelta0 : 0 ≤ (v - u) / 2 := by linarith
  have hsindelta0 : 0 ≤ Real.sin ((v - u) / 2) := by
    exact Real.sin_nonneg_of_nonneg_of_le_pi hdelta0
      (by linarith [Real.pi_pos])
  have hsinv0 : 0 ≤ Real.sin v := by
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (hu.trans huv) (hv.trans (by linarith [Real.pi_pos]))
  rw [Real.cos_sub_cos]
  have hrewrite :
      -2 * Real.sin ((u + v) / 2) * Real.sin ((u - v) / 2) =
        2 * Real.sin ((u + v) / 2) * Real.sin ((v - u) / 2) := by
    rw [show (u - v) / 2 = -((v - u) / 2) by ring, Real.sin_neg]
    ring
  rw [hrewrite]
  calc
    2 * Real.sin ((u + v) / 2) * Real.sin ((v - u) / 2) ≤
        2 * Real.sin v * Real.sin ((v - u) / 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmid_le (by norm_num)) hsindelta0
    _ ≤ 2 * Real.sin v * ((v - u) / 2) := by
      exact mul_le_mul_of_nonneg_left (Real.sin_le hdelta0)
        (mul_nonneg (by norm_num) hsinv0)
    _ = Real.sin v * (v - u) := by ring

/-- One clipped-scale angle bin has length-over-lower-scale bounded by q
times its angle width. -/
theorem cosBin_length_div_scale_le {d : ℕ} {q u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ Real.pi / 2) (huv : u ≤ v)
    (hratio : clippedArcsineScale d (Real.cos v) ≤
      q * clippedArcsineScale d (Real.cos u)) :
    (Real.cos u - Real.cos v) /
        clippedArcsineScale d (Real.cos u) ≤ q * (v - u) := by
  have hscale0 : 0 < clippedArcsineScale d (Real.cos u) :=
    clippedArcsineScale_pos d _
  have hsin_le_scale :
      Real.sin v ≤ clippedArcsineScale d (Real.cos v) := by
    rw [clippedArcsineScale_cos (hu.trans huv)
      (hv.trans (by linarith [Real.pi_pos]))]
    exact le_max_left _ _
  apply (div_le_iff₀ hscale0).2
  calc
    Real.cos u - Real.cos v ≤ Real.sin v * (v - u) :=
      cos_sub_cos_le_sin_mul_sub hu hv huv
    _ ≤ (q * clippedArcsineScale d (Real.cos u)) * (v - u) := by
      exact mul_le_mul_of_nonneg_right
        (hsin_le_scale.trans hratio) (sub_nonneg.mpr huv)
    _ = q * (v - u) * clippedArcsineScale d (Real.cos u) := by ring

/-- Left endpoint index of one bin in a sequence of K+1 angle endpoints. -/
def angleBinLeft {K : ℕ} (i : Fin K) : Fin (K + 1) :=
  ⟨i.val, by omega⟩

/-- Right endpoint index of one bin in a sequence of K+1 angle endpoints. -/
def angleBinRight {K : ℕ} (i : Fin K) : Fin (K + 1) :=
  ⟨i.val + 1, by omega⟩

@[simp]
lemma angleBinLeft_val {K : ℕ} (i : Fin K) :
    (angleBinLeft i).val = i.val :=
  rfl

@[simp]
lemma angleBinRight_val {K : ℕ} (i : Fin K) :
    (angleBinRight i).val = i.val + 1 :=
  rfl

lemma angleBinLeft_lt_right {K : ℕ} (i : Fin K) :
    angleBinLeft i < angleBinRight i := by
  simp [Fin.lt_def]

/-- Angle width of one bin. -/
def angleBinWidth {K : ℕ} (angle : Fin (K + 1) → ℝ)
    (i : Fin K) : ℝ :=
  angle (angleBinRight i) - angle (angleBinLeft i)

/-- Length of the corresponding interval in the nonnegative x-half. -/
def cosineBinLength {K : ℕ} (angle : Fin (K + 1) → ℝ)
    (i : Fin K) : ℝ :=
  Real.cos (angle (angleBinLeft i)) -
    Real.cos (angle (angleBinRight i))

/-- Lower clipped scale of the corresponding cosine bin. -/
def cosineBinLowerScale (d : ℕ) {K : ℕ}
    (angle : Fin (K + 1) → ℝ) (i : Fin K) : ℝ :=
  clippedArcsineScale d (Real.cos (angle (angleBinLeft i)))

/-- A finite angle partition of the nonnegative half interval, together
with the endpoint scale-ratio condition required by geometric bins. -/
structure HalfArcsinePartition (d K : ℕ) (q : ℝ) where
  positive_bins : 0 < K
  angle : Fin (K + 1) → ℝ
  monotone_angle : Monotone angle
  angle_zero : angle ⟨0, by omega⟩ = 0
  angle_last : angle ⟨K, by omega⟩ = Real.pi / 2
  scale_ratio : ∀ i : Fin K,
    clippedArcsineScale d (Real.cos (angle (angleBinRight i))) ≤
      q * clippedArcsineScale d (Real.cos (angle (angleBinLeft i)))

namespace HalfArcsinePartition

lemma angle_nonneg {d K : ℕ} {q : ℝ}
    (P : HalfArcsinePartition d K q) (i : Fin (K + 1)) :
    0 ≤ P.angle i := by
  rw [← P.angle_zero]
  exact P.monotone_angle (by simp)

lemma angle_le_pi_div_two {d K : ℕ} {q : ℝ}
    (P : HalfArcsinePartition d K q) (i : Fin (K + 1)) :
    P.angle i ≤ Real.pi / 2 := by
  rw [← P.angle_last]
  apply P.monotone_angle
  simp only [Fin.le_def]
  omega

lemma angle_left_le_right {d K : ℕ} {q : ℝ}
    (P : HalfArcsinePartition d K q) (i : Fin K) :
    P.angle (angleBinLeft i) ≤ P.angle (angleBinRight i) :=
  P.monotone_angle (angleBinLeft_lt_right i).le

/-- The angle widths telescope exactly across the half partition. -/
lemma sum_angleBinWidth
    {d K : ℕ} {q : ℝ} (P : HalfArcsinePartition d K q) :
    (∑ i : Fin K, angleBinWidth P.angle i) = Real.pi / 2 := by
  let f : ℕ → ℝ := fun i ↦
    P.angle ⟨min i K, by omega⟩
  rw [Finset.sum_fin_eq_sum_range]
  have htel := Finset.sum_range_sub f K
  have hfK : f K = Real.pi / 2 := by
    simpa [f] using P.angle_last
  have hf0 : f 0 = 0 := by
    simpa [f] using P.angle_zero
  rw [hfK, hf0] at htel
  simp only [sub_zero] at htel
  rw [← htel]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < K := Finset.mem_range.mp hi
  rw [dite_eq_left hi']
  simp only [angleBinWidth, angleBinRight, angleBinLeft, f]
  congr 2
  · apply Fin.ext
    exact (Nat.min_eq_left (by omega)).symm
  · apply Fin.ext
    exact (Nat.min_eq_left (by omega)).symm

/-- Exact q*pi/2 length-over-scale budget on the nonnegative half. -/
theorem sum_cosineBinLength_div_lowerScale_le
    {d K : ℕ} {q : ℝ} (P : HalfArcsinePartition d K q) :
    (∑ i : Fin K,
      cosineBinLength P.angle i / cosineBinLowerScale d P.angle i) ≤
        q * (Real.pi / 2) := by
  calc
    (∑ i : Fin K,
        cosineBinLength P.angle i / cosineBinLowerScale d P.angle i) ≤
        ∑ i : Fin K, q * angleBinWidth P.angle i := by
      apply Finset.sum_le_sum
      intro i _
      exact cosBin_length_div_scale_le
        (P.angle_nonneg (angleBinLeft i))
        (P.angle_le_pi_div_two (angleBinRight i))
        (P.angle_left_le_right i)
        (P.scale_ratio i)
    _ = q * (Real.pi / 2) := by
      rw [← Finset.mul_sum, P.sum_angleBinWidth]

/-- After reflection, the two half-partitions have total budget at most
q*pi. -/
theorem two_mul_sum_cosineBinLength_div_lowerScale_le
    {d K : ℕ} {q : ℝ} (P : HalfArcsinePartition d K q) :
    2 * (∑ i : Fin K,
      cosineBinLength P.angle i / cosineBinLowerScale d P.angle i) ≤
        q * Real.pi := by
  calc
    2 * (∑ i : Fin K,
        cosineBinLength P.angle i / cosineBinLowerScale d P.angle i) ≤
        2 * (q * (Real.pi / 2)) := by
      exact mul_le_mul_of_nonneg_left
        P.sum_cosineBinLength_div_lowerScale_le (by norm_num)
    _ = q * Real.pi := by ring

end HalfArcsinePartition

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ArcsinePartition.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Explicit geometric arcsine partitions

For q > 1, let c be the positive cubic Chebyshev floor and set

    level i = min (q^i c) 1.

The half-angle endpoints are zero followed by the arcsines of levels
zero through K.  Thus the construction has K+1 bins.  If q^K c ≥ 1,
the final endpoint is pi/2.  This file proves the construction satisfies
the exact HalfArcsinePartition interface.

The endpoint zero is kept separate because c is positive: starting the
geometric levels themselves at index zero would incorrectly begin at
arcsin c rather than at the endpoint x = 1.
-/

namespace ClassicalBound

noncomputable section

/-- The clipped geometric scale level before applying arcsine. -/
def geometricScaleLevel (d : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  min (q ^ i * cubicChebyshevFloor d) 1

lemma geometricScaleLevel_nonneg {d i : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ geometricScaleLevel d q i := by
  rw [geometricScaleLevel]
  exact le_min
    (mul_nonneg (pow_nonneg hq _) (cubicChebyshevFloor_nonneg d))
    zero_le_one

lemma geometricScaleLevel_le_one (d : ℕ) (q : ℝ) (i : ℕ) :
    geometricScaleLevel d q i ≤ 1 :=
  min_le_right _ _

lemma geometricScaleLevel_mono {d : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    Monotone (geometricScaleLevel d q) := by
  intro i j hij
  rw [geometricScaleLevel, geometricScaleLevel]
  apply min_le_min
  · exact mul_le_mul_of_nonneg_right
      (pow_right_mono₀ hq hij) (cubicChebyshevFloor_nonneg d)
  · exact le_rfl

lemma geometricScaleLevel_succ_le_mul {d i : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    geometricScaleLevel d q (i + 1) ≤ q * geometricScaleLevel d q i := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  by_cases hi : q ^ i * cubicChebyshevFloor d ≤ 1
  · rw [geometricScaleLevel, geometricScaleLevel, min_eq_left hi]
    calc
      min (q ^ (i + 1) * cubicChebyshevFloor d) 1 ≤
          q ^ (i + 1) * cubicChebyshevFloor d := min_le_left _ _
      _ = q * (q ^ i * cubicChebyshevFloor d) := by
        rw [pow_succ]
        ring
  · have hi' : 1 ≤ q ^ i * cubicChebyshevFloor d := le_of_not_ge hi
    simp only [geometricScaleLevel]
    rw [min_eq_right hi']
    exact (geometricScaleLevel_le_one d q (i + 1)).trans (by simpa using hq)

lemma geometricScaleLevel_terminal {d K : ℕ} {q : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    geometricScaleLevel d q K = 1 := by
  exact min_eq_right hterminal

/-- The natural-index endpoint sequence: zero first, then arcsines of the
geometric scale levels. -/
def geometricHalfAngle (d : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0
  else Real.arcsin (geometricScaleLevel d q (j - 1))

@[simp]
lemma geometricHalfAngle_zero (d : ℕ) (q : ℝ) :
    geometricHalfAngle d q 0 = 0 := by
  simp [geometricHalfAngle]

lemma geometricHalfAngle_succ (d : ℕ) (q : ℝ) (i : ℕ) :
    geometricHalfAngle d q (i + 1) =
      Real.arcsin (geometricScaleLevel d q i) := by
  simp [geometricHalfAngle]

lemma geometricHalfAngle_nonneg {d j : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ geometricHalfAngle d q j := by
  by_cases hj : j = 0
  · simp [hj]
  · rw [geometricHalfAngle, ite_eq_right hj]
    exact Real.arcsin_nonneg.mpr (geometricScaleLevel_nonneg hq)

lemma geometricHalfAngle_mono {d : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    Monotone (geometricHalfAngle d q) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    exact geometricHalfAngle_nonneg (zero_le_one.trans hq)
  · have hj : j ≠ 0 := by omega
    rw [geometricHalfAngle, ite_eq_right hi, geometricHalfAngle, ite_eq_right hj]
    exact Real.arcsin_le_arcsin
      (geometricScaleLevel_mono hq (Nat.sub_le_sub_right hij 1))

lemma geometricHalfAngle_terminal {d K : ℕ} {q : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    geometricHalfAngle d q (K + 1) = Real.pi / 2 := by
  rw [geometricHalfAngle_succ, geometricScaleLevel_terminal hterminal,
    Real.arcsin_one]

lemma geometricHalfAngle_le_pi_div_two (d : ℕ) (q : ℝ) (j : ℕ) :
    geometricHalfAngle d q j ≤ Real.pi / 2 := by
  by_cases hj : j = 0
  · simp [hj]
    positivity
  · rw [geometricHalfAngle, ite_eq_right hj]
    exact Real.arcsin_le_pi_div_two _

/-- At a geometric angle endpoint, the clipped scale is the maximum of
that level and the floor. -/
lemma clippedArcsineScale_cos_geometricHalfAngle_succ
    (d i : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    clippedArcsineScale d
        (Real.cos (geometricHalfAngle d q (i + 1))) =
      max (geometricScaleLevel d q i) (cubicChebyshevFloor d) := by
  rw [geometricHalfAngle_succ,
    clippedArcsineScale_cos
      (Real.arcsin_nonneg.mpr (geometricScaleLevel_nonneg hq))
      (Real.arcsin_le_pi_div_two _ |>.trans
        (by linarith [Real.pi_pos]))]
  rw [Real.sin_arcsin
    (by linarith [geometricScaleLevel_nonneg (d := d) (i := i) hq])
    (geometricScaleLevel_le_one d q i)]

lemma clippedArcsineScale_cos_geometricHalfAngle_zero (d : ℕ) (q : ℝ) :
    clippedArcsineScale d
        (Real.cos (geometricHalfAngle d q 0)) =
      cubicChebyshevFloor d := by
  simp [geometricHalfAngle, clippedArcsineScale,
    cubicChebyshevFloor_nonneg]

lemma max_geometricScaleLevel_floor_succ_le_mul
    {d i : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    max (geometricScaleLevel d q (i + 1)) (cubicChebyshevFloor d) ≤
      q * max (geometricScaleLevel d q i) (cubicChebyshevFloor d) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  apply max_le
  · exact (geometricScaleLevel_succ_le_mul hq).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq0)
  · calc
      cubicChebyshevFloor d ≤ q * cubicChebyshevFloor d := by
        nlinarith [cubicChebyshevFloor_nonneg d]
      _ ≤ q * max (geometricScaleLevel d q i)
          (cubicChebyshevFloor d) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hq0

/-- The explicit K+1-bin half partition generated by geometric scale
levels through exponent K. -/
def geometricHalfArcsinePartition (d K : ℕ) (q : ℝ)
    (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    HalfArcsinePartition d (K + 1) q where
  positive_bins := Nat.succ_pos K
  angle j := geometricHalfAngle d q j.val
  monotone_angle := by
    intro i j hij
    exact geometricHalfAngle_mono (d := d) hq.le hij
  angle_zero := geometricHalfAngle_zero d q
  angle_last := geometricHalfAngle_terminal hterminal
  scale_ratio := by
    intro i
    by_cases hi : i.val = 0
    · have hiright : (angleBinRight i).val = 1 := by
        simp [angleBinRight, hi]
      have hileft : (angleBinLeft i).val = 0 := by
        simp [angleBinLeft, hi]
      rw [show geometricHalfAngle d q (angleBinRight i).val =
          geometricHalfAngle d q 1 by rw [hiright],
        show geometricHalfAngle d q (angleBinLeft i).val =
          geometricHalfAngle d q 0 by rw [hileft],
        clippedArcsineScale_cos_geometricHalfAngle_succ d 0
          (zero_le_one.trans hq.le),
        clippedArcsineScale_cos_geometricHalfAngle_zero]
      have hlevel0 :
          geometricScaleLevel d q 0 ≤ cubicChebyshevFloor d := by
        rw [geometricScaleLevel, pow_zero, one_mul]
        exact min_le_left _ _
      rw [max_eq_right hlevel0]
      exact (le_mul_of_one_le_left
        (cubicChebyshevFloor_nonneg d) hq.le)
    · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := by
        exact ⟨i.val - 1, by omega⟩
      have hiright : (angleBinRight i).val = j + 2 := by
        simp [angleBinRight, hj]
      have hileft : (angleBinLeft i).val = j + 1 := by
        simp [angleBinLeft, hj]
      rw [show geometricHalfAngle d q (angleBinRight i).val =
          geometricHalfAngle d q (j + 2) by rw [hiright],
        show geometricHalfAngle d q (angleBinLeft i).val =
          geometricHalfAngle d q (j + 1) by rw [hileft],
        show j + 2 = (j + 1) + 1 by omega,
        clippedArcsineScale_cos_geometricHalfAngle_succ d (j + 1)
          (zero_le_one.trans hq.le),
        clippedArcsineScale_cos_geometricHalfAngle_succ d j
          (zero_le_one.trans hq.le)]
      exact max_geometricScaleLevel_floor_succ_le_mul hq.le

/-- The explicit construction inherits the exact full reflected
length-over-scale budget. -/
theorem geometricPartition_full_budget_le
    {d K : ℕ} {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    2 * (∑ i : Fin (K + 1),
      cosineBinLength (geometricHalfArcsinePartition d K q hq hterminal).angle i /
        cosineBinLowerScale d
          (geometricHalfArcsinePartition d K q hq hterminal).angle i) ≤
      q * Real.pi :=
  (geometricHalfArcsinePartition d K q hq hterminal).two_mul_sum_cosineBinLength_div_lowerScale_le

/-- The actual clipped-scale threshold attached to geometric level i. -/
def geometricScaleThreshold (d : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  max (geometricScaleLevel d q i) (cubicChebyshevFloor d)

lemma geometricScaleThreshold_terminal {d K : ℕ} {q : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    geometricScaleThreshold d q K =
      max 1 (cubicChebyshevFloor d) := by
  rw [geometricScaleThreshold,
    geometricScaleLevel_terminal hterminal]

/-- Every clipped scale is below the terminal threshold once the geometric
levels have reached one. -/
lemma clippedArcsineScale_le_terminalThreshold {d K : ℕ} {q x : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    clippedArcsineScale d x ≤ geometricScaleThreshold d q K := by
  rw [geometricScaleThreshold_terminal hterminal, clippedArcsineScale]
  apply max_le_max
  · rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg x]
  · exact le_rfl

/-- Some geometric threshold with index at most K contains every real
point. -/
lemma exists_scaleThreshold_index {d K : ℕ} {q x : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    ∃ i : ℕ, i ≤ K ∧
      clippedArcsineScale d x ≤ geometricScaleThreshold d q i :=
  ⟨K, le_rfl, clippedArcsineScale_le_terminalThreshold hterminal⟩

/-- Least geometric scale shell containing x.  The terminal hypothesis
makes this a total function into the K+1 half-shell indices. -/
noncomputable def geometricScaleBinIndex (d K : ℕ) (q x : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) : Fin (K + 1) :=
  ⟨Nat.find (exists_scaleThreshold_index (d := d) (K := K)
      (q := q) (x := x) hterminal),
    by
      have hspec := Nat.find_spec
        (exists_scaleThreshold_index (d := d) (K := K)
          (q := q) (x := x) hterminal)
      omega⟩

lemma clippedArcsineScale_le_assignedThreshold
    (d K : ℕ) (q x : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    clippedArcsineScale d x ≤
      geometricScaleThreshold d q
        (geometricScaleBinIndex d K q x hterminal).val := by
  exact (Nat.find_spec
    (exists_scaleThreshold_index (d := d) (K := K)
      (q := q) (x := x) hterminal)).2

lemma geometricScaleThreshold_succ_le_mul {d i : ℕ} {q : ℝ}
    (hq : 1 ≤ q) :
    geometricScaleThreshold d q (i + 1) ≤
      q * geometricScaleThreshold d q i := by
  simpa only [geometricScaleThreshold] using
    (max_geometricScaleLevel_floor_succ_le_mul (d := d) (i := i) hq)

/-- Lower scale attached to a shell.  The first shell starts at the cubic
floor; later shells start at the preceding threshold. -/
def geometricBinLowerScale (d : ℕ) (q : ℝ) {K : ℕ}
    (i : Fin (K + 1)) : ℝ :=
  if i.val = 0 then cubicChebyshevFloor d
  else geometricScaleThreshold d q (i.val - 1)

lemma geometricBinLowerScale_pos (d : ℕ) {q : ℝ} {K : ℕ}
    (i : Fin (K + 1)) :
    0 < geometricBinLowerScale d q i := by
  rw [geometricBinLowerScale]
  split_ifs
  · exact cubicChebyshevFloor_pos d
  · exact (cubicChebyshevFloor_pos d).trans_le (le_max_right _ _)

/-- The shell lower scales used by the canonical assignment are exactly
the lower scales of the explicit cosine bins. -/
lemma geometricBinLowerScale_eq_cosineBinLowerScale
    (d K : ℕ) {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (i : Fin (K + 1)) :
    geometricBinLowerScale d q i =
      cosineBinLowerScale d
        (geometricHalfArcsinePartition d K q hq hterminal).angle i := by
  change geometricBinLowerScale d q i =
    clippedArcsineScale d
      (Real.cos (geometricHalfAngle d q (angleBinLeft i).val))
  by_cases hi : i.val = 0
  · have hleft : (angleBinLeft i).val = 0 := by
      simp [angleBinLeft, hi]
    rw [geometricBinLowerScale, ite_eq_left hi,
      show geometricHalfAngle d q (angleBinLeft i).val =
        geometricHalfAngle d q 0 by rw [hleft],
      clippedArcsineScale_cos_geometricHalfAngle_zero]
  · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    have hleft : (angleBinLeft i).val = j + 1 := by
      simp [angleBinLeft, hj]
    rw [geometricBinLowerScale, ite_eq_right hi,
      show geometricHalfAngle d q (angleBinLeft i).val =
        geometricHalfAngle d q (j + 1) by rw [hleft],
      clippedArcsineScale_cos_geometricHalfAngle_succ d j
        (zero_le_one.trans hq.le),
      geometricScaleThreshold, hj, Nat.add_sub_cancel]

/-- Minimality of the assigned threshold gives a strict lower bound by the
preceding threshold away from the first shell. -/
lemma previousThreshold_lt_clippedArcsineScale_of_assigned_ne_zero
    (d K : ℕ) (q x : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (hi : (geometricScaleBinIndex d K q x hterminal).val ≠ 0) :
    geometricScaleThreshold d q
        ((geometricScaleBinIndex d K q x hterminal).val - 1) <
      clippedArcsineScale d x := by
  let hex := exists_scaleThreshold_index (d := d) (K := K)
    (q := q) (x := x) hterminal
  let j := Nat.find hex
  have hjeq :
      (geometricScaleBinIndex d K q x hterminal).val = j := rfl
  have hjpos : 0 < j := by
    rw [hjeq] at hi
    omega
  by_contra h
  have hle :
      clippedArcsineScale d x ≤ geometricScaleThreshold d q (j - 1) :=
    not_lt.mp h
  have hspec := Nat.find_spec hex
  have hcand :
      (j - 1) ≤ K ∧
        clippedArcsineScale d x ≤ geometricScaleThreshold d q (j - 1) :=
    ⟨by omega, hle⟩
  have hmin : j ≤ j - 1 := Nat.find_min' hex hcand
  omega

/-- Every assigned point lies above its shell lower scale. -/
lemma geometricBinLowerScale_le_assignedScale
    (d K : ℕ) (q x : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    geometricBinLowerScale d q
        (geometricScaleBinIndex d K q x hterminal) ≤
      clippedArcsineScale d x := by
  rw [geometricBinLowerScale]
  split_ifs with hi
  · exact le_max_right _ _
  · exact (previousThreshold_lt_clippedArcsineScale_of_assigned_ne_zero
      d K q x hterminal hi).le

/-- The upper threshold of a shell is at most q times its lower scale. -/
lemma assignedThreshold_le_mul_geometricBinLowerScale
    (d K : ℕ) {q : ℝ} (hq : 1 ≤ q) (i : Fin (K + 1)) :
    geometricScaleThreshold d q i.val ≤ q * geometricBinLowerScale d q i := by
  rw [geometricBinLowerScale]
  split_ifs with hi
  · have hlevel0 :
        geometricScaleLevel d q 0 ≤ cubicChebyshevFloor d := by
      rw [geometricScaleLevel, pow_zero, one_mul]
      exact min_le_left _ _
    rw [show i.val = 0 from hi, geometricScaleThreshold,
      max_eq_right hlevel0]
    exact le_mul_of_one_le_left (cubicChebyshevFloor_nonneg d) hq
  · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    exact geometricScaleThreshold_succ_le_mul hq

/-- Assigned scales oscillate by at most q inside every canonical shell. -/
theorem assignedScale_le_mul_geometricBinLowerScale
    (d K : ℕ) {q x : ℝ} (hq : 1 ≤ q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    clippedArcsineScale d x ≤ q * geometricBinLowerScale d q
      (geometricScaleBinIndex d K q x hterminal) := by
  exact (clippedArcsineScale_le_assignedThreshold
    d K q x hterminal).trans
      (assignedThreshold_le_mul_geometricBinLowerScale d K hq _)

/-- Side and least scale shell form a canonical full-interval bin label.
False is the negative half and true is the nonnegative half; hence zero is
assigned only once. -/
noncomputable def arcsineBinAssignment (d K : ℕ) (q x : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d) :
    Bool × Fin (K + 1) :=
  (decide (0 ≤ x), geometricScaleBinIndex d K q x hterminal)

/-- The set-theoretic bin determined by a canonical label.  These are the
half-open geometric scale shells, split by sign. -/
def arcsineAssignedBin (d K : ℕ) (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (b : Bool × Fin (K + 1)) : Set ℝ :=
  {x | arcsineBinAssignment d K q x hterminal = b}

/-- Membership in a canonical bin gives the exact lower-scale and
factor-q upper-scale bounds used by the local energy estimate. -/
theorem mem_arcsineAssignedBin_scale_bounds
    (d K : ℕ) {q x : ℝ} (hq : 1 ≤ q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (b : Bool × Fin (K + 1))
    (hx : x ∈ arcsineAssignedBin d K q hterminal b) :
    geometricBinLowerScale d q b.2 ≤ clippedArcsineScale d x ∧
      clippedArcsineScale d x ≤ q * geometricBinLowerScale d q b.2 := by
  have hindex :
      geometricScaleBinIndex d K q x hterminal = b.2 :=
    congrArg Prod.snd hx
  constructor
  · rw [← hindex]
    exact geometricBinLowerScale_le_assignedScale d K q x hterminal
  · rw [← hindex]
    exact assignedScale_le_mul_geometricBinLowerScale d K hq hterminal

/-- Fiber of a finite assignment. -/
def assignmentFiber {n : ℕ} {β : Type*} [DecidableEq β]
    (assign : Fin n → β) (b : β) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ assign i = b

/-- Cardinality of one assignment fiber. -/
def assignmentCount {n : ℕ} {β : Type*} [DecidableEq β]
    (assign : Fin n → β) (b : β) : ℕ :=
  (assignmentFiber assign b).card

/-- Assignment-fiber counts sum to the total number of indices. -/
theorem sum_assignmentCount {n : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β] (assign : Fin n → β) :
    ∑ b : β, assignmentCount assign b = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset β)) (f := assign)
    (fun _ _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin,
    assignmentCount, assignmentFiber] using h.symm

/-- Increasing enumeration of the indices in one assignment fiber. -/
noncomputable def assignmentEmbedding {n : ℕ} {β : Type*}
    [DecidableEq β] (assign : Fin n → β) (b : β) :
    Fin (assignmentCount assign b) ↪o Fin n :=
  (assignmentFiber assign b).orderEmbOfFin rfl

lemma assignmentEmbedding_mem_fiber {n : ℕ} {β : Type*}
    [DecidableEq β] (assign : Fin n → β) (b : β)
    (i : Fin (assignmentCount assign b)) :
    assign (assignmentEmbedding assign b i) = b := by
  have hmem := Finset.orderEmbOfFin_mem
    (assignmentFiber assign b) rfl i
  exact (Finset.mem_filter.mp hmem).2

lemma assignmentEmbedding_strictMono {n : ℕ} {β : Type*}
    [DecidableEq β] (assign : Fin n → β) (b : β) :
    StrictMono (assignmentEmbedding assign b) :=
  (assignmentEmbedding assign b).strictMono

/-- Canonical bin count for an ordered node family. -/
noncomputable def arcsineNodeBinCount {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1)) : ℕ :=
  assignmentCount
    (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal) b

theorem sum_arcsineNodeBinCount {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) :
    ∑ b : Bool × Fin (K + 1),
      arcsineNodeBinCount q hterminal nodes b = n :=
  sum_assignmentCount
    (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal)

/-- Strict increasing global-index embedding for one canonical node bin. -/
noncomputable def arcsineNodeBinEmbedding {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1)) :
    Fin (arcsineNodeBinCount q hterminal nodes b) ↪o Fin n :=
  assignmentEmbedding
    (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal) b

lemma arcsineNodeBinEmbedding_strictMono {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1)) :
    StrictMono (arcsineNodeBinEmbedding q hterminal nodes b) :=
  (arcsineNodeBinEmbedding q hterminal nodes b).strictMono

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyBins.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Truncated energy inside a dense bin

This file extracts the exact finite harmonic gain from the fixed-step
geometry.  For a truncation level R < m, every retained step satisfies

    m - r ≥ m - R,

so the fixed-step kernels sum to at least (m-R)^2 H_R.  The final section
specializes this statement to R = m / L, retaining all floor loss.

No geometric partition or asymptotic estimate is asserted here.
-/

namespace ClassicalBound

noncomputable section

/-- Expand the existing real-valued harmonic number as a one-based real
finite sum. -/
lemma realHarmonic_eq_sum_Icc (R : ℕ) :
    realHarmonic R = ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ := by
  rw [realHarmonic, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma realHarmonic_nonneg (R : ℕ) :
    0 ≤ realHarmonic R := by
  rw [realHarmonic_eq_sum_Icc]
  exact Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr (Nat.cast_nonneg r)

/-- The unscaled spacing kernel retained through index step R. -/
def truncatedSpacingKernel (m R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R,
    (((m - r : ℕ) : ℝ) ^ 2) / (r : ℝ)

/-- The spacing kernel with the bin-length denominator kept explicit. -/
def truncatedLengthKernel (m R : ℕ) (h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R,
    (((m - r : ℕ) : ℝ) ^ 2) / ((r : ℝ) * h)

/-- The portion of the local pair energy whose index separation is at most
R. -/
def truncatedLocalPairEnergy {m : ℕ} (R : ℕ)
    (x scale : Fin m → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, stepPairEnergy (r := r) x scale

/-- Exact finite harmonic lower bound for the truncated spacing kernel. -/
theorem sq_sub_mul_realHarmonic_le_truncatedSpacingKernel
    (m R : ℕ) :
    (((m - R : ℕ) : ℝ) ^ 2) * realHarmonic R ≤
      truncatedSpacingKernel m R := by
  rw [realHarmonic_eq_sum_Icc, truncatedSpacingKernel, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hrmem
  have hrR : r ≤ R := (Finset.mem_Icc.mp hrmem).2
  have hsub : m - R ≤ m - r := Nat.sub_le_sub_left hrR m
  have hcast :
      (((m - R : ℕ) : ℝ) : ℝ) ≤ ((m - r : ℕ) : ℝ) := by
    exact_mod_cast hsub
  have hsquares :
      (((m - R : ℕ) : ℝ) ^ 2) ≤ (((m - r : ℕ) : ℝ) ^ 2) := by
    have hleft : (0 : ℝ) ≤ ((m - R : ℕ) : ℝ) := Nat.cast_nonneg _
    have hright : (0 : ℝ) ≤ ((m - r : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  simpa [div_eq_mul_inv] using
    (mul_le_mul_of_nonneg_right hsquares
      (inv_nonneg.mpr (Nat.cast_nonneg r)))

lemma truncatedLengthKernel_eq_div {m R : ℕ} {h : ℝ} (hh : h ≠ 0) :
    truncatedLengthKernel m R h = truncatedSpacingKernel m R / h := by
  rw [truncatedLengthKernel, truncatedSpacingKernel, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hrmem
  have hr : 0 < r := (Finset.mem_Icc.mp hrmem).1
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  field_simp

/-- Harmonic lower bound after inserting the positive bin length. -/
theorem sq_sub_mul_realHarmonic_div_le_truncatedLengthKernel
    (m R : ℕ) {h : ℝ} (hh : 0 < h) :
    ((((m - R : ℕ) : ℝ) ^ 2) * realHarmonic R) / h ≤
      truncatedLengthKernel m R h := by
  rw [truncatedLengthKernel_eq_div hh.ne']
  exact div_le_div_of_nonneg_right
    (sq_sub_mul_realHarmonic_le_truncatedSpacingKernel m R) hh.le

/-- Each fixed-step weighted energy is nonnegative when the points are
strictly ordered and the step is positive. -/
lemma stepPairEnergy_nonneg {m r : ℕ} (x scale : Fin m → ℝ)
    (hx : StrictMono x) (hr : 0 < r) :
    0 ≤ stepPairEnergy (r := r) x scale := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Real.sqrt_nonneg _)
    (inv_nonneg.mpr (stepSpan_pos x hx hr i).le)

/-- The truncated energy is literally a sub-sum of the complete local
energy. -/
lemma truncatedLocalPairEnergy_le_localPairEnergy {m R : ℕ}
    (x scale : Fin m → ℝ) (hx : StrictMono x) (hRm : R < m) :
    truncatedLocalPairEnergy R x scale ≤ localPairEnergy x scale := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hrmem
    have hr := Finset.mem_Icc.mp hrmem
    exact Finset.mem_Ico.mpr ⟨hr.1, hr.2.trans_lt hRm⟩
  · intro r hrfull _
    have hr := Finset.mem_Ico.mp hrfull
    exact stepPairEnergy_nonneg x scale hx hr.1

/-- Exact finite lower bound obtained by summing the checked fixed-step
energy estimates only through R. -/
theorem mul_truncatedLengthKernel_le_truncatedLocalPairEnergy
    {m R : ℕ} (x scale : Fin m → ℝ) (hx : StrictMono x) (hRm : R < m)
    {A B h a : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B)
    (hh : 0 < h) (hinterval : B - A ≤ h) (ha : 0 ≤ a)
    (hscale : ∀ i, a ≤ scale i) :
    a * truncatedLengthKernel m R h ≤
      truncatedLocalPairEnergy R x scale := by
  rw [truncatedLengthKernel, Finset.mul_sum]
  exact Finset.sum_le_sum fun r hrmem ↦
    mul_sq_sub_div_mul_length_le_stepPairEnergy x scale hx
      (Finset.mem_Icc.mp hrmem).1
      ((Finset.mem_Icc.mp hrmem).2.trans_lt hRm)
      hxIcc hh hinterval ha hscale

/-- Dense-bin harmonic lower bound, still with an arbitrary finite
truncation R < m. -/
theorem mul_sq_sub_mul_realHarmonic_div_le_localPairEnergy
    {m R : ℕ} (x scale : Fin m → ℝ) (hx : StrictMono x) (hRm : R < m)
    {A B h a : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B)
    (hh : 0 < h) (hinterval : B - A ≤ h) (ha : 0 ≤ a)
    (hscale : ∀ i, a ≤ scale i) :
    a * (((((m - R : ℕ) : ℝ) ^ 2) * realHarmonic R) / h) ≤
      localPairEnergy x scale := by
  calc
    a * (((((m - R : ℕ) : ℝ) ^ 2) * realHarmonic R) / h) ≤
        a * truncatedLengthKernel m R h := by
      exact mul_le_mul_of_nonneg_left
        (sq_sub_mul_realHarmonic_div_le_truncatedLengthKernel m R hh) ha
    _ ≤ truncatedLocalPairEnergy R x scale :=
      mul_truncatedLengthKernel_le_truncatedLocalPairEnergy
        x scale hx hRm hxIcc hh hinterval ha hscale
    _ ≤ localPairEnergy x scale :=
      truncatedLocalPairEnergy_le_localPairEnergy x scale hx hRm

/-- Exact R = floor(m/L) specialization.  The assumptions 1 < L ≤ m
make the retained range nonempty and ensure m/L < m; no rounding loss is
hidden. -/
theorem denseBin_divisor_lower {m L : ℕ} (x scale : Fin m → ℝ)
    (hx : StrictMono x) (hL : 1 < L) (hLm : L ≤ m)
    {A B h a : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B)
    (hh : 0 < h) (hinterval : B - A ≤ h) (ha : 0 ≤ a)
    (hscale : ∀ i, a ≤ scale i) :
    a * (((((m - m / L : ℕ) : ℝ) ^ 2) * realHarmonic (m / L)) / h) ≤
      localPairEnergy x scale := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.zero_lt_of_lt hL) hLm
  have hdiv : m / L < m := Nat.div_lt_self hm hL
  exact mul_sq_sub_mul_realHarmonic_div_le_localPairEnergy
    x scale hx hdiv hxIcc hh hinterval ha hscale

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/BinCombinatorics.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Finite combinatorics for a bin decomposition

This file contains the two finite estimates needed after a geometric
partition into K bins.

First, a collection of at most K sparse bins, each carrying at most
n / K^2 points in the real-valued sense, carries total mass at most
n / K.  The formulation uses casts to the reals and therefore makes no
false assertion about natural-number floors.

Second, Engel's form of Cauchy--Schwarz combines bin masses with positive
local scales:

    sum_s a_s m_s^2 / h_s
      >= (sum_s m_s)^2 / sum_s (h_s / a_s).

No geometric construction of the bins or asymptotic choice of K occurs
here.
-/

namespace ClassicalBound

noncomputable section

/-- Weighted Engel/Cauchy inequality on an arbitrary finite index set.

Both weights are assumed strictly positive so every denominator appearing
in the conclusion and in the Engel reduction is honest.
-/
theorem sq_sum_div_sum_div_le_sum_mul_sq_div
    {ι : Type*} [DecidableEq ι] (bins : Finset ι)
    (mass a h : ι → ℝ)
    (ha : ∀ s ∈ bins, 0 < a s) (hh : ∀ s ∈ bins, 0 < h s) :
    ((∑ s ∈ bins, mass s) ^ 2) /
        (∑ s ∈ bins, h s / a s) ≤
      ∑ s ∈ bins, a s * (mass s) ^ 2 / h s := by
  have hengel := Finset.sq_sum_div_le_sum_sq_div bins mass
    (g := fun s ↦ h s / a s)
    (fun s hs ↦ div_pos (hh s hs) (ha s hs))
  calc
    ((∑ s ∈ bins, mass s) ^ 2) /
        (∑ s ∈ bins, h s / a s) ≤
        ∑ s ∈ bins, (mass s) ^ 2 / (h s / a s) := hengel
    _ = ∑ s ∈ bins, a s * (mass s) ^ 2 / h s := by
      apply Finset.sum_congr rfl
      intro s hs
      have ha0 : a s ≠ 0 := (ha s hs).ne'
      have hh0 : h s ≠ 0 := (hh s hs).ne'
      field_simp

/-- Natural-count specialization of the weighted Engel inequality. -/
theorem sq_sum_natCount_div_sum_div_le_sum_mul_sq_div
    {ι : Type*} [DecidableEq ι] (bins : Finset ι)
    (count : ι → ℕ) (a h : ι → ℝ)
    (ha : ∀ s ∈ bins, 0 < a s) (hh : ∀ s ∈ bins, 0 < h s) :
    ((∑ s ∈ bins, (count s : ℝ)) ^ 2) /
        (∑ s ∈ bins, h s / a s) ≤
      ∑ s ∈ bins, a s * (count s : ℝ) ^ 2 / h s :=
  sq_sum_div_sum_div_le_sum_mul_sq_div bins
    (fun s ↦ (count s : ℝ)) a h ha hh

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyPartition.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Aggregating energy over the canonical arcsine partition

This file supplies the finite bridge between the canonical scale-shell
assignment and the global clipped pair energy.  The images of the strict
local pairs in distinct assignment fibers are disjoint, so their local
energies may be summed without paying an overlap factor.

The geometric statements below keep the positive and reflected negative
intervals explicit.  The last theorems insert the exact finite
`denseBin_divisor_lower` estimate in every selected bin; no asymptotic
choice of parameters is made here.
-/

namespace ClassicalBound

noncomputable section

/-- Local clipped pair energy carried by one fiber of a finite assignment. -/
def assignmentFiberLocalEnergy {d n : ℕ} {β : Type*} [DecidableEq β]
    (nodes : OrderedNodes n) (assign : Fin n → β) (b : β) : ℝ :=
  localPairEnergy
    (fun i ↦ nodes.point (assignmentEmbedding assign b i))
    (fun i ↦ clippedArcsineScale d
      (nodes.point (assignmentEmbedding assign b i)))

/-- Flatten all strict pairs in all assignment fibers. -/
private def assignmentStrictPairSigma {n : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β] (assign : Fin n → β) :
    Finset (Σ b : β,
      Fin (assignmentCount assign b) × Fin (assignmentCount assign b)) :=
  Finset.univ.sigma fun b ↦ strictIndexPairs (assignmentCount assign b)

/-- Send a local pair in an assignment fiber to its pair of global indices. -/
private def assignmentPairToGlobal {n : ℕ} {β : Type*}
    [DecidableEq β] (assign : Fin n → β)
    (q : Σ b : β,
      Fin (assignmentCount assign b) × Fin (assignmentCount assign b)) :
    Fin n × Fin n :=
  (assignmentEmbedding assign q.1 q.2.1,
    assignmentEmbedding assign q.1 q.2.2)

private lemma assignmentPairToGlobal_injective {n : ℕ} {β : Type*}
    [DecidableEq β] (assign : Fin n → β) :
    Function.Injective (assignmentPairToGlobal assign) := by
  intro q r hqr
  rcases q with ⟨b, p⟩
  rcases r with ⟨c, s⟩
  have hfirst :
      assignmentEmbedding assign b p.1 =
        assignmentEmbedding assign c s.1 :=
    congrArg Prod.fst hqr
  have hbc : b = c := by
    rw [← assignmentEmbedding_mem_fiber assign b p.1,
      ← assignmentEmbedding_mem_fiber assign c s.1]
    exact congrArg assign hfirst
  subst c
  have hp1 : p.1 = s.1 :=
    (assignmentEmbedding assign b).injective hfirst
  have hsecond :
      assignmentEmbedding assign b p.2 =
        assignmentEmbedding assign b s.2 :=
    congrArg Prod.snd hqr
  have hp2 : p.2 = s.2 :=
    (assignmentEmbedding assign b).injective hsecond
  cases p
  cases s
  simp_all

/-- Exact finite bookkeeping: local energies of all fibers of an arbitrary
finite assignment fit disjointly inside the global clipped pair energy. -/
theorem sum_assignmentFiberLocalEnergy_le_clippedPairEnergy
    {d n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (nodes : OrderedNodes n) (assign : Fin n → β) :
    (∑ b : β, assignmentFiberLocalEnergy (d := d) nodes assign b) ≤
      clippedPairEnergy d nodes := by
  classical
  let source := assignmentStrictPairSigma assign
  let embed := assignmentPairToGlobal assign
  have hembed : Function.Injective embed :=
    assignmentPairToGlobal_injective assign
  have hsubset : source.image embed ⊆ strictIndexPairs n := by
    rw [Finset.image_subset_iff]
    intro q hq
    have hmem := Finset.mem_sigma.mp hq
    rw [mem_strictIndexPairs] at hmem ⊢
    exact assignmentEmbedding_strictMono assign q.1 hmem.2
  rw [clippedPairEnergy_eq_sum_strictIndexPairs]
  calc
    (∑ b : β, assignmentFiberLocalEnergy (d := d) nodes assign b) =
        ∑ q ∈ source,
          clippedPairWeight d nodes (embed q).1 (embed q).2 := by
      dsimp only [source]
      rw [assignmentStrictPairSigma, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro b hb
      rw [assignmentFiberLocalEnergy,
        localPairEnergy_eq_sum_strictIndexPairs
          (fun i ↦ nodes.point (assignmentEmbedding assign b i))
          (fun i ↦ clippedArcsineScale d
            (nodes.point (assignmentEmbedding assign b i)))
          (nodes.strictMono.comp (assignmentEmbedding_strictMono assign b))]
      rfl
    _ = ∑ p ∈ source.image embed,
        clippedPairWeight d nodes p.1 p.2 := by
      rw [Finset.sum_image hembed.injOn]
    _ ≤ ∑ p ∈ strictIndexPairs n,
        clippedPairWeight d nodes p.1 p.2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun p hp hpn ↦ clippedPairWeight_nonneg nodes p.1 p.2)

/-- Canonical local energy in a signed geometric arcsine bin. -/
def arcsineBinLocalEnergy {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1)) : ℝ :=
  assignmentFiberLocalEnergy (d := d) nodes
    (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal) b

/-- The sum of the canonical bin energies is bounded by the global energy. -/
theorem sum_arcsineBinLocalEnergy_le_clippedPairEnergy
    {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) :
    (∑ b : Bool × Fin (K + 1),
      arcsineBinLocalEnergy q hterminal nodes b) ≤
        clippedPairEnergy d nodes := by
  exact sum_assignmentFiberLocalEnergy_le_clippedPairEnergy nodes
    (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal)

private lemma cubicChebyshevFloor_le_one_of_one_le {d : ℕ}
    (hd : 1 ≤ d) :
    cubicChebyshevFloor d ≤ 1 := by
  unfold cubicChebyshevFloor
  have hden :
      0 < (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) := by
    positivity
  apply (div_le_iff₀ hden).2
  norm_num only [one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith [sq_nonneg (d : ℝ)]

private lemma cubicChebyshevFloor_le_geometricScaleLevel
    {d i : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    cubicChebyshevFloor d ≤ geometricScaleLevel d q i := by
  rw [geometricScaleLevel]
  apply le_min
  · have hpow : 1 ≤ q ^ i := one_le_pow₀ hq
    nlinarith [cubicChebyshevFloor_nonneg d]
  · exact cubicChebyshevFloor_le_one_of_one_le hd

/-- Full signed interval belonging to a canonical bin label. -/
def geometricSignedBinLowerEndpoint (d : ℕ) (q : ℝ) {K : ℕ}
    (b : Bool × Fin (K + 1)) : ℝ :=
  if b.1 then Real.cos (geometricHalfAngle d q (b.2.val + 1))
  else -Real.cos (geometricHalfAngle d q b.2.val)

/-- Upper endpoint of a canonical signed geometric bin. -/
def geometricSignedBinUpperEndpoint (d : ℕ) (q : ℝ) {K : ℕ}
    (b : Bool × Fin (K + 1)) : ℝ :=
  if b.1 then Real.cos (geometricHalfAngle d q b.2.val)
  else -Real.cos (geometricHalfAngle d q (b.2.val + 1))

/-- Full signed interval belonging to a canonical bin label. -/
def geometricSignedBinInterval (d : ℕ) (q : ℝ) {K : ℕ}
    (b : Bool × Fin (K + 1)) : Set ℝ :=
  Set.Icc (geometricSignedBinLowerEndpoint d q b)
    (geometricSignedBinUpperEndpoint d q b)

/-- Reflection preserves the exact cosine-bin length. -/
lemma geometricSignedBin_intervalLength
    (d K : ℕ) {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (b : Bool × Fin (K + 1)) :
    geometricSignedBinUpperEndpoint d q b -
        geometricSignedBinLowerEndpoint d q b =
      cosineBinLength
        (geometricHalfArcsinePartition d K q
          hq hterminal).angle b.2 := by
  rcases b with ⟨side, i⟩
  cases side
  · simp [geometricSignedBinUpperEndpoint,
      geometricSignedBinLowerEndpoint, cosineBinLength,
      geometricHalfArcsinePartition, angleBinLeft, angleBinRight]
    ring
  · simp [geometricSignedBinUpperEndpoint,
      geometricSignedBinLowerEndpoint, cosineBinLength,
      geometricHalfArcsinePartition, angleBinLeft, angleBinRight]

private lemma cos_le_of_clippedScale_le {d : ℕ} {x θ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hθ0 : 0 ≤ θ)
    (hθhalf : θ ≤ Real.pi / 2)
    (hfloor : cubicChebyshevFloor d ≤ Real.sin θ)
    (hscale : clippedArcsineScale d x ≤
      clippedArcsineScale d (Real.cos θ)) :
    Real.cos θ ≤ x := by
  have hθpi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hcos0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθhalf⟩
  have hxrad : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [clippedArcsineScale, clippedArcsineScale,
    ← Real.sin_eq_sqrt_one_sub_cos_sq hθ0 hθpi,
    max_eq_left hfloor] at hscale
  have hsqrt : Real.sqrt (1 - x ^ 2) ≤ Real.sin θ :=
    (le_max_left _ _).trans hscale
  have hsqr := Real.sq_sqrt hxrad
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sqrt_nonneg (1 - x ^ 2)]

private lemma le_cos_of_clippedScale_lt {d : ℕ} {x θ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hθ0 : 0 ≤ θ)
    (hθhalf : θ ≤ Real.pi / 2)
    (hfloor : cubicChebyshevFloor d ≤ Real.sin θ)
    (hscale : clippedArcsineScale d (Real.cos θ) <
      clippedArcsineScale d x) :
    x ≤ Real.cos θ := by
  have hθpi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hcos0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθhalf⟩
  have hxrad : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [clippedArcsineScale, clippedArcsineScale,
    ← Real.sin_eq_sqrt_one_sub_cos_sq hθ0 hθpi,
    max_eq_left hfloor, lt_max_iff] at hscale
  have hsqrt : Real.sin θ < Real.sqrt (1 - x ^ 2) :=
    hscale.resolve_right (not_lt_of_ge hfloor)
  have hsqr := Real.sq_sqrt hxrad
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sqrt_nonneg (1 - x ^ 2)]

/-- Exact geometric localization of a point in a canonical signed shell.
Positive degree is necessary: at degree zero the cubic floor is three and
the scale assignment cannot recover spatial shells inside `[-1,1]`. -/
theorem mem_geometricSignedBinInterval_of_assignment
    {d K : ℕ} {q x : ℝ} (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (hxIcc : x ∈ Set.Icc (-1 : ℝ) 1)
    (b : Bool × Fin (K + 1))
    (hx : x ∈ arcsineAssignedBin d K q hterminal b) :
    x ∈ geometricSignedBinInterval d q b := by
  rcases b with ⟨side, i⟩
  have hindex : geometricScaleBinIndex d K q x hterminal = i :=
    congrArg Prod.snd hx
  have hupp : clippedArcsineScale d x ≤
      clippedArcsineScale d
        (Real.cos (geometricHalfAngle d q (i.val + 1))) := by
    have h := clippedArcsineScale_le_assignedThreshold
      d K q x hterminal
    rw [hindex, geometricScaleThreshold,
      ← clippedArcsineScale_cos_geometricHalfAngle_succ d i.val
        (zero_le_one.trans hq.le)] at h
    exact h
  have hright0 : 0 ≤ geometricHalfAngle d q (i.val + 1) :=
    geometricHalfAngle_nonneg (zero_le_one.trans hq.le)
  have hrightHalf :
      geometricHalfAngle d q (i.val + 1) ≤ Real.pi / 2 :=
    geometricHalfAngle_le_pi_div_two d q _
  have hrightFloor : cubicChebyshevFloor d ≤
      Real.sin (geometricHalfAngle d q (i.val + 1)) := by
    have hlevel0 : 0 ≤ geometricScaleLevel d q i.val :=
      geometricScaleLevel_nonneg (zero_le_one.trans hq.le)
    rw [geometricHalfAngle_succ,
      Real.sin_arcsin (by linarith)
        (geometricScaleLevel_le_one d q i.val)]
    exact cubicChebyshevFloor_le_geometricScaleLevel hd hq.le
  cases side with
  | false =>
      have hxneg : x < 0 := by
        have hside := congrArg Prod.fst hx
        simp only [arcsineBinAssignment, decide_eq_false_iff_not] at hside
        exact lt_of_not_ge hside
      have hyIcc : -x ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hxIcc.1, hxIcc.2]
      have huppNeg : clippedArcsineScale d (-x) ≤
          clippedArcsineScale d
            (Real.cos (geometricHalfAngle d q (i.val + 1))) := by
        simpa only [clippedArcsineScale_neg] using hupp
      have hright := cos_le_of_clippedScale_le
        hyIcc.1 hyIcc.2 hright0 hrightHalf hrightFloor huppNeg
      have hleft : -x ≤ Real.cos (geometricHalfAngle d q i.val) := by
        by_cases hi : i.val = 0
        · simpa [hi, geometricHalfAngle] using hyIcc.2
        · have hlower :=
            previousThreshold_lt_clippedArcsineScale_of_assigned_ne_zero
              d K q x hterminal (by simpa [hindex] using hi)
          rw [hindex] at hlower
          obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
          have hleftScale : clippedArcsineScale d
              (Real.cos (geometricHalfAngle d q i.val)) <
                clippedArcsineScale d (-x) := by
            rw [hj, clippedArcsineScale_cos_geometricHalfAngle_succ
              d j (zero_le_one.trans hq.le), clippedArcsineScale_neg]
            simpa [geometricScaleThreshold, hj] using hlower
          have hleft0 : 0 ≤ geometricHalfAngle d q i.val :=
            geometricHalfAngle_nonneg (zero_le_one.trans hq.le)
          have hleftHalf : geometricHalfAngle d q i.val ≤ Real.pi / 2 :=
            geometricHalfAngle_le_pi_div_two d q _
          have hleftFloor : cubicChebyshevFloor d ≤
              Real.sin (geometricHalfAngle d q i.val) := by
            have hlevel0 : 0 ≤ geometricScaleLevel d q j :=
              geometricScaleLevel_nonneg (zero_le_one.trans hq.le)
            rw [hj, geometricHalfAngle_succ,
              Real.sin_arcsin (by linarith)
                (geometricScaleLevel_le_one d q j)]
            exact cubicChebyshevFloor_le_geometricScaleLevel hd hq.le
          exact le_cos_of_clippedScale_lt hyIcc.1 hyIcc.2
            hleft0 hleftHalf hleftFloor hleftScale
      change -Real.cos (geometricHalfAngle d q i.val) ≤ x ∧
        x ≤ -Real.cos (geometricHalfAngle d q (i.val + 1))
      exact ⟨by linarith, by linarith⟩
  | true =>
      have hx0 : 0 ≤ x := by
        have hside := congrArg Prod.fst hx
        simpa only [arcsineBinAssignment, decide_eq_true_eq] using hside
      have hright := cos_le_of_clippedScale_le
        hx0 hxIcc.2 hright0 hrightHalf hrightFloor hupp
      have hleft : x ≤ Real.cos (geometricHalfAngle d q i.val) := by
        by_cases hi : i.val = 0
        · simpa [hi, geometricHalfAngle] using hxIcc.2
        · have hlower :=
            previousThreshold_lt_clippedArcsineScale_of_assigned_ne_zero
              d K q x hterminal (by simpa [hindex] using hi)
          rw [hindex] at hlower
          obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
          have hleftScale : clippedArcsineScale d
              (Real.cos (geometricHalfAngle d q i.val)) <
                clippedArcsineScale d x := by
            rw [hj, clippedArcsineScale_cos_geometricHalfAngle_succ
              d j (zero_le_one.trans hq.le)]
            simpa [geometricScaleThreshold, hj] using hlower
          have hleft0 : 0 ≤ geometricHalfAngle d q i.val :=
            geometricHalfAngle_nonneg (zero_le_one.trans hq.le)
          have hleftHalf : geometricHalfAngle d q i.val ≤ Real.pi / 2 :=
            geometricHalfAngle_le_pi_div_two d q _
          have hleftFloor : cubicChebyshevFloor d ≤
              Real.sin (geometricHalfAngle d q i.val) := by
            have hlevel0 : 0 ≤ geometricScaleLevel d q j :=
              geometricScaleLevel_nonneg (zero_le_one.trans hq.le)
            rw [hj, geometricHalfAngle_succ,
              Real.sin_arcsin (by linarith)
                (geometricScaleLevel_le_one d q j)]
            exact cubicChebyshevFloor_le_geometricScaleLevel hd hq.le
          exact le_cos_of_clippedScale_lt hx0 hxIcc.2
            hleft0 hleftHalf hleftFloor hleftScale
      exact ⟨hright, hleft⟩

/-- Every node in the canonical fiber lies in its explicit signed cosine
interval. -/
theorem arcsineNodeBinEmbedding_mem_interval
    {d K n : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1))
    (i : Fin (arcsineNodeBinCount q hterminal nodes b)) :
    nodes.point (arcsineNodeBinEmbedding q hterminal nodes b i) ∈
      geometricSignedBinInterval d q b := by
  have hfiber := assignmentEmbedding_mem_fiber
    (fun j ↦ arcsineBinAssignment d K q (nodes.point j) hterminal) b i
  apply mem_geometricSignedBinInterval_of_assignment hd hq hterminal
    (nodes.mem_Icc _)
  simpa only [arcsineNodeBinEmbedding] using! hfiber

/-- Every node in a canonical fiber has scale at least the bin's geometric
lower scale. -/
theorem geometricBinLowerScale_le_arcsineNodeBinScale
    {d K n : ℕ} {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1))
    (i : Fin (arcsineNodeBinCount q hterminal nodes b)) :
    geometricBinLowerScale d q b.2 ≤
      clippedArcsineScale d
        (nodes.point (arcsineNodeBinEmbedding q hterminal nodes b i)) := by
  have hfiber := assignmentEmbedding_mem_fiber
    (fun j ↦ arcsineBinAssignment d K q (nodes.point j) hterminal) b i
  have hx : nodes.point (arcsineNodeBinEmbedding q hterminal nodes b i) ∈
      arcsineAssignedBin d K q hterminal b := by
    simpa only [arcsineNodeBinEmbedding] using! hfiber
  exact (mem_arcsineAssignedBin_scale_bounds
    d K hq.le hterminal b hx).1

private lemma intervalLength_pos_of_strictMono
    {m : ℕ} (x : Fin m → ℝ) (hx : StrictMono x) (hm : 2 ≤ m)
    {A B : ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc A B) :
    0 < B - A := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hlt : x i₀ < x i₁ := hx (by simp [i₀, i₁])
  rcases hxIcc i₀ with ⟨hA₀, h₀B⟩
  rcases hxIcc i₁ with ⟨hA₁, h₁B⟩
  linarith

/-- Exact dense-bin lower bound for one canonical fiber.  All floor losses
remain visible, and the interval denominator is the actual cosine-bin
length. -/
theorem dense_arcsineBin_divisor_lower
    {d K n L : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1))
    (hL : 1 < L) (hLm : L ≤ arcsineNodeBinCount q hterminal nodes b) :
    geometricBinLowerScale d q b.2 *
        (((((arcsineNodeBinCount q hterminal nodes b -
              arcsineNodeBinCount q hterminal nodes b / L : ℕ) : ℝ) ^ 2) *
            realHarmonic
              (arcsineNodeBinCount q hterminal nodes b / L)) /
          cosineBinLength
            (geometricHalfArcsinePartition d K q hq hterminal).angle b.2) ≤
      arcsineBinLocalEnergy q hterminal nodes b := by
  let m := arcsineNodeBinCount q hterminal nodes b
  let x : Fin m → ℝ :=
    fun i ↦ nodes.point (arcsineNodeBinEmbedding q hterminal nodes b i)
  let scale : Fin m → ℝ := fun i ↦ clippedArcsineScale d (x i)
  let A := geometricSignedBinLowerEndpoint d q b
  let B := geometricSignedBinUpperEndpoint d q b
  let h := cosineBinLength
    (geometricHalfArcsinePartition d K q hq hterminal).angle b.2
  have hx : StrictMono x :=
    nodes.strictMono.comp (arcsineNodeBinEmbedding_strictMono
      q hterminal nodes b)
  have hxIcc : ∀ i, x i ∈ Set.Icc A B := by
    intro i
    exact arcsineNodeBinEmbedding_mem_interval hd hq hterminal nodes b i
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    omega
  have hh : 0 < h := by
    have hpos := intervalLength_pos_of_strictMono x hx hm2 hxIcc
    rw [geometricSignedBin_intervalLength d K hq hterminal b] at hpos
    exact hpos
  have hinterval : B - A ≤ h := by
    rw [geometricSignedBin_intervalLength d K hq hterminal b]
  have hscale : ∀ i, geometricBinLowerScale d q b.2 ≤ scale i := by
    intro i
    exact geometricBinLowerScale_le_arcsineNodeBinScale
      hq hterminal nodes b i
  have hbound := denseBin_divisor_lower x scale hx hL hLm
    hxIcc hh hinterval (geometricBinLowerScale_pos d b.2).le hscale
  simpa only [m, x, scale, h, arcsineBinLocalEnergy,
    assignmentFiberLocalEnergy, arcsineNodeBinEmbedding] using! hbound

lemma arcsineBinLocalEnergy_nonneg
    {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1)) :
    0 ≤ arcsineBinLocalEnergy q hterminal nodes b := by
  rw [arcsineBinLocalEnergy, assignmentFiberLocalEnergy, localPairEnergy]
  apply Finset.sum_nonneg
  intro r hr
  exact stepPairEnergy_nonneg _ _
    (nodes.strictMono.comp (assignmentEmbedding_strictMono
      (fun i ↦ arcsineBinAssignment d K q (nodes.point i) hterminal) b))
    (Finset.mem_Ico.mp hr).1

/-- Strongest exact finite aggregate before choosing any asymptotic
parameters: every selected bin containing at least `L` nodes contributes
its full floor-sensitive harmonic lower bound, and their sum is bounded by
the single global clipped pair energy. -/
theorem sum_selectedDense_arcsineBin_lower_le_clippedPairEnergy
    {d K n L : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n)
    (bins : Finset (Bool × Fin (K + 1))) (hL : 1 < L)
    (hdense : ∀ b ∈ bins, L ≤ arcsineNodeBinCount q hterminal nodes b) :
    (∑ b ∈ bins,
      geometricBinLowerScale d q b.2 *
        (((((arcsineNodeBinCount q hterminal nodes b -
              arcsineNodeBinCount q hterminal nodes b / L : ℕ) : ℝ) ^ 2) *
            realHarmonic
              (arcsineNodeBinCount q hterminal nodes b / L)) /
          cosineBinLength
            (geometricHalfArcsinePartition d K q hq hterminal).angle b.2)) ≤
      clippedPairEnergy d nodes := by
  calc
    _ ≤ ∑ b ∈ bins, arcsineBinLocalEnergy q hterminal nodes b := by
      exact Finset.sum_le_sum fun b hb ↦
        dense_arcsineBin_divisor_lower hd hq hterminal nodes b hL
          (hdense b hb)
    _ ≤ ∑ b : Bool × Fin (K + 1),
        arcsineBinLocalEnergy q hterminal nodes b := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bins)
        (fun b hb hbn ↦ arcsineBinLocalEnergy_nonneg
          q hterminal nodes b)
    _ ≤ clippedPairEnergy d nodes :=
      sum_arcsineBinLocalEnergy_le_clippedPairEnergy q hterminal nodes

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ArcsineBinCount.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# A logarithmic count for the geometric arcsine partition

The geometric partition reaches scale one once

    q ^ K * cubicChebyshevFloor d >= 1.

For `q > 1` we choose `K` as the natural ceiling of the logarithmic
ratio.  The inverse-square lower bound on the cubic Chebyshev floor then
gives an explicit `O_q(log d)` estimate, with all ceiling losses visible.
-/

namespace ClassicalBound

noncomputable section

/-- The least integer ceiling supplied by the logarithmic terminal-scale
calculation. -/
def arcsineGeometricExponent (d : ℕ) (q : ℝ) : ℕ :=
  ⌈Real.log (cubicChebyshevFloor d)⁻¹ / Real.log q⌉₊

/-- For positive degree, the cubic Chebyshev floor is at most one. -/
lemma cubicChebyshevFloor_le_one {d : ℕ} (hd : 1 ≤ d) :
    cubicChebyshevFloor d ≤ 1 := by
  unfold cubicChebyshevFloor
  have hden : 0 < (((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) := by
    positivity
  apply (div_le_iff₀ hden).2
  norm_num only [one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith [sq_nonneg (d : ℝ)]

/-- The logarithmic ratio defining the exponent is nonnegative. -/
lemma arcsineGeometricExponent_ratio_nonneg {d : ℕ} {q : ℝ}
    (hd : 1 ≤ d) (hq : 1 < q) :
    0 ≤ Real.log (cubicChebyshevFloor d)⁻¹ / Real.log q := by
  have hc0 := cubicChebyshevFloor_pos d
  have hcinv : 1 ≤ (cubicChebyshevFloor d)⁻¹ :=
    (one_le_inv₀ hc0).2 (cubicChebyshevFloor_le_one hd)
  exact div_nonneg (Real.log_nonneg hcinv) (Real.log_pos hq).le

/-- The ceiling exponent really reaches the terminal scale. -/
theorem arcsineGeometricExponent_terminal {d : ℕ} {q : ℝ}
    (_hd : 1 ≤ d) (hq : 1 < q) :
    1 ≤ q ^ arcsineGeometricExponent d q * cubicChebyshevFloor d := by
  let c := cubicChebyshevFloor d
  let K := arcsineGeometricExponent d q
  have hc0 : 0 < c := cubicChebyshevFloor_pos d
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hceil : Real.log c⁻¹ / Real.log q ≤ (K : ℝ) := by
    exact Nat.le_ceil _
  have hlogs : Real.log c⁻¹ ≤ (K : ℝ) * Real.log q :=
    (div_le_iff₀ hlogq).1 hceil
  have hexp : c⁻¹ ≤ q ^ K := by
    have h := Real.exp_le_exp.mpr hlogs
    rw [Real.exp_log (inv_pos.mpr hc0), Real.exp_nat_mul,
      Real.exp_log (by linarith : 0 < q)] at h
    exact h
  calc
    1 = c⁻¹ * c := by field_simp
    _ ≤ q ^ K * c := mul_le_mul_of_nonneg_right hexp hc0.le
    _ = q ^ arcsineGeometricExponent d q * cubicChebyshevFloor d := rfl

/-- Exact ceiling loss: the number `K+1` of half-bins is at most the
unrounded logarithmic ratio plus two. -/
theorem arcsineGeometricExponent_add_one_le_logRatio_add_two
    {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q) :
    ((arcsineGeometricExponent d q + 1 : ℕ) : ℝ) ≤
      Real.log (cubicChebyshevFloor d)⁻¹ / Real.log q + 2 := by
  have hratio := arcsineGeometricExponent_ratio_nonneg hd hq
  have hceil := Nat.ceil_lt_add_one hratio
  rw [arcsineGeometricExponent]
  norm_num only [Nat.cast_add, Nat.cast_one]
  linarith

/-- The reciprocal cubic floor is bounded above by `2 d^2`. -/
lemma cubicChebyshevFloor_inv_le_two_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    (cubicChebyshevFloor d)⁻¹ ≤ 2 * (d : ℝ) ^ 2 := by
  have hA : 0 < 2 * (d : ℝ) ^ 2 := by
    positivity
  have hc0 : 0 < cubicChebyshevFloor d := cubicChebyshevFloor_pos d
  simpa [one_div] using
    (one_div_le hA hc0).1
      (by simpa [one_div] using inv_two_mul_sq_le_cubicChebyshevFloor hd)

/-- Finite logarithmic half-bin count.  This is the explicit estimate
behind the `O_q(log d)` assertion; no asymptotic notation is hidden. -/
theorem arcsineGeometricExponent_add_one_le_logDegree
    {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q) :
    ((arcsineGeometricExponent d q + 1 : ℕ) : ℝ) ≤
      (Real.log 2 + 2 * Real.log (d : ℝ)) / Real.log q + 2 := by
  have hc0 : 0 < cubicChebyshevFloor d := cubicChebyshevFloor_pos d
  have hA : 0 < 2 * (d : ℝ) ^ 2 := by positivity
  have hlog : Real.log (cubicChebyshevFloor d)⁻¹ ≤
      Real.log (2 * (d : ℝ) ^ 2) :=
    Real.log_le_log (inv_pos.mpr hc0)
      (cubicChebyshevFloor_inv_le_two_mul_sq hd)
  have hlogq : 0 < Real.log q := Real.log_pos hq
  calc
    ((arcsineGeometricExponent d q + 1 : ℕ) : ℝ) ≤
        Real.log (cubicChebyshevFloor d)⁻¹ / Real.log q + 2 :=
      arcsineGeometricExponent_add_one_le_logRatio_add_two hd hq
    _ ≤ Real.log (2 * (d : ℝ) ^ 2) / Real.log q + 2 := by
      gcongr
    _ = (Real.log 2 + 2 * Real.log (d : ℝ)) / Real.log q + 2 := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (d : ℝ) ^ 2 ≠ 0), Real.log_pow]
      norm_num

/-- A literal constant-times-`(log d + 1)` version of the half-bin count.
The coefficient depends only on the fixed geometric ratio `q`. -/
theorem arcsineGeometricExponent_add_one_le_constant_mul_logDegree
    {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q) :
    ((arcsineGeometricExponent d q + 1 : ℕ) : ℝ) ≤
      ((Real.log 2 + 2) / Real.log q + 2) *
        (Real.log (d : ℝ) + 1) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have ha : 0 ≤ Real.log 2 / Real.log q := by positivity
  have hb : 0 ≤ 2 / Real.log q := by positivity
  have hsurplus :
      0 ≤ Real.log 2 / Real.log q * Real.log (d : ℝ) +
        2 * Real.log (d : ℝ) +
        2 / Real.log q :=
    add_nonneg
      (add_nonneg (mul_nonneg ha hlogd) (mul_nonneg (by norm_num) hlogd)) hb
  have hidentity :
      (((Real.log 2 + 2) / Real.log q + 2) *
          (Real.log (d : ℝ) + 1)) -
        ((Real.log 2 + 2 * Real.log (d : ℝ)) / Real.log q + 2) =
      Real.log 2 / Real.log q * Real.log (d : ℝ) +
        2 * Real.log (d : ℝ) +
        2 / Real.log q := by
    ring
  calc
    ((arcsineGeometricExponent d q + 1 : ℕ) : ℝ) ≤
        (Real.log 2 + 2 * Real.log (d : ℝ)) / Real.log q + 2 :=
      arcsineGeometricExponent_add_one_le_logDegree hd hq
    _ ≤ ((Real.log 2 + 2) / Real.log q + 2) *
          (Real.log (d : ℝ) + 1) := by
      linarith

/-- Constant-times-log bound for the total number of reflected bins. -/
theorem two_mul_arcsineGeometricExponent_add_one_le_constant_mul_logDegree
    {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q) :
    ((2 * (arcsineGeometricExponent d q + 1) : ℕ) : ℝ) ≤
      2 * (((Real.log 2 + 2) / Real.log q + 2) *
        (Real.log (d : ℝ) + 1)) := by
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (arcsineGeometricExponent_add_one_le_constant_mul_logDegree hd hq)
    (by norm_num)

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyLowerFinite.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# An exact finite global energy lower bound

There are `2 * (K+1)` signed geometric bins.  Given a natural threshold
`T`, this file calls a bin dense when it contains at least `T` nodes.  The
sparse bins lose at most `2 * (K+1) * T` nodes.  On the dense bins the exact
local harmonic estimate, finite monotonicity, weighted Engel, and the
reflected arcsine budget combine into a single global lower bound.

All natural-division and threshold losses remain explicit.  No asymptotic
choice of `K`, `L`, or `T`, and no polynomial upper estimate, occurs here.
-/

namespace ClassicalBound

noncomputable section

/-- Canonical signed bins containing at least `T` nodes. -/
def denseArcsineLabels {d K n : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (T : ℕ) :
    Finset (Bool × Fin (K + 1)) :=
  Finset.univ.filter fun b ↦
    T ≤ arcsineNodeBinCount q hterminal nodes b

@[simp]
lemma mem_denseArcsineLabels {d K n T : ℕ} {q : ℝ}
    {hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d}
    {nodes : OrderedNodes n} {b : Bool × Fin (K + 1)} :
    b ∈ denseArcsineLabels q hterminal nodes T ↔
      T ≤ arcsineNodeBinCount q hterminal nodes b := by
  simp [denseArcsineLabels]

/-- Exact real mass retained by the threshold-dense labels.  The estimate
uses `B*T`, rather than `B*(T-1)`, so it remains valid without a separate
case at `T=0`. -/
theorem sub_binThreshold_le_sum_denseArcsineCounts
    {d K n T : ℕ} (q : ℝ)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) :
    (n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ) ≤
      ∑ b ∈ denseArcsineLabels q hterminal nodes T,
        (arcsineNodeBinCount q hterminal nodes b : ℝ) := by
  let dense := denseArcsineLabels q hterminal nodes T
  let count : Bool × Fin (K + 1) → ℕ :=
    fun b ↦ arcsineNodeBinCount q hterminal nodes b
  have hsparse :
      (∑ b ∈ (Finset.univ \ dense), (count b : ℝ)) ≤
        ((2 * (K + 1) * T : ℕ) : ℝ) := by
    calc
      (∑ b ∈ (Finset.univ \ dense), (count b : ℝ)) ≤
          ∑ _b ∈ (Finset.univ \ dense), (T : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbnot : b ∉ dense := (Finset.mem_sdiff.mp hb).2
        have hlt : count b < T := by
          dsimp only [dense] at hbnot
          rw [denseArcsineLabels, Finset.mem_filter] at hbnot
          simpa only [Finset.mem_univ, true_and, not_le] using hbnot
        exact_mod_cast hlt.le
      _ = (((Finset.univ \ dense).card * T : ℕ) : ℝ) := by
        simp [Nat.cast_mul]
      _ ≤ ((2 * (K + 1) * T : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right T
          (calc
            (Finset.univ \ dense).card ≤
                (Finset.univ : Finset (Bool × Fin (K + 1))).card :=
              Finset.card_le_card (Finset.sdiff_subset)
            _ = 2 * (K + 1) := by simp [Fintype.card_prod])
  have hpartition :
      (∑ b ∈ dense, (count b : ℝ)) +
          ∑ b ∈ (Finset.univ \ dense), (count b : ℝ) =
        ∑ b : Bool × Fin (K + 1), (count b : ℝ) := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ dense)
  have htotal :
      (∑ b : Bool × Fin (K + 1), (count b : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_arcsineNodeBinCount q hterminal nodes
  rw [htotal] at hpartition
  change (n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ) ≤
    ∑ b ∈ dense, (count b : ℝ)
  linarith

/-- The real harmonic numbers are monotone. -/
lemma realHarmonic_mono {R S : ℕ} (hRS : R ≤ S) :
    realHarmonic R ≤ realHarmonic S := by
  rw [realHarmonic_eq_sum_Icc, realHarmonic_eq_sum_Icc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
      (Finset.mem_Icc.mp hr).2.trans hRS⟩
  · intro r hrS hrR
    exact inv_nonneg.mpr (Nat.cast_nonneg r)

/-- Replacing the exact dense-bin truncation by the common threshold loses
at most the visible factor `(1-1/L)^2` and `H_(T/L)`. -/
lemma common_dense_harmonicFactor_le
    {m T L : ℕ} (hL : 1 < L) (hTm : T ≤ m) :
    (m : ℝ) ^ 2 * (1 - (1 : ℝ) / (L : ℝ)) ^ 2 *
        realHarmonic (T / L) ≤
      (((m - m / L : ℕ) : ℝ) ^ 2) * realHarmonic (m / L) := by
  have hL0 : (0 : ℝ) < (L : ℝ) := by positivity
  have hdiv : ((m / L : ℕ) : ℝ) ≤ (m : ℝ) / (L : ℝ) :=
    Nat.cast_div_le
  have hbase0 : 0 ≤ (m : ℝ) * (1 - (1 : ℝ) / (L : ℝ)) := by
    have : (1 : ℝ) / (L : ℝ) ≤ 1 := by
      exact (div_le_one hL0).2 (by exact_mod_cast hL.le)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
  have hnatSub :
      (m : ℝ) * (1 - (1 : ℝ) / (L : ℝ)) ≤
        ((m - m / L : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self m L)]
    have hidentity :
        (m : ℝ) * (1 - (1 : ℝ) / (L : ℝ)) =
          (m : ℝ) - (m : ℝ) / (L : ℝ) := by ring
    rw [hidentity]
    linarith
  have hsquare :
      (m : ℝ) ^ 2 * (1 - (1 : ℝ) / (L : ℝ)) ^ 2 ≤
        (((m - m / L : ℕ) : ℝ) ^ 2) := by
    have hsub0 : (0 : ℝ) ≤ ((m - m / L : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    rw [← mul_pow]
    nlinarith
  have hharm : realHarmonic (T / L) ≤ realHarmonic (m / L) :=
    realHarmonic_mono (Nat.div_le_div_right hTm)
  have hHT0 : 0 ≤ realHarmonic (T / L) := realHarmonic_nonneg _
  have hHm0 : 0 ≤ realHarmonic (m / L) := realHarmonic_nonneg _
  have hsq0 : 0 ≤ (((m - m / L : ℕ) : ℝ) ^ 2) := sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hsquare hHT0).trans
    (mul_le_mul_of_nonneg_left hharm hsq0)

private lemma cosineBinLength_nonneg
    {d K : ℕ} {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (i : Fin (K + 1)) :
    0 ≤ cosineBinLength
      (geometricHalfArcsinePartition d K q hq hterminal).angle i := by
  let P := geometricHalfArcsinePartition d K q hq hterminal
  exact sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi
    (P.angle_nonneg (angleBinLeft i))
    ((P.angle_le_pi_div_two (angleBinRight i)).trans
      (by linarith [Real.pi_pos]))
    (P.angle_left_le_right i))

private lemma cosineBinLength_pos_of_two_le_count
    {d K n : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (b : Bool × Fin (K + 1))
    (hm : 2 ≤ arcsineNodeBinCount q hterminal nodes b) :
    0 < cosineBinLength
      (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 := by
  let m := arcsineNodeBinCount q hterminal nodes b
  let x : Fin m → ℝ :=
    fun i ↦ nodes.point (arcsineNodeBinEmbedding q hterminal nodes b i)
  let i₀ : Fin m := ⟨0, by dsimp only [m]; omega⟩
  let i₁ : Fin m := ⟨1, by dsimp only [m]; omega⟩
  have hx : StrictMono x := nodes.strictMono.comp
    (arcsineNodeBinEmbedding_strictMono q hterminal nodes b)
  have hlt : x i₀ < x i₁ := hx (by simp [i₀, i₁])
  have h₀ := arcsineNodeBinEmbedding_mem_interval
    hd hq hterminal nodes b i₀
  have h₁ := arcsineNodeBinEmbedding_mem_interval
    hd hq hterminal nodes b i₁
  have hlength := geometricSignedBin_intervalLength
    d K hq hterminal b
  change x i₀ ∈ Set.Icc
    (geometricSignedBinLowerEndpoint d q b)
    (geometricSignedBinUpperEndpoint d q b) at h₀
  change x i₁ ∈ Set.Icc
    (geometricSignedBinLowerEndpoint d q b)
    (geometricSignedBinUpperEndpoint d q b) at h₁
  rcases h₀ with ⟨hA₀, h₀B⟩
  rcases h₁ with ⟨hA₁, h₁B⟩
  linarith

/-- Any selected family of signed bins uses at most the complete reflected
length-over-scale budget. -/
theorem sum_selected_arcsineBinLength_div_lowerScale_le
    {d K : ℕ} {q : ℝ} (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (bins : Finset (Bool × Fin (K + 1))) :
    (∑ b ∈ bins,
      cosineBinLength
          (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 /
        geometricBinLowerScale d q b.2) ≤ q * Real.pi := by
  have hsubset :
      (∑ b ∈ bins,
        cosineBinLength
            (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 /
          geometricBinLowerScale d q b.2) ≤
        ∑ b : Bool × Fin (K + 1),
          cosineBinLength
              (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 /
            geometricBinLowerScale d q b.2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bins)
      (fun b hb hbn ↦ div_nonneg
        (cosineBinLength_nonneg hq hterminal b.2)
        (geometricBinLowerScale_pos d b.2).le)
  have hall :
      (∑ b : Bool × Fin (K + 1),
        cosineBinLength
            (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 /
          geometricBinLowerScale d q b.2) =
        2 * ∑ i : Fin (K + 1),
          cosineBinLength
              (geometricHalfArcsinePartition d K q hq hterminal).angle i /
            geometricBinLowerScale d q i := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  calc
    _ ≤ ∑ b : Bool × Fin (K + 1),
          cosineBinLength
              (geometricHalfArcsinePartition d K q hq hterminal).angle b.2 /
            geometricBinLowerScale d q b.2 := hsubset
    _ = 2 * ∑ i : Fin (K + 1),
          cosineBinLength
              (geometricHalfArcsinePartition d K q hq hterminal).angle i /
            geometricBinLowerScale d q i := hall
    _ ≤ q * Real.pi := by
      simpa only [geometricBinLowerScale_eq_cosineBinLowerScale
        d K hq hterminal] using
          geometricPartition_full_budget_le hq hterminal

private theorem denseArcsineLabels_nonempty
    {d K n T L : ℕ} {q : ℝ}
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (hL : 1 < L) (hLT : L ≤ T)
    (hBTn : 2 * (K + 1) * T ≤ n) :
    (denseArcsineLabels q hterminal nodes T).Nonempty := by
  by_contra hempty
  have hempty' : denseArcsineLabels q hterminal nodes T = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hempty
  have hcount : ∀ b : Bool × Fin (K + 1),
      arcsineNodeBinCount q hterminal nodes b ≤ T - 1 := by
    intro b
    have hbnot : b ∉ denseArcsineLabels q hterminal nodes T := by
      rw [hempty']
      simp
    rw [mem_denseArcsineLabels, not_le] at hbnot
    omega
  have hsum :
      n ≤ 2 * (K + 1) * (T - 1) := by
    rw [← sum_arcsineNodeBinCount q hterminal nodes]
    calc
      (∑ b : Bool × Fin (K + 1),
          arcsineNodeBinCount q hterminal nodes b) ≤
          ∑ _b : Bool × Fin (K + 1), (T - 1) :=
        Finset.sum_le_sum fun b hb ↦ hcount b
      _ = 2 * (K + 1) * (T - 1) := by
        simp [Fintype.card_prod]
  have hTpos : 0 < T := lt_of_lt_of_le (Nat.zero_lt_of_lt hL) hLT
  have hBpos : 0 < 2 * (K + 1) := by omega
  have hstrict : 2 * (K + 1) * (T - 1) < 2 * (K + 1) * T := by
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hTpos (by omega)) hBpos
  omega

/-- Exact finite global lower bound obtained from threshold-dense bins.

The hypothesis `2*(K+1)*T ≤ n` is precisely what makes the retained-mass
quantity nonnegative before it is squared.  This theorem makes no
asymptotic choice of the parameters and does not invoke a polynomial upper
bound for the energy. -/
theorem clippedPairEnergy_lower_finite
    {d K n T L : ℕ} {q : ℝ}
    (hd : 1 ≤ d) (hq : 1 < q)
    (hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d)
    (nodes : OrderedNodes n) (hL : 1 < L) (hLT : L ≤ T)
    (hBTn : 2 * (K + 1) * T ≤ n) :
    (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
        (q * Real.pi)) *
        (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * realHarmonic (T / L) ≤
      clippedPairEnergy d nodes := by
  let dense := denseArcsineLabels q hterminal nodes T
  let mass : Bool × Fin (K + 1) → ℝ := fun b ↦
    (arcsineNodeBinCount q hterminal nodes b : ℝ)
  let a : Bool × Fin (K + 1) → ℝ := fun b ↦
    geometricBinLowerScale d q b.2
  let h : Bool × Fin (K + 1) → ℝ := fun b ↦
    cosineBinLength
      (geometricHalfArcsinePartition d K q hq hterminal).angle b.2
  let C : ℝ :=
    (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * realHarmonic (T / L)
  let denseMass : ℝ := ∑ b ∈ dense, mass b
  let denominator : ℝ := ∑ b ∈ dense, h b / a b
  have hT2 : 2 ≤ T := by omega
  have hdense : ∀ b ∈ dense,
      L ≤ arcsineNodeBinCount q hterminal nodes b := by
    intro b hb
    exact hLT.trans (mem_denseArcsineLabels.mp hb)
  have ha : ∀ b ∈ dense, 0 < a b := by
    intro b hb
    exact geometricBinLowerScale_pos d b.2
  have hh : ∀ b ∈ dense, 0 < h b := by
    intro b hb
    exact cosineBinLength_pos_of_two_le_count hd hq hterminal nodes b
      (hT2.trans (mem_denseArcsineLabels.mp hb))
  have hC0 : 0 ≤ C := by
    exact mul_nonneg (sq_nonneg _) (realHarmonic_nonneg _)
  have hdenominatorPos : 0 < denominator := by
    apply Finset.sum_pos (fun b hb ↦ div_pos (hh b hb) (ha b hb))
    exact denseArcsineLabels_nonempty hterminal nodes hL hLT hBTn
  have hdenominatorBudget : denominator ≤ q * Real.pi := by
    exact sum_selected_arcsineBinLength_div_lowerScale_le
      hq hterminal dense
  have hqpiPos : 0 < q * Real.pi :=
    mul_pos (by linarith) Real.pi_pos
  have hmassLower :
      (n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ) ≤ denseMass := by
    exact sub_binThreshold_le_sum_denseArcsineCounts
      q hterminal nodes
  have hlostMass0 :
      0 ≤ (n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ) := by
    have hcast : ((2 * (K + 1) * T : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hBTn
    linarith
  have hdenseMass0 : 0 ≤ denseMass := by
    exact Finset.sum_nonneg fun b hb ↦ Nat.cast_nonneg _
  have hmassSq :
      ((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 ≤
        denseMass ^ 2 := by
    nlinarith
  have hengel :
      denseMass ^ 2 / denominator ≤
        ∑ b ∈ dense, a b * (mass b) ^ 2 / h b := by
    exact sq_sum_natCount_div_sum_div_le_sum_mul_sq_div dense
      (fun b ↦ arcsineNodeBinCount q hterminal nodes b) a h ha hh
  have hcommonEnergy :
      C * (∑ b ∈ dense, a b * (mass b) ^ 2 / h b) ≤
        clippedPairEnergy d nodes := by
    calc
      C * (∑ b ∈ dense, a b * (mass b) ^ 2 / h b) =
          ∑ b ∈ dense, C * (a b * (mass b) ^ 2 / h b) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ dense,
          geometricBinLowerScale d q b.2 *
            (((((arcsineNodeBinCount q hterminal nodes b -
                  arcsineNodeBinCount q hterminal nodes b / L : ℕ) : ℝ) ^ 2) *
                realHarmonic
                  (arcsineNodeBinCount q hterminal nodes b / L)) /
              cosineBinLength
                (geometricHalfArcsinePartition d K q hq hterminal).angle b.2) := by
        apply Finset.sum_le_sum
        intro b hb
        have hfactor := common_dense_harmonicFactor_le hL
          (mem_denseArcsineLabels.mp hb)
        have hah : 0 ≤ a b / h b :=
          div_nonneg (ha b hb).le (hh b hb).le
        calc
          C * (a b * (mass b) ^ 2 / h b) =
              (a b / h b) *
                ((mass b) ^ 2 *
                  (1 - (1 : ℝ) / (L : ℝ)) ^ 2 *
                    realHarmonic (T / L)) := by
            dsimp only [C, mass]
            ring
          _ ≤ (a b / h b) *
              (((arcsineNodeBinCount q hterminal nodes b -
                  arcsineNodeBinCount q hterminal nodes b / L : ℕ) : ℝ) ^ 2 *
                realHarmonic
                  (arcsineNodeBinCount q hterminal nodes b / L)) :=
            mul_le_mul_of_nonneg_left hfactor hah
          _ = geometricBinLowerScale d q b.2 *
              (((((arcsineNodeBinCount q hterminal nodes b -
                    arcsineNodeBinCount q hterminal nodes b / L : ℕ) : ℝ) ^ 2) *
                  realHarmonic
                    (arcsineNodeBinCount q hterminal nodes b / L)) /
                cosineBinLength
                  (geometricHalfArcsinePartition d K q hq hterminal).angle b.2) := by
            dsimp only [a, h]
            ring
      _ ≤ clippedPairEnergy d nodes := by
        exact sum_selectedDense_arcsineBin_lower_le_clippedPairEnergy
          hd hq hterminal nodes dense hL hdense
  calc
    (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
        (q * Real.pi)) *
        (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * realHarmonic (T / L) =
      (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
        (q * Real.pi)) * C := by
      dsimp only [C]
      ring
    _ ≤ (denseMass ^ 2 / (q * Real.pi)) * C := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hmassSq hqpiPos.le) hC0
    _ ≤ (denseMass ^ 2 / denominator) * C := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg _) hdenominatorPos
          hdenominatorBudget) hC0
    _ = C * (denseMass ^ 2 / denominator) := by ring
    _ ≤ C * (∑ b ∈ dense, a b * (mass b) ^ 2 / h b) :=
      mul_le_mul_of_nonneg_left hengel hC0
    _ ≤ clippedPairEnergy d nodes := hcommonEnergy

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyAsymptoticTools.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Asymptotic parameter selection for the clipped pair-energy argument

This file makes the discrete rounding convention explicit.  With `d=n-1`,
`arcsineTotalBinCount n q` is the number of reflected geometric bins, and
`arcsineDenseThreshold n q R` is the natural quotient

    n / (arcsineTotalBinCount n q * R).

For fixed `q > 1` and fixed positive divisors, the bin count is logarithmic,
so this threshold tends to infinity.  More precisely, its further quotient
by any fixed `L` has harmonic number at least `(1-eta) log n` eventually.
-/

namespace ClassicalBound

open _root_.Filter _root_.Asymptotics

noncomputable section

/-- Total number of bins in the reflected logarithmic arcsine partition
for degree `n-1`. -/
def arcsineTotalBinCount (n : ℕ) (q : ℝ) : ℕ :=
  2 * (arcsineGeometricExponent (n - 1) q + 1)

/-- Natural dense-bin threshold.  This is the floor implicit in the finite
combinatorial argument. -/
def arcsineDenseThreshold (n : ℕ) (q : ℝ) (R : ℕ) : ℕ :=
  n / (arcsineTotalBinCount n q * R)

/-- The explicit coefficient in the `C_q (log n + 1)` total-bin bound. -/
def arcsineTotalBinCountCoefficient (q : ℝ) : ℝ :=
  2 * ((Real.log 2 + 2) / Real.log q + 2)

lemma arcsineTotalBinCount_pos (n : ℕ) (q : ℝ) :
    0 < arcsineTotalBinCount n q := by
  unfold arcsineTotalBinCount
  positivity

lemma arcsineTotalBinCountCoefficient_pos {q : ℝ} (hq : 1 < q) :
    0 < arcsineTotalBinCountCoefficient q := by
  unfold arcsineTotalBinCountCoefficient
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- The degree `n-1` is positive from `n=2` onward. -/
lemma one_le_pred_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n - 1 := by omega

/-- Replace `log(n-1)` by `log n` in the committed total-bin estimate. -/
theorem arcsineTotalBinCount_le_coefficient_mul_log
    {n : ℕ} {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) :
    (arcsineTotalBinCount n q : ℝ) ≤
      arcsineTotalBinCountCoefficient q * (Real.log (n : ℝ) + 1) := by
  have hd : 1 ≤ n - 1 := one_le_pred_of_two_le hn
  have hdpos : 0 < ((n - 1 : ℕ) : ℝ) := by positivity
  have hnpos : 0 < (n : ℝ) := by positivity
  have hpredle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n 1
  have hlogle : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hdpos hpredle
  have hC : 0 ≤ ((Real.log 2 + 2) / Real.log q + 2) := by
    have := arcsineTotalBinCountCoefficient_pos hq
    unfold arcsineTotalBinCountCoefficient at this
    nlinarith
  calc
    (arcsineTotalBinCount n q : ℝ) ≤
        2 * (((Real.log 2 + 2) / Real.log q + 2) *
          (Real.log ((n - 1 : ℕ) : ℝ) + 1)) := by
      exact two_mul_arcsineGeometricExponent_add_one_le_constant_mul_logDegree
        hd hq
    _ ≤ 2 * (((Real.log 2 + 2) / Real.log q + 2) *
          (Real.log (n : ℝ) + 1)) := by
      gcongr
    _ = arcsineTotalBinCountCoefficient q *
          (Real.log (n : ℝ) + 1) := by
      rw [arcsineTotalBinCountCoefficient]
      ring

/-- A fixed multiple of `log x + 1` is eventually bounded by every
positive real power of `x`. -/
lemma eventually_const_mul_log_add_one_le_rpow
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, A * (Real.log x + 1) ≤ x ^ δ := by
  have hlog : Real.log =o[atTop] (fun x : ℝ ↦ x ^ δ) :=
    isLittleO_log_rpow_atTop hδ
  have hone : (fun _x : ℝ ↦ (1 : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x ^ δ) :=
    (Real.isLittleO_const_log_atTop (c := (1 : ℝ))).trans hlog
  have hsmall : (fun x : ℝ ↦ A * (Real.log x + 1)) =o[atTop]
      (fun x : ℝ ↦ x ^ δ) :=
    (hlog.add hone).const_mul_left A
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hleft : 0 ≤ A * (Real.log x + 1) := by
    exact mul_nonneg hA (add_nonneg (Real.log_nonneg hx1) zero_le_one)
  have hright : 0 ≤ x ^ δ := Real.rpow_nonneg (zero_le_one.trans hx1) δ
  simpa only [Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hright] using hx

/-- The total number of bins times any fixed natural factors is eventually
at most `n^delta`. -/
theorem eventually_totalBinCount_mul_fixed_le_rpow
    {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (R L : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((arcsineTotalBinCount n q * R * L : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
  let A := arcsineTotalBinCountCoefficient q * (R : ℝ) * (L : ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (arcsineTotalBinCountCoefficient_pos hq).le
        (Nat.cast_nonneg R)) (Nat.cast_nonneg L)
  have hpowerReal := eventually_const_mul_log_add_one_le_rpow hA hδ
  have hpowerNat : ∀ᶠ n : ℕ in atTop,
      A * (Real.log (n : ℝ) + 1) ≤ (n : ℝ) ^ δ :=
    tendsto_natCast_atTop_atTop.eventually hpowerReal
  filter_upwards [eventually_ge_atTop 2, hpowerNat] with n hn hpower
  have hbins := arcsineTotalBinCount_le_coefficient_mul_log hn hq
  calc
    ((arcsineTotalBinCount n q * R * L : ℕ) : ℝ) =
        (arcsineTotalBinCount n q : ℝ) * (R : ℝ) * (L : ℝ) := by
      norm_num
    _ ≤ (arcsineTotalBinCountCoefficient q *
          (Real.log (n : ℝ) + 1)) * (R : ℝ) * (L : ℝ) := by
      gcongr
    _ = A * (Real.log (n : ℝ) + 1) := by
      dsimp [A]
      ring
    _ ≤ (n : ℝ) ^ δ := hpower

/-- Eventually the fixed local divisor `L` fits below the natural dense-bin
threshold. -/
theorem eventually_le_arcsineDenseThreshold
    {q : ℝ} (hq : 1 < q) {R L : ℕ} (hR : 1 ≤ R) (_hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, L ≤ arcsineDenseThreshold n q R := by
  have hden := eventually_totalBinCount_mul_fixed_le_rpow hq one_pos R L
  filter_upwards [hden] with n hn
  rw [Real.rpow_one] at hn
  have hnat : arcsineTotalBinCount n q * R * L ≤ n := by
    exact_mod_cast hn
  have hBR : 0 < arcsineTotalBinCount n q * R :=
    mul_pos (arcsineTotalBinCount_pos n q) (Nat.zero_lt_of_lt hR)
  rw [arcsineDenseThreshold, Nat.le_div_iff_mul_le hBR]
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hnat

/-- Exact division loss: removing `B * floor(n/(B R))` leaves at least the
fraction `1-1/R` of the original mass. -/
theorem one_sub_inv_mul_le_sub_totalBinCount_mul_denseThreshold
    {n R : ℕ} {q : ℝ} (hR : 0 < R) :
    (1 - (R : ℝ)⁻¹) * (n : ℝ) ≤
      ((n - arcsineTotalBinCount n q *
        arcsineDenseThreshold n q R : ℕ) : ℝ) := by
  let B := arcsineTotalBinCount n q
  let T := arcsineDenseThreshold n q R
  have hB : 0 < B := arcsineTotalBinCount_pos n q
  have hBR : 0 < B * R := mul_pos hB hR
  have hmul : T * (B * R) ≤ n := by
    dsimp [T, arcsineDenseThreshold]
    exact Nat.div_mul_le_self n (B * R)
  have hBTdiv : B * T ≤ n / R := by
    apply (Nat.le_div_iff_mul_le hR).2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  have hBTn : B * T ≤ n := hBTdiv.trans (Nat.div_le_self n R)
  have hcastBT : (B * T : ℝ) ≤ (n : ℝ) / (R : ℝ) := by
    calc
      (B * T : ℝ) ≤ ((n / R : ℕ) : ℝ) := by exact_mod_cast hBTdiv
      _ ≤ (n : ℝ) / (R : ℝ) := by exact Nat.cast_div_le
  rw [show arcsineTotalBinCount n q = B by rfl,
    show arcsineDenseThreshold n q R = T by rfl, Nat.cast_sub hBTn]
  have hRreal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [inv_eq_one_div]
  have hid : (1 - 1 / (R : ℝ)) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) / (R : ℝ) := by ring
  rw [hid]
  norm_num only [Nat.cast_mul]
  linarith

/-- The further quotient by `L` is one natural division by the product of
all three fixed/logarithmic factors. -/
lemma denseThreshold_div_eq
    (n : ℕ) (q : ℝ) (R L : ℕ) :
    arcsineDenseThreshold n q R / L =
      n / (arcsineTotalBinCount n q * R * L) := by
  rw [arcsineDenseThreshold, Nat.div_div_eq_div_mul]

/-- The harmonic factor at the dense-bin scale retains any prescribed
fraction of `log n`. -/
theorem eventually_one_sub_mul_log_le_realHarmonic_denseThreshold_div
    {q : ℝ} (hq : 1 < q) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (1 - η) * Real.log (n : ℝ) ≤
        realHarmonic (arcsineDenseThreshold n q R / L) := by
  by_cases hηone : 1 ≤ η
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hηone) hlogn).trans
      (realHarmonic_nonneg _)
  · have hηlt : η < 1 := lt_of_not_ge hηone
    have hden := eventually_totalBinCount_mul_fixed_le_rpow hq hη R L
    filter_upwards [eventually_ge_atTop 2, hden] with n hn hden
    let D := arcsineTotalBinCount n q * R * L
    have hD : 0 < D := by
      dsimp [D]
      exact mul_pos
        (mul_pos (arcsineTotalBinCount_pos n q) (Nat.zero_lt_of_lt hR))
        (Nat.zero_lt_of_lt hL)
    have hnpos : 0 < (n : ℝ) := by positivity
    have hDpos : 0 < (D : ℝ) := by exact_mod_cast hD
    have hlogD : Real.log (D : ℝ) ≤ η * Real.log (n : ℝ) := by
      have h := Real.log_le_log hDpos hden
      rw [Real.log_rpow hnpos] at h
      exact h
    have hlogquot :
        (1 - η) * Real.log (n : ℝ) ≤
          Real.log ((n : ℝ) / (D : ℝ)) := by
      rw [Real.log_div (ne_of_gt hnpos) (ne_of_gt hDpos)]
      linarith
    have hharm : Real.log ((n : ℝ) / (D : ℝ)) ≤
        realHarmonic (n / D) := by
      have hy : 0 ≤ (n : ℝ) / (D : ℝ) := by positivity
      have h := log_le_harmonic_floor ((n : ℝ) / (D : ℝ)) hy
      rw [Nat.floor_div_eq_div] at h
      simpa only [realHarmonic] using h
    rw [denseThreshold_div_eq, show
      arcsineTotalBinCount n q * R * L = D by rfl]
    exact hlogquot.trans hharm

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyLowerAsymptotic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Fixed-parameter asymptotic lower bound for clipped pair energy

This file specializes the exact finite energy theorem to degree `d=n-1`,
the canonical logarithmic arcsine exponent, and the natural dense-bin
threshold.  All parameters are fixed before `n`, and the eventual statement
is uniform over every ordered node family of size `n`.

No parameter optimization and no polynomial upper bound occur here.
-/

namespace ClassicalBound

open _root_.Filter

noncomputable section

/-- The natural canonical threshold always satisfies the finite theorem's
bin-mass condition when `R` is positive. -/
lemma totalBinCount_mul_denseThreshold_le
    {n R : ℕ} {q : ℝ} (hR : 1 ≤ R) :
    arcsineTotalBinCount n q * arcsineDenseThreshold n q R ≤ n := by
  let B := arcsineTotalBinCount n q
  let T := arcsineDenseThreshold n q R
  have hRpos : 0 < R := Nat.zero_lt_of_lt hR
  have hBpos : 0 < B := arcsineTotalBinCount_pos n q
  have hBRpos : 0 < B * R := mul_pos hBpos hRpos
  have hmul : T * (B * R) ≤ n := by
    dsimp only [T, arcsineDenseThreshold]
    exact Nat.div_mul_le_self n (B * R)
  have hBTdiv : B * T ≤ n / R := by
    apply (Nat.le_div_iff_mul_le hRpos).2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  exact hBTdiv.trans (Nat.div_le_self n R)

/-- Fixed-parameter eventual lower bound, uniform in the ordered nodes.

The coefficient displays separately the retained-bin mass loss `R`, the
local truncation loss `L`, the geometric ratio `q`, and the arbitrarily
small harmonic loss `eta`. -/
theorem eventually_clippedPairEnergy_lower_canonical
    {q : ℝ} (hq : 1 < q) {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ nodes : OrderedNodes n,
      (((1 - (1 : ℝ) / (R : ℝ)) ^ 2 / (q * Real.pi)) *
          (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * (1 - η)) *
          (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        clippedPairEnergy (n - 1) nodes := by
  have hthreshold := eventually_le_arcsineDenseThreshold
    hq hR hL.le
  have hharmonic :=
    eventually_one_sub_mul_log_le_realHarmonic_denseThreshold_div
      hq hR hL.le hη
  filter_upwards [eventually_ge_atTop 2, hthreshold, hharmonic] with
      n hn hLT hharmonic
  intro nodes
  let d := n - 1
  let K := arcsineGeometricExponent d q
  let T := arcsineDenseThreshold n q R
  have hd : 1 ≤ d := by
    dsimp only [d]
    omega
  have hterminal : 1 ≤ q ^ K * cubicChebyshevFloor d := by
    exact arcsineGeometricExponent_terminal hd hq
  have hBTn : 2 * (K + 1) * T ≤ n := by
    change arcsineTotalBinCount n q *
      arcsineDenseThreshold n q R ≤ n
    exact totalBinCount_mul_denseThreshold_le hR
  have hfinite := clippedPairEnergy_lower_finite
    hd hq hterminal nodes hL hLT hBTn
  have hRpos : 0 < R := Nat.zero_lt_of_lt hR
  have hRreal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
  have hRfrac : (1 : ℝ) / (R : ℝ) ≤ 1 :=
    (div_le_one hRreal).2 (by exact_mod_cast hR)
  have hmassLeft0 :
      0 ≤ (1 - (1 : ℝ) / (R : ℝ)) * (n : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hRfrac) (Nat.cast_nonneg n)
  have hmass :=
    one_sub_inv_mul_le_sub_totalBinCount_mul_denseThreshold
      (n := n) (q := q) hRpos
  rw [inv_eq_one_div] at hmass
  have hmassRight0 :
      0 ≤ ((n - arcsineTotalBinCount n q *
        arcsineDenseThreshold n q R : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmassSqNat :
      ((1 - (1 : ℝ) / (R : ℝ)) * (n : ℝ)) ^ 2 ≤
        ((n - arcsineTotalBinCount n q *
          arcsineDenseThreshold n q R : ℕ) : ℝ) ^ 2 := by
    nlinarith
  have hmassSq :
      (1 - (1 : ℝ) / (R : ℝ)) ^ 2 * (n : ℝ) ^ 2 ≤
        ((n : ℝ) -
          ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 := by
    have hcast : (((n - 2 * (K + 1) * T : ℕ) : ℝ)) =
        (n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ) := by
      rw [Nat.cast_sub hBTn]
    have hcanonical :
        arcsineTotalBinCount n q * arcsineDenseThreshold n q R =
          2 * (K + 1) * T := by rfl
    rw [hcanonical] at hmassSqNat
    rw [← hcast]
    simpa only [mul_pow] using hmassSqNat
  have hqpiPos : 0 < q * Real.pi :=
    mul_pos (by linarith) Real.pi_pos
  have hlocal0 :
      0 ≤ (1 - (1 : ℝ) / (L : ℝ)) ^ 2 := sq_nonneg _
  have hlog0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have htargetToFinite :
      (((1 - (1 : ℝ) / (R : ℝ)) ^ 2 / (q * Real.pi)) *
          (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * (1 - η)) *
          (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
          (q * Real.pi)) *
          (1 - (1 : ℝ) / (L : ℝ)) ^ 2 *
            realHarmonic (T / L) := by
    by_cases hηone : η ≤ 1
    · have hharmonic0 :
          0 ≤ (1 - η) * Real.log (n : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hηone) hlog0
      have hmassDiv :
          ((1 - (1 : ℝ) / (R : ℝ)) ^ 2 * (n : ℝ) ^ 2) /
              (q * Real.pi) ≤
            (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2) /
              (q * Real.pi) :=
        div_le_div_of_nonneg_right hmassSq hqpiPos.le
      calc
        _ = (((1 - (1 : ℝ) / (R : ℝ)) ^ 2 * (n : ℝ) ^ 2) /
              (q * Real.pi) *
            (1 - (1 : ℝ) / (L : ℝ)) ^ 2) *
              ((1 - η) * Real.log (n : ℝ)) := by ring
        _ ≤ ((((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
              (q * Real.pi)) *
            (1 - (1 : ℝ) / (L : ℝ)) ^ 2) *
              ((1 - η) * Real.log (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmassDiv hlocal0) hharmonic0
        _ ≤ ((((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
              (q * Real.pi)) *
            (1 - (1 : ℝ) / (L : ℝ)) ^ 2) *
              realHarmonic (T / L) := by
          exact mul_le_mul_of_nonneg_left hharmonic
            (mul_nonneg
              (div_nonneg (sq_nonneg _) hqpiPos.le) hlocal0)
        _ = _ := by ring
    · have hnonpos : (1 - η) * Real.log (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hηone)) hlog0
      have hright0 :
          0 ≤ (((n : ℝ) - ((2 * (K + 1) * T : ℕ) : ℝ)) ^ 2 /
            (q * Real.pi)) *
            (1 - (1 : ℝ) / (L : ℝ)) ^ 2 *
              realHarmonic (T / L) := by
        exact mul_nonneg
          (mul_nonneg (div_nonneg (sq_nonneg _) hqpiPos.le) (sq_nonneg _))
          (realHarmonic_nonneg _)
      calc
        _ = (((1 - (1 : ℝ) / (R : ℝ)) ^ 2 /
              (q * Real.pi)) *
            (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * (n : ℝ) ^ 2) *
              ((1 - η) * Real.log (n : ℝ)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
        _ ≤ _ := hright0
  exact htargetToFinite.trans hfinite

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/RieszWeights.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Normalization of the finite Riesz weights

For `d > 0`, the `2d` midpoint angles

`((2j+1)π)/(4d)`, `0 ≤ j < 2d`,

are the angles of the roots of `T_{2d}`.  Applying the logarithmic derivative
of that polynomial at `1` and `-1` computes the sum of the reciprocal squared
sines at those angles.  This is precisely the positive-weight normalization
in the finite Riesz derivative formula.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

private lemma chebyshevT_splits_real (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).Splits := by
  rw [Polynomial.splits_iff_card_roots,
    Polynomial.Chebyshev.roots_T_real,
    Polynomial.Chebyshev.natDegree_T]
  change (Finset.image
    (fun k : ℕ ↦ Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))))
    (Finset.range n)).card = n
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro a ha b hb hab
    have hnodup := Polynomial.Chebyshev.roots_T_real_nodup n
    exact Multiset.inj_on_of_nodup_map hnodup a (by simpa using ha) b
      (by simpa using hb) hab

private lemma chebyshevT_root_sum_one (n : ℕ) :
    ((Polynomial.Chebyshev.T ℝ n).roots.map
      (fun r : ℝ ↦ 1 / (1 - r))).sum = (n : ℝ) ^ 2 := by
  have hlog := (chebyshevT_splits_real n).eval_derivative_div_eval_of_ne_zero
    (x := (1 : ℝ)) (by simp [Polynomial.Chebyshev.T_eval_one])
  rw [Polynomial.Chebyshev.T_eval_one,
    Polynomial.Chebyshev.derivative_T_eval_one, div_one] at hlog
  norm_num only [Int.cast_natCast] at hlog
  exact hlog.symm

private lemma chebyshevT_even_root_sum_neg_one (d : ℕ) :
    ((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
      (fun r : ℝ ↦ 1 / (1 + r))).sum = ((2 * d : ℕ) : ℝ) ^ 2 := by
  let n : ℕ := 2 * d
  have hnNegOnePow : ((n : ℤ).negOnePow : ℤ) = 1 := by
    have hu : (n : ℤ).negOnePow = (1 : ℤˣ) := by
      apply Int.negOnePow_even
      exact ⟨(d : ℤ), by simp [n]; ring⟩
    exact congr_arg Units.val hu
  have hnSubNegOnePow : (((n : ℤ) - 1).negOnePow : ℤ) = -1 := by
    have hu : ((n : ℤ) - 1).negOnePow = (-1 : ℤˣ) := by
      rw [Int.negOnePow_sub]
      have hEvenUnit : (n : ℤ).negOnePow = 1 := by
        apply Int.negOnePow_even
        exact ⟨(d : ℤ), by simp [n]; ring⟩
      rw [hEvenUnit, Int.negOnePow_one, one_mul]
    exact congr_arg Units.val hu
  have hlog := (chebyshevT_splits_real n).eval_derivative_div_eval_of_ne_zero
    (x := (-1 : ℝ)) (by
      rw [Polynomial.Chebyshev.T_eval_neg_one, hnNegOnePow]
      norm_num)
  have hderiv :
      (Polynomial.Chebyshev.T ℝ n).derivative.eval (-1) = -((n : ℝ) ^ 2) := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul,
      Polynomial.eval_intCast, Polynomial.Chebyshev.U_eval_neg_one,
      hnSubNegOnePow]
    push_cast
    ring
  rw [hderiv, Polynomial.Chebyshev.T_eval_neg_one, hnNegOnePow] at hlog
  norm_num only [Int.cast_one, div_one] at hlog
  have hneg :
      ((Polynomial.Chebyshev.T ℝ n).roots.map
        (fun r : ℝ ↦ 1 / (-1 - r))).sum = -((n : ℝ) ^ 2) := hlog.symm
  have hmap :
      ((Polynomial.Chebyshev.T ℝ n).roots.map
        (fun r : ℝ ↦ 1 / (-1 - r))).sum =
        -((Polynomial.Chebyshev.T ℝ n).roots.map
          (fun r : ℝ ↦ 1 / (1 + r))).sum := by
    rw [← Multiset.sum_map_neg]
    apply congr_arg Multiset.sum
    apply Multiset.map_congr rfl
    intro r hr
    simp only [one_div]
    rw [show -1 - r = -(1 + r) by ring, inv_neg]
  rw [hmap] at hneg
  have := neg_inj.mp hneg
  simpa only [n] using this

private lemma chebyshevT_even_root_cosecant_sum (d : ℕ) :
    ((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
      (fun r : ℝ ↦ 1 / (1 - r ^ 2))).sum = ((2 * d : ℕ) : ℝ) ^ 2 := by
  have hplus :
      ((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
        (fun r : ℝ ↦ 1 / (1 - r))).sum = ((2 * d : ℕ) : ℝ) ^ 2 :=
    chebyshevT_root_sum_one (2 * d)
  have hminus := chebyshevT_even_root_sum_neg_one d
  calc
    ((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
        (fun r : ℝ ↦ 1 / (1 - r ^ 2))).sum =
        (1 / 2 : ℝ) *
          (((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
              (fun r : ℝ ↦ 1 / (1 - r))).sum +
            ((Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots.map
              (fun r : ℝ ↦ 1 / (1 + r))).sum) := by
      rw [← Multiset.sum_map_add, ← Multiset.sum_map_mul_left]
      apply congr_arg Multiset.sum
      apply Multiset.map_congr rfl
      intro r hr
      have hrOne : r ≠ 1 := by
        intro h
        subst r
        have hnot :
            (1 : ℝ) ∉ (Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).roots := by
          simp
        exact hnot hr
      have hrNegOne : r ≠ -1 := by
        intro h
        subst r
        have hroot := (Polynomial.mem_roots'
          (p := Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ))).mp hr
        have heval :
            (Polynomial.Chebyshev.T ℝ ((2 * d : ℕ) : ℤ)).eval (-1) = 0 := by
          simpa only [Polynomial.IsRoot] using hroot.2
        rw [Polynomial.Chebyshev.T_eval_neg_one] at heval
        have hpow : ((((2 * d : ℕ) : ℤ).negOnePow : ℤ)) = 1 := by
          have hu : (((2 * d : ℕ) : ℤ).negOnePow) = (1 : ℤˣ) := by
            apply Int.negOnePow_even
            exact ⟨(d : ℤ), by push_cast; ring⟩
          exact congr_arg Units.val hu
        rw [hpow] at heval
        norm_num at heval
      have hOneSub : 1 - r ≠ 0 := sub_ne_zero.mpr hrOne.symm
      have hOneAdd : 1 + r ≠ 0 := by
        intro h
        apply hrNegOne
        linarith
      have hSq : 1 - r ^ 2 ≠ 0 := by
        intro h
        have hrsq : r ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hrsq with h | h
        · exact hrOne h
        · exact hrNegOne h
      field_simp [hOneSub, hOneAdd, hSq]
      ring
    _ = ((2 * d : ℕ) : ℝ) ^ 2 := by rw [hplus, hminus]; ring

/-- The positive coefficients in the `2d`-point Riesz derivative formula have
total mass exactly `d`.
-/
theorem sum_riesz_midpoint_weights (d : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range (2 * d),
        1 / (4 * (d : ℝ) *
          Real.sin (((2 * (j : ℝ) + 1) * Real.pi) / (4 * (d : ℝ))) ^ 2) =
      (d : ℝ) := by
  let angle : ℕ → ℝ := fun j ↦
    ((2 * (j : ℝ) + 1) * Real.pi) / (4 * (d : ℝ))
  have hinj : Set.InjOn
      (fun j : ℕ ↦ Real.cos
        ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((2 * d : ℕ) : ℝ))))
      (Finset.range (2 * d)) := by
    have hnodup := Polynomial.Chebyshev.roots_T_real_nodup (2 * d)
    intro a ha b hb hab
    exact Multiset.inj_on_of_nodup_map hnodup a (by simpa using ha) b
      (by simpa using hb) hab
  have hroots := chebyshevT_even_root_cosecant_sum d
  rw [Polynomial.Chebyshev.roots_T_real] at hroots
  change (∑ r ∈ Finset.image
      (fun j : ℕ ↦ Real.cos
        ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((2 * d : ℕ) : ℝ))))
      (Finset.range (2 * d)), 1 / (1 - r ^ 2)) = ((2 * d : ℕ) : ℝ) ^ 2 at hroots
  rw [Finset.sum_image hinj] at hroots
  have hangle (j : ℕ) :
      ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((2 * d : ℕ) : ℝ))) = angle j := by
    dsimp [angle]
    push_cast
    ring
  have hcsc :
      (∑ j ∈ Finset.range (2 * d), 1 / Real.sin (angle j) ^ 2) =
        ((2 * d : ℕ) : ℝ) ^ 2 := by
    rw [← hroots]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hangle, Real.sin_sq]
  change (∑ j ∈ Finset.range (2 * d),
    1 / (4 * (d : ℝ) * Real.sin (angle j) ^ 2)) = (d : ℝ)
  calc
    (∑ j ∈ Finset.range (2 * d),
        1 / (4 * (d : ℝ) * Real.sin (angle j) ^ 2)) =
        (4 * (d : ℝ))⁻¹ *
          (∑ j ∈ Finset.range (2 * d), (Real.sin (angle j) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [one_div, mul_inv_rev]
      ring
    _ = (d : ℝ) := by
      rw [show (∑ j ∈ Finset.range (2 * d), (Real.sin (angle j) ^ 2)⁻¹) =
        ((2 * d : ℕ) : ℝ) ^ 2 by simpa only [one_div] using hcsc]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ChebyshevDerivative.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Elementary Chebyshev derivative control on `[-1, 1]`

This file proves the two elementary estimates needed when Chebyshev
polynomials are used as test polynomials.  The proof is deliberately direct:
the second-kind estimate comes from the trigonometric evaluation formula and
an induction for integer multiples of sine, including the endpoints where
division by `sin θ` is unavailable.  The first-kind derivative estimate then
follows from Mathlib's exact derivative identity.
-/

namespace ClassicalBound

noncomputable section

/-- The sine of a natural multiple is at most that multiple times the original sine.

This is the elementary triangle-inequality estimate obtained by induction from
the sine addition formula.  It is stated without any restriction on `θ`.
-/
lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc
        |Real.sin ((m : ℝ) * θ) * Real.cos θ +
            Real.cos ((m : ℝ) * θ) * Real.sin θ| ≤
            |Real.sin ((m : ℝ) * θ) * Real.cos θ| +
              |Real.cos ((m : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
        _ = |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| +
              |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by
                rw [abs_mul, abs_mul]
        _ ≤ ((m : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
              gcongr
              · exact Real.abs_cos_le_one θ
              · exact Real.abs_cos_le_one ((m : ℝ) * θ)
        _ = ((m : ℝ) + 1) * |Real.sin θ| := by ring

/-- On `[-1,1]`, the `k`-th Chebyshev polynomial of the second kind has
absolute value at most `k + 1`.

At interior points this is `U_k(cos θ) sin θ = sin((k+1)θ)` followed by
`abs_sin_nat_mul_le`.  If `sin θ = 0`, the point is an endpoint and the
explicit endpoint evaluations give equality in absolute value.
-/
theorem abs_eval_chebyshevU_le (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval x| ≤ (k : ℝ) + 1 := by
  let θ := Real.arccos x
  have hxcos : Real.cos θ = x := by
    exact Real.cos_arccos hx.1 hx.2
  by_cases hs : Real.sin θ = 0
  · have hx_sq : x ^ 2 = 1 := by
      calc
        x ^ 2 = Real.cos θ ^ 2 := by rw [hxcos]
        _ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases (sq_eq_one_iff.mp hx_sq) with rfl | rfl
    · rw [Polynomial.Chebyshev.U_eval_one]
      norm_num only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [abs_of_nonneg (by positivity)]
    · rw [Polynomial.Chebyshev.U_eval_neg_one, abs_mul]
      have hsign : |((((k : ℤ).negOnePow : ℤ) : ℝ))| = 1 := by
        rw [← Int.cast_abs, Int.abs_negOnePow]
        norm_num
      rw [hsign, one_mul]
      norm_num only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [abs_of_nonneg (by positivity)]
  · have htrig := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
    rw [hxcos] at htrig
    norm_num only [Int.cast_add, Int.cast_natCast, Int.cast_one] at htrig
    have hsin := abs_sin_nat_mul_le (k + 1) θ
    norm_num only [Nat.cast_add, Nat.cast_one] at hsin
    have hmul :
        |(Polynomial.Chebyshev.U ℝ k).eval x| * |Real.sin θ| ≤
          ((k : ℝ) + 1) * |Real.sin θ| := by
      rw [← abs_mul, htrig]
      exact hsin
    exact le_of_mul_le_mul_right hmul (abs_pos.mpr hs)

/-- On `[-1,1]`, the derivative of the `k`-th Chebyshev polynomial of the
first kind has absolute value at most `k²`.
-/
theorem abs_eval_derivative_chebyshevT_le (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ k).derivative.eval x| ≤ (k : ℝ) ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
      rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul,
        Polynomial.eval_intCast, abs_mul]
      rw [show (↑(k + 1) : ℤ) - 1 = (k : ℤ) by omega]
      norm_num only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      have hU := abs_eval_chebyshevU_le k hx
      calc
        ((k : ℝ) + 1) * |(Polynomial.Chebyshev.U ℝ k).eval x| ≤
            ((k : ℝ) + 1) * ((k : ℝ) + 1) := by
              gcongr
        _ = ((k : ℝ) + 1) ^ 2 := by ring

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/RieszInterpolation.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Finite Riesz interpolation for algebraic trigonometric polynomials

This file develops the exact midpoint Fourier calculation behind the sharp
weighted Bernstein inequality.  No analytic Bernstein inequality is assumed.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- The `j`-th midpoint angle in the `2d`-point Riesz formula. -/
def rieszAngle (d j : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (d : ℝ))

/-- Its point on the complex unit circle. -/
def rieszPhase (d j : ℕ) : ℂ :=
  Complex.exp ((rieszAngle d j : ℂ) * Complex.I)

/-- The primitive `2d`-th root which advances one midpoint to the next. -/
def rieszStep (d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (2 * (d : ℂ)))

private lemma rieszPhase_eq_first_mul_step_pow (d j : ℕ) (hd : 0 < d) :
    rieszPhase d j = rieszPhase d 0 * rieszStep d ^ j := by
  rw [rieszPhase, rieszPhase, rieszStep]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congr_arg Complex.exp
  dsimp [rieszAngle]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp [hdC]
  ring

private lemma rieszStep_isPrimitiveRoot (d : ℕ) (hd : 0 < d) :
    IsPrimitiveRoot (rieszStep d) (2 * d) := by
  unfold rieszStep
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    Complex.isPrimitiveRoot_exp (2 * d) (by omega)

private lemma rieszStep_pow_ne_one (d m : ℕ) (hd : 0 < d)
    (hm0 : 0 < m) (hm : m < 2 * d) :
    rieszStep d ^ m ≠ 1 := by
  intro h
  have hdiv := ((rieszStep_isPrimitiveRoot d hd).pow_eq_one_iff_dvd m).mp h
  exact (Nat.not_dvd_of_pos_of_lt hm0 hm) hdiv

private lemma sum_rieszStep_pow_eq_zero (d m : ℕ) (hd : 0 < d)
    (hm0 : 0 < m) (hm : m < 2 * d) :
    ∑ j ∈ Finset.range (2 * d), (rieszStep d ^ m) ^ j = 0 := by
  have hpow : (rieszStep d ^ m) ^ (2 * d) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul,
      (rieszStep_isPrimitiveRoot d hd).pow_eq_one, one_pow]
  have hgeom := geom_sum_mul (rieszStep d ^ m) (2 * d)
  rw [hpow, sub_self] at hgeom
  rcases mul_eq_zero.mp hgeom with hsum | hstep
  · exact hsum
  · exfalso
    exact (rieszStep_pow_ne_one d m hd hm0 hm) (sub_eq_zero.mp hstep)

/-- Nonconstant Fourier modes below frequency `2d` sum to zero on the
`2d` midpoint phases. -/
lemma sum_rieszPhase_pow_eq_zero (d m : ℕ) (hd : 0 < d)
    (hm0 : 0 < m) (hm : m < 2 * d) :
    ∑ j ∈ Finset.range (2 * d), rieszPhase d j ^ m = 0 := by
  calc
    (∑ j ∈ Finset.range (2 * d), rieszPhase d j ^ m) =
        ∑ j ∈ Finset.range (2 * d),
          rieszPhase d 0 ^ m * (rieszStep d ^ m) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [rieszPhase_eq_first_mul_step_pow d j hd, mul_pow]
      congr 1
      calc
        (rieszStep d ^ j) ^ m = rieszStep d ^ (j * m) := (pow_mul _ _ _).symm
        _ = rieszStep d ^ (m * j) := by rw [mul_comm]
        _ = (rieszStep d ^ m) ^ j := pow_mul _ _ _
    _ = rieszPhase d 0 ^ m *
        (∑ j ∈ Finset.range (2 * d), (rieszStep d ^ m) ^ j) := by
      rw [Finset.mul_sum]
    _ = 0 := by rw [sum_rieszStep_pow_eq_zero d m hd hm0 hm, mul_zero]

private lemma rieszPhase_pow_two_mul (d j : ℕ) (hd : 0 < d) :
    rieszPhase d j ^ (2 * d) = -1 := by
  rw [rieszPhase, ← Complex.exp_nat_mul]
  rw [show (((2 * d : ℕ) : ℂ)) * ((rieszAngle d j : ℂ) * Complex.I) =
      (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (Real.pi : ℂ) * Complex.I by
    dsimp [rieszAngle]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp [hdC]]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I, one_mul]

private lemma rieszPhase_ne_one (d j : ℕ) (hd : 0 < d) :
    rieszPhase d j ≠ 1 := by
  intro h
  have hp := rieszPhase_pow_two_mul d j hd
  rw [h, one_pow] at hp
  norm_num at hp

private lemma rieszPhase_ne_zero (d j : ℕ) : rieszPhase d j ≠ 0 := by
  exact Complex.exp_ne_zero ((rieszAngle d j : ℂ) * Complex.I)

private lemma rieszAngle_reflect (d j : ℕ) (hd : 0 < d) (hj : j < 2 * d) :
    rieszAngle d (2 * d - 1 - j) = 2 * Real.pi - rieszAngle d j := by
  dsimp [rieszAngle]
  have hdR : (d : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : j ≤ 2 * d - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * d)]
  push_cast
  field_simp [hdR]
  ring

private lemma rieszPhase_reflect (d j : ℕ) (hd : 0 < d) (hj : j < 2 * d) :
    rieszPhase d (2 * d - 1 - j) = (rieszPhase d j)⁻¹ := by
  rw [rieszPhase, rieszPhase, rieszAngle_reflect d j hd hj]
  rw [show (((2 * Real.pi - rieszAngle d j : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I -
        (rieszAngle d j : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]

private lemma sum_one_div_one_sub_rieszPhase (d : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range (2 * d), 1 / (1 - rieszPhase d j) = (d : ℂ) := by
  let S : ℂ := ∑ j ∈ Finset.range (2 * d), 1 / (1 - rieszPhase d j)
  have href := Finset.sum_range_reflect
    (fun j ↦ (1 / (1 - rieszPhase d j) : ℂ)) (2 * d)
  have hleft :
      (∑ j ∈ Finset.range (2 * d),
        1 / (1 - rieszPhase d (2 * d - 1 - j))) =
        ∑ j ∈ Finset.range (2 * d),
          (1 - 1 / (1 - rieszPhase d j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [rieszPhase_reflect d j hd hjlt]
    have hz0 := rieszPhase_ne_zero d j
    have hz1 := rieszPhase_ne_one d j hd
    have hden : 1 - rieszPhase d j ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hrev : -1 + rieszPhase d j ≠ 0 := by
      intro h
      apply hz1
      linear_combination h
    calc
      1 / (1 - (rieszPhase d j)⁻¹) =
          rieszPhase d j / (rieszPhase d j - 1) := by
        field_simp [hz0, hden, hrev]
      _ = 1 - 1 / (1 - rieszPhase d j) := by
        rw [show 1 - rieszPhase d j = -(rieszPhase d j - 1) by ring,
          one_div, inv_neg]
        have hzsub : rieszPhase d j - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have hzfrac :
            rieszPhase d j / (rieszPhase d j - 1) =
              1 + 1 / (rieszPhase d j - 1) := by
          calc
            rieszPhase d j / (rieszPhase d j - 1) =
                ((rieszPhase d j - 1) + 1) / (rieszPhase d j - 1) := by
              congr 1
              ring
            _ = 1 + 1 / (rieszPhase d j - 1) := by
              rw [add_div, div_self hzsub]
        simpa only [one_div, sub_neg_eq_add] using hzfrac
  rw [hleft] at href
  have hsumOne :
      (∑ j ∈ Finset.range (2 * d), (1 : ℂ)) = (2 * d : ℕ) := by simp
  simp only [Finset.sum_sub_distrib] at href
  rw [hsumOne] at href
  push_cast at href
  have htwo :
      (2 : ℂ) * (∑ j ∈ Finset.range (2 * d),
        1 / (1 - rieszPhase d j)) = 2 * (d : ℂ) := by
    linear_combination -href
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htwo

private lemma sum_phase_div_one_sub (d : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range (2 * d),
      rieszPhase d j / (1 - rieszPhase d j) = -(d : ℂ) := by
  calc
    (∑ j ∈ Finset.range (2 * d),
        rieszPhase d j / (1 - rieszPhase d j)) =
        ∑ j ∈ Finset.range (2 * d),
          (1 / (1 - rieszPhase d j) - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hz1 := rieszPhase_ne_one d j hd
      have hden : 1 - rieszPhase d j ≠ 0 := sub_ne_zero.mpr hz1.symm
      apply (div_eq_iff hden).2
      field_simp [hden]
      ring
    _ = -(d : ℂ) := by
      rw [Finset.sum_sub_distrib, sum_one_div_one_sub_rieszPhase d hd]
      simp
      ring

private lemma sum_phase_pow_div_one_sub (d m : ℕ) (hd : 0 < d)
    (hm0 : 1 ≤ m) (hmN : m ≤ 2 * d) :
    ∑ j ∈ Finset.range (2 * d),
      rieszPhase d j ^ m / (1 - rieszPhase d j) = -(d : ℂ) := by
  induction m, hm0 using Nat.le_induction with
  | base => simpa using sum_phase_div_one_sub d hd
  | succ m hm1 ih =>
      have hmLt : m < 2 * d := by omega
      calc
        (∑ j ∈ Finset.range (2 * d),
            rieszPhase d j ^ (m + 1) / (1 - rieszPhase d j)) =
            ∑ j ∈ Finset.range (2 * d),
              (rieszPhase d j ^ m / (1 - rieszPhase d j) -
                rieszPhase d j ^ m) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hz1 := rieszPhase_ne_one d j hd
          have hden : 1 - rieszPhase d j ≠ 0 := sub_ne_zero.mpr hz1.symm
          rw [pow_succ]
          field_simp [hden]
          ring
        _ = (∑ j ∈ Finset.range (2 * d),
              rieszPhase d j ^ m / (1 - rieszPhase d j)) -
            (∑ j ∈ Finset.range (2 * d), rieszPhase d j ^ m) := by
          rw [Finset.sum_sub_distrib]
        _ = -(d : ℂ) := by
          rw [ih (by omega), sum_rieszPhase_pow_eq_zero d m hd hm1 hmLt, sub_zero]

/-- The rational root moments appearing in the Riesz coefficients. -/
def rieszRootMoment (d m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2 * d),
    rieszPhase d j ^ m / (1 - rieszPhase d j) ^ 2

private lemma rieszRootMoment_succ_sub (d m : ℕ) (hd : 0 < d)
    (hm0 : 1 ≤ m) (hmN : m ≤ 2 * d) :
    rieszRootMoment d (m + 1) - rieszRootMoment d m = (d : ℂ) := by
  rw [rieszRootMoment, rieszRootMoment, ← Finset.sum_sub_distrib]
  calc
    (∑ j ∈ Finset.range (2 * d),
        (rieszPhase d j ^ (m + 1) / (1 - rieszPhase d j) ^ 2 -
          rieszPhase d j ^ m / (1 - rieszPhase d j) ^ 2)) =
        -(∑ j ∈ Finset.range (2 * d),
          rieszPhase d j ^ m / (1 - rieszPhase d j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hz1 := rieszPhase_ne_one d j hd
      have hden : 1 - rieszPhase d j ≠ 0 := sub_ne_zero.mpr hz1.symm
      rw [pow_succ]
      field_simp [hden]
      ring
    _ = (d : ℂ) := by rw [sum_phase_pow_div_one_sub d m hd hm0 hmN, neg_neg]

private lemma reflected_rootMoment_center_term (d j : ℕ) (hd : 0 < d) :
    (rieszPhase d j)⁻¹ ^ (d + 1) /
        (1 - (rieszPhase d j)⁻¹) ^ 2 =
      -(rieszPhase d j ^ (d + 1) / (1 - rieszPhase d j) ^ 2) := by
  let z := rieszPhase d j
  have hz0 : z ≠ 0 := rieszPhase_ne_zero d j
  have hz1 : z ≠ 1 := rieszPhase_ne_one d j hd
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hzpow : z ^ (2 * d) = -1 := rieszPhase_pow_two_mul d j hd
  have hmiddle : z ^ (d + 1) * z ^ (d - 1) = -1 := by
    rw [← pow_add]
    rw [show d + 1 + (d - 1) = 2 * d by omega]
    exact hzpow
  have hpowrel : z ^ 2 * (1 / z) ^ (d + 1) = -z ^ (d + 1) := by
    have hsquare : z ^ (d + 1) * z ^ (d + 1) = -z ^ 2 := by
      have hpower : z ^ (d + 1) = z ^ (d - 1) * z ^ 2 := by
        rw [← pow_add]
        rw [show d - 1 + 2 = d + 1 by
          calc
            d - 1 + 2 = (d - 1 + 1) + 1 := by omega
            _ = d + 1 := by rw [Nat.sub_add_cancel (by omega)]]
      calc
        z ^ (d + 1) * z ^ (d + 1) =
            (z ^ (d + 1) * z ^ (d - 1)) * z ^ 2 := by
          rw [hpower, mul_assoc]
          ring
        _ = -z ^ 2 := by rw [hmiddle, neg_one_mul]
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (div_eq_iff (pow_ne_zero _ hz0)).2
    rw [neg_mul, hsquare]
    ring
  dsimp only [z] at hz0 hz1 hden hzpow hmiddle ⊢
  field_simp [hz0, hden]
  rw [show (1 - rieszPhase d j) ^ 2 = (rieszPhase d j - 1) ^ 2 by ring]
  field_simp [sub_ne_zero.mpr hz1]
  exact hpowrel

private lemma rieszRootMoment_center (d : ℕ) (hd : 0 < d) :
    rieszRootMoment d (d + 1) = 0 := by
  have href := Finset.sum_range_reflect
    (fun j ↦ rieszPhase d j ^ (d + 1) / (1 - rieszPhase d j) ^ 2) (2 * d)
  have hleft :
      (∑ j ∈ Finset.range (2 * d),
        rieszPhase d (2 * d - 1 - j) ^ (d + 1) /
          (1 - rieszPhase d (2 * d - 1 - j)) ^ 2) =
        -(∑ j ∈ Finset.range (2 * d),
          rieszPhase d j ^ (d + 1) / (1 - rieszPhase d j) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rieszPhase_reflect d j hd (Finset.mem_range.mp hj)]
    exact reflected_rootMoment_center_term d j hd
  rw [hleft] at href
  rw [rieszRootMoment]
  have htwo :
      (2 : ℂ) * (∑ j ∈ Finset.range (2 * d),
        rieszPhase d j ^ (d + 1) / (1 - rieszPhase d j) ^ 2) = 0 := by
    linear_combination -href
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

lemma rieszRootMoment_center_add (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    rieszRootMoment d (d + 1 + k) = (d : ℂ) * k := by
  induction k with
  | zero => simpa using rieszRootMoment_center d hd
  | succ k ih =>
      have hkLt : k < d := by omega
      have hstep := rieszRootMoment_succ_sub d (d + 1 + k) hd
        (by omega : 1 ≤ d + 1 + k) (by omega : d + 1 + k ≤ 2 * d)
      rw [show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega]
      rw [sub_eq_iff_eq_add] at hstep
      rw [hstep, ih (by omega)]
      push_cast
      ring

/-- The signed coefficient in the finite Riesz derivative formula. -/
def rieszSignedWeight (d j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j /
    (4 * (d : ℝ) * Real.sin (rieszAngle d j / 2) ^ 2)

private lemma rieszPhase_pow_d (d j : ℕ) (hd : 0 < d) :
    rieszPhase d j ^ d = Complex.I * ((-1 : ℝ) ^ j : ℂ) := by
  rw [rieszPhase, ← Complex.exp_nat_mul]
  rw [show (d : ℂ) * ((rieszAngle d j : ℂ) * Complex.I) =
      (j : ℂ) * ((Real.pi : ℂ) * Complex.I) +
        (Real.pi : ℂ) / 2 * Complex.I by
    dsimp [rieszAngle]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp [hdC]]
  rw [Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  push_cast
  ring

private lemma one_sub_rieszPhase_sq (d j : ℕ) :
    (1 - rieszPhase d j) ^ 2 =
      -4 * rieszPhase d j * (Real.sin (rieszAngle d j / 2) : ℂ) ^ 2 := by
  let u : ℂ := Complex.exp (((rieszAngle d j / 2 : ℝ) : ℂ) * Complex.I)
  have hu_sq : u ^ 2 = rieszPhase d j := by
    dsimp only [u]
    rw [rieszPhase, ← Complex.exp_nat_mul]
    apply congr_arg Complex.exp
    push_cast
    ring
  have hu_euler :
      u = (Real.cos (rieszAngle d j / 2) : ℂ) +
        (Real.sin (rieszAngle d j / 2) : ℂ) * Complex.I := by
    dsimp only [u]
    rw [Complex.exp_mul_I]
    simp
  have htrig := Real.sin_sq_add_cos_sq (rieszAngle d j / 2)
  have htrigC :
      (Real.sin (rieszAngle d j / 2) : ℂ) ^ 2 +
        (Real.cos (rieszAngle d j / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast htrig
  have hone :
      1 - u ^ 2 = -2 * Complex.I * u *
        (Real.sin (rieszAngle d j / 2) : ℂ) := by
    rw [hu_euler]
    ring_nf
    rw [Complex.I_sq]
    ring_nf at htrigC ⊢
    have hcos :
        (Real.cos (rieszAngle d j * (1 / 2)) : ℂ) ^ 2 =
          1 - (Real.sin (rieszAngle d j * (1 / 2)) : ℂ) ^ 2 := by
      linear_combination htrigC
    rw [hcos]
    ring
  rw [← hu_sq, hone]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma rieszSignedWeight_cast (d j : ℕ) (hd : 0 < d) :
    (rieszSignedWeight d j : ℂ) =
      Complex.I / (d : ℂ) *
        (rieszPhase d j ^ (d + 1) / (1 - rieszPhase d j) ^ 2) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz0 := rieszPhase_ne_zero d j
  have hz1 := rieszPhase_ne_one d j hd
  have hden : (1 - rieszPhase d j) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz1.symm)
  have hsin : (Real.sin (rieszAngle d j / 2) : ℂ) ^ 2 ≠ 0 := by
    intro h
    have hsquare := one_sub_rieszPhase_sq d j
    rw [h, mul_zero] at hsquare
    exact hden (hsquare.trans (by norm_num))
  rw [rieszSignedWeight]
  push_cast
  rw [show rieszPhase d j ^ (d + 1) =
    rieszPhase d j ^ d * rieszPhase d j by rw [pow_succ]]
  rw [rieszPhase_pow_d d j hd, one_sub_rieszPhase_sq]
  field_simp [hdC, hz0, hden, hsin]
  rw [Complex.I_sq]
  push_cast
  ring

/-- Complex Fourier moment of the signed Riesz weights. -/
lemma sum_rieszSignedWeight_mul_phase_pow (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    ∑ j ∈ Finset.range (2 * d),
      (rieszSignedWeight d j : ℂ) * rieszPhase d j ^ k =
        Complex.I * (k : ℂ) := by
  calc
    (∑ j ∈ Finset.range (2 * d),
        (rieszSignedWeight d j : ℂ) * rieszPhase d j ^ k) =
        Complex.I / (d : ℂ) * rieszRootMoment d (d + 1 + k) := by
      rw [rieszRootMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [rieszSignedWeight_cast d j hd]
      rw [pow_add]
      ring
    _ = Complex.I * (k : ℂ) := by
      rw [rieszRootMoment_center_add d k hd hk]
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp [hdC]

/-- Cosine moment of the signed weights. -/
lemma sum_rieszSignedWeight_mul_cos (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    ∑ j ∈ Finset.range (2 * d),
      rieszSignedWeight d j * Real.cos ((k : ℝ) * rieszAngle d j) = 0 := by
  have h := congr_arg Complex.re (sum_rieszSignedWeight_mul_phase_pow d k hd hk)
  rw [Complex.re_sum] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.I_re, Complex.I_im, one_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [rieszPhase, ← Complex.exp_nat_mul]
  rw [show (k : ℂ) * ((rieszAngle d j : ℂ) * Complex.I) =
    (((k : ℝ) * rieszAngle d j : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  simp

/-- Sine moment of the signed weights. -/
lemma sum_rieszSignedWeight_mul_sin (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    ∑ j ∈ Finset.range (2 * d),
      rieszSignedWeight d j * Real.sin ((k : ℝ) * rieszAngle d j) = (k : ℝ) := by
  have h := congr_arg Complex.im (sum_rieszSignedWeight_mul_phase_pow d k hd hk)
  rw [Complex.im_sum] at h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.I_re, Complex.I_im, one_mul] at h
  calc
    (∑ j ∈ Finset.range (2 * d),
        rieszSignedWeight d j * Real.sin ((k : ℝ) * rieszAngle d j)) =
        ∑ j ∈ Finset.range (2 * d),
          ((rieszSignedWeight d j : ℂ) * rieszPhase d j ^ k).im := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [rieszPhase, ← Complex.exp_nat_mul]
      rw [show (k : ℂ) * ((rieszAngle d j : ℂ) * Complex.I) =
        (((k : ℝ) * rieszAngle d j : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [Complex.exp_ofReal_mul_I_im]
    _ = (k : ℝ) := by simpa using h

/-- Exact Riesz formula for one cosine mode. -/
lemma sum_rieszSignedWeight_mul_cos_add (d k : ℕ) (hd : 0 < d) (hk : k ≤ d)
    (θ : ℝ) :
    ∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
      Real.cos ((k : ℝ) * (θ + rieszAngle d j)) =
        -(k : ℝ) * Real.sin ((k : ℝ) * θ) := by
  simp_rw [mul_add, Real.cos_add, mul_sub]
  rw [Finset.sum_sub_distrib]
  calc
    (∑ x ∈ Finset.range (2 * d),
        rieszSignedWeight d x *
          (Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * rieszAngle d x))) -
        ∑ x ∈ Finset.range (2 * d),
          rieszSignedWeight d x *
            (Real.sin ((k : ℝ) * θ) * Real.sin ((k : ℝ) * rieszAngle d x)) =
      Real.cos ((k : ℝ) * θ) *
          (∑ x ∈ Finset.range (2 * d),
            rieszSignedWeight d x * Real.cos ((k : ℝ) * rieszAngle d x)) -
        Real.sin ((k : ℝ) * θ) *
          (∑ x ∈ Finset.range (2 * d),
            rieszSignedWeight d x * Real.sin ((k : ℝ) * rieszAngle d x)) := by
        congr 1 <;> rw [Finset.mul_sum] <;>
          apply Finset.sum_congr rfl <;> intro j hj <;> ring
    _ = -(k : ℝ) * Real.sin ((k : ℝ) * θ) := by
      rw [sum_rieszSignedWeight_mul_cos d k hd hk,
        sum_rieszSignedWeight_mul_sin d k hd hk]
      ring

/-- The exact Riesz derivative formula on a Chebyshev basis vector. -/
lemma riesz_formula_chebyshevT (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) (θ : ℝ) :
    -Real.sin θ *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).derivative.eval (Real.cos θ) =
      ∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
          (Real.cos (θ + rieszAngle d j)) := by
  simp_rw [Polynomial.Chebyshev.T_real_cos]
  norm_num only [Int.cast_natCast]
  rw [sum_rieszSignedWeight_mul_cos_add d k hd hk]
  cases k with
  | zero => simp
  | succ k =>
      rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul,
        Polynomial.eval_intCast]
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
      have hU := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
      norm_num only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hU ⊢
      rw [← hU]
      push_cast
      ring

private def HasRieszFormula (d : ℕ) (p : ℝ[X]) : Prop :=
  ∀ θ : ℝ,
    -Real.sin θ * p.derivative.eval (Real.cos θ) =
      ∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
        p.eval (Real.cos (θ + rieszAngle d j))

private lemma hasRieszFormula_zero (d : ℕ) : HasRieszFormula d (0 : ℝ[X]) := by
  intro θ
  simp

private lemma HasRieszFormula.add {d : ℕ} {p q : ℝ[X]}
    (hp : HasRieszFormula d p) (hq : HasRieszFormula d q) :
    HasRieszFormula d (p + q) := by
  intro θ
  simp only [HasRieszFormula] at hp hq ⊢
  simp only [Polynomial.derivative_add, Polynomial.eval_add, mul_add,
    Finset.sum_add_distrib]
  rw [← hp θ, ← hq θ]

private lemma HasRieszFormula.C_mul {d : ℕ} {p : ℝ[X]}
    (hp : HasRieszFormula d p) (c : ℝ) :
    HasRieszFormula d (Polynomial.C c * p) := by
  intro θ
  simp only [HasRieszFormula] at hp ⊢
  rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul]
  simp_rw [Polynomial.eval_C_mul]
  calc
    -Real.sin θ * (c * p.derivative.eval (Real.cos θ)) =
        c * (-Real.sin θ * p.derivative.eval (Real.cos θ)) := by ring
    _ = c * (∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
        p.eval (Real.cos (θ + rieszAngle d j))) := by rw [hp θ]
    _ = ∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
        (c * p.eval (Real.cos (θ + rieszAngle d j))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

private lemma hasRieszFormula_chebyshevT (d k : ℕ) (hd : 0 < d) (hk : k ≤ d) :
    HasRieszFormula d (Polynomial.Chebyshev.T ℝ (k : ℤ)) :=
  riesz_formula_chebyshevT d k hd hk

/-- Exact finite Riesz interpolation formula for every real polynomial of
degree at most `d`. -/
theorem riesz_derivative_formula (d : ℕ) (hd : 0 < d) (p : ℝ[X])
    (hdeg : p.natDegree ≤ d) (θ : ℝ) :
    -Real.sin θ * p.derivative.eval (Real.cos θ) =
      ∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
        p.eval (Real.cos (θ + rieszAngle d j)) := by
  have hall : ∀ q : ℝ[X], q.natDegree ≤ d → HasRieszFormula d q := by
    intro q hqd
    induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
    | h n ih =>
        by_cases hq0 : q = 0
        · simpa [hq0] using hasRieszFormula_zero d
        let Tn : ℝ[X] := Polynomial.Chebyshev.T ℝ (n : ℤ)
        have hTdeg : Tn.natDegree = n := by
          simp [Tn]
        have hTlc : Tn.leadingCoeff ≠ 0 := by
          rw [Polynomial.Chebyshev.leadingCoeff_T]
          norm_num only [Int.natAbs_natCast]
          positivity
        let c : ℝ := q.leadingCoeff / Tn.leadingCoeff
        have hc : c ≠ 0 := by
          dsimp [c]
          exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) hTlc
        let head : ℝ[X] := Polynomial.C c * Tn
        have hhead_degree : q.degree = head.degree := by
          dsimp [head]
          rw [Polynomial.degree_C_mul hc]
          rw [Polynomial.degree_eq_natDegree hq0, hn, ← hTdeg]
          exact (Polynomial.degree_eq_natDegree (by
            dsimp [Tn]
            exact Polynomial.Chebyshev.T_ne_zero (R := ℝ) (n : ℤ))).symm
        have hhead_lc : q.leadingCoeff = head.leadingCoeff := by
          dsimp [head, c]
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          field_simp [hTlc]
        let tail : ℝ[X] := q - head
        have htail_degree : tail.degree < q.degree := by
          exact Polynomial.degree_sub_lt_left hhead_degree hq0 hhead_lc
        have hhead_formula : HasRieszFormula d head := by
          dsimp [head]
          exact (hasRieszFormula_chebyshevT d n hd (by omega)).C_mul c
        have htail_formula : HasRieszFormula d tail := by
          by_cases htail0 : tail = 0
          · simpa [htail0] using hasRieszFormula_zero d
          have htail_nat : tail.natDegree < n := by
            rw [Polynomial.degree_eq_natDegree htail0,
              Polynomial.degree_eq_natDegree hq0, hn] at htail_degree
            exact_mod_cast htail_degree
          exact ih tail.natDegree htail_nat tail (by omega) rfl
        have hqeq : q = tail + head := by
          dsimp [tail]
          abel
        rw [hqeq]
        exact htail_formula.add hhead_formula
  exact hall p hdeg θ

/-- The signed coefficients in the exact formula have total absolute mass `d`. -/
theorem sum_abs_rieszSignedWeight (d : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range (2 * d), |rieszSignedWeight d j| = (d : ℝ) := by
  rw [← sum_riesz_midpoint_weights d hd]
  apply Finset.sum_congr rfl
  intro j hj
  rw [rieszSignedWeight, abs_div]
  have hden : 0 ≤
      4 * (d : ℝ) * Real.sin (rieszAngle d j / 2) ^ 2 := by positivity
  rw [abs_of_nonneg hden]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_div]
  congr 2
  dsimp [rieszAngle]
  have hdR : (d : ℝ) ≠ 0 := by positivity
  field_simp [hdR]
  ring_nf

/-- Sharp weighted Bernstein inequality obtained directly from the finite
Riesz formula. -/
theorem weighted_bernstein_of_pos (d : ℕ) (hd : 0 < d) (p : ℝ[X])
    (hdeg : p.natDegree ≤ d) (M : ℝ)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - x ^ 2) * |p.derivative.eval x| ≤ (d : ℝ) * M := by
  let θ := Real.arccos x
  have hcos : Real.cos θ = x := by
    dsimp [θ]
    exact Real.cos_arccos hx.1 hx.2
  have hformula := riesz_derivative_formula d hd p hdeg θ
  rw [hcos] at hformula
  have habs := congr_arg abs hformula
  simp only [abs_mul, abs_neg] at habs
  have hsin : Real.sin θ = Real.sqrt (1 - x ^ 2) := by
    dsimp [θ]
    exact Real.sin_arccos x
  rw [hsin, abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  calc
    Real.sqrt (1 - x ^ 2) * |p.derivative.eval x| =
        |∑ j ∈ Finset.range (2 * d), rieszSignedWeight d j *
          p.eval (Real.cos (θ + rieszAngle d j))| := habs
    _ ≤ ∑ j ∈ Finset.range (2 * d),
        |rieszSignedWeight d j *
          p.eval (Real.cos (θ + rieszAngle d j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * d), |rieszSignedWeight d j| * M := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      gcongr
      exact hbound _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    _ = (d : ℝ) * M := by
      rw [← Finset.sum_mul, sum_abs_rieszSignedWeight d hd]

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ChebyshevExpansion.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Bounded Chebyshev expansions and cubic derivative control

This file records a transparent finite interface for the missing coefficient
estimate in the classical argument.  Once a degree-`d` polynomial is given
an exact first-kind Chebyshev expansion whose coefficients are bounded by
`2 M`, the already checked estimate `|T_k'| ≤ k²` gives the cubic derivative
bound by summing the first `d` squares.

Existence of such a bounded expansion is not asserted here.  Nor is the
root-weighted Bernstein inequality used in the final optional bridge.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- A degree-at-most-`d` polynomial together with an exact Chebyshev
expansion and the uniform coefficient estimate `|c_k| ≤ 2 M`.

The zeroth coefficient could be bounded more sharply, but its derivative is
zero, so the uniform bound is exactly sufficient for the argument below. -/
def BoundedChebyshevExpansion (d : ℕ) (p : ℝ[X]) (M : ℝ) : Prop :=
  p.natDegree ≤ d ∧
    ∃ c : Fin (d + 1) → ℝ,
      p = ∑ k : Fin (d + 1),
        Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ (k.val : ℤ) ∧
      ∀ k : Fin (d + 1), |c k| ≤ 2 * M

/-- Exact real sum of the squares `0² + ... + d²`. -/
lemma sum_fin_cast_sq (d : ℕ) :
    (∑ k : Fin (d + 1), (k.val : ℝ) ^ 2) =
      (d : ℝ) * ((d + 1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / 6 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      push_cast
      ring

/-- A concrete bounded Chebyshev expansion gives the cubic derivative
estimate on the entire source interval. -/
theorem abs_derivative_le_cubic_of_boundedChebyshevExpansion
    {d : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hexp : BoundedChebyshevExpansion d p M) :
    |p.derivative.eval x| ≤
      M * (d : ℝ) * ((d + 1 : ℕ) : ℝ) *
        ((2 * d + 1 : ℕ) : ℝ) / 3 := by
  rcases hexp.2 with ⟨c, hp, hc⟩
  rw [hp]
  simp only [Polynomial.derivative_sum, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  calc
    |∑ k : Fin (d + 1),
        c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).derivative.eval x| ≤
        ∑ k : Fin (d + 1),
          |c k *
            (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).derivative.eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (d + 1),
        |c k| *
          |(Polynomial.Chebyshev.T ℝ (k.val : ℤ)).derivative.eval x| := by
      simp only [abs_mul]
    _ ≤ ∑ k : Fin (d + 1), (2 * M) * (k.val : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul (hc k)
        (abs_eval_derivative_chebyshevT_le k.val hx)
        (abs_nonneg _) (by positivity)
    _ = (2 * M) * ∑ k : Fin (d + 1), (k.val : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
    _ = M * (d : ℝ) * ((d + 1 : ℕ) : ℝ) *
        ((2 * d + 1 : ℕ) : ℝ) / 3 := by
      rw [sum_fin_cast_sq]
      ring

/-- The exact cubic-Chebyshev floor converts the cubic derivative estimate
into the endpoint branch of the clipped Bernstein bound. -/
lemma cubicChebyshevFloor_mul_abs_derivative_le_degree_mul
    {d : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hcubic : |p.derivative.eval x| ≤
      M * (d : ℝ) * ((d + 1 : ℕ) : ℝ) *
        ((2 * d + 1 : ℕ) : ℝ) / 3) :
    cubicChebyshevFloor d * |p.derivative.eval x| ≤ (d : ℝ) * M := by
  calc
    cubicChebyshevFloor d * |p.derivative.eval x| ≤
        cubicChebyshevFloor d *
          (M * (d : ℝ) * ((d + 1 : ℕ) : ℝ) *
            ((2 * d + 1 : ℕ) : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hcubic (cubicChebyshevFloor_nonneg d)
    _ = M * (cubicChebyshevFloor d *
        ((d : ℝ) * ((d + 1 : ℕ) : ℝ) *
          ((2 * d + 1 : ℕ) : ℝ) / 3)) := by ring
    _ = M * (d : ℝ) := by
      rw [cubicChebyshevFloor_mul_cubicDerivativeFactor]
    _ = (d : ℝ) * M := by ring

/-- A bounded expansion supplies the floor branch directly. -/
theorem cubicChebyshevFloor_mul_abs_derivative_le_of_boundedExpansion
    {d : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hexp : BoundedChebyshevExpansion d p M) :
    cubicChebyshevFloor d * |p.derivative.eval x| ≤ (d : ℝ) * M :=
  cubicChebyshevFloor_mul_abs_derivative_le_degree_mul
    (abs_derivative_le_cubic_of_boundedChebyshevExpansion hM hx hexp)

/-- The other, genuinely sharp branch required at an individual point. -/
def RootWeightedBernsteinAt (d : ℕ) (p : ℝ[X]) (x M : ℝ) : Prop :=
  Real.sqrt (1 - x ^ 2) * |p.derivative.eval x| ≤ (d : ℝ) * M

/-- If the bounded expansion and the root-weighted inequality are both
provided, the two branches combine into the existing transparent clipped
Bernstein interface.  Neither input is asserted to exist. -/
theorem pointwiseClippedBernsteinAt_of_boundedExpansion_of_rootWeighted
    {d : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hM : 0 ≤ M) (hexp : BoundedChebyshevExpansion d p M)
    (hroot : RootWeightedBernsteinAt d p x M) :
    PointwiseClippedBernsteinAt d p x M := by
  intro hd hpdeg hx hsup
  rw [clippedArcsineScale,
    max_mul_of_nonneg _ _ (abs_nonneg (p.derivative.eval x))]
  apply max_le
  · exact hroot
  · exact cubicChebyshevFloor_mul_abs_derivative_le_of_boundedExpansion
      hM hx hexp

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/ChebyshevDCT.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Bounded Chebyshev expansions from explicit orthogonality

This file proves the analytic input left transparent in
`ChebyshevExpansion.lean`.  The construction first uses the triangular
leading-coefficient structure of the first-kind Chebyshev polynomials to
obtain a finite exact expansion.  Continuous cosine orthogonality on
`[0, π]` then identifies each nonconstant coefficient with its explicit
Fourier--Chebyshev integral, giving the uniform bound `|c_k| ≤ 2 M`.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- Purely algebraic triangularity: every polynomial of natural degree at
most `d` has an exact expansion in `T_0, ..., T_d`. -/
private theorem exists_chebyshevExpansionOfNatDegreeLE (d : ℕ) (p : ℝ[X])
    (hpdeg : p.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → ℝ,
      p = ∑ k : Fin (d + 1),
        Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ (k.val : ℤ) := by
  induction d generalizing p with
  | zero =>
      refine ⟨fun _ ↦ p.coeff 0, ?_⟩
      rw [show p = Polynomial.C (p.coeff 0) from
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hpdeg)]
      simp
  | succ d ih =>
      let Ttop : ℝ[X] := Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)
      let top : ℝ := p.coeff (d + 1) / Ttop.leadingCoeff
      let q : ℝ[X] := p - Polynomial.C top * Ttop
      have hTdeg : Ttop.natDegree = d + 1 := by
        dsimp only [Ttop]
        rw [Polynomial.Chebyshev.natDegree_T]
        omega
      have hTlead : Ttop.leadingCoeff = (2 : ℝ) ^ d := by
        dsimp only [Ttop]
        rw [Polynomial.Chebyshev.leadingCoeff_T]
        congr 1
      have hTleadne : Ttop.leadingCoeff ≠ 0 := by
        rw [hTlead]
        positivity
      have hqdeg : q.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_cases htopN : N = d + 1
        · subst N
          dsimp only [q]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rw [show Ttop.coeff (d + 1) = Ttop.leadingCoeff by
            rw [Polynomial.leadingCoeff, hTdeg]]
          dsimp only [top]
          field_simp
          ring
        · have hNd : d + 1 < N := by omega
          have hpzero : p.coeff N = 0 :=
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hpdeg) N (by omega)
          have hTzero : Ttop.coeff N = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hTdeg ▸ hNd)
          simp [q, hpzero, hTzero]
      obtain ⟨c, hc⟩ := ih q hqdeg
      let c' : Fin (d + 2) → ℝ := Fin.lastCases top c
      refine ⟨c', ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hbelow :
          (∑ k : Fin (d + 1),
              Polynomial.C (c' k.castSucc) *
                Polynomial.Chebyshev.T ℝ (k.castSucc.val : ℤ)) = q := by
        simpa only [c', Fin.lastCases_castSucc, Fin.val_castSucc] using hc.symm
      rw [hbelow]
      simp only [c', Fin.lastCases_last, Fin.val_last]
      dsimp only [q, top, Ttop]
      ring

/-- Every nonzero integral frequency has zero cosine average on `[0, π]`. -/
private lemma integral_cos_int_mul_eq_zero (m : ℤ) (hm : m ≠ 0) :
    (∫ θ : ℝ in 0..Real.pi, Real.cos ((m : ℝ) * θ)) = 0 := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (m : ℝ)
  rw [integral_cos] at h
  simp only [mul_zero, Real.sin_zero, sub_zero] at h
  rw [show (m : ℝ) * Real.pi = (m : ℤ) * Real.pi by rfl,
    Real.sin_int_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hm)

/-- Product-to-sum under the interval integral. -/
private lemma two_mul_integral_cos_mul_cos (j k : ℕ) :
    2 * (∫ θ : ℝ in 0..Real.pi,
      Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      (∫ θ : ℝ in 0..Real.pi,
        Real.cos ((((j : ℤ) - (k : ℤ)) : ℝ) * θ)) +
      ∫ θ : ℝ in 0..Real.pi,
        Real.cos ((((j : ℤ) + (k : ℤ)) : ℝ) * θ) := by
  let f : ℝ → ℝ := fun θ ↦
    Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)
  let g : ℝ → ℝ := fun θ ↦
    Real.cos ((((j : ℤ) - (k : ℤ)) : ℝ) * θ)
  let h : ℝ → ℝ := fun θ ↦
    Real.cos ((((j : ℤ) + (k : ℤ)) : ℝ) * θ)
  have hg : Continuous g :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hh : Continuous h :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  calc
    2 * (∫ θ : ℝ in 0..Real.pi, f θ) =
        ∫ θ : ℝ in 0..Real.pi, 2 * f θ := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ θ : ℝ in 0..Real.pi, (g θ + h θ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only [f, g, h]
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul,
        add_mul, mul_assoc] using
        Real.two_mul_cos_mul_cos ((j : ℝ) * θ) ((k : ℝ) * θ)
    _ = (∫ θ : ℝ in 0..Real.pi, g θ) +
        ∫ θ : ℝ in 0..Real.pi, h θ := by
      rw [intervalIntegral.integral_add (hg.intervalIntegrable 0 Real.pi)
        (hh.intervalIntegrable 0 Real.pi)]

/-- Exact continuous cosine orthogonality on `[0, π]`. -/
private lemma integral_cos_mul_cos (j k : ℕ) :
    (∫ θ : ℝ in 0..Real.pi,
      Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      if j = k then (if j = 0 then Real.pi else Real.pi / 2) else 0 := by
  by_cases hjk : j = k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hj : j = 0
    · subst j
      simp
    · rw [ite_eq_right hj]
      have h := two_mul_integral_cos_mul_cos j j
      push_cast at h
      have hsum : (j : ℤ) + (j : ℤ) ≠ 0 := by omega
      have hsumzero := integral_cos_int_mul_eq_zero ((j : ℤ) + (j : ℤ)) hsum
      simp only [Int.cast_add, Int.cast_natCast] at hsumzero
      rw [hsumzero] at h
      simp only [sub_self, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        ] at h
      linarith
  · rw [ite_eq_right hjk]
    have hdiff : (j : ℤ) - (k : ℤ) ≠ 0 := by
      exact sub_ne_zero.mpr (Int.ofNat_injective.ne hjk)
    have hsum : (j : ℤ) + (k : ℤ) ≠ 0 := by
      intro hzero
      have : j = 0 ∧ k = 0 := by omega
      exact hjk (this.1.trans this.2.symm)
    have h := two_mul_integral_cos_mul_cos j k
    push_cast at h
    have hdiffzero := integral_cos_int_mul_eq_zero ((j : ℤ) - (k : ℤ)) hdiff
    have hsumzero := integral_cos_int_mul_eq_zero ((j : ℤ) + (k : ℤ)) hsum
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hdiffzero hsumzero
    rw [hdiffzero, hsumzero] at h
    linarith

/-- Integrating an exact Chebyshev expansion against one cosine reduces to
the finite cosine Gram matrix. -/
private lemma integral_eval_cos_mul_cos_eq_sum {d : ℕ} {p : ℝ[X]}
    (c : Fin (d + 1) → ℝ)
    (hp : p = ∑ j : Fin (d + 1),
      Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j.val : ℤ))
    (k : Fin (d + 1)) :
    (∫ θ : ℝ in 0..Real.pi,
      p.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ)) =
      ∑ j : Fin (d + 1), c j *
        (∫ θ : ℝ in 0..Real.pi,
          Real.cos ((j.val : ℝ) * θ) *
            Real.cos ((k.val : ℝ) * θ)) := by
  have heval (θ : ℝ) :
      p.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ) =
        ∑ j : Fin (d + 1), c j *
          (Real.cos ((j.val : ℝ) * θ) *
            Real.cos ((k.val : ℝ) * θ)) := by
    rw [hp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∫ θ : ℝ in 0..Real.pi,
        p.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ)) =
        ∫ θ : ℝ in 0..Real.pi,
          ∑ j : Fin (d + 1), c j *
            (Real.cos ((j.val : ℝ) * θ) *
              Real.cos ((k.val : ℝ) * θ)) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact heval θ
    _ = ∑ j : Fin (d + 1),
        ∫ θ : ℝ in 0..Real.pi, c j *
          (Real.cos ((j.val : ℝ) * θ) *
            Real.cos ((k.val : ℝ) * θ)) := by
      rw [intervalIntegral.integral_finsetSum]
      intro j hj
      apply Continuous.intervalIntegrable
      exact continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    _ = ∑ j : Fin (d + 1), c j *
        (∫ θ : ℝ in 0..Real.pi,
          Real.cos ((j.val : ℝ) * θ) *
            Real.cos ((k.val : ℝ) * θ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]

/-- Continuous orthogonality extracts the exact coefficient from any finite
Chebyshev expansion. -/
private lemma integral_eval_cos_mul_cos_eq_coefficient {d : ℕ} {p : ℝ[X]}
    (c : Fin (d + 1) → ℝ)
    (hp : p = ∑ j : Fin (d + 1),
      Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j.val : ℤ))
    (k : Fin (d + 1)) :
    (∫ θ : ℝ in 0..Real.pi,
      p.eval (Real.cos θ) * Real.cos ((k.val : ℝ) * θ)) =
      if k.val = 0 then Real.pi * c k else (Real.pi / 2) * c k := by
  rw [integral_eval_cos_mul_cos_eq_sum c hp k]
  rw [Finset.sum_eq_single k]
  · rw [integral_cos_mul_cos]
    by_cases hk : k.val = 0
    · simp only [ite_true, ite_eq_left hk]
      ring
    · simp only [ite_true, ite_eq_right hk]
      ring
  · intro j hj hjk
    rw [integral_cos_mul_cos]
    have hval : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    rw [ite_eq_right hval]
    simp
  · intro hknot
    exact (hknot (Finset.mem_univ k)).elim

/-- The Fourier--Chebyshev numerator is bounded by `M π` whenever `p` is
bounded by `M` on `[-1,1]`. -/
private lemma abs_integral_eval_cos_mul_cos_le {p : ℝ[X]} {M : ℝ}
    (hM : 0 ≤ M)
    (hsup : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    (k : ℕ) :
    |∫ θ : ℝ in 0..Real.pi,
      p.eval (Real.cos θ) * Real.cos ((k : ℝ) * θ)| ≤ M * Real.pi := by
  have hpoint (θ : ℝ) :
      ‖p.eval (Real.cos θ) * Real.cos ((k : ℝ) * θ)‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |p.eval (Real.cos θ)| * |Real.cos ((k : ℝ) * θ)| ≤ M * 1 := by
        exact mul_le_mul (hsup _ (Real.cos_mem_Icc θ))
          (Real.abs_cos_le_one _) (abs_nonneg _) hM
      _ = M := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi) (C := M)
    (f := fun θ : ℝ ↦
      p.eval (Real.cos θ) * Real.cos ((k : ℝ) * θ))
    (fun θ hθ ↦ hpoint θ)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using h

/-- Each coefficient of an exact degree-bounded Chebyshev expansion is at
most `2 M` in absolute value. -/
private lemma abs_chebyshevExpansion_coefficient_le_two_mul
    {d : ℕ} {p : ℝ[X]} {M : ℝ}
    (hM : 0 ≤ M)
    (hsup : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    (c : Fin (d + 1) → ℝ)
    (hp : p = ∑ j : Fin (d + 1),
      Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ (j.val : ℤ))
    (k : Fin (d + 1)) :
    |c k| ≤ 2 * M := by
  have hI := abs_integral_eval_cos_mul_cos_le hM hsup k.val
  have hcoeff := integral_eval_cos_mul_cos_eq_coefficient c hp k
  rw [hcoeff] at hI
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk, abs_mul, abs_of_pos Real.pi_pos] at hI
    have hcM : |c k| ≤ M := by
      apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
      calc
        Real.pi * |c k| ≤ M * Real.pi := hI
        _ = Real.pi * M := by ring
    linarith
  · rw [ite_eq_right hk, abs_mul, abs_of_pos (half_pos Real.pi_pos)] at hI
    apply (mul_le_mul_iff_right₀ (half_pos Real.pi_pos)).mp
    calc
      (Real.pi / 2) * |c k| ≤ M * Real.pi := hI
      _ = (Real.pi / 2) * (2 * M) := by ring

/-- Every real polynomial of natural degree at most `d`, uniformly bounded
by a nonnegative `M` on `[-1,1]`, has the bounded Chebyshev expansion used by
the cubic derivative argument. -/
theorem boundedChebyshevExpansion_of_natDegree_le_of_sup_le
    {d : ℕ} {p : ℝ[X]} {M : ℝ}
    (hM : 0 ≤ M) (hpdeg : p.natDegree ≤ d)
    (hsup : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    BoundedChebyshevExpansion d p M := by
  obtain ⟨c, hp⟩ := exists_chebyshevExpansionOfNatDegreeLE d p hpdeg
  exact ⟨hpdeg, c, hp,
    fun k ↦ abs_chebyshevExpansion_coefficient_le_two_mul hM hsup c hp k⟩

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/PolynomialControl.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Unconditional polynomial control

This file assembles the two independently verified polynomial estimates.  The
finite Riesz formula supplies the sharp weighted branch, while the explicit
Chebyshev expansion supplies the positive endpoint floor.  Together they
discharge the pointwise interface used by the clipped pair-energy argument.
-/

namespace ClassicalBound

open _root_.Polynomial

noncomputable section

/-- Every real polynomial satisfies the clipped Bernstein interface from its
own degree, interval, and supremum hypotheses. -/
theorem pointwiseClippedBernsteinAt (d : ℕ) (p : ℝ[X]) (x M : ℝ) :
    PointwiseClippedBernsteinAt d p x M := by
  cases d with
  | zero =>
      intro hd
      omega
  | succ d =>
      intro hd hpdeg hx hsup
      have hM : 0 ≤ M :=
        (abs_nonneg (p.eval x)).trans (hsup x hx)
      have hexp : BoundedChebyshevExpansion (d + 1) p M :=
        boundedChebyshevExpansion_of_natDegree_le_of_sup_le hM hpdeg hsup
      have hweighted : RootWeightedBernsteinAt (d + 1) p x M :=
        weighted_bernstein_of_pos (d + 1) (by omega) p hpdeg M hsup hx
      exact
        (pointwiseClippedBernsteinAt_of_boundedExpansion_of_rootWeighted
          hM hexp hweighted) hd hpdeg hx hsup

/-- Unconditional clipped Bernstein control for every signed derivative-row
polynomial. -/
theorem pointwiseClippedBernsteinAt_signedDerivativeRowPolynomial
    {n : ℕ} (nodes : OrderedNodes n) (j : Fin n) :
    PointwiseClippedBernsteinAt (n - 1)
      (signedDerivativeRowPolynomial nodes j) (nodes.point j)
      (lebesgueOn nodes.toNodeFamily (-1) 1) :=
  pointwiseClippedBernsteinAt _ _ _ _

/-- The clipped pair energy is unconditionally controlled by the Lebesgue
constant for every ordered node family of size at least two. -/
theorem two_mul_clippedPairEnergy_le_lebesgueOn
    {n : ℕ} (nodes : OrderedNodes n) (hn : 2 ≤ n) :
    2 * clippedPairEnergy (n - 1) nodes ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
        lebesgueOn nodes.toNodeFamily (-1) 1 := by
  exact two_mul_clippedPairEnergy_le_of_pointwiseClippedBernstein nodes hn
    (pointwiseClippedBernsteinAt_signedDerivativeRowPolynomial nodes)

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EnergyToLebesgue.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# From clipped pair energy to the Lebesgue constant

The unconditional polynomial-control theorem gives

    2 E <= n (n-1) Lambda.

An energy lower bound of size `C n^2 log n` therefore first yields the
slightly stronger finite estimate

    2 C (n/(n-1)) log n <= Lambda.

Since `n/(n-1) >= 1`, a nonnegative coefficient gives the plan-facing
sharp estimate `2 C log n <= Lambda`.  This file keeps both forms visible.
-/

namespace ClassicalBound

noncomputable section

/-- Exact finite cancellation of an `n^2` clipped-energy lower bound
against the unconditional `n(n-1)` energy upper bound.  No sign assumption
on `C` is needed for this stronger quotient form. -/
theorem two_mul_coefficient_mul_n_div_pred_mul_log_le_lebesgueOn
    {n : ℕ} (nodes : OrderedNodes n) (hn : 2 ≤ n) (C : ℝ)
    (henergy : C * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
      clippedPairEnergy (n - 1) nodes) :
    2 * C * (n : ℝ) / ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      lebesgueOn nodes.toNodeFamily (-1) 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hpredR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hupper := two_mul_clippedPairEnergy_le_lebesgueOn nodes hn
  have hcombined :
      2 * (C * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
          lebesgueOn nodes.toNodeFamily (-1) 1 :=
    (mul_le_mul_of_nonneg_left henergy (by norm_num)).trans hupper
  have hcancel :
      2 * C * (n : ℝ) * Real.log (n : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) *
          lebesgueOn nodes.toNodeFamily (-1) 1 := by
    apply le_of_mul_le_mul_left _ hnR
    convert hcombined using 1 <;> ring
  rw [show 2 * C * (n : ℝ) / ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) =
    (2 * C * (n : ℝ) * Real.log (n : ℝ)) /
      ((n - 1 : ℕ) : ℝ) by ring]
  exact (div_le_iff₀ hpredR).2 (by simpa [mul_comm] using hcancel)

/-- Plan-facing bridge: a nonnegative `C n^2 log n` lower bound for the
clipped pair energy forces the sharp `2 C log n` Lebesgue lower bound. -/
theorem two_mul_coefficient_mul_log_le_lebesgueOn_of_energy
    {n : ℕ} (nodes : OrderedNodes n) (hn : 2 ≤ n) {C : ℝ}
    (hC : 0 ≤ C)
    (henergy : C * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
      clippedPairEnergy (n - 1) nodes) :
    2 * C * Real.log (n : ℝ) ≤
      lebesgueOn nodes.toNodeFamily (-1) 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hpredR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hpred_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n 1
  have hlog0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hbase0 : 0 ≤ 2 * C * Real.log (n : ℝ) := by positivity
  have hratio : (1 : ℝ) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hpredR).2
    rw [one_mul]
    exact hpred_le_n
  calc
    2 * C * Real.log (n : ℝ) ≤
        (2 * C * Real.log (n : ℝ)) *
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      nlinarith
    _ = 2 * C * (n : ℝ) / ((n - 1 : ℕ) : ℝ) *
        Real.log (n : ℝ) := by ring
    _ ≤ lebesgueOn nodes.toNodeFamily (-1) 1 :=
      two_mul_coefficient_mul_n_div_pred_mul_log_le_lebesgueOn
        nodes hn C henergy

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/FullIntervalEnergy.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# The sharp full-interval bound from clipped pair energy

The four finite energy losses can be chosen with coefficient strictly above
the target coefficient.  The canonical energy lower bound is uniform in the
ordered nodes, and the unconditional polynomial-control upper bound converts
it to the Lebesgue constant.  Sorting then removes the internal ordering.
-/

namespace ClassicalBound

noncomputable section

/-- The sharp eventual full-interval estimate, uniformly over all ordered
node families of the given cardinality. -/
theorem fullIntervalEventual_ordered (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ nodes : OrderedNodes n,
      (2 / Real.pi - eps) * Real.log (n : ℝ) <
        lebesgueOn nodes.toNodeFamily (-1) 1 := by
  obtain ⟨q, R, L, eta, hq, hR, hL, heta, heta_one, hcoefficient⟩ :=
    exists_energy_parameters eps heps
  let C : ℝ :=
    ((1 - (1 : ℝ) / (R : ℝ)) ^ 2 / (q * Real.pi)) *
      (1 - (1 : ℝ) / (L : ℝ)) ^ 2 * (1 - eta)
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hqpi : 0 < q * Real.pi :=
      mul_pos (by linarith) Real.pi_pos
    exact mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _) hqpi.le) (sq_nonneg _))
      (sub_nonneg.mpr heta_one.le)
  have hcoefficientC : 2 / Real.pi - eps < 2 * C := by
    dsimp only [C]
    simpa only [one_div, mul_assoc] using hcoefficient
  have henergy := eventually_clippedPairEnergy_lower_canonical
    hq hR hL heta
  rw [Filter.eventually_atTop] at henergy
  obtain ⟨N, hN⟩ := henergy
  refine ⟨max N 2, fun n hn nodes ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have henergy_n := hN n hnN nodes
  change C * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
    clippedPairEnergy (n - 1) nodes at henergy_n
  have hlebesgue :=
    two_mul_coefficient_mul_log_le_lebesgueOn_of_energy
      nodes hn2 hC henergy_n
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  calc
    (2 / Real.pi - eps) * Real.log (n : ℝ) <
        (2 * C) * Real.log (n : ℝ) :=
      (mul_lt_mul_iff_left₀ hlog).2 hcoefficientC
    _ = 2 * C * Real.log (n : ℝ) := by ring
    _ ≤ lebesgueOn nodes.toNodeFamily (-1) 1 := hlebesgue

/-- The exact G6 full-interval theorem for arbitrary enumerations of the
node family.  Sorting is used only for the internal ordered proof, and the
Lebesgue constant is transported by permutation invariance. -/
theorem fullIntervalEventual : FullIntervalEventual := by
  intro eps heps
  obtain ⟨N, hN⟩ := fullIntervalEventual_ordered eps heps
  refine ⟨N, fun n hn nodes ↦ ?_⟩
  unfold FullIntervalAt
  rw [← nodes.lebesgueOn_sorted (-1) 1]
  exact hN n hn nodes.sorted

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/ClassicalBound/EquioscillatingHeight.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Full-interval bounds for equioscillating endpoint arrays

An endpoint array normalized on `[0,1]` cannot be fed directly to the
full-interval theorem on `[-1,1]`.  We first transport it by the affine map
`x ↦ 2x-1`, prove invariance of its Lagrange and gap data, and only then
apply the sharp full-interval estimate.
-/

namespace ClassicalBound

open DeBoorPinkus

noncomputable section

/-- Every point of an endpoint array with endpoints zero and one lies in
`[0,1]`, not merely in the ambient interval `[-1,1]`. -/
lemma unitEndpointArray_point_mem_Icc {d : ℕ}
    (nodes : EndpointArray d 0 1) (k : Fin (d + 2)) :
    nodes.point k ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := nodes.strictMono.monotone
  constructor
  · calc
      (0 : ℝ) = nodes.point (endpointLeftIndex d) := nodes.left_endpoint.symm
      _ ≤ nodes.point k := hmono (by
        apply Fin.le_iff_val_le_val.mpr
        simp)
  · calc
      nodes.point k ≤ nodes.point (endpointRightIndex d) := hmono (by
        apply Fin.le_iff_val_le_val.mpr
        simp only [endpointRightIndex_val]
        omega)
      _ = (1 : ℝ) := nodes.right_endpoint

/-- Affinely transport a unit-interval endpoint array onto the full source
interval `[-1,1]`. -/
def unitToFullEndpointArray {d : ℕ}
    (nodes : EndpointArray d 0 1) : EndpointArray d (-1) 1 where
  point k := 2 * nodes.point k - 1
  injective := by
    intro i j hij
    apply nodes.injective
    linarith
  mem_Icc k := by
    have hk := unitEndpointArray_point_mem_Icc nodes k
    rcases hk with ⟨hk₀, hk₁⟩
    constructor <;> linarith
  strictMono := by
    intro i j hij
    have h := nodes.strictMono hij
    linarith
  left_endpoint := by rw [nodes.left_endpoint]; norm_num
  right_endpoint := by rw [nodes.right_endpoint]; norm_num

@[simp]
lemma unitToFullEndpointArray_point {d : ℕ}
    (nodes : EndpointArray d 0 1) (k : Fin (d + 2)) :
    (unitToFullEndpointArray nodes).point k = 2 * nodes.point k - 1 :=
  rfl

/-- Affine invariance of each Lagrange fundamental function. -/
lemma lagrangeFundamental_unitToFullEndpointArray {d : ℕ}
    (nodes : EndpointArray d 0 1) (k : Fin (d + 2)) (t : ℝ) :
    lagrangeFundamental (unitToFullEndpointArray nodes).toNodeFamily k (2 * t - 1) =
      lagrangeFundamental nodes.toNodeFamily k t := by
  classical
  unfold lagrangeFundamental
  apply Finset.prod_congr rfl
  intro j hj
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hden : nodes.point k - nodes.point j ≠ 0 := by
    exact sub_ne_zero.mpr (nodes.injective.ne hjk.symm)
  have hdenFull :
      (2 * nodes.point k - 1) - (2 * nodes.point j - 1) ≠ 0 := by
    intro h
    apply hden
    linarith
  simp only [unitToFullEndpointArray_point]
  field_simp [hden, hdenFull]
  ring

/-- Affine invariance of the complete Lebesgue function. -/
lemma lebesgueFunction_unitToFullEndpointArray {d : ℕ}
    (nodes : EndpointArray d 0 1) (t : ℝ) :
    lebesgueFunction (unitToFullEndpointArray nodes).toNodeFamily (2 * t - 1) =
      lebesgueFunction nodes.toNodeFamily t := by
  classical
  unfold lebesgueFunction
  apply Finset.sum_congr rfl
  intro k hk
  rw [lagrangeFundamental_unitToFullEndpointArray]

/-- Affine invariance of interval suprema.  Both directions explicitly map a
maximizer across the affine bijection. -/
lemma lebesgueOn_unitToFullEndpointArray {d : ℕ}
    (nodes : EndpointArray d 0 1) {a b : ℝ} (hab : a ≤ b) :
    lebesgueOn (unitToFullEndpointArray nodes).toNodeFamily
        (2 * a - 1) (2 * b - 1) =
      lebesgueOn nodes.toNodeFamily a b := by
  obtain ⟨u, hu, hu_eq, hu_max⟩ := exists_lebesgueOn_eq_and_ge
    (unitToFullEndpointArray nodes).toNodeFamily (by linarith : 2 * a - 1 ≤ 2 * b - 1)
  obtain ⟨t, ht, ht_eq, ht_max⟩ :=
    exists_lebesgueOn_eq_and_ge nodes.toNodeFamily hab
  apply le_antisymm
  · rw [hu_eq, ht_eq]
    let v : ℝ := (u + 1) / 2
    have hv : v ∈ Set.Icc a b := by
      dsimp only [v]
      constructor <;> linarith [hu.1, hu.2]
    have huv : 2 * v - 1 = u := by
      dsimp only [v]
      ring
    rw [← huv, lebesgueFunction_unitToFullEndpointArray]
    exact ht_max v hv
  · rw [hu_eq, ht_eq]
    have hmap : 2 * t - 1 ∈ Set.Icc (2 * a - 1) (2 * b - 1) := by
      constructor <;> linarith [ht.1, ht.2]
    have h := hu_max (2 * t - 1) hmap
    rw [lebesgueFunction_unitToFullEndpointArray] at h
    exact h

/-- Each compact gap height is invariant under the unit-to-full affine
transport. -/
lemma height_unitToFullEndpointArray {d : ℕ}
    (nodes : EndpointArray d 0 1) (g : Fin (d + 1)) :
    (unitToFullEndpointArray nodes).height g = nodes.height g := by
  unfold EndpointArray.height gapHeight
  simpa only [unitToFullEndpointArray_point] using
    (lebesgueOn_unitToFullEndpointArray nodes
      (gap_left_lt_right nodes.toOrderedNodes g).le)

/-- Equioscillation is invariant under the affine transport. -/
lemma equioscillates_unitToFullEndpointArray_iff {d : ℕ}
    (nodes : EndpointArray d 0 1) :
    Equioscillates (unitToFullEndpointArray nodes) ↔ Equioscillates nodes := by
  constructor
  · intro h i j
    rw [← height_unitToFullEndpointArray nodes i,
      ← height_unitToFullEndpointArray nodes j]
    exact h i j
  · intro h i j
    rw [height_unitToFullEndpointArray nodes i,
      height_unitToFullEndpointArray nodes j]
    exact h i j

/-- The finitely many closed nodal gaps of an endpoint array cover its full
endpoint interval.  The least-node argument also handles `d = 0`. -/
lemma exists_closedGap_of_mem_Icc {d : ℕ} {A B x : ℝ}
    (nodes : EndpointArray d A B) (hx : x ∈ Set.Icc A B) :
    ∃ g : Fin (d + 1), x ∈ closedGap nodes.toOrderedNodes g := by
  let P : ℕ → Prop := fun k ↦
    ∃ hk : k < d + 2, x ≤ nodes.point ⟨k, hk⟩
  have hP : ∃ k : ℕ, P k := by
    refine ⟨d + 1, ⟨by omega, ?_⟩⟩
    have hkEq : (⟨d + 1, by omega⟩ : Fin (d + 2)) = endpointRightIndex d := by
      apply Fin.ext
      simp
    rw [hkEq, nodes.right_endpoint]
    exact hx.2
  let k : ℕ := Nat.find hP
  obtain ⟨hklt, hxk⟩ := Nat.find_spec hP
  by_cases hk0 : k = 0
  · let g₀ : Fin (d + 1) := ⟨0, by omega⟩
    refine ⟨g₀, ?_⟩
    have hleftEq : nodes.point (gapLeftIndex g₀) = A := by
      rw [show gapLeftIndex g₀ = endpointLeftIndex d by
        apply Fin.ext
        simp [g₀, gapLeftIndex, endpointLeftIndex], nodes.left_endpoint]
    have hkEq : (⟨k, hklt⟩ : Fin (d + 2)) = gapLeftIndex g₀ := by
      apply Fin.ext
      simp [hk0, g₀, gapLeftIndex]
    have hxleft : nodes.point (gapLeftIndex g₀) ≤ x := by
      rw [hleftEq]
      exact hx.1
    have hxright : x ≤ nodes.point (gapRightIndex g₀) := by
      have hxatleft : x ≤ nodes.point (gapLeftIndex g₀) := by
        rw [← hkEq]
        exact hxk
      exact hxatleft.trans
        (gap_left_lt_right nodes.toOrderedNodes g₀).le
    exact ⟨hxleft, hxright⟩
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let g : Fin (d + 1) := ⟨k - 1, by omega⟩
    have hkpred : k - 1 < k := Nat.sub_lt hkpos (by omega)
    have hnotP : ¬P (k - 1) := by
      intro hpredP
      exact (not_le_of_gt hkpred) (Nat.find_min' hP hpredP)
    have hkpredBound : k - 1 < d + 2 := by omega
    have hxleft : nodes.point (⟨k - 1, hkpredBound⟩ : Fin (d + 2)) ≤ x := by
      by_contra h
      have hxle : x ≤ nodes.point (⟨k - 1, hkpredBound⟩ : Fin (d + 2)) :=
        le_of_not_ge h
      exact hnotP ⟨hkpredBound, hxle⟩
    refine ⟨g, ?_⟩
    constructor
    · simpa only [g, gapLeftIndex] using hxleft
    · have hkone : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      simpa only [g, gapRightIndex, Nat.sub_add_cancel hkone] using hxk

/-- For an equioscillating endpoint array spanning `[-1,1]`, the global
Lebesgue maximum is exactly the common gap height. -/
theorem lebesgueOn_eq_height_zero_of_equioscillates {d : ℕ}
    (nodes : EndpointArray d (-1) 1) (heq : Equioscillates nodes) :
    lebesgueOn nodes.toNodeFamily (-1) 1 =
      nodes.height (0 : Fin (d + 1)) := by
  obtain ⟨t, ht, hsup, _hmax⟩ :=
    exists_lebesgueOn_eq_and_ge nodes.toNodeFamily
      (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
  have hupper : lebesgueOn nodes.toNodeFamily (-1) 1 ≤
      nodes.height (0 : Fin (d + 1)) := by
    obtain ⟨g, hg⟩ := exists_closedGap_of_mem_Icc nodes ht
    rw [hsup]
    exact (DeBoorPinkus.lebesgueFunction_le_height nodes g hg).trans_eq
      (heq g 0)
  have hlower : nodes.height (0 : Fin (d + 1)) ≤
      lebesgueOn nodes.toNodeFamily (-1) 1 := by
    unfold EndpointArray.height gapHeight
    exact lebesgueOn_mono_Icc nodes.toNodeFamily
      (gap_left_lt_right nodes.toOrderedNodes (0 : Fin (d + 1))).le
      (nodes.neg_one_le _) (nodes.le_one _)
  exact le_antisymm hupper hlower

/-- The full-interval theorem gives a uniform eventual lower bound for the
common height of every equioscillating unit-interval endpoint array.  The
unit pattern is first transported to `[-1,1]`; no supremum on `[0,1]` is
silently identified with the full-interval supremum. -/
theorem equioscillatingUnitHeightEventual
    (hfull : FullIntervalEventual) (eps : ℝ) (heps : 0 < eps) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ nodes : EndpointArray d 0 1,
      Equioscillates nodes →
        (2 / Real.pi - eps) * Real.log ((d + 2 : ℕ) : ℝ) <
          nodes.height (0 : Fin (d + 1)) := by
  obtain ⟨N, hN⟩ := hfull eps heps
  refine ⟨N, fun d hd nodes heq ↦ ?_⟩
  let fullNodes : EndpointArray d (-1) 1 := unitToFullEndpointArray nodes
  have hfullEq : Equioscillates fullNodes :=
    (equioscillates_unitToFullEndpointArray_iff nodes).2 heq
  have hbound := hN (d + 2) (by omega) fullNodes.toNodeFamily
  unfold FullIntervalAt at hbound
  rw [lebesgueOn_eq_height_zero_of_equioscillates fullNodes hfullEq] at hbound
  change (2 / Real.pi - eps) * Real.log ((d + 2 : ℕ) : ℝ) <
    (unitToFullEndpointArray nodes).height (0 : Fin (d + 1)) at hbound
  rwa [height_unitToFullEndpointArray] at hbound

end

end ClassicalBound
end

/-! ### Upstream module `Erdos1153/Density/DenseBlockAsymptotic.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Uniform closure of the ordered dense branch

For fixed density parameter `K`, the dense relation forces the central block
cardinality `m` to grow uniformly with the ambient cardinality `n`.  The
finite block theorem compares an equioscillating `m`-node pattern with an
actual point of the original interval, while the full-interval theorem gives
the sharp eventual lower bound for that pattern's common height.

The logarithmic change from `m` back to `n` is paid with an internal error
strictly smaller than both the requested error and `2 / π`.  This keeps all
coefficients and strict inequalities honest even when the requested error is
arbitrarily large.
-/

namespace Density

open _root_.Filter _root_.Set
open Erdos1153.DeBoorPinkus
open Erdos1153.ClassicalBound

noncomputable section

/-- Uniform dense-branch theorem for ordered node arrays.

The threshold is chosen before `n`, the ordered array, and the proof of its
dense relation.  The full-interval input is used only through the normalized
equioscillating block pattern supplied by `DenseBlockWitness`. -/
theorem exists_eventual_dense_target_witness_ordered
    (hfull : FullIntervalEventual) (K : ℕ) {a b eps : ℝ}
    (hab : a < b) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ nodes : OrderedNodes n,
      DenseAt nodes.toNodeFamily a b K →
        ∃ t ∈ Set.Icc a b,
          (2 / Real.pi - eps) * Real.log (n : ℝ) <
            lebesgueFunction nodes.toNodeFamily t := by
  let c : ℝ := 2 / Real.pi
  let delta : ℝ := min eps c / 2
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hmepos : 0 < min eps c := lt_min heps hc
  have hdelta : 0 < delta := by
    dsimp only [delta]
    positivity
  have hdeltalt_eps : delta < eps := by
    have hminle : min eps c ≤ eps := min_le_left eps c
    dsimp only [delta]
    nlinarith
  have hdeltalt_c : delta < 2 / Real.pi := by
    have hminle : min eps c ≤ c := min_le_right eps c
    dsimp only [delta, c] at hminle ⊢
    nlinarith
  obtain ⟨D, hheight⟩ :=
    equioscillatingUnitHeightEventual hfull (delta / 2) (by positivity)
  have heventual := eventually_dense_cardinality_and_log
    K (D + 1) hdelta hdeltalt_c
  have heventual' : ∀ᶠ n : ℕ in Filter.atTop,
      densityDenominator K ≤ n ∧
        ∀ m : ℕ, n < densityDenominator K * m → m ≤ n →
          D + 1 < m ∧
            (2 / Real.pi - delta) * Real.log (n : ℝ) <
              (2 / Real.pi - delta / 2) * Real.log (m : ℝ) := by
    filter_upwards [eventually_ge_atTop (densityDenominator K), heventual]
      with n hden htools
    exact ⟨hden, htools⟩
  rw [Filter.eventually_atTop] at heventual'
  obtain ⟨N, hN⟩ := heventual'
  refine ⟨N, ?_⟩
  intro n hn nodes hdense
  obtain ⟨hden, htools⟩ := hN n hn
  let m := (sparseIndices nodes.toNodeFamily a b).card
  have hdenseNat : n < densityDenominator K * m := by
    simpa only [DenseAt, m] using hdense
  have hmle : m ≤ n := by
    dsimp only [m, sparseIndices]
    exact card_insideIndices_le nodes.toNodeFamily (j1Left a b) (j1Right a b)
  obtain ⟨hDm, hlogCompare⟩ := htools m hdenseNat hmle
  have hm2 : 2 ≤ m := by omega
  have hD : D ≤ m - 2 := by omega
  have hwitness :=
    exists_equioscillatingPattern_denseBlockWitness nodes hab hden hdense
  change ∃ pattern : EndpointArray (m - 2) 0 1,
      Equioscillates pattern ∧
        ∃ t ∈ Set.Icc a b,
          pattern.height (⟨0, by omega⟩ : Fin ((m - 2) + 1)) ≤
            lebesgueFunction nodes.toNodeFamily t at hwitness
  obtain ⟨pattern, hequi, t, ht, hpattern⟩ := hwitness
  have hpatternHeight := hheight (m - 2) hD pattern hequi
  have hmcard : m - 2 + 2 = m := by omega
  rw [hmcard] at hpatternHeight
  have hn_one : 1 ≤ n := by
    exact (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hlognonneg : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hn_one
  have htarget_le :
      (2 / Real.pi - eps) * Real.log (n : ℝ) ≤
        (2 / Real.pi - delta) * Real.log (n : ℝ) := by
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left hdeltalt_eps.le (2 / Real.pi)) hlognonneg
  refine ⟨t, ht, ?_⟩
  exact htarget_le.trans_lt
    (hlogCompare.trans (hpatternHeight.trans_le hpattern))

end

end Density
end

/-! ### Upstream module `Erdos1153/Main.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Erdős 1153 proof assembly

This module closes the independent proof.  The fixed-interval sparse
construction and the dense equioscillating-block argument supply the two
branches for ordered nodes; sorting then transports the result to the frozen
public statement without quantitative loss.
-/

noncomputable section

/-- The complete Erdős 1153 theorem for strictly increasing node arrays. -/
theorem erdos1153_ordered : OrderedTarget := by
  intro a b ha hab hb eps heps
  obtain ⟨K, Ns, hNs2, _hK, hsparseOrDense⟩ :=
    Density.exists_sparse_target_or_dense (ε := eps) ha hab hb
  obtain ⟨Nd, hdense⟩ :=
    Density.exists_eventual_dense_target_witness_ordered
      ClassicalBound.fullIntervalEventual K hab heps
  refine ⟨max Ns Nd, by omega, ?_⟩
  intro n hn nodes
  have hnSparse : Ns ≤ n := (le_max_left Ns Nd).trans hn
  have hnDense : Nd ≤ n := (le_max_right Ns Nd).trans hn
  rcases hsparseOrDense n hnSparse nodes.toNodeFamily with hsparse | hdenseAt
  · exact hsparse
  · exact hdense n hnDense nodes hdenseAt

/-- The frozen public Erdős 1153 statement, for arbitrary node families. -/
theorem erdos1153_main : Target :=
  target_of_orderedTarget erdos1153_ordered

end

end

/-! ### Upstream module `Solution.lean` -/

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Erdős problem 1153 · a local lower bound for the Lebesgue function

For distinct nodes in [−1, 1], the product inside the absolute value
is the kth fundamental polynomial evaluated at x. The sum of absolute
values measures amplification of errors in polynomial interpolation.
On each fixed interval of positive length, that sum must exceed the
stated bound somewhere for all sufficiently large n. The threshold
depends only on the interval and ε, independently of the nodes.

This is the question at [Erdős problem 1153](https://www.erdosproblems.com/1153).
Terence Tao proved a stronger bounded-error estimate in Theorem 1.10(i)
of [Local Bernstein theory, and lower bounds for Lebesgue constants](https://arxiv.org/abs/2603.21453).
Here we prove the original asymptotic bound by a different argument.
-/

namespace Erdos1153Palomar

/-- Every nondegenerate subinterval sees the leading logarithmic lower bound. -/
theorem result :
    ∀ a b : ℝ,
      -1 ≤ a → a < b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 2 ≤ N ∧
          ∀ n : ℕ, N ≤ n → ∀ p : Fin n → ℝ,
            Function.Injective p → (∀ i, p i ∈ Set.Icc (-1 : ℝ) 1) →
            ∃ x ∈ Set.Icc a b,
              (2 / Real.pi - ε) * Real.log (n : ℝ) <
                ∑ k : Fin n, |∏ i ∈ Finset.univ.erase k, (x - p i) / (p k - p i)| := by
  intro a b ha hab hb ε hε
  obtain ⟨N, hN, h⟩ := Erdos1153.erdos1153_main a b ha hab hb ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn p hinj hmem
  exact h n hn ⟨p, hinj, hmem⟩

end Erdos1153Palomar

end


/-- Erdős Problem 1153: for fixed `-1 ≤ a < b ≤ 1` and `ε > 0`, for all large `n` and any `n` distinct
nodes in `[-1, 1]`, the Lebesgue function exceeds `(2/π - ε) log n` somewhere on `[a, b]`. -/
theorem erdos_1153 :
    ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ p : Fin n → ℝ,
        Function.Injective p → (∀ i, p i ∈ Set.Icc (-1 : ℝ) 1) →
          ∃ x ∈ Set.Icc a b, (2 / Real.pi - ε) * Real.log (n : ℝ) <
            ∑ k : Fin n, |∏ i ∈ Finset.univ.erase k, (x - p i) / (p k - p i)| :=
  Erdos1153Palomar.result

#print axioms erdos_1153
-- 'Erdos1153.erdos_1153' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1153
