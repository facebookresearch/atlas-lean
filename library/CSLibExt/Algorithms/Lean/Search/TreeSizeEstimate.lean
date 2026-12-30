/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Estimating the size of a search tree by one random path

How large is a search tree that we cannot enumerate? Knuth's estimate walks down one random path
from the root: at a node with children it draws a child with given probabilities, and it adds the
cost of the node to the estimate for the subtree of that child divided by the probability of the
child. The questions are whether this estimate is right on average, how large its variance is,
and when it has no error at all.

Trees are the rooted ordered trees of `EulerTourTree.Tree`, whose nodes carry labels in a type
$V$; labels may repeat. A cost $c : V \to \mathbb{R}$ gives each node the cost of its label, and a
rule $p$ gives a real number $p(s, u)$ for every node $s$ and child $u$ of $s$, read as the
probability of stepping from $s$ to $u$.

* `totalCost`: the total cost $C(t)$ of a tree $t$, the sum of the costs of its nodes.
* `estimateLaw`: a finite sum of point masses defined by recursion, which for probabilities $p$ is
  the law of Knuth's estimate $X(t)$: $X(t) = c(r)$ when the root $r$ has no children, and
  $X(t) = c(r) + Y/p(t, u)$ otherwise, for a child $u$ drawn with probability $p(t, u)$ and $Y$
  with the law of $X(u)$.
* `HasBranchProbabilities`: at every node with children, the probabilities of the children are
  positive and sum to $1$.
* `IsCostProportional`: at every node $s$, each child $u$ has $C(u) = p(s, u) \sum_w C(w)$, the
  sum running over the children of $s$.
* `uniformChoice`: each child of a node with $k$ children is drawn with probability $1/k$.
* `comb`: the comb of depth $h$, a path of $h + 1$ nodes with one extra leaf below each node of
  the path but the last.
* `estimate_mean`: for any real costs and positive probabilities of sum $1$ at every node with
  children, $X(t)$ has a probability law and mean $C(t)$.
* `hasBranchProbabilities_uniformChoice`: the uniform choice gives positive probabilities of
  sum $1$ at every node with children.
* `estimate_mean_uniform`: with unit costs and the uniform choice, the mean of $X(t)$ is the
  number of nodes of $t$.
* `estimate_second_moment`: under the same conditions as `estimate_mean`,
  $\mathbb{E} X(t)^2 = c(r)^2 + 2 c(r) \sum_u C(u) + \sum_u \mathbb{E} X(u)^2 / p(t, u)$ and
  $\operatorname{Var} X(t) = \sum_u (\operatorname{Var} X(u) + C(u)^2)/p(t, u) - (\sum_u C(u))^2$,
  the sums running over the children $u$ of the root $r$.
* `estimate_exact_iff`: under the same conditions, $X(t) = C(t)$ with probability one exactly
  when every child is drawn with a probability proportional to the cost of its subtree.
* `comb_estimate`: with unit costs and the uniform choice, on the comb of depth $h$ the second
  moment of $X$ is $12 \cdot 2^h - 4h - 11$, while the comb has $2h + 1$ nodes; the variance
  divided by the square of the number of nodes tends to infinity.

**Reading.** One path gives an estimate without bias for any real costs and any positive
probabilities of sum one. The estimate has no error, with probability one, exactly when every
child is drawn with a probability proportional to the cost of its subtree. With unit costs and the
uniform choice it counts the nodes without bias, but on the comb of depth $h$, a tree of $2h + 1$
nodes, its second moment is $12 \cdot 2^h - 4h - 11$.



## References

* D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of Computation 29
  (1975), 121–136.
* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeSizeEstimate

open MeasureTheory ProbabilityTheory Filter
open Cslib.Algorithms.Lean.EulerTourTree.Tree (vertices size children)

variable {V : Type*}

/-- **Total cost of a labelled tree.** Let $t$ be a rooted ordered tree whose nodes carry labels in
$V$, and let $c : V \to \mathbb{R}$ give each label a cost. The total cost $C(t)$ is the sum of the
costs of the labels of the nodes of $t$, a label that occurs at several nodes being counted once for
each of them.

Source: the cost of a tree of D. E. Knuth, *Estimating the efficiency of backtrack programs*,
Mathematics of Computation 29 (1975), 121–136; written here with the list of the nodes. -/
noncomputable def totalCost (c : V → ℝ) (t : EulerTourTree.Tree V) : ℝ :=
  ((vertices t).map c).sum

/-- **Law of Knuth's estimate on a labelled tree.** Let $t$ be a rooted ordered tree whose nodes
carry labels in $V$, let $c : V \to \mathbb{R}$ give each label a cost, and let $p$ give a real
number $p(s, u)$ for every node $s$ and child $u$ of $s$. The measure $L(t)$ on $\mathbb{R}$ is
defined by recursion on $t$, with root $r$: it is the point mass at $c(r)$ when $r$ has no children,
and otherwise the sum over the children $u$ of $r$ of the image of $L(u)$ under
$x \mapsto c(r) + x / p(t, u)$, weighted by $\max(p(t, u), 0)$, with $x / 0 = 0$. It is a finite sum
of point masses. When the numbers $p(s, u)$ are probabilities, $L(t)$ is the law of Knuth's estimate
$X(t)$: $X(t) = c(r)$ if $r$ has no children, and otherwise $X(t) = c(r) + Y / p(t, u)$, where a
child $u$ of $r$ is drawn with probability $p(t, u)$ and $Y$ has the law $L(u)$.

Source: the estimate of D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics
of Computation 29 (1975), 121–136; written here as a law, for any probabilities. -/
noncomputable def estimateLaw (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) :
    EulerTourTree.Tree V → Measure ℝ
  | .node r cs =>
    if cs = [] then Measure.dirac (c r)
    else (cs.map fun u => ENNReal.ofReal (p (.node r cs) u) •
      (estimateLaw c p u).map (fun x => c r + x / p (.node r cs) u)).sum

/-- **Positive branch probabilities of sum one at every node with children.** Let $t$ be a rooted
ordered tree whose nodes carry labels in $V$, and let $p$ give a real number $p(s, u)$ for every
node $s$ and child $u$ of $s$. The number $p(s, u)$ depends only on the subtrees at $s$ and at $u$,
so two equal subtrees below one node get the same number. The rule $p$ gives branch probabilities on
$t$ when at every node $s$ of $t$ the number $p(s, u)$ is positive for every child $u$ of $s$ and,
if $s$ has a child, these numbers sum to $1$ over the children of $s$, a subtree that occurs several
times among the children being counted once for each occurrence.

Source: introduced here as notation. -/
inductive HasBranchProbabilities (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) :
    EulerTourTree.Tree V → Prop
  /-- **The condition at a node and at every subtree of its children.** Source: introduced here as
  notation. -/
  | node (r : V) (cs : List (EulerTourTree.Tree V)) (pos : ∀ u ∈ cs, 0 < p (.node r cs) u)
      (sum_eq : cs ≠ [] → (cs.map fun u => p (.node r cs) u).sum = 1)
      (children : ∀ u ∈ cs, HasBranchProbabilities p u) :
      HasBranchProbabilities p (.node r cs)

/-- **Branch probabilities proportional to the costs of the subtrees.** Let $t$ be a rooted ordered
tree whose nodes carry labels in $V$, let $c : V \to \mathbb{R}$ give each label a cost, let $C(s)$
be the total cost of a subtree $s$, the sum of the costs of its nodes, and let $p$ give a real
number $p(s, u)$ for every node $s$ and child $u$ of $s$. The probabilities are proportional to the
costs of the subtrees on $t$ when at every node $s$ of $t$ each child $u$ of $s$ satisfies
$C(u) = p(s, u) \sum_w C(w)$, the sum running over the children $w$ of $s$. When the costs of the
children of $s$ sum to a number other than $0$, this says $p(s, u) = C(u) / \sum_w C(w)$; when they
sum to $0$, it says that every child of $s$ has total cost $0$.

Source: introduced here as notation. -/
inductive IsCostProportional (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) :
    EulerTourTree.Tree V → Prop
  /-- **The condition at a node and at every subtree of its children.** Source: introduced here as
  notation. -/
  | node (r : V) (cs : List (EulerTourTree.Tree V))
      (prop : ∀ u ∈ cs, totalCost c u = p (.node r cs) u * (cs.map (totalCost c)).sum)
      (children : ∀ u ∈ cs, IsCostProportional c p u) :
      IsCostProportional c p (.node r cs)

/-- **Uniform choice among the children.** For nodes $s$ and $u$ of a rooted ordered tree, the
uniform choice gives $u$ the number $1/k$, where $k$ is the number of children of $s$, with
$1/0 = 0$.

Source: the choice of D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of
Computation 29 (1975), 121–136. -/
noncomputable def uniformChoice (t _ : EulerTourTree.Tree V) : ℝ :=
  1 / t.children.length

/-- **Comb of depth $h$.** All labels are equal. The comb of depth $0$ is a single node; the comb of
depth $h + 1$ is a root with two children, a single node followed by the comb of depth $h$.

Source: introduced here as notation. -/
def comb : ℕ → EulerTourTree.Tree Unit
  | 0 => .node () []
  | h + 1 => .node () [.node () [], comb h]

open scoped ENNReal

-- The total cost of a node is its own cost plus the total costs of its children.
private lemma totalCost_node (c : V → ℝ) (r : V) (cs : List (EulerTourTree.Tree V)) :
    totalCost c (.node r cs) = c r + (cs.map (totalCost c)).sum := by
  simp only [totalCost, EulerTourTree.Tree.vertices_node, List.map_cons, List.sum_cons,
    add_right_inj]
  induction cs with
  | nil => simp
  | cons u cs ih => simp [List.flatMap_cons, List.sum_append, ih, totalCost]

-- The law at a leaf is the point mass at its cost.
private lemma estimateLaw_leaf (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (r : V) : estimateLaw c p (.node r []) = Measure.dirac (c r) := by
  rw [estimateLaw]; simp

-- The law at a node with children is the mixture of the laws of the children, moved and scaled.
private lemma estimateLaw_node (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (r : V) (cs : List (EulerTourTree.Tree V)) (h : cs ≠ []) :
    estimateLaw c p (.node r cs) = (cs.map fun u => ENNReal.ofReal (p (.node r cs) u) •
      (estimateLaw c p u).map (fun x => c r + x / p (.node r cs) u)).sum := by
  rw [estimateLaw]; simp [h]

-- Integrals over a finite list of measures add up.
private lemma list_sum_measure {f : ℝ → ℝ} :
    ∀ l : List (Measure ℝ), (∀ μ ∈ l, Integrable f μ) →
      Integrable f l.sum ∧ ∫ x, f x ∂l.sum = (l.map fun μ => ∫ x, f x ∂μ).sum
  | [], _ => by simp
  | μ :: l, h => by
    obtain ⟨h1, h2⟩ := list_sum_measure l fun ν hν => h ν (List.mem_cons_of_mem _ hν)
    have hμ := h μ List.mem_cons_self
    rw [List.sum_cons]
    exact ⟨hμ.add_measure h1, by rw [integral_add_measure hμ h1, h2, List.map_cons,
      List.sum_cons]⟩

-- A continuous function is integrable for the law of the estimate.
private lemma integrable_estimateLaw (c : V → ℝ)
    (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) (t : EulerTourTree.Tree V) :
    ∀ f : ℝ → ℝ, Continuous f → Integrable f (estimateLaw c p t) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    intro f hf
    rcases eq_or_ne cs [] with rfl | h
    · rw [estimateLaw_leaf]; exact integrable_dirac eNorm_lt_top
    · rw [estimateLaw_node c p r cs h]
      refine (list_sum_measure _ fun μ hμ => ?_).1
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hμ
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      rw [integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
      exact ih u hu _ (hf.comp (by fun_prop))

-- The integral of a continuous function at a node with children.
private lemma integral_node (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (r : V) (cs : List (EulerTourTree.Tree V)) (h : cs ≠ [])
    (hp : ∀ u ∈ cs, 0 ≤ p (.node r cs) u) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂estimateLaw c p (.node r cs) = (cs.map fun u => p (.node r cs) u *
      ∫ x, f (c r + x / p (.node r cs) u) ∂estimateLaw c p u).sum := by
  rw [estimateLaw_node c p r cs h, (list_sum_measure _ ?_).2, List.map_map]
  · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    simp only [Function.comp_apply]
    rw [integral_smul_measure, integral_map (by fun_prop) hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (hp u hu), smul_eq_mul]
  · intro μ hμ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hμ
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
    exact integrable_estimateLaw c p u _ (hf.comp (by fun_prop))

-- A measure on the line with total integral one for the constant one is a probability measure.
private lemma isProbabilityMeasure_of_integral_one (μ : Measure ℝ)
    (h : ∫ _x, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, ENNReal.toReal_eq_one_iff] at h
  exact ⟨h⟩

-- Mass one and mean equal to the total cost, by induction on the tree.
private lemma mass_mean (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V) (hp : HasBranchProbabilities p t) :
    ∫ _x, (1 : ℝ) ∂estimateLaw c p t = 1 ∧ ∫ x, x ∂estimateLaw c p t = totalCost c t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    obtain ⟨_, _, hpos, hsum, hch⟩ := hp
    rcases eq_or_ne cs [] with rfl | h
    · simp [estimateLaw_leaf, totalCost_node]
    have hprob : ∀ u ∈ cs, IsProbabilityMeasure (estimateLaw c p u) :=
      fun u hu => isProbabilityMeasure_of_integral_one _ (ih u hu (hch u hu)).1
    constructor
    · rw [integral_node c p r cs h (fun u hu => (hpos u hu).le) _ continuous_const]
      calc _ = (cs.map fun u => p (.node r cs) u).sum :=
            congrArg List.sum (List.map_congr_left fun u hu => by
              rw [(ih u hu (hch u hu)).1, mul_one])
        _ = 1 := hsum h
    · have hI := integral_node c p r cs h (fun u hu => (hpos u hu).le) (fun x => x) continuous_id
      rw [hI, totalCost_node]
      have key : ∀ u ∈ cs, p (.node r cs) u * ∫ x, (c r + x / p (.node r cs) u)
          ∂estimateLaw c p u = c r * p (.node r cs) u + totalCost c u := by
        intro u hu
        have := hprob u hu
        have hne := (hpos u hu).ne'
        rw [integral_add (integrable_const _)
            ((integrable_estimateLaw c p u _ continuous_id').div_const _), integral_const,
          integral_div, (ih u hu (hch u hu)).2]
        simp only [probReal_univ, one_smul]
        field_simp
      rw [List.map_congr_left key, List.sum_map_add, List.sum_map_mul_left, hsum h, mul_one]

/-- **Knuth's estimate has mean the total cost, for any real costs and any positive branch
probabilities of sum one.** Let $t$ be a rooted ordered tree whose nodes carry labels in $V$, let
$c : V \to \mathbb{R}$ give each label a cost, and let $p$ give a real number $p(s, u)$ for every
node $s$ and child $u$ of $s$, such that at every node $s$ of $t$ with children the numbers
$p(s, u)$ are positive and sum to $1$ over the children $u$ of $s$. Let $X(t)$ be Knuth's estimate:
$X(t) = c(r)$ if the root $r$ of $t$ has no children, and otherwise $X(t) = c(r) + Y / p(t, u)$,
where a child $u$ of $r$ is drawn with probability $p(t, u)$ and $Y$ has the law of $X(u)$. Then the
law of $X(t)$ is a probability law and the mean of $X(t)$ is the total cost $C(t)$, the sum of the
costs of the nodes of $t$.

Source: in substance, D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of
Computation 29 (1975), 121–136. For a tree of depth one this is the absence of bias of importance
sampling with one sample: C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed.,
Springer, 2004, §3.3. -/
theorem estimate_mean (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V)
    (hp : HasBranchProbabilities p t) :
    IsProbabilityMeasure (estimateLaw c p t) ∧ ∫ x, x ∂estimateLaw c p t = totalCost c t :=
  ⟨isProbabilityMeasure_of_integral_one _ (mass_mean c p t hp).1, (mass_mean c p t hp).2⟩

-- The second moment of an affine image of a probability law.
private lemma integral_affine_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x => x) μ) (h2 : Integrable (fun x => x ^ 2) μ) (a b : ℝ) :
    ∫ x, (a + x / b) ^ 2 ∂μ = a ^ 2 + 2 * a * (∫ x, x ∂μ) / b + (∫ x, x ^ 2 ∂μ) / b ^ 2 := by
  have e : (fun x => (a + x / b) ^ 2) =
      fun x => a ^ 2 + ((2 * a / b) * x + (1 / b ^ 2) * x ^ 2) := by
    funext x; ring
  have i1 : Integrable (fun x => 2 * a / b * x) μ := h1.const_mul _
  have i2 : Integrable (fun x => 1 / b ^ 2 * x ^ 2) μ := h2.const_mul _
  have i3 : Integrable (fun x => 2 * a / b * x + 1 / b ^ 2 * x ^ 2) μ := i1.add i2
  rw [e, integral_add (integrable_const _) i3, integral_add i1 i2, integral_const,
    integral_const_mul, integral_const_mul]
  simp only [probReal_univ, one_smul]
  ring

-- The second moment at a node, from those of its children.
private lemma second_moment (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (r : V)
    (cs : List (EulerTourTree.Tree V)) (hp : HasBranchProbabilities p (.node r cs)) :
    ∫ x, x ^ 2 ∂estimateLaw c p (.node r cs) =
      c r ^ 2 + 2 * c r * (cs.map (totalCost c)).sum +
        (cs.map fun u => (∫ x, x ^ 2 ∂estimateLaw c p u) / p (.node r cs) u).sum := by
  obtain ⟨_, _, hpos, hsum, hch⟩ := hp
  rcases eq_or_ne cs [] with rfl | h
  · simp [estimateLaw_leaf]
  rw [integral_node c p r cs h (fun u hu => (hpos u hu).le) (fun x => x ^ 2) (continuous_pow 2)]
  have key : ∀ u ∈ cs, p (.node r cs) u *
      ∫ x, (c r + x / p (.node r cs) u) ^ 2 ∂estimateLaw c p u =
      c r ^ 2 * p (.node r cs) u + (2 * c r * totalCost c u +
        (∫ x, x ^ 2 ∂estimateLaw c p u) / p (.node r cs) u) := by
    intro u hu
    have hm := mass_mean c p u (hch u hu)
    have := isProbabilityMeasure_of_integral_one _ hm.1
    have hne := (hpos u hu).ne'
    rw [integral_affine_sq _ (integrable_estimateLaw c p u _ continuous_id')
      (integrable_estimateLaw c p u _ (continuous_pow 2)), hm.2]
    field_simp
    ring
  rw [List.map_congr_left key, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left,
    List.sum_map_mul_left, hsum h]
  ring

-- The variance is the second moment minus the square of the total cost.
private lemma variance_eq (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V)
    (hp : HasBranchProbabilities p t) :
    variance id (estimateLaw c p t) = ∫ x, x ^ 2 ∂estimateLaw c p t - totalCost c t ^ 2 := by
  have hm := mass_mean c p t hp
  have := isProbabilityMeasure_of_integral_one _ hm.1
  rw [variance_eq_sub, ← hm.2]
  · simp [Pi.pow_apply]
  · exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_estimateLaw c p t _ (continuous_pow 2))

-- A sum of nonnegative terms vanishes only when every term vanishes.
private lemma eq_zero_of_list_sum_eq_zero {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (∀ u ∈ l, 0 ≤ f u) → (l.map f).sum = 0 → ∀ u ∈ l, f u = 0
  | [], _, _ => by simp
  | a :: l, h, hs => by
    have ha := h a List.mem_cons_self
    have hl : ∀ u ∈ l, 0 ≤ f u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hl0 : 0 ≤ (l.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact hl u hu
    rw [List.map_cons, List.sum_cons] at hs
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg ha hl0).1 hs
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h1
    · exact eq_zero_of_list_sum_eq_zero f l hl h2 u hu

-- A sum of multiples of one measure.
private lemma list_sum_smul_measure {α : Type*} (a : α → ℝ≥0∞) (μ : Measure ℝ) :
    ∀ l : List α, (l.map fun u => a u • μ).sum = (l.map a).sum • μ
  | [] => by simp
  | b :: l => by simp [list_sum_smul_measure a μ l, add_smul]

-- A sum of nonnegative reals commutes with the passage to extended reals.
private lemma list_sum_ofReal {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (∀ u ∈ l, 0 ≤ f u) →
      (l.map fun u => ENNReal.ofReal (f u)).sum = ENNReal.ofReal (l.map f).sum
  | [], _ => by simp
  | b :: l, h => by
    have hl : ∀ u ∈ l, 0 ≤ f u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hl0 : 0 ≤ (l.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact hl u hu
    rw [List.map_cons, List.sum_cons, list_sum_ofReal f l hl, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add (h b List.mem_cons_self) hl0]

-- With probabilities proportional to the subtree costs, the estimate is surely the total cost.
private lemma estimateLaw_eq_dirac (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V)
    (hp : HasBranchProbabilities p t) (hc : IsCostProportional c p t) :
    estimateLaw c p t = Measure.dirac (totalCost c t) := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    obtain ⟨_, _, hpos, hsum, hch⟩ := hp
    obtain ⟨_, _, hprop, hcch⟩ := hc
    rcases eq_or_ne cs [] with rfl | h
    · simp [estimateLaw_leaf, totalCost_node]
    rw [estimateLaw_node c p r cs h, totalCost_node]
    have key : ∀ u ∈ cs, ENNReal.ofReal (p (.node r cs) u) •
        (estimateLaw c p u).map (fun x => c r + x / p (.node r cs) u) =
        ENNReal.ofReal (p (.node r cs) u) • Measure.dirac (c r + (cs.map (totalCost c)).sum) := by
      intro u hu
      rw [ih u hu (hch u hu) (hcch u hu), Measure.map_dirac' (by fun_prop), hprop u hu,
        mul_div_cancel_left₀ _ (hpos u hu).ne']
    rw [List.map_congr_left key, list_sum_smul_measure (fun u => ENNReal.ofReal (p (.node r cs) u)),
      list_sum_ofReal (fun u => p (.node r cs) u) _ (fun u hu => (hpos u hu).le), hsum h,
      ENNReal.ofReal_one, one_smul]

/-- **The uniform choice gives positive branch probabilities of sum one on every tree.** Let $t$ be
a rooted ordered tree whose nodes carry labels, and give each child $u$ of a node $s$ with $k$
children the number $1/k$. Then at every node of $t$ with children these numbers are positive and
sum to $1$ over the children, a subtree that occurs several times among the children being counted
once for each occurrence.

Source: the choice of D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of
Computation 29 (1975), 121–136. -/
theorem hasBranchProbabilities_uniformChoice (t : EulerTourTree.Tree V) :
    HasBranchProbabilities uniformChoice t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    refine .node r cs (fun u hu => ?_) (fun h => ?_) ih
    · have : 0 < cs.length := List.length_pos_of_mem hu
      simp only [uniformChoice, EulerTourTree.Tree.children_node]
      positivity
    · have : (cs.length : ℝ) ≠ 0 := by simpa using h
      simp only [uniformChoice, EulerTourTree.Tree.children_node, List.map_const',
        List.sum_replicate, nsmul_eq_mul]
      field_simp

-- With unit costs the total cost is the number of nodes.
private lemma totalCost_one (t : EulerTourTree.Tree V) : totalCost (fun _ => 1) t = size t := by
  simp [totalCost, EulerTourTree.Tree.vertices_length]

/-- **With unit costs and the uniform choice of a child, Knuth's estimate has mean the number of
nodes.** Let $t$ be a rooted ordered tree whose nodes carry labels, and let $n$ be its number of
nodes. Let $X(t) = 1$ if the root of $t$ has no children, and otherwise $X(t) = 1 + k Y$, where $k$
is the number of children of the root, a child $u$ is drawn with probability $1/k$, a subtree that
occurs several times among the children being drawn once for each occurrence, and $Y$ has the law of
$X(u)$. Then the mean of $X(t)$ is $n$.

Source: D. E. Knuth, *Estimating the efficiency of backtrack programs*, Mathematics of Computation
29 (1975), 121–136. -/
theorem estimate_mean_uniform (t : EulerTourTree.Tree V) :
    ∫ x, x ∂estimateLaw (fun _ => 1) uniformChoice t = size t := by
  rw [(estimate_mean _ _ t (hasBranchProbabilities_uniformChoice t)).2, totalCost_one]

/-- **Second moment and variance of Knuth's estimate, node by node, for any real costs and any
positive branch probabilities of sum one.** Let $t$ be a rooted ordered tree whose nodes carry
labels in $V$, let $c : V \to \mathbb{R}$ give each label a cost, and let $p$ give a real number
$p(s, u)$ for every node $s$ and child $u$ of $s$, such that at every node $s$ of $t$ with children
the numbers $p(s, u)$ are positive and sum to $1$ over the children $u$ of $s$. Let $X(t)$ be
Knuth's estimate: $X(t) = c(r)$ if the root $r$ of $t$ has no children, and otherwise
$X(t) = c(r) + Y / p(t, u)$, where a child $u$ of $r$ is drawn with probability $p(t, u)$ and $Y$
has the law of $X(u)$. Write $C(s)$ for the total cost of a subtree $s$, the sum of the costs of its
nodes, let the sums below run over the children $u$ of $r$, a subtree that occurs several times
among them being counted once for each occurrence, and let $S = \sum_u C(u)$. Then
$$\mathbb{E}\, X(t)^2 = c(r)^2 + 2\, c(r)\, S + \sum_u \frac{\mathbb{E}\, X(u)^2}{p(t, u)}$$
and
$$\operatorname{Var} X(t) = \sum_u \frac{\operatorname{Var} X(u) + C(u)^2}{p(t, u)} - S^2.$$
When $r$ has no children these read $\mathbb{E}\, X(t)^2 = c(r)^2$ and
$\operatorname{Var} X(t) = 0$.

Source: in substance, for a tree of depth one, the variance of importance sampling with one sample:
C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004, §3.3.
Derived here: the recursion on every tree, with the proof. -/
theorem estimate_second_moment (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (r : V)
    (cs : List (EulerTourTree.Tree V)) (hp : HasBranchProbabilities p (.node r cs)) :
    ∫ x, x ^ 2 ∂estimateLaw c p (.node r cs) =
        c r ^ 2 + 2 * c r * (cs.map (totalCost c)).sum +
          (cs.map fun u => (∫ x, x ^ 2 ∂estimateLaw c p u) / p (.node r cs) u).sum ∧
      variance id (estimateLaw c p (.node r cs)) =
        (cs.map fun u => (variance id (estimateLaw c p u) + totalCost c u ^ 2) /
          p (.node r cs) u).sum - (cs.map (totalCost c)).sum ^ 2 := by
  refine ⟨second_moment c p r cs hp, ?_⟩
  have hch : ∀ u ∈ cs, HasBranchProbabilities p u := by
    obtain ⟨_, _, _, _, hch⟩ := hp
    exact hch
  rw [variance_eq c p _ hp, second_moment c p r cs hp, totalCost_node]
  have key : ∀ u ∈ cs, (variance id (estimateLaw c p u) + totalCost c u ^ 2) / p (.node r cs) u =
      (∫ x, x ^ 2 ∂estimateLaw c p u) / p (.node r cs) u := by
    intro u hu
    rw [variance_eq c p u (hch u hu)]
    ring
  rw [List.map_congr_left key]
  ring

-- When the variance vanishes, the probabilities are proportional to the subtree costs.
private lemma isCostProportional_of_variance (c : V → ℝ)
    (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V) (hp : HasBranchProbabilities p t)
    (hv : variance id (estimateLaw c p t) = 0) : IsCostProportional c p t := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    have hB := (estimate_second_moment c p r cs hp).2
    obtain ⟨_, _, hpos, hsum, hch⟩ := hp
    rcases eq_or_ne cs [] with rfl | h
    · exact .node r [] (by simp) (by simp)
    set S := (cs.map (totalCost c)).sum with hS
    have split : ∀ u ∈ cs, (variance id (estimateLaw c p u) + totalCost c u ^ 2) /
        p (.node r cs) u = (variance id (estimateLaw c p u) / p (.node r cs) u +
          (totalCost c u - S * p (.node r cs) u) ^ 2 / p (.node r cs) u) +
        ((2 * S) * totalCost c u + (-S ^ 2) * p (.node r cs) u) := by
      intro u hu
      have := (hpos u hu).ne'
      field_simp
      ring
    rw [hB, List.map_congr_left split, List.sum_map_add, List.sum_map_add, List.sum_map_add,
      List.sum_map_mul_left, List.sum_map_mul_left, hsum h, ← hS] at hv
    have hv' : (cs.map fun u => variance id (estimateLaw c p u) / p (.node r cs) u +
        (totalCost c u - S * p (.node r cs) u) ^ 2 / p (.node r cs) u).sum = 0 := by
      rw [List.sum_map_add]
      linear_combination hv
    have hnn : ∀ u ∈ cs, 0 ≤ variance id (estimateLaw c p u) / p (.node r cs) u +
        (totalCost c u - S * p (.node r cs) u) ^ 2 / p (.node r cs) u := fun u hu =>
      add_nonneg (div_nonneg (variance_nonneg _ _) (hpos u hu).le)
        (div_nonneg (sq_nonneg _) (hpos u hu).le)
    have h0 := eq_zero_of_list_sum_eq_zero _ cs hnn hv'
    have hboth : ∀ u ∈ cs, variance id (estimateLaw c p u) = 0 ∧
        totalCost c u = p (.node r cs) u * S := by
      intro u hu
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
        (div_nonneg (variance_nonneg _ _) (hpos u hu).le)
        (div_nonneg (sq_nonneg _) (hpos u hu).le)).1 (h0 u hu)
      have h3 := (div_eq_zero_iff.1 h2).resolve_right (hpos u hu).ne'
      have h4 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h3
      exact ⟨(div_eq_zero_iff.1 h1).resolve_right (hpos u hu).ne', by linarith⟩
    exact .node r cs (fun u hu => (hboth u hu).2) fun u hu => ih u hu (hch u hu) (hboth u hu).1

/-- **Knuth's estimate is the total cost with probability one exactly when every child is drawn with
a probability proportional to the cost of its subtree, for any real costs and any positive branch
probabilities of sum one.** Let $t$ be a rooted ordered tree whose nodes carry labels in $V$, let
$c : V \to \mathbb{R}$ give each label a cost, and let $p$ give a real number $p(s, u)$ for every
node $s$ and child $u$ of $s$, such that at every node $s$ of $t$ with children the numbers
$p(s, u)$ are positive and sum to $1$ over the children $u$ of $s$. Let $X(t)$ be Knuth's estimate:
$X(t) = c(r)$ if the root $r$ of $t$ has no children, and otherwise $X(t) = c(r) + Y / p(t, u)$,
where a child $u$ of $r$ is drawn with probability $p(t, u)$ and $Y$ has the law of $X(u)$. Write
$C(s)$ for the total cost of a subtree $s$, the sum of the costs of its nodes. Then the law of
$X(t)$ is the point mass at $C(t)$ if and only if at every node $s$ of $t$ each child $u$ of $s$
satisfies $C(u) = p(s, u) \sum_w C(w)$, the sum running over the children $w$ of $s$. When the costs
of the children of $s$ sum to a number other than $0$, this condition says
$p(s, u) = C(u) / \sum_w C(w)$; when they sum to $0$, it says that every child of $s$ has total cost
$0$.

Source: in substance, for a tree of depth one whose leaves have costs of one sign, the "if"
direction is the choice of the importance law proportional to the integrand, which gives an estimate
of variance zero: C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer,
2004, §3.3. Derived here: the equivalence on every tree and for any real costs, with the proof. -/
theorem estimate_exact_iff (c : V → ℝ) (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ)
    (t : EulerTourTree.Tree V)
    (hp : HasBranchProbabilities p t) :
    estimateLaw c p t = Measure.dirac (totalCost c t) ↔ IsCostProportional c p t := by
  refine ⟨fun h => isCostProportional_of_variance c p t hp ?_, estimateLaw_eq_dirac c p t hp⟩
  rw [h]
  exact variance_dirac _

-- The comb of depth h has 2h + 1 nodes.
private lemma size_comb (h : ℕ) : size (comb h) = 2 * h + 1 := by
  induction h with
  | zero => simp [comb, size]
  | succ h ih =>
    simp only [comb, size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    omega

-- The second moment of Knuth's estimate on the comb of depth h.
private lemma second_moment_comb (h : ℕ) :
    ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb h) =
      12 * 2 ^ h - 4 * h - 11 := by
  induction h with
  | zero => simp [comb, estimateLaw_leaf]; norm_num
  | succ h ih =>
    rw [show comb (h + 1) = .node () [.node () [], comb h] from rfl,
      second_moment _ _ _ _ (hasBranchProbabilities_uniformChoice _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, totalCost_one,
      size_comb, ih, estimateLaw_leaf, uniformChoice, EulerTourTree.Tree.children_node,
      List.length_cons, List.length_nil]
    simp [size]
    ring

/-- **On the comb of depth $h$, Knuth's estimate with unit costs and the uniform choice has second
moment $12 \cdot 2^h - 4h - 11$, and its variance divided by the square of the number of nodes tends
to infinity.** The comb of depth $0$ is a single node, and the comb of depth $h + 1$ is a root with
two children, a single node followed by the comb of depth $h$. Let $X_h$ be Knuth's estimate on the
comb of depth $h$ with unit costs and the uniform choice: $X = 1$ at a single node, and otherwise
$X = 1 + 2Y$, where one of the two children $u$ is drawn with probability $1/2$ and $Y$ has the law
of the estimate on $u$. Then for every $h \ge 0$ the comb of depth $h$ has $2h + 1$ nodes and
$\mathbb{E}\, X_h^2 = 12 \cdot 2^h - 4h - 11$, and $\operatorname{Var} X_h / (2h + 1)^2$ tends to
infinity as $h$ tends to infinity.

Source: derived here, with the proof. -/
theorem comb_estimate :
    (∀ h : ℕ, size (comb h) = 2 * h + 1 ∧
      ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb h) =
        12 * 2 ^ h - 4 * h - 11) ∧
    Tendsto (fun h : ℕ => variance id (estimateLaw (fun _ => 1) uniformChoice (comb h)) /
      (size (comb h) : ℝ) ^ 2) atTop atTop := by
  refine ⟨fun h => ⟨size_comb h, second_moment_comb h⟩, ?_⟩
  -- the square of the size over the power of two tends to zero
  have h0 : Tendsto (fun h : ℕ => (2 * (h : ℝ) + 1) ^ 2 / 2 ^ h) atTop (nhds 0) := by
    have t2 := tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    have t1 := tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two
    have := ((t2.const_mul 4).add (t1.const_mul 4)).add t0
    simp only [mul_zero, add_zero] at this
    refine this.congr fun h => ?_
    field_simp
    ring
  have hg : Tendsto (fun h : ℕ => (2 : ℝ) ^ h / (2 * h + 1) ^ 2) atTop atTop := by
    have := (tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun h =>
      Set.mem_Ioi.2 (by positivity)⟩).inv_tendsto_nhdsGT_zero
    refine this.congr fun h => ?_
    simp [inv_div]
  refine tendsto_atTop_mono (fun h => ?_)
    ((hg.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add (tendsto_const_nhds (x := -12)))
  rw [variance_eq _ _ _ (hasBranchProbabilities_uniformChoice _), second_moment_comb,
    totalCost_one, size_comb]
  push_cast
  have hh : (0 : ℝ) ≤ h := h.cast_nonneg
  have hs : (0 : ℝ) < (2 * h + 1) ^ 2 := by positivity
  rw [← sub_nonneg]
  have e : ((12 : ℝ) * 2 ^ h - 4 * h - 11 - (2 * h + 1) ^ 2) / (2 * h + 1) ^ 2 -
      (12 * (2 ^ h / (2 * h + 1) ^ 2) + -12) =
      (11 * (2 * h + 1) ^ 2 - 4 * h - 11) / (2 * h + 1) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by nlinarith) hs.le

end Cslib.Algorithms.Lean.TreeSizeEstimate
