/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.TreeSizeEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for Knuth's estimate of the size of a search tree

Every hypothesis of the theorems is proved in these tests.

* The law of the estimate is a finite sum of point masses, for every tree, cost and rule.
* A tree of six nodes, a root with a leaf and a node with three leaves: with unit costs and the
  uniform choice the mean of the estimate is $6$, its second moment $45$ and its variance $9$,
  and it is not the number of nodes with probability one; on the node with three leaves the
  second moment is $16$ and the variance $0$.
* Drawing each child with a probability proportional to its number of nodes gives, with unit
  costs, the number of nodes with probability one, on every tree; on the tree of six nodes the
  root draws its children with probabilities $1/5$ and $4/5$.
* Costs whose total is $0$: a root of cost $0$ with two leaves of costs $1$ and $-1$ has total
  cost $0$, and the uniform choice does not give $0$ with probability one.
* A single node: the estimate is its cost with probability one.
* The comb of depth $h$ for $h = 0, 1, 2, 3$: second moments $1$, $9$, $29$ and $73$; the
  variance divided by the square of the number of nodes eventually exceeds $1$.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open Cslib.Algorithms.Lean.TreeSizeEstimate
open Cslib.Algorithms.Lean.EulerTourTree.Tree (size children_node vertices_node)

namespace Cslib.Algorithms.Lean.TreeSizeEstimate.Test

variable {V : Type*}

/-! ### The law is a finite sum of point masses -/

-- The weights and points of the law of the estimate, by the recursion of its definition.
private noncomputable def atoms (c : V → ℝ)
    (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) :
    EulerTourTree.Tree V → List (ℝ≥0∞ × ℝ)
  | .node r cs =>
    if cs = [] then [(1, c r)]
    else cs.flatMap fun u => (atoms c p u).map fun a =>
      (ENNReal.ofReal (p (.node r cs) u) * a.1, c r + a.2 / p (.node r cs) u)

-- The image of a finite sum of point masses under a measurable map, scaled.
private lemma smul_map_sum_dirac (w : ℝ≥0∞) (g : ℝ → ℝ) (hg : Measurable g) :
    ∀ l : List (ℝ≥0∞ × ℝ), w • ((l.map fun a => a.1 • Measure.dirac a.2).sum).map g =
      ((l.map fun a => (w * a.1, g a.2)).map fun a => a.1 • Measure.dirac a.2).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, Measure.map_add _ _ hg, smul_add,
      smul_map_sum_dirac w g hg l, Measure.map_smul, Measure.map_dirac' hg, smul_smul]
    · simp
    · exact hg.aemeasurable

-- The law of Knuth's estimate is a finite sum of point masses: for every tree, cost and rule it
-- is a finite sum of weights in [0, ∞] times point masses at real numbers.
private theorem estimateLaw_eq_sum_dirac (c : V → ℝ)
    (p : EulerTourTree.Tree V → EulerTourTree.Tree V → ℝ) (t : EulerTourTree.Tree V) :
    estimateLaw c p t = ((atoms c p t).map fun a => a.1 • Measure.dirac a.2).sum := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rcases eq_or_ne cs [] with rfl | h
    · rw [estimateLaw.eq_1, atoms.eq_1]
      simp
    rw [estimateLaw.eq_1, atoms.eq_1]
    simp only [h, ↓reduceIte]
    -- a general list of children, all of them satisfying the claim
    have key : ∀ l : List (EulerTourTree.Tree V), (∀ u ∈ l, u ∈ cs) →
        (l.map fun u => ENNReal.ofReal (p (.node r cs) u) •
          (estimateLaw c p u).map (fun x => c r + x / p (.node r cs) u)).sum =
        ((l.flatMap fun u => (atoms c p u).map fun a =>
          (ENNReal.ofReal (p (.node r cs) u) * a.1, c r + a.2 / p (.node r cs) u)).map
            fun a => a.1 • Measure.dirac a.2).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons u l ihl =>
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
          ihl fun w hw => hl w (List.mem_cons_of_mem _ hw), ih u (hl u List.mem_cons_self),
          smul_map_sum_dirac _ _ (by fun_prop)]
    exact key cs fun u hu => hu

/-! ### A tree of six nodes with the uniform choice -/

-- A single node with label `r`.
private abbrev leaf (r : ℕ) : EulerTourTree.Tree ℕ := .node r []

-- A root with a leaf and a node with three leaves.
private def sixNodes : EulerTourTree.Tree ℕ :=
  .node 0 [leaf 1, .node 2 [leaf 3, leaf 4, leaf 5]]

example : size sixNodes = 6 := by
  simp [sixNodes, EulerTourTree.Tree.size.eq_1]

-- Knuth's estimate counts the six nodes on average.
example : ∫ x, x ∂estimateLaw (fun _ => 1) uniformChoice sixNodes = 6 := by
  rw [estimate_mean_uniform]
  simp [sixNodes, EulerTourTree.Tree.size.eq_1]

-- The second moment of the estimate at a single node with unit costs is 1.
private lemma second_moment_leaf (p : EulerTourTree.Tree ℕ → EulerTourTree.Tree ℕ → ℝ)
    (r : ℕ) : ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) p (leaf r) = 1 := by
  rw [(estimate_second_moment _ p r [] (.node r [] (by simp) (by simp) (by simp))).1]
  norm_num

-- The node with three leaves: second moment 1 + 2 * 3 + 3 * 3 = 16.
private lemma second_moment_three :
    ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice
      (.node 2 [leaf 3, leaf 4, leaf 5]) = 16 := by
  rw [(estimate_second_moment _ _ 2 _ (hasBranchProbabilities_uniformChoice _)).1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, second_moment_leaf,
    uniformChoice, children_node, List.length_cons, List.length_nil]
  norm_num [totalCost, vertices_node]

-- On the tree of six nodes, with unit costs and the uniform choice, the second moment of Knuth's
-- estimate is 45 and its variance 9.
private theorem sixNodes_second_moment :
    ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice sixNodes = 45 ∧
      variance id (estimateLaw (fun _ => 1) uniformChoice sixNodes) = 9 := by
  have h := estimate_second_moment (fun _ => (1 : ℝ)) uniformChoice 0
    [leaf 1, .node 2 [leaf 3, leaf 4, leaf 5]] (hasBranchProbabilities_uniformChoice _)
  have hv3 : variance id (estimateLaw (fun _ => 1) uniformChoice
      (.node 2 [leaf 3, leaf 4, leaf 5])) = 0 := by
    rw [(estimate_second_moment _ _ 2 _ (hasBranchProbabilities_uniformChoice _)).2]
    have hl : ∀ r, variance id (estimateLaw (fun _ => (1 : ℝ)) uniformChoice (leaf r)) = 0 := by
      intro r
      rw [(estimate_second_moment _ _ r [] (hasBranchProbabilities_uniformChoice _)).2]
      simp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl, uniformChoice,
      children_node, List.length_cons, List.length_nil]
    norm_num [totalCost, vertices_node]
  have hl1 : variance id (estimateLaw (fun _ => (1 : ℝ)) uniformChoice (leaf 1)) = 0 := by
    rw [(estimate_second_moment _ _ 1 [] (hasBranchProbabilities_uniformChoice _)).2]
    simp
  refine ⟨?_, ?_⟩
  · rw [sixNodes, h.1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, second_moment_leaf,
      second_moment_three, uniformChoice, children_node, List.length_cons, List.length_nil]
    norm_num [totalCost, vertices_node]
  · rw [sixNodes, h.2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl1, hv3,
      uniformChoice, children_node, List.length_cons, List.length_nil]
    norm_num [totalCost, vertices_node]

-- The uniform choice does not give the number of nodes with probability one on this tree.
example : estimateLaw (fun _ => 1) uniformChoice sixNodes ≠ Measure.dirac 6 := by
  intro h
  have h6 : totalCost (fun _ => (1 : ℝ)) sixNodes = 6 := by
    norm_num [totalCost, sixNodes, vertices_node]
  rw [← h6, estimate_exact_iff _ _ _ (hasBranchProbabilities_uniformChoice _)] at h
  obtain ⟨_, _, hprop, _⟩ := h
  have := hprop (leaf 1) (by simp)
  norm_num [totalCost, vertices_node, uniformChoice] at this

/-! ### Probabilities proportional to the numbers of nodes -/

-- Each child is drawn with a probability proportional to its number of nodes.
private noncomputable def sizeChoice (s u : EulerTourTree.Tree V) : ℝ :=
  size u / (s.children.map size).sum

-- With unit costs the total cost is the number of nodes.
private lemma totalCost_one (t : EulerTourTree.Tree V) :
    totalCost (fun _ => 1) t = size t := by
  simp [totalCost, EulerTourTree.Tree.vertices_length]

-- Drawing each child with a probability proportional to its number of nodes makes Knuth's estimate
-- with unit costs equal to the number of nodes with probability one, on every tree.
private theorem sizeChoice_exact (t : EulerTourTree.Tree V) :
    estimateLaw (fun _ => 1) sizeChoice t = Measure.dirac (size t : ℝ) := by
  have hpos : ∀ (r : V) (cs : List (EulerTourTree.Tree V)), cs ≠ [] →
      (0 : ℝ) < ((cs.map size).sum : ℕ) := by
    intro r cs h
    obtain ⟨u, us, rfl⟩ := List.exists_cons_of_ne_nil h
    have := EulerTourTree.Tree.size_pos u
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    positivity
  have hp : ∀ t : EulerTourTree.Tree V, HasBranchProbabilities sizeChoice t := by
    intro t
    induction t using EulerTourTree.Tree.children_ind with
    | node r cs ih =>
      refine .node r cs (fun u hu => ?_) (fun h => ?_) ih
      · have := EulerTourTree.Tree.size_pos u
        have := hpos r cs (List.ne_nil_of_mem hu)
        simp only [sizeChoice, children_node]
        positivity
      · have h0 := (hpos r cs h).ne'
        simp only [sizeChoice, children_node, div_eq_mul_inv]
        rw [List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]
        exact mul_inv_cancel₀ (by rwa [Nat.cast_list_sum, List.map_map] at h0)
  have hc : ∀ t : EulerTourTree.Tree V, IsCostProportional (fun _ => 1) sizeChoice t := by
    intro t
    induction t using EulerTourTree.Tree.children_ind with
    | node r cs ih =>
      refine .node r cs (fun u hu => ?_) ih
      have h0 := (hpos r cs (List.ne_nil_of_mem hu)).ne'
      have hsum : (cs.map (totalCost fun _ => 1)).sum = ((cs.map size).sum : ℕ) := by
        rw [Nat.cast_list_sum, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun w _ => totalCost_one w)
      rw [hsum, totalCost_one, sizeChoice, children_node, div_mul_cancel₀ _ h0]
  rw [(estimate_exact_iff _ _ t (hp t)).2 (hc t), totalCost_one]

-- On the tree of six nodes the root draws its two children with probabilities 1/5 and 4/5.
example : sizeChoice sixNodes (leaf 1) = 1 / 5 ∧
    sizeChoice sixNodes (.node 2 [leaf 3, leaf 4, leaf 5]) = 4 / 5 := by
  simp [sizeChoice, sixNodes, EulerTourTree.Tree.size.eq_1]

example : estimateLaw (fun _ => 1) sizeChoice sixNodes = Measure.dirac 6 := by
  rw [sizeChoice_exact]
  simp [sixNodes, EulerTourTree.Tree.size.eq_1]

/-! ### Costs whose total is zero -/

-- Costs $1$ and $-1$ for the labels $1$ and $2$, and $0$ for the other labels.
private def signCost (n : ℕ) : ℝ := if n = 1 then 1 else if n = 2 then -1 else 0

-- The total cost of a root of cost 0 with leaves of costs 1 and -1 is 0 and so is the mean.
example : totalCost signCost (.node 0 [leaf 1, leaf 2]) = 0 ∧
    ∫ x, x ∂estimateLaw signCost uniformChoice (.node 0 [leaf 1, leaf 2]) = 0 := by
  have h0 : totalCost signCost (.node 0 [leaf 1, leaf 2]) = 0 := by
    norm_num [totalCost, vertices_node, signCost]
  exact ⟨h0, h0 ▸ (estimate_mean _ _ _ (hasBranchProbabilities_uniformChoice _)).2⟩

-- With children of costs summing to 0, the estimate is not 0 with probability one.
example : estimateLaw signCost uniformChoice (.node 0 [leaf 1, leaf 2]) ≠ Measure.dirac 0 := by
  intro h
  have h0 : totalCost signCost (.node 0 [leaf 1, leaf 2]) = 0 := by
    norm_num [totalCost, vertices_node, signCost]
  rw [← h0, estimate_exact_iff _ _ _ (hasBranchProbabilities_uniformChoice _)] at h
  obtain ⟨_, _, hprop, _⟩ := h
  have := hprop (leaf 1) (by simp)
  norm_num [totalCost, vertices_node, signCost] at this

/-! ### A single node -/

-- At a single node the estimate is its cost with probability one, for every rule.
example (c : ℕ → ℝ) (p : EulerTourTree.Tree ℕ → EulerTourTree.Tree ℕ → ℝ) (r : ℕ) :
    estimateLaw c p (leaf r) = Measure.dirac (c r) := by
  have h := (estimate_exact_iff c p (leaf r) (.node r [] (by simp) (by simp) (by simp))).2
    (.node r [] (by simp) (by simp))
  rwa [show totalCost c (leaf r) = c r by simp [totalCost, vertices_node]]
    at h

/-! ### The comb -/

example : (∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb 0) = 1) ∧
    (∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb 1) = 9) ∧
    (∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb 2) = 29) ∧
    ∫ x, x ^ 2 ∂estimateLaw (fun _ => 1) uniformChoice (comb 3) = 73 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(comb_estimate.1 _).2] <;> norm_num

example : size (comb 3) = 7 := (comb_estimate.1 3).1

-- The variance divided by the square of the number of nodes eventually exceeds 1.
example : ∀ᶠ h : ℕ in atTop,
    1 < variance id (estimateLaw (fun _ => 1) uniformChoice (comb h)) / (size (comb h) : ℝ) ^ 2 :=
  comb_estimate.2.eventually_gt_atTop 1

end Cslib.Algorithms.Lean.TreeSizeEstimate.Test
