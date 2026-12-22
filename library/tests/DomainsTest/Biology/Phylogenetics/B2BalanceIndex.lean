/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.B2BalanceIndex
public import Domains.Biology.Phylogenetics.B2Index
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Shao–Sokal $B_2$ balance index and random rooted trees

* The one-vertex tree has index $0$.
* The base cases of the three laws: the Markov branching law for one leaf is the point mass at the
  one-leaf tree, a Galton–Watson tree cut after $0$ generations is its root, and the one-vertex
  tree has Galton–Watson probability $\mathbb P(Y_0 = 0)$; under the critical binary law it has
  probability $1/2$.
* A cherry: the walk stops at each of its two leaves with probability $1/2$, both leaves have depth
  $1$, its index is $1$, it is the tree read from the drawing of a cherry with labels $0$ and $1$,
  and that drawing gives the rooted binary phylogenetic tree on $\{0, 1\}$ index $1$.
* For the index of finite directed graphs of `Domains.Biology.Phylogenetics.B2Index`: the
  phylogeny with one vertex and no edge has visit weight $1$ at that vertex and index $0$.
* A finite rooted phylogeny on six vertices in which the root has two children, each with two
  leaves as children, and the two children share their middle leaf: the graph has no directed
  cycle and the root is its only vertex without incoming edges, the shared leaf has visit weight
  $1/2$, and the index is $3/2$.
* The hypotheses of the Yule and critical binary clauses of the wanted statement can be met:
  root-split laws with $q_n(k) = 1/(n - 1)$ on $\{1, \dots, n - 1\}$, and a law on $\mathbb N$ with
  mass $1/2$ at $0$ and at $2$.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.B2BalanceIndex

open Domains.Biology.Phylogenetics.B2BalanceIndex Domains.Biology.Phylogenetics.CollessLikeIndices
open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics
open scoped ENNReal

/-! ### Rooted trees -/

-- The one-vertex tree has index `0`.
example : b2Index (.node []) = 0 := by
  simp [b2Index_def, exitProbs_node_nil]

-- The base cases of the three laws, and the one-vertex tree under the critical binary law.
example (q Y : ℕ → PMF ℕ) (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) :
    markovBranching q 1 = PMF.pure (.leaf ()) ∧ galtonWatson Y 0 = PMF.pure (.node []) ∧
      galtonWatsonProb Y (.node []) = Y 0 0 ∧ criticalGaltonWatson ν h0 h2 (.node []) = 2⁻¹ := by
  refine ⟨?_, galtonWatson_zero Y, ?_, ?_⟩
  · rw [markovBranching_def]
    simp
  · simp [galtonWatsonProb_node]
  · simpa [criticalGaltonWatson_apply, galtonWatsonProb_node] using h0

-- The cherry, read from a drawing, and the index of its rooted binary phylogenetic tree.
example : exitProbs (.node [.node [], .node []]) = [1 / 2, 1 / 2] ∧
    leafDepths (.node [.node [], .node []]) = [1, 1] ∧ b2Index (.node [.node [], .node []]) = 1 ∧
    ofPlaneTree (.node (.leaf 0) (.leaf 1) : PlaneTree ℕ) = .node [.node [], .node []] ∧
    binaryB2Index (X := ({0, 1} : Finset ℕ))
      ⟦⟨.node (.leaf 0) (.leaf 1), by simp [PlaneTree.leaves]⟩⟧ = 1 := by
  have hp : exitProbs (.node [.node [], .node []]) = [1 / 2, 1 / 2] := by
    rw [exitProbs_node_of_ne_nil (List.cons_ne_nil _ _)]
    norm_num [exitProbs_node_nil]
  have hb : b2Index (.node [.node [], .node []]) = 1 := by
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [b2Index_def, hp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Real.negMulLog, one_div,
      Real.log_inv]
    field_simp
    ring
  have hr : ofPlaneTree (.node (.leaf 0) (.leaf 1) : PlaneTree ℕ) = .node [.node [], .node []] :=
    rfl
  refine ⟨hp, ?_, hb, hr, ?_⟩
  · rw [leafDepths_node_of_ne_nil (List.cons_ne_nil _ _)]
    simp [leafDepths_node_nil]
  · refine (binaryB2Index_mk _).trans ?_
    change b2Index (ofPlaneTree (.node (.leaf 0) (.leaf 1) : PlaneTree ℕ)) = 1
    rw [hr]
    exact hb

/-! ### The index of finite rooted phylogenies -/

-- The phylogeny with one vertex and no edge: visit weight `1` at its vertex, and index `0`.
example : B2Index.visitProb (⊥ : Digraph Unit) () () = 1 ∧
    B2Index.b2Index (⊥ : Digraph Unit) () = 0 := by
  have hac : (⊥ : Digraph Unit).IsAcyclic := fun v h => by
    obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.mp h
    simp at hw
  have hv : B2Index.visitProb (⊥ : Digraph Unit) () () = 1 :=
    B2Index.visitProb_self hac fun u h => by simp at h
  refine ⟨hv, ?_⟩
  have hl : (⊥ : Digraph Unit).leaves = {()} := by decide
  rw [B2Index.b2Index, hl, Finset.sum_singleton, hv]
  simp

-- The phylogeny `0 → 1, 0 → 2, 1 → 3, 1 → 4, 2 → 4, 2 → 5`.
@[nolint docBlame] def diamond : Digraph (Fin 6) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5)} : Finset (Fin 6 × Fin 6))

instance instDecidableRelDiamondAdj : DecidableRel diamond.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈
    ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5)} : Finset (Fin 6 × Fin 6))))

private theorem diamond_adj (u v : Fin 6) : diamond.Adj u v ↔
    (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5)} : Finset (Fin 6 × Fin 6)) :=
  Iff.rfl

private theorem diamond_isAcyclic : diamond.IsAcyclic := by
  have hlt : ∀ u v : Fin 6, diamond.Adj u v → u < v := by decide
  have key : ∀ u w, Relation.TransGen diamond.Adj u w → u < w := by
    intro u w huw
    induction huw with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact ih.trans (hlt _ _ h)
  exact fun v h => lt_irrefl v (key v v h)

private theorem diamond_leaves : diamond.leaves = {3, 4, 5} := by
  decide

-- The visit weights from the root `0` are `1, 1/2, 1/2, 1/4, 1/2, 1/4`.
private theorem diamond_visitProb (w : Fin 6) :
    B2Index.visitProb diamond 0 w = ![1, 1 / 2, 1 / 2, 1 / 4, 1 / 2, 1 / 4] w := by
  have hcard : ∀ u : Fin 6, (Finset.univ.filter (diamond.Adj u)).card = if u ≤ 2 then 2 else 0 := by
    decide
  refine (B2Index.visitProb_unique diamond_isAcyclic _ (fun v => ?_) w).symm
  simp only [hcard]
  fin_cases v <;> simp [Fin.sum_univ_six, diamond_adj] <;> norm_num

-- The phylogeny has no directed cycle, its only vertex without incoming edges is `0`, the shared
-- leaf `4` has visit weight `1/2` from `0`, and the index from `0` is `3/2`.
example : diamond.IsAcyclic ∧ diamond.roots = {0} ∧ B2Index.visitProb diamond 0 4 = 1 / 2 ∧
    B2Index.b2Index diamond 0 = 3 / 2 := by
  refine ⟨diamond_isAcyclic, by decide, by rw [diamond_visitProb]; rfl, ?_⟩
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e3 : B2Index.visitProb diamond 0 3 = 1 / 4 := by rw [diamond_visitProb]; rfl
  have e4 : B2Index.visitProb diamond 0 4 = 1 / 2 := by rw [diamond_visitProb]; rfl
  have e5 : B2Index.visitProb diamond 0 5 = 1 / 4 := by rw [diamond_visitProb]; rfl
  rw [B2Index.b2Index_eq_sum_negMulLog, diamond_leaves]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, e3, e4, e5, Real.negMulLog, one_div, Real.log_inv, h4]
  field_simp
  ring

/-! ### The hypotheses of the wanted statement can be met -/

-- Root-split laws with `q n k = 1/(n - 1)` on `{1, …, n - 1}`.
example : ∃ q : ℕ → PMF ℕ, ∀ n, 2 ≤ n → ∀ k ∈ Finset.Icc 1 (n - 1),
    q n k = ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsum (n : ℕ) (hn : 2 ≤ n) :
      ∑ k ∈ Finset.Icc 1 (n - 1), ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp)
  refine ⟨fun n => if h : 2 ≤ n then
    PMF.ofFinset (fun k => if k ∈ Finset.Icc 1 (n - 1) then ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      (Finset.Icc 1 (n - 1)) (by rw [Finset.sum_ite_mem, Finset.inter_self]; exact hsum n h)
      (fun k hk => by simp only [hk, ↓reduceIte]) else PMF.pure 1, fun n hn k hk => ?_⟩
  simp only [hn, ↓reduceDIte, PMF.ofFinset_apply, hk, ↓reduceIte]

-- A law on `ℕ` with mass `1/2` at `0` and at `2`.
example : ∃ ν : PMF ℕ, ν 0 = 2⁻¹ ∧ ν 2 = 2⁻¹ := by
  refine ⟨PMF.ofFinset (fun y => if y = 0 ∨ y = 2 then 2⁻¹ else 0) {0, 2} ?_ ?_, ?_, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp [hy]
  · simp
  · simp

end DomainsTest.Biology.Phylogenetics.B2BalanceIndex
