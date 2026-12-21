/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.TopologicalEmpiricalBayes
public import CSLibExt.Bioinformatics.Phylogenetics.AncestralReconstruction
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum

/-!
# Topological empirical Bayes tests

Two states (`Bool`), a column whose leaf `0` shows `true` and whose leaf `1` shows `false`, state
probabilities `1 / 2`, and two trees on the two leaves: `t₁` with transition weights `3 / 4` to
stay and `1 / 4` to switch on the edge to leaf `0` and `1 / 2` on the edge to leaf `1`, and `t₂`
with the two edges exchanged. The trees have prior probabilities `1 / 3` and `2 / 3`.

* The marginal posterior of `true` is `3 / 4` on `t₁` and `1 / 4` on `t₂` (`tebPosterior_unique`).
* With the column's own weights, the trees get weights `1 / 3` and `2 / 3`, and the posterior of
  `true` is `5 / 12`, of `false` `7 / 12`: they sum to `1`, and they agree with the ratio of
  `tebPosterior_column`.
* Integrating over the two trees changes the reconstructed state: `t₁` alone favours `true`, the
  integrated posterior favours `false`, and `AncestralReconstruction.argmaxState` picks `false`.
* A column with likelihood `0` on every tree has posterior `0` for every state.
-/

namespace Cslib.Bioinformatics.Phylogenetics.TopologicalEmpiricalBayes

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
  Cslib.Bioinformatics.Phylogenetics.AncestralReconstruction

/-- Transition weights `3 / 4` to stay and `1 / 4` to switch. -/
def P₁ : Bool → Bool → ℚ := fun a b => if a = b then 3 / 4 else 1 / 4

/-- Transition weights `1 / 2` whatever the states. -/
def P₂ : Bool → Bool → ℚ := fun _ _ => 1 / 2

/-- Leaf `0` shows `true`, leaf `1` shows `false`. -/
def col : Fin 2 → Bool → ℚ
  | 0, b => if b then 1 else 0
  | 1, b => if b then 0 else 1

/-- The state probabilities `1 / 2`. -/
def π₀ : Bool → ℚ := fun _ => 1 / 2

/-- The first tree: the informative edge leads to leaf `0`. -/
def t₁ : Tree (Fin 2) Bool ℚ := .node P₁ (.leaf 0) P₂ (.leaf 1)

/-- The second tree: the informative edge leads to leaf `1`. -/
def t₂ : Tree (Fin 2) Bool ℚ := .node P₂ (.leaf 0) P₁ (.leaf 1)

/-- The two trees, indexed by `Bool`. -/
def trees : Bool → Tree (Fin 2) Bool ℚ := fun u => if u then t₁ else t₂

/-- Prior probabilities `1 / 3` for `t₁` and `2 / 3` for `t₂`. -/
def prior₀ : Bool → ℚ := fun u => if u then 1 / 3 else 2 / 3

/-- The column as an alignment with a single site. -/
def site : Unit → Fin 2 → Bool → ℚ := fun _ => col

theorem prune_t₁ (s : Bool) : prune col t₁ s = if s then 3 / 8 else 1 / 8 := by
  cases s <;> norm_num [prune, t₁, P₁, P₂, col]

theorem prune_t₂ (s : Bool) : prune col t₂ s = if s then 1 / 8 else 3 / 8 := by
  cases s <;> norm_num [prune, t₂, P₁, P₂, col]

theorem likelihood_t₁ : likelihood col t₁ π₀ = 1 / 4 := by
  rw [likelihood_eq_sum_prune]
  norm_num [prune_t₁, π₀]

theorem likelihood_t₂ : likelihood col t₂ π₀ = 1 / 4 := by
  rw [likelihood_eq_sum_prune]
  norm_num [prune_t₂, π₀]

theorem weight_t₁ : (1 : ℚ) * ∏ k : Unit, likelihood (site k) t₁ π₀ ≠ 0 := by
  norm_num [site, likelihood_t₁]

theorem weight_t₂ : (1 : ℚ) * ∏ k : Unit, likelihood (site k) t₂ π₀ ≠ 0 := by
  norm_num [site, likelihood_t₂]

-- On `t₁` alone, the marginal posterior of `true` is `3 / 4`.
example : tebPosterior (fun _ : Unit => t₁) (fun _ => 1) π₀ site col true = 3 / 4 := by
  rw [tebPosterior_unique (fun _ : Unit => t₁) (fun _ => 1) π₀ site col weight_t₁]
  norm_num [prune_t₁, π₀]

-- On `t₂` alone, the marginal posterior of `true` is `1 / 4`.
example : tebPosterior (fun _ : Unit => t₂) (fun _ => 1) π₀ site col true = 1 / 4 := by
  rw [tebPosterior_unique (fun _ : Unit => t₂) (fun _ => 1) π₀ site col weight_t₂]
  norm_num [prune_t₂, π₀]

theorem tebPosterior_trees (a : Bool) :
    tebPosterior trees prior₀ π₀ site col a = if a then 5 / 12 else 7 / 12 := by
  cases a <;>
    norm_num [tebPosterior, trees, prior₀, site, likelihood_t₁, likelihood_t₂, prune_t₁, prune_t₂,
      π₀]

-- The integrated posteriors of the two states sum to `1`.
example : tebPosterior trees prior₀ π₀ site col true + tebPosterior trees prior₀ π₀ site col false =
    1 := by
  norm_num [tebPosterior_trees]

-- They agree with the ratio of `tebPosterior_column`.
example (a : Bool) : tebPosterior trees prior₀ π₀ site col a =
    (∑ t, prior₀ t * (π₀ a * prune col (trees t) a)) /
      ∑ t, ∑ b, prior₀ t * (π₀ b * prune col (trees t) b) := by
  refine tebPosterior_column trees prior₀ π₀ col (fun t => ?_) a
  cases t <;> norm_num [trees, likelihood_t₁, likelihood_t₂]

-- Integrating over the two trees changes the reconstructed state from `true` to `false`.
example : tebPosterior trees prior₀ π₀ site col true < tebPosterior trees prior₀ π₀ site col false ∧
    tebPosterior (fun _ : Unit => t₁) (fun _ => 1) π₀ site col false <
      tebPosterior (fun _ : Unit => t₁) (fun _ => 1) π₀ site col true := by
  rw [tebPosterior_unique (fun _ : Unit => t₁) (fun _ => 1) π₀ site col weight_t₁,
    tebPosterior_unique (fun _ : Unit => t₁) (fun _ => 1) π₀ site col weight_t₁]
  norm_num [tebPosterior_trees, prune_t₁, π₀]

example : argmaxState (tebPosterior trees prior₀ π₀ site col) = false := by
  by_contra h
  have h' : argmaxState (tebPosterior trees prior₀ π₀ site col) = true := by simpa using h
  have := le_argmaxState (tebPosterior trees prior₀ π₀ site col) false
  rw [h', tebPosterior_trees, tebPosterior_trees] at this
  norm_num at this

/-- A column with no observed state at either leaf. -/
def blank : Fin 2 → Bool → ℚ := fun _ _ => 0

-- A column of likelihood `0` on every tree has posterior `0` for every state.
example (a : Bool) : tebPosterior trees prior₀ π₀ (fun _ : Unit => blank) blank a = 0 := by
  have h : ∀ (t : Tree (Fin 2) Bool ℚ) (s : Bool), prune blank t s = 0 := by
    intro t
    induction t with
    | leaf l => intro s; rfl
    | node P l Q r ihl ihr => intro s; simp [prune, ihl, ihr]
  simp [tebPosterior, h]

end Cslib.Bioinformatics.Phylogenetics.TopologicalEmpiricalBayes
