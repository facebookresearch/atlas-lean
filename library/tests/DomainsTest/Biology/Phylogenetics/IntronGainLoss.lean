/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.IntronGainLoss

/-!
# Tests for the two-state intron gain–loss model

The gain–loss matrix and its determinant; the joint law `J` of the root's children at
`θ₀ = (1/2, 1/4, 1/4, 1/4, 1/4)` and at `θ₁ = (2/5, 1/5, 1/20, 13/36, 7/24)`, two admissible
parameters with the same `J`; on the tree whose root's children are two leaves, the leaf-pattern
probabilities are the entries of `J` and sum to `1`, and the likelihood of one count of each
pattern; on a tree with three leaves, a leaf-pattern probability computed from the definition,
the same value at `θ₁`, and the eight pattern probabilities summing to `1`; and non-vacuity
witnesses for the clauses of `root_nonidentifiability`.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.IntronGainLoss

open Domains.Biology.Phylogenetics.IntronGainLoss
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.PhyloCSF (leafData siteLik)
open Set

/-! ### The gain–loss matrix -/

example : gainLossMatrix (1 / 4) (1 / 3) = !![3 / 4, 1 / 4; 1 / 3, 2 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [MathlibExt.Probability.twoStateTransition]

example (i : Fin 2) : ∑ j, gainLossMatrix (1 / 4) (1 / 3) i j = 1 := sum_gainLossMatrix _ _ i

-- Invertible for `g + l ≠ 1`, singular for `g + l = 1`.
example : (gainLossMatrix (1 / 4) (1 / 3)).det = 5 / 12 := by
  rw [det_gainLossMatrix]; norm_num

example : (gainLossMatrix (1 / 4) (3 / 4)).det = 0 := by
  rw [det_gainLossMatrix]; norm_num

/-! ### Two admissible parameters with the same joint law of the root's children -/

-- `π = 1/2`, and gain and loss probabilities `1/4` on both root branches.
noncomputable def θ₀ : RootParams := ⟨1 / 2, 1 / 4, 1 / 4, 1 / 4, 1 / 4⟩

-- The member of the page's family through `θ₀` with `π' = 2/5` and `g₁' = 1/5`.
noncomputable def θ₁ : RootParams := ⟨2 / 5, 1 / 5, 1 / 20, 13 / 36, 7 / 24⟩

theorem admissible_θ₀ : θ₀.Admissible := by
  norm_num [RootParams.Admissible, θ₀]

theorem admissible_θ₁ : θ₁.Admissible := by
  norm_num [RootParams.Admissible, θ₁]

theorem rootJoint_θ₀ :
    rootJoint θ₀ 0 0 = 5 / 16 ∧ rootJoint θ₀ 0 1 = 3 / 16 ∧ rootJoint θ₀ 1 0 = 3 / 16 ∧
      rootJoint θ₀ 1 1 = 5 / 16 := by
  rw [rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero, rootJoint_one_one]
  norm_num [θ₀]

theorem rootJoint_θ₁_eq : rootJoint θ₁ = rootJoint θ₀ := by
  funext a b
  revert a b
  simp only [Fin.forall_fin_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one, θ₀, θ₁]
  norm_num

-- The matrix form `J = T₁ᵀ diag(π₀, π₁) T₂` at `θ₀`.
example : (gainLossMatrix (1 / 4) (1 / 4)).transpose * Matrix.diagonal (rootDist (1 / 2)) *
    gainLossMatrix (1 / 4) (1 / 4) = !![5 / 16, 3 / 16; 3 / 16, 5 / 16] := by
  have h : Matrix.of (rootJoint θ₀) = (gainLossMatrix (1 / 4) (1 / 4)).transpose *
      Matrix.diagonal (rootDist (1 / 2)) * gainLossMatrix (1 / 4) (1 / 4) := rootJoint_eq_mul θ₀
  rw [← h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rootJoint_θ₀]

/-! ### The tree whose root's children are two leaves -/

-- With the leaves `0` and `1` as the root's children, the leaf-pattern probability is `J`.
theorem leafPatternProb_two_leaves (θ : RootParams) (x : Fin 2 → Fin 2) :
    leafPatternProb θ (.leaf 0) (.leaf 1) x = rootJoint θ (x 0) (x 1) := by
  rw [leafPatternProb_eq_sum_rootJoint]
  simp only [prune, leafData, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

-- The four leaf-pattern probabilities sum to `1`.
example (θ : RootParams) :
    ∑ a, ∑ b, leafPatternProb θ (.leaf 0) (.leaf 1) ![a, b] = 1 := by
  simp only [leafPatternProb_two_leaves, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact sum_rootJoint θ

-- The likelihood of one count of each of the four patterns at `θ₀`:
-- `4! * (5/16) * (3/16) * (3/16) * (5/16)`.
example : patternLikelihood θ₀ (.leaf (0 : Fin 2)) (.leaf 1) (fun _ => 1) = 675 / 8192 := by
  have hm : Nat.multinomial (Finset.univ : Finset (Fin 2 → Fin 2)) (fun _ => 1) = 24 := by
    decide
  have hp : ∏ x : Fin 2 → Fin 2, leafPatternProb θ₀ (.leaf 0) (.leaf 1) x =
      rootJoint θ₀ 0 0 * rootJoint θ₀ 0 1 * (rootJoint θ₀ 1 0 * rootJoint θ₀ 1 1) := by
    simp only [leafPatternProb_two_leaves]
    rw [← (finTwoArrowEquiv (Fin 2)).symm.prod_comp]
    simp [Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [patternLikelihood, ProbabilityTheory.multinomialReal, ite_eq_left rfl, hm]
  simp only [pow_one, hp, rootJoint_θ₀]
  norm_num

/-! ### A tree with three leaves -/

-- The root's first child `c₁` has the leaves `0` and `1` below it; its second child is leaf `2`.
noncomputable def t₁ : Tree (Fin 3) (Fin 2) ℝ :=
  .node (gainLossMatrix (1 / 3) (1 / 5)) (.leaf 0) (gainLossMatrix (1 / 4) (1 / 6)) (.leaf 1)

def t₂ : Tree (Fin 3) (Fin 2) ℝ :=
  .leaf 2

-- The pattern with the intron present at all three leaves, from the definition: the sum over
-- the states of the root and of `c₁`.
theorem leafPatternProb_θ₀_allPresent : leafPatternProb θ₀ t₁ t₂ (fun _ => 1) = 43 / 192 := by
  simp only [leafPatternProb, siteLik, likelihood_eq_sum_prune, rootedTree, t₁, t₂, prune, leafData,
    Fin.sum_univ_two, θ₀]
  norm_num

-- The same value at `θ₁`, which has the same `J`.
example : leafPatternProb θ₁ t₁ t₂ (fun _ => 1) = 43 / 192 := by
  rw [leafPatternProb_eq_of_rootJoint_eq rootJoint_θ₁_eq, leafPatternProb_θ₀_allPresent]

-- The eight leaf-pattern probabilities sum to `1`.
example : ∑ a, ∑ b, ∑ c, leafPatternProb θ₀ t₁ t₂ ![a, b, c] = 1 := by
  simp only [leafPatternProb, siteLik, likelihood_eq_sum_prune, rootedTree, t₁, t₂, prune, leafData,
    Fin.sum_univ_two, θ₀]
  norm_num

/-! ### Non-vacuity of `root_nonidentifiability` -/

-- Clause 2 applies at `θ₀`, where `g₁ + l₁ = 1/2`: it gives admissible parameters other than
-- `θ₀` with the same likelihood for all subtrees and counts.
example : ∃ θ : RootParams, θ ≠ θ₀ ∧ θ.Admissible ∧
    ∀ (s₁ s₂ : Tree (Fin 3) (Fin 2) ℝ) (n : (Fin 3 → Fin 2) → ℕ),
      patternLikelihood θ s₁ s₂ n = patternLikelihood θ₀ s₁ s₂ n := by
  obtain ⟨U, hU, φ, -, -, hφ⟩ :=
    (root_nonidentifiability (L := Fin 3)).2.2.2.2.1 θ₀ admissible_θ₀ (by norm_num [θ₀])
  have hS : {P : ℝ | (P, θ₀.gain₁) ∈ U} ∈ nhds θ₀.pi :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hU
  obtain ⟨P, hPU, hP⟩ :=
    ((infinite_of_mem_nhds θ₀.pi hS).sdiff (finite_singleton θ₀.pi)).nonempty
  obtain ⟨h1, -, hadm, -, hlik⟩ := hφ _ hPU
  refine ⟨φ (P, θ₀.gain₁), fun h => hP ?_, hadm, hlik⟩
  rw [h] at h1
  exact h1.symm

-- Clause 3 with no data: the likelihood is constant, so its maximum is attained at `θ₀`.
example : {q | q ∈ {θ : RootParams | θ.Admissible} ×ˢ
      (univ : Set (Tree (Fin 3) (Fin 2) ℝ × Tree (Fin 3) (Fin 2) ℝ)) ∧
      IsMaxOn (fun q : RootParams × (Tree (Fin 3) (Fin 2) ℝ × Tree (Fin 3) (Fin 2) ℝ) =>
        patternLikelihood q.1 q.2.1 q.2.2 0) ({θ : RootParams | θ.Admissible} ×ˢ univ)
      q}.Infinite :=
  (root_nonidentifiability (L := Fin 3)).2.2.2.2.2.1 _ _ 0 θ₀ (t₁, t₂) subset_rfl admissible_θ₀
    (mem_univ _) (isMaxOn_iff.mpr fun q _ => by
      simp [patternLikelihood, ProbabilityTheory.multinomialReal])

-- Clause 4 for the root's probability on the three-leaf tree.
example : ¬ ∃ F : ((Fin 3 → Fin 2) → ℝ) → ℝ, ∀ θ : RootParams, θ.Admissible →
    F (leafPatternProb θ t₁ t₂) = θ.pi :=
  (root_nonidentifiability (L := Fin 3)).2.2.2.2.2.2 t₁ t₂ _ (by simp)

end DomainsTest.Biology.Phylogenetics.IntronGainLoss
