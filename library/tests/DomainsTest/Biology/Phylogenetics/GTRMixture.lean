/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.GTRMixture
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-! # Tests for the GTR mixture experiment -/

namespace DomainsTest.Biology.Phylogenetics.GTRMixture

open Domains.Biology.Phylogenetics.GTRMixture
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.GTRIdentifiability (IsGTRParam)
open MathlibExt.Probability.FiniteStatisticalDistance (mixtureMass)
open Cslib.Bioinformatics.Phylogenetics.Splits (iso_of_displaysQuartet_iff)
open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted (leafDist leafOf)

variable {Θ n r k : ℕ} {f g b : ℝ}

-- Two equal weights and a singleton length interval are allowed at every nontrivial size.
theorem models_nonempty (hn : 2 ≤ n) : Nonempty (Model 2 n 1 1 (1 / 2)) := by
  have h : 0 < Nat.card (Quot (UnrootedBinaryTree.Iso (X := Fin n))) := by
    rw [nat_card_unrootedBinaryTree_of_two_le n hn]
    exact Nat.doubleFactorial_pos _
  obtain ⟨q⟩ := (Nat.card_pos_iff.mp h).1
  obtain ⟨T, _⟩ := Quot.exists_rep q
  refine ⟨{ tree := fun _ => T
            length := fun _ e => if e ∈ T.G.edgeSet then 1 else 0
            bounds := fun _ _ he => by simp [he]
            off := fun _ _ he => by simp [he]
            weight := fun _ => 1 / 2
            lower := fun _ => le_rfl
            total := by norm_num }⟩

theorem binary_rate : IsGTRParam (fun _ : Fin 2 => 1 / 2) (fun _ _ => 1) := by
  constructor <;> norm_num

-- Moving a label in one component moves the state read there, not the component weight.
theorem relabel_mass (M : Model Θ n f g b) (σ : Fin Θ → Equiv.Perm (Fin n)) (i : Fin Θ)
    (π : Fin r → ℝ) (s : Matrix (Fin r) (Fin r) ℝ) (u : Fin n → Fin r) :
    (Model.relabel σ M).componentMass π s i u = M.componentMass π s i (u ∘ σ i) := by
  classical
  simp only [Model.componentMass, leafDist, leafOf, Model.relabel, Equiv.trans_apply,
    Function.comp_apply]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine @Finset.filter_congr _ _ _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _) _ ?_
  intro v _
  constructor
  · intro h x
    simpa using h (σ i x)
  · intro h x
    simpa using h ((σ i).symm x)

theorem equal_weights (M : Model 2 n f g b) (h : ∀ i, M.weight i = 1 / 2)
    (π : Fin r → ℝ) (s : Matrix (Fin r) (Fin r) ℝ) (u : Fin n → Fin r) :
    mixtureMass M.weight (M.componentMass π s) u =
      (M.componentMass π s 0 u + M.componentMass π s 1 u) / 2 := by
  simp only [mixtureMass, Fin.sum_univ_two, h, ← mul_add, div_eq_inv_mul, mul_one]

theorem input_example : alignmentWord (fun _ : Fin 1 => id (α := Fin 2)) =
    [true, true, false, true, false, true, false, false, true] := by decide

theorem input_length (X : Fin k → Fin n → Fin r) :
    (alignmentWord X).length = n + 1 + k + 1 + k * (n * r) := by
  simp [alignmentWord, List.length_flatMap]
  omega

-- The output representation cannot identify different labelled topologies.
theorem iso_of_quartetWord_eq {T U : UnrootedBinaryTree (Fin n)} (a : Fin n)
    (h : quartetWord T = quartetWord U) : T.Iso U := by
  apply iso_of_displaysQuartet_iff a
  intro x y z
  unfold quartetWord at h
  have e := congrFun (List.ofFn_injective h)
    (finProdFinEquiv (finProdFinEquiv (x, y), finProdFinEquiv (z, a)))
  simpa using e

#print axioms models_nonempty
#print axioms binary_rate
#print axioms relabel_mass
#print axioms equal_weights
#print axioms input_example
#print axioms input_length
#print axioms iso_of_quartetWord_eq

end DomainsTest.Biology.Phylogenetics.GTRMixture
