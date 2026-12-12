/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import CSLibExt.Bioinformatics.Phylogenetics.PhyloCSF
import Mathlib.Tactic.NormNum

/-!
# Tests for column likelihoods on a tree with branch lengths

* `columnLik_eq_siteLik`: the column likelihood is `PhyloCSF.siteLik` on the pruning tree.
* On a cherry with branches of length `0` each leaf carries the root state: a column whose two
  leaves agree on `a` has likelihood `π a`, and one whose leaves disagree has likelihood `0`.
* Non-vacuity of `columnLik_pos`: with a two-state rate matrix with unit jump rates, branches of
  length `1` and the uniform root distribution, every column likelihood is positive.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.BranchLengthTree

open ProbabilityTheory

/-- The column likelihood is `PhyloCSF.siteLik` on the pruning tree. -/
theorem columnLik_eq_siteLik {Lf S : Type*} [Fintype S] [DecidableEq S]
    (T : BranchLengthTree Lf) (Q : Matrix S S ℝ) (π : S → ℝ) (c : Lf → S) :
    columnLik T Q π c = PhyloCSF.siteLik (T.toTree Q) π c := by
  unfold columnLik PhyloCSF.siteLik
  congr 1
  funext l s
  simp [PhyloCSF.leafData, Pi.single_apply, eq_comm]

/-- A cherry with leaves `false` and `true` on two branches of length `t`. -/
noncomputable def cherry (t : ℝ) : BranchLengthTree Bool := .node t (.leaf false) t (.leaf true)

/-- On branches of length `0` every leaf carries the root state. -/
theorem columnLik_cherry_zero {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (π : S → ℝ) (a : S) : columnLik (cherry 0) Q π (fun _ => a) = π a := by
  rw [columnLik, FelsensteinPruning.likelihood_eq_sum_prune]
  simp [cherry, toTree, FelsensteinPruning.prune, Matrix.one_apply, Pi.single_apply]

/-- On branches of length `0` a column whose leaves disagree has likelihood `0`. -/
example (Q : Matrix Bool Bool ℝ) (π : Bool → ℝ) : columnLik (cherry 0) Q π (fun l => l) = 0 := by
  rw [columnLik, FelsensteinPruning.likelihood_eq_sum_prune]
  simp [cherry, toTree, FelsensteinPruning.prune, Matrix.one_apply, Pi.single_apply]

/-- A two-state rate matrix with unit jump rates. -/
def unitRate : Matrix Bool Bool ℝ := fun a b => if a = b then -1 else 1

theorem isRateMatrix_unitRate : IsRateMatrix unitRate :=
  ⟨fun i j h => by simp [unitRate, h], fun i => by cases i <;> norm_num [unitRate]⟩

theorem lengthsPos_cherry : (cherry 1).LengthsPos := by
  simp [cherry, LengthsPos]

example (c : Bool → Bool) : 0 < columnLik (cherry 1) unitRate (fun _ => 1 / 2) c :=
  columnLik_pos isRateMatrix_unitRate (fun i j h => by simp [unitRate, h]) lengthsPos_cherry
    (fun _ => by norm_num) c

end Cslib.Bioinformatics.Phylogenetics.BranchLengthTree
