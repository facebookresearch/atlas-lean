/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.MarkovBlanketSearch

/-!
# Tests for disease SNP blanket search

A synthetic oracle distinguishes pruning by a proper subset from testing only the full
set of other candidates. The last example instantiates correctness with the population oracle.
-/

namespace DomainsTest.Biology.StatisticalGenetics.MarkovBlanketSearch

open Cslib.MachineLearning.GraphicalModels Domains.Biology.StatisticalGenetics.MarkovBlanketSearch

private def subsetOracle : CIOracle 5 where
  Indep _ X S := X = 3 ∨ (X = 0 ∧ S = {1})
  decIndep _ _ _ := inferInstance

-- The highest eligible index wins, not the first one or the independent SNP `3`.
example : forward subsetOracle 4 (fun _ X => X) 1 ∅ = {2} := by decide

-- The oracle rejects SNP `3` even with fuel left over.
example : forward subsetOracle 4 (fun _ X => X) 5 ∅ = {0, 1, 2} := by decide

-- Only `{1}`, not `{1, 2}`, separates SNP `0` from the target.
example : search subsetOracle 4 (fun _ X => X) = {1, 2} := by decide

-- No eligible SNPs when the target is the only vertex.
example : search (n := 1) ⟨fun _ _ _ => False, fun _ _ _ => isFalse id⟩ 0
    (fun _ X => X) = ∅ := by decide

example {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} (b : BayesNet α n) (T : Fin n)
    (hf : b.Faithful b.joint) (hsink : ∀ X, ¬ b.Edge T X) :
    search (lawOracle b.joint) T (fun _ _ => 0 : Finset (Fin n) → Fin n → ℕ) =
      parentSet b.pa T := by
  exact ((correct (γ := ℕ) (b.toChain.joint_nonneg n) hf T).2.2.2 hsink).2 _ _
    (fun _ _ _ _ _ => Iff.rfl)

end DomainsTest.Biology.StatisticalGenetics.MarkovBlanketSearch
