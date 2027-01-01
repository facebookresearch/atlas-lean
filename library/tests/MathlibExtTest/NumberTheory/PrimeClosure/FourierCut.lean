/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.FourierCut

open MathlibExt.NumberTheory.PrimeClosure
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Combinatorics.Additive.DenseModel

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (h : ∀ ψ : AddChar G ℂ, dftFun (fun x => (f x : ℂ)) ψ = 0) :
    arithCutNorm 1 f = 0 := by
  refine le_antisymm (cut_of_fourier f le_rfl (by simp [h])) (arithCutNorm_nonneg _ _)
