/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026

open MathlibExt.Probability.ProductBondPercolation
open MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026Wanted

example (Γ : Type) [Group Γ] [Countable Γ] (S : Finset Γ) (hS : Subgroup.closure (S : Set Γ) = ⊤)
    (hi : Infinite Γ) (hn : ¬ Group.IsVirtuallyCyclic Γ) :
    criticalProb (SimpleGraph.mulCayley (S : Set Γ)) < 1 :=
  percolationPhaseTransitionCayley_holds Γ S hS hi hn

#print axioms percolationPhaseTransitionCayley_holds
