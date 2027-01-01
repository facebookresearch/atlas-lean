/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.ExternalDangleCount
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

namespace WantedExt.Biology.ExternalDangleCountWanted

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology
open Cslib.Bioinformatics.RNA.PartitionFunction (watermanNumber)
open Cslib.Bioinformatics.RNA.ExternalDangleCount (externalDangleCount)

/-- **Asymptotic count of structures with external dangles.** Let $S_n$ count distinct
length-$n$ words of the external-dangle grammar, and let $W_n$ count unannotated
structures in the same homopolymer model with minimum hairpin size $1$. There are constants
$c,\gamma,\sigma$ such that $S_n\sim c\,n^{-3/2}\gamma^n$ and
$\lim_{n\to\infty}W_n^{1/n}=\sigma<\gamma$. Their numerical values satisfy
$|c-0.96691|\le 5\cdot10^{-6}$, $|\gamma-3.079596|\le 5\cdot10^{-7}$, and
$|\sigma-2.618034|\le 5\cdot10^{-7}$.

Source: É. Fusy and P. Clote, *Combinatorics of locally optimal RNA secondary structures*
(2011); locations in arXiv:1112.4610v3, Theorem 2. -/
theorem_wanted externalDangleCount_asymptotic :
    ∃ c γ σ : ℝ,
      |c - 0.96691| ≤ 0.000005 ∧
      |γ - 3.079596| ≤ 0.0000005 ∧
      |σ - 2.618034| ≤ 0.0000005 ∧
      Tendsto (fun n : ℕ =>
        (externalDangleCount n : ℝ) / (c * (n : ℝ) ^ (-(3 : ℝ) / 2) * γ ^ n))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (watermanNumber 1 n : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 σ) ∧
      σ < γ

end

end WantedExt.Biology.ExternalDangleCountWanted
