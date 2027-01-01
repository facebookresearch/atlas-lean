/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.MarkhamZukerDangleCount
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

namespace WantedExt.Biology.MarkhamZukerDangleCountWanted

@[expose] public section

set_option autoImplicit false

open Cslib.Bioinformatics.RNA.PartitionFunction
open Filter
open scoped Topology
open Cslib.Bioinformatics.RNA.MarkhamZukerDangleCount (dangleStructureCount)

/-- **Markham–Zuker dangle-annotated structure count.** In the homopolymer model
with minimum hairpin size one and all energies zero, let $S_n$ count the distinct
terminal words of length $n$ generated from $S$ in $G_4$, and let $W_n$ count
structures of the same length without dangle annotations. There are constants
$c,\rho,\sigma$ such that
$$S_n\sim c\,n^{-3/2}\rho^n,\qquad
  \lim_{n\to\infty}W_n^{1/n}=\sigma<\rho.$$
The reported values have precisions $|c-0.63998|\le 5\cdot10^{-6}$,
$|\rho-3.06039|\le 5\cdot10^{-6}$, and $|\sigma-2.618034|\le 5\cdot10^{-7}$.

Source: É. Fusy and P. Clote, *Combinatorics of locally optimal RNA secondary
structures*, arXiv:1112.4610 (2011); locations in arXiv:1112.4610v3, Theorem 1. -/
theorem_wanted dangleStructureCount_asymptotic :
    ∃ c ρ σ : ℝ,
      |c - 0.63998| ≤ 0.000005 ∧
      |ρ - 3.06039| ≤ 0.000005 ∧
      Tendsto (fun n : ℕ =>
        (dangleStructureCount n : ℝ) / (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ ^ n))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (watermanNumber 1 n : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 σ) ∧
      |σ - 2.618034| ≤ 0.0000005 ∧
      σ < ρ

end

end WantedExt.Biology.MarkhamZukerDangleCountWanted
