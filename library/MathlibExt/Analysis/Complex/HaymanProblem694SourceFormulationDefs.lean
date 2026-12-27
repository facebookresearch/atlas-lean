/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Hayman problem 6.94 source formulation: definitions

The plane domains, open connected subsets of $\mathbb{C}$, that the statements of
`WantedExt.Analysis.HaymanProblem694SourceFormulationWanted` use, moved here so that proved
modules can import them.
-/

@[expose] public section

namespace MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted

/-- An open connected subset of the complex plane. -/
def IsPlaneDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

end MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted
