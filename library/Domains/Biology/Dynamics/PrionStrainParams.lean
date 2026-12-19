/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Parameters of the nucleated polymerization model of prion strains

The rate parameters of the nucleated polymerization model with finitely many prion strains, used by
the statements on prion strain dynamics (`WantedExt/Biology/PrionCompetitiveExclusionWanted.lean`
and `WantedExt/Biology/NonlinearSubunitTemplatingWanted.lean`). They keep the namespace of the
first.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of prion
aggregation allows strain coexistence and co-stability by including a novel misfolded species",
Journal of Mathematical Biology 78 (2019), 465–495, Section 2.
https://doi.org/10.1007/s00285-018-1280-4
-/

module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.PrionCompetitiveExclusionWanted

/-- The `n + 1` strains are indexed by `Fin (n + 1)`; index `0` is the source's strain 1. -/
structure Params (n : ℕ) where
  /-- Production rate of normal monomers. -/
  lambda : ℝ
  /-- Degradation rate of normal monomers. -/
  gamma : ℝ
  /-- Recruitment rate of each strain. -/
  tau : Fin (n + 1) → ℝ
  /-- Breakage rate per link of each strain. -/
  beta : Fin (n + 1) → ℝ
  /-- Clearance rate of each strain. -/
  mu : Fin (n + 1) → ℝ
  /-- Nucleus size of each strain. -/
  x : Fin (n + 1) → ℝ

end WantedExt.Biology.PrionCompetitiveExclusionWanted
