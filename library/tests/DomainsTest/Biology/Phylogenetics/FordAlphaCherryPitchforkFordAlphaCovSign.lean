/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaCovSign
import Mathlib.Tactic.NormNum

/-!
# Sign of the limiting cherry–pitchfork covariance: tests

Each case of `ford_alpha_cov_sign` on a non-degenerate concrete instance: `ρ < 0` at
`α = 1 / 4`, `ρ = 0` at `α = 1 / 2`, `0 < ρ` at `α = 3 / 4`, and `S = 0` at `α = 1`,
plus the boundary Yule case `ρ < 0` at `α = 0`.
-/

namespace DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaCovSign

open Domains.Biology.FordAlphaCherryPitchforkFordAlphaCovSign
open Domains.Biology.Phylogenetics.FordAlphaModel

example : fordRho (1 / 4 : ℝ) < 0 :=
  ford_alpha_cov_sign.1 _ (by norm_num) (by norm_num)

example : fordRho (0 : ℝ) < 0 :=
  ford_alpha_cov_sign.1 _ (by norm_num) (by norm_num)

example : fordRho (1 / 2 : ℝ) = 0 :=
  ford_alpha_cov_sign.2.1

example : 0 < fordRho (3 / 4 : ℝ) :=
  ford_alpha_cov_sign.2.2.1 _ (by norm_num) (by norm_num)

example : fordCov (1 : ℝ) = 0 :=
  ford_alpha_cov_sign.2.2.2

end DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaCovSign
