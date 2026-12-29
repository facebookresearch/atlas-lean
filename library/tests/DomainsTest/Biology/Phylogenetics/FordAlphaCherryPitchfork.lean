/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaCherryPitchfork
import Mathlib.Tactic.NormNum

/-!
# Cherry and pitchfork densities under Ford's alpha model: tests

Instances of `ford_alpha_pitchfork_density` and `ford_alpha_cherry_density`: the limit values at
the Yule (`α = 0`), uniform (`α = 1 / 2`) and comb (`α = 1`) models, the strict decrease of `ν`, and
a case of each almost sure limit.
-/

namespace DomainsTest.Biology.FordAlphaCherryPitchfork

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel
open Domains.Biology.FordAlphaCherryPitchfork
open WantedExt.Biology.FordAlphaCherryPitchforkWanted

section

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (U : ℕ → Ω → unitInterval) (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)

include hU hunif

-- The pitchfork density is `1 / 6` for the Yule model.
example : fordNu 0 = 1 / 6 :=
  (ford_alpha_pitchfork_density P U hU hunif 0 (by norm_num)).2.2.1

-- It is `0` for the comb model.
example : fordNu 1 = 0 :=
  (ford_alpha_pitchfork_density P U hU hunif 1 (by norm_num)).2.2.2

-- It decreases strictly in `α`.
example : fordNu (3 / 4) < fordNu (1 / 4) :=
  (ford_alpha_pitchfork_density P U hU hunif (1 / 2) (by norm_num)).2.1
    (by norm_num) (by norm_num) (by norm_num)

example : fordNu 1 < fordNu 0 :=
  (ford_alpha_pitchfork_density P U hU hunif 0 (by norm_num)).2.1
    (by norm_num) (by norm_num) (by norm_num)

-- For the uniform model the pitchfork density is `1 / 8`.
example : ∀ᵐ ω ∂P, Tendsto
    (fun n : ℕ => (pitchforkCount (fordTree (1 / 2) U n ω) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 8)) := by
  have h := (ford_alpha_pitchfork_density P U hU hunif (1 / 2) (by norm_num)).1
  have e : fordNu (1 / 2) = 1 / 8 := by unfold fordNu; norm_num
  rwa [e] at h

-- For the Yule model the cherry density is `1 / 3`.
example : ∀ᵐ ω ∂P, Tendsto
    (fun n : ℕ => (cherryCount (fordTree 0 U n ω) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 3)) := by
  have h := ford_alpha_cherry_density P U hU hunif 0 (by norm_num)
  have e : fordMu 0 = 1 / 3 := by unfold fordMu; norm_num
  rwa [e] at h

-- For the comb model the cherry density is `0`.
example : ∀ᵐ ω ∂P, Tendsto
    (fun n : ℕ => (cherryCount (fordTree 1 U n ω) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := ford_alpha_cherry_density P U hU hunif 1 (by norm_num)
  have e : fordMu 1 = 0 := by unfold fordMu; norm_num
  rwa [e] at h

end

end DomainsTest.Biology.FordAlphaCherryPitchfork
