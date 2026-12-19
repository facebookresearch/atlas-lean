/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OperationalDistortionFloor
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory Finset

private abbrev Word := Fin 2 → Bool
private noncomputable abbrev law := PMF.uniformFintype Word
private def d (a b : Bool) : ℝ := if a = b then 3 else 5

-- Three messages cannot cover four equiprobable words: the expected total excess is at least 1/2.
example (f : Word → Fin 3) (g : Fin 3 → Word) :
    (1/2 : ℝ) ≤ ∑ x : Word, (law x).toReal * ∑ i, (d (x i) (g (f x) i) - 3) := by
  have atom x : (1/4:ℝ) ≤ (law x).toReal := by
    norm_num [law, Word, PMF.uniformFintype_apply, Fintype.card_fun, ENNReal.toReal_inv]
  have h := operational_distortion_floor (M := 3) law d (b := 3) (δ := 2) (m := 1/4)
    (by norm_num) atom (by norm_num) (fun a => by simp [d]) (fun a c h => by norm_num [d,h])
  convert h.1 f g using 1; norm_num
