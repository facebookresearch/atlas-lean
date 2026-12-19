/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MultinomialFrequencyRisk

open InformationTheory Real

-- For four samples of a binary law the smoothed risk is 1/18 even at a point mass.
example := (multinomial_frequency_risk (n := 4) (by decide)
  (fun b : Bool => if b then (1:ℝ) else 0) (by intro b; cases b <;> norm_num)
  (by norm_num)).2.2
