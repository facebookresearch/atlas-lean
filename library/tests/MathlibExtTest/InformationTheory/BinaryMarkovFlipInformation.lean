/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryMarkovFlipInformation

open InformationTheory

-- Two transitions at flip probability one half have information eight, not twelve.
example := by
  have h := (binary_markov_flip_information 2 (p := 1/2) (by norm_num) (by norm_num)).2
  norm_num at h
  exact h
