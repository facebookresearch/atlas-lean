/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CategoricalFisherMatrix

open InformationTheory Matrix

-- A single free coordinate gives the Fisher matrix of an interior binary bias.
example := (categorical_fisher_matrix (fun _ : Unit => (1:ℝ)/4) (by norm_num) (by norm_num)).2.2
