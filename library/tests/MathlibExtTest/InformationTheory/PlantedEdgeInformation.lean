/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PlantedEdgeInformation

open InformationTheory Finset

-- A hidden pair in a triangle changes just one edge, not all three edges.
example := (planted_edge_information 2
  (fun c : Bool => if c then ({0, 1} : Finset (Fin 3)) else {1, 2})
  (by intro c; cases c <;> decide) (fun _ => (1 : ℝ) / 2) (by norm_num) (by norm_num)
  (3 / 4) (1 / 4) (by constructor <;> norm_num) (by constructor <;> norm_num)).2
