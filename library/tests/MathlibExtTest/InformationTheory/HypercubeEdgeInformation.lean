/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HypercubeEdgeInformation

open InformationTheory Real

-- A fixed output law at every word has a zero edge bound in positive dimension.
example := hypercube_edge_information (Y := Bool) 4 (fun _ _ => (1 : ℝ) / 2)
  (by norm_num) 0 (by simp)
