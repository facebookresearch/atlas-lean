/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HellingerPackingInformation

open InformationTheory Finset Real

-- A singleton family satisfies any pairwise separation vacuously, even after four samples.
example := hellinger_packing_information (fun (_ : Unit) (_ : Bool) => (1:ℝ)/2)
  (by norm_num) (by norm_num) 2 (by intro i j h; exact (h (Subsingleton.elim i j)).elim) 4
