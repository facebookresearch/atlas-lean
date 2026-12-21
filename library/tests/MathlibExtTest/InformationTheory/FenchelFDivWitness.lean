/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FenchelFDivWitness

open InformationTheory Set

-- A convex affine generator also has an attainable dual score, even with a zero numerator.
example := fenchel_fdiv_witness (fun b : Bool => if b then 2 else 0) (fun _ => 1)
  (by intro b; cases b <;> norm_num) (by norm_num) (fun x : ℝ => x)
  (convexOn_id (convex_Ici 0)) (fun _ => 1) (fun _ => hasDerivAt_id _)
