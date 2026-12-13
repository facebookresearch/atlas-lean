/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.MatrixTwoColor
meta import CSLibExt.Algorithms.MatrixTwoColor

/-! # Disconnected, conflicting, looped and empty adjacency matrices -/

open Cslib.Algorithms.MatrixTwoColor

-- An isolated point and two independent edges exercise component reseeding.
#guard scan (m := 5) (fun i j => i != j && i.val / 2 == j.val / 2) == (true, 15)
-- The second row visited discovers that two queued vertices require equal colours.
#guard scan (m := 3) (fun i j => i != j) == (false, 5)
#guard scan (m := 3) (fun i j => i == 0 && j == 0) == (false, 1)
#guard scan (m := 0) (fun _ _ => false) == (true, 0)
