/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.NearestNeighborDoubletCounts

/-! # Tests for nearest-neighbor doublet counts -/

open Domains.Biology.Biochemistry

-- AT contributes once. Closing the word adds TA in a different singleton class.
example : nearestNeighborDoubletCounts (by decide) ![0, 3] false =
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : nearestNeighborDoubletCounts (by decide) ![0, 3] true =
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide

-- TG and CA are reverse complements; GT is in a different class.
example : nearestNeighborDoubletCounts (by decide) ![3, 2, 3, 1, 0] false =
    ![0, 0, 0, 2, 1, 0, 1, 0, 0, 0] := by decide
