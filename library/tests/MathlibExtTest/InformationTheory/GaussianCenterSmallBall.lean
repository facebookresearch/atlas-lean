/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianCenterSmallBall

-- A nonconvex half-power loss still has its minimum at the center.
example := (InformationTheory.gaussian_center_small_ball 2).2 (1 / 2) (by norm_num)
