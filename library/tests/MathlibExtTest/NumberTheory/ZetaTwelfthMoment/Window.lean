/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Window

open MetaMathlibExt.ZetaTwelfthMoment
open scoped FourierTransform

example : window (-(1 / 50)) = 0 := window_zero (by norm_num)

example : 1 ≤ ‖𝓕 (windowAt 0) 2‖ := one_le_norm_fourier_windowAt (by norm_num)
