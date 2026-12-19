/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.JointReferendumCanvass
import Mathlib.Tactic

open MathlibExt.GameTheory.JointReferendumCanvass

example : ¬serves 2 2 0 2 2 2 3 := by rintro ⟨x, y, z, hx, hy, hz, e, a, b, _⟩; omega
