/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.DifferenceCubicTangent

open MetaMathlibExt

example : ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a^3+b^3=7 :=
  ⟨4/3,5/3,by decide +kernel,by decide +kernel,seven_positive_rational_cubes.2.2⟩
