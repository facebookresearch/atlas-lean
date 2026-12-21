/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TangentParabolaIntersectionAlgebra

open MetaMathlibExt Polynomial

example : Module.finrank ℂ (ℂ[X][X] ⧸ Ideal.span ({X - C (X ^ 2), X} : Set ℂ[X][X])) = 2 :=
  tangent_parabola_intersection_algebra.2
