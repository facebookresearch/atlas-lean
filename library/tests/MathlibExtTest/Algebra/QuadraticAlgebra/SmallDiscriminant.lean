/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant

open QuadraticAlgebra.SmallDiscriminant

noncomputable example : EuclideanDomain (QuadraticAlgebra ℤ (-1) (-1)) :=
  euclideanDomain (by decide) (by decide)

example (x y : QuadraticAlgebra ℤ (-2) 1) (hy : y ≠ 0) :
    ∃ q, (x - y * q).norm < y.norm :=
  exists_norm_sub_mul_lt (by decide) (by decide) x y hy
