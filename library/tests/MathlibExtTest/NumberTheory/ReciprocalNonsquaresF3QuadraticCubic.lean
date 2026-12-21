/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalNonsquaresF3QuadraticCubic

open MetaMathlibExt Polynomial AdjoinRoot

example : ¬ IsSquare (mk (X ^ 2 + 1 : (ZMod 3)[X]) (X ^ 3 - X + 1)) :=
  reciprocal_nonsquares_f3_quadratic_cubic.2.2.2.2.1
