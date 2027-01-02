/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BachetMordellParameterCollisions

open MetaMathlibExt

example : (35 : ℤ)^3 - 207^2 = 26 :=
  (bachet_mordell_parameter_collisions.1 3).2.2.1
