/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.DicksonTernary

example : ¬∃ x y z : ℤ, x^2+y^2+2*z^2=14 :=
  (Nat.dickson_one_one_two 14).not.mpr (fun h ↦ h ⟨0,0,by decide⟩)
example : ¬∃ x y z : ℤ, x^2+2*y^2+2*z^2=28 :=
  (Nat.dickson_one_two_two 28).not.mpr (fun h ↦ h ⟨1,0,by decide⟩)
