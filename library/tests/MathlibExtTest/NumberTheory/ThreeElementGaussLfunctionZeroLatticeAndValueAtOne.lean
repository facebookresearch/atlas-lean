/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeElementGaussLfunctionZeroLatticeAndValueAtOne

open MetaMathlibExt Complex

example :
    let χ : MulChar (ZMod 3) ℂ := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) = I * Real.sqrt 3 :=
  three_element_gauss_lfunction_zero_lattice_and_value_at_one.1
