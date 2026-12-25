/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Polynomial.HilbertSyzygy

open CategoryTheory MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted

example (k : Type) [Field k] (M : ModuleCat.{0} (MvPolynomial (Fin 0) k)) :
    HasProjectiveDimensionLE M 0 :=
  hs_mvPolynomial k 0 M

example (k : Type) [Field k] (M : ModuleCat.{0} (MvPolynomial (Fin 2) k)) :
    HasProjectiveDimensionLE M 2 :=
  hs_mvPolynomial k 2 M
