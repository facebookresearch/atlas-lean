/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComaximalCubesMinusFiftyThreeOneOhNine

open MetaMathlibExt

example (z : Zsqrtd (-109)) : ¬Associated (⟨4,1⟩ : Zsqrtd (-109)) (z^3) :=
  (comaximal_cubes_minus_53_and_109.2.2.2 z).1
