/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.CompositionNeg164

open BinaryQuadraticForm.FormClass

example [Fact (¬IsSquare (-164 : ℤ))] : mk (D := (-164)) 2 2 21 (by decide) (by decide) *
    mk (D := (-164)) 6 2 7 (by decide) (by decide) =
    mk (D := (-164)) 3 2 14 (by decide) (by decide) := class_products_neg164.2
