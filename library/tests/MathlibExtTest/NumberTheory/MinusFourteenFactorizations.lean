/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusFourteenFactorizations

example : Irreducible (⟨5, -2⟩ : Zsqrtd (-14)) := Zsqrtd.minusFourteen_factorizations.2.2.2.2

#print axioms Zsqrtd.minusFourteen_factorizations
