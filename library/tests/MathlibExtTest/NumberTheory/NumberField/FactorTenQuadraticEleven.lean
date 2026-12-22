/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.FactorTenQuadraticEleven

example : (Ideal.span ({(⟨4,1⟩ : ℤ√11)} : Set (ℤ√11))).IsPrime :=
  Zsqrtd.factor_ten_sqrt_eleven.2.1
