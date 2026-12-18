/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SixFactorizationsSqrtTen

open MetaMathlibExt

example : Irreducible (⟨-2,1⟩ : Zsqrtd 10) :=
  sqrt_ten_six_irreducible_factorizations.2.2.2.2.2.1
