/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoXNoPrincipalMultiple

open MetaMathlibExt Polynomial

example : ¬ (Ideal.span ({2,X} : Set ℤ[X])).IsPrincipal := by
  simpa using two_X_no_nonzero_principal_multiple 1 (by simp)
