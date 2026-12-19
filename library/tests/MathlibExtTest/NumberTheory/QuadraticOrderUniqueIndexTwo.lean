/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticOrderUniqueIndexTwo

open MetaMathlibExt

example : ∃ I : Ideal (QuadraticAlgebra ℤ (-4) 0), ¬ I.IsPrincipal := by
  obtain ⟨I, _, h, _⟩ := quadratic_order_unique_nonprincipal_index_two 4 (by decide)
  exact ⟨I, h⟩
