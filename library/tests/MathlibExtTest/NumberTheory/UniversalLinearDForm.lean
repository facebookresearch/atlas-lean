/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UniversalLinearDForm

/-! # Degenerate products of linear forms -/

open MetaMathlibExt

example (D : ℤ) (σ : List ℤ) : ¬ IsUniversalLinearDForm D σ [] := by
  intro h
  have hprod := (h.2.2 0 (by simp)).1
  exact (lt_irrefl 1) hprod.2.2.1

example (D : ℤ) (σ : List ℤ) : ¬ IsUniversalLinearDForm D σ [(6, 9)] := by
  intro h
  exact (by decide : Int.gcd 6 9 ≠ 1) (h.1 (6, 9) (by simp)).2
