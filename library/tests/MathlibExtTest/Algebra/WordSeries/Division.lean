/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WordSeries.Division

open WordSeries

-- The empty-word coefficient gives the unit case of exact division.
example (a : Series) (h : a.coeff [] = 1) : ∃ e, a * e = 1 := by
  have ha : a ≠ 0 := by intro he; rw [he, Series.zero_coeff] at h; exact zero_ne_one h
  apply Series.divide (b := 1) (d := a) ha ha (by simp)
  by_contra! hn
  exact one_ne_zero (h.symm.trans (a.below_ord [] (by simp only [List.length_nil]; omega)))
