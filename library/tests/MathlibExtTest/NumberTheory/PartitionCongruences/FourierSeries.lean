/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.FourierSeries

/-!
# Uniqueness and removal of a leading Fourier monomial
-/

open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein MathlibExt.PartitionCongruences
open PowerSeries UpperHalfPlane

example (a : ℂ⟦X⟧) (h : HasQSeries (X ^ 3 * a) (seriesParam ^ 3 * seriesParam)) :
    a = X :=
  (HasQSeries.unshift 3 h).unique HasQSeries.variable_series

example (c : ℂ) (f : ℍ → ℂ) (h : HasQSeries (PowerSeries.C c) f) : ∀ z, f z = c :=
  congrFun (h.unique_fun (HasQSeries.constant c))
