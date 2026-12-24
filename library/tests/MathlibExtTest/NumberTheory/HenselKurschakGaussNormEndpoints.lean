/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HenselKurschakGaussNormEndpoints

open MetaMathlibExt Polynomial

example {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] (f : K[X])
    (hm : f.Monic) (hf : Irreducible f) (h : f.coeff 0 ≠ 0) :
    f.gaussNorm (NormedField.toAbsoluteValue K) 1 = max ‖f.coeff 0‖ 1 := by
  simpa only [hm.leadingCoeff, norm_one] using
    hensel_kurschak_gauss_norm_endpoints f hf h (leadingCoeff_ne_zero.mpr hf.ne_zero)
