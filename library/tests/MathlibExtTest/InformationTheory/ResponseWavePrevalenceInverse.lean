/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ResponseWavePrevalenceInverse
import Mathlib.Tactic

open Set InformationTheory

-- Of respondents, 12/27 answered positive on the first call and 3/27 on the
-- callback. The underlying positive fraction is one half, not 15/27.
example (p x y z : ℝ) (hp : p∈Ioo 0 1) (hx : x∈Ico 0 1) (hy : y∈Ico 0 1) (hz : 0<z)
    (a : (8/27)*z=(1-p)*(1-x)) (b : (4/27)*z=(1-p)*x*(1-x)) (c : (12/27)*z=p*(1-y))
    (d : (3/27)*z=p*y*(1-y)) : p=1/2 ∧ z=27/32 := by
  have law := response_wave_prevalence_inverse (8/27) (4/27) (12/27) (3/27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := law.2.1 p x y z ⟨hp,hx,hy,hz,a,b,c,d⟩
  norm_num at h; exact ⟨h.2.2.1,h.2.2.2.1⟩
