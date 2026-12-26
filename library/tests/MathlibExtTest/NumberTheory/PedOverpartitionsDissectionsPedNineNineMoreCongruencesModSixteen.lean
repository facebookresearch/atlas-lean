/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedOverpartitionsDissectionsPedNineNineMoreCongruencesModSixteen

/-! Tests for the further congruences modulo 16 for `pedNineNine`. -/

open PowerSeries

namespace MetaMathlibExt

open MetaMathlibExt.QPochhammer

/-- Congruence (58) at `α = 0`, `n = 1`. -/
example : pedNineNine 166 ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 1).1
  norm_num at h
  exact h

/-- Congruence (59) at `α = 0`, `n = 1`. -/
example : pedNineNine 193 ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 1).2.1
  norm_num at h
  exact h

/-- Congruence (60) at `α = 0`, `β = 1`, `n = 0`. -/
example : pedNineNine 787 ≡ 8 * constantCoeff (qEulerProduct 1) ^ 7 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 1 0 0).2.2.1
  norm_num at h
  exact h

/-- Congruence (61) at `α = 0`, `β = 0`, `n = 0`, `i = 2`. -/
example : pedNineNine 1327 ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 0).2.2.2.1 2 (by decide)
  norm_num at h
  exact h

/-- Congruence (62) at `α = 0`, `n = 0`. -/
example : pedNineNine 526 ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 0).2.2.2.2.1
  norm_num at h
  exact h

/-- Congruence (63) at `α = 0`, `n = 0`. -/
example : pedNineNine 283 ≡ pedNineNine 31 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 0).2.2.2.2.2.1
  norm_num at h
  exact h

/-- Congruence (64) at `α = 0`, `γ = 1`, `n = 0`. -/
example : pedNineNine 3307 ≡ 8 * constantCoeff (qEulerProduct 1) ^ 5 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 1 0).2.2.2.2.2.2.1
  norm_num at h
  exact h

/-- Congruence (65) at `α = 0`, `γ = 0`, `n = 0`, `j = 3`. -/
example : pedNineNine 7843 ≡ 0 [ZMOD 16] := by
  have h := (pedNineNine_more_congruences_mod_sixteen 0 0 0 0).2.2.2.2.2.2.2 3 (by decide)
  norm_num at h
  exact h

end MetaMathlibExt
