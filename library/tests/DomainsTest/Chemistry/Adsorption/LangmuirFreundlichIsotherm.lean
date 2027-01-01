/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.LangmuirFreundlichIsotherm
import Mathlib.Tactic.NormNum

/-!
# Tests for the Langmuir–Freundlich isotherm

* The value `a b p^c / (1 + b p^c)` at `a = 2`, `b = 1`, `c = 2`, `p = 1`.
* For `c = 1` it is the Langmuir loading.
* Strict increase, the limit `a` at infinity, and the slopes at `0⁺` for `c = 1/2` and `c = 2`.
* A finite nonzero Henry constant for `c = 1` and none for `c = 1/2`.
-/

namespace DomainsTest.Chemistry.Adsorption.LangmuirFreundlichIsotherm

open Domains.Chemistry.Adsorption.LangmuirFreundlichIsotherm
open Domains.Chemistry.Adsorption.LangmuirIsotherm (langmuirLoading)
open Filter Set Topology

/-- At `a = 2`, `b = 1`, `c = 2` and `p = 1` the loading is `1`. -/
example : langmuirFreundlichLoading 2 1 2 1 = 1 := by
  norm_num [langmuirFreundlichLoading]

/-- For `c = 1` the loading is the Langmuir loading. -/
example (a b p : ℝ) : langmuirFreundlichLoading a b 1 p = langmuirLoading a b p :=
  langmuirFreundlichLoading_one a b p

/-- With `a = 3`, `b = 1/2`, `c = 1/2` the loading at `1` is below the loading at `4`. -/
example :
    langmuirFreundlichLoading 3 (1 / 2) (1 / 2) 1 < langmuirFreundlichLoading 3 (1 / 2) (1 / 2) 4 :=
  langmuirFreundlichLoading_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (4 : ℝ) ∈ Ici 0) (by norm_num)

/-- The loading tends to `a = 3` at infinity. -/
example : Tendsto (langmuirFreundlichLoading 3 (1 / 2) (1 / 2)) atTop (𝓝 3) :=
  tendsto_langmuirFreundlichLoading_atTop 3 (by norm_num) (by norm_num)

/-- For `c = 1/2` the slope at `0⁺` is infinite. -/
example : Tendsto (fun p ↦ langmuirFreundlichLoading 3 (1 / 2) (1 / 2) p / p) (𝓝[>] 0) atTop :=
  tendsto_langmuirFreundlichLoading_div_atTop (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- For `c = 2` the slope at `0⁺` is zero. -/
example : Tendsto (fun p ↦ langmuirFreundlichLoading 3 (1 / 2) 2 p / p) (𝓝[>] 0) (𝓝 0) :=
  tendsto_langmuirFreundlichLoading_div_zero 3 (1 / 2) (by norm_num)

/-- For `c = 1` there is a finite nonzero Henry constant. -/
example : ∃ K, K ≠ 0 ∧
    Tendsto (fun p ↦ langmuirFreundlichLoading 3 (1 / 2) 1 p / p) (𝓝[>] 0) (𝓝 K) :=
  (exists_tendsto_langmuirFreundlichLoading_div_iff (by norm_num) (by norm_num) one_pos).2 rfl

/-- For `c = 1/2` there is none. -/
example : ¬ ∃ K, K ≠ 0 ∧
    Tendsto (fun p ↦ langmuirFreundlichLoading 3 (1 / 2) (1 / 2) p / p) (𝓝[>] 0) (𝓝 K) := by
  rw [exists_tendsto_langmuirFreundlichLoading_div_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Chemistry.Adsorption.LangmuirFreundlichIsotherm
