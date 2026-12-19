/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Net thermal efficiency and net heat rate

The net thermal efficiency and the net heat rate of a generating station, with the conversions
from heat rates read in kilojoules or British thermal units per net kilowatt-hour.

## i. Overview

Let `Q > 0` be the thermal energy supplied to a generating station and `Gnet > 0` the net
electrical energy it generates during the same reporting period, both read in one energy unit.
The net thermal efficiency is `Gnet / Q` and the net heat rate is `Q / Gnet`. A heat rate `h` read
in kilojoules per net kilowatt-hour gives the efficiency `3600 / h`, since one kilowatt-hour is
3600 kJ; a heat rate read in British thermal units per net kilowatt-hour gives it with the factor
`3600000 / 1055.05585262`, about 3412, in place of 3600. In neither case is the efficiency the
numerical reciprocal `1 / h`. The definition `netThermalEfficiencyAndHeatRate` gives the pair
`(Gnet / Q, Q / Gnet)` together with the proofs of these conversions.

## ii. Key results

- `WantedExt.Physics.netThermalEfficiencyAndHeatRate`: the net thermal efficiency and the net heat
  rate, with the kJ per kWh and Btu per kWh conversions.

## iii. Table of contents

- A. Net thermal efficiency and net heat rate

## iv. References

- U.S. Energy Information Administration, *What is the efficiency of different types of power
  plants?*, https://www.eia.gov/tools/faqs/faq.php?id=107&t=3 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Physics

/-! ## A. Net thermal efficiency and net heat rate -/

/-- **Net thermal efficiency and net heat rate.** Let `Q > 0` be the thermal energy supplied to a
generating station and `Gnet > 0` the net electrical energy it generates during the same reporting
period, both read in one common energy unit. The net thermal efficiency is `ηnet = Gnet / Q`, and
the net heat rate is `Q / Gnet`, in that unit of thermal input per that unit of net output. The
definition gives the pair `(Gnet / Q, Q / Gnet)` together with the following conversions, for
every size `u > 0` of the common unit in joules.

The readings are `u * Q / 1000` kilojoules of heat and `u * Gnet / 3600000` net kilowatt-hours,
since one kilowatt-hour is 3600 kJ. With `h = (u * Q / 1000) / (u * Gnet / 3600000)`, the
numerical heat rate in kJ per net kWh, the efficiency is `ηnet = 3600 / h`. With
`h' = (u * Q / 1055.05585262) / (u * Gnet / 3600000)`, the numerical heat rate in Btu per net kWh
for the International Table British thermal unit of 1055.05585262 J, the efficiency is
`ηnet = c / h'` with `c = 3600000 / 1055.05585262`, a factor that rounds to 3412. A heat rate is
not a percentage: `ηnet ≠ 1 / h` and `ηnet ≠ 1 / h'`, so the numerical reciprocal of a heat rate
without the unit conversion is not the efficiency.

Source: U.S. Energy Information Administration, *What is the efficiency of different types of
power plants?*, https://www.eia.gov/tools/faqs/faq.php?id=107&t=3 (not read; unverified). -/
noncomputable def netThermalEfficiencyAndHeatRate (Q Gnet : ℝ) (hQ : 0 < Q) (hGnet : 0 < Gnet) :
    {p : ℝ × ℝ //
      p = (Gnet / Q, Q / Gnet) ∧
      (∀ u : ℝ, 0 < u →
        p.1 = 3600 / ((u * Q / 1000) / (u * Gnet / 3600000)) ∧
          p.1 ≠ 1 / ((u * Q / 1000) / (u * Gnet / 3600000))) ∧
      (∀ u : ℝ, 0 < u →
        p.1 = 3600000 / 1055.05585262 / ((u * Q / 1055.05585262) / (u * Gnet / 3600000)) ∧
          p.1 ≠ 1 / ((u * Q / 1055.05585262) / (u * Gnet / 3600000))) ∧
      round (3600000 / 1055.05585262 : ℝ) = 3412} := by
  refine ⟨(Gnet / Q, Q / Gnet), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hh : 0 < (u * Q / 1000) / (u * Gnet / 3600000) := by positivity
    have heq : Gnet / Q = 3600 / ((u * Q / 1000) / (u * Gnet / 3600000)) := by
      field_simp
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact fun h => absurd ((div_left_inj₀ hh.ne').mp h) (by norm_num)
  · have hh : 0 < (u * Q / 1055.05585262) / (u * Gnet / 3600000) := by positivity
    have heq : Gnet / Q =
        3600000 / 1055.05585262 / ((u * Q / 1055.05585262) / (u * Gnet / 3600000)) := by
      field_simp
    refine ⟨heq, ?_⟩
    rw [heq]
    exact fun h => absurd ((div_left_inj₀ hh.ne').mp h) (by norm_num)
  · rw [round_eq, Int.floor_eq_iff]
    norm_num

end WantedExt.Physics
