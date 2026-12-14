/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CriticalAntiviralInhibition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the critical antiviral inhibition

Witnesses for the definitions of `Domains.Biology.Epidemiology.CriticalAntiviralInhibition`, with
all four rates equal to `1`, so that the critical number of target cells is `1`:

* at `u = 2` target cells the critical inhibition is `1/2`, and an inhibition of strength `3/5`
  gives a within-host reproduction number `4/5 < 1`, one of strength `2/5` gives `6/5 > 1`;
* a state with no virus at constant target cells solves the quasi-steady-state system, untreated
  and treated, and its virus is effective against any later untreated peak.
-/

namespace DomainsTest.Biology.Epidemiology.CriticalAntiviralInhibition

open Set Domains.Biology.Epidemiology.CriticalAntiviralInhibition

/-- The model with all four rates equal to `1`. -/
def unit : Params := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩

theorem criticalCells_unit : unit.criticalCells = 1 := by
  simp [Params.criticalCells, unit]

theorem criticalInhibition_unit (u : ℝ) : unit.criticalInhibition u = 1 - 1 / u := by
  simp [Params.criticalInhibition, unit]

theorem criticalInhibition_unit_two : unit.criticalInhibition 2 = 1 / 2 := by
  rw [criticalInhibition_unit]
  norm_num

theorem reproduction_unit (etaB etaP u : ℝ) :
    unit.reproduction etaB etaP u = u * (1 - etaP) * (1 - etaB) := by
  simp [Params.reproduction, unit]

theorem target_etaB_etaP :
    Target.infection.etaB (3 / 10) = 3 / 10 ∧ Target.infection.etaP (3 / 10) = 0 ∧
      Target.replication.etaB (3 / 10) = 0 ∧ Target.replication.etaP (3 / 10) = 3 / 10 := by
  simp [Target.etaB, Target.etaP]

theorem reproduction_unit_infection_three_fifths :
    unit.reproduction (Target.infection.etaB (3 / 5)) (Target.infection.etaP (3 / 5)) 2 =
      4 / 5 := by
  rw [reproduction_unit]
  norm_num [Target.etaB, Target.etaP]

theorem reproduction_unit_replication_two_fifths :
    unit.reproduction (Target.replication.etaB (2 / 5)) (Target.replication.etaP (2 / 5)) 2 =
      6 / 5 := by
  rw [reproduction_unit]
  norm_num [Target.etaB, Target.etaP]

/-- An inhibition of strength `3/5` exceeds the critical inhibition at `2` target cells, so the
reproduction number is below `1`. -/
theorem reproduction_lt_one_of_three_fifths (target : Target) :
    unit.reproduction (target.etaB (3 / 5)) (target.etaP (3 / 5)) 2 < 1 :=
  (Params.reproduction_target_lt_one_iff target two_pos _).2
    (by rw [criticalInhibition_unit_two]; norm_num)

/-- An inhibition of strength `2/5` is below the critical inhibition at `2` target cells, so the
reproduction number is above `1`. -/
theorem one_lt_reproduction_of_two_fifths (target : Target) :
    1 < unit.reproduction (target.etaB (2 / 5)) (target.etaP (2 / 5)) 2 :=
  (Params.one_lt_reproduction_target_iff target two_pos _).2
    (by rw [criticalInhibition_unit_two]; norm_num)

/-- At the critical inhibition the reproduction number is exactly `1`. -/
theorem reproduction_eq_one_at_critical (target : Target) :
    unit.reproduction (target.etaB (1 / 2)) (target.etaP (1 / 2)) 2 = 1 :=
  (Params.reproduction_target_eq_one_iff target two_pos _).2 criticalInhibition_unit_two.symm

/-- The reproduction number is the ratio `(1 - η) / (1 - η^c)`: `4/5 = (2/5) / (1/2)`. -/
theorem reproduction_unit_eq_div :
    unit.reproduction (Target.infection.etaB (3 / 5)) (Target.infection.etaP (3 / 5)) 2 =
      (1 - 3 / 5) / (1 - unit.criticalInhibition 2) :=
  Params.reproduction_target_eq_div _ two_pos _

theorem criticalInhibition_unit_one_lt_two :
    unit.criticalInhibition 1 < unit.criticalInhibition 2 :=
  unit.criticalInhibition_strictMonoOn (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_lt_two

/-- A state with target cells `u` and no virus is a quasi-steady-state run, whatever the
inhibitions and the treatment time. -/
theorem isQssRun_const (P : Params) (etaB etaP tTr u : ℝ) :
    IsQssRun P etaB etaP tTr (fun _ => u) (fun _ => 0) := by
  refine ⟨fun t _ => ⟨?_, ?_⟩, fun t _ => ⟨?_, ?_⟩⟩ <;>
  · simpa using hasDerivWithinAt_const _ _ _

/-- The state with target cells `u` and no virus is a treated run of itself. -/
theorem isTreatedRun_const (P : Params) (target : Target) (eta tTr u : ℝ) :
    IsTreatedRun P (fun _ => u) (fun _ => 0) target eta tTr (fun _ => u) (fun _ => 0) :=
  ⟨isQssRun_const _ _ _ _ _, rfl, rfl⟩

/-- A constant virus attains its maximum at time `0`, before any `tHat > 0`. -/
theorem isEffective_const (tHat : ℝ) (h : 0 < tHat) : IsEffective (fun _ => (0 : ℝ)) tHat :=
  ⟨0, le_rfl, fun _ _ => le_rfl, h⟩

end DomainsTest.Biology.Epidemiology.CriticalAntiviralInhibition
