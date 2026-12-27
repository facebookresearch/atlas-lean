/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.Higuchi
import Mathlib.Tactic.NormNum

/-!
# Higuchi moving-front model tests

Check the initial conditions and flux convention without assuming derivatives at time zero.
The zero-horizon example exercises the closed time domain when the positive-time interval is
empty; it is not a solution on a nontrivial time interval.
-/

namespace DomainsTest.Biology.Biochemistry.Higuchi

open Domains.Biology.Biochemistry.Higuchi

private theorem not_mem_zero_horizon {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 0) : False :=
  (not_lt_of_ge ht.2) ht.1

example : PlanarModel where
  thickness := 1
  loading := 2
  solubility := 1
  diffusivity := 1
  horizon := 0
  front := fun _ => 0
  concentration := fun _ _ => 0
  released := fun _ => 0
  thickness_pos := by norm_num
  solubility_pos := by norm_num
  solubility_lt_loading := by norm_num
  diffusivity_pos := by norm_num
  horizon_nonneg := le_rfl
  front_zero := rfl
  front_continuous := continuousOn_const
  front_contDiff := contDiffOn_const
  front_inside := fun _ ht => (not_mem_zero_horizon ht).elim
  linear_profile := fun _ ht => (not_mem_zero_horizon ht).elim
  released_zero := rfl
  mass_balance := fun _ ht => (not_mem_zero_horizon ht).elim
  linear_mass_balance := fun _ ht => (not_mem_zero_horizon ht).elim
  sink_slope := fun _ ht => (not_mem_zero_horizon ht).elim
  release_flux := fun _ ht => (not_mem_zero_horizon ht).elim

example (p : PlanarModel) (t : ℝ) (ht : t ∈ Set.Ioc 0 p.horizon) :
    p.concentration 0 t = 0 := by
  have h := p.linear_profile t ht 0 ⟨le_rfl, (p.front_inside t ht).1.le⟩
  simpa only [mul_zero, zero_div] using h

example (p : PlanarModel) (horizon_pos : 0 < p.horizon) :
    HasDerivWithinAt p.released (p.diffusivity * p.solubility / p.front p.horizon)
      (Set.Icc 0 p.horizon) p.horizon :=
  p.release_flux _ ⟨horizon_pos, le_rfl⟩

example (s : SphericalModel) : s.remaining 0 - s.remaining 0 = 0 := sub_self _

example (s : SphericalModel) (t : ℝ) (ht : t ∈ Set.Ioc 0 s.horizon) :
    s.concentration (s.core t) t = s.solubility ∧ s.concentration s.radius t = 0 :=
  s.boundary_values t ht

example (s : SphericalModel) (t : ℝ) (ht : t ∈ Set.Ioc 0 s.horizon) :
    ∃ slope : ℝ,
      HasDerivWithinAt (fun r => s.concentration r t) slope (Set.Icc (s.core t) s.radius)
        s.radius ∧
      HasDerivWithinAt (fun u => s.remaining 0 - s.remaining u)
        (-(4 * Real.pi * s.radius ^ 2 * s.diffusivity) * slope) (Set.Icc 0 s.horizon) t :=
  s.release_flux t ht

end DomainsTest.Biology.Biochemistry.Higuchi
