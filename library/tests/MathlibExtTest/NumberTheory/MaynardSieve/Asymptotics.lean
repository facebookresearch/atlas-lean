/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests for Maynard's sieve under a level of distribution
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.Asymptotics

open MeasureTheory MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open WantedExt.NumberTheory.Polymath8b

/-- The profile `1` on the open simplex `(0, 1)` in one variable. -/
private noncomputable def unitProfile : (Fin 1 → ℝ) → ℝ :=
  fun x => if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then 1 else 0

private theorem isLipschitzProfile_unitProfile : IsLipschitzProfile 1 unitProfile :=
  isLipschitzProfile_of_contDiff contDiff_const

private theorem maynardJ_unitProfile : maynardJ 1 0 unitProfile = 1 := by
  have h : ∀ x : Fin 1 → ℝ, ∫ t in (0 : ℝ)..1, unitProfile (Function.update x 0 t) = 1 := by
    intro x
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ioo fun t ht => by
        simp [unitProfile, ht.1, ht.2]]
    simp
  simp [maynardJ, h, Measure.real, Real.volume_Icc_pi]

/-- With one shift and the profile `1`, the reduction gives infinitely many primes. -/
example (hEH : ElliottHalberstamAt (1 / 2)) : {n : ℕ | n.Prime}.Infinite := by
  have h := infinite_lt_primeShiftCount_of_isLipschitzProfile (H := {0}) (k := 1) (ρ := 0) rfl
    (by simpa using MetaMathlibExt.isAdmissibleFinset_singleton_zero)
    isLipschitzProfile_unitProfile (by norm_num) hEH (by simp [maynardJ_unitProfile])
  refine h.mono fun n hn => ?_
  by_contra hp
  have hp' : ¬ n.Prime := hp
  simp [primeShiftCount, Finset.filter_singleton, hp'] at hn

end MathlibExtTest.NumberTheory.MaynardSieve.Asymptotics
