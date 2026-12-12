/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DarkFreeOccupancySkewCalibration
import Mathlib.Tactic

open InformationTheory Real

-- The mean spacing h=1, three illuminated variances and skew difference fix the analog constants,
-- without specifying the number of sites or the common electronic third cumulant.
example (n : ℕ) (hn : 0<n) (p d g v e : ℝ) (dp : 0<d) (gp : 0<g) :
    let V := fun u : ℝ => v+(n:ℝ)*g^2*u*(1-u)
    let Q := fun u : ℝ => e+(n:ℝ)*g^3*u*(1-u)*(1-2*u)
    (n:ℝ)*g*d=1 → V p=6 → V (p+d)=27/4 → V (p+2*d)=7 →
    Q (p+d)-Q p= -9/8 → v=3 ∧ g=2 := by
  intro V Q step a b c skew
  have law := dark_free_occupancy_skew_calibration n hn p d g v e dp gp
  dsimp only [V] at a b c; dsimp only [Q] at skew; dsimp only at law
  rw [step,a,b,c,skew] at law
  norm_num at law; exact ⟨law.1.symm,law.2.symm⟩
