/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.Friedewald
import Mathlib.Tactic.NormNum

/-!
# Arithmetic checks for the Friedewald estimate
-/

open Domains.Biology.Biochemistry.Friedewald

-- Direct values (mg/dL) distinguish total cholesterol from HDL and the default ratio from eight.
example : ldlEstimate 180 43 200 = 97 := by norm_num [ldlEstimate]

example : ldlEstimate 180 43 200 ⟨8, by norm_num⟩ = 112 := by norm_num [ldlEstimate]

-- With triglycerides at 200 mg/dL the gap is 15 mg/dL, independently of total and HDL cholesterol.
example (C H : ℝ) : ldlEstimate C H 200 ⟨8, by norm_num⟩ - ldlEstimate C H 200 = 15 := by
  rw [sub_friedewald]
  norm_num

-- Below five, the gap reverses sign; a positive nonintegral ratio is permitted.
example : ldlEstimate 180 43 200 ⟨5 / 2, by norm_num⟩ - ldlEstimate 180 43 200 = -40 := by
  norm_num [ldlEstimate]

-- At a ratio above five, positive triglycerides put the fixed-ratio estimate strictly below it.
example (C H : ℝ) {T : ℝ} (hT : 0 < T) (r : Set.Ioi (0 : ℝ)) (hr : 5 < r.val) :
    ldlEstimate C H T < ldlEstimate C H T r :=
  strictMono_ratio C H hT (show (⟨5, Nat.ofNat_pos⟩ : Set.Ioi (0 : ℝ)) < r from hr)

-- The gap grows with triglycerides at ratio eight, including for fractional concentrations.
example (C H : ℝ) :
    ldlEstimate C H (99 / 2) ⟨8, by norm_num⟩ - ldlEstimate C H (99 / 2) <
      ldlEstimate C H 73 ⟨8, by norm_num⟩ - ldlEstimate C H 73 :=
  strictMono_gap C H (r := ⟨8, by norm_num⟩) (by norm_num) (by norm_num)

-- Zero triglycerides remove all dependence on the ratio.
example (C H : ℝ) (r : Set.Ioi (0 : ℝ)) : ldlEstimate C H 0 r = C - H := by simp [ldlEstimate]
