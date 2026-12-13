/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindModePairingLagPeak
import Mathlib.Tactic

open InformationTheory Set

-- With amplitude ratios 1/2,1/2 and high rate 4/7, an exact two-lag tie is possible.
example (k : ℕ) : let d := fun i : ℕ => let n := i+2
      |((4/7:ℝ)^n+((4/7)*(1/2)*(1/2))^n/(1/2))/2-
        (((4/7)*(1/2))^n+((4/7)*(1/2))^n/(1/2))/2|
    d k=d 0 ↔ k=0 ∨ k=1 := by
  intro d
  obtain ⟨m,_,pre,all⟩ := blind_mode_pairing_lag_peak (4/7) (1/2) (1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have z : m=0 := by by_contra! e; have q := pre 0 (Nat.pos_of_ne_zero e); norm_num at q
  subst m; have e := (all k).2
  change d k=d 0 ↔ _ at e; norm_num at e; rw [show d 0=3/49 by norm_num [d]]; exact e
