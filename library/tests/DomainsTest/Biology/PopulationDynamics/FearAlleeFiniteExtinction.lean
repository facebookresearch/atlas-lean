/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.FearAlleeFiniteExtinction

open FearAlleeSIP

-- When the threshold equals capacity, the two positive axis equilibria coincide.
example {q : Parameters} (h : q.L = q.K) (s : ℝ) :
    rates q s 0 0 = (0, 0, 0) ↔ s = 0 ∨ s = q.K := by
  simpa only [h, or_self] using susceptibleAxis_equilibria q s

-- A negative threshold supplies no additional nonnegative equilibrium on the axis.
example {q : Parameters} (h : q.L < 0) {s : ℝ} (hs : 0 ≤ s) :
    rates q s 0 0 = (0, 0, 0) ↔ s = 0 ∨ s = q.K := by
  simpa only [(h.trans_le hs).ne', or_false] using susceptibleAxis_equilibria q s

-- Explicit zero trajectory tests the non-Lipschitz boundary with no predator pressure.
example (q : Parameters) : IsSolution q (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro t _
  have h := (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
  simpa [rates, Real.zero_rpow q.r_pos.ne'] using And.intro h (And.intro h h)

-- This trajectory has a corner at zero: it is -t for negative times but identically zero
-- on the solution domain. A two-sided derivative at time zero would reject it.
example (q : Parameters) :
    IsSolution q (fun t : ℝ => max (-t) 0) (fun _ => 0) (fun _ => 0) := by
  intro t ht
  have h := (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
  have hz (s : ℝ) (hs : s ∈ Set.Ici 0) : max (-s) 0 = 0 := max_eq_right (neg_nonpos.mpr hs)
  have hc : HasDerivWithinAt (fun s : ℝ => max (-s) 0) 0 (Set.Ici 0) t :=
    h.congr hz (hz t ht)
  simpa [rates, hz t ht, Real.zero_rpow q.r_pos.ne'] using And.intro hc (And.intro h h)
