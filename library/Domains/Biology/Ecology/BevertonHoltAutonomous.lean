/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BevertonHoltCushingHenson

/-!
# Global convergence of the autonomous Beverton–Holt equation

For inherent growth `ν > 1` and a constant carrying capacity `K > 0`, the Beverton–Holt
recurrence `x_{t+1} = ν K x_t / (K + (ν - 1) x_t)` sends every positive initial population to
`K`: the solution converges to `K`.

## Main results

* `WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted.tendsto_orbit_const`: every
  positive solution with constant carrying capacity `K` converges to `K`.

## Implementation notes

The proof takes the first Cushing–Henson theorem,
`Domains.Biology.Ecology.BevertonHoltCushingHenson.exists_unique_periodic_attractor`, with period
`1`: every positive solution approaches one positive `1`-periodic solution, so the difference of
two positive solutions tends to zero. The solution starting at `K` is constant, since
`ν K K / (K + (ν - 1) K) = K`, so a positive solution minus `K` tends to zero.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted

open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit orbit_succ
  exists_unique_periodic_attractor)

open Filter Topology

/-- **Global convergence of the autonomous Beverton–Holt equation**: for `ν > 1`, `K > 0` and
`x₀ > 0`, the solution with constant carrying capacity `K` converges to `K`.

Source: Elaydi and Sacker (2005, J. Difference Equ. Appl.), §1. -/
public theorem tendsto_orbit_const {ν K x₀ : ℝ} (hν : 1 < ν) (hK : 0 < K)
    (hx₀ : 0 < x₀) :
    Tendsto (orbit ν (fun _ => K) x₀) atTop (𝓝 K) := by
  obtain ⟨z, -, -, -, hz⟩ := exists_unique_periodic_attractor hν one_pos (fun _ => hK)
    (fun _ => rfl : Function.Periodic (fun _ : ℕ => K) 1)
  -- The solution starting at `K` stays at `K`.
  have hconst (t : ℕ) : orbit ν (fun _ => K) K t = K := by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [orbit_succ, ih]
        show ν * K * K / (K + (ν - 1) * K) = K
        rw [show K + (ν - 1) * K = ν * K by ring]
        exact mul_div_cancel_left₀ K (mul_ne_zero (zero_lt_one.trans hν).ne' hK.ne')
  have h := (hz x₀ hx₀).sub (hz K hK)
  simp only [hconst, sub_sub_sub_cancel_right, sub_zero] at h
  simpa only [sub_add_cancel, zero_add] using h.add_const K

end WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted
