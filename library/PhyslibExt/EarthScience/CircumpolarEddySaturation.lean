/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Eddy saturation of circumpolar transport

In a channel model, a zonal current of uniform vertical shear `s` with zero velocity at the
bottom flows through a channel of depth `H` and width `L`, so its depth-mean velocity is
`H * s / 2` and its zonal volume transport is `T = L * H * (H * s / 2)`.
The eddy energy `J > 0` integrated over depth is produced at the rate `α₂ * (|f| / N) * s * J`
and damped at the rate `lam * J`.

## i. Overview

In equilibrium the transport depends only on `N`, `H`, `L`, `f`, `lam` and `α₂`, so two
equilibria with the same parameters have equal transport.

## ii. Key results

- `EarthScience.circumpolar_eddy_saturation`: the equilibrium transport is
  `lam * N * H ^ 2 * L / (2 * α₂ * |f|)`, and equilibria with the same parameters have equal
  transport.

## iii. Table of contents

- A. Equilibrium transport

## iv. References

- D. P. Marshall, M. H. P. Ambaum, J. R. Maddison, D. R. Munday and L. Novak, *Eddy saturation
  and frictional control of the Antarctic Circumpolar Current*, Geophysical Research Letters 44
  (2017), §2, pp. 286–288, equations (4)–(7) and the discussion following (7)
  (not read; unverified)
-/

public section

namespace EarthScience

/-! ### A. Equilibrium transport -/

/-- **Eddy saturation of circumpolar transport in a uniform-shear channel.** Let the depth $H$,
the width $L$ and the uniform buoyancy frequency $N$ be positive, let the constant Coriolis
parameter $f$ be negative, and let $s$ be the uniform vertical shear of the zonal current, with
zero velocity at the bottom, so that the zonal volume transport is $T = LH(Hs/2)$. Let $J > 0$
be the eddy energy integrated over depth, $0 < \alpha_2 \le 1$ the coefficient of energy
production and $\lambda > 0$ (the argument `lam`) the damping rate of the eddy energy. If
production balances dissipation, $\alpha_2 (|f|/N) s J = \lambda J$, then the transport is
$T = \lambda N H^2 L / (2 \alpha_2 |f|)$, and every other such equilibrium $(s', J', T')$ with
$J' > 0$ and the same $H$, $L$, $N$, $f$, $\lambda$ and $\alpha_2$ has the same transport
$T' = T$. The bound $\alpha_2 \le 1$ and the positivity of $\lambda$ are assumptions of the
model; the conclusion does not use them.

Source: D. P. Marshall, M. H. P. Ambaum, J. R. Maddison, D. R. Munday and L. Novak, *Eddy
saturation and frictional control of the Antarctic Circumpolar Current*, Geophysical Research
Letters 44 (2017), §2, pp. 286–288, equations (4)–(7) and the discussion following (7)
(not read; unverified). -/
theorem circumpolar_eddy_saturation {H L N f α₂ lam s J T : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hN : 0 < N) (hf : f < 0) (hJ : 0 < J) (hα₂ : 0 < α₂) (_hα₂one : α₂ ≤ 1) (_hlam : 0 < lam)
    (hT : T = L * H * (H * s / 2)) (hbal : α₂ * (|f| / N) * s * J = lam * J) :
    T = lam * N * H ^ 2 * L / (2 * α₂ * |f|) ∧
      ∀ s' J' T' : ℝ, 0 < J' → T' = L * H * (H * s' / 2) →
        α₂ * (|f| / N) * s' * J' = lam * J' → T' = T := by
  have hf' : 0 < |f| := abs_pos.mpr hf.ne
  have key : ∀ s J T : ℝ, 0 < J → T = L * H * (H * s / 2) →
      α₂ * (|f| / N) * s * J = lam * J → T = lam * N * H ^ 2 * L / (2 * α₂ * |f|) := by
    intro s J T hJ hT hbal
    -- `J` cancels from the balance.
    have hs : α₂ * (|f| / N) * s = lam := mul_right_cancel₀ hJ.ne' hbal
    rw [hT, ← hs]
    field_simp
  exact ⟨key s J T hJ hT hbal, fun s' J' T' hJ' hT' hbal' => by
    rw [key s' J' T' hJ' hT' hbal', key s J T hJ hT hbal]⟩

end EarthScience
