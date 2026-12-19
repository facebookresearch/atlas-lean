/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# External film resistance of a catalyst pellet

A first-order reaction with rate constant `k ≥ 0` runs in an isothermal pellet with internal
effectiveness factor `η > 0`, normalized at the surface concentration `cs`, so the rate per unit
pellet volume is `η * k * cs`. A film with coefficient `km > 0` on the external surface of area
`Sp > 0` of a pellet of volume `Vp > 0` carries the reactant from the bulk concentration `cb`;
`Kf = Sp / Vp * km` is the film coefficient per unit pellet volume. The steady surface balance
`η * k * cs = Kf * (cb - cs)` has the unique solution `cs = Kf * cb / (η * k + Kf)`, so the
observed rate is `kobs * cb` with `kobs = η * k * Kf / (η * k + Kf)`. For `k > 0` the
resistances add, `1 / kobs = 1 / (η * k) + 1 / Kf`, and `kobs / k` tends to `η` as `Kf` tends
to infinity; for every `k ≥ 0`, `kobs` tends to `η * k`.

## Main result

* `Chemistry.Transport.catalystPellet_externalFilmResistance`

## References

* [J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*
  (§7.4.1, Equations 7.24–7.28, pp. 366–367; §7.4.5, Equations 7.53, 7.55 and 7.58,
  pp. 381–383)][rawlings2026chemreacfun]
-/

namespace Chemistry.Transport

open Filter
open scoped Topology

/-- External film resistance of a catalyst pellet. Let `k ≥ 0` be the first-order rate
constant, `cb` the bulk concentration and `η > 0` the internal effectiveness factor, normalized
at the pellet surface concentration `cs`, so that the rate per unit pellet volume is
`η * k * cs`. The supplied `η` is a coefficient in this rate law: for `k > 0` and `cs > 0` it is
the ratio of the pellet rate to the rate `k * cs` at the surface concentration, and when `k = 0`
or `cs = 0` both rates vanish, that ratio is undefined, and `η` is only the coefficient. Let
`km > 0` be the external film coefficient, `Sp, Vp > 0` the external surface area and the volume
of the pellet, and `Kf = Sp / Vp * km` the film coefficient per unit pellet volume. Then:

* the steady surface balance `η * k * cs = Kf * (cb - cs)` holds exactly when
  `cs = Kf * cb / (η * k + Kf)`;
* at that surface concentration the observed rate is `kobs * cb`, where
  `kobs = η * k * Kf / (η * k + Kf)`;
* for `k > 0`, `1 / kobs = 1 / (η * k) + 1 / Kf`, and `kobs / k` tends to `η` as `Kf` tends to
  infinity (with `k` and `η` fixed);
* for every `k ≥ 0`, `kobs` tends to `η * k` as `Kf` tends to infinity;
* for `k = 0` the observed rate `kobs * cb` is zero;
* for `k > 0` the overall effectiveness factor, normalized at the bulk concentration, is the
  coefficient `kobs / k`: for `cb > 0` it is the ratio of the observed rate `kobs * cb` to
  `k * cb`, and at `cb = 0`, where both rates vanish and that ratio is undefined, `kobs / k` is
  the coefficient extended to zero concentration. It is not the `η` of these formulas: internal
  `η = 1 / 2`, `k = 2` and `Kf = 3` give `kobs = 3 / 4` and overall factor `3 / 8`, while the
  formula for `kobs` with `3 / 8` in place of `η` gives `3 / 5`.

The bulk concentration is nonnegative in the model, `cb = 0` included; the hypothesis `_hcb`
records this, and the identities hold without it.

Source: [J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing (§7.4.1,
Equations 7.24–7.28, pp. 366–367: the pellet rate as a volume integral and as the surface flux
scaled by `Sp / Vp`, and the effectiveness factor normalized at the surface concentration;
§7.4.5, Equation 7.53 and Equation 7.55, p. 382: the flux boundary condition with external
mass-transfer coefficient `km` and the Biot number; Equation 7.58 and the paragraph after it,
pp. 382–383: the effectiveness factor normalized at the bulk
concentration)][rawlings2026chemreacfun].
The lumped surface balance, its solution, the reciprocal identity, the limits and the numerical
example are derived here. -/
public theorem catalystPellet_externalFilmResistance {k cb η km Sp Vp Kf : ℝ} (hk : 0 ≤ k)
    (_hcb : 0 ≤ cb) (hη : 0 < η) (hkm : 0 < km) (hSp : 0 < Sp) (hVp : 0 < Vp)
    (hKf : Kf = Sp / Vp * km) :
    (∀ cs : ℝ, η * k * cs = Kf * (cb - cs) ↔ cs = Kf * cb / (η * k + Kf)) ∧
    η * k * (Kf * cb / (η * k + Kf)) = η * k * Kf / (η * k + Kf) * cb ∧
    (0 < k → 1 / (η * k * Kf / (η * k + Kf)) = 1 / (η * k) + 1 / Kf) ∧
    (0 < k → Tendsto (fun K : ℝ ↦ η * k * K / (η * k + K) / k) atTop (𝓝 η)) ∧
    Tendsto (fun K : ℝ ↦ η * k * K / (η * k + K)) atTop (𝓝 (η * k)) ∧
    (k = 0 → η * k * Kf / (η * k + Kf) * cb = 0) ∧
    ((1 / 2 : ℝ) * 2 * 3 / ((1 / 2) * 2 + 3) = 3 / 4 ∧ (3 / 4 : ℝ) / 2 = 3 / 8 ∧
      (3 / 8 : ℝ) * 2 * 3 / ((3 / 8) * 2 + 3) = 3 / 5) := by
  have hKfpos : 0 < Kf := hKf ▸ mul_pos (div_pos hSp hVp) hkm
  have hηk : 0 ≤ η * k := mul_nonneg hη.le hk
  have hden : 0 < η * k + Kf := add_pos_of_nonneg_of_pos hηk hKfpos
  have hlim : Tendsto (fun K : ℝ ↦ η * k * K / (η * k + K)) atTop (𝓝 (η * k)) := by
    have hsq : Tendsto (fun K : ℝ ↦ (η * k) ^ 2 / (η * k + K)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h := (tendsto_const_nhds (x := η * k)).sub hsq
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK' : η * k + K ≠ 0 := (add_pos_of_nonneg_of_pos hηk hK).ne'
    field_simp
    ring
  refine ⟨fun cs ↦ ?_, ?_, fun hkpos ↦ ?_, fun hkpos ↦ ?_, hlim, fun hk0 ↦ ?_, ?_⟩
  · rw [eq_div_iff hden.ne']
    constructor <;> intro h <;> linear_combination h
  · ring
  · have hηk' : 0 < η * k := mul_pos hη hkpos
    field_simp
    ring
  · have h := hlim.div_const k
    rwa [mul_div_cancel_right₀ η hkpos.ne'] at h
  · simp [hk0]
  · norm_num

end Chemistry.Transport
