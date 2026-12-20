/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hall coefficient of the Drude model

In the steady state of the Drude model in a magnetic field `B = ![0, 0, b]`, the electric field
is `E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ B)` for the current density
`j = (n * q) • v`. For a current along the first axis this gives the longitudinal field, no field
along `B`, the transverse (Hall) field and the Hall coefficient `1 / (n * q)`.

## Main results

- `WantedExt.Physics.drude_hall_coefficient_of_ne_zero_of_pos`: the field and the Hall coefficient
  for any mass and relaxation time, given a nonzero charge and a positive density.
- `WantedExt.Physics.drude_hall_coefficient`: the same with a positive mass and relaxation time.

The components are indexed `0, 1, 2` for `x, y, z`.
-/

@[expose] public section

namespace WantedExt.Physics

open Matrix

/-- **The Drude field and Hall coefficient for any mass and relaxation time.** Let $q \ne 0$,
$n > 0$, $m$, $\tau$ and $b$ be real numbers, and let $E, v \in \mathbb{R}^3$ satisfy the
steady-state Drude equation $q(E + v \times B) - (m/\tau) v = 0$ with $B = (0, 0, b)$, where
$m/\tau$ is read as $0$ when $\tau = 0$. Write $j = nqv$. Then
$E = \frac{m}{nq^2\tau} j - \frac{1}{nq} (j \times B)$, again with a quotient by $0$ read as $0$.
If moreover $j = (j_x, 0, 0)$ with $j_x \ne 0$, then $E_x = \frac{m}{nq^2\tau} j_x$, $E_z = 0$ and
$E_y = \frac{j_x b}{nq}$, and when $b \ne 0$ the Hall coefficient $R_H = E_y / (j_x b)$ equals
$\frac{1}{nq}$, is positive exactly when $q$ is, and gives $n = \frac{1}{|q|\,|R_H|}$. Components
are indexed $0, 1, 2$ for $x, y, z$.

Source: derived here. -/
theorem drude_hall_coefficient_of_ne_zero_of_pos {q m n τ b : ℝ} (hq : q ≠ 0) (hn : 0 < n)
    {E v : Fin 3 → ℝ}
    (hSteady : q • (E + v ⨯₃ ![0, 0, b]) - (m / τ) • v = 0) :
    let j : Fin 3 → ℝ := (n * q) • v
    E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ ![0, 0, b]) ∧
    ∀ jₓ : ℝ, jₓ ≠ 0 → j = ![jₓ, 0, 0] →
      E 0 = m / (n * q ^ 2 * τ) * jₓ ∧ E 2 = 0 ∧ E 1 = jₓ * b / (n * q) ∧
      (b ≠ 0 → E 1 / (jₓ * b) = 1 / (n * q) ∧ (0 < E 1 / (jₓ * b) ↔ 0 < q) ∧
        n = 1 / (|q| * |E 1 / (jₓ * b)|)) := by
  intro j
  have hn0 : n ≠ 0 := hn.ne'
  have hnq : n * q ≠ 0 := mul_ne_zero hn0 hq
  -- The quotient by the relaxation time stays unevaluated: `τ` may be `0`.
  have hρ : m / (n * q ^ 2 * τ) = m / τ / (n * q ^ 2) := by
    rw [div_div, mul_comm τ]
  rw [hρ]
  generalize m / τ = c at hSteady ⊢
  set B : Fin 3 → ℝ := ![0, 0, b] with hB
  -- The steady state, solved for the field.
  have hEv : E = (c / q) • v - v ⨯₃ B := by
    have h : q • (E + v ⨯₃ B) = c • v := sub_eq_zero.mp hSteady
    have h' : E + v ⨯₃ B = (c / q) • v := by
      rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hq, one_smul]
    rw [← h', add_sub_cancel_right]
  have hjB : j ⨯₃ B = (n * q) • (v ⨯₃ B) := LinearMap.map_smul₂ _ _ _ _
  have hE : E = (c / (n * q ^ 2)) • j - (1 / (n * q)) • (j ⨯₃ B) := by
    rw [hjB, smul_smul]
    simp only [smul_smul]
    rw [show c / (n * q ^ 2) * (n * q) = c / q by field_simp,
      show 1 / (n * q) * (n * q) = 1 by field_simp, one_smul, ← hEv]
  refine ⟨hE, fun jₓ hjₓ hj => ?_⟩
  -- The velocity of a current along the first axis.
  have hv : v = ![jₓ / (n * q), 0, 0] := by
    have h : v = (1 / (n * q)) • j := by
      simp only [j, smul_smul, one_div, inv_mul_cancel₀ hnq, one_smul]
    rw [h, hj]
    funext i
    fin_cases i <;> simp [div_eq_inv_mul]
  have hE0 : E 0 = c / (n * q ^ 2) * jₓ := by
    rw [hEv, hv]
    simp [hB, cross_apply]
    field_simp
  have hE2 : E 2 = 0 := by
    rw [hEv, hv]
    simp [hB, cross_apply]
  have hE1 : E 1 = jₓ * b / (n * q) := by
    rw [hEv, hv]
    simp [hB, cross_apply]
    ring
  refine ⟨hE0, hE2, hE1, fun hb => ?_⟩
  have hR : E 1 / (jₓ * b) = 1 / (n * q) := by
    rw [hE1]
    field_simp
  refine ⟨hR, ?_, ?_⟩
  · rw [hR, one_div_pos]
    exact mul_pos_iff_of_pos_left hn
  · rw [hR, abs_div, abs_one, abs_mul, abs_of_pos hn]
    have hq' : 0 < |q| := abs_pos.mpr hq
    field_simp

-- The proof is `drude_hall_coefficient_of_ne_zero_of_pos`, which needs neither the positivity of
-- the mass nor that of the relaxation time.
set_option linter.unusedVariables false in
/-- Let carriers of charge `q ≠ 0`, mass `m > 0` and number density `n > 0` obey the Drude equation
of motion `m * dv/dt = q * (E + v × B) - (m / τ) * v`, with relaxation time `τ > 0`, in uniform
fields `E : Fin 3 → ℝ` and `B = b * e_z`, `B = ![0, 0, b]`, with current density `j = n * q * v`. In
a steady state, `dv/dt = 0`, so `q * (E + v × B) - (m / τ) * v = 0`. Then
`E = (m / (n * q ^ 2 * τ)) * j - (1 / (n * q)) * (j × B)`. In particular, if `j = j_x * e_x` with
`j_x ≠ 0`, then `E_x = ρ * j_x` with `ρ = m / (n * q ^ 2 * τ)` independent of `b`, `E_z = 0` and
`E_y = j_x * b / (n * q)`, so for `b ≠ 0` the Hall coefficient `R_H = E_y / (j_x * b)` is
`1 / (n * q)`. Hence `R_H` has the sign of `q` and `n = 1 / (|q| * |R_H|)`.

The components are indexed `0, 1, 2` for `x, y, z`.

Sources: TU Delft, *Open Solid State Notes*, chapter "Drude model", section on the Hall effect;
P. Drude, *Zur Elektronentheorie der Metalle*, Annalen der Physik 306 (1900), 566–613, for the
model; P. Drude, *Zur Elektronentheorie der Metalle; II. Teil. Galvanomagnetische und
thermomagnetische Effecte*, Annalen der Physik 308 (1900), 369–402, §2, eq. (18), for the Hall
field. -/
@[nolint unusedArguments]
theorem drude_hall_coefficient {q m n τ b : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (hn : 0 < n) (hτ : 0 < τ) {E v : Fin 3 → ℝ}
    (hSteady : q • (E + v ⨯₃ ![0, 0, b]) - (m / τ) • v = 0) :
    let j : Fin 3 → ℝ := (n * q) • v
    E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ ![0, 0, b]) ∧
    ∀ jₓ : ℝ, jₓ ≠ 0 → j = ![jₓ, 0, 0] →
      E 0 = m / (n * q ^ 2 * τ) * jₓ ∧ E 2 = 0 ∧ E 1 = jₓ * b / (n * q) ∧
      (b ≠ 0 → E 1 / (jₓ * b) = 1 / (n * q) ∧ (0 < E 1 / (jₓ * b) ↔ 0 < q) ∧
        n = 1 / (|q| * |E 1 / (jₓ * b)|)) :=
  drude_hall_coefficient_of_ne_zero_of_pos hq hn hSteady

end WantedExt.Physics
