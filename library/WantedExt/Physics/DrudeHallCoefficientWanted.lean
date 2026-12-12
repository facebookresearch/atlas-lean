/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic

/-! # The Hall coefficient of the Drude model -/

namespace WantedExt.Physics

open Matrix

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
public theorem_wanted drude_hall_coefficient {q m n τ b : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (hn : 0 < n) (hτ : 0 < τ) {E v : Fin 3 → ℝ}
    (hSteady : q • (E + v ⨯₃ ![0, 0, b]) - (m / τ) • v = 0) :
    let j : Fin 3 → ℝ := (n * q) • v
    E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ ![0, 0, b]) ∧
    ∀ jₓ : ℝ, jₓ ≠ 0 → j = ![jₓ, 0, 0] →
      E 0 = m / (n * q ^ 2 * τ) * jₓ ∧ E 2 = 0 ∧ E 1 = jₓ * b / (n * q) ∧
      (b ≠ 0 → E 1 / (jₓ * b) = 1 / (n * q) ∧ (0 < E 1 / (jₓ * b) ↔ 0 < q) ∧
        n = 1 / (|q| * |E 1 / (jₓ * b)|))

end WantedExt.Physics
