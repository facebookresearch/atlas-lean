/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.UnitInterval

/-!
# Grid cutoffs on the cube

The flat-topped cutoff `ψ` on the real line has `ψ(t) = 1` for `|t| < 1`, `ψ(t) = 2 - |t|` for
`1 ≤ |t| ≤ 2` and `ψ(t) = 0` for `|t| > 2`. For positive integers `d` and `N`, the grid cutoff
`φ_m` centred at `m / N`, for `m ∈ {0, …, N}^d`, is the function on the cube `[0, 1]^d` given by
the product over the coordinates `j` of `ψ(3N x_j - 3m_j)`, where `x_j` and `m_j` are the `j`-th
coordinates of `x` and `m`.

## Main definitions

* `flatCutoff`: the flat-topped cutoff `ψ`.
* `gridCutoff`: the grid cutoffs `φ_m` on `[0, 1]^d`.

## References

* [D. Yarotsky, *Error bounds for approximations with deep ReLU networks*][yarotsky2017error]
-/

public section

namespace Cslib.MachineLearning.GridCutoff

open unitInterval

/-- **Flat-topped cutoff.** The function `ψ` on the real line with `ψ(t) = 1` for `|t| < 1`,
`ψ(t) = 2 - |t|` for `1 ≤ |t| ≤ 2` and `ψ(t) = 0` for `|t| > 2`.

Source: [D. Yarotsky, *Error bounds for approximations with deep ReLU networks*
(§3.2, proof of Theorem 1, the definition after (5), p. 10)][yarotsky2017error]. -/
noncomputable def flatCutoff (t : ℝ) : ℝ :=
  if |t| < 1 then 1 else if |t| ≤ 2 then 2 - |t| else 0

/-- `flatCutoff t` is `1` for `|t| < 1`, `2 - |t|` for `1 ≤ |t| ≤ 2` and `0` otherwise. -/
theorem flatCutoff_def (t : ℝ) :
    flatCutoff t = if |t| < 1 then 1 else if |t| ≤ 2 then 2 - |t| else 0 := by
  rw [flatCutoff]

/-- On `|t| < 1` the flat-topped cutoff is `1`. -/
theorem flatCutoff_of_abs_lt_one {t : ℝ} (h : |t| < 1) : flatCutoff t = 1 := by
  simp [flatCutoff, h]

/-- On `1 ≤ |t| ≤ 2` the flat-topped cutoff is `2 - |t|`. -/
theorem flatCutoff_of_one_le_abs_of_abs_le_two {t : ℝ} (h₁ : 1 ≤ |t|) (h₂ : |t| ≤ 2) :
    flatCutoff t = 2 - |t| := by
  simp [flatCutoff, not_lt.mpr h₁, h₂]

/-- On `|t| > 2` the flat-topped cutoff is `0`. -/
theorem flatCutoff_of_two_lt_abs {t : ℝ} (h : 2 < |t|) : flatCutoff t = 0 := by
  have h₁ : ¬ |t| < 1 := by linarith
  simp [flatCutoff, h₁, not_le.mpr h]

/-- **Grid cutoffs.** For positive integers `d` and `N` and an index `m = (m_1, …, m_d)` in the
grid `{0, …, N}^d`, the grid cutoff centred at `m / N` is the function `φ_m` on the cube
`[0, 1]^d` given by `φ_m(x) = ∏_{j = 1}^d ψ(3N x_j - 3m_j)` for `x = (x_1, …, x_d)`, where `ψ`
is `flatCutoff`. The
cube is `Fin d → unitInterval` and the grid is `Fin d → Fin (N + 1)`. The formula makes sense
for every `d` and `N`, and the definition does not restrict them.

Source: [D. Yarotsky, *Error bounds for approximations with deep ReLU networks*
(§3.2, proof of Theorem 1, (5), p. 10)][yarotsky2017error]. -/
noncomputable def gridCutoff (d N : ℕ) (m : Fin d → Fin (N + 1)) (x : Fin d → I) : ℝ :=
  ∏ j, flatCutoff (3 * N * (x j : ℝ) - 3 * (m j : ℕ))

/-- `gridCutoff d N m x` is the product over the coordinates `j` of `ψ(3N x_j - 3m_j)`, where
`ψ` is the flat-topped cutoff `flatCutoff` and `x_j`, `m_j` are the `j`-th coordinates of `x` and
`m`. -/
theorem gridCutoff_def (d N : ℕ) (m : Fin d → Fin (N + 1)) (x : Fin d → I) :
    gridCutoff d N m x = ∏ j, flatCutoff (3 * N * (x j : ℝ) - 3 * (m j : ℕ)) := by
  rw [gridCutoff]

end Cslib.MachineLearning.GridCutoff
