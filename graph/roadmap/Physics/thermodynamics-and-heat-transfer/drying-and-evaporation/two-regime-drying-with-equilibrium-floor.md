# Two-regime drying with an equilibrium floor

Fix the equilibrium moisture
`Xeq ≥ 0` at a given water activity, with `Xeq < Xc` and initial moisture `Xeq ≤ X0`.
Take dry-solid mass `ms`, area `A`, constant drying flux `Nc`, and falling-rate coefficient
`kd` all positive, and write `c = A * Nc / ms`. In consistent units, the closed-form
`moistureTrajectory` starts at `X0`, is continuous, and never falls below `Xeq`.

* If `Xc < X0`, the switch time `tc = (X0 - Xc) / c` is positive and the trajectory reaches
  `Xc` there. The linear branch has derivative `-c` before `tc`. The exponential branch,
  `Xeq + (Xc - Xeq) * exp (-kd * (t - tc))` from the switch onwards, has derivative
  `-kd * (X(t) - Xeq)` for `tc < t`. The trajectory stays strictly above `Xeq`.
  Differentiability at `tc` and continuity of its derivative there each hold exactly
  when `kd * (Xc - Xeq) = c`.
* If `X0 ≤ Xc`, only the exponential from `X0` is used; the falling-rate law holds
  everywhere, including at time zero. In particular `X0 = Xc` does not require matching,
  and `X0 = Xeq` gives the constant equilibrium trajectory. When `Xeq < X0` the floor
  is strict in this regime too.

The formulas extend to all real times, so continuity, the floor and the stated branch
laws are proved on this extension. Starts below equilibrium are excluded. The regime
terminology follows *AENG 252*, Lecture 05, section “Drying rate periods”; the two rate
laws are stipulations, not rate constants derived from the lecture.
