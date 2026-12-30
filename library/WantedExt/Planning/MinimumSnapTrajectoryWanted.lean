/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Minimum-snap and minimum-jerk polynomial trajectories

A trajectory in `ℝᵐ` through waypoints at given times `0 = t₀ < t₁ < ⋯ < t_M = T` is
parameterized, on each of its `M` segments, by a polynomial of degree at most `N` in the time
`t`, so that it is given by a coefficient vector `c ∈ ℝ^{mM(N+1)}`. Its smoothness energy is the
integrated squared Euclidean norm `∫₀ᵀ ‖y^{(r)}(t)‖² dt` of its `r`-th derivative (minimum
acceleration for `r = 2`, minimum jerk for `r = 3`, minimum snap for `r = 4`). Planning such a
trajectory is a convex quadratic program: the energy is a positive-semidefinite quadratic form in
`c`, and waypoint positions, endpoint derivatives, sampled corridor box constraints and
continuity of the first `r - 1` derivatives at the junctions are linear constraints in `c`.

## Main definitions

* `segmentPolynomial c j i`: the polynomial of coordinate `i` on segment `j`.
* `smoothnessEnergy r t c`: the integrated squared norm of the `r`-th derivative, segment by
  segment.
* `CorridorSample`, `IsAdmissible`: the constraints of the planning problem.

## Main statements

* `minimumSnap_isConvexQuadraticProgram`: the energy is `cᵀ H c` for a positive-semidefinite `H`,
  and the admissible coefficient vectors are those with `A c = d` and `G c ≤ h`.

## References

* D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for Quadrotors*,
  Proceedings of the 2011 IEEE International Conference on Robotics and Automation (ICRA),
  2520–2525, doi:10.1109/ICRA.2011.5980409, read in the authors' copy, Section V, Eqs. (9)–(11),
  and Section V-B.
-/

@[expose] public section

namespace WantedExt.Planning.MinimumSnapTrajectoryWanted

open Polynomial Matrix

/-- **Segment polynomials of a piecewise-polynomial trajectory.** For a coefficient vector
`c : Fin M × Fin (N + 1) × Fin m → ℝ` of a trajectory in `ℝᵐ` with `M` segments of degree at most
`N`, the polynomial `∑_{ℓ ≤ N} c (j, ℓ, i) X^ℓ` in the time variable giving coordinate `i` on
segment `j`.

Source: D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for
Quadrotors*, ICRA 2011, read in the authors' copy, Section V, Eq. (9). -/
noncomputable def segmentPolynomial {m M N : ℕ} (c : Fin M × Fin (N + 1) × Fin m → ℝ)
    (j : Fin M) (i : Fin m) : ℝ[X] :=
  ∑ ℓ : Fin (N + 1), C (c (j, ℓ, i)) * X ^ (ℓ : ℕ)

/-- **Derivatives of a segment.** The `k`-th derivative at time `s` of the trajectory on segment
`j`, as the vector in `ℝᵐ` of the values at `s` of the `k`-th derivatives of its coordinate
polynomials (for `k = 0`, its position at time `s`). -/
noncomputable def segmentDeriv {m M N : ℕ} (c : Fin M × Fin (N + 1) × Fin m → ℝ) (j : Fin M)
    (k : ℕ) (s : ℝ) : Fin m → ℝ :=
  fun i => (derivative^[k] (segmentPolynomial c j i)).eval s

/-- **Smoothness energy.** For a derivative order `r`, knot times `t₀ < t₁ < ⋯ < t_M` and a
coefficient vector `c`, the integral `∫_{t₀}^{t_M} ‖y^{(r)}(s)‖₂² ds` of the squared Euclidean norm
of the `r`-th derivative of the trajectory, computed segment by segment: the sum over the segments
`j` of `∫_{t_j}^{t_{j+1}} ∑_i (y_{j,i}^{(r)}(s))² ds`, where `y_{j,i}` is the polynomial of
coordinate `i` on segment `j`.

Source: D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for
Quadrotors*, ICRA 2011, read in the authors' copy, Section V, Eq. (10) (the position part of the
cost). -/
noncomputable def smoothnessEnergy {m M N : ℕ} (r : ℕ) (t : Fin (M + 1) → ℝ)
    (c : Fin M × Fin (N + 1) × Fin m → ℝ) : ℝ :=
  ∑ j : Fin M, ∫ s in t j.castSucc..t j.succ,
    ∑ i, ((derivative^[r] (segmentPolynomial c j i)).eval s) ^ 2

/-- **Sampled corridor box constraints.** A box constraint at the time `time` on the segment
`segment`, on the image `L y(time)` of the position under the linear map `L : ℝᵐ → ℝᵐ`: every
coordinate of `L y(time)` lies between the corresponding coordinates of `lower` and `upper`. With
`L` the identity it bounds each coordinate of the position. -/
structure CorridorSample (m M : ℕ) where
  /-- The segment on which the constraint is sampled. -/
  segment : Fin M
  /-- The sample time. -/
  time : ℝ
  /-- The linear map applied to the position. -/
  map : Matrix (Fin m) (Fin m) ℝ
  /-- The lower corner of the box. -/
  lower : Fin m → ℝ
  /-- The upper corner of the box. -/
  upper : Fin m → ℝ

/-- **Admissible trajectories.** For a derivative order `r`, knot times `t₀ < ⋯ < t_M`,
waypoints `w₀, …, w_M ∈ ℝᵐ`, endpoint derivatives `a_k, b_k ∈ ℝᵐ` for `0 ≤ k ≤ r - 1` and
finitely many corridor samples, a coefficient vector `c` is admissible when:
* each segment `j` passes through the waypoints at its ends: `y_j(t_j) = w_j` and
  `y_j(t_{j+1}) = w_{j+1}`;
* the first segment has `y^{(k)}(t₀) = a_k` and the last segment has `y^{(k)}(t_M) = b_k` for
  `0 ≤ k ≤ r - 1`;
* at every junction `t_{j+1}` the derivatives of order `0 ≤ k ≤ r - 1` of segments `j` and
  `j + 1` agree (`C^{r-1}` continuity);
* every corridor sample `(j, s, L, lower, upper)` has `lower ≤ L y_j(s) ≤ upper` coordinatewise.

The derivative orders follow the page: `C^{r-1}` continuity and prescribed endpoint derivatives
`a_k`, `b_k` for `0 ≤ k ≤ r - 1`. The source, whose cost uses the `k_r`-th derivative, instead
imposes continuity of the first `k_r` derivatives at the junctions and fixes each endpoint
derivative of order `1, …, k_r` to zero or leaves it free.

Source: D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for
Quadrotors*, ICRA 2011, read in the authors' copy, Section V, the constraints of Eq. (10) (waypoint
positions, endpoint derivatives and junction continuity), and Section V-B (corridor constraints at
sampled times, on a linear image of the position). -/
def IsAdmissible {m M N K : ℕ} (r : ℕ) (t : Fin (M + 1) → ℝ) (w : Fin (M + 1) → Fin m → ℝ)
    (a b : Fin r → Fin m → ℝ) (samples : Fin K → CorridorSample m M)
    (c : Fin M × Fin (N + 1) × Fin m → ℝ) : Prop :=
  (∀ j : Fin M, segmentDeriv c j 0 (t j.castSucc) = w j.castSucc ∧
    segmentDeriv c j 0 (t j.succ) = w j.succ) ∧
  (∀ j : Fin M, (j : ℕ) = 0 → ∀ k : Fin r, segmentDeriv c j k (t 0) = a k) ∧
  (∀ j : Fin M, j.succ = Fin.last M → ∀ k : Fin r, segmentDeriv c j k (t (Fin.last M)) = b k) ∧
  (∀ j j' : Fin M, j'.castSucc = j.succ → ∀ k : Fin r,
    segmentDeriv c j k (t j.succ) = segmentDeriv c j' k (t j.succ)) ∧
  (∀ q, (samples q).lower ≤
      (samples q).map *ᵥ segmentDeriv c (samples q).segment 0 (samples q).time ∧
    (samples q).map *ᵥ segmentDeriv c (samples q).segment 0 (samples q).time ≤ (samples q).upper)

/-- **Minimum-snap and minimum-jerk trajectory planning is a convex quadratic program.** Fix a
derivative order `r ≥ 1` (`r = 2` minimum acceleration, `r = 3` minimum jerk, `r = 4` minimum
snap), a horizon `T > 0`, `M ≥ 1` segments on knot times `0 = t₀ < t₁ < ⋯ < t_M = T` and a degree
`N ≥ 2r - 1`, and parameterize the trajectories in `ℝᵐ` by the coefficient vectors
`c ∈ ℝ^{M × (N+1) × m}` of their segment polynomials (`segmentPolynomial`). Then the smoothness
energy `J_r = ∫₀ᵀ ‖y^{(r)}(t)‖₂² dt` (`smoothnessEnergy`) is `cᵀ H c` for a symmetric
positive-semidefinite matrix `H`, and for any waypoints `w₀, …, w_M`, endpoint derivatives
`a_k, b_k` (`0 ≤ k ≤ r - 1`) and corridor samples, the admissible coefficient vectors
(`IsAdmissible`: waypoint positions, endpoint derivatives, `C^{r-1}` junction continuity and
sampled corridor box constraints) are exactly those with `A c = d` and `G c ≤ h` for some real
matrices `A`, `G` and vectors `d`, `h`.

Source: D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for
Quadrotors*, ICRA 2011, read in the authors' copy, Section V, Eqs. (9)–(11), and Section V-B,
which formulate the problem as the quadratic program `min cᵀ H c + fᵀ c` subject to linear
constraints. The source does not prove that `H` is positive semidefinite. -/
public theorem_wanted minimumSnap_isConvexQuadraticProgram {m M N K : ℕ} (r : ℕ) (hr : 1 ≤ r)
    (T : ℝ) (hT : 0 < T) (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ) (ht : StrictMono t) (ht₀ : t 0 = 0)
    (htM : t (Fin.last M) = T) (hN : 2 * r - 1 ≤ N) (w : Fin (M + 1) → Fin m → ℝ)
    (a b : Fin r → Fin m → ℝ) (samples : Fin K → CorridorSample m M) :
    (∃ H : Matrix (Fin M × Fin (N + 1) × Fin m) (Fin M × Fin (N + 1) × Fin m) ℝ,
      H.PosSemidef ∧ ∀ c, smoothnessEnergy r t c = c ⬝ᵥ (H *ᵥ c)) ∧
    ∃ (p q : ℕ) (A : Matrix (Fin p) (Fin M × Fin (N + 1) × Fin m) ℝ) (d : Fin p → ℝ)
      (G : Matrix (Fin q) (Fin M × Fin (N + 1) × Fin m) ℝ) (h : Fin q → ℝ),
      ∀ c, IsAdmissible r t w a b samples c ↔ A *ᵥ c = d ∧ G *ᵥ c ≤ h

end WantedExt.Planning.MinimumSnapTrajectoryWanted
