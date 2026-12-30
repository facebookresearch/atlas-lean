/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hard-sphere dynamics

The configurations of `N` hard spheres of diameter `ε` in `ℝ^d`, their free flight, the elastic
collision law at a contact of two spheres, the motion from an initial configuration, and
pathological trajectories.

A configuration `Z` lists the positions `Z.1 i` and the velocities `Z.2 i` of the spheres
`i : Fin N`. The hard-sphere phase space `phaseSpace d N ε` holds the configurations whose spheres
are at distances greater than `ε`. Free flight (`freeFlight`) moves every sphere at its velocity,
and the collision law (`collisionVelocities`) gives the velocities of two spheres after they
collide. The motion from an initial configuration is described by its collision events
(`collisionEvent`): from each event, free flight runs up to the next time at which two spheres
touch, and there the spheres in contact that approach each other collide, unless some sphere
touches two others or some contact is grazing (`IsSingularContact`). `TrajectoryAt ε Z₀ t Z` says
that the motion from `Z₀` is at `Z` at time `t`, and `IsPathological ε Z₀` says that it reaches a
singular contact or has infinitely many collisions in a bounded time interval.

## Implementation notes

* Positions and velocities lie in `EuclideanSpace ℝ (Fin d)`, and a configuration is a pair of
  maps `Fin N → EuclideanSpace ℝ (Fin d)`, positions first.
* The page takes `d ≥ 2`, `N ≥ 1`, `ε > 0` and an initial configuration in the phase space; the
  definitions do not use these assumptions.
* The motion is encoded by its collision events, a choice of this module. Event `0` is the initial
  configuration at time `0`. Event `k + 1` is at the next contact time after event `k`, with the
  configuration just after the collisions there, so the velocities at a collision time are the
  ones after the collision. The next contact time is the infimum of the positive times at which
  free flight brings two spheres into contact.
* At a contact, the velocity of each sphere `i` changes by `-(ν_ij · (v_i - v_j)) ν_ij`, where
  `ν_ij = (x_i - x_j)/ε`, for each sphere `j` that touches it with `ν_ij · (v_i - v_j) < 0`, so
  pairs in contact at the same time collide at once. The page's collision law is applied this way
  only at contacts that are not singular.
* A contact in which more than two spheres touch is read as one at which some sphere touches two
  others. Simultaneous contacts between disjoint pairs are not singular merely because they
  coincide in time; any grazing contact is still singular.

## References

* [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials* (Section 4.1, (4.1.1), (4.1.2) and the definition of pathological
  trajectories before Proposition 4.1.1)][gallagher2013newton]
* The ATLAS roadmap page *Hard-sphere phase space, collision law and pathological trajectories*.
-/

public section

namespace MathlibExt.Dynamics.HardSphereDynamics

open scoped RealInnerProductSpace

variable {d N : ℕ}

/-- **Configurations.** A configuration of `N` spheres in `ℝ^d`: the positions and the velocities
of the spheres `i : Fin N`, positions first.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, the positions and velocities of the `N`
particles)][gallagher2013newton]; the ATLAS roadmap page *Hard-sphere phase space, collision law
and pathological trajectories*, which lists the positions before the velocities. -/
abbrev Config (d N : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))

/-- **Hard-sphere phase space.** The configurations of `N` spheres of diameter `ε` in `ℝ^d` whose
positions satisfy `‖x_i - x_j‖ > ε` for all `i ≠ j`.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, the domain `D_N` after (4.1.1))][gallagher2013newton]. -/
def phaseSpace (d N : ℕ) (ε : ℝ) : Set (Config d N) :=
  {Z | ∀ i j, i ≠ j → ε < ‖Z.1 i - Z.1 j‖}

/-- `Z` lies in the hard-sphere phase space exactly when `‖x_i - x_j‖ > ε` for all `i ≠ j`. -/
theorem mem_phaseSpace_iff {ε : ℝ} {Z : Config d N} :
    Z ∈ phaseSpace d N ε ↔ ∀ i j, i ≠ j → ε < ‖Z.1 i - Z.1 j‖ :=
  Iff.rfl

/-- **Free flight.** The configuration after time `t` of free flight from `Z`: each sphere `i` is
at `x_i + t v_i`, and the velocities are kept.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, (4.1.1))][gallagher2013newton], where the spheres move by
`dx_i/dt = v_i` and `dv_i/dt = 0` inside the phase space. -/
def freeFlight (t : ℝ) (Z : Config d N) : Config d N :=
  (fun i => Z.1 i + t • Z.2 i, Z.2)

/-- Free flight for time `t` moves each sphere `i` to `x_i + t v_i` and keeps the velocities. -/
theorem freeFlight_def (t : ℝ) (Z : Config d N) :
    freeFlight t Z = (fun i => Z.1 i + t • Z.2 i, Z.2) := by
  rw [freeFlight]

/-- **Contact.** The spheres `i ≠ j` of diameter `ε` touch at `Z`: `‖x_i - x_j‖ = ε`.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, the contact condition `|x_i - x_j| = ε` of
(4.1.2))][gallagher2013newton]. -/
def InContact (ε : ℝ) (Z : Config d N) (i j : Fin N) : Prop :=
  i ≠ j ∧ ‖Z.1 i - Z.1 j‖ = ε

/-- The spheres `i` and `j` touch at `Z` exactly when `i ≠ j` and `‖x_i - x_j‖ = ε`. -/
theorem inContact_iff {ε : ℝ} {Z : Config d N} {i j : Fin N} :
    InContact ε Z i j ↔ i ≠ j ∧ ‖Z.1 i - Z.1 j‖ = ε :=
  Iff.rfl

/-- **Collision law.** For a vector `ν` and velocities `v_i` and `v_j`, the pair of velocities
`v_i - (ν · (v_i - v_j)) ν` and `v_j + (ν · (v_i - v_j)) ν`.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, (4.1.2))][gallagher2013newton], which writes the
velocities before a collision of the spheres `i` and `j` as this map of the velocities after it,
with `ν = (x_i - x_j)/‖x_i - x_j‖`; the ATLAS roadmap page *Hard-sphere phase space, collision law
and pathological trajectories*, for the velocities after the collision as this map of the
velocities before it, with `ν = (x_i - x_j)/ε`. -/
noncomputable def collisionVelocities (ν vi vj : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (vi - ⟪ν, vi - vj⟫ • ν, vj + ⟪ν, vi - vj⟫ • ν)

/-- The collision law sends `ν`, `v_i` and `v_j` to `v_i - (ν · (v_i - v_j)) ν` and
`v_j + (ν · (v_i - v_j)) ν`. -/
theorem collisionVelocities_def (ν vi vj : EuclideanSpace ℝ (Fin d)) :
    collisionVelocities ν vi vj = (vi - ⟪ν, vi - vj⟫ • ν, vj + ⟪ν, vi - vj⟫ • ν) := by
  rw [collisionVelocities]

open scoped Classical in
/-- **Collisions at a contact.** The configuration `Z` with the velocity of each sphere `i`
changed by `-(ν_ij · (v_i - v_j)) ν_ij`, where `ν_ij = (x_i - x_j)/ε`, for each sphere `j` that
touches `i` with `ν_ij · (v_i - v_j) < 0`; the positions are kept.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, (4.1.2))][gallagher2013newton], for the collision law
at a contact of two spheres; the ATLAS roadmap page *Hard-sphere phase space, collision law and
pathological trajectories*, for the law as a map of the velocities before the collision, with
`ν_ij = (x_i - x_j)/ε`; the change of a velocity at several contacts at once is a choice of this
module. -/
noncomputable def collide (ε : ℝ) (Z : Config d N) : Config d N :=
  (Z.1, fun i => Z.2 i - ∑ j,
    if InContact ε Z i j ∧ ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ < 0 then
      ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ • (ε⁻¹ • (Z.1 i - Z.1 j))
    else 0)

open scoped Classical in
/-- The collisions at `Z` keep the positions and change the velocity of each sphere `i` by
`-(ν_ij · (v_i - v_j)) ν_ij`, where `ν_ij = (x_i - x_j)/ε`, for each sphere `j` touching it with
`ν_ij · (v_i - v_j) < 0`. -/
theorem collide_def (ε : ℝ) (Z : Config d N) :
    collide ε Z = (Z.1, fun i => Z.2 i - ∑ j,
      if InContact ε Z i j ∧ ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ < 0 then
        ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ • (ε⁻¹ • (Z.1 i - Z.1 j))
      else 0) := by
  rw [collide]

open scoped Classical in
/-- **Next contact time.** The infimum of the positive times `t` at which free flight from `Z`
for time `t` brings two spheres into contact, if there is such a time, and `none` otherwise.

Source: the ATLAS roadmap page *Hard-sphere phase space, collision law and pathological
trajectories*, whose spheres move freely between contacts; [I. Gallagher, L. Saint-Raymond and
B. Texier, *From Newton to Boltzmann: hard spheres and short-range potentials* (Section 4.1,
(4.1.1))][gallagher2013newton]. Taking the next contact time as this infimum is a choice of this
module. -/
noncomputable def nextContactTime (ε : ℝ) (Z : Config d N) : Option ℝ :=
  if {t : ℝ | 0 < t ∧ ∃ i j, InContact ε (freeFlight t Z) i j}.Nonempty then
    some (sInf {t : ℝ | 0 < t ∧ ∃ i j, InContact ε (freeFlight t Z) i j})
  else none

/-- The next contact time from `Z` is `s` exactly when free flight from `Z` reaches a contact at
some positive time and `s` is the infimum of these times. -/
theorem nextContactTime_eq_some_iff {ε s : ℝ} {Z : Config d N} :
    nextContactTime ε Z = some s ↔
      {t : ℝ | 0 < t ∧ ∃ i j, InContact ε (freeFlight t Z) i j}.Nonempty ∧
        sInf {t : ℝ | 0 < t ∧ ∃ i j, InContact ε (freeFlight t Z) i j} = s := by
  unfold nextContactTime
  split_ifs with h <;> simp [h]

/-- **Singular contact.** At `Z`, some sphere touches two others, or some contact of spheres `i`
and `j` is grazing: `ν_ij · (v_i - v_j) = 0`, where `ν_ij = (x_i - x_j)/ε`.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, the first case of the definition of pathological
trajectories before Proposition 4.1.1)][gallagher2013newton], a collision of more than two
particles or a grazing collision; the ATLAS roadmap page *Hard-sphere phase space, collision law
and pathological trajectories*, for a contact in which more than two spheres touch. -/
def IsSingularContact (ε : ℝ) (Z : Config d N) : Prop :=
  (∃ i j k, j ≠ k ∧ InContact ε Z i j ∧ InContact ε Z i k) ∨
    ∃ i j, InContact ε Z i j ∧ ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ = 0

/-- `Z` is a singular contact exactly when some sphere touches two others or some contact of
spheres `i` and `j` has `ν_ij · (v_i - v_j) = 0`, where `ν_ij = (x_i - x_j)/ε`. -/
theorem isSingularContact_iff {ε : ℝ} {Z : Config d N} :
    IsSingularContact ε Z ↔
      (∃ i j k, j ≠ k ∧ InContact ε Z i j ∧ InContact ε Z i k) ∨
        ∃ i j, InContact ε Z i j ∧ ⟪ε⁻¹ • (Z.1 i - Z.1 j), Z.2 i - Z.2 j⟫ = 0 :=
  Iff.rfl

open scoped Classical in
/-- **Collision events.** The `k`-th collision event of the motion from `Z₀`, a time and the
configuration just after the collisions at that time, if the motion has at least `k` collision
times. Event `0` is `Z₀` at time `0`. After an event `(t_k, Z_k)`, if free flight from `Z_k`
reaches a contact, with next contact time `s`, and the configuration after free flight for time
`s` is not a singular contact, event `k + 1` is the time `t_k + s` with the collisions at that
configuration; otherwise there is no event `k + 1`.

Source: the ATLAS roadmap page *Hard-sphere phase space, collision law and pathological
trajectories*, whose trajectory is the motion that free flight and the collision law generate;
[I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres and
short-range potentials* (Section 4.1, (4.1.1) and (4.1.2))][gallagher2013newton]. Describing the
motion by its collision events is a choice of this module. -/
noncomputable def collisionEvent (ε : ℝ) (Z₀ : Config d N) : ℕ → Option (ℝ × Config d N)
  | 0 => some (0, Z₀)
  | k + 1 => (collisionEvent ε Z₀ k).bind fun e => (nextContactTime ε e.2).bind fun s =>
      if IsSingularContact ε (freeFlight s e.2) then none
      else some (e.1 + s, collide ε (freeFlight s e.2))

/-- The collision event `0` of the motion from `Z₀` is `Z₀` at time `0`. -/
theorem collisionEvent_zero (ε : ℝ) (Z₀ : Config d N) :
    collisionEvent ε Z₀ 0 = some (0, Z₀) := by
  rw [collisionEvent]

open scoped Classical in
/-- If event `k` of the motion from `Z₀` is `(t_k, Z_k)` and the next contact time from `Z_k` is
`s`, the collision event `k + 1` is the time `t_k + s` with the collisions at the configuration
after free flight from `Z_k` for time `s`, unless that configuration is a singular contact; there
is no event `k + 1` when there is no event `k`, no next contact or a singular contact. -/
theorem collisionEvent_succ (ε : ℝ) (Z₀ : Config d N) (k : ℕ) :
    collisionEvent ε Z₀ (k + 1) =
      (collisionEvent ε Z₀ k).bind fun e => (nextContactTime ε e.2).bind fun s =>
        if IsSingularContact ε (freeFlight s e.2) then none
        else some (e.1 + s, collide ε (freeFlight s e.2)) := by
  rw [collisionEvent]

/-- **Trajectory.** The motion from `Z₀` is at the configuration `Z` at time `t`: for some
collision event `(t_k, Z_k)` of the motion, `t_k ≤ t`, the next contact time `s` from `Z_k`, if
there is one, satisfies `t < t_k + s`, and `Z` is the configuration after free flight from `Z_k`
for time `t - t_k`.

Source: the ATLAS roadmap page *Hard-sphere phase space, collision law and pathological
trajectories*, for the trajectory for `t ≥ 0` of an initial configuration. Describing it through
the collision events, with the configuration just after the collisions at each collision time, is
a choice of this module. -/
def TrajectoryAt (ε : ℝ) (Z₀ : Config d N) (t : ℝ) (Z : Config d N) : Prop :=
  ∃ k tk Zk, collisionEvent ε Z₀ k = some (tk, Zk) ∧ tk ≤ t ∧
    (∀ s, nextContactTime ε Zk = some s → t < tk + s) ∧ Z = freeFlight (t - tk) Zk

/-- The motion from `Z₀` is at `Z` at time `t` exactly when some collision event `(t_k, Z_k)` has
`t_k ≤ t`, `t` is before the next contact time after it, and `Z` is the free flight of `Z_k` for
time `t - t_k`. -/
theorem trajectoryAt_iff {ε t : ℝ} {Z₀ Z : Config d N} :
    TrajectoryAt ε Z₀ t Z ↔
      ∃ k tk Zk, collisionEvent ε Z₀ k = some (tk, Zk) ∧ tk ≤ t ∧
        (∀ s, nextContactTime ε Zk = some s → t < tk + s) ∧ Z = freeFlight (t - tk) Zk :=
  Iff.rfl

/-- **Pathological trajectory.** The motion from `Z₀` reaches a singular contact, that is, after
some collision event `(t_k, Z_k)` free flight from `Z_k` up to the next contact time reaches a
singular contact; or it has infinitely many collisions in a bounded time interval, that is, every
collision event exists and their times are at most some `T`.

Source: [I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres
and short-range potentials* (Section 4.1, the definition of pathological trajectories before
Proposition 4.1.1)][gallagher2013newton]. -/
def IsPathological (ε : ℝ) (Z₀ : Config d N) : Prop :=
  (∃ k tk Zk s, collisionEvent ε Z₀ k = some (tk, Zk) ∧ nextContactTime ε Zk = some s ∧
      IsSingularContact ε (freeFlight s Zk)) ∨
    ∃ T, ∀ k, ∃ tk Zk, collisionEvent ε Z₀ k = some (tk, Zk) ∧ tk ≤ T

/-- The motion from `Z₀` is pathological exactly when, after some collision event, free flight up
to the next contact time reaches a singular contact, or every collision event exists with time at
most some `T`. -/
theorem isPathological_iff {ε : ℝ} {Z₀ : Config d N} :
    IsPathological ε Z₀ ↔
      (∃ k tk Zk s, collisionEvent ε Z₀ k = some (tk, Zk) ∧ nextContactTime ε Zk = some s ∧
          IsSingularContact ε (freeFlight s Zk)) ∨
        ∃ T, ∀ k, ∃ tk Zk, collisionEvent ε Z₀ k = some (tk, Zk) ∧ tk ≤ T :=
  Iff.rfl

end MathlibExt.Dynamics.HardSphereDynamics
