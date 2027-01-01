/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import MathlibExt.Dynamics.PoincareBendixson

import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Biharmonic boundary data on a disk

The equation uses the Cartesian Laplacian even at the center. Only the boundary data and
radial derivatives use polar coordinates, with `Real.Angle` identifying angles modulo `2π`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PotentialTheory

open Laplacian Metric Set
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

/-- **Biharmonic value and slope data on a circle.** For $a>0$ and real data $g,h$ on angles
modulo $2\pi$, the solution set consists of the real functions $u$ on the plane satisfying
$\Delta(\Delta u)=0$ throughout $x^2+y^2<a^2$, where $\Delta=\partial_x^2+\partial_y^2$.
At $a\nu$ for $\nu=(\cos\theta,\sin\theta)$, the value is $g(\theta)$ and the derivative of
$r\mapsto u(r\nu)$ at $a$ from the left is $h(\theta)$. Increasing $r$ gives the outward unit
normal, even though the derivative uses only points inside the disk and on its boundary.

We use the following classical solution convention: $u$ is $C^4$ on the open disk, including
the center, and continuous on the closed disk. A continuous function $d$ on the punctured closed
disk gives the radial derivative at $r\nu$ for $0<r\le a$. No direction-independent radial
derivative at the center is required. Values outside the closed disk are unrestricted.
The specification describes all solutions without assuming that any exist.

Source: [V. Ivrii, *Partial Differential Equations* (§6.B, Example 6.B.3, (6.B.19)–(6.B.21),
p. 244; §6.3.1, polar coordinates and (6.3.3), p. 219)][ivrii2021pde]. -/
public def_wanted biharmonicDiskSolutions (radius : Ioi (0 : ℝ)) (g h : Real.Angle → ℝ) :
    let a := radius.val
    { S : Set (Plane → ℝ) // ∀ u, u ∈ S ↔
      ContDiffOn ℝ 4 u (ball 0 a) ∧
      (∀ x ∈ ball 0 a, Δ (Δ u) x = 0) ∧
      ContinuousOn u (closedBall 0 a) ∧
      ∃ d : Plane → ℝ, ContinuousOn d (closedBall 0 a \ {0}) ∧
        ∀ θ : Real.Angle,
          let ν : Plane := !₂[θ.cos, θ.sin]
          u (a • ν) = g θ ∧ d (a • ν) = h θ ∧
            ∀ r ∈ Ioc 0 a, HasDerivWithinAt (fun t : ℝ => u (t • ν)) (d (r • ν)) (Ioc 0 a) r }

-- The squared radius is biharmonic but not harmonic, with outward slope +2a rather than -2a.
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple (laplacian_norm_sq) in
example {a : ℝ} (ha : 0 < a)
    (S : DefWanted.Val (biharmonicDiskSolutions ⟨a, ha⟩ (fun _ => a ^ 2) (fun _ => 2 * a))) :
    (fun x : Plane => ‖x‖ ^ 2) ∈ S.val := by
  refine (S.property _).mpr ⟨(contDiff_norm_sq ℝ).contDiffOn, ?_, by fun_prop,
    fun x => 2 * ‖x‖, by fun_prop, ?_⟩
  · intro x _
    rw [show Δ (fun y : Plane => ‖y‖ ^ 2) = fun _ => 2 * (Module.finrank ℝ Plane : ℝ) from
      funext laplacian_norm_sq]
    simp
  · intro θ ν
    have hν : ‖ν‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [ν]
    refine ⟨by simp [norm_smul, hν], by simp [norm_smul, hν, ha.le], ?_⟩
    intro r hr
    simpa [norm_smul, hν, abs_of_pos hr.1] using
      (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioc 0 a)

end MathlibExt.Analysis.PotentialTheory
