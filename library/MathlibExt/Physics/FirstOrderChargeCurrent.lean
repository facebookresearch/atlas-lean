/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-order charge and current about a resting plasma

`WantedExt.Physics.plasmaTimeDerivative`, `WantedExt.Physics.plasmaDivergence`, and
`WantedExt.Physics.plasmaNumberBalance` define the time derivative, spatial divergence,
and number-balance residual.

## Main results

`WantedExt.Physics.first_order_charge_current` proves equilibrium neutrality, exact
polynomial charge and current identities, their amplitude derivatives, and the
continuity implication for smooth perturbations with positive charge magnitude and
positive equilibrium density.

Sources: MIT OpenCourseWare, *22.611J Introduction to Plasma Physics I*, Fall 2003,
Chapter 4, "Fluid Description of Plasma", §4.6, p. 75 (PDF page 12), Eqs. (4.77)–(4.78)
before the quasi-neutrality step (4.79), and Eq. (4.73),
https://ocw.mit.edu/courses/22-611j-introduction-to-plasma-physics-i-fall-2003/05a1bba54c1ba9ff2208355d70120ce0_chap4.pdf#page=12;
Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function", Eqs. (4.5)–(4.8),
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html;
"Moments of Kinetic Equation", Eq. (4.36),
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html;
"Plane Waves in Homogeneous Plasmas", opening paragraph,
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html.
-/

public section

namespace WantedExt.Physics

open scoped BigOperators ContDiff

noncomputable def plasmaTimeDerivative
    (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun s => f (s, x)) t

noncomputable def plasmaDivergence
    (v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun y => v (t, y)) x (EuclideanSpace.single i 1)) i

noncomputable def plasmaNumberBalance
    (n : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  plasmaTimeDerivative n t x + plasmaDivergence (fun p => n p • v p) t x

-- Unfolding equations for the three definitions above, for modules that import this one.
theorem plasmaTimeDerivative_eq
    (f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plasmaTimeDerivative f t x = deriv (fun s => f (s, x)) t := by
  simp only [plasmaTimeDerivative]

-- See `plasmaTimeDerivative_eq`.
theorem plasmaDivergence_eq
    (v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plasmaDivergence v t x =
      ∑ i : Fin 3, (fderiv ℝ (fun y => v (t, y)) x (EuclideanSpace.single i 1)) i := by
  simp only [plasmaDivergence]

-- See `plasmaTimeDerivative_eq`.
theorem plasmaNumberBalance_eq
    (n : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plasmaNumberBalance n v t x =
      plasmaTimeDerivative n t x + plasmaDivergence (fun p => n p • v p) t x := by
  simp only [plasmaNumberBalance]

private theorem divergence_smul
    (c : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plasmaDivergence (fun p => c • v p) t x = c * plasmaDivergence v t x := by
  simp only [plasmaDivergence]
  simp_rw [show (fun y => c • v (t, y)) = c • (fun y => v (t, y)) from rfl,
    fderiv_const_smul_field]
  simp [Finset.mul_sum]

private theorem divergence_add
    (v w : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hv : DifferentiableAt ℝ (fun y => v (t, y)) x)
    (hw : DifferentiableAt ℝ (fun y => w (t, y)) x) :
    plasmaDivergence (fun p => v p + w p) t x =
      plasmaDivergence v t x + plasmaDivergence w t x := by
  simp [plasmaDivergence, fderiv_fun_add hv hw, Finset.sum_add_distrib]

private theorem number_balance_polynomial
    (n₀ : ℝ) (n₁ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hn₁ : Differentiable ℝ n₁) (hu₁ : Differentiable ℝ u₁)
    (η t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plasmaNumberBalance (fun p => n₀ + η * n₁ p) (fun p => η • u₁ p) t x =
      η * (plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x) +
        η ^ 2 * plasmaDivergence (fun p => n₁ p • u₁ p) t x := by
  have hn : DifferentiableAt ℝ (fun y => n₁ (t, y)) x :=
    (hn₁ (t, x)).comp x (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hu : DifferentiableAt ℝ (fun y => u₁ (t, y)) x :=
    (hu₁ (t, x)).comp x (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hflux : (fun p => (n₀ + η * n₁ p) • (η • u₁ p)) =
      fun p => (η * n₀) • u₁ p + (η ^ 2) • (n₁ p • u₁ p) := by
    funext p
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [plasmaNumberBalance, hflux,
    divergence_add _ _ t x (hu.fun_const_smul _) ((hn.fun_smul hu).fun_const_smul (η ^ 2)),
    divergence_smul, divergence_smul]
  simp only [plasmaTimeDerivative, deriv_const_add, deriv_const_mul_field]
  ring

/-- In SI units, let time be measured in seconds and position in metres in real Euclidean
three-space. Electrons have charge `-e`, with `e > 0` in coulombs, and a resting equilibrium
has constant number density `n₀ > 0` in inverse cubic metres. The fixed uniform background
has charge density `e * n₀` and zero current. Let the infinitely differentiable perturbations
`n₁` and `u₁` have units of number density and velocity (metres per second), respectively.
Write `p = (t, x)` for a time and position. For dimensionless real amplitude `η`, put
`n η p = n₀ + η * n₁ p` and `v η p = η • u₁ p`. These are polynomial extensions: the physical bulk
velocity `u η p hn = v η p` requires `hn : 0 < n η p`, so no bulk velocity is assigned at zero or
negative density.

The particle flux is `Γ η p = n η p • v η p`. With net charge density
`ρ η p = e * n₀ - e * n η p` and current density `J η p = (-e) • Γ η p`, in coulombs per
cubic metre and amperes per square metre, equilibrium is neutral and has zero current.
Pointwise, `ρ η p = -e * η * n₁ p` and
`J η p = (-e * n₀ * η) • u₁ p + (-e * η ^ 2 * n₁ p) • u₁ p`.
The first-order coefficients are the amplitude derivatives at zero:
`ρ₁ p = -e * n₁ p` and `J₁ p = (-e * n₀) • u₁ p`.
The density-velocity perturbation product contributes only at second order; no vanishing
condition is imposed on `n₁` by equilibrium neutrality.

`plasmaTimeDerivative` differentiates time at fixed position, and `plasmaDivergence` is the sum of
the three spatial diagonal derivatives at fixed time. For each `t` and `x`,
`plasmaNumberBalance (n η) (v η) t x` is the time derivative of the number density plus the spatial
divergence of the particle flux `n η • v η`, evaluated at `(t, x)`. If this residual has amplitude
derivative zero at `η = 0` at every point, then
`plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x = 0` and
`plasmaTimeDerivative ρ₁ t x + plasmaDivergence J₁ t x = 0`.

Sources: MIT OpenCourseWare, *22.611J Introduction to Plasma Physics I*, Fall 2003,
Chapter 4, "Fluid Description of Plasma", §4.6, p. 75 (PDF page 12), Eqs. (4.77)–(4.78)
before the quasi-neutrality step (4.79), and Eq. (4.73),
https://ocw.mit.edu/courses/22-611j-introduction-to-plasma-physics-i-fall-2003/05a1bba54c1ba9ff2208355d70120ce0_chap4.pdf#page=12;
Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function", Eqs. (4.5)–(4.8),
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html;
"Moments of Kinetic Equation", Eq. (4.36),
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html;
"Plane Waves in Homogeneous Plasmas", opening paragraph,
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html.
The cited equations give the species source and continuity laws; the plane-wave passage describes
linearization about a homogeneous resting equilibrium. The fixed-background identities here are
obtained by substitution and taking the first-order coefficient.
The source conventions agree with `MathlibExt.Physics.velocity_moments`. -/
public theorem first_order_charge_current
    (e n₀ : ℝ) (he : 0 < e) (hn₀ : 0 < n₀)
    (n₁ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hn₁ : ContDiff ℝ ∞ n₁) (hu₁ : ContDiff ℝ ∞ u₁) :
    let n := fun (η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) => n₀ + η * n₁ p
    let v := fun (η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) => η • u₁ p
    let u := fun (η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) (_ : 0 < n η p) => v η p
    let Γ := fun η p => n η p • v η p
    let ρ := fun η p => e * n₀ - e * n η p
    let J := fun η p => (-e) • Γ η p
    let ρ₁ := fun p => deriv (fun η => ρ η p) 0
    let J₁ := fun p => deriv (fun η => J η p) 0
    (∀ p, n 0 p = n₀ ∧ u 0 p (by simpa [n] using hn₀) = 0 ∧
      ρ 0 p = 0 ∧ J 0 p = 0) ∧
    (∀ η p, ρ η p = -e * η * n₁ p ∧
      J η p = (-e * n₀ * η) • u₁ p + (-e * η ^ 2 * n₁ p) • u₁ p) ∧
    (∀ p, HasDerivAt (fun η => ρ η p) (-e * n₁ p) 0 ∧
      HasDerivAt (fun η => J η p) ((-e * n₀) • u₁ p) 0 ∧
      ρ₁ p = -e * n₁ p ∧ J₁ p = (-e * n₀) • u₁ p) ∧
    ((∀ t x, HasDerivAt (fun η => plasmaNumberBalance (n η) (v η) t x) 0 0) →
      ∀ t x, plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x = 0 ∧
        plasmaTimeDerivative ρ₁ t x + plasmaDivergence J₁ t x = 0)
    := by
  dsimp only
  have hcoeff (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun η => e * n₀ - e * (n₀ + η * n₁ p)) (-e * n₁ p) 0 ∧
      HasDerivAt (fun η => (-e) • ((n₀ + η * n₁ p) • (η • u₁ p)))
        ((-e * n₀) • u₁ p) 0 := by
    constructor
    · have hpoly : (fun η => e * n₀ - e * (n₀ + η * n₁ p)) =
          fun η => η * (-e * n₁ p) := by
        funext η
        apply mul_left_cancel₀ (ne_of_gt he)
        ring
      rw [hpoly]
      simpa only [one_mul, id_eq] using (hasDerivAt_id (0 : ℝ)).mul_const (-e * n₁ p)
    · simpa [smul_smul] using
        ((((hasDerivAt_id (0 : ℝ)).mul_const (n₁ p)).const_add n₀).fun_smul
          ((hasDerivAt_id (0 : ℝ)).smul_const (u₁ p))).fun_const_smul (-e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    simp
  · intro η p
    constructor
    · ring
    · simp only [smul_smul, ← add_smul]
      congr 1
      ring
  · intro p
    exact ⟨(hcoeff p).1, (hcoeff p).2, (hcoeff p).1.deriv, (hcoeff p).2.deriv⟩
  · intro hbalance t x
    have hres : HasDerivAt
        (fun η => plasmaNumberBalance (fun p => n₀ + η * n₁ p)
          (fun p => η • u₁ p) t x)
        (plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x) 0 := by
      simp_rw [number_balance_polynomial n₀ n₁ u₁
        (hn₁.differentiable (by simp)) (hu₁.differentiable (by simp))]
      simpa only [one_mul, mul_zero, zero_mul, add_zero, pow_two, id_eq, Pi.mul_apply] using
        ((hasDerivAt_id (0 : ℝ)).mul_const
        (plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x)).fun_add
        (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const
          (plasmaDivergence (fun p => n₁ p • u₁ p) t x))
    have hlinear := hres.unique (hbalance t x)
    refine ⟨hlinear, ?_⟩
    have hρ : (fun p => deriv (fun η => e * n₀ - e * (n₀ + η * n₁ p)) 0) =
        fun p => -e * n₁ p := funext fun p => (hcoeff p).1.deriv
    have hJ : (fun p => deriv
        (fun η => (-e) • ((n₀ + η * n₁ p) • (η • u₁ p))) 0) =
        fun p => (-e * n₀) • u₁ p := funext fun p => (hcoeff p).2.deriv
    rw [hρ, hJ, divergence_smul]
    simp only [plasmaTimeDerivative, deriv_const_mul_field]
    change -e * plasmaTimeDerivative n₁ t x +
      (-e * n₀) * plasmaDivergence u₁ t x = 0
    calc
      _ = -e * (plasmaTimeDerivative n₁ t x + n₀ * plasmaDivergence u₁ t x) := by ring
      _ = 0 := by rw [hlinear, mul_zero]

end WantedExt.Physics
