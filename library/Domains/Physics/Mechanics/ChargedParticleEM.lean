/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Physlib.Electromagnetism.Kinematics.ElectricField
public import Physlib.Electromagnetism.Kinematics.GaugeTransformation
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lagrangian and Hamiltonian of a charged particle in an electromagnetic field

Formalizes the nonrelativistic classical mechanics of a charged particle of mass `m > 0` and
charge `e` in electromagnetic potentials `(φ, A)` on `ℝ³ × ℝ`, with fields
`E = -∇φ - ∂ₜA` and `B = ∇ × A`:

1. Equivalence of the Euler–Lagrange equations of
   `L(x, v, t) = (1 / 2) m |v|² + e v · A(x, t) - e φ(x, t)` and the Lorentz force law
   `m x'' = e (E + x' × B)`.
2. Canonical momentum `p = ∂L/∂v = m v + e A(x, t)`, bijectivity of `v ↦ p`, Legendre transform
   `H(x, p, t) = |p - e A(x, t)|² / (2 m) + e φ(x, t)`, and equivalence of Hamilton's equations
   with the Lorentz force law.
3. Electromagnetic gauge transformations `A' = A + ∇χ`, `φ' = φ - ∂ₜχ` for `χ ∈ C³`: invariance
   of `E` and `B`, total time-derivative shift `L' = L + e d/dt χ(x(t), t)`, invariance of the
   equations of motion, and momentum shift `p' = p + e ∇χ`.
4. Motion in a uniform magnetic field `B = B₀ ẑ` (`φ = 0`, time-independent `A`, `e ≠ 0`,
   `B₀ ≠ 0`): uniform motion along `ẑ` and circular motion in the `xy`-plane at angular frequency
   `|e B₀| / m` (collapsing to a fixed point when the transverse velocity vanishes), together with
   verification of the symmetric gauge potential `A(x) = (B₀ / 2) (-y, x, 0)`.

## Connection to Physlib

The differential operators and electromagnetic fields are built directly on Physlib's
`Space.deriv`, `Time.deriv`, `Space.grad`, `Space.curl`, and
`Electromagnetism.ElectromagneticPotential.{ofPotentials, electricField, magneticField}`:
`toPhyslibPotential c φ A` embeds nonrelativistic potentials `(φ, A)` on `(Fin 3 → ℝ) × ℝ` into a
Physlib relativistic four-potential `ElectromagneticPotential 3` at speed of light `c`. Because
Physlib's `ElectromagneticPotential` carries a relativistic `SpeedOfLight` parameter while
nonrelativistic particle trajectories and joint `ContDiff ℝ 2` smoothness hypotheses are stated
naturally on `(Fin 3 → ℝ) × ℝ`, the mechanics theorems take `(φ, A)` directly, while the bridge
theorems `toPhyslibPotential_electricField`, `toPhyslibPotential_magneticField`, and
`toPhyslibPotential_gaugeTransform` establish exact agreement (for every `c : SpeedOfLight`) with
Physlib's `electricField`, `magneticField`, and `ElectromagneticPotential.gaugeTransform`.

## References

* D. Tong, *Classical Dynamics*, University of Cambridge Part II Mathematical Tripos lecture notes
  (Michaelmas Term 2004 and 2005), https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf,
  §2.5.7 Eqs. (2.104)–(2.112) and §4.1.3 Eqs. (4.22)–(4.33) (not read; unverified).
* L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing
  Physics*, Basic Books, New York (2013), Lecture 11 (not read; unverified).
-/

@[expose] public section

open Matrix Real

namespace Domains.Physics.Mechanics.ChargedParticleEM

/-- View a scalar field `f : (Fin 3 → ℝ) × ℝ → ℝ` as a Physlib time-sliced scalar field
`Time → Space 3 → ℝ`. -/
def toPhyslibScalar (f : (Fin 3 → ℝ) × ℝ → ℝ) : Time → Space 3 → ℝ :=
  fun t x ↦ f (x.val, t.val)

/-- View a vector field `A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ` as a Physlib time-sliced vector field
`Time → Space 3 → EuclideanSpace ℝ (Fin 3)`. -/
def toPhyslibVector (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) :
    Time → Space 3 → EuclideanSpace ℝ (Fin 3) :=
  fun t x ↦ WithLp.toLp 2 (A (x.val, t.val))

/-- Pack nonrelativistic potentials `(φ, A)` into a Physlib `ElectromagneticPotential 3` at speed
of light `c` via `Electromagnetism.ElectromagneticPotential.ofPotentials`. -/
noncomputable def toPhyslibPotential (c : SpeedOfLight := 1)
    (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) :
    Electromagnetism.ElectromagneticPotential 3 :=
  Electromagnetism.ElectromagneticPotential.ofPotentials c
    (toPhyslibScalar φ) (toPhyslibVector A)

/-- Spatial coordinate partial derivative `∂f/∂xᵢ` of a scalar field `f` on `ℝ³ × ℝ`, defined via
Physlib's `Space.deriv`. -/
noncomputable def spacePartial (f : (Fin 3 → ℝ) × ℝ → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) :
    ℝ :=
  Space.deriv i (toPhyslibScalar f ⟨t⟩) ⟨x⟩

/-- Time partial derivative `∂f/∂t` of a scalar field `f` on `ℝ³ × ℝ`, defined via Physlib's
`Time.deriv`. -/
noncomputable def timePartial (f : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  Time.deriv (fun s : Time ↦ toPhyslibScalar f s ⟨x⟩) ⟨t⟩

/-- Spatial gradient `∇f` of a scalar field `f` on `ℝ³ × ℝ`, defined via Physlib's `Space.grad`. -/
noncomputable def spaceGrad (f : (Fin 3 → ℝ) × ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (Space.grad (toPhyslibScalar f ⟨t⟩) ⟨x⟩) i

/-- Spatial curl `∇ × A` of a vector field `A` on `ℝ³ × ℝ`, defined via Physlib's `Space.curl`. -/
noncomputable def spaceCurl (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  fun i ↦ (Space.curl (toPhyslibVector A ⟨t⟩) ⟨x⟩) i

/-- Electric field `E = -∇φ - ∂ₜA` generated by electromagnetic potentials `(φ, A)`, defined via
Physlib's `Electromagnetism.ElectromagneticPotential.electricField`. -/
noncomputable def electricField (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ ((toPhyslibPotential 1 φ A).electricField 1 ⟨t⟩ ⟨x⟩) i

/-- Magnetic field `B = ∇ × A` generated by the vector potential `A`, defined via Physlib's
`Electromagnetism.ElectromagneticPotential.magneticField`. -/
noncomputable def magneticField (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  fun i ↦ ((toPhyslibPotential 1 (fun _ ↦ 0) A).magneticField 1 ⟨t⟩ ⟨x⟩) i

/-- Velocity-dependent Lagrangian `L(x, v, t) = (1 / 2) m |v|² + e v · A(x, t) - e φ(x, t)` of a
particle of mass `m` and charge `e` in electromagnetic potentials `(φ, A)`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §2.5.7, Eq. (2.104)
(not read; unverified). -/
noncomputable def lagrangian (m e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x v : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * (v ⬝ᵥ v) + e * (v ⬝ᵥ A (x, t)) - e * φ (x, t)

/-- Canonical momentum `p(x, v, t) = m v + e A(x, t)`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3, Eq. (4.22)
(not read; unverified). -/
noncomputable def canonicalMomentum (m e : ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x v : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  m • v + e • A (x, t)

/-- Hamiltonian `H(x, p, t) = |p - e A(x, t)|² / (2 m) + e φ(x, t)` obtained by Legendre
transforming `lagrangian`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3, Eq. (4.24)
(not read; unverified). -/
noncomputable def hamiltonian (m e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x p : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ((p - e • A (x, t)) ⬝ᵥ (p - e • A (x, t))) / (2 * m) + e * φ (x, t)

/-- Position gradient `∂L/∂x` of a Lagrangian `L(x, v, t)`. -/
noncomputable def lagrangianPosGrad (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
    (x v : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ (fun q ↦ L q v t) x (Pi.single i 1)

/-- Velocity gradient `∂L/∂v` of a Lagrangian `L(x, v, t)`. -/
noncomputable def lagrangianVelGrad (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
    (x v : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ (fun w ↦ L x w t) v (Pi.single i 1)

/-- Euler–Lagrange equations `d/dt (∂L/∂v) = ∂L/∂x` along a path `x : ℝ → ℝ³`. -/
def SatisfiesEulerLagrange (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t i, deriv (fun s ↦ lagrangianVelGrad L (x s) (deriv x s) s i) t =
    lagrangianPosGrad L (x t) (deriv x t) t i

/-- Lorentz force law `m x'' = e (E(x, t) + x' × B(x, t))` along a path `x : ℝ → ℝ³`. -/
def SatisfiesLorentzForce (m e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, m • deriv (deriv x) t =
    e • (electricField φ A (x t) t + deriv x t ⨯₃ magneticField A (x t) t)

/-- Hamilton's equations `x' = ∂H/∂p` and `p' = -∂H/∂x` for a phase-space curve `(x, p)`. -/
def SatisfiesHamiltonEqs (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
    (x p : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t i,
    deriv x t i = fderiv ℝ (fun q ↦ H (x t) q t) (p t) (Pi.single i 1) ∧
    deriv p t i = -fderiv ℝ (fun q ↦ H q (p t) t) (x t) (Pi.single i 1)

/-- Symmetric gauge vector potential `A(x, t) = (B₀ / 2) (-y, x, 0)` for a uniform magnetic field
`B₀ ẑ`. -/
noncomputable def symmetricGaugePotential (B₀ : ℝ) (p : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  (B₀ / 2) • ![-p.1 1, p.1 0, 0]


/-! ### Physlib bridge lemmas -/

/-- The electric field of `toPhyslibPotential c φ A` is independent of the speed of light `c` and
agrees identically with `electricField φ A`. -/
theorem toPhyslibPotential_electricField (c : SpeedOfLight) (φ : (Fin 3 → ℝ) × ℝ → ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    ((toPhyslibPotential c φ A).electricField c ⟨t⟩ ⟨x⟩) i = electricField φ A x t i := by
  simp only [electricField, toPhyslibPotential,
    Electromagnetism.ElectromagneticPotential.electricField_eq,
    Electromagnetism.ElectromagneticPotential.ofPotentials_scalarPotential,
    Electromagnetism.ElectromagneticPotential.ofPotentials_vectorPotential]

/-- The magnetic field of `toPhyslibPotential c φ A` is independent of `c` and `φ` and agrees
identically with `magneticField A`. -/
theorem toPhyslibPotential_magneticField (c : SpeedOfLight) (φ : (Fin 3 → ℝ) × ℝ → ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    ((toPhyslibPotential c φ A).magneticField c ⟨t⟩ ⟨x⟩) i = magneticField A x t i := by
  simp only [magneticField, toPhyslibPotential,
    Electromagnetism.ElectromagneticPotential.magneticField_eq,
    Electromagnetism.ElectromagneticPotential.ofPotentials_vectorPotential]

/-- `magneticField A` equals `spaceCurl A` identically. -/
theorem magneticField_eq_spaceCurl (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    magneticField A x t = spaceCurl A x t := by
  ext i
  simp only [magneticField, spaceCurl, toPhyslibPotential,
    Electromagnetism.ElectromagneticPotential.magneticField_eq,
    Electromagnetism.ElectromagneticPotential.ofPotentials_vectorPotential]

/-- Embedding the nonrelativistic gauge transformation `φ' = φ - ∂ₜχ`, `A' = A + ∇χ` into Physlib
via `toPhyslibPotential c` coincides with Physlib's relativistic
`Electromagnetism.ElectromagneticPotential.gaugeTransform` applied to `-χ` for every
`c : SpeedOfLight`. -/
theorem toPhyslibPotential_gaugeTransform (c : SpeedOfLight)
    (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    {χ : (Fin 3 → ℝ) × ℝ → ℝ} (hχ : Differentiable ℝ χ) :
    Electromagnetism.ElectromagneticPotential.gaugeTransform
        ((SpaceTime.timeSlice c).symm (fun t x ↦ -toPhyslibScalar χ t x))
        (toPhyslibPotential c φ A) =
      toPhyslibPotential c (fun p ↦ φ p - timePartial χ p.1 p.2)
        (fun p ↦ A p + spaceGrad χ p.1 p.2) := by
  set ψ : SpaceTime 3 → ℝ := (SpaceTime.timeSlice c).symm (fun t x ↦ -toPhyslibScalar χ t x)
  have hχ_ts : Differentiable ℝ (fun tx : Time × Space 3 ↦ -toPhyslibScalar χ tx.1 tx.2) := by
    have hmap : Differentiable ℝ (fun tx : Time × Space 3 ↦ (tx.2.val, tx.1.val)) :=
      ((Space.equivPi 3).differentiable.comp differentiable_snd).prodMk
        (Time.toRealCLE.differentiable.comp differentiable_fst)
    exact (hχ.comp hmap).neg
  have hψ : Differentiable ℝ ψ :=
    hχ_ts.comp (SpaceTime.toTimeAndSpace c).differentiable
  ext x μ
  rw [Electromagnetism.ElectromagneticPotential.gaugeTransform_apply]
  change (toPhyslibPotential c φ A) x μ +
    Electromagnetism.ElectromagneticPotential.ofGradient ψ x μ = _
  rw [Electromagnetism.ElectromagneticPotential.ofGradient_apply]
  rcases μ with j | i
  · fin_cases j
    change (toPhyslibPotential c φ A) x (Sum.inl 0) +
      minkowskiMatrix (Sum.inl 0) (Sum.inl 0) * SpaceTime.deriv (Sum.inl 0) ψ x =
      (toPhyslibPotential c (fun p ↦ φ p - timePartial χ p.1 p.2)
        (fun p ↦ A p + spaceGrad χ p.1 p.2)) x (Sum.inl 0)
    rw [minkowskiMatrix.inl_0_inl_0, one_mul, SpaceTime.deriv_sum_inl c ψ hψ x]
    have hfun : (fun t : Time ↦
        ψ ((SpaceTime.toTimeAndSpace c).symm (t, (SpaceTime.toTimeAndSpace c x).2))) =
        fun t : Time ↦ -toPhyslibScalar χ t (SpaceTime.toTimeAndSpace c x).2 := by
      funext t
      simp [ψ, SpaceTime.timeSlice]
    rw [hfun]
    have htd : Time.deriv (fun t : Time ↦ -toPhyslibScalar χ t (SpaceTime.toTimeAndSpace c x).2)
        (SpaceTime.toTimeAndSpace c x).1 =
        -timePartial χ (SpaceTime.toTimeAndSpace c x).2.val
          (SpaceTime.toTimeAndSpace c x).1.val := by
      simp only [timePartial, Time.deriv_eq, fderiv_fun_neg, neg_apply]
    rw [htd]
    change φ ((SpaceTime.toTimeAndSpace c x).2.val, (SpaceTime.toTimeAndSpace c x).1.val) / c +
      (1 / (c : ℝ)) • (-timePartial χ (SpaceTime.toTimeAndSpace c x).2.val
        (SpaceTime.toTimeAndSpace c x).1.val) =
      (φ ((SpaceTime.toTimeAndSpace c x).2.val, (SpaceTime.toTimeAndSpace c x).1.val) -
        timePartial χ (SpaceTime.toTimeAndSpace c x).2.val
          (SpaceTime.toTimeAndSpace c x).1.val) / c
    simp only [smul_eq_mul]
    have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
    field_simp [hc]
    ring
  · rw [minkowskiMatrix.inr_i_inr_i, neg_one_mul, SpaceTime.deriv_sum_inr c ψ hψ x i]
    have hfun : (fun y : Space 3 ↦
        ψ ((SpaceTime.toTimeAndSpace c).symm ((SpaceTime.toTimeAndSpace c x).1, y))) =
        fun y : Space 3 ↦ -toPhyslibScalar χ (SpaceTime.toTimeAndSpace c x).1 y := by
      funext y
      simp [ψ, SpaceTime.timeSlice]
    rw [hfun]
    have hsd : Space.deriv i
        (fun y : Space 3 ↦ -toPhyslibScalar χ (SpaceTime.toTimeAndSpace c x).1 y)
        (SpaceTime.toTimeAndSpace c x).2 =
        -spaceGrad χ (SpaceTime.toTimeAndSpace c x).2.val
          (SpaceTime.toTimeAndSpace c x).1.val i := by
      simp only [spaceGrad, Space.grad_apply, Space.deriv_eq, fderiv_fun_neg, neg_apply]
    rw [hsd, neg_neg]
    rfl

/-! ### Auxiliary calculus lemmas -/

private lemma spacePartial_eq_fderiv {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (i : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) :
    spacePartial f i x t = fderiv ℝ f (x, t) (Pi.single i 1, 0) := by
  unfold spacePartial toPhyslibScalar
  rw [Space.deriv_eq]
  have h1 : HasFDerivAt (fun q : Space 3 ↦ (q.val, t))
      (ContinuousLinearMap.prod (Space.equivPi 3).toContinuousLinearMap 0) (⟨x⟩ : Space 3) := by
    have hpi : HasFDerivAt (fun q : Space 3 ↦ q.val)
        (Space.equivPi 3).toContinuousLinearMap (⟨x⟩ : Space 3) :=
      (Space.equivPi 3).hasFDerivAt
    exact hpi.prodMk (hasFDerivAt_const t (⟨x⟩ : Space 3))
  have h2 : HasFDerivAt (fun q : Space 3 ↦ f (q.val, t))
      ((fderiv ℝ f (x, t)).comp
        (ContinuousLinearMap.prod (Space.equivPi 3).toContinuousLinearMap 0))
      (⟨x⟩ : Space 3) := by
    simpa [Function.comp_def] using (hf (x, t)).hasFDerivAt.comp (⟨x⟩ : Space 3) h1
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearEquiv.coe_coe]
  congr 1
  apply Prod.ext
  · ext j
    simp [Space.equivPi, Space.basis_apply, Pi.single_apply, eq_comm]
  · rfl

private lemma timePartial_eq_fderiv {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (x : Fin 3 → ℝ) (t : ℝ) :
    timePartial f x t = fderiv ℝ f (x, t) (0, 1) := by
  unfold timePartial toPhyslibScalar
  rw [Time.deriv_eq]
  have h1 : HasFDerivAt (fun s : Time ↦ (x, s.val))
      (ContinuousLinearMap.prod 0 Time.toRealCLE.toContinuousLinearMap) (⟨t⟩ : Time) :=
    (hasFDerivAt_const x (⟨t⟩ : Time)).prodMk Time.toRealCLE.hasFDerivAt
  have h2 : HasFDerivAt (fun s : Time ↦ f (x, s.val))
      ((fderiv ℝ f (x, t)).comp
        (ContinuousLinearMap.prod 0 Time.toRealCLE.toContinuousLinearMap))
      (⟨t⟩ : Time) := by
    simpa [Function.comp_def] using (hf (x, t)).hasFDerivAt.comp (⟨t⟩ : Time) h1
  rw [h2.fderiv]
  simp [Time.toRealCLE]

private lemma electricField_apply_eq {φ : (Fin 3 → ℝ) × ℝ → ℝ}
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hA : Differentiable ℝ A)
    (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    electricField φ A x t i = -spacePartial φ i x t - timePartial (fun p ↦ A p i) x t := by
  simp only [electricField, toPhyslibPotential,
    Electromagnetism.ElectromagneticPotential.electricField_eq,
    Electromagnetism.ElectromagneticPotential.ofPotentials_scalarPotential,
    Electromagnetism.ElectromagneticPotential.ofPotentials_vectorPotential,
    PiLp.sub_apply, PiLp.neg_apply, Space.grad_apply]
  change -spacePartial φ i x t - (Time.deriv (fun s : Time ↦ toPhyslibVector A s ⟨x⟩) ⟨t⟩) i = _
  congr 1
  rw [Time.deriv_eq, timePartial, Time.deriv_eq]
  have hmap : DifferentiableAt ℝ (fun s : Time ↦ A (x, s.val)) (⟨t⟩ : Time) := by
    have hpair : DifferentiableAt ℝ (fun s : Time ↦ (x, s.val)) (⟨t⟩ : Time) :=
      (differentiableAt_const x).prodMk Time.toRealCLE.differentiableAt
    exact (hA (x, t)).comp (⟨t⟩ : Time) hpair
  have hL : HasFDerivAt (fun s : Time ↦ toPhyslibVector A s ⟨x⟩)
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun s : Time ↦ A (x, s.val)) (⟨t⟩ : Time))) (⟨t⟩ : Time) := by
    have hcont : HasFDerivAt (WithLp.toLp (p := 2) : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap (A (x, t)) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    simpa [toPhyslibVector, Function.comp_def] using hcont.comp (⟨t⟩ : Time) hmap.hasFDerivAt
  have hproj : HasFDerivAt (fun s : Time ↦ toPhyslibScalar (fun p ↦ A p i) s ⟨x⟩)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
        (fderiv ℝ (fun s : Time ↦ A (x, s.val)) (⟨t⟩ : Time))) (⟨t⟩ : Time) := by
    simpa [toPhyslibScalar, Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp
        (⟨t⟩ : Time) hmap.hasFDerivAt
  rw [hL.fderiv, hproj.fderiv]
  rfl

private lemma vec_eq_sum_single (v : Fin 3 → ℝ) :
    v = ∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma differentiable_deriv_of_contDiff2 {x : ℝ → Fin 3 → ℝ} (hx : ContDiff ℝ 2 x) :
    Differentiable ℝ (deriv x) := by
  have hf : Differentiable ℝ (fderiv ℝ x) :=
    (hx.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have heq : deriv x = fun t ↦ (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℝ)) (fderiv ℝ x t) :=
    funext fun t ↦ ((hx.differentiable (by decide) t).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℝ)).differentiable.fun_comp hf

private lemma differentiable_coord {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hA : Differentiable ℝ A)
    (i : Fin 3) : Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiable.fun_comp hA

private lemma differentiableAt_spaceSlice {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (x : Fin 3 → ℝ) (t : ℝ) : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ f (q, t)) x := by
  change DifferentiableAt ℝ (f ∘ fun q : Fin 3 → ℝ ↦ (q, t)) x
  exact (hf (x, t)).comp x ((differentiableAt_id).prodMk (differentiableAt_const t))

private lemma comp_prod_hasDerivAt {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    {x : ℝ → Fin 3 → ℝ} (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun s ↦ f (x s, s))
      ((∑ j : Fin 3, deriv x t j * spacePartial f j (x t) t) + timePartial f (x t) t) t := by
  have hpair : HasDerivAt (fun s ↦ (x s, s)) (deriv x t, (1 : ℝ)) t :=
    (hx t).hasDerivAt.prodMk (hasDerivAt_id' t)
  have hcomp : HasDerivAt (fun s ↦ f (x s, s)) (fderiv ℝ f (x t, t) (deriv x t, (1 : ℝ))) t := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x s, s)) t (hf (x t, t)).hasFDerivAt hpair
  convert hcomp using 1
  have hdecomp : (deriv x t, (1 : ℝ)) =
      (∑ j : Fin 3, deriv x t j • ((Pi.single j (1 : ℝ) : Fin 3 → ℝ), (0 : ℝ))) + (0, 1) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_zero]
      exact vec_eq_sum_single (deriv x t)
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
  rw [hdecomp, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [timePartial_eq_fderiv hf (x t) t]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spacePartial_eq_fderiv hf j (x t) t]

private lemma fderiv_spaceSlice {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : Differentiable ℝ f)
    (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun q ↦ f (q, t)) x (Pi.single i 1) = spacePartial f i x t := by
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q, t))
      (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q, t))
      ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ)) x := by
    simpa [Function.comp_def] using (hf (x, t)).hasFDerivAt.comp x h1
  rw [h2.fderiv, spacePartial_eq_fderiv hf i x t]
  rfl

private lemma hasDerivAt_coord {x : ℝ → Fin 3 → ℝ} (hx : Differentiable ℝ x) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ x s i) (deriv x t i) t := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hx t).hasDerivAt

private lemma deriv_coord_eq {x : ℝ → Fin 3 → ℝ} (hx : Differentiable ℝ x) (t : ℝ) (i : Fin 3) :
    deriv (fun s ↦ x s i) t = deriv x t i :=
  (hasDerivAt_coord hx t i).deriv

private lemma fderiv_dot_self (v : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ w) v (Pi.single i 1) = 2 * v i := by
  have h : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ j : Fin 3, w j * w j)
      (∑ j : Fin 3,
        (v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j +
         v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) v := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hj : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    simpa [smul_eq_mul, add_comm] using hj.fun_mul hj
  have hdot : (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ w) = fun w ↦ ∑ j : Fin 3, w j * w j := rfl
  rw [hdot, h.fderiv]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private lemma fderiv_dot_const (c v : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ c) v (Pi.single i 1) = c i := by
  have h : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ j : Fin 3, w j * c j)
      (∑ j : Fin 3, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) v := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hj : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    simpa [mul_comm] using hj.mul_const (c j)
  have hdot : (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ c) = fun w ↦ ∑ j : Fin 3, w j * c j := rfl
  rw [hdot, h.fderiv]
  simp [Pi.single_apply]

private lemma spaceCurl_apply_zero (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    spaceCurl A x t 0 =
      spacePartial (fun p ↦ A p 2) 1 x t - spacePartial (fun p ↦ A p 1) 2 x t := rfl

private lemma spaceCurl_apply_one (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    spaceCurl A x t 1 =
      spacePartial (fun p ↦ A p 0) 2 x t - spacePartial (fun p ↦ A p 2) 0 x t := rfl

private lemma spaceCurl_apply_two (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    spaceCurl A x t 2 =
      spacePartial (fun p ↦ A p 1) 0 x t - spacePartial (fun p ↦ A p 0) 1 x t := rfl

private lemma cross_curl_identity (v : Fin 3 → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    (∑ j : Fin 3, v j * (spacePartial (fun p ↦ A p j) i x t -
        spacePartial (fun p ↦ A p i) j x t)) =
      (v ⨯₃ spaceCurl A x t) i := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, spaceCurl_apply_zero, spaceCurl_apply_one, spaceCurl_apply_two,
      cross_apply] <;> ring

private lemma fderiv_eval_clm {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) (t : ℝ) (u : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fun p ↦ fderiv ℝ f p u) (x, t) =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) (x, t)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (x, t) :=
    (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h : HasFDerivAt (fun p ↦ fderiv ℝ f p u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) (x, t))) (x, t) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (x, t) hd.hasFDerivAt
  exact h.fderiv

private lemma symm_spacePartial {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) (t : ℝ) (i j : Fin 3) :
    spacePartial (fun p ↦ spacePartial f j p.1 p.2) i x t =
      spacePartial (fun p ↦ spacePartial f i p.1 p.2) j x t := by
  have hfd : Differentiable ℝ f := hf.differentiable (by decide)
  have hfun : ∀ k : Fin 3, (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial f k p.1 p.2) =
      fun p ↦ fderiv ℝ f p (Pi.single k 1, (0 : ℝ)) := fun k ↦
    funext fun p ↦ spacePartial_eq_fderiv hfd k p.1 p.2
  have hdiff : ∀ k : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial f k p.1 p.2) :=
    fun k ↦ by
      rw [hfun k]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ), (0 : ℝ))).differentiable.comp
        ((hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hsymm := (hf.contDiffAt (x := (x, t))).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [spacePartial_eq_fderiv (hdiff j) i x t, spacePartial_eq_fderiv (hdiff i) j x t,
    hfun j, hfun i, fderiv_eval_clm hf x t (Pi.single j 1, (0 : ℝ)),
    fderiv_eval_clm hf x t (Pi.single i 1, (0 : ℝ))]
  exact hsymm.eq (Pi.single i 1, (0 : ℝ)) (Pi.single j 1, (0 : ℝ))

private lemma symm_spaceTimePartial {f : (Fin 3 → ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    spacePartial (fun p ↦ timePartial f p.1 p.2) i x t =
      timePartial (fun p ↦ spacePartial f i p.1 p.2) x t := by
  have hfd : Differentiable ℝ f := hf.differentiable (by decide)
  have hfun_s : (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial f i p.1 p.2) =
      fun p ↦ fderiv ℝ f p (Pi.single i 1, (0 : ℝ)) :=
    funext fun p ↦ spacePartial_eq_fderiv hfd i p.1 p.2
  have hfun_t : (fun p : (Fin 3 → ℝ) × ℝ ↦ timePartial f p.1 p.2) =
      fun p ↦ fderiv ℝ f p ((0 : Fin 3 → ℝ), (1 : ℝ)) :=
    funext fun p ↦ timePartial_eq_fderiv hfd p.1 p.2
  have hdiff_s : Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial f i p.1 p.2) := by
    rw [hfun_s]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : ℝ))).differentiable.comp
      ((hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hdiff_t : Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ timePartial f p.1 p.2) := by
    rw [hfun_t]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 3 → ℝ), (1 : ℝ))).differentiable.comp
      ((hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hsymm := (hf.contDiffAt (x := (x, t))).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [spacePartial_eq_fderiv hdiff_t i x t, timePartial_eq_fderiv hdiff_s x t,
    hfun_t, hfun_s, fderiv_eval_clm hf x t ((0 : Fin 3 → ℝ), (1 : ℝ)),
    fderiv_eval_clm hf x t (Pi.single i 1, (0 : ℝ))]
  exact hsymm.eq (Pi.single i 1, (0 : ℝ)) ((0 : Fin 3 → ℝ), (1 : ℝ))

/-! ### Part 1: Euler–Lagrange equations and the Lorentz force law -/

/-- The velocity gradient `∂L/∂v` of the electromagnetic Lagrangian equals the canonical momentum
`m v + e A(x, t)`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3, Eq. (4.22)
(not read; unverified). -/
theorem lagrangianVelGrad_eq_canonicalMomentum (m e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    lagrangianVelGrad (lagrangian m e φ A) x v t = canonicalMomentum m e A x v t := by
  ext i
  unfold lagrangianVelGrad lagrangian canonicalMomentum
  have hd1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ w) v := by
    change DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ ∑ j, w j * w j) v
    fun_prop
  have hd2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ A (x, t)) v := by
    change DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ ∑ j, w j * A (x, t) j) v
    fun_prop
  have htot := ((hd1.hasFDerivAt.const_mul ((1 / 2 : ℝ) * m)).fun_add
    (hd2.hasFDerivAt.const_mul e)).fun_sub (hasFDerivAt_const (e * φ (x, t)) v)
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_dot_self, fderiv_dot_const, Pi.add_apply, Pi.smul_apply, sub_zero]
  ring

/-- The position gradient `∂L/∂xᵢ` of the electromagnetic Lagrangian equals
`e ∑ⱼ vⱼ ∂ᵢAⱼ(x, t) - e ∂ᵢφ(x, t)`. -/
theorem lagrangianPosGrad_eq (m e : ℝ) {φ : (Fin 3 → ℝ) × ℝ → ℝ}
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hφ : Differentiable ℝ φ) (hA : Differentiable ℝ A)
    (x v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    lagrangianPosGrad (lagrangian m e φ A) x v t i =
      e * (∑ j : Fin 3, v j * spacePartial (fun p ↦ A p j) i x t) - e * spacePartial φ i x t := by
  unfold lagrangianPosGrad lagrangian
  have hAi : ∀ j : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p j) :=
    differentiable_coord hA
  have hAq : ∀ j : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ A (q, t) j) x := fun j ↦
    differentiableAt_spaceSlice (hAi j) x t
  have hφq : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ φ (q, t)) x :=
    differentiableAt_spaceSlice hφ x t
  have hdot : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ v ⬝ᵥ A (q, t)) x := by
    change DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ ∑ j : Fin 3, v j * A (q, t) j) x
    exact DifferentiableAt.fun_sum fun j _ ↦ (hAq j).const_mul (v j)
  have htot := ((hasFDerivAt_const ((1 / 2 : ℝ) * m * (v ⬝ᵥ v)) x).fun_add
    (hdot.hasFDerivAt.const_mul e)).fun_sub (hφq.hasFDerivAt.const_mul e)
  have hsum : fderiv ℝ (fun q : Fin 3 → ℝ ↦ v ⬝ᵥ A (q, t)) x (Pi.single i 1) =
      ∑ j : Fin 3, v j * spacePartial (fun p ↦ A p j) i x t := by
    have hs : (fun q : Fin 3 → ℝ ↦ v ⬝ᵥ A (q, t)) = fun q ↦ ∑ j : Fin 3, v j * A (q, t) j := rfl
    rw [hs, fderiv_fun_sum fun j _ ↦ (hAq j).const_mul (v j)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hAq j), smul_apply, smul_eq_mul, fderiv_spaceSlice (hAi j) x t i]
  rw [htot.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, zero_add,
    hsum, fderiv_spaceSlice hφ x t i]

/-- **Part 1 (Euler–Lagrange ↔ Lorentz force).** For `C²` potentials `(φ, A)` and a `C²` path
`x : ℝ → ℝ³`, `x` satisfies the Euler–Lagrange equations of the electromagnetic Lagrangian if and
only if it satisfies the Lorentz force law `m x'' = e (E + x' × B)`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §2.5.7,
Eqs. (2.104)–(2.110) (not read; unverified). -/
theorem eulerLagrange_iff_lorentzForce (m e : ℝ) {φ : (Fin 3 → ℝ) × ℝ → ℝ}
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 2 A)
    {x : ℝ → Fin 3 → ℝ} (hx : ContDiff ℝ 2 x) :
    SatisfiesEulerLagrange (lagrangian m e φ A) x ↔ SatisfiesLorentzForce m e φ A x := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hAd : Differentiable ℝ A := hA.differentiable (by decide)
  have hxd : Differentiable ℝ x := hx.differentiable (by decide)
  have hx'd : Differentiable ℝ (deriv x) := differentiable_deriv_of_contDiff2 hx
  have hAi : ∀ i : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p i) :=
    differentiable_coord hAd
  have hvelDeriv : ∀ t i,
      deriv (fun s ↦ m * deriv x s i + e * A (x s, s) i) t =
        m * deriv (deriv x) t i +
          e * ((∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p i) j (x t) t) +
            timePartial (fun p ↦ A p i) (x t) t) := by
    intro t i
    have hd1 : HasDerivAt (fun s ↦ m * deriv x s i) (m * deriv (deriv x) t i) t :=
      (hasDerivAt_coord hx'd t i).const_mul m
    have hd2 : HasDerivAt (fun s ↦ e * A (x s, s) i)
        (e * ((∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p i) j (x t) t) +
          timePartial (fun p ↦ A p i) (x t) t)) t :=
      (comp_prod_hasDerivAt (hAi i) hxd t).const_mul e
    exact (hd1.fun_add hd2).deriv
  constructor
  · intro hEL t
    ext i
    have hELi := hEL t i
    simp_rw [lagrangianVelGrad_eq_canonicalMomentum, canonicalMomentum, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hELi
    rw [hvelDeriv t i, lagrangianPosGrad_eq m e hφd hAd (x t) (deriv x t) t i] at hELi
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [electricField_apply_eq hAd (x t) t i, magneticField_eq_spaceCurl,
      ← cross_curl_identity (deriv x t) A (x t) t i]
    have hsum :
        (∑ j : Fin 3, deriv x t j * (spacePartial (fun p ↦ A p j) i (x t) t -
            spacePartial (fun p ↦ A p i) j (x t) t)) =
          (∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p j) i (x t) t) -
            (∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p i) j (x t) t) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    linarith
  · intro hLF t i
    have hLFi := congrFun (hLF t) i
    simp_rw [lagrangianVelGrad_eq_canonicalMomentum, canonicalMomentum, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hvelDeriv t i, lagrangianPosGrad_eq m e hφd hAd (x t) (deriv x t) t i]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hLFi
    rw [electricField_apply_eq hAd (x t) t i, magneticField_eq_spaceCurl,
      ← cross_curl_identity (deriv x t) A (x t) t i] at hLFi
    have hsum :
        (∑ j : Fin 3, deriv x t j * (spacePartial (fun p ↦ A p j) i (x t) t -
            spacePartial (fun p ↦ A p i) j (x t) t)) =
          (∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p j) i (x t) t) -
            (∑ j : Fin 3, deriv x t j * spacePartial (fun p ↦ A p i) j (x t) t) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [hsum] at hLFi
    linarith

/-! ### Part 2: Canonical momentum, Legendre transform, and Hamilton's equations -/

/-- For `m > 0`, the velocity-to-momentum map `v ↦ m v + e A(x, t)` is a bijection on `ℝ³` with
inverse `p ↦ m⁻¹ • (p - e • A(x, t))`. -/
theorem canonicalMomentum_bijective {m : ℝ} (hm : 0 < m) (e : ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    Function.Bijective (fun v ↦ canonicalMomentum m e A x v t) := by
  have hm0 : m ≠ 0 := hm.ne'
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ h
    ext i
    have hi := congrFun h i
    simp only [canonicalMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hm0 (by linarith)
  · intro p
    refine ⟨m⁻¹ • (p - e • A (x, t)), ?_⟩
    ext i
    simp only [canonicalMomentum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hm0]
    ring

/-- The Legendre transform `v · p - L(x, v, t)` evaluated at `v = m⁻¹ (p - e A(x, t))` equals
`hamiltonian m e φ A x p t`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3, Eqs. (4.22)–(4.24)
(not read; unverified). -/
theorem legendreTransform_eq_hamiltonian {m : ℝ} (hm : 0 < m) (e : ℝ)
    (φ : (Fin 3 → ℝ) × ℝ → ℝ) (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x p : Fin 3 → ℝ) (t : ℝ) :
    let v := m⁻¹ • (p - e • A (x, t))
    v ⬝ᵥ p - lagrangian m e φ A x v t = hamiltonian m e φ A x p t := by
  have hm0 : m ≠ 0 := hm.ne'
  dsimp only [lagrangian, hamiltonian, dotProduct]
  simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hm0]
  ring

private lemma fderiv_hamiltonian_p {m : ℝ} (hm : 0 < m) (e : ℝ) (φ : (Fin 3 → ℝ) × ℝ → ℝ)
    (A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) (x p : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun q ↦ hamiltonian m e φ A x q t) p (Pi.single i 1) =
      (p i - e * A (x, t) i) / m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hfun : (fun q : Fin 3 → ℝ ↦ hamiltonian m e φ A x q t) =
      fun q ↦ (2 * m)⁻¹ * ((q - e • A (x, t)) ⬝ᵥ (q - e • A (x, t))) + e * φ (x, t) := by
    funext q
    simp [hamiltonian, div_eq_inv_mul]
  rw [hfun]
  have hshift : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q - e • A (x, t))
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) p := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) p).fun_sub (hasFDerivAt_const (e • A (x, t)) p)
  have hsq : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ w) (p - e • A (x, t)) := by
    change DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ ∑ j, w j * w j) _
    fun_prop
  have hcomp : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q - e • A (x, t)) ⬝ᵥ (q - e • A (x, t)))
      ((fderiv ℝ (fun w : Fin 3 → ℝ ↦ w ⬝ᵥ w) (p - e • A (x, t))).comp
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) p := by
    simpa [Function.comp_def] using hsq.hasFDerivAt.comp p hshift
  have htot := (hcomp.const_mul (2 * m)⁻¹).fun_add (hasFDerivAt_const (e * φ (x, t)) p)
  rw [htot.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, add_zero, fderiv_dot_self, Pi.sub_apply, Pi.smul_apply]
  field_simp [hm0]

private lemma fderiv_hamiltonian_x {m : ℝ} (hm : 0 < m) (e : ℝ) {φ : (Fin 3 → ℝ) × ℝ → ℝ}
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hφ : Differentiable ℝ φ) (hA : Differentiable ℝ A)
    (x p : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun q ↦ hamiltonian m e φ A q p t) x (Pi.single i 1) =
      -(e / m) * (∑ j : Fin 3, (p j - e * A (x, t) j) * spacePartial (fun u ↦ A u j) i x t) +
        e * spacePartial φ i x t := by
  have hm0 : m ≠ 0 := hm.ne'
  have hfun : (fun q : Fin 3 → ℝ ↦ hamiltonian m e φ A q p t) =
      fun q ↦ (2 * m)⁻¹ * ((p - e • A (q, t)) ⬝ᵥ (p - e • A (q, t))) + e * φ (q, t) := by
    funext q
    simp [hamiltonian, div_eq_inv_mul]
  rw [hfun]
  have hAi : ∀ j : Fin 3, Differentiable ℝ (fun u : (Fin 3 → ℝ) × ℝ ↦ A u j) :=
    differentiable_coord hA
  have hAq : ∀ j : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ A (q, t) j) x := fun j ↦
    differentiableAt_spaceSlice (hAi j) x t
  have hφq : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ φ (q, t)) x :=
    differentiableAt_spaceSlice hφ x t
  have hterm : ∀ j : Fin 3, HasFDerivAt
      (fun q : Fin 3 → ℝ ↦ (p j - e * A (q, t) j) * (p j - e * A (q, t) j))
      ((2 * (p j - e * A (x, t) j)) • (-(e • fderiv ℝ (fun q ↦ A (q, t) j) x))) x := by
    intro j
    have hd : HasFDerivAt (fun q : Fin 3 → ℝ ↦ p j - e * A (q, t) j)
        (-(e • fderiv ℝ (fun q ↦ A (q, t) j) x)) x :=
      ((hAq j).hasFDerivAt.const_mul e).const_sub (p j)
    have hmul := hd.fun_mul hd
    convert hmul using 1
    ext u
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun q : Fin 3 → ℝ ↦ (p - e • A (q, t)) ⬝ᵥ (p - e • A (q, t)))
      (∑ j : Fin 3, (2 * (p j - e * A (x, t) j)) •
        (-(e • fderiv ℝ (fun q ↦ A (q, t) j) x))) x := by
    have heq : (fun q : Fin 3 → ℝ ↦ (p - e • A (q, t)) ⬝ᵥ (p - e • A (q, t))) =
        fun q ↦ ∑ j : Fin 3, (p j - e * A (q, t) j) * (p j - e * A (q, t) j) := by
      funext q; rfl
    rw [heq]
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have htot := (hsum.const_mul (2 * m)⁻¹).fun_add (hφq.hasFDerivAt.const_mul e)
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, sum_apply, neg_apply, smul_eq_mul,
    fderiv_spaceSlice (hAi _) x t i, fderiv_spaceSlice hφ x t i]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hm0]

/-- **Part 2 (Hamilton's equations ↔ Lorentz force).** For `m > 0`, `C²` potentials `(φ, A)`,
a `C²` position trajectory `x`, and a `C¹` momentum trajectory `p`, `(x, p)` satisfies Hamilton's
equations of `hamiltonian m e φ A` if and only if `p = m x' + e A(x, t)` and `x` satisfies the
Lorentz force law.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3,
Eqs. (4.22)–(4.26) (not read; unverified). -/
theorem hamiltonEqs_iff_lorentzForce {m : ℝ} (hm : 0 < m) (e : ℝ)
    {φ : (Fin 3 → ℝ) × ℝ → ℝ} {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 2 A)
    {x p : ℝ → Fin 3 → ℝ} (hx : ContDiff ℝ 2 x) (hp : ContDiff ℝ 1 p) :
    SatisfiesHamiltonEqs (hamiltonian m e φ A) x p ↔
      (∀ t, p t = canonicalMomentum m e A (x t) (deriv x t) t) ∧
        SatisfiesLorentzForce m e φ A x := by
  have hm0 : m ≠ 0 := hm.ne'
  have hφd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hAd : Differentiable ℝ A := hA.differentiable (by decide)
  have hpd : Differentiable ℝ p := hp.differentiable (by decide)
  rw [← eulerLagrange_iff_lorentzForce m e hφ hA hx]
  constructor
  · intro hH
    have hp_eq : ∀ t, p t = canonicalMomentum m e A (x t) (deriv x t) t := by
      intro t
      ext i
      have h1 := (hH t i).1
      rw [fderiv_hamiltonian_p hm e φ A (x t) (p t) t i] at h1
      simp only [canonicalMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : deriv x t i * m = p t i - e * A (x t, t) i := (eq_div_iff hm0).mp h1
      linarith
    refine ⟨hp_eq, fun t i ↦ ?_⟩
    have h2 := (hH t i).2
    rw [fderiv_hamiltonian_x hm e hφd hAd (x t) (p t) t i, ← deriv_coord_eq hpd t i] at h2
    have hfun : (fun s ↦ lagrangianVelGrad (lagrangian m e φ A) (x s) (deriv x s) s i) =
        fun s ↦ p s i := by
      funext s
      rw [lagrangianVelGrad_eq_canonicalMomentum, ← hp_eq s]
    rw [hfun, h2, lagrangianPosGrad_eq m e hφd hAd (x t) (deriv x t) t i]
    have hsub : ∀ j : Fin 3, p t j - e * A (x t, t) j = m * deriv x t j := fun j ↦ by
      have hj := congrFun (hp_eq t) j
      simp only [canonicalMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      linarith
    simp_rw [hsub]
    have hsum :
        (∑ j : Fin 3, m * deriv x t j * spacePartial (fun u ↦ A u j) i (x t) t) =
          m * ∑ j : Fin 3, deriv x t j * spacePartial (fun u ↦ A u j) i (x t) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    field_simp [hm0]
    ring
  · rintro ⟨hp_eq, hEL⟩ t i
    have hsub : ∀ j : Fin 3, p t j - e * A (x t, t) j = m * deriv x t j := fun j ↦ by
      have hj := congrFun (hp_eq t) j
      simp only [canonicalMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      linarith
    refine ⟨?_, ?_⟩
    · rw [fderiv_hamiltonian_p hm e φ A (x t) (p t) t i, hsub i]
      field_simp [hm0]
    · rw [fderiv_hamiltonian_x hm e hφd hAd (x t) (p t) t i, ← deriv_coord_eq hpd t i]
      have hfun : (fun s ↦ p s i) =
          fun s ↦ lagrangianVelGrad (lagrangian m e φ A) (x s) (deriv x s) s i := by
        funext s
        rw [lagrangianVelGrad_eq_canonicalMomentum, ← hp_eq s]
      rw [hfun, hEL t i, lagrangianPosGrad_eq m e hφd hAd (x t) (deriv x t) t i]
      simp_rw [hsub]
      have hsum :
          (∑ j : Fin 3, m * deriv x t j * spacePartial (fun u ↦ A u j) i (x t) t) =
            m * ∑ j : Fin 3, deriv x t j * spacePartial (fun u ↦ A u j) i (x t) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      field_simp [hm0]
      ring

/-! ### Part 3: Gauge transformations -/

/-- **Part 3 (Gauge invariance).** For a `C³` gauge function `χ : ℝ³ × ℝ → ℝ`, the transformed
potentials `A' = A + ∇χ` and `φ' = φ - ∂ₜχ` produce the same electric and magnetic fields `E` and
`B`, shift the Lagrangian along any `C²` path by `e d/dt χ(x(t), t)`, leave the Euler–Lagrange
equations unchanged, and shift the canonical momentum by `e ∇χ`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §2.5.7,
Eqs. (2.110)–(2.112) (not read; unverified). -/
theorem gaugeTransform_invariance (m e : ℝ) {φ : (Fin 3 → ℝ) × ℝ → ℝ}
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {χ : (Fin 3 → ℝ) × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 3 χ) :
    let A' : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun p ↦ A p + spaceGrad χ p.1 p.2
    let φ' : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ φ p - timePartial χ p.1 p.2
    (∀ x t, electricField φ' A' x t = electricField φ A x t) ∧
    (∀ x t, magneticField A' x t = magneticField A x t) ∧
    (∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x → ∀ t,
      lagrangian m e φ' A' (x t) (deriv x t) t =
        lagrangian m e φ A (x t) (deriv x t) t + e * deriv (fun s ↦ χ (x s, s)) t) ∧
    (∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x →
      (SatisfiesEulerLagrange (lagrangian m e φ' A') x ↔
        SatisfiesEulerLagrange (lagrangian m e φ A) x)) ∧
    (∀ x v t, canonicalMomentum m e A' x v t =
      canonicalMomentum m e A x v t + e • spaceGrad χ x t) := by
  intro A' φ'
  have hφd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hAd : Differentiable ℝ A := hA.differentiable (by decide)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by decide)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by decide)
  have hgrad_eq : ∀ i : Fin 3, (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial χ i p.1 p.2) =
      fun p ↦ fderiv ℝ χ p (Pi.single i 1, (0 : ℝ)) := fun i ↦
    funext fun p ↦ spacePartial_eq_fderiv hχd i p.1 p.2
  have htime_eq : (fun p : (Fin 3 → ℝ) × ℝ ↦ timePartial χ p.1 p.2) =
      fun p ↦ fderiv ℝ χ p ((0 : Fin 3 → ℝ), (1 : ℝ)) :=
    funext fun p ↦ timePartial_eq_fderiv hχd p.1 p.2
  have hgradC2 : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ ↦ spacePartial χ i p.1 p.2) :=
    fun i ↦ by
      rw [hgrad_eq i]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : ℝ))).contDiff.comp
        (hχ.fderiv_right (m := 2) (by decide))
  have htimeC2 : ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ ↦ timePartial χ p.1 p.2) := by
    rw [htime_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 3 → ℝ), (1 : ℝ))).contDiff.comp
      (hχ.fderiv_right (m := 2) (by decide))
  have hφ'C2 : ContDiff ℝ 2 φ' := hφ.sub htimeC2
  have hA'C2 : ContDiff ℝ 2 A' :=
    hA.add (contDiff_pi.mpr fun i ↦ hgradC2 i)
  have hφ'd : Differentiable ℝ φ' := hφ'C2.differentiable (by decide)
  have hA'd : Differentiable ℝ A' := hA'C2.differentiable (by decide)
  have hAi : ∀ i : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p i) :=
    differentiable_coord hAd
  have hA'i : ∀ i : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A' p i) :=
    differentiable_coord hA'd
  have hE : ∀ x t, electricField φ' A' x t = electricField φ A x t := by
    intro x t
    ext i
    rw [electricField_apply_eq hA'd x t i, electricField_apply_eq hAd x t i]
    have hd1 : spacePartial φ' i x t =
        spacePartial φ i x t - spacePartial (fun p ↦ timePartial χ p.1 p.2) i x t := by
      rw [spacePartial_eq_fderiv hφ'd i x t, spacePartial_eq_fderiv hφd i x t,
        spacePartial_eq_fderiv (htimeC2.differentiable (by decide)) i x t]
      change fderiv ℝ (fun p ↦ φ p - timePartial χ p.1 p.2) (x, t) (Pi.single i 1, 0) = _
      rw [fderiv_fun_sub (hφd (x, t)) (htimeC2.differentiable (by decide) (x, t)), sub_apply]
    have hd2 : timePartial (fun p ↦ A' p i) x t =
        timePartial (fun p ↦ A p i) x t +
          timePartial (fun p ↦ spacePartial χ i p.1 p.2) x t := by
      rw [timePartial_eq_fderiv (hA'i i) x t, timePartial_eq_fderiv (hAi i) x t,
        timePartial_eq_fderiv ((hgradC2 i).differentiable (by decide)) x t]
      change fderiv ℝ (fun p ↦ A p i + spacePartial χ i p.1 p.2) (x, t) (0, 1) = _
      rw [fderiv_fun_add (hAi i (x, t)) ((hgradC2 i).differentiable (by decide) (x, t)), add_apply]
    rw [hd1, hd2]
    linarith [symm_spaceTimePartial hχ2 x t i]
  have hB : ∀ x t, magneticField A' x t = magneticField A x t := by
    intro x t
    have hpart : ∀ j k : Fin 3,
        spacePartial (fun p ↦ A' p j) k x t =
          spacePartial (fun p ↦ A p j) k x t +
            spacePartial (fun p ↦ spacePartial χ j p.1 p.2) k x t := by
      intro j k
      rw [spacePartial_eq_fderiv (hA'i j) k x t, spacePartial_eq_fderiv (hAi j) k x t,
        spacePartial_eq_fderiv ((hgradC2 j).differentiable (by decide)) k x t]
      change fderiv ℝ (fun p ↦ A p j + spacePartial χ j p.1 p.2) (x, t) (Pi.single k 1, 0) = _
      rw [fderiv_fun_add (hAi j (x, t)) ((hgradC2 j).differentiable (by decide) (x, t)), add_apply]
    ext i
    rw [magneticField_eq_spaceCurl, magneticField_eq_spaceCurl]
    fin_cases i
    · change spacePartial (fun p ↦ A' p 2) 1 x t - spacePartial (fun p ↦ A' p 1) 2 x t =
        spacePartial (fun p ↦ A p 2) 1 x t - spacePartial (fun p ↦ A p 1) 2 x t
      rw [hpart 2 1, hpart 1 2]
      linarith [symm_spacePartial hχ2 x t 1 2]
    · change spacePartial (fun p ↦ A' p 0) 2 x t - spacePartial (fun p ↦ A' p 2) 0 x t =
        spacePartial (fun p ↦ A p 0) 2 x t - spacePartial (fun p ↦ A p 2) 0 x t
      rw [hpart 0 2, hpart 2 0]
      linarith [symm_spacePartial hχ2 x t 2 0]
    · change spacePartial (fun p ↦ A' p 1) 0 x t - spacePartial (fun p ↦ A' p 0) 1 x t =
        spacePartial (fun p ↦ A p 1) 0 x t - spacePartial (fun p ↦ A p 0) 1 x t
      rw [hpart 1 0, hpart 0 1]
      linarith [symm_spacePartial hχ2 x t 0 1]
  refine ⟨hE, hB, ?_, ?_, ?_⟩
  · intro x hx t
    have hxd : Differentiable ℝ x := hx.differentiable (by decide)
    rw [(comp_prod_hasDerivAt hχd hxd t).deriv]
    have hsg : ∀ i, spaceGrad χ (x t) t i = spacePartial χ i (x t) t := fun _ ↦ rfl
    simp only [lagrangian, A', φ', dotProduct, Pi.add_apply, hsg, mul_add,
      Finset.sum_add_distrib]
    ring
  · intro x hx
    rw [eulerLagrange_iff_lorentzForce m e hφ'C2 hA'C2 hx,
      eulerLagrange_iff_lorentzForce m e hφ hA hx]
    simp only [SatisfiesLorentzForce, hE, hB]
  · intro x v t
    ext i
    simp only [canonicalMomentum, A', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Part 4: Motion in a uniform magnetic field `B = B₀ ẑ` -/

/-- The symmetric gauge potential `A(x, t) = (B₀ / 2) (-y, x, 0)` is `C²`, time-independent, and
produces the uniform magnetic field `B₀ ẑ` with zero electric field when `φ = 0`. -/
theorem symmetricGaugePotential_fields (B₀ : ℝ) :
    ContDiff ℝ 2 (symmetricGaugePotential B₀) ∧
    (∀ x t₁ t₂, symmetricGaugePotential B₀ (x, t₁) = symmetricGaugePotential B₀ (x, t₂)) ∧
    (∀ x t, electricField (fun _ ↦ 0) (symmetricGaugePotential B₀) x t = 0) ∧
    (∀ x t, magneticField (symmetricGaugePotential B₀) x t = ![0, 0, B₀]) := by
  have hC2 : ContDiff ℝ 2 (symmetricGaugePotential B₀) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ ↦ (B₀ / 2) * (-p.1 1))
      fun_prop
    · change ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ ↦ (B₀ / 2) * p.1 0)
      fun_prop
    · change ContDiff ℝ 2 (fun _ : (Fin 3 → ℝ) × ℝ ↦ (B₀ / 2) * (0 : ℝ))
      fun_prop
  have hcomp0 : ∀ x t (u : (Fin 3 → ℝ) × ℝ),
      fderiv ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 0) (x, t) u =
        -(B₀ / 2) * u.1 1 := by
    intro x t u
    let L₀ : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ :=
      (-(B₀ / 2)) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ))
    have hfun : (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 0) = L₀ := by
      funext p
      simp [symmetricGaugePotential, L₀]
    rw [hfun, L₀.fderiv]
    simp [L₀]
  have hcomp1 : ∀ x t (u : (Fin 3 → ℝ) × ℝ),
      fderiv ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 1) (x, t) u =
        (B₀ / 2) * u.1 0 := by
    intro x t u
    let L₁ : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ :=
      (B₀ / 2) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ))
    have hfun : (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 1) = L₁ := by
      funext p
      simp [symmetricGaugePotential, L₁]
    rw [hfun, L₁.fderiv]
    simp [L₁]
  have hcomp2 : ∀ x t (u : (Fin 3 → ℝ) × ℝ),
      fderiv ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 2) (x, t) u = 0 := by
    intro x t u
    have hfun : (fun p : (Fin 3 → ℝ) × ℝ ↦ symmetricGaugePotential B₀ p 2) = fun _ ↦ 0 := by
      funext p
      simp [symmetricGaugePotential]
    rw [hfun, fderiv_fun_const]
    rfl
  have hAd : Differentiable ℝ (symmetricGaugePotential B₀) := hC2.differentiable (by decide)
  have hAi : ∀ i : Fin 3, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦
      symmetricGaugePotential B₀ p i) := differentiable_coord hAd
  refine ⟨hC2, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro x t
    ext i
    rw [electricField_apply_eq hAd x t i,
      spacePartial_eq_fderiv (differentiable_const (0 : ℝ)) i x t,
      timePartial_eq_fderiv (hAi i) x t]
    fin_cases i <;> simp [hcomp0, hcomp1, hcomp2]
  · intro x t
    ext i
    rw [magneticField_eq_spaceCurl]
    fin_cases i
    · change spacePartial (fun p ↦ symmetricGaugePotential B₀ p 2) 1 x t -
        spacePartial (fun p ↦ symmetricGaugePotential B₀ p 1) 2 x t = 0
      rw [spacePartial_eq_fderiv (hAi 2) 1 x t, spacePartial_eq_fderiv (hAi 1) 2 x t]
      simp [hcomp1, hcomp2]
    · change spacePartial (fun p ↦ symmetricGaugePotential B₀ p 0) 2 x t -
        spacePartial (fun p ↦ symmetricGaugePotential B₀ p 2) 0 x t = 0
      rw [spacePartial_eq_fderiv (hAi 0) 2 x t, spacePartial_eq_fderiv (hAi 2) 0 x t]
      simp [hcomp0, hcomp2]
    · change spacePartial (fun p ↦ symmetricGaugePotential B₀ p 1) 0 x t -
        spacePartial (fun p ↦ symmetricGaugePotential B₀ p 0) 1 x t = B₀
      rw [spacePartial_eq_fderiv (hAi 1) 0 x t, spacePartial_eq_fderiv (hAi 0) 1 x t]
      simp [hcomp0, hcomp1]

/-- **Part 4 (Cyclotron motion in a uniform magnetic field).** For `m > 0`, `e ≠ 0`, `B₀ ≠ 0`,
zero scalar potential, and a time-independent `C²` vector potential `A` with uniform curl
`B = B₀ ẑ`, every `C²` solution of the Euler–Lagrange equations moves uniformly along `ẑ` while
its `xy`-projection moves along a circle around the guiding center `(c_x, c_y)` at angular
frequency `|e B₀| / m` (reducing to a stationary point when the transverse velocity vanishes).

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §4.1.3,
Eqs. (4.27)–(4.33) (not read; unverified). -/
theorem uniformMagneticField_circularMotion {m e B₀ : ℝ} (hm : 0 < m) (he : e ≠ 0) (hB₀ : B₀ ≠ 0)
    {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hA : ContDiff ℝ 2 A)
    (hAt : ∀ x t₁ t₂, A (x, t₁) = A (x, t₂))
    (hB : ∀ x t, magneticField A x t = ![0, 0, B₀])
    {x : ℝ → Fin 3 → ℝ} (hx : ContDiff ℝ 2 x)
    (hEL : SatisfiesEulerLagrange (lagrangian m e (fun _ ↦ 0) A) x) :
    let ω := e * B₀ / m
    let cx := x 0 0 + deriv x 0 1 / ω
    let cy := x 0 1 - deriv x 0 0 / ω
    let R := √((deriv x 0 0) ^ 2 + (deriv x 0 1) ^ 2) / |ω|
    (∀ t, x t 2 = x 0 2 + deriv x 0 2 * t) ∧
    (∀ t, x t 0 = cx + (x 0 0 - cx) * Real.cos (ω * t) + (x 0 1 - cy) * Real.sin (ω * t)) ∧
    (∀ t, x t 1 = cy - (x 0 0 - cx) * Real.sin (ω * t) + (x 0 1 - cy) * Real.cos (ω * t)) ∧
    (∀ t, (x t 0 - cx) ^ 2 + (x t 1 - cy) ^ 2 = R ^ 2) ∧
    (deriv x 0 0 = 0 ∧ deriv x 0 1 = 0 → ∀ t, x t 0 = x 0 0 ∧ x t 1 = x 0 1) := by
  intro ω cx cy R
  have hm0 : m ≠ 0 := hm.ne'
  have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero he hB₀) hm0
  have hAd : Differentiable ℝ A := hA.differentiable (by decide)
  have hE0 : ∀ q t, electricField (fun _ ↦ 0) A q t = 0 := by
    intro q t
    ext i
    have hconst : (fun s : ℝ ↦ A (q, s) i) = fun _ ↦ A (q, 0) i := by
      funext s
      exact congrFun (hAt q s 0) i
    have ht0 : timePartial (fun p ↦ A p i) q t = 0 := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ A (q, s) i) (timePartial (fun p ↦ A p i) q t) t := by
        simpa [deriv_const] using comp_prod_hasDerivAt (differentiable_coord hAd i)
          (differentiable_const q) t
      have hzero : HasDerivAt (fun s : ℝ ↦ A (q, s) i) 0 t := by
        rw [hconst]
        exact hasDerivAt_const t _
      exact hcomp.unique hzero
    rw [electricField_apply_eq hAd q t i,
      spacePartial_eq_fderiv (differentiable_const (0 : ℝ)) i q t, ht0]
    simp
  have hLF := (eulerLagrange_iff_lorentzForce m e contDiff_const hA hx).mp hEL
  have hxd : Differentiable ℝ x := hx.differentiable (by decide)
  have hx'd : Differentiable ℝ (deriv x) := differentiable_deriv_of_contDiff2 hx
  have hacc0 : ∀ t, deriv (deriv x) t 0 = ω * deriv x t 1 := by
    intro t
    have h0 := congrFun (hLF t) 0
    simp only [hE0, hB, zero_add, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    have h0' : m * deriv (deriv x) t 0 = e * B₀ * deriv x t 1 := by linarith
    dsimp only [ω]
    field_simp [hm0]
    linarith
  have hacc1 : ∀ t, deriv (deriv x) t 1 = -ω * deriv x t 0 := by
    intro t
    have h1 := congrFun (hLF t) 1
    simp only [hE0, hB, zero_add, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    have h1' : m * deriv (deriv x) t 1 = -(e * B₀ * deriv x t 0) := by linarith
    dsimp only [ω]
    field_simp [hm0]
    linarith
  have hacc2 : ∀ t, deriv (deriv x) t 2 = 0 := by
    intro t
    have h2 := congrFun (hLF t) 2
    simp only [hE0, hB, zero_add, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
    have h2' : m * deriv (deriv x) t 2 = 0 := by linarith
    exact (mul_eq_zero.mp h2').resolve_left hm0
  have hv2 : ∀ t, deriv x t 2 = deriv x 0 2 := fun t ↦
    is_const_of_deriv_eq_zero (f := fun s ↦ deriv x s 2)
      (fun s ↦ (hasDerivAt_coord hx'd s 2).differentiableAt)
      (fun s ↦ by rw [(hasDerivAt_coord hx'd s 2).deriv, hacc2 s]) t 0
  have hz : ∀ t, x t 2 = x 0 2 + deriv x 0 2 * t := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero (f := fun s ↦ x s 2 - deriv x 0 2 * s)
      (fun s ↦ ((hasDerivAt_coord hxd s 2).fun_sub
        ((hasDerivAt_id' s).const_mul (deriv x 0 2))).differentiableAt)
      (fun s ↦ by
        have hd := (hasDerivAt_coord hxd s 2).fun_sub ((hasDerivAt_id' s).const_mul (deriv x 0 2))
        rw [hd.deriv, hv2 s]
        ring) t 0
    simp only [mul_zero, sub_zero] at hconst
    linarith
  have hcx : ∀ t, x t 0 + deriv x t 1 / ω = cx := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero (f := fun s ↦ x s 0 + deriv x s 1 / ω)
      (fun s ↦ ((hasDerivAt_coord hxd s 0).fun_add
        ((hasDerivAt_coord hx'd s 1).div_const ω)).differentiableAt)
      (fun s ↦ by
        have hd := (hasDerivAt_coord hxd s 0).fun_add ((hasDerivAt_coord hx'd s 1).div_const ω)
        rw [hd.deriv, hacc1 s]
        field_simp [hω]
        ring) t 0
    exact hconst
  have hcy : ∀ t, x t 1 - deriv x t 0 / ω = cy := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero (f := fun s ↦ x s 1 - deriv x s 0 / ω)
      (fun s ↦ ((hasDerivAt_coord hxd s 1).fun_sub
        ((hasDerivAt_coord hx'd s 0).div_const ω)).differentiableAt)
      (fun s ↦ by
        have hd := (hasDerivAt_coord hxd s 1).fun_sub ((hasDerivAt_coord hx'd s 0).div_const ω)
        rw [hd.deriv, hacc0 s]
        field_simp [hω]
        ring) t 0
    exact hconst
  have hdx0 : ∀ t, deriv x t 0 = ω * (x t 1 - cy) := fun t ↦ by
    have h := hcy t
    field_simp [hω] at h ⊢
    linarith
  have hdx1 : ∀ t, deriv x t 1 = -ω * (x t 0 - cx) := fun t ↦ by
    have h := hcx t
    field_simp [hω] at h ⊢
    linarith
  set u : ℝ → ℝ := fun t ↦ (x t 0 - cx) * Real.cos (ω * t) - (x t 1 - cy) * Real.sin (ω * t)
  set w : ℝ → ℝ := fun t ↦ (x t 0 - cx) * Real.sin (ω * t) + (x t 1 - cy) * Real.cos (ω * t)
  have hu_hasDeriv : ∀ s, HasDerivAt u 0 s := fun s ↦ by
    have h0 : HasDerivAt (fun r ↦ x r 0 - cx) (deriv x s 0) s :=
      (hasDerivAt_coord hxd s 0).sub_const cx
    have h1 : HasDerivAt (fun r ↦ x r 1 - cy) (deriv x s 1) s :=
      (hasDerivAt_coord hxd s 1).sub_const cy
    have hc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-Real.sin (ω * s) * (ω * 1)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)
    have hs : HasDerivAt (fun r ↦ Real.sin (ω * r)) (Real.cos (ω * s) * (ω * 1)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)
    convert (h0.fun_mul hc).fun_sub (h1.fun_mul hs) using 1
    rw [hdx0 s, hdx1 s]
    ring
  have hw_hasDeriv : ∀ s, HasDerivAt w 0 s := fun s ↦ by
    have h0 : HasDerivAt (fun r ↦ x r 0 - cx) (deriv x s 0) s :=
      (hasDerivAt_coord hxd s 0).sub_const cx
    have h1 : HasDerivAt (fun r ↦ x r 1 - cy) (deriv x s 1) s :=
      (hasDerivAt_coord hxd s 1).sub_const cy
    have hc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-Real.sin (ω * s) * (ω * 1)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)
    have hs : HasDerivAt (fun r ↦ Real.sin (ω * r)) (Real.cos (ω * s) * (ω * 1)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)
    convert (h0.fun_mul hs).fun_add (h1.fun_mul hc) using 1
    rw [hdx0 s, hdx1 s]
    ring
  have hu : ∀ t, u t = x 0 0 - cx := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (f := u) (fun s ↦ (hu_hasDeriv s).differentiableAt)
      (fun s ↦ (hu_hasDeriv s).deriv) t 0
    simpa [u] using h
  have hw : ∀ t, w t = x 0 1 - cy := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (f := w) (fun s ↦ (hw_hasDeriv s).differentiableAt)
      (fun s ↦ (hw_hasDeriv s).deriv) t 0
    simpa [w] using h
  have hx0 : ∀ t, x t 0 = cx + (x 0 0 - cx) * Real.cos (ω * t) +
      (x 0 1 - cy) * Real.sin (ω * t) := fun t ↦ by
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    have h1 : (x t 0 - cx) * Real.cos (ω * t) - (x t 1 - cy) * Real.sin (ω * t) = x 0 0 - cx :=
      hu t
    have h2 : (x t 0 - cx) * Real.sin (ω * t) + (x t 1 - cy) * Real.cos (ω * t) = x 0 1 - cy :=
      hw t
    linear_combination Real.cos (ω * t) * h1 + Real.sin (ω * t) * h2 - (x t 0 - cx) * htrig
  have hx1 : ∀ t, x t 1 = cy - (x 0 0 - cx) * Real.sin (ω * t) +
      (x 0 1 - cy) * Real.cos (ω * t) := fun t ↦ by
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    have h1 : (x t 0 - cx) * Real.cos (ω * t) - (x t 1 - cy) * Real.sin (ω * t) = x 0 0 - cx :=
      hu t
    have h2 : (x t 0 - cx) * Real.sin (ω * t) + (x t 1 - cy) * Real.cos (ω * t) = x 0 1 - cy :=
      hw t
    linear_combination -Real.sin (ω * t) * h1 + Real.cos (ω * t) * h2 - (x t 1 - cy) * htrig
  have hrad : ∀ t, (x t 0 - cx) ^ 2 + (x t 1 - cy) ^ 2 = R ^ 2 := fun t ↦ by
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    have h1 := hx0 t
    have h2 := hx1 t
    have hnonneg : 0 ≤ (deriv x 0 0) ^ 2 + (deriv x 0 1) ^ 2 := by positivity
    have hRsq : R ^ 2 = ((deriv x 0 0) ^ 2 + (deriv x 0 1) ^ 2) / ω ^ 2 := by
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt hnonneg, sq_abs]
    have h0sq : (x 0 0 - cx) ^ 2 + (x 0 1 - cy) ^ 2 =
        ((deriv x 0 0) ^ 2 + (deriv x 0 1) ^ 2) / ω ^ 2 := by
      dsimp only [cx, cy]
      field_simp [hω]
      ring
    rw [hRsq, ← h0sq]
    linear_combination
      (x t 0 - cx + (x 0 0 - cx) * Real.cos (ω * t) + (x 0 1 - cy) * Real.sin (ω * t)) * h1 +
      (x t 1 - cy - (x 0 0 - cx) * Real.sin (ω * t) + (x 0 1 - cy) * Real.cos (ω * t)) * h2 +
      ((x 0 0 - cx) ^ 2 + (x 0 1 - cy) ^ 2) * htrig
  refine ⟨hz, hx0, hx1, hrad, ?_⟩
  rintro ⟨hv0, hv1⟩ t
  have hcx0 : x 0 0 - cx = 0 := by simp [cx, hv1]
  have hcy0 : x 0 1 - cy = 0 := by simp [cy, hv0]
  have h0 := hx0 t
  have h1 := hx1 t
  rw [hcx0, hcy0] at h0 h1
  have hcx' : cx = x 0 0 := by linarith
  have hcy' : cy = x 0 1 := by linarith
  exact ⟨by linarith, by linarith⟩

/-- **Lagrangian and Hamiltonian of a charged particle in an electromagnetic field.** Combines all
four parts for mass `m > 0`, charge `e`, and `C²` potentials `(φ, A)` on `ℝ³ × ℝ`:

1. A `C²` path satisfies the Euler–Lagrange equations of `lagrangian m e φ A` iff it satisfies the
   Lorentz force law `m x'' = e (E + x' × B)`.
2. The canonical momentum `p = ∂L/∂v = m v + e A(x, t)` is a bijection in `v`, the Legendre
   transform gives `hamiltonian m e φ A`, and Hamilton's equations for a `C²` position `x` and
   `C¹` momentum `p` are equivalent to `p = m x' + e A(x, t)` together with the Lorentz force law.
3. For any `C³` gauge function `χ`, `A' = A + ∇χ` and `φ' = φ - ∂ₜχ` preserve `E` and `B`, shift
   `L` by `e d/dt χ(x(t), t)` along `C²` paths, preserve the Euler–Lagrange equations, and shift
   `p` by `e ∇χ`.
4. For `e ≠ 0`, `B₀ ≠ 0`, `φ = 0`, and any time-independent `C²` potential `A` with curl `B₀ ẑ`
   (such as `symmetricGaugePotential B₀`), every `C²` solution moves uniformly along `ẑ` and
   circles in the `xy`-plane at angular frequency `|e B₀| / m`.

Source: D. Tong, *Classical Dynamics* (Michaelmas Term 2004 and 2005), §2.5.7
Eqs. (2.104)–(2.112) and §4.1.3 Eqs. (4.22)–(4.33) (not read; unverified). -/
theorem chargedParticleEM_mechanics {m : ℝ} (hm : 0 < m) (e : ℝ)
    {φ : (Fin 3 → ℝ) × ℝ → ℝ} {A : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 2 A) :
    (∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x →
      (SatisfiesEulerLagrange (lagrangian m e φ A) x ↔ SatisfiesLorentzForce m e φ A x)) ∧
    (∀ x v t, lagrangianVelGrad (lagrangian m e φ A) x v t = canonicalMomentum m e A x v t) ∧
    (∀ x t, Function.Bijective (fun v ↦ canonicalMomentum m e A x v t)) ∧
    (∀ x p t, let v := m⁻¹ • (p - e • A (x, t))
      v ⬝ᵥ p - lagrangian m e φ A x v t = hamiltonian m e φ A x p t) ∧
    (∀ (x p : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x → ContDiff ℝ 1 p →
      (SatisfiesHamiltonEqs (hamiltonian m e φ A) x p ↔
        (∀ t, p t = canonicalMomentum m e A (x t) (deriv x t) t) ∧
          SatisfiesLorentzForce m e φ A x)) ∧
    (∀ (χ : (Fin 3 → ℝ) × ℝ → ℝ), ContDiff ℝ 3 χ →
      let A' : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun p ↦ A p + spaceGrad χ p.1 p.2
      let φ' : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ φ p - timePartial χ p.1 p.2
      (∀ x t, electricField φ' A' x t = electricField φ A x t) ∧
      (∀ x t, magneticField A' x t = magneticField A x t) ∧
      (∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x → ∀ t,
        lagrangian m e φ' A' (x t) (deriv x t) t =
          lagrangian m e φ A (x t) (deriv x t) t + e * deriv (fun s ↦ χ (x s, s)) t) ∧
      (∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x →
        (SatisfiesEulerLagrange (lagrangian m e φ' A') x ↔
          SatisfiesEulerLagrange (lagrangian m e φ A) x)) ∧
      (∀ x v t, canonicalMomentum m e A' x v t =
        canonicalMomentum m e A x v t + e • spaceGrad χ x t)) ∧
    (∀ B₀ : ℝ, e ≠ 0 → B₀ ≠ 0 → (∀ p, φ p = 0) →
      (∀ x t₁ t₂, A (x, t₁) = A (x, t₂)) →
      (∀ x t, magneticField A x t = ![0, 0, B₀]) →
      ∀ (x : ℝ → Fin 3 → ℝ), ContDiff ℝ 2 x →
        SatisfiesEulerLagrange (lagrangian m e φ A) x →
        let ω := e * B₀ / m
        let cx := x 0 0 + deriv x 0 1 / ω
        let cy := x 0 1 - deriv x 0 0 / ω
        let R := √((deriv x 0 0) ^ 2 + (deriv x 0 1) ^ 2) / |ω|
        (∀ t, x t 2 = x 0 2 + deriv x 0 2 * t) ∧
        (∀ t, x t 0 = cx + (x 0 0 - cx) * Real.cos (ω * t) + (x 0 1 - cy) * Real.sin (ω * t)) ∧
        (∀ t, x t 1 = cy - (x 0 0 - cx) * Real.sin (ω * t) + (x 0 1 - cy) * Real.cos (ω * t)) ∧
        (∀ t, (x t 0 - cx) ^ 2 + (x t 1 - cy) ^ 2 = R ^ 2) ∧
        (deriv x 0 0 = 0 ∧ deriv x 0 1 = 0 → ∀ t, x t 0 = x 0 0 ∧ x t 1 = x 0 1)) := by
  refine ⟨fun _ hx ↦ eulerLagrange_iff_lorentzForce m e hφ hA hx,
    lagrangianVelGrad_eq_canonicalMomentum m e φ A,
    fun x t ↦ canonicalMomentum_bijective hm e A x t,
    fun x p t ↦ legendreTransform_eq_hamiltonian hm e φ A x p t,
    fun _ _ hx hp ↦ hamiltonEqs_iff_lorentzForce hm e hφ hA hx hp,
    fun _ hχ ↦ gaugeTransform_invariance m e hφ hA hχ, ?_⟩
  intro B₀ he hB₀ hφ0 hAt hB x hx hEL
  have hφeq : φ = fun _ ↦ 0 := funext hφ0
  subst hφeq
  exact uniformMagneticField_circularMotion hm he hB₀ hA hAt hB hx hEL

end Domains.Physics.Mechanics.ChargedParticleEM
