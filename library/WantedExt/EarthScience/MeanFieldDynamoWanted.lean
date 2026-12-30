/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-! # Helical modes of the mean-field α²-dynamo -/

namespace EarthScience.MeanFieldDynamo

/-- A nonzero complex amplitude with helicity selected by the sign of `α`. The cross product
uses the complex coordinates of the real wave vector `k` and is bilinear, not Hermitian. -/
@[expose] public def IsHelicalAmplitude (α : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (b : Fin 3 → ℂ) : Prop :=
  b ≠ 0 ∧ Complex.I • crossProduct (fun j => (k j : ℂ)) b = (Real.sign α * ‖k‖) • b

/-- The real magnetic field with complex amplitude `b`, wave vector `k` and real growth rate `p`.
Time precedes position so that fixing `t` gives the spatial field. -/
@[expose] public noncomputable def helicalMode (k : EuclideanSpace ℝ (Fin 3)) (b : Fin 3 → ℂ)
    (p t : ℝ) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => (b j * Complex.exp (Complex.I * (∑ i, k i * x i : ℝ) + p * t)).re

/-- The constant-coefficient mean-field induction equation on all of space and time.
Each spatial slice is `C²` and divergence-free, and the time derivative at each point is
`curl (α B) + ηT ΔB`, with the Laplacian taken componentwise. -/
@[expose] public def SolvesMeanFieldInduction (α ηT : ℝ)
    (B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t, ContDiff ℝ 2 (B t) ∧ ∀ x, Space.div (B t) x = 0 ∧
    HasDerivAt (fun s => B s x)
      (Space.curl (fun y => α • B t y) x + ηT • Space.laplacianVec (B t) x) t

/-- **Steenbeck–Krause–Rädler α²-dynamo theorem.** For constant `α ≠ 0` and `ηT > 0`, each
nonzero wave vector `k` admits a nonzero complex amplitude `b` satisfying
`i k × b = sign(α) ‖k‖ b`. Every such amplitude gives a classical, divergence-free solution
`Re(b exp(i k·x + p t))` of the mean-field induction equation with `p = |α| ‖k‖ - ηT ‖k‖²`.
For `0 < ‖k‖ < |α| / ηT`, the rate is positive and the field grows as `exp(p t)` times its
nonzero initial profile.

Source: [H. K. Moffatt and E. Dormy, *Self-Exciting Fluid Dynamos*
(Ch. 7, §§7.1–7.2, pp. 185–189; Ch. 9, §9.2, pp. 233–236)][moffatt2019dynamos]
(not read; unverified). -/
public theorem_wanted alphaSquaredDynamo (α ηT : ℝ) (hα : α ≠ 0) (hηT : 0 < ηT)
    (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    (∃ b, IsHelicalAmplitude α k b) ∧
    ∀ b, IsHelicalAmplitude α k b →
      let p := |α| * ‖k‖ - ηT * ‖k‖ ^ 2
      let B := helicalMode k b p
      SolvesMeanFieldInduction α ηT B ∧
        (0 < ‖k‖ → ‖k‖ < |α| / ηT →
          0 < p ∧ B 0 ≠ 0 ∧ ∀ t, B t = Real.exp (p * t) • B 0)

end EarthScience.MeanFieldDynamo
