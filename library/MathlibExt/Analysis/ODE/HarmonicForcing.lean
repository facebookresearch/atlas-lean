/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Harmonic forcing of a constant second-order system

For a mass matrix $M$ with positive diagonal entries and zeros elsewhere, write the spring
equation as $M x'' = Kx + G \cos(\omega t)$, with $Kx$ the restoring force. In the normalized
equation the coefficients are $A = M^{-1}K$ and $F = M^{-1}G$, so $F$ gives the forcing
amplitude per unit mass.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§3.6.1, pp. 152–153,
  and §3.6.3, (3.4), pp. 159–160)][lebl2026diffyqs]
-/

@[expose] public section

namespace SecondOrderSystem

/-- For a constant real $n \times n$ matrix $A$ and a constant column $F \in \mathbb{R}^n$,
the displacement $x : \mathbb{R} \to \mathbb{R}^n$ solves the harmonically forced system
with angular frequency $\omega$ if $\omega > 0$ and
$x''(t) = A x(t) + F \cos(\omega t)$ for every real $t$.
Each coordinate has a velocity defined on all of $\mathbb{R}$ whose derivative gives the
corresponding acceleration. The amplitude may vanish. For $n = 0$ only $\omega > 0$ remains.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§3.6.3,
(3.4), pp. 159–160)][lebl2026diffyqs]. -/
def IsHarmonicallyForced {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (F : Fin n → ℝ)
    (ω : ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  0 < ω ∧ ∀ i, ∃ v : ℝ → ℝ, ∀ t,
    HasDerivAt (fun s ↦ x s i) (v t) t ∧
    HasDerivAt v ((A.mulVec (x t)) i + F i * Real.cos (ω * t)) t

end SecondOrderSystem
