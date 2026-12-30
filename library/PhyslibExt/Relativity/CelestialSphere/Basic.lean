/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Physlib.Relativity.LorentzGroup.Restricted.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinates for the future celestial sphere

The time-one section of the future light cone has a Hermitian matrix model.

## i. Overview

Use the time coordinate first and Lorentz signature `(+---)`. The upper right entry
of the Hermitian matrix is `x + iy`, so the affine coordinate will be `(x + iy)/(t - z)`.
The quotient defining `direction` is evaluated near a unit vector where the transformed
time component is positive.

## ii. Key results

- `det_X` evaluates the determinant on every real event.
- `X_injective` recovers the event from the matrix entries.

## iii. Table of contents

- A. Coordinates
- B. The Hermitian model

## iv. References

- [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*
  (Chapter 1, pp. 8–10, (1.2.2)–(1.2.3) and (1.2.6))][penroseRindler1984spinors1]
  for the time sections and north-pole coordinate.
- [B. Oblak, *From the Lorentz group to the celestial sphere*
  (v3, §2.3.2, (2.23)–(2.25))][oblak1508celestialv3] for the Hermitian model.
  The sign convention for the spatial coordinates here is fixed by `X`.
-/

namespace LorentzGroup.CelestialSphere

open Matrix

noncomputable section

/-! ## A. Coordinates -/

/-- A unit spatial direction on the future celestial sphere. -/
public abbrev Sky := {p : Fin 3 → ℝ // p ⬝ᵥ p = 1}

/-- Time and space coordinates in the order used by Physlib's Lorentz matrices. -/
public abbrev Event := Fin 1 ⊕ Fin 3 → ℝ

/-- Attach time one to a spatial vector. For a unit vector this gives a future null event. -/
@[expose] public def ray (p : Fin 3 → ℝ) : Event := Sum.elim (fun _ => 1) p

/-- For a restricted Lorentz transformation `L`, divide the spatial part of `L (1, p)`
by its time component. This time is positive for unit `p`. On the ambient space the formula
returns the zero vector whenever the time component vanishes. -/
@[expose] public def direction (L : restricted 3) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let w := L.1.1 *ᵥ ray p
  fun i => w (.inr i) / w (.inl 0)

/-! ## B. The Hermitian model -/

/-- The Hermitian matrix of an event with upper right entry `x + iy`. -/
@[expose] public def X (k : Event) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := k (.inl 0)
  let x := k (.inr 0)
  let y := k (.inr 1)
  let z := k (.inr 2)
  !![↑(t + z), ⟨x, y⟩; ⟨x, -y⟩, ↑(t - z)]

/-- The determinant of `X` equals the Minkowski square, including for non-null events. -/
public lemma det_X (k : Event) :
    (X k).det = ↑(k (.inl 0) ^ 2 - ∑ i : Fin 3, k (.inr i) ^ 2) := by
  apply Complex.ext <;> simp [X, det_fin_two, Fin.sum_univ_succ, sq] <;> ring

/-- The Hermitian representation separates all real events. -/
public lemma X_injective : Function.Injective X := by
  intro k l h
  have ht : k (.inl 0) + k (.inr 2) = l (.inl 0) + l (.inr 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have hz : k (.inl 0) - k (.inr 2) = l (.inl 0) - l (.inr 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  funext i
  rcases i with i | i
  · fin_cases i
    change k (.inl 0) = l (.inl 0)
    linarith
  fin_cases i
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  · change k (.inr 2) = l (.inr 2)
    linarith

end

end LorentzGroup.CelestialSphere
