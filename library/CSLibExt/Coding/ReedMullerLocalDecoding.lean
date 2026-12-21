/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import CSLibExt.Coding.GuruswamiSudan
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Local decoding of Reed–Muller codes along lines

The points of a line through two points of `F^m`, the Sudan list-decoding candidates of a
bivariate interpolant, the candidate a value at one parameter selects, the local decoder that
restricts a received word to a line and decodes it with advice, and coefficient-wise
Newton–Hensel lifting of the advice.

## References

* M. Sudan, L. Trevisan, S. Vadhan, "Pseudorandom Generators without the XOR Lemma",
  Journal of Computer and System Sciences (2001).
* M. Sudan, "Decoding of Reed Solomon Codes beyond the Error-Correction Bound", Journal of
  Complexity (1997).
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset

/-- **Points of the line through two points.**
`linePoints m x z = univ.image (AffineMap.lineMap x z)` is the set of points
`AffineMap.lineMap x z t = x + t • (z - x)` for all `t : F`. It is the line through `x` and
`z` when `x ≠ z`, and the singleton `{x}` when `x = z`. -/
noncomputable def linePoints {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (x z : Fin m → F) : Finset (Fin m → F) := by
  classical
  exact univ.image (AffineMap.lineMap x z : F → (Fin m → F))

/-- **Sudan list-decoding candidates.**
The distinct polynomial roots `P : F[X]` of `B` in its outer variable, satisfying
`B.eval P = 0`, `P.natDegree ≤ d`, and `D < #{t : F | P.eval t = y t}`. The definition
filters `B.roots.toFinset` by the degree bound and strict agreement threshold; it is empty
when `B = 0`. -/
noncomputable def sudanCandidates {F : Type*} [Field F] [Fintype F]
    (d D : ℕ) (y : F → F) (B : F[X][X]) : Finset F[X] := by
  classical
  exact B.roots.toFinset.filter fun P =>
    P.natDegree ≤ d ∧ D < (univ.filter fun t => P.eval t = y t).card

/-- **Candidate selected by the advice.**
Return `some P` precisely when exactly one `P ∈ sudanCandidates d D y B` satisfies
`P.eval t = b`, choosing that unique candidate. Return `none` when no candidate or more
than one candidate satisfies the advice. -/
noncomputable def adviceCandidate {F : Type*} [Field F] [Fintype F]
    (d D : ℕ) (y : F → F) (B : F[X][X]) (t b : F) : Option F[X] := by
  classical
  exact if h : ∃! P, P ∈ sudanCandidates d D y B ∧ P.eval t = b then
    some (Classical.choose h) else none

/-- **Reed–Muller local decoder along a line with advice.**
Return `some b` when `x = z`. Otherwise set `e = chart (linePoints m x z)` and
`y = g ∘ e`, select using advice at `Function.invFun e z`, and evaluate at
`Function.invFun e x`. The result is
`(adviceCandidate d D y (interpolate y) (Function.invFun e z) b).map
  (fun P => P.eval (Function.invFun e x))`, hence `none` if no unique candidate exists. -/
noncomputable def localDecode {F : Type*} [Field F] [Fintype F] (m d D : ℕ)
    (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X]) (g : (Fin m → F) → F)
    (x z : Fin m → F) (b : F) : Option F := by
  classical
  exact if x = z then some b else
    let e := chart (linePoints m x z)
    let y := g ∘ e
    (adviceCandidate d D y (interpolate y) (Function.invFun e z) b).map
      fun P => P.eval (Function.invFun e x)

/-- **Newton–Hensel lifting of the advice.**
Coefficient-wise Newton–Hensel lifting: `A₀ = C b` and
`Aₙ₊₁ = Aₙ - C ((B(X + t, Aₙ)).coeff (n + 1) / ∂Y B(t, b)) * X ^ (n + 1)`.
Here `B(X + t, Y)` is `B.map (taylorAlgHom t).toRingHom`, obtained by Taylor-shifting
its coefficients, and `∂Y B(t, b) = (B.derivative.eval (C b)).eval t` is the fixed
derivative at the advice point, not a derivative re-evaluated at `Aₙ`. Division is total:
when this derivative is zero the quotient is zero in Lean; recovery requires it to be nonzero. -/
noncomputable def henselApprox {F : Type*} [Field F] (B : F[X][X]) (t b : F) :
    ℕ → F[X]
  | 0 => C b
  | n + 1 =>
    let A := henselApprox B t b n
    let shifted := B.map (taylorAlgHom t).toRingHom
    let delta := (B.derivative.eval (C b)).eval t
    A - C ((shifted.eval A).coeff (n + 1) / delta) * X ^ (n + 1)

end Cslib.CodingTheory.ReedMuller
