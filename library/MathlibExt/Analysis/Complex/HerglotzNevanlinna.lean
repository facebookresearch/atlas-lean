/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Herglotz–Nevanlinna functions

A Herglotz–Nevanlinna function is holomorphic on the upper half-plane and takes values in the
upper half-plane. This module defines the predicate for functions `ℂ → ℂ`, of which only the
values on the upper half-plane matter, with Mathlib's `DifferentiableOn` and `Set.MapsTo` on
`UpperHalfPlane.upperHalfPlaneSet`.

## Main definitions

* `IsHerglotzNevanlinna F`: `F` is complex differentiable on the upper half-plane and maps it
  into itself.

## Main results

* `isHerglotzNevanlinna_iff`: the pointwise form, complex differentiability at each point of the
  upper half-plane and a value with positive imaginary part there, using that the upper
  half-plane is open.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§3.4, p. 119)][teschl2014mathematical]
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- **Herglotz–Nevanlinna functions on the upper half-plane.** Write
$\mathbb C_+ = \{z \in \mathbb C : \operatorname{Im} z > 0\}$ for the upper half-plane. In the
strict upper-half-plane convention, a function $F : \mathbb C \to \mathbb C$ counts as a
Herglotz–Nevanlinna function when it is complex differentiable on $\mathbb C_+$ and maps
$\mathbb C_+$ into itself, that is, $\operatorname{Im} F(z) > 0$ for every $z$ in $\mathbb C_+$;
its values off $\mathbb C_+$ play no role.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(§3.4, p. 119)][teschl2014mathematical], stated there for holomorphic functions from $\mathbb C_+$
to $\mathbb C_+$. -/
def IsHerglotzNevanlinna (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upperHalfPlaneSet ∧ Set.MapsTo F upperHalfPlaneSet upperHalfPlaneSet

/-- **Pointwise form of the Herglotz–Nevanlinna condition.** Write
$\mathbb C_+ = \{z \in \mathbb C : \operatorname{Im} z > 0\}$ for the upper half-plane. A function
$F : \mathbb C \to \mathbb C$ satisfies the Herglotz–Nevanlinna condition exactly when, at every
point $z$ of $\mathbb C_+$, it is complex differentiable at $z$ with
$\operatorname{Im} F(z) > 0$.

Source: introduced here, as the pointwise form of the definition in [G. Teschl, *Mathematical
Methods in Quantum Mechanics* (§3.4, p. 119)][teschl2014mathematical]. -/
theorem isHerglotzNevanlinna_iff (F : ℂ → ℂ) :
    IsHerglotzNevanlinna F ↔ ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ F z ∧ 0 < (F z).im := by
  constructor
  · rintro ⟨hd, hm⟩ z hz
    exact ⟨hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz), hm hz⟩
  · intro h
    exact ⟨fun z hz => (h z hz).1.differentiableWithinAt, fun z hz => (h z hz).2⟩

end MathlibExt.Analysis.Complex
