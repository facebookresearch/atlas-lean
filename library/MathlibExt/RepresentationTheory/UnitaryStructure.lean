/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Basic

/-!
# Unitary finite-dimensional representations

A unitary structure on a complex representation of a group is a positive definite Hermitian form
on its space that the group leaves invariant. This file defines unitary structures on
finite-dimensional representations.

## Main definitions

* `Representation.IsUnitaryStructure`: a form `B : V → V → ℂ` is a unitary structure on a
  representation `ρ` of a group on the finite-dimensional complex vector space `V`.

## Implementation notes

* The form is a function `V → V → ℂ`, as in Mathlib's `InnerProductSpace.Core`, and `IsLinearMap`
  states its linearity in the first argument. That is the convention of the source; Mathlib's inner
  products are linear in the second argument, so they are the forms `fun v w => B w v`.
* No inner product on `V` is fixed beforehand, so that several unitary structures on one
  representation can be compared. `StronglyContinuousUnitaryRepresentation` is the notion for a
  group with a topology that acts on a given Hilbert space.

## References

* E. Kowalski, *Representation theory*, version of 17 February 2017, §1.3(14), p. 8;
  Definition 3.4.1 and Remark 3.4.2(1), p. 112.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- **Unitary finite-dimensional representation.** Let $\rho$ be a representation of a group $G$
on a complex vector space $V$, and let $B$ be a function that assigns a complex number $B(v, w)$
to each pair of vectors $v, w \in V$. Then $B$ is a *unitary structure* on $\rho$, and $\rho$
together with $B$ is a *unitary finite-dimensional representation* of $G$, when

* $V$ is finite-dimensional;
* $B$ is linear in its first argument: $v \mapsto B(v, w)$ is a linear map for every $w \in V$;
* $B$ is Hermitian: $\overline{B(w, v)} = B(v, w)$ for all $v, w \in V$, so that $B$ is antilinear
  in its second argument;
* $B$ is positive definite: $B(v, v)$ is a positive real number for every $v \ne 0$ in $V$;
* $B$ is invariant under $G$: $B(\rho(g) v, \rho(g) w) = B(v, w)$ for all $g \in G$ and
  $v, w \in V$.

The space $V$ may be zero, and $G$ may be infinite.

Source: E. Kowalski, *Representation theory*, version of 17 February 2017, §1.3(14), p. 8, for
positive definite Hermitian forms, linear in the first variable, and Definition 3.4.1 and
Remark 3.4.2(1), p. 112, for unitary representations, with the discrete topology for an abstract
group. -/
structure IsUnitaryStructure (ρ : Representation ℂ G V) (B : V → V → ℂ) : Prop where
  /-- The space of the representation is finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ V
  /-- The form is linear in its first argument. -/
  isLinearMap_left (w : V) : IsLinearMap ℂ fun v => B v w
  /-- The form is Hermitian. -/
  conj_symm (v w : V) : conj (B w v) = B v w
  /-- The form is positive definite. -/
  pos_of_ne_zero (v : V) (hv : v ≠ 0) : 0 < B v v
  /-- The form is invariant under the group. -/
  invariant (g : G) (v w : V) : B (ρ g v) (ρ g w) = B v w

end Representation
