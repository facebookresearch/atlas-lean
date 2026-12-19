/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Brackets obeying the Leibniz rule, and commutators

A map `B : A → A → A` on an associative ring that obeys the Leibniz rule in each argument
satisfies `B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂` for all
`u₁ v₁ u₂ v₂ : A`: expanding `B (u₁ * u₂) (v₁ * v₂)` by the two rules in either order gives two
sums with two terms in common, and cancelling them leaves the identity. Neither an identity
element of `A` nor the additivity of `B` is used.

## Main results

- `MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz`: the identity for any such map on
  a ring that need not have an identity element.
- `WantedExt.Physics.dirac_quantum_poissonBracket_identity`: the identity for a bilinear map on
  an algebra over a commutative ring, Dirac's identity for quantum Poisson brackets.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Leibniz brackets and commutators.** Let $A$ be an associative ring, not necessarily with
an identity element, and let $B : A \times A \to A$ be any map such that
$B(xy, z) = B(x, z)\,y + x\,B(y, z)$ and $B(x, yz) = B(x, y)\,z + y\,B(x, z)$ for all
$x, y, z \in A$. Then for all $u_1, v_1, u_2, v_2 \in A$,
$B(u_1, v_1)\,(u_2 v_2 - v_2 u_2) = (u_1 v_1 - v_1 u_1)\,B(u_2, v_2)$.

Source: derived here. -/
theorem mul_commutator_eq_commutator_mul_of_leibniz {A : Type*} [NonUnitalRing A]
    (B : A → A → A) (hLeft : ∀ x y z : A, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z : A, B x (y * z) = B x y * z + y * B x z) (u₁ v₁ u₂ v₂ : A) :
    B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂ := by
  -- Expand `B (u₁ * u₂) (v₁ * v₂)` by the right rule and then the left one, and the other way.
  have h₁ := hRight (u₁ * u₂) v₁ v₂
  rw [hLeft u₁ u₂ v₁, hLeft u₁ u₂ v₂] at h₁
  have h₂ := hLeft u₁ u₂ (v₁ * v₂)
  rw [hRight u₁ v₁ v₂, hRight u₂ v₁ v₂] at h₂
  rw [← sub_eq_zero]
  convert sub_eq_zero.mpr (h₁.symm.trans h₂) using 1
  noncomm_ring

end MetaMathlibExt

namespace WantedExt.Physics

/-- Let `A` be an associative algebra with identity over a commutative ring `R` and let
`B : A → A → A` be an `R`-bilinear map that satisfies the Leibniz rule in each argument,
`B (x * y) z = B x z * y + x * B y z` and `B x (y * z) = B x y * z + y * B x z` for all `x y z`.
Then for all `u₁ v₁ u₂ v₂ : A`,
`B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂`.

Sources: C. Martín González, J. Repka and J. Sánchez-Ortega, *Automorphisms, σ-biderivations and
σ-commuting maps of triangular algebras*, arXiv:1312.3980v2, Lemma 5.11(i) with `σ` the identity,
credited there to Brešar and Benković. The original, P. A. M. Dirac, *The fundamental equations of
quantum mechanics*, Proceedings of the Royal Society of London A 109 (1925), 642–653, is cited for
attribution only and was not consulted. -/
theorem dirac_quantum_poissonBracket_identity {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : A →ₗ[R] A →ₗ[R] A)
    (hLeft : ∀ x y z : A, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z : A, B x (y * z) = B x y * z + y * B x z) :
    ∀ u₁ v₁ u₂ v₂ : A, B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂ :=
  MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz (fun x y => B x y) hLeft hRight

end WantedExt.Physics
