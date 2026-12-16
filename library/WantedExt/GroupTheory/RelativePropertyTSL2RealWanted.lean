/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Batteries.Util.ProofWanted
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Algebra.Group.Matrix
import MathlibExt.GroupTheory.KazhdanPropertyT

/-!
# Relative property (T) for the special affine group of the real plane

Mathlib writes the translation factor first in a semidirect product. In these coordinates the
product is $(v,A)(w,B)=(v+Aw,AB)$, and `SemidirectProduct.inl` embeds the translations.
-/

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

/-- **Relative property (T) for the special affine group of the plane.** Let $G$ be the
semidirect product of $\mathrm{SL}_2(\mathbb R)$ with $\mathbb R^2$ for the standard matrix action,
with the product topology. There are a compact set $Q \subseteq G$ and $\varepsilon > 0$ such that
for every strongly continuous unitary representation $\pi$ of $G$ on a complex Hilbert space in
the universe of $G$, if some nonzero $\xi$ satisfies
$\|\pi(g)\xi-\xi\| < \varepsilon\|\xi\|$ for all $g \in Q$, then some nonzero vector is fixed by
all translations in $\mathbb R^2$.

Source: [D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
subgroups* (pp. 63–65) (not read; unverified)][kazhdan1967connection].

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*
(Chapter 1, Corollary 1.4.13) (not read; unverified)][bekka2008kazhdan]. -/
theorem_wanted relativePropertyT_sl2Real_semidirect_plane :
    let φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* MulAut (Multiplicative (Fin 2 → ℝ)) :=
      { toFun := fun A => AddEquiv.toMultiplicative A.toLin'.toAddEquiv
        map_one' := by rw [map_one]; rfl
        map_mul' := by intro A B; rw [map_mul]; rfl }
    let G := SemidirectProduct _ _ φ
    letI : TopologicalSpace G := TopologicalSpace.induced SemidirectProduct.equivProd inferInstance
    ∃ (Q : Set G) (ε : ℝ), IsCompact Q ∧ 0 < ε ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : Representation ℂ G E),
        (∀ (g : G) (ξ : E), ‖π g ξ‖ = ‖ξ‖) →
        (∀ ξ : E, Continuous fun g => π g ξ) →
        (∃ ξ : E, IsQEInvariantVector π Q ε ξ) →
        ∃ η : E, η ≠ 0 ∧ ∀ v : Fin 2 → ℝ, π (SemidirectProduct.inl (.ofAdd v)) η = η

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
