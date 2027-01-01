/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The free group on a set is unique up to a unique isomorphism

Any group with the universal property of the free group on a set is uniquely isomorphic to the
free group, by the isomorphism compatible with the canonical maps.
-/

@[expose] public section

namespace MathlibExt.GroupTheory

universe u

/-- **The free group on a set is unique up to a unique isomorphism.** Let $X$ be a type and let
$F'$ be a group with a map $\iota' : X \to F'$ satisfying the universal property of the free
group: every map $f : X \to G$ into a group $G$ extends along $\iota'$ to exactly one group
homomorphism $\varphi : F' \to G$ with $\varphi \circ \iota' = f$. Then there is exactly one
group isomorphism $\alpha : F(X) \to F'$ with $\alpha \circ \iota = \iota'$, where
$\iota = \mathrm{FreeGroup.of}$ is Mathlib's canonical map. All types are in one universe,
as in Mathlib's `IsFreeGroup.ofUniqueLift`.

This is a corollary of Mathlib's `FreeGroupBasis.ofUniqueLift` and `FreeGroup.ext_hom`.

Sources: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), Chapter 2, Remark 2.4
(p. 34), https://www.jmilne.org/math/CourseNotes/GT.pdf; Clara Löh, *Geometric Group Theory*,
lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022),
Proposition 1.2.6 and the paragraph after its proof (pp. 19-20),
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
theorem freeGroup_unique_up_to_unique_isomorphism
    {X : Type u} {F' : Type u} [Group F'] (ι' : X → F')
    (huniv : ∀ {G : Type u} [Group G] (f : X → G),
      ∃! φ : F' →* G, ∀ x, φ (ι' x) = f x) :
    ∃! α : FreeGroup X ≃* F', ∀ x, α (FreeGroup.of x) = ι' x := by
  let b := FreeGroupBasis.ofUniqueLift X ι' huniv
  have hb : ∀ x, b.repr.symm (FreeGroup.of x) = ι' x := fun _ => FreeGroup.lift_apply_of
  refine ⟨b.repr.symm, hb, fun β hβ => ?_⟩
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro x
  exact (hβ x).trans (hb x).symm

end MathlibExt.GroupTheory
