/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import MathlibExt.GroupTheory.Endotrivial.ResidualNecessity
public import MathlibExt.NumberTheory.AutomorphicForm.InducedSection

/-!
# The representation of `GL₂` induced from two diagonal characters

The principal-series representation of `GL₂(F)` attached to two characters of `Fˣ`, as the
representation coinduced from the corresponding character of the upper triangular subgroup.
-/

@[expose] public section

noncomputable section

namespace WantedExt.RepresentationTheory.GL2PrincipalSeries

open AutomorphicForm
open MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted (characterRep)

/-- **The representation of `GL₂` induced from two diagonal characters.** Let `F` be a field and
let `α β : Fˣ →* ℂˣ` be group homomorphisms. On the upper triangular subgroup `B` of `GL₂(F)`
(`AutomorphicForm.borelSubgroup F`) let `λ` be the character `λ(b) = α(b₀₀) β(b₁₁)`, the product of
`α` composed with the first diagonal entry and `β` composed with the second. This is the complex
representation of `GL₂(F)` coinduced along the inclusion `B → GL₂(F)` from the one-dimensional
representation of `λ` (`characterRep`): the space of functions `f : GL₂(F) → ℂ` with
`f(b g) = λ(b) f(g)` for all `b ∈ B` and `g ∈ GL₂(F)`, on which `GL₂(F)` acts by right translation,
`(h • f)(g) = f(g h)`.

Source: P. Etingof et al., *Introduction to representation theory*, §5.25.3, before Theorem
5.25.2, pp. 138–139 (not read; unverified). Source: A. Prasad, *Representations of GL₂(F_q) and
SL₂(F_q), and some remarks about GL_n(F_q)*, §2.3, (2.2), p. 8, and the definition preceding
Proposition 2.6, p. 9 (not read; unverified). -/
def borelInducedRep {F : Type} [Field F] (α β : Fˣ →* ℂˣ) : Rep ℂ (GL (Fin 2) F) :=
  Rep.coind (borelSubgroup F).subtype
    (characterRep ((α.comp (borelDiagFst (A := F))) * (β.comp (borelDiagSnd (A := F)))))

end WantedExt.RepresentationTheory.GL2PrincipalSeries
