/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at
`64f762ebca3ea88dae6d9b87fbebc3aa068ba1b8`.
Original formalization by Adam Kiezun (@akiezun).
-/

module

public import CSLibExt.Computability.Languages.Congruences.Syntactic
public import Cslib.Computability.Languages.SyntacticMonoid

/-!
# Syntactic monoids and CSLib's canonical quotient

At universe zero, the extension's syntactic congruence is the one supplied by
CSLib v4.36.0, and its quotient is identified with CSLib's syntactic monoid.
This module connects their public APIs without introducing a third congruence or
narrowing the extension's universe-polymorphic core. The upstream API in this
release fixes the alphabet to `Type`.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type}

/-- **The syntactic congruence is the Myhill congruence.**
For a language $L$ over an alphabet $\Sigma$, the syntactic congruence of $L$, which relates words
$x$
and $y$ when $uxv \in L \iff uyv \in L$ for all words $u$ and $v$, coincides with the Myhill
congruence
of $L$ on the free monoid $\Sigma^*$. -/
theorem syntacticCon_eq_cslib (L : _root_.Language α) :
    syntacticCon L = (_root_.Language.MyhillCongruence L).toCon := by
  ext x y
  refine ⟨fun h w z ↦ ?_, fun h u v ↦ ?_⟩
  · simpa using h (FreeMonoid.ofList w) (FreeMonoid.ofList z)
  · simpa using h u.toList v.toList

/-- **The syntactic monoid as the quotient by the Myhill congruence.**
The syntactic monoid of a language $L$ is isomorphic, as a monoid, to the quotient of the free
monoid by
the Myhill congruence of $L$, by an isomorphism that sends the class of every word to the class of
the
same word. -/
def SyntacticMonoid.toCslib (L : _root_.Language α) :
    SyntacticMonoid L ≃* _root_.Language.SyntacticMonoid L :=
  Con.congr (MulEquiv.refl _) (syntacticCon_eq_cslib L)

/-- **The isomorphism with the Myhill quotient preserves word classes.**
The isomorphism from the syntactic monoid of $L$ to the quotient by the Myhill congruence of $L$
sends
the class of each word $w$ to the class of $w$. -/
@[simp]
theorem SyntacticMonoid.toCslib_mk (L : _root_.Language α) (w : FreeMonoid α) :
    SyntacticMonoid.toCslib L (w : SyntacticMonoid L) =
      (w : _root_.Language.SyntacticMonoid L) :=
  rfl

/-- **The inverse isomorphism preserves word classes.**
The inverse of the isomorphism from the syntactic monoid of $L$ to the quotient by the Myhill
congruence
of $L$ sends the class of each word $w$ back to the class of $w$ in the syntactic monoid. -/
@[simp]
theorem SyntacticMonoid.toCslib_symm_mk (L : _root_.Language α) (w : FreeMonoid α) :
    (SyntacticMonoid.toCslib L).symm (w : _root_.Language.SyntacticMonoid L) =
      (w : SyntacticMonoid L) :=
  rfl

end Cslib.Language
