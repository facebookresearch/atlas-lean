/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.BetaConversion

/-!
# Consumer tests for β-conversion of intrinsically typed terms

These examples exercise `Stlc.BetaConv`: a beta step is a conversion, conversions run against
reduction too, two different redexes with a common reduct are convertible through it, and
β-conversion is reflexive, symmetric and transitive and lies inside every equivalence relation
that contains full beta reduction.
-/

@[expose] public section

open scoped CslibStlc

namespace Cslib.Languages.LambdaCalculus.Stlc

namespace BetaConversionTests

/-- The single base type used in these examples. -/
abbrev b : Ty Unit := .base ()

/-- The free variable of the context `[b]`. -/
def x : Tm [b] b := .var .zero

/-- The redex `(λ y. y) x`. -/
def idRedex : Tm [b] b := .app (.lam (.var .zero)) x

/-- The redex `(λ y. x) x`, whose bound variable `y` is unused. -/
def constRedex : Tm [b] b := .app (.lam (.var (.succ .zero))) x

/-- `(λ y. y) x` contracts to `x`. -/
example : FullBeta idRedex x := .beta _ _

/-- `(λ y. x) x` contracts to `x`. -/
example : FullBeta constRedex x := .beta _ _

/-- A beta step is a conversion. -/
example : BetaConv idRedex x := .rel _ _ (.beta _ _)

/-- Conversion runs against reduction too: `x` converts to `(λ y. x) x`. -/
example : BetaConv x constRedex := .symm _ _ (.rel _ _ (.beta _ _))

/-- The two redexes are convertible through their common reduct `x`. -/
example : BetaConv idRedex constRedex :=
  .trans _ x _ (.rel _ _ (.beta _ _)) (.symm _ _ (.rel _ _ (.beta _ _)))

/-- β-conversion is an equivalence relation on the terms of one type in one context. -/
example : Equivalence (@BetaConv Unit [b] b) := Relation.EqvGen.is_equivalence _

/-- β-conversion is contained in every equivalence relation that contains full beta reduction. -/
example {r : Tm [b] b → Tm [b] b → Prop} (hr : Equivalence r)
    (h : ∀ t u, FullBeta t u → r t u) {t u : Tm [b] b} (htu : BetaConv t u) : r t u :=
  hr.eqvGen_le h t u htu

end BetaConversionTests

end Cslib.Languages.LambdaCalculus.Stlc
