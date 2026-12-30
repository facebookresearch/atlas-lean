/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive
public import Mathlib.Logic.Relation

/-!
# Call-by-value termination for iso-recursive types
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive

/-- A term `e` terminates if and only if it reaches a value in finitely many call-by-value
steps, possibly zero.

Source: D. Dreyer, A. Ahmed, and L. Birkedal, "Logical Step-Indexed Logical Relations",
Logical Methods in Computer Science 7(2:16), 2011, doi:10.2168/LMCS-7(2:16)2011, Section 4.2,
notation for evaluation to a value, p. 12; Section 4.6, proof of Theorem 4.23, p. 19. -/
def Terminates (e : Tm) : Prop := ∃ v, Relation.ReflTransGen Step e v ∧ Value v

end Cslib.Languages.LambdaCalculus.IsoRecursive
