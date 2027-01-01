/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.DefinedFunctionSymbol

/-! # Tests for the language and theory of an extension by a defined function symbol -/

namespace Cslib.Logic.FOL.DefinedFunctionSymbol.Tests

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} (T : L.Theory) (ψ : L.Formula (Fin 3))

-- The defining axiom belongs to the extended theory.
example : definingAxiom ψ ∈ extendedTheory T ψ := Or.inr rfl

-- Every axiom of `T`, carried into the extended language, belongs to the extended theory.
example (σ : L.Sentence) (h : σ ∈ T) : LHom.sumInl.onSentence σ ∈ extendedTheory T ψ :=
  Or.inl ⟨σ, h, rfl⟩

-- The new symbol has the stated arity.
example : (extendedLanguage L 2).Functions 2 := newFunction L 2

end Cslib.Logic.FOL.DefinedFunctionSymbol.Tests
