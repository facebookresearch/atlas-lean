/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.DefinedRelationSymbol

/-! # Tests for the language and theory of an extension by a defined relation symbol -/

namespace DefinedRelationSymbolTests

open FirstOrder FirstOrder.Language FirstOrder.Language.DefinedRelationSymbol

variable {L : Language.{0, 0}} (T : L.Theory) (ψ : L.Formula (Fin 2))

-- The defining axiom belongs to the extended theory.
example : definingAxiom ψ ∈ extendedTheory T ψ := Or.inr rfl

-- Every axiom of `T`, carried into the extended language, belongs to the extended theory.
example (σ : L.Sentence) (h : σ ∈ T) : LHom.sumInl.onSentence σ ∈ extendedTheory T ψ :=
  Or.inl ⟨σ, h, rfl⟩

-- The new symbol has the stated arity.
example : (extendedLanguage L 2).Relations 2 := newRelation L 2

end DefinedRelationSymbolTests
