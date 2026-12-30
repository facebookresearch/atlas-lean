/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusSignature
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for signatures of μ-calculus formulas

The formula `μX. (◇X ∧ μY. Y)` has two μ-binders, the outer one first; two equal μ-subformulas
at different positions are two occurrences; a formula without μ-binders has exactly one
signature; and signatures compare lexicographically.
-/

open Cslib.Modal.MuCalculus Cslib.Modal.MuCalculus.MuFormula

namespace MuCalculusSignatureTests

/-- The formula `μX. (◇X ∧ μY. Y)`, with de Bruijn variables. -/
def outerInner : MuFormula ℕ := .mu (.and (.dia (.var 0)) (.mu (.var 0)))

-- Its two μ-binders, the outer one at the root and the inner one at position `[0, 1]`.
example : muBinders outerInner = [([], outerInner), ([0, 1], .mu (.var 0))] := rfl

-- The inner binder is the subformula at position `[0, 1]`.
example : subformulaAt outerInner [0, 1] = some (.mu (.var 0)) := rfl

-- The position `[1]` leads to no subformula: a `μ` has only the argument index `0`.
example : subformulaAt outerInner [1] = none := rfl

-- Two equal μ-subformulas at different positions are two occurrences.
example : muBinders (.and (.mu (.var 0)) (.mu (.var 0)) : MuFormula ℕ) =
    [([0], .mu (.var 0)), ([1], .mu (.var 0))] := rfl

-- A formula without μ-binders has exactly one signature, the empty tuple.
example (σ τ : Signature.{0, 0} (.nu (.box (.var 0)) : MuFormula ℕ)) : σ = τ :=
  funext fun i => i.elim0

-- Signatures of `μX. (◇X ∧ μY. Y)` compare lexicographically: `(0, 5) < (1, 0)`.
example : (toLex ![(0 : Ordinal.{0}), 5] : Signature.{0, 0} outerInner) < toLex ![1, 0] := by
  refine ⟨⟨0, by decide⟩, fun j hj => absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero _), ?_⟩
  change (0 : Ordinal.{0}) < 1
  exact zero_lt_one

end MuCalculusSignatureTests
