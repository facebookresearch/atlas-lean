/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Basic

/-!
# The relational language of a family of arities

`FirstOrder.Language.ofArity` is the first-order language with one relation symbol for each name,
of the given arity, and no function symbols.
-/

@[expose] public section

namespace FirstOrder.Language

/-- **Relational language of a family of arities.** For a type $R$ of relation names and an arity
$a(r) \in \{0, 1, 2, \dots\}$ for each name $r$, the first-order language whose $n$-ary relation
symbols are the names of arity $n$, for every $n$, and which has no function symbols.

Source: introduced here. -/
def ofArity {R : Type*} (arity : R → ℕ) : Language where
  Functions _ := Empty
  Relations n := {r : R // arity r = n}

end FirstOrder.Language
