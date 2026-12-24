/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language

/-!
# Flat regular languages
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability

/-- **Flat regular languages for negated containment.** A language over a finite alphabet is flat
if it is a finite union of expressions of the form $w_0 v_1^* w_1 \cdots v_k^* w_k$, with all
$w_j$ and $v_j$ fixed words and $k$ allowed to differ between expressions. Each star permits any
number of copies of its word, including zero. A component with $k = 0$ is a singleton, and the
empty union gives the empty language. A regular language is non-flat if it has no such expression.

Source: [V. Havlena, M. Hečko, L. Holík and O. Lengál, *Negated string containment is decidable*
(§2, Languages, equation (1))][havlena2025negatedcontainment] (not read; unverified). -/
def IsFlat {α : Type*} [Finite α] (L : Language α) : Prop :=
  ∃ terms : List (List α × List (List α × List α)),
    L = (terms.map fun (initial, blocks) ↦
      {initial} * (blocks.map fun (v, w) ↦ ({v} : Language α)∗ * {w}).prod).sum

end Cslib.Language
