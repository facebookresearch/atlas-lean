/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# Arithmetic formula trees

An arithmetic formula is a finite tree whose leaves carry variables or constants and whose internal
nodes apply one of the four field operations to two ordered subformulas. A formula is
division-free when it has no division node.

## Main definitions

* `Cslib.Complexity.Algebraic.ArithmeticFormula`: arithmetic formulas.
* `Cslib.Complexity.Algebraic.ArithmeticFormula.IsDivisionFree`: division-free formulas.
-/

public section

universe u v

namespace Cslib.Complexity.Algebraic

/-- **Arithmetic formula.** An arithmetic formula with constants from $F$ in the indeterminates
$X$ is a finite tree: a leaf carries a variable from $X$ or a constant from $F$, and an internal
node joins two formulas, in left-to-right order, under one of the operations $+$, $-$, $\times$
or $/$, the left operand coming first in a difference or quotient. The root gives the output.
Each use of an input or a subformula occupies its own position in the tree.

Source: introduced here for any type $F$ of constants and any type $X$ of indeterminates. The
repository page of this definition defines it for a field $F$ and a finite set $X$, crediting
[L. Alcock et al., *Arithmetic Expression Construction* (§§1–1.1, Figure 1 and §2.1, lines
192–198)][alcock2020expressions] for the ordered operations and repeated inputs in a formula, and
[R. Andrews and A. Wigderson, *Constant-Depth Arithmetic Circuits for Linear Algebra Problems*
(§2.2.1, Definitions 2.1–2.2)][andrews2024constantdepth] for the variable and scalar inputs and
the binary gates, whose gate list omits subtraction (not read; unverified). -/
inductive ArithmeticFormula (F : Type u) (X : Type v) where
  /-- A leaf carrying the variable `x`. -/
  | var (x : X)
  /-- A leaf carrying the constant `c`. -/
  | const (c : F)
  /-- The sum of two formulas. -/
  | add (f g : ArithmeticFormula F X)
  /-- The difference of two formulas, the left one minus the right one. -/
  | sub (f g : ArithmeticFormula F X)
  /-- The product of two formulas. -/
  | mul (f g : ArithmeticFormula F X)
  /-- The quotient of two formulas, the left one divided by the right one. -/
  | div (f g : ArithmeticFormula F X)

namespace ArithmeticFormula

variable {F : Type u} {X : Type v}

/-- **Division-free formula.** An arithmetic formula is division-free if it has no node for the
operation $/$. Whether a division can be evaluated is a question about evaluation, not about the
shape of the tree.

Source: introduced here for any type $F$ of constants and any type $X$ of indeterminates, as the
repository page of arithmetic formula trees defines it for a field $F$ and a finite set $X$ of
indeterminates. -/
def IsDivisionFree : ArithmeticFormula F X → Prop
  | var _ => True
  | const _ => True
  | add f g => f.IsDivisionFree ∧ g.IsDivisionFree
  | sub f g => f.IsDivisionFree ∧ g.IsDivisionFree
  | mul f g => f.IsDivisionFree ∧ g.IsDivisionFree
  | div _ _ => False

end ArithmeticFormula

end Cslib.Complexity.Algebraic
