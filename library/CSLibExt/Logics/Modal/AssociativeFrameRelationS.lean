/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic

/-!
# The relation S of a ternary frame

For a frame with one ternary relation $R$, written output first as $Rxyz$, the page's relation
$S$ holds of $x$ and $y$ when $y$ is an input of $x$, directly
($Rxay$ or $Rxya$) or as the right input of the left input of $x$ ($Rx(ay)b$, that is
$\exists z\,(Rxzb \wedge Rzay)$). It is `AssociativeModalLogic.Frame.relS`, stated with the
output-first relation `AssociativeModalLogic.Frame.rel` of a frame. The page considers
associative frames (`AssociativeModalLogic.Frame.IsAssociative`), but the definition uses no
property of the relation, so it is given for every frame.
-/

@[expose] public section

namespace AssociativeModalLogic.Frame

variable {X : Type*}

/-- **The relation S of an associative frame.** Let $(X, R)$ be a frame: a set $X$ with a ternary
relation $R \subseteq X^3$, written $Rxyz$ with the output $x$ first. For $x, y \in X$, write
$xSy$, or $Sxy$, when there are $a, b \in X$ such that $Rxay$, or $Rxya$, or $Rx(ay)b$, where
$Rx(ay)b$ means that there is $z \in X$ with $Rxzb$ and $Rzay$. The point $b$ enters only the
third alternative; for the first two any $b$ will do, for instance $b = x$. The page takes
$(X, R)$ to be associative (for all $x, a, b, c \in X$, there is $y$ with $Rxyc$ and $Ryab$ if
and only if there is $z$ with $Rxaz$ and $Rzbc$), but the definition does not use associativity,
so it is stated for every frame.

Source: [S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics* (Section 2, Definition 2.4, p. 4; Section 4, Remark 4.2 and its footnote 8,
p. 14)][knudstorp2026diamonds] (not read; unverified). -/
def relS (F : Frame X) (x y : X) : Prop :=
  ∃ a b, rel F x a y ∨ rel F x y a ∨ ∃ z, rel F x z b ∧ rel F z a y

end AssociativeModalLogic.Frame
