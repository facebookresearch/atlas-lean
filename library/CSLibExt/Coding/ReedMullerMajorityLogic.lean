/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Majority-logic decoding on the binary cube -/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

/-- **Binary Reed–Muller majority-logic decoder.** Given a table $w$ on the binary $m$-cube
(points indexed by their sets of nonzero coordinates) and order $r$, initialize all squarefree
monomial coefficients to zero. For $t=r,r-1,\ldots,0$, subtract the evaluation of the previously
computed coefficients from $w$. For each coordinate set $S$ of size $t$, take the parity of
this residual on each face obtained by fixing the coordinates outside $S$. Assign the coefficient
of $S$ the majority of these parities, using zero for a tie. Return the table of coefficients.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §13.2.1, Algorithm 13.2.1, p. 280, for $r<m$; the definition for all $r$ is this file's. -/
def majorityLogicDecode {m : ℕ} (r : ℕ) (w : Finset (Fin m) → ZMod 2) :
    Finset (Fin m) → ZMod 2 :=
  let layer (a : Finset (Fin m) → ZMod 2) (t : ℕ) (S : Finset (Fin m)) :=
    if S.card = t then
      let residual := fun X ↦ w X - ∑ A ∈ X.powerset, a A
      let faces := Sᶜ.powerset
      let ones := faces.filter fun b ↦ (∑ u ∈ S.powerset, residual (u ∪ b)) = 1
      if faces.card < 2 * ones.card then 1 else 0
    else a S
  (List.range (r + 1)).reverse.foldl layer (fun _ ↦ 0)

end Cslib.CodingTheory.ReedMuller
