/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Modal tables of `3 × 3` prediction–observation tables

The correctness score, the unnormalized null weight and the move `σ₁` on `3 × 3`
prediction–observation tables, from Fakhry et al., "Interpreting transcriptional changes using
causal graphs: new methods and their practical utility on public networks", BMC Bioinformatics
(2016), Methods, "Model".
-/

@[expose] public section

namespace Domains.Biology.Omics.ModalTables

/-- The correctness score `t 0 0 + t 1 1 - (t 0 1 + t 1 0)` of a `3 × 3` prediction–observation
table, in `ℤ`: with rows and columns `0`, `1`, `2` read as up, down and unchanged, concordant minus
discordant signed predictions. -/
def correctnessScore3 (t : Matrix (Fin 3) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 - ((t 0 1 : ℤ) + t 1 0)

/-- The unnormalized null weight `1 / ∏_{a,b} (t a b)!` of a `3 × 3` table. -/
noncomputable def tableProb3 (t : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  1 / ∏ a : Fin 3, ∏ b : Fin 3, (Nat.factorial (t a b) : ℝ)

/-- The move `σ₁`: lower `t 1 0`, `t 0 2` and `t 2 1` by one, by natural subtraction, raise `t 0 1`,
`t 1 2` and `t 2 0` by one, and leave the other cells unchanged. -/
def sigma1 (t : Matrix (Fin 3) (Fin 3) ℕ) : Matrix (Fin 3) (Fin 3) ℕ :=
  fun a b =>
    if a = 0 ∧ b = 1 then t a b + 1
    else if a = 1 ∧ b = 0 then t a b - 1
    else if a = 0 ∧ b = 2 then t a b - 1
    else if a = 1 ∧ b = 2 then t a b + 1
    else if a = 2 ∧ b = 0 then t a b + 1
    else if a = 2 ∧ b = 1 then t a b - 1
    else t a b

end Domains.Biology.Omics.ModalTables
