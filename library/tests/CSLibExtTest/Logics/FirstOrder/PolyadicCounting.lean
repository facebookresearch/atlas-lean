/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PolyadicCounting

open Cslib.Logic.PolyadicCounting

private def predModel (p : ℕ) (x : Fin 3) : Bool := if p = 0 then x < 2 else x = 1
private def topF : Formula := .neg .bot
private def taut (i : ℕ) : Formula := .equal i i

-- The diagonal contains all three equal pairs, including repeated entries. The six off-diagonal
-- pairs outnumber the three singleton tuples, but not conversely.
example : (Formula.ge 2 (.equal 0 1) 1 topF).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 2 (.neg (.equal 0 1)) 1 topF).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 1 topF 2 (.neg (.equal 0 1))).eval predModel (fun _ ↦ 0) = false := by decide

-- With two bound indices, index 2 still denotes the old free variable. The same quantified
-- expression changes truth when only that outer assignment changes.
private def outer : Formula := .ge 2 (.conj (.pred 0 2) (.equal 0 1)) 1 topF
example : outer.eval predModel (fun _ ↦ 1) = true := by decide
example : outer.eval predModel (fun _ ↦ 2) = false := by decide
example : outer.Scoped 1 ∧ ¬ outer.Scoped 0 := by simp [outer, topF, Formula.Scoped]

-- Under binders of different widths the same free variable has different indices. Its value
-- is deliberately different from every other free coordinate.
private def unequalOuter : Formula := .ge 1 (.pred 0 1) 2 (.equal 0 1)
private def rho : ℕ → Fin 3 := fun i ↦ if i = 0 then 1 else 2
example : (prepend (k := 1) (fun _ ↦ (0 : Fin 3)) rho 1,
    prepend (k := 2) (fun _ ↦ (0 : Fin 3)) rho 2) = (1, 1) := by decide
example : outer.eval predModel rho = true := by decide
example : unequalOuter.eval predModel rho = true := by decide
example : (Formula.ge 1 topF 2 (.pred 0 2)).eval predModel rho = false := by decide

-- Under one binder, indices 1 and 2 refer to different outer variables: `rho 0 = 1`
-- and `rho 1 = 2`. No tuple satisfies their equality; collapsing them counts all three.
example : (Formula.ge 1 (.equal 1 2) 1 topF).eval predModel rho = false := by decide

-- In the existential body index 1 denotes the first tuple coordinate, not the old free
-- assignment or the existential witness. Exactly two tuple entries satisfy predicate 0.
private def nested : Formula := .ex (.conj (.equal 0 1) (.pred 0 1))
example : tupleCount 3 1 (fun u ↦ nested.eval predModel (prepend u rho)) = 2 := by decide
example : (Formula.ge 1 nested 1 (.pred 1 0)).eval predModel rho = true := by decide
-- A proper nonempty predicate has an existential witness, but is not universally true.
example : (Formula.ex (.pred 0 0)).eval predModel rho = true := by decide
example : (Formula.neg (.ex (.neg (.pred 0 0)))).eval predModel rho = false := by decide

-- The always-true *open* equality is not a member of the language of valid sentences.
example : (taut 0).code ∉ finiteValidCodes := by
  rw [finiteValidCodes, Formula.code_injective.mem_set_image]
  intro h
  exact (Nat.not_lt_zero 0) h.1.1
example : topF.code ∈ finiteValidCodes := by
  exact Formula.code_injective.mem_set_image.mpr ⟨trivial, fun _ _ _ ↦ rfl⟩
example : Formula.bot.code ∉ finiteValidCodes := by
  rw [finiteValidCodes, Formula.code_injective.mem_set_image]
  intro h
  exact Bool.noConfusion (h.2 0 (fun _ _ ↦ false) (fun _ ↦ 0))

-- With one nullary tuple there is one witness to a true formula and none to a false one.
example : tupleCount 3 0 (fun _ ↦ true) = 1 := by decide
example : tupleCount 3 0 (fun _ ↦ false) = 0 := by decide

-- In the source's example, counting P(x)∧Q(x) over (x,y) gives 3*1, whereas counting
-- P(x)∧Q(y) over (x,y) gives 2*1. The reverse comparison is false.
private def same : Formula := .conj (.pred 0 0) (.pred 1 0)
private def split : Formula := .conj (.pred 0 0) (.pred 1 1)
example : (Formula.ge 2 same 2 split).eval predModel (fun _ ↦ 0) = true := by decide
example : (Formula.ge 2 split 2 same).eval predModel (fun _ ↦ 0) = false := by decide

example : (Formula.ex (taut 0)).code ∈ finiteSatCodes := by
  apply Formula.code_injective.mem_set_image.mpr
  exact ⟨0, fun _ _ ↦ false, fun _ ↦ 0, by decide⟩

example : Formula.bot.code ∉ finiteSatCodes := by
  rw [finiteSatCodes, Formula.code_injective.mem_set_image]
  rintro ⟨_, _, _, h⟩
  cases h
