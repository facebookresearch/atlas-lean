/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnificationWithCommutativeOperatorsDefs

/-! # Tests for the definitions of UNIFICATION WITH COMMUTATIVE OPERATORS -/

namespace MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators

open Cslib.Unification
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : UnificationWithCommutativeOperatorsInstance) :
    unificationWithCommutativeOperatorsDec (bitEncode i) = true ↔
      WellFormed i ∧ UnificationWithCommutativeOperatorsFeasible i := by
  simp [unificationWithCommutativeOperatorsDec, bitDecode_bitEncode]

-- A lone continuation bit is a truncated instance encoding.
example : unificationWithCommutativeOperatorsDec [true] = false := by
  have h : bitDecode (α := UnificationWithCommutativeOperatorsInstance) [true] = none := rfl
  simp [unificationWithCommutativeOperatorsDec, h]

-- The expressions `x + 0`, `x + x` and `0 + 1` with the variable `x` and the constants `0`, `1`.
private def x0 : Term (Fin 2) := .node (.var 0) (.const 0)
private def xx : Term (Fin 2) := .node (.var 0) (.var 0)
private def zeroOne : Term (Fin 2) := .node (.const 0) (.const 1)

example : tokens x0 = [(2, 0), (0, 0), (1, 0)] := rfl
example : tokens xx = [(2, 0), (0, 0), (0, 0)] := rfl
example : tokens zeroOne = [(2, 0), (1, 0), (1, 1)] := rfl

-- `x + 0` and `0 + 1` are unified by `x ↦ 1`, but only modulo commutativity.
example : unificationWithCommutativeOperatorsDec (bitEncode
    ((1, 2, [(tokens x0, tokens zeroOne)]) : UnificationWithCommutativeOperatorsInstance)) =
      true := by
  have hp : Pairs (1, 2, [(tokens x0, tokens zeroOne)]) [(x0, zeroOne)] := rfl
  exact (accepts_encoding _).mpr ⟨⟨⟨_, hp⟩, by decide⟩, _, hp, fun _ => .const 1,
    fun _ _ => rfl, List.forall_mem_singleton.mpr (.swap (.refl _) (.refl _))⟩

example (I : Subst (Fin 2)) : x0.subst I ≠ zeroOne.subst I := by
  simp [x0, zeroOne]

private theorem tokens_xx {t : Term (Fin 2)} (h : tokens t = tokens xx) : t = xx := by
  rcases t with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;> simp_all [tokens, xx]

private theorem tokens_zeroOne {t : Term (Fin 2)} (h : tokens t = tokens zeroOne) :
    t = zeroOne := by
  rcases t with _ | _ | ⟨_ | c | _, _ | d | _⟩ <;> simp [tokens, zeroOne] at h ⊢
  omega

-- `x + x` and `0 + 1` have no unifier: `x` cannot be both `0` and `1`.
example : unificationWithCommutativeOperatorsDec (bitEncode
    ((1, 2, [(tokens xx, tokens zeroOne)]) : UnificationWithCommutativeOperatorsInstance)) =
      false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, es, hp, I, -, hI⟩
  obtain ⟨⟨s, t⟩, rfl, he⟩ := List.map_eq_singleton_iff.mp hp
  obtain ⟨hs, ht⟩ := Prod.ext_iff.mp he
  have h := hI _ (List.mem_singleton_self _)
  rw [tokens_xx hs, tokens_zeroOne ht] at h
  simp only [xx, zeroOne, Term.subst_node, Term.subst_var, Term.subst_const] at h
  generalize I 0 = x at h
  rcases h with _ | ⟨h, k⟩ | ⟨h, k⟩ <;> cases h <;> cases k

-- Without constants there is no variable-free expression, so a variable makes the instance
-- unsolvable even when there is no equation. Without variables the empty instance is solvable.
example : unificationWithCommutativeOperatorsDec (bitEncode
    ((1, 0, []) : UnificationWithCommutativeOperatorsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, -, -, I, hI, -⟩
  have h : ∀ t : Term (Fin 0), t.vars ≠ ∅ := by
    intro t
    induction t with
    | var => simp [Term.vars]
    | const c => exact c.elim0
    | node l r hl _ => exact fun h => hl (Finset.union_eq_empty.mp h).1
  exact h _ (hI 0 Nat.one_pos)

example : unificationWithCommutativeOperatorsDec (bitEncode
    ((0, 0, []) : UnificationWithCommutativeOperatorsInstance)) = true :=
  (accepts_encoding _).mpr ⟨⟨⟨[], rfl⟩, by simp⟩, [], rfl, .var, by simp, by simp⟩

-- A missing operand and a variable out of range make an instance malformed.
example : ¬ WellFormed (1, 2, [([(2, 0), (1, 0)], [(1, 0)])]) := by
  rintro ⟨⟨es, hp⟩, -⟩
  obtain ⟨⟨s, t⟩, rfl, he⟩ := List.map_eq_singleton_iff.mp hp
  have hs := (Prod.ext_iff.mp he).1
  have pos (t : Term (Fin 2)) : tokens t ≠ [] := by cases t <;> simp [tokens]
  cases s with
  | node l r =>
    simp only [tokens, List.cons.injEq, true_and] at hs
    rcases List.append_eq_singleton_iff.mp hs with ⟨h, -⟩ | ⟨-, h⟩ <;> exact pos _ h
  | _ => simp [tokens] at hs

example : ¬ WellFormed (1, 2, [([(0, 1)], [(1, 0)])]) := fun h =>
  absurd (h.2 _ (List.mem_singleton_self _) (0, 1) (by simp) rfl) (by decide)

end MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators
