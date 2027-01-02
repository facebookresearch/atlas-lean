/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
public import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Regression clients for the shared polynomial-time kit

Toy algorithms proved polynomial-time from the shared kit modules alone, without a machine:

* the length of a list computed by a left fold (`polyFoldl`, with the accumulator bounded by the
  size toolkit);
* $2^{|l|}$ computed by doubling $|l|$ times (`polyIterate`);
* maps, universal tests and indexing on lists, halving and parity;
* the decision problem of bit strings that decode to a list and a threshold the list's length
  reaches, written with a `match` on `bitDecode`, placed in `P` through `mem_P_of_decode`.

The instance checks confirm that nested products and lists of naturals and Booleans are
polynomial-time decodable.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity

namespace Cslib.Complexity.PolyTimeKit.Tests

example : Decodable (ℕ × List (ℕ × ℕ) × ℕ) := inferInstance

example : Decodable (List (List (ℕ × Bool)) × List (ℕ × Bool)) := inferInstance

/-! ### A left fold -/

/-- The length of a list of natural numbers, by a left fold. -/
def foldCount (l : List ℕ) : ℕ := l.foldl (fun acc _ => acc + 1) 0

private theorem foldl_succ (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc _ => acc + 1) a = a + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, List.length_cons]; omega

theorem foldCount_eq (l : List ℕ) : foldCount l = l.length := by
  simp [foldCount]

theorem isPolyTime_foldCount : IsPolyTime foldCount :=
  polyFoldl (c := fun _ : List ℕ => false) (l := fun l => l) (init := fun _ => 0)
    (f := fun t : Bool × ℕ × ℕ => t.2.1 + 1) (isPolyTime_const false) isPolyTime_id
    (isPolyTime_const 0) (polyAddNat (polyFst (polySnd isPolyTime_id)) (isPolyTime_const 1))
    Polynomial.X (fun l j _ => by
      change (bitEncode ((l.take j).foldl (fun acc _ => acc + 1) 0)).length ≤
        Polynomial.eval (bitEncode l).length Polynomial.X
      rw [foldl_succ, Nat.zero_add, BinaryNatEncoding.length_bitEncode, Polynomial.eval_X]
      have h1 := size_le_self (l.take j).length
      have h2 : (l.take j).length ≤ l.length := List.length_take_le' j l
      have h3 := length_le_length_bitEncode l
      omega)

/-! ### A bounded loop -/

/-- $2^{|l|}$ for a list of Booleans $l$, by doubling $|l|$ times. -/
def powTwoLength (l : List Bool) : ℕ := (fun s => s + s)^[l.length] 1

private theorem iterate_double (j : ℕ) : (fun s : ℕ => s + s)^[j] 1 = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ]; omega

theorem powTwoLength_eq (l : List Bool) : powTwoLength l = 2 ^ l.length :=
  iterate_double l.length

theorem isPolyTime_powTwoLength : IsPolyTime powTwoLength :=
  polyIterate (ctx := fun _ : List Bool => false) (init := fun _ => 1) (k := List.length)
    (step := fun t : Bool × ℕ => t.2 + t.2) (isPolyTime_const false) (isPolyTime_const 1)
    (polyListLength isPolyTime_id) (polyAddNat (polySnd isPolyTime_id) (polySnd isPolyTime_id))
    Polynomial.X (fun l => by simpa using length_le_length_bitEncode l) (Polynomial.X + 1)
    (fun l j hj => by
      change (bitEncode ((fun s : ℕ => s + s)^[j] 1)).length ≤
        Polynomial.eval (bitEncode l).length (Polynomial.X + 1)
      rw [iterate_double, BinaryNatEncoding.length_bitEncode, Nat.size_pow]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have := length_le_length_bitEncode l
      omega)

/-! ### List combinators, halving and parity -/

example : IsPolyTime fun l : List ℕ => l.map fun b => b / 2 + b % 2 :=
  polyListMap (c := fun _ : List ℕ => false) (l := fun l => l)
    (g := fun t : Bool × ℕ => t.2 / 2 + t.2 % 2) (isPolyTime_const false) isPolyTime_id
    (polyAddNat (polyDiv2Nat (polySnd isPolyTime_id)) (polyMod2Nat (polySnd isPolyTime_id)))

example : IsPolyTime fun x : List ℕ × ℕ => x.1.all fun b => decide (b < x.2) :=
  polyListAll (c := fun x : List ℕ × ℕ => x.2) (l := fun x => x.1)
    (g := fun t : ℕ × ℕ => decide (t.2 < t.1)) (polySnd isPolyTime_id) (polyFst isPolyTime_id)
    (polyLtNat (polySnd isPolyTime_id) (polyFst isPolyTime_id))

example : IsPolyTime fun x : List ℕ × ℕ => x.1.getD x.2 0 + (x.1 ++ x.1).length :=
  polyAddNat (polyListGetD (polyFst isPolyTime_id) (polySnd isPolyTime_id) (isPolyTime_const 0))
    (polyListLength (polyListAppend (polyFst isPolyTime_id) (polyFst isPolyTime_id)))

/-! ### Decoding, then deciding -/

/-- Whether the length of a list reaches a threshold. -/
def countReaches (x : List ℕ × ℕ) : Bool := decide (x.2 ≤ foldCount x.1)

theorem isPolyTime_countReaches : IsPolyTime countReaches :=
  polyLeNat (polySnd isPolyTime_id)
    (IsPolyTime.comp (g := foldCount) (polyFst isPolyTime_id) isPolyTime_foldCount)

/-- The language of bit strings that decode to a list and a threshold the list's length
reaches. -/
def countReachesDec : DecisionProblem := fun x =>
  match bitDecode (α := List ℕ × ℕ) x with
  | some i => countReaches i
  | none => false

theorem countReachesDec_mem_P : countReachesDec ∈ P :=
  mem_P_of_decode isPolyTime_countReaches fun x => by
    unfold countReachesDec
    cases bitDecode (α := List ℕ × ℕ) x <;> rfl

end Cslib.Complexity.PolyTimeKit.Tests

end
