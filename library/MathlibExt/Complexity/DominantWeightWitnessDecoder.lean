/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Lex
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Greedy recovery of superincreasing subset witnesses -/

@[expose] public section
namespace DominantWeights

/-- **Each listed weight strictly dominates the sum of every later weight.**
Weights are natural numbers in descending significance order. The strict inequality also
excludes zero entries, so no invisible bit can create an alternative witness.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.3, p. 204, and §6.4, Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This restriction
isolates a uniquely decodable case of the indexed subset problem. -/
def Dominates : List Nat → Prop
  | [] => True | a::xs => xs.sum<a ∧ Dominates xs

/-- **Read a mask as a subset witness of exactly the same length as the input list.**
False skips the current index, true includes it. Mismatched lengths are rejected rather
than silently truncating the witness.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.3, p. 204, and §6.4, Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This models the
book's indexed include-or-skip choices. -/
def amount : List Nat → List Bool → Option Nat
  | [],[] => some 0 | a::xs,b::bs => (amount xs bs).map (fun t => (if b then a else 0)+t)
  | _,_ => none

/-- **Reconstruct a subset witness by comparing the residual target with the leading weight.**
Retain the bit if the residual covers this weight; otherwise skip it. Accept at the end
only for a zero residual, so a gap between two representable sums need not have a witness.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.3, p. 204, and §6.4, Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the greedy
decoder under the stated strict dominance assumption. -/
def decode : List Nat → Nat → Option (List Bool)
  | [],n => if n=0 then some [] else none
  | a::xs,n => if a ≤ n then (decode xs (n-a)).map (true::·) else (decode xs n).map (false::·)

/-- **Greedy decoding is exact and mask order agrees with numerical order.**
For a dominant weight list, decoding a target returns a mask exactly when it is a valid
witness of that sum. Distinct witnesses therefore cannot collide. Among masks of the
correct length, numerical strict inequality is equivalent to lexicographic strict order
with false preceding true, since no suffix can compensate for the first differing bit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, Example 6.3.3, p. 204, and §6.4, Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives
general nondeterministic subset-sum verification. The greedy inverse and ordering law are
proved here only for strictly dominant inputs. -/
theorem inverse (xs : List Nat) (dom : Dominates xs) :
    (∀ n bs, decode xs n=some bs ↔ amount xs bs=some n) ∧
    ∀ b c m n, amount xs b=some m → amount xs c=some n →
      (m<n ↔ List.Lex (fun a b : Bool => a=false ∧ b=true) b c) := by
  have cap (ys : List Nat) (bs : List Bool) (n : Nat) (h : amount ys bs=some n) : n ≤ ys.sum := by
    induction ys generalizing bs n with
    | nil => cases bs <;> simp_all [amount]
    | cons a ys ih => cases bs with
      | nil => simp [amount] at h
      | cons b bs => cases g : amount ys bs with
        | none => simp [amount,g] at h
        | some t => have := ih _ _ g; cases b <;> simp_all [amount] <;> omega
  induction xs with
  | nil => constructor
           · intro n bs; cases bs <;> by_cases e : n=0 <;> simp_all [amount,decode]; omega
           · intro b c m n h j; cases b <;> cases c <;> simp_all [amount]
  | cons a xs ih =>
    obtain ⟨big,ok⟩ := dom; obtain ⟨inv,ord⟩ := ih ok
    constructor
    · intro n bs; cases bs with
      | nil => by_cases h : a≤n <;> simp [amount,decode,h]
      | cons b bs =>
        cases g : amount xs bs with
        | none => cases b <;> by_cases e : a≤n <;> simp [amount,decode,e,inv,g]
        | some t => have := cap _ _ _ g
                    cases b <;> by_cases e : a≤n <;> simp [amount,decode,e,inv,g] <;> omega
    · intro b c m n h j; cases b with
      | nil => simp [amount] at h
      | cons x b => cases c with
        | nil => simp [amount] at j
        | cons y c =>
          obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp j
          have sb := cap _ _ _ hs; have tb := cap _ _ _ ht; have o := ord _ _ _ _ hs ht
          have lex : List.Lex (fun a b : Bool => a=false ∧ b=true) (x::b) (y::c) ↔
              (x=false ∧ y=true) ∨ (x=y ∧ List.Lex (fun a b : Bool => a=false ∧ b=true) b c) := by
            constructor
            · intro h; cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl,h⟩
            · rintro (h|⟨rfl,h⟩)
              · exact .rel h
              · exact .cons h
          rw [lex,←o]; cases x <;> cases y <;> simp <;> omega

end DominantWeights
