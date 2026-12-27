/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions

/-! # An explicit first-return expression from a three-state system -/

@[expose] public section

namespace ThreeStateReturn

open scoped Computability

/-- **Three-state return automaton.**
Read $a$ as false and $b$ as true. From state zero, $a$ stays put and $b$ goes to the final
state two. From one, $a$ resets to zero and $b$ stays put. From two, $a$ goes to one and $b$
resets to zero. Only two accepts, so the empty word is rejected from the initial state zero.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.2, three-state example and its state equations, pp. 65–66. We encode
the two letters as Booleans and retain the three labelled initial-state choices. -/
def machine : DFA Bool (Fin 3) where
  step q b := if q = 0 then (if b then 2 else 0) else if q = 1 then (if b then 1 else 0)
    else (if b then 0 else 1)
  start := 0
  accept := {2}

/-- **The regular expression for returns followed by a final exit.**
With letters $a$ and $b$ encoded by false and true, a return block is $a$, $bb$, or $bab^*a$.
Take any finite sequence of such blocks (possibly none), then one final $b$. The star inside
the third block allows zero copies of $b$ between the two occurrences of $a$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.2, p. 66, final displayed expression in the worked elimination example.
Here it is an element of the native regular-expression syntax. -/
def expression : RegularExpression Bool :=
  let a := RegularExpression.char false
  let b := RegularExpression.char true
  (a + b*b + b*a*b.star*a).star*b

private abbrev atom (b : Bool) : Language Bool := {[b]}
private abbrev L (q : Fin 3) := machine.acceptsFrom q

private theorem leading {w : List Bool} {b : Bool} {X : Language Bool} :
    w ∈ atom b * X ↔ ∃ v ∈ X, b :: v = w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain rfl : u = [b] := hu
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨[b], rfl, v, hv, rfl⟩

private theorem decompose (q : Fin 3) : L q = atom false * L (machine.step q false) +
    atom true * L (machine.step q true) + (if q = 2 then 1 else 0) := by
  apply Language.ext
  intro w
  simp only [Language.mem_add, leading]
  cases w with
  | nil => by_cases h : q = 2 <;> simp [DFA.mem_acceptsFrom, machine, h, Language.mem_one]
  | cons b w =>
    cases b <;> by_cases h : q = 2 <;>
      simp [DFA.mem_acceptsFrom, machine, h, Language.mem_one]

/-- **Solutions for states zero and one, and the equation for state two.**
Let $X_i$ be the suffix language accepted starting at state $i$ of the binary automaton, with
$a$ false and $b$ true. Starting at zero accepts exactly the return-block expression. Starting
at one requires $b^*a$ before that language. Starting at two allows the empty suffix, or an
$a$ followed by $X_1$, or a $b$ followed by $X_0$. These are equalities on all finite words.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.8.2, pp. 65–66, displayed three-state equations and their solution by
Lemma 2.8.2. We prove the equalities in the DFA and regular-expression language semantics. -/
theorem residual_solution : machine.accepts = expression.matches' ∧
    machine.acceptsFrom 1 = (RegularExpression.char true).star.matches' *
      (RegularExpression.char false).matches' * expression.matches' ∧
    machine.acceptsFrom 2 = 1 + (RegularExpression.char false).matches' * machine.acceptsFrom 1 +
      (RegularExpression.char true).matches' * machine.acceptsFrom 0 := by
  let A := atom false
  let B := atom true
  have h₀ : L 0 = A * L 0 + B * L 2 := by simpa [machine] using decompose 0
  have h₁ : L 1 = B * L 1 + A * L 0 := by simpa [machine, A, B, sup_comm] using decompose 1
  have h₂ : L 2 = 1 + A * L 1 + B * L 0 := by
    simpa [machine, A, B, sup_comm, sup_left_comm, sup_assoc] using decompose 2
  have hB : [] ∉ B := fun h => nomatch (show [] = [true] from h)
  have h₁' := (Language.self_eq_mul_add_iff hB).mp h₁
  have hr : L 0 = (A + B*B + B*A*B∗*A) * L 0 + B := by
    calc L 0 = A * L 0 + B * (1 + A * (B∗ * (A * L 0)) + B * L 0) := by
           conv_lhs => rw [h₀, h₂, h₁']
         _ = _ := by simp only [add_mul, mul_add, mul_one, mul_assoc]; ac_rfl
  have hn : [] ∉ A + B*B + B*A*B∗*A := by
    have notRight {X Y : Language Bool} (hy : [] ∉ Y) : [] ∉ X * Y := by
      rintro ⟨u, _, v, hv, he⟩
      exact hy ((List.append_eq_nil_iff.mp he).2 ▸ hv)
    have ha : [] ∉ A := fun h => nomatch (show [] = [false] from h)
    have hb : [] ∉ B := fun h => nomatch (show [] = [true] from h)
    simp only [Language.mem_add]
    exact fun h => h.elim (fun h₁ => h₁.elim ha (notRight hb)) (notRight ha)
  have hr' := (Language.self_eq_mul_add_iff hn).mp hr
  have he : L 0 = expression.matches' := by
    simpa [expression, RegularExpression.matches'_add, RegularExpression.matches'_mul,
      RegularExpression.matches'_star, RegularExpression.matches'_char, A, B, atom] using hr'
  refine ⟨he, ?_, ?_⟩
  · rw [← he, RegularExpression.matches'_star, RegularExpression.matches'_char,
      RegularExpression.matches'_char, mul_assoc]
    exact h₁'
  · simpa only [RegularExpression.matches'_char] using h₂

end ThreeStateReturn
