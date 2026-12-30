/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Strict rotation traps for ordered parse costs -/

@[expose] public section
namespace RotateTrap

/-- **Four ordered leaves have five bracketings, in cyclic order of single rotations.**
Writing $A,B,C,D$ in their fixed order, these are $(((AB)C)D)$, $((A(BC))D)$,
$(A((BC)D))$, $(A(B(CD)))$, and $((AB)(CD))$, respectively.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary parses. This four-leaf representation is local. Defined here. -/
inductive Shape where | left | trap | inner | right | balanced
  deriving DecidableEq

/-- **External path cost charges each leaf its weight times its depth.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse shapes. The weighted readout is local. Defined here. -/
def cost (a b c d : Nat) : Shape → Nat
  | .left => 3*a+3*b+2*c+d | .trap => 2*a+3*b+3*c+d | .inner => a+3*b+3*c+2*d
  | .right => a+2*b+3*c+3*d | .balanced => 2*(a+b+c+d)

/-- **A strict local minimum can exceed the global comparison-tree cost by nearly one half.**
The two rotations available at the displayed middle-pair bracketing both hurt exactly
when the third weight is below the first and the first below the last. Under those
inequalities the global optimum is the cheaper of this bracketing and the balanced
one. It saves exactly the positive part of the middle-pair mass minus the last weight.
The factor three halves is approached from below by positive integer weights.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered parses. The local-trap envelope is local. Proved here. -/
theorem envelope (a b c d : Nat) :
    let C := cost a b c d
    (C .trap<C .left ∧ C .trap<C .inner ↔ c<a ∧ a<d) ∧
      (c<a ∧ a<d → let opt := min (C .trap) (C .balanced)
        (∃ s,C s=opt) ∧ (∀ s,opt≤C s) ∧ C .trap-opt=b+c-d ∧ 2*C .trap<3*opt) ∧
      ∀ M : Nat,∃ a' b' c' d' : Nat,0<a' ∧ 0<b' ∧ 0<c' ∧ 0<d' ∧
        let K := cost a' b' c' d'
        K .trap<K .left ∧ K .trap<K .inner ∧ (∀ s,K .balanced≤K s) ∧
          M<K .balanced ∧ 3*K .balanced=2*K .trap+16 := by
  intro C
  refine ⟨by dsimp [C,cost]; omega,?_,?_⟩
  · rintro ⟨lo,hi⟩ opt; refine ⟨?_,?_,?_,?_⟩
    · by_cases h : C .trap≤C .balanced
      · exact ⟨.trap,(min_eq_left h).symm⟩
      · exact ⟨.balanced,(min_eq_right (le_of_not_ge h)).symm⟩
    · intro s; cases s <;> dsimp [opt,C,cost] <;> omega
    · dsimp [opt,C,cost]; omega
    · dsimp [opt,C,cost]; omega
  · intro M; refine ⟨2,M+4,1,3,by decide,by omega,by decide,by decide,?_⟩
    dsimp [cost]; refine ⟨by omega,by omega,?_,by omega,by omega⟩
    intro s; cases s <;> dsimp only <;> omega

end RotateTrap
