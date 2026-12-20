/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialGraphDesign
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.PolynomialGraphDesign Finset

namespace CSLibExtTest.Computability.Complexity.PolynomialGraphDesign

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Intersection histogram for quadratic graphs on four nodes.** Over five elements take
all coefficient triples and evaluate at $0,1,2,3$. For any reference polynomial, including
zero, the 125 blocks split by overlap $0,1,2,3,4$ into counts $52,48,24,0,1$. Tables for
all other blocks together require exactly 244 entries, excluding the 16-entry self table.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.4, pp. 234–235, uses design intersections for lookup tables;
the quadratic example and these exact counts are computed here. -/
public theorem quadratic_histogram (c : Fin 3 → ZMod 5) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let x (i : Fin 4) := (i.val : ZMod 5)
    let B := block x (a := 3)
    (∀ j : Fin 5, (univ.filter fun d ↦ (B c ∩ B d).card = j.val).card =
      (![52,48,24,0,1] : Fin 5 → ℕ) j) ∧ (∑ d ∈ univ.erase c, 2 ^ (B c ∩ B d).card) = 244 := by
  intro _ x B
  have hx : Function.Injective x := fun i j ↦
    (by decide : ∀ i j : Fin 4, (i.val : ZMod 5) = j.val → i = j) i j
  constructor
  · intro j
    have h := distribution x hx c j.val
    change (((univ.filter fun d ↦ (B c ∩ B d).card = j.val).card : ℕ) : ℤ) = _ at h
    rw [ZMod.card] at h
    have val : (∑ r ∈ range (4+1), (Nat.choose 4 r : ℤ) * (5:ℤ) ^ (3-r) *
        ((-1 : ℤ) ^ (r-j.val) * r.choose j.val)) = (![52,48,24,0,1] : Fin 5 → ℕ) j := by
      fin_cases j <;> decide +kernel
    exact_mod_cast h.trans val
  · have h := (advice x hx c).1
    change (∑ d ∈ univ.erase c, 2 ^ (B c ∩ B d).card) + 2 ^ 4 = _ at h
    rw [ZMod.card, show (∑ i ∈ range (4+1), (4 : ℕ).choose i * 5^(3-i)) = 260 by decide] at h
    omega

-- Outside the injective design range, full overlap need not be a unique message. Here
-- five distinct coefficient triples agree with the zero polynomial on both selected nodes.
example (x : Fin 2 → ZMod 5) (hx : Function.Injective x) :
    (univ.filter fun d : Fin 3 → ZMod 5 ↦ (block x (0 : Fin 3 → ZMod 5) ∩ block x d).card = 2).card
      = 5 := by
  have h := distribution x hx (0 : Fin 3 → ZMod 5) 2
  rw [ZMod.card] at h
  exact_mod_cast h.trans (by decide : (∑ i ∈ range (2+1), (Nat.choose 2 i : ℤ) * (5 : ℤ) ^ (3-i) *
    ((-1 : ℤ) ^ (i-2) * i.choose 2)) = 5)

end CSLibExtTest.Computability.Complexity.PolynomialGraphDesign
