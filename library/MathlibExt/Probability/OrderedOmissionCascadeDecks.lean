/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Higher omission effects in ordered affine updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, p. 226. Vadhan compares stages of a hybrid argument. Here dropping selected scalar updates
gives a higher-order change in the final response.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderedOmissionCascadeDecks
open Finset

/-- **Alternating effect of omitting marked scalar updates.**
A gate $i$ sends a real register $x$ to $a_i x+b_i$. An unmarked gate runs
once. At a marked gate subtract the downstream value when it is omitted
from the downstream value when it runs. An empty stream returns the current
register. Thus every marked subset contributes with the inclusion-exclusion
sign, including the all-omitted run.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, p. 226. Vadhan changes one stage at a time in a hybrid comparison. This model compares
all deletions of marked affine updates with alternating signs. -/
def mixed {I : Type*} (a b : I → ℝ) : List (I × Bool) → ℝ → ℝ
  | [], x => x
  | (i,false)::l, x => mixed a b l (a i*x+b i)
  | (i,true)::l, x => mixed a b l (a i*x+b i)-mixed a b l x

private def slope {I : Type*} (a : I → ℝ) (l : List (I × Bool)) : ℝ :=
  (l.map fun s ↦ if s.2 then a s.1-1 else a s.1).prod
private theorem slopeLaw {I : Type*} (a b : I → ℝ) (l : List (I × Bool)) (x y : ℝ) :
    mixed a b l x-mixed a b l y=slope a l*(x-y) := by
  induction l generalizing x y with
  | nil => simp [mixed,slope]
  | cons z l ih =>
    obtain ⟨i,f⟩ := z; cases f
    · simp only [mixed,slope,List.map_cons,List.prod_cons,ite_false,Bool.false_eq_true] at *
      rw [ih]; ring
    · simp only [mixed,slope,List.map_cons,List.prod_cons,ite_true] at *
      linear_combination ih (a i*x+b i) (a i*y+b i)-ih x y

/-- **After the earliest omitted gate only centered slopes enter its mixed effect.**
For nonzero slopes different from one take the register after the common
unaffected prefix, the first marked gate, and any downstream marked or
unmarked list. The mixed effect equals that first gate's single-omission
effect times $q_j=1-1/a_j$ for each downstream mark. For a finite nonempty
mask of distinct labels in two injective orders, use the same indexed slopes $q_i$ and
singleton effects $D_i$ in both orders. Normalize each singleton effect to $D_i/q_i$.
If each reversed pair gives the same normalized pair reading (the earlier score), the
complete mask reading agrees too, even if its earliest label changes. Gates and registers
may be signed; no probability normalization is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, p. 226. Vadhan bounds changes along an ordered hybrid. Here signed higher interactions,
rather than a sum of absolute one-stage bounds, can be reconstructed from pairs. -/
theorem reconstruct {I : Type*} (a b : I → ℝ) (live : ∀ i, a i ≠ 0 ∧ a i ≠ 1) :
    let q := fun i ↦ 1-1/a i
    (∀ l : List (I × Bool),∀ i x,mixed a b ((i,true)::l) x=
      mixed a b ((i,true)::l.map (fun z ↦ (z.1,false))) x *
        (l.map fun z ↦ if z.2 then q z.1 else 1).prod) ∧
      ∀ (S : Finset I) (r R : I → ℕ) (D : I → ℝ),Function.Injective r → Function.Injective R →
        (∀ i∈S,∀ j∈S,r i<r j → R j<R i → D i*q j=D j*q i) →
        ∀ i∈S,∀ j∈S,(∀ k∈S,r i≤r k) → (∀ k∈S,R j≤R k) →
          (D i/q i)*(∏ k∈S,q k)=(D j/q j)*(∏ k∈S,q k) := by
  intro q
  have nz i : q i≠0 := by
    dsimp [q]
    intro h
    apply (live i).2
    field_simp [(live i).1] at h
    linarith only [h]
  have factor (l : List (I × Bool)) : slope a l=slope a (l.map fun z ↦ (z.1,false))*
      (l.map fun z ↦ if z.2 then q z.1 else 1).prod := by
    induction l with
    | nil => simp [slope]
    | cons z l ih =>
      obtain ⟨i,f⟩ := z; have e : a i*q i=a i-1 := by dsimp [q]; field_simp [(live i).1]
      cases f <;> simp only
          [slope,List.map_cons,List.prod_cons,ite_true,Bool.false_eq_true,ite_false,one_mul] at *
      · linear_combination a i*ih
      · rw [ih,←e]; ring
  constructor
  · intro l i x; simp only [mixed,slopeLaw,factor l]; ring
  · intro S r R D ir iR pair i hi j hj l h
    by_cases e : i=j
    · rw [e]
    have a := lt_of_le_of_ne (l j hj) (ir.ne e)
    have b := lt_of_le_of_ne (h i hi) (iR.ne (Ne.symm e))
    rw [(div_eq_div_iff (nz i) (nz j)).mpr (pair i hi j hj a b)]

end MathlibExt.Probability.OrderedOmissionCascadeDecks
