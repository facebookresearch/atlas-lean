/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

/-- **Input layout of a complete read-once selector tree.**
At height one the input is a bit. Each extra level supplies a fresh routing bit and two
independent copies of the previous input layout. The parameter $d$ counts levels above
the bottom bits, so the total height is $d+1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercises 3.24–3.25, p. 87, concern read-once trees and ask about their
sizes and influence. The recursive bit layout and height convention are defined here. -/
def SelectorInput : ℕ → Type
  | 0 => Bool
  | d+1 => Bool × SelectorInput d × SelectorInput d

instance selectorInputFintype : (d : ℕ) → Fintype (SelectorInput d)
  | 0 => inferInstanceAs (Fintype Bool)
  | d+1 => let _ := selectorInputFintype d
           inferInstanceAs (Fintype (Bool × SelectorInput d × SelectorInput d))
instance selectorInputNonempty : (d : ℕ) → Nonempty (SelectorInput d)
  | 0 => ⟨false⟩
  | d+1 => let ⟨x⟩ := selectorInputNonempty d; ⟨false,x,x⟩

/-- **Read-once selector evaluation.**
At height one, return the bottom bit. At each higher node, use the routing bit to select
the left child on false and the right child on true, and return the selected child's value.
All nodes occupy distinct input positions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.25, p. 87, asks about a complete read-once tree with opposite
labels below each bottom query. The concrete selector evaluator is defined here. -/
def selectorValue : (d : ℕ) → SelectorInput d → Bool
  | 0,x => x
  | d+1,(b,x,y) => if b then selectorValue d y else selectorValue d x

/-- **Flipping one addressed bit in a complete selector tree.**
A list of branch bits addresses one node from the root, taking left for false. Flip its
bit, leaving every other node unchanged; if the address is deeper than the tree, do nothing.
The tree has $d+1$ bit levels and the empty list addresses its root.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.25, p. 87, asks for total influence of the specified read-once
tree. The node-addressed flip operation, including its out-of-range case, is defined here. -/
def selectorToggle : (d : ℕ) → List Bool → SelectorInput d → SelectorInput d
  | 0,[],b => !b
  | 0,_::_,b => b
  | _+1,[],(b,x,y) => (!b,x,y)
  | d+1,false::p,(b,x,y) => (b,selectorToggle d p x,y)
  | d+1,true::p,(b,x,y) => (b,x,selectorToggle d p y)

private lemma split3 {D : Type} [Fintype D] (f : Bool × D × D → ℝ) :
    (𝔼 x, f x) = ((𝔼 x : D, 𝔼 y : D, f (false,x,y)) + (𝔼 x : D, 𝔼 y : D, f (true,x,y)))/2 := by
  rw [← univ_product_univ,expect_product]; simp_rw [← univ_product_univ,expect_product]
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; simp [add_comm]
private lemma avg_split (d : ℕ) (f : SelectorInput (d + 1) → ℝ) :
    (𝔼 x, f x) = ((𝔼 x : SelectorInput d, 𝔼 y : SelectorInput d, f (false,x,y)) +
      (𝔼 x : SelectorInput d, 𝔼 y : SelectorInput d, f (true,x,y)))/2 :=
  split3 (D := SelectorInput d) f
private lemma balanced (d : ℕ) (b : Bool) :
    (𝔼 x : SelectorInput d, if selectorValue d x=b then (1:ℝ) else 0) = 1/2 := by
  induction d with
  | zero => change (𝔼 x : Bool, if x=b then (1:ℝ) else 0) = _
            rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; cases b <;> norm_num
  | succ d ih => rw [avg_split]; simp only [selectorValue,Bool.false_eq_true,↓reduceIte,
                   Fintype.expect_const,ih]; ring

/-- **Influence profile of a complete read-once selector tree.**
Give every node bit an independent fair value in a tree with $d+1$ bit levels. For any
address of length $j\le d$, the probability that toggling its bit changes the root's output
is $2^{-j}$ for a bottom bit ($j=d$) and $2^{-(j+1)}$ for a routing bit ($j<d$). Every
one of the $2^{d+1}-1$ node bits is therefore relevant, although each evaluation follows
just one root-to-bottom path.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.25, p. 87, asks for the total influence of a complete read-once
tree. The address-by-address influence profile in the stated layout is proved here. -/
theorem selector_tree_pivotality (d : ℕ) (path : List Bool) (valid : path.length ≤ d) :
    (𝔼 x : SelectorInput d, if selectorValue d (selectorToggle d path x) ≠ selectorValue d x
      then (1:ℝ) else 0) = (if path.length=d then (1:ℝ) else 1/2)/2^path.length := by
  induction d generalizing path with
  | zero => have e : path=[] := List.length_eq_zero_iff.mp (by omega)
            subst path; change (𝔼 x : Bool, if (!x) ≠ x then (1:ℝ) else 0) = _
            rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; norm_num
  | succ d ih =>
    rw [avg_split]; cases path with
    | nil =>
      have diff (x : SelectorInput d) :
          (𝔼 y : SelectorInput d, if selectorValue d y ≠ selectorValue d x then (1:ℝ) else 0) =
            1/2 := by simpa [Bool.eq_not] using balanced d (!(selectorValue d x))
      have rev (x : SelectorInput d) :
          (𝔼 y : SelectorInput d, if selectorValue d x ≠ selectorValue d y then (1:ℝ) else 0) =
            1/2 := by
        calc _ = 𝔼 y : SelectorInput d,
                   if selectorValue d y ≠ selectorValue d x then (1:ℝ) else 0 :=
               expect_congr rfl fun y _ => if_congr ne_comm rfl rfl
             _ = _ := diff x
      simp only [selectorToggle,selectorValue,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,List.length_nil,pow_zero,div_one,Nat.zero_ne_add_one,
        diff,rev,Fintype.expect_const]
      norm_num
    | cons b tail =>
      have never (x : SelectorInput d) :
          (if selectorValue d x ≠ selectorValue d x then (1:ℝ) else 0) = 0 := by simp
      have h := ih tail (by simpa using valid)
      cases b <;> simp only [selectorToggle,selectorValue,Bool.false_eq_true,↓reduceIte,
        never,Fintype.expect_const,h,List.length_cons,Nat.add_left_inj,pow_succ]
        <;> ring

/-- **Total influence of a complete read-once selector tree.**
Consider a complete binary selector tree with $d$ levels of routing bits above one level
of bottom bits. Give all node bits independent fair values. Summing the probability that a
flip changes the output over all nodes yields $1+d/2$. Thus every routing level contributes
one half, while the bottom level contributes one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.25, p. 87, asks for total influence but does not supply its
value. The expression $1+d/2$ in the stated height convention and its level contributions are
proved here. -/
theorem selector_total_pivotality (d : ℕ) :
    (∑ j : Fin (d + 1), ∑ p : Fin j.val → Bool, 𝔼 x : SelectorInput d,
      if selectorValue d (selectorToggle d (List.ofFn p) x) ≠ selectorValue d x
        then (1 : ℝ) else 0) = 1+(d:ℝ)/2 := by
  have level (j : Fin (d+1)) : (∑ p : Fin j.val → Bool, 𝔼 x : SelectorInput d,
      if selectorValue d (selectorToggle d (List.ofFn p) x) ≠ selectorValue d x
        then (1:ℝ) else 0) = if j.val=d then 1 else 1/2 := by
    have each (p : Fin j.val → Bool) := selector_tree_pivotality d (List.ofFn p)
      (by simp only [List.length_ofFn]; omega)
    simp_rw [each,List.length_ofFn]; simp; field_simp
  simp_rw [level]; rw [Fin.sum_univ_castSucc]
  simp [show ∀ j : Fin d, j.val ≠ d from fun j => j.isLt.ne]
  ring

end MathlibExt.Complexity
