/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The state complexity of depth-capped typed brackets -/

@[expose] public section
namespace CapBracket
open Finset

/-- **The cap checker stores the pending opening labels in stack order or enters a sink.**
A true tag opens, a false tag closes. Mismatching closes, closing an empty stack, and
opening a full stack all lead irreversibly to rejection. Only the empty stack accepts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, balanced parentheses, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
balanced parentheses. The typed bounded stack is local. Defined here. -/
def checker (A : Type*) [DecidableEq A] (d : Nat) : DFA (A × Bool) (Option (List A)) where
  start := some []
  accept := {some []}
  step
    | none,_ => none
    | some s,(a,true) => if s.length<d then some (a::s) else none
    | some [],(_,false) => none
    | some (b::s),(a,false) => if a=b then some s else none

/-- **The stack inventory contains all label strings no longer than the nesting cap.**
The failed state is not included in this inventory.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, balanced parentheses, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the nesting model. Defined here. -/
private def inventory (A : Type*) [Fintype A] [DecidableEq A] : Nat → Finset (List A)
  | 0 => {[]}
  | d+1 => insert [] (((univ : Finset A) ×ˢ inventory A d).image (fun p => p.1::p.2))

/-- **The minimum complete-DFA size is one plus the number of pending stacks through the cap.**
With a nonempty finite alphabet of bracket kinds, each stack string of length at most
$d$ gives a reachable residual; a separate reachable state rejects every suffix. A
closing word tests exactly one pending stack. The bound is attained and applies to
any complete deterministic recognizer of the same word language, including cap zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, balanced parentheses, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
balanced parentheses. The depth cap and state-count law are local. Proved here. -/
theorem minimum (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (d : Nat) :
    let L := (checker A d).accepts; let N := 1+∑ j ∈ range (d+1),(Fintype.card A)^j
    (∃ M : DFA (A × Bool) (Fin N),M.accepts=L) ∧
      ∀ {Q : Type*} [Fintype Q] (M : DFA (A × Bool) Q),M.accepts=L → N≤Fintype.card Q := by
  classical
  intro L N
  have mem (k s) : s ∈ inventory A k ↔ s.length≤k := by
    induction k generalizing s with
    | zero => simp [inventory]
    | succ k ih => cases s <;> simp [inventory,mem_image,Prod.exists,ih]
  have size (k) : (inventory A k).card=∑ j ∈ range (k+1),(Fintype.card A)^j := by
    induction k with
    | zero => simp [inventory]
    | succ k ih =>
      have inj : Function.Injective (fun p : A × List A => p.1::p.2) := by
        rintro ⟨a,s⟩ ⟨b,t⟩ e; simpa using e
      rw [inventory,card_insert_of_notMem (by simp),card_image_of_injective _ inj,
        card_product,card_univ,ih]
      rw [sum_range_succ' (fun j => (Fintype.card A)^j) (k+1),pow_zero,mul_sum]
      simp only [pow_succ']
  let K := insert none ((inventory A d).image some)
  let B := checker A d
  have valid (s) : some s ∈ K ↔ s.length≤d := by simp [K,mem]
  have cardinal : Fintype.card K=N := by
    simp [K,N,card_image_of_injective _ (Option.some_injective _),size,Nat.add_comm]
  have closed (s : K) (b : A × Bool) : B.step s.val b ∈ K := by
    obtain ⟨v,vm⟩ := s; obtain ⟨a,b⟩ := b; cases v with
    | none => simp [B,checker,K]
    | some v =>
      have lim := (valid v).1 vm; cases b with
      | false => cases v with
        | nil => exact mem_insert_self ..
        | cons h v => by_cases e : a=h
                      · change (if a=h then some v else none) ∈ K
                        rw [ite_eq_left e]; exact (valid v).2 (by simp at lim; omega)
                      · change (if a=h then some v else none) ∈ K
                        rw [ite_eq_right e]; exact mem_insert_self ..
      | true => change (if v.length<d then some (a::v) else none) ∈ K
                split_ifs with h; · exact (valid _).2 (by simp; omega)
                exact mem_insert_self ..
  let C : DFA (A × Bool) K :=
    ⟨fun s b => ⟨_,closed s b⟩,⟨some [],(valid _).2 (by simp)⟩,{s | s.val=some []}⟩
  have lift (s : K) (u) : (C.evalFrom s u).val=B.evalFrom s.val u := by
    induction u generalizing s with | nil => rfl | cons a u ih => exact ih (C.step s a)
  have e := Fintype.equivFinOfCardEq cardinal
  refine ⟨⟨C.reindex e,?_⟩,?_⟩
  · rw [DFA.accepts_reindex]; ext u
    change (C.evalFrom C.start u).val=some [] ↔ B.evalFrom B.start u=some []
    rw [lift]; rfl
  · intro Q _ M eq
    let openW (s : List A) := s.reverse.map (fun a => (a,true))
    let closeW (s : List A) := s.map (fun a => (a,false))
    have sink (u) : B.evalFrom none u=none := by
      induction u with | nil => rfl | cons b u ih => exact ih
    have op (s : List A) (le : s.length≤d) : B.eval (openW s)=some s := by
      induction s with
      | nil => rfl
      | cons a s ih =>
        have h : s.length<d := by simpa using le
        change B.eval ((a::s).reverse.map _)=_; rw [List.reverse_cons,List.map_append]
        change B.eval (openW s++[(a,true)])=_; rw [DFA.eval_append_singleton,ih (by omega)]
        simp [B,checker,h]
    have cl (s t : List A) : B.evalFrom (some t) (closeW s)=some [] ↔ t=s := by
      induction s generalizing t with
      | nil => simp [closeW]
      | cons a s ih =>
        change B.evalFrom (B.step (some t) (a,false)) (closeW s)=_ ↔ _
        cases t with
        | nil => change B.evalFrom none _=_ ↔ _; simp [sink]
        | cons b t => change B.evalFrom (if a=b then some t else none) _=_ ↔ _
                      by_cases e : a=b <;> simp [e,sink,ih,eq_comm]
    let entry (v : K) := match v.val with
      | none => [(Classical.choice (inferInstance : Nonempty A),false)] | some s => openW s
    have arrived (v : K) : B.eval (entry v)=v.val := by
      obtain ⟨y,h⟩ := v; cases y with | none => rfl | some s => exact op s ((valid _).1 h)
    have test (v : K) (s : List A) : entry v++closeW s ∈ M.accepts ↔ v.val=some s := by
      rw [eq]; change B.eval (entry v++closeW s)=some [] ↔ _
      rw [DFA.eval,DFA.evalFrom_of_append]; change B.evalFrom (B.eval (entry v)) _=_ ↔ _
      rw [arrived]; cases v.val with
      | none => simp [sink]
      | some t => simpa using cl s t
    have inj : Function.Injective (fun v : K => M.eval (entry v)) := by
      intro x y h; have same (s) : x.val=some s ↔ y.val=some s := by
        rw [←test,←test]; simp only [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append]
        change M.evalFrom (M.eval (entry x)) _ ∈ _ ↔ M.evalFrom (M.eval (entry y)) _ ∈ _
        change M.eval (entry x)=M.eval (entry y) at h; rw [h]
      apply Subtype.ext; cases ex : x.val with
      | none => cases ey : y.val with | none => rfl | some s => have := (same s).2 ey; simp_all
      | some s => exact ((same s).1 ex).symm
    rw [←cardinal]; exact Fintype.card_le_of_injective _ inj

end CapBracket
