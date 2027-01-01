/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Draining state-local departure queues -/

@[expose] public section
namespace DrainTest
open Finset

/-- **Prepending a letter changes the front of just one departure queue.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
letter-labelled transitions. The queues are local. Defined here. -/
def push {Q A : Type*} [DecidableEq Q] (J : Q → List A) (s : Q) (a : A) (x : Q) :=
  if x=s then a::J x else J x

/-- **A complete replay takes the front letter at each visited state and ends with empty queues.**
Its ending state is part of the observation. An empty table consumes no letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic steps. The queue semantics are local. Defined here. -/
inductive Drains {Q A : Type*} [DecidableEq Q] (M : DFA A Q) (t : Q) : (Q → List A) → Q → Prop where
  | done : Drains M t (fun _ => []) t
  | step {J} (s a) : Drains M t J (M.step s a) → Drains M t (push J s a) s

/-- **The incoming count includes every queued occurrence, regardless of row order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the target of each state-letter transition. Defined here. -/
def incoming {Q A : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (J : Q → List A) (y : Q) :=
  ∑ x,((J x).map (M.step x)).count y

private theorem addRow {Q A : Type*} [Fintype Q] [DecidableEq Q] (J : Q → List A) (s a)
    (F : Q → List A → Nat) :
    ∑ x,F x (push J s a x)=F s (a::J s)+∑ x ∈ univ.erase s,F x (J x) := by
  rw [←sum_erase_add _ _ (mem_univ s),Nat.add_comm]; simp only [push,ite_true,eq_self]
  congr 1; exact sum_congr rfl (fun x h => by simp [(mem_erase.mp h).1])

/-- **Entrance balance and a ranking of final departures exactly characterize complete replay.**
For each state in a finite state set, departures plus its terminal indicator must equal arrivals
plus its initial indicator. At an active nonterminal state, following the last queued letter
must either hit the terminal or strictly increase one common integer rank. Testing
balance alone can leave an entire closed component undrained.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic state runs. The last-exit criterion is local. Proved here. -/
theorem criterion {Q A : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (J : Q → List A)
    (s t : Q) : Drains M t J s ↔
      (∀ y,(J y).length+(if t=y then 1 else 0)=incoming M J y+(if s=y then 1 else 0)) ∧
      ∃ rank : Q → Nat,∀ x a,(J x).getLast?=some a → x≠t →
        M.step x a=t ∨ rank x < rank (M.step x a) := by
  classical
  let bal (K : Q → List A) (z : Q) := ∀ y,(K y).length+(if t=y then 1 else 0)=
    incoming M K y+(if z=y then 1 else 0)
  have inc (K z a y) :
      incoming M (push K z a) y=incoming M K y+(if M.step z a=y then 1 else 0) := by
    unfold incoming; rw [addRow K z a (fun x w => (w.map (M.step x)).count y),
      ←sum_erase_add _ (fun x => ((K x).map (M.step x)).count y) (mem_univ z)]
    simp only [List.map_cons,List.count_cons]; by_cases e : M.step z a=y <;>
      simp [e,Ne.symm,beq_iff_eq] <;> omega
  have shift (K z a) : bal (push K z a) z ↔ bal K (M.step z a) := by
    dsimp [bal]; apply forall_congr'; intro y; rw [inc]; by_cases h : y=z
    · subst y; simp [push]; split_ifs <;> omega
    · simp [push,h,Ne.symm h]
  have used (K : Q → List A) (x a) (last : (K x).getLast?=some a) :
      0 < incoming M K (M.step x a) := by
    obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp last
    have le := single_le_sum (f:=fun i => ((K i).map (M.step i)).count (M.step x a))
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [e] at le; simp only [List.map_append,List.map_singleton,List.count_append,
      List.count_singleton_self] at le; unfold incoming; omega
  let ranked (K : Q → List A) := ∃ f : Q → Nat,∀ x a,(K x).getLast?=some a → x≠t →
    M.step x a=t ∨ f x < f (M.step x a)
  have inherit (K z a) : ranked (push K z a) → ranked K := by
    rintro ⟨r,h⟩; refine ⟨r,?_⟩; intro x b m ne; apply h x b _ ne
    by_cases e : x=z
    · subst z; simp [push,List.getLast?_cons,m]
    · simpa [push,e] using m
  constructor
  · intro d; induction d with
    | done => exact ⟨by simp [incoming],fun _ => 0,by simp⟩
    | @step K z a d ih =>
      obtain ⟨ok,r,rule⟩ := ih; refine ⟨(shift ..).2 ok,?_,?_⟩
      · exact fun x => if x=z ∧ K z=[] then 0 else r x+1
      · intro x b m nt
        by_cases empty : K z=[]
        · by_cases e : x=z
          · subst x; have ab : a=b := by simpa [push,empty] using m
            subst b
            by_cases h : M.step z a=t; · exact Or.inl h
            have diff : M.step z a≠z := by
              intro same; have v := ok z; simp [empty,same,Ne.symm nt] at v
            exact Or.inr (by simp [empty,diff])
          · have old : (K x).getLast?=some b := by simpa [push,e] using m
            rcases rule x b old nt with hit|lt; · exact Or.inl hit
            by_cases terminal : M.step x b=t
            · exact Or.inl terminal
            have no : M.step x b≠z := by
              intro eq; have v := used K x b old; rw [eq] at v; have v' := ok z
              by_cases final : t=z
              · exact terminal (eq.trans final.symm)
              · simp [empty,final] at v'; omega
            exact Or.inr (by simp [e,no,lt])
        · have old : (K x).getLast?=some b := by
            by_cases e : x=z
            · subst x; cases k : K z with
              | nil => contradiction
              | cons v w => simpa [push,k,List.getLast?_cons] using m
            · simpa [push,e] using m
          simpa [empty] using rule x b old nt
  · rintro ⟨b,r⟩
    suffices build : ∀ (n : Nat) (K : Q → List A) (z : Q),(∑ x,(K x).length)=n →
        bal K z → ranked K → Drains M t K z by exact build _ J s rfl b r
    intro n; induction n using Nat.strong_induction_on with | ind n rec =>
      intro K z size ok rankedK; cases front : K z with
      | nil =>
        have stop : t=z := by have e := ok z; by_contra ne; simp [front,ne] at e
        subst z; have noIn : incoming M K t=0 := by have e := ok t; simpa [front] using e.symm
        have empty : ∀ x,K x=[] := by
          by_contra! alive; let S := univ.filter (fun x => K x≠[])
          obtain ⟨v,vm⟩ := alive
          obtain ⟨x,hx,maximal⟩ := exists_max_image S rankedK.choose ⟨v,by simp [S,vm]⟩
          have act := (mem_filter.mp hx).2; have nt : x≠t := by grind
          obtain ⟨a,last⟩ : ∃ a,(K x).getLast?=some a := by cases e : (K x).getLast? <;> simp_all
          have pos := used K x a last; rcases rankedK.choose_spec x a last nt with eq|lt
          · rw [eq,noIn] at pos; omega
          · have ne : M.step x a≠t := by intro e; simp [e,noIn] at pos
            have nz : K (M.step x a)≠[] := by
              intro e; have v := ok (M.step x a); simp [e,Ne.symm ne] at v; omega
            exact (not_lt_of_ge (maximal _ (mem_filter.mpr ⟨mem_univ _,nz⟩))) lt
        rw [show K=(fun _ => []) from funext empty]; exact .done
      | cons a tail =>
        let K' := Function.update K z tail
        have eq : push K' z a=K := by funext x; by_cases e : x=z <;> simp [push,K',e,front]
        have smaller : (∑ x,(K' x).length) < n := by
          rw [←size,←eq,addRow]; rw [←sum_erase_add _ _ (mem_univ z),List.length_cons]; omega
        apply eq ▸ Drains.step z a (rec _ smaller K' (M.step z a) rfl _ _)
        · exact (shift ..).1 (eq.symm ▸ ok)
        · exact inherit K' z a (eq.symm ▸ rankedK)

end DrainTest
