/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Fault counts at prescribed endpoints of reversible state runs -/

@[expose] public section
namespace RunFault
universe u
open Finset

/-- **A history lists the observed successor at each clock, latest observation first.**
The starting state is supplied separately. No correctness is built into the history.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the sequence of states in a deterministic run. Defined here. -/
abbrev Hist (Q : Type u) : Nat → Type u | 0 => PUnit | n+1 => Q × Hist Q n

/-- **The domain consists of every state history of the given length.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives a
finite state set. Defined here. -/
@[instance_reducible] def domain (Q : Type*) [Fintype Q] : (n : Nat) → Fintype (Hist Q n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => letI := domain Q n; inferInstanceAs (Fintype (Q × Hist Q n))

/-- **Checking a reported history returns its endpoint and the number of inconsistent steps.**
A letter is a permutation of the state set. The word is written latest letter first,
so its head prescribes the final transition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
letter transitions. Defined here. -/
def check {Q : Type*} [DecidableEq Q] (start : Q) : (s : List (Equiv.Perm Q)) →
    Hist Q s.length → Q × Nat
  | [],_ => (start,0)
  | a::s,(y,h) =>
    let p := check start s h
    (y,p.2+if y=a p.1 then 0 else 1)

/-- **Two counters distinguish returning to the prescribed endpoint from any specified other one.**
Write $q$ for the finite state population, $n$ for the clocks and $k$ for the faults.
If $(g,b)$ are the counts for $(n,k+1)$ and $(u,v)$ for $(n,k)$, the counts for
$(n+1,k+1)$ are $(g+(q-1)v,b+u+\max(q-2,0)v)$ when $q>0$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the finite-state run model. Defined here. -/
def pair (q : Nat) : Nat → Nat → Nat × Nat
  | 0,k => (if k=0 then 1 else 0,0)
  | n+1,0 => pair q n 0
  | n+1,k+1 =>
    let p := pair q n (k+1); let r := pair q n k
    (p.1+(q-1)*r.2,p.2+r.1+(q-2)*r.2)

/-- **Every wrong endpoint has the same exact fault spectrum, independent of the letters.**
On a finite state set, fix the start, the list of permutation transitions and the exact
fault count. The fault-free endpoint has the first count; each other has the second. A fault
chooses any state except the prescribed successor. This counts histories, not distinct
words. A one-state machine has no possible fault; a comparison with a wrong endpoint in
that case makes no assertion of its existence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic runs. Proved here. -/
theorem spectrum {Q : Type*} [Fintype Q] [DecidableEq Q] (s : List (Equiv.Perm Q)) (x y : Q)
    (k : Nat) : let _ := domain Q s.length
    let endState := s.foldr (fun a q => a q) x
    (univ.filter (fun h : Hist Q s.length => check x s h=(y,k))).card=
      if y=endState then (pair (Fintype.card Q) s.length k).1 else
        (pair (Fintype.card Q) s.length k).2 := by
  classical
  intro _ endState
  let domain' (n : Nat) := domain Q n
  let count (s : List (Equiv.Perm Q)) (y : Q) (k : Nat) :=
    (univ.filter (fun h : Hist Q s.length => check x s h=(y,k))).card
  change count s y k=_; dsimp only [endState]
  have recur (a : Equiv.Perm Q) (v : List (Equiv.Perm Q)) (y : Q) (k : Nat) :
      count (a::v) y k=
        ∑ z : Q,if y=a z then count v z k else if k=0 then 0 else count v z (k-1) := by
    unfold count; rw [card_filter]; change (∑ p : Q × Hist Q v.length,_) = _
    rw [Fintype.sum_prod_type]; have single (b : Q) (ne : b≠y) :
        (∑ h : Hist Q v.length,if check x (a::v) (b,h)=(y,k) then 1 else 0)=0 := by simp [check,ne]
    rw [sum_eq_single y (fun b _ ne => single b ne) (by simp)]
    simp only [check,Prod.mk.injEq,eq_self,true_and]
    rw [←sum_fiberwise univ (fun h : Hist Q v.length => (check x v h).1)]; apply sum_congr rfl
    intro z _; by_cases e : y=a z
    · rw [ite_eq_left e,card_filter]; rw [sum_filter]
      apply sum_congr rfl; intro h _; split_ifs <;> grind
    · rw [ite_eq_right e]; cases k with
      | zero => apply sum_eq_zero; intro h m; have := (mem_filter.mp m).2; simp_all
      | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,card_filter]
                  rw [sum_filter]
                  apply sum_congr rfl; intro h _; split_ifs <;> grind
  induction s generalizing y k with
  | nil => by_cases eq : y=x
           · subst y; cases k <;> simp [count,check,pair,Hist]
           · cases k <;> simp [count,check,pair,Hist,eq,Ne.symm eq]
  | cons a v ih =>
    let c := v.foldr (fun p q => p q) x; let b := a.symm y
    have inv (z : Q) : y=a z ↔ z=b := by simp [b,eq_comm,Equiv.eq_symm_apply]
    rw [recur]; cases k with
    | zero => simp only [inv,ite_true,eq_self,sum_ite_eq',mem_univ,ih,
                List.foldr_cons,List.length_cons,pair]
              by_cases eq : b=c <;> simp_all [b,c,Equiv.symm_apply_eq]
    | succ k =>
      simp only [inv,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,ih,
        List.foldr_cons,List.length_cons,pair]
      let P := pair (Fintype.card Q) v.length (k+1); let R := pair (Fintype.card Q) v.length k
      change (∑ z : Q,if z=b then (if z=c then P.1 else P.2) else if z=c then R.1 else R.2)=_
      change _=if c=b then P.1+(Fintype.card Q-1)*R.2 else P.2+R.1+(Fintype.card Q-2)*R.2
      rw [←add_sum_erase _ _ (mem_univ b)]; by_cases eq : b=c
      · rw [ite_eq_left eq.symm]
        have rest (z : Q) (m : z ∈ univ.erase b) :
            (if z=b then (if z=c then P.1 else P.2) else if z=c then R.1 else R.2)=R.2 := by
          have ne := (mem_erase.mp m).1; simp [ne,←eq]
        rw [sum_congr rfl rest]; simp [eq]
      · rw [ite_eq_right (Ne.symm eq)]
        have cm : c ∈ univ.erase b := mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩
        rw [←add_sum_erase _ _ cm]
        have rest (z : Q) (m : z ∈ (univ.erase b).erase c) :
            (if z=b then (if z=c then P.1 else P.2) else if z=c then R.1 else R.2)=R.2 := by
          have e := mem_erase.mp m; have f := mem_erase.mp e.2; simp [e.1,f.1]
        rw [sum_congr rfl rest]; simp [eq,Ne.symm eq,card_erase_of_mem cm,Nat.sub_sub,Nat.add_assoc]

end RunFault
