/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Realization of maximum binary substring counts -/

@[expose] public section
namespace WindowPeak
open Finset

/-- **The window weight is the number of ones in the specified run of consecutive positions.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word indices. The binary window weight is local. Defined here. -/
def weight (x : Nat → Bool) (s k : Nat) := ∑ j ∈ range k,(x (s+j)).toNat

/-- **The profile records only the maximum weight at each length $k\le n$, forgetting
the starting site.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite substrings. The maximum profile is local. Defined here. -/
def peak (n : Nat) (x : Nat → Bool) (k : Nat) := (range (n-k+1)).sup (fun s => weight x s k)

/-- **$P(0)=0$, subadditivity and binary increments characterize attainable maximum
window profiles on lengths $0$ through $n$.**
An interior window of less than full length can be extended on at least one side.
Conversely use the increments of the proposed profile as the letters. Its prefix
weights telescope, and subadditivity makes every translated window no heavier than
the corresponding prefix. The first $n$ bits of this simultaneous maximizer are unique.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed words. The inverse and prefix normal form are local. Proved here. -/
theorem realize (n : Nat) (P : Nat → Nat) :
    let bits := fun j => decide (P j<P (j+1))
    let rules := P 0=0 ∧ (∀ k<n,P k≤P (k+1) ∧ P (k+1)≤P k+1) ∧
      ∀ a b,a+b≤n → P (a+b)≤P a+P b
    ((∃ x,∀ k≤n,peak n x k=P k) ↔ rules) ∧ (rules →
      (∀ k≤n,weight bits 0 k=P k ∧ peak n bits k=P k) ∧
      ∀ x,(∀ k≤n,weight x 0 k=P k) → ∀ j<n,x j=bits j) := by
  intro bits rules
  have join x s a b : weight x s (a+b)=weight x s a+weight x (s+a) b := by
    simp only [weight,sum_range_add,Nat.add_assoc]
  have last x s k : weight x s (k+1)=weight x s k+(x (s+k)).toNat := by simp [weight,sum_range_succ]
  have upper x s k (h : s+k≤n) : weight x s k ≤ peak n x k :=
    le_sup (f:=fun j => weight x j k) (mem_range.mpr (by omega))
  have max' x k : ∃ s,s ∈ range (n-k+1) ∧ peak n x k=weight x s k :=
    exists_mem_eq_sup _ ⟨0,mem_range.mpr (by omega)⟩ _
  have forward x (p : ∀ k≤n,peak n x k=P k) : rules := by
    refine ⟨?_,?_,?_⟩
    · rw [←p 0 (by omega)]; apply Nat.le_zero.mp; apply Finset.sup_le; simp [weight]
    · intro k kn; obtain ⟨s,sm,eq⟩ := max' x k; have sb := mem_range.mp sm
      obtain ⟨u,um,uq⟩ := max' x (k+1); have ub := mem_range.mp um
      rw [←p k kn.le,←p (k+1) kn]; constructor
      · rw [eq]; by_cases right : s+k<n
        · have extend : weight x s k≤weight x s (k+1) := by rw [last]; omega
          exact extend.trans (upper x s _ (by omega))
        · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
          have h := upper x t (k+1) (by omega); rw [Nat.add_comm k 1,join] at h
          have pre : weight x (t+1) k ≤ weight x t 1+weight x (t+1) k := Nat.le_add_left ..
          exact pre.trans (by simpa only [Nat.add_comm 1 k] using h)
      · rw [uq,last]; have h := upper x u k (by omega); cases e : x (u+k) <;> simp_all; omega
    · intro a b h; obtain ⟨s,m,eq⟩ := max' x (a+b); have sm := mem_range.mp m
      rw [←p (a+b) h,eq,join,←p a (by omega),←p b (by omega)]
      exact Nat.add_le_add (upper x s _ (by omega)) (upper x (s+a) _ (by omega))
  have inverse (ok : rules) : ∀ k≤n,weight bits 0 k=P k ∧ peak n bits k=P k := by
    obtain ⟨z,steps,sub⟩ := ok
    have prefix' k (kn : k≤n) : weight bits 0 k=P k := by
      induction k with
      | zero => simpa [weight] using z.symm
      | succ k ih => rw [last,ih (by omega)]; have h := steps k (by omega)
                     by_cases e : P k<P (k+1) <;> simp [bits,e] <;> omega
    intro k kn; refine ⟨prefix' _ kn,le_antisymm ?_ ?_⟩
    · apply Finset.sup_le; intro s m; have sm := mem_range.mp m
      have h := join bits 0 s k; rw [prefix' _ (by omega),prefix' _ (by omega),Nat.zero_add] at h
      have le := sub s k (by omega); omega
    · rw [←prefix' _ kn]; exact upper bits 0 k (by omega)
  refine ⟨⟨fun ⟨x,h⟩ => forward x h,fun h => ⟨bits,fun k m => (inverse h k m).2⟩⟩,?_⟩
  intro h; refine ⟨inverse h,?_⟩; intro x p j jn
  have e := last x 0 j; rw [p _ (by omega),p _ (by omega),Nat.zero_add] at e
  cases v : x j <;> dsimp [bits] <;> simp_all

end WindowPeak
