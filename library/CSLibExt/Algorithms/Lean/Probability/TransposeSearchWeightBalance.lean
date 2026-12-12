/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Equilibrium for the transpose search-list heuristic -/

@[expose] public section
namespace TransposeLaw
open Finset Equiv

/-- **An order assigns a distinct key to each position, with the smallest position first.**
A request at position zero leaves the order unchanged. Every other request exchanges
that key with its predecessor, regardless of the keys following it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite randomized
computations. The list update is local. Defined here. -/
def update {n : Nat} (r : Perm (Fin n)) (i : Fin n) : Perm (Fin n) :=
  (Equiv.swap i ⟨i.val-1,by omega⟩).trans r

/-- **The stationary mass of a list is proportional to a product of rank-weighted key rates.**
The exponent on a key equals the number of positions behind it. For positive key
probabilities summing to one, with these same conditional probabilities given every
current order, these normalized masses form a probability distribution preserved by a
request. Detailed balance holds separately at every adjacent pair,
including the null move at the front. The result gives invariance for every rational
test payoff; it is not a stationarity formula for promotion to the front.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random
computation. The transpose-rule balance law is local. Proved here. -/
theorem equilibrium {n : Nat} (p : Fin n → ℚ) (pos : ∀ i, 0 < p i) (sum : (∑ i, p i) = 1) :
    let W := fun r : Perm (Fin n) => ∏ i,p (r i)^(n-1-i.val)
    let Z := ∑ r,W r
    let mass := fun r => W r/Z
    (∑ r,mass r)=1 ∧ (∀ r i,mass r*p (r i)=mass (update r i)*p (update r i i)) ∧
      ∀ f : Perm (Fin n) → ℚ,(∑ r,mass r*(∑ i,p (r i)*f (update r i)))=∑ r,mass r*f r := by
  classical
  intro W Z mass
  have wp r : 0<W r := prod_pos (fun i _ => pow_pos (pos _) _)
  have zp : 0<Z := sum_pos (fun r _ => wp r) ⟨1,mem_univ _⟩
  have twice (r : Perm (Fin n)) i : update (update r i) i=r := by
    apply Equiv.ext; intro j; simp [update]
  have bal (r : Perm (Fin n)) i : W r*p (r i)=W (update r i)*p (update r i i) := by
    let b : Fin n := ⟨i.val-1,by omega⟩
    by_cases e : i=b
    · have same : update r i=r := by change (Equiv.swap i b).trans r=r; rw [e]; simp
      rw [same]
    · have bi : b.val+1=i.val := by
        dsimp [b]; have ne : i.val≠0 := by
          intro h; apply e; apply Fin.ext; simp [b,h]
        omega
      let R := ((univ : Finset (Fin n)).erase b).erase i
      let term := fun (s : Perm (Fin n)) (j : Fin n) => p (s j)^(n-1-j.val)
      have factor (s : Perm (Fin n)) : W s=(∏ j ∈ R,term s j)*term s i*term s b := by
        dsimp only [W,R,term]
        rw [prod_erase_mul _ _ (mem_erase.mpr ⟨e,mem_univ _⟩),prod_erase_mul _ _ (mem_univ b)]
      have same : (∏ j ∈ R,term r j)=∏ j ∈ R,term (update r i) j := by
        apply prod_congr rfl; intro j m; obtain ⟨notI,in'⟩ := mem_erase.mp m
        have notB := (mem_erase.mp in').1
        simp [term,update,show (⟨i.val-1,by omega⟩ : Fin n)=b from rfl,
          Equiv.swap_apply_of_ne_of_ne notI notB]
      have l : update r i i=r b := by change r (Equiv.swap i b i)=r b; rw [Equiv.swap_apply_left]
      have h : update r i b=r i := by change r (Equiv.swap i b b)=r i; rw [Equiv.swap_apply_right]
      have exp : n-1-b.val=(n-1-i.val)+1 := by omega
      rw [factor r,factor (update r i),same]; dsimp [term]; rw [l,h,exp,pow_succ,pow_succ]; ring
  have scaled r i : mass r*p (r i)=mass (update r i)*p (update r i i) := by
    dsimp [mass]; linear_combination (1/Z)*bal r i
  refine ⟨by change (∑ r,W r/Z)=1; rw [←sum_div]; exact div_self zp.ne',scaled,?_⟩
  intro f; simp_rw [mul_sum]; rw [sum_comm]
  have col i : (∑ r,mass r*(p (r i)*f (update r i)))=∑ r,mass r*(p (r i)*f r) := by
    let e : Perm (Perm (Fin n)) := {toFun := (update · i),invFun := (update · i),
                                    left_inv := fun r => twice r i,right_inv := fun r => twice r i}
    rw [←Equiv.sum_comp e (fun r => mass r*(p (r i)*f r))]; apply sum_congr rfl; intro r _
    change mass r*(p (r i)*f (update r i))=mass (update r i)*(p (update r i i)*f (update r i))
    rw [←mul_assoc,←mul_assoc,scaled]
  simp_rw [col]; rw [sum_comm]; apply sum_congr rfl; intro r _
  have norm : (∑ i,p (r i))=1 := (Equiv.sum_comp r p).trans sum
  rw [←mul_sum,←sum_mul,norm,one_mul]

end TransposeLaw
