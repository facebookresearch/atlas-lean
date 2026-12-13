/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The minimax value of sequential search at unequal inspection costs -/

@[expose] public section
namespace CycleSeek
open Finset

/-- **Search pays for every key up to and including the hidden one in the chosen order.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The inspection bill is local. Defined here. -/
def cost {I : Type*} [Fintype I] (c : I → ℚ) (r : I → Nat) (j : I) :=
  ∑ i,if r i≤r j then c i else 0

/-- **A cost-proportional random start on a fixed cycle attains the worst-target search bound.**
On a finite nonempty set of keys with positive rational costs, any rational distribution of
strict orders has a target of expected cost at least half the total cost plus half the sum
of squared costs divided by the total. For the attaining strategy,
number keys in cyclic order and give each possible first key its own cost share of
the starting mass. Then every hidden key has exactly the minimax mean cost.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. The lower bound and cyclic strategy are local. Proved here. -/
theorem minimax {n : Nat} (c : Fin (n + 1) → ℚ) (pos : ∀ i, 0 < c i) :
    let C := ∑ i,c i
    let V := (C^2+∑ i,(c i)^2)/(2*C)
    let cycle := fun (s i : Fin (n+1)) => if s ≤ i then i.val else n+1+i.val
    (∀ (S : Type) [Fintype S] (p : S → ℚ) (r : S → Fin (n+1) → Nat),
      (∀ s,0≤p s) → (∑ s,p s)=1 → (∀ s,Function.Injective (r s)) → ∃ j,V≤∑ s,p s*cost c (r s) j) ∧
      (∀ s,Function.Injective (cycle s)) ∧ (∑ s,c s/C)=1 ∧
        ∀ j,(∑ s,(c s/C)*cost c (cycle s) j)=V := by
  classical
  intro C V cycle; have cp : 0<C := sum_pos (fun i _ => pos i) univ_nonempty
  have value : (2*C)*V=C^2+∑ i,(c i)^2 := by dsimp [V]; field_simp
  have fixed r (inj : Function.Injective r) : 2*(∑ j,c j*cost c r j)=C^2+∑ i,(c i)^2 := by
    let e := fun i j => if r i≤r j then c j*c i else 0
    have bill j : c j*cost c r j=∑ i,e i j := by simp [cost,mul_sum,e,mul_ite]
    have pair i j : e i j+e j i=c j*c i+(if i=j then (c i)^2 else 0) := by
      by_cases same : i=j; · subst j; simp [e,pow_two]
      have ne : r i≠r j := fun h => same (inj h)
      rcases lt_or_gt_of_ne ne with lt|gt
      · simp [e,same,lt.le,lt.not_ge,mul_comm]
      · simp [e,same,gt.le,gt.not_ge,mul_comm]
    simp_rw [bill]; rw [two_mul]; conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]; simp_rw [←sum_add_distrib,pair,sum_add_distrib]
    simp [←mul_sum,←sum_mul,C,pow_two]
  have avg {S : Type} [Fintype S] (p : S → ℚ) (r : S → Fin (n+1) → Nat)
      (pn : (∑ s,p s)=1) (ri : ∀ s,Function.Injective (r s)) :
      2*(∑ j,c j*(∑ s,p s*cost c (r s) j))=C^2+∑ i,(c i)^2 := by
    have expand j : c j*(∑ s,p s*cost c (r s) j)=∑ s,c j*(p s*cost c (r s) j) := mul_sum ..
    simp_rw [expand]; rw [sum_comm,mul_sum]
    have row s : 2*(∑ j,c j*(p s*cost c (r s) j))=p s*(C^2+∑ i,(c i)^2) := by
      rw [←fixed (r s) (ri s)]
      have each j : c j*(p s*cost c (r s) j)=p s*(c j*cost c (r s) j) := by ring
      simp_rw [each]; rw [←mul_sum]; ring
    simp_rw [row]; rw [←sum_mul,pn,one_mul]
  have ci s : Function.Injective (cycle s) := by
    intro i j h; apply Fin.ext; dsimp [cycle] at h; split_ifs at h <;> omega
  have pn : (∑ s,c s/C)=1 := by rw [←sum_div]; exact div_self cp.ne'
  let mean := fun j => ∑ s,(c s/C)*cost c (cycle s) j
  have equal (j : Fin n) : mean j.succ=mean j.castSucc := by
    let k := j.succ; let b := j.castSucc
    have diff s : cost c (cycle s) k-cost c (cycle s) b=c k-(if s=k then C else 0) := by
      dsimp only [cost]; rw [←sum_sub_distrib]
      have term i : (if cycle s i ≤ cycle s k then c i else 0)-
          (if cycle s i ≤ cycle s b then c i else 0)=
          (if i=k then c i else 0)-(if s=k then c i else 0) := by
        simp only [cycle,k,b,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
        split_ifs <;> first | rfl | (solve | ring) | (exfalso; omega)
      simp_rw [term]; rw [sum_sub_distrib]; by_cases e : s=k <;> simp [e,C]
    suffices e : mean k-mean b=0 by linarith
    dsimp only [mean]; rw [←sum_sub_distrib]
    simp_rw [←mul_sub,diff,mul_sub]; rw [sum_sub_distrib,←sum_mul,pn]
    simp [mul_ite,cp.ne']
  refine ⟨?_,ci,pn,?_⟩
  · intro S _ p r _ norm inj; by_contra! no
    have hlt j := mul_lt_mul_of_pos_left (no j) (pos j)
    have lt := sum_lt_sum (s:=univ) (fun j _ => (hlt j).le) ⟨0,mem_univ _,hlt 0⟩
    rw [←sum_mul] at lt; change _ < C*V at lt; have h := avg p r norm inj; linarith
  · have const j : mean j=mean 0 := by
      induction j using Fin.induction with | zero => rfl | succ k ih => exact (equal k).trans ih
    have h := avg (fun s => c s/C) cycle pn ci; change 2*(∑ j,c j*mean j)=_ at h
    rw [sum_congr rfl (fun i _ => congrArg (c i*·) (const i)),←sum_mul] at h
    intro j; change mean j=V; rw [const]; dsimp only [C] at cp value ⊢; nlinarith

end CycleSeek
