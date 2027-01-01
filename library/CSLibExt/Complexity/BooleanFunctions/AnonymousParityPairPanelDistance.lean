/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # Stability of priced binary parity panels -/

@[expose] public section
namespace ParityDuo
open Finset

/-- **At the maximal incidence bound every ordinary direction has the same price.**
Take a finite panel of nonzero $\mathbb F_2$-linear queries on a finite elementary abelian
$2$-group with more than two elements. Prices are nonnegative integers. If every independent pair of
directions costs at least $K$ on its simultaneous positive answers, the number
of inputs times total query price bounds four times $K$ times the number of
nonzero inputs. Under this margin the bound is tight exactly when every nonzero
single direction costs $2K$. In that case all independent-pair intersections
cost exactly $K$. Zero-price rows and repeated queries are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies query observations.
The extremal price criterion is local. Proved here. -/
theorem balance {V J : Type*} [AddCommGroup V] [Fintype V] [Fintype J] (two : ∀ a : V, a+a=0)
    (space : ∀ a : V, ∃ b, b≠0 ∧ b≠a) (p : J → V → Bool)
    (lin : ∀ j x y, p j (x+y)=Bool.xor (p j x) (p j y)) (live : ∀ j, ∃ x, p j x=true)
    (fee : J → Nat) (K : Nat) :
    let mass := fun a => ∑ j,if p j a then fee j else 0
    let pair := fun a b => ∑ j,if p j a && p j b then fee j else 0
    (∀ a b : V,a≠0 → b≠0 → a≠b → K≤pair a b) →
      (∀ a : V,a≠0 → 2*K≤mass a) ∧ 4*K*(Fintype.card V-1)≤Fintype.card V*(∑ j,fee j) ∧
      (4*K*(Fintype.card V-1)=Fintype.card V*(∑ j,fee j) ↔ ∀ a : V,a≠0 → mass a=2*K) ∧
      ((∀ a : V,a≠0 → mass a=2*K) → ∀ a b : V,a≠0 → b≠0 → a≠b → pair a b=K) := by
  classical
  intro mass pair lower
  have sumLaw a b : 2*pair a b+mass (a+b)=mass a+mass b := by
    dsimp only [mass,pair]; rw [mul_sum,←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl
    intro j _; rw [lin]; cases p j a <;> cases p j b <;> simp; omega
  have cut a b : pair a b+pair a (a+b)=mass a := by
    dsimp only [mass,pair]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _
    rw [lin]; cases p j a <;> cases p j b <;> simp
  have non {a b : V} (h : a≠b) : a+b≠0 := by
    intro eq; apply h
    calc a = a+(b+b) := by rw [two,add_zero]
         _ = b := by rw [←add_assoc,eq,zero_add]
  have least a (nz : a≠0) : 2*K≤mass a := by
    obtain ⟨b,bz,ne⟩:=space a
    have diff : a≠a+b := by intro h; exact bz (add_left_cancel (show a+b=a+0 by simpa using h.symm))
    have m:=lower a b nz bz ne.symm; have n:=lower a (a+b) nz (non ne.symm) diff
    have :=cut a b; omega
  have zero j : p j 0=false := by have h:=lin j 0 0; cases e:p j 0 <;> simp_all
  have total : 2*(∑ a,mass a)=Fintype.card V*(∑ j,fee j) := by
    dsimp only [mass]; rw [sum_comm,mul_sum,mul_sum]; apply sum_congr rfl; intro j _
    obtain ⟨x,pos⟩:=live j
    let val := fun a => if p j a then fee j else 0
    have flip := Equiv.sum_comp (Equiv.addRight x) val
    change (∑ a,val (a+x))=∑ a,val a at flip
    have flat a : val a+val (a+x)=fee j := by dsimp [val]; rw [lin,pos]; cases p j a <;> simp
    have s:=sum_congr (s₁:=univ) rfl (fun a _ => flat a); rw [sum_add_distrib,flip] at s
    simpa [val,two_mul] using s
  let A := (univ : Finset V).erase 0
  have sz : A.card=Fintype.card V-1 := card_erase_of_mem (mem_univ _)
  have tot : (∑ a ∈ A,mass a)=∑ a,mass a := by
    have h:=sum_erase_add univ mass (mem_univ (0:V)); simpa [mass,zero,A] using h
  have floor : (∑ _a ∈ A,2*K)≤∑ a ∈ A,mass a := sum_le_sum (fun _ m => least _ (mem_erase.mp m).1)
  have conv : 2*(∑ _a ∈ A,2*K)=4*K*(Fintype.card V-1) := by simp [sz]; ring
  have bound : 4*K*(Fintype.card V-1)≤Fintype.card V*(∑ j,fee j) := by rw [←conv,←total,←tot]; omega
  refine ⟨least,bound,⟨?_,?_⟩,?_⟩
  · intro eq a nz; rw [←conv,←total,←tot] at eq
    have same : (∑ _a ∈ A,2*K)=∑ a ∈ A,mass a := by omega
    exact ((sum_eq_sum_iff_of_le (fun i m => least i (mem_erase.mp m).1)).1 same a
      (by simp [nz])).symm
  · intro flat; rw [←conv,←total,←tot]; congr 1
    exact sum_congr rfl (fun i m => (flat i (mem_erase.mp m).1).symm)
  · intro f a b az bz ne; have h:=sumLaw a b; rw [f _ az,f _ bz,f _ (non ne)] at h; omega

/-- **A panel near the incidence ceiling must nearly balance the prices of the queries themselves.**
Take a finite panel of nonzero $\mathbb F_2$-linear queries on a finite elementary abelian
$2$-group with more than two elements, with nonnegative integer prices. For any nonzero
binary linear functional, total the prices of all rows equal to that functional, taking zero
if it is absent. Its price times the input count
differs from four times the guaranteed intersection margin by at most the slack
in the incidence ceiling. In particular equality in the incidence ceiling (zero slack)
forces the same total price on every nonzero functional, not just equal prices of the
direction supports.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies input queries. The
per-functional stability bound is local. Proved here. -/
theorem stability {V J : Type*} [AddCommGroup V] [Fintype V] [Fintype J] (two : ∀ a : V, a + a = 0)
    (space : ∀ a : V, ∃ b, b ≠ 0 ∧ b ≠ a) (p : J → V → Bool)
    (lin : ∀ j x y, p j (x + y) = Bool.xor (p j x) (p j y)) (live : ∀ j, ∃ x, p j x = true)
    (fee : J → Nat) (K : Nat) (lower : ∀ a b : V, a ≠ 0 → b ≠ 0 → a ≠ b →
      K ≤ ∑ j, if p j a && p j b then fee j else 0) (q : V → Bool)
    (linear : ∀ x y, q (x + y) = Bool.xor (q x) (q y)) (nz : ∃ x, q x=true) :
    let price : ℤ := by classical exact ∑ j,(if p j=q then (fee j:ℤ) else 0)
    |(Fintype.card V:ℤ)*price-4*K|≤
      (Fintype.card V:ℤ)*(∑ j,(fee j:ℤ))-4*K*((Fintype.card V:ℤ)-1) := by
  classical
  intro price; let N : ℤ:=Fintype.card V; let sig := fun b : Bool => if b then (-1:ℤ) else 1
  let mass := fun a => ∑ j,if p j a then (fee j:ℤ) else 0
  have z (p' : V → Bool) (step : ∀ x y : V,p' (x+y)=Bool.xor (p' x) (p' y)) : p' 0=false := by
    have h:=step 0 0; cases e:p' 0 <;> simp_all
  have cancel (f : V → Bool) (step : ∀ x y,f (x+y)=Bool.xor (f x) (f y)) (yes : ∃ x,f x=true) :
      (∑ a,sig (f a))=0 := by
    obtain ⟨w,hit⟩:=yes; have sh:=Equiv.sum_comp (Equiv.addRight w) (fun a => sig (f a))
    have neg (a : V) : sig (f (a+w))= -sig (f a) := by rw [step,hit]; cases f a <;> decide
    change (∑ a,sig (f (a+w)))=∑ a,sig (f a) at sh; simp only [neg,sum_neg_distrib] at sh; omega
  have total : 2*(∑ a,mass a)=N*(∑ j,(fee j:ℤ)) := by
    dsimp only [mass]; rw [sum_comm,mul_sum,mul_sum]; apply sum_congr rfl; intro j _
    have row a : 2*(if p j a then (fee j:ℤ) else 0)=(fee j:ℤ)-sig (p j a)*fee j := by
      cases p j a <;> simp [sig]; ring
    rw [mul_sum]
    simp only [row,sum_sub_distrib,←sum_mul,cancel _ (lin j) (live j),zero_mul,sub_zero]
    simp [N]
  have qsum:=cancel q linear nz
  have moment : 2*(∑ a,sig (q a)*mass a)= -N*price := by
    dsimp only [mass,price]; simp_rw [mul_sum (univ : Finset J)]; rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro j _
    let g := fun a => Bool.xor (q a) (p j a)
    have row a : 2*(sig (q a)*(if p j a then (fee j:ℤ) else 0))=(sig (q a)-sig (g a))*fee j := by
      dsimp [g]; cases q a <;> cases p j a <;> simp [sig]
    rw [mul_sum]; simp only [row,←sum_mul,sum_sub_distrib,qsum,zero_sub]
    by_cases eq : p j=q
    · simp [eq,g,sig,N]
    · have step x y : g (x+y)=Bool.xor (g x) (g y) := by
        dsimp [g]; rw [linear,lin]; cases q x <;> cases q y <;> cases p j x <;> cases p j y <;> rfl
      have yes : ∃ a,g a=true := by
        obtain ⟨a,da⟩ : ∃ a,p j a≠q a := by_contra (by push Not; exact fun t => eq (funext t))
        refine ⟨a,?_⟩; dsimp only [g]; revert da; generalize p j a=b; generalize q a=c
        cases b <;> cases c <;> decide
      simp [eq,cancel g step yes]
  let flat := fun a : V => if a=0 then (0:ℤ) else 2*K
  have floor a : flat a≤mass a := by
    by_cases az : a=0; · subst a; simp [flat,mass,fun j => z _ (lin j)]
    have h:=(balance two space p lin live fee K lower).1 a az
    dsimp [flat,mass]; simp only [az,ite_false]; exact_mod_cast h
  have subtract (g : V → ℤ) : (∑ a,g a*flat a)=(∑ a,g a)*(2*K)-g 0*(2*K) := by
    have point a : g a*flat a=g a*(2*K)-(if a=0 then g 0*(2*K) else 0) := by
      by_cases e : a=0 <;> simp [flat,e]
    simp only [point,sum_sub_distrib,←sum_mul]; simp
  have fsum : (∑ a,flat a)=2*K*(N-1) := by
    simpa [N,sub_mul,mul_sub,mul_comm] using subtract (fun _ => 1)
  have fsign : (∑ a,sig (q a)*flat a)= -(2*K) := by
    simpa [qsum,z q linear,sig] using subtract (fun a => sig (q a))
  have bound := Finset.abs_sum_le_sum_abs (fun a => sig (q a)*(mass a-flat a)) univ
  have each a : |sig (q a)*(mass a-flat a)|=mass a-flat a := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (floor a))]; cases q a <;> simp [sig]
  simp only [each] at bound
  simp only [mul_sub,sum_sub_distrib,fsign,fsum,sub_neg_eq_add] at bound
  change |N*price-4*K|≤N*_ -4*K*(N-1); rw [←total]
  have eq : N*price-4*K= -2*((∑ a,sig (q a)*mass a)+2*K) := by linarith only [moment]
  rw [eq,abs_mul]; norm_num; linarith only [bound]

end ParityDuo
