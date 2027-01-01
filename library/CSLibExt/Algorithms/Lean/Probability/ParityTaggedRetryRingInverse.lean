/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Anonymous parity histograms in a cyclic retry scan -/

@[expose] public section
namespace RetryParity
open Finset

/-- **Propagate the affine inverse-rate recurrence along a prescribed number of sites.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. The cyclic accumulator is local. Defined here. -/
def acc {I : Type*} (next : I → I) (r : I → ℚ) : Nat → I → ℚ
  | 0,_ => 0 | k+1,i => 1+r i*acc next r k (next i)

/-- **Anonymous parity histograms recover the hidden start law and site hazards.**
On every visit, conditional on the whole history, success has the same fixed probability
for that site. Each failure moves to the next site on a known single cycle; trials continue
until the first success. Even and odd refer to failures before success. All
reported bin masses are positive and sum jointly to one. A compatible scan has
interior acceptance probabilities and a nonnegative launch law. Its even row
has strictly larger product. For that ordering the normalized affine accumulator
uniquely fixes every reciprocal rate, and subtracting incoming odd-failure mass
fixes the launch law. After the product test the remaining feasibility conditions compare only
neighboring even-mass products with the corresponding odd-mass products.
The parity-flow balances account for any number of laps, not just one pass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies randomized
computation. The joint launch and rate inverse is local. Proved here. -/
theorem inverse {I : Type*} [Fintype I] [Nonempty I] (next : I ≃ I) (n : Nat) (hn : 0 < n)
    (cycle : ∀ i : I, Function.Bijective (fun k : Fin n => (next^[k.val]) i))
    (e o : I → ℚ) (ep : ∀ i, 0 < e i) (op : ∀ i, 0 < o i) (mass : (∑ i,e i)+(∑ i,o i)=1) :
    let ratio := fun i => o (next i)/e i
    let P := (∏ i,o i)/(∏ i,e i)
    let X := fun i => acc next ratio n i/(1-P)
    let start := fun i => X i*e i-(X (next.symm i)-1)*o (next.symm i)
    let fits := fun (x s : I → ℚ) => (∀ i,1<x i) ∧ (∀ i,0≤s i) ∧ ∑ i,s i=1 ∧
      (∀ i,x (next i)*o (next i)=(x i-1)*e i) ∧
      ∀ i,x (next i)*e (next i)=s (next i)+(x i-1)*o i
    (∀ x s,fits x s ↔ (P<1 ∧ (∀ i,0≤start i) ∧ x=X ∧ s=start)) ∧
      ((∃ x s,fits x s) → (∏ i,o i)<∏ i,e i) ∧
        ((∃ x s,fits x s) ↔ P<1 ∧ ∀ i,o i*o (next i)≤e i*e (next i)) := by
  classical
  intro ratio P X start fits
  have rpos i : 0<ratio i := div_pos (op _) (ep _)
  have product i : (∏ k ∈ range n,ratio ((next^[k]) i))=P := by
    rw [←Fin.prod_univ_eq_prod_range]
    let perm := Equiv.ofBijective _ (cycle i)
    have v := perm.prod_comp ratio; change (∏ k : Fin n,ratio ((next^[k.val]) i))=_ at v
    rw [v]; dsimp [ratio,P]; rw [prod_div_distrib,next.prod_comp o]
  have posP : 0<P := div_pos (prod_pos (fun i _ => op i)) (prod_pos (fun i _ => ep i))
  have non k i : 0≤acc next ratio k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [acc]; exact add_nonneg zero_le_one (mul_nonneg (rpos i).le (ih _))
  have one i : 1≤acc next ratio n i := by
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0); rw [eq,acc]
    linarith [mul_nonneg (rpos i).le (non j (next i))]
  have diff k i : acc next ratio (k+1) i-acc next ratio k i=∏ j ∈ range k,ratio ((next^[j]) i) := by
    induction k generalizing i with
    | zero => simp [acc]
    | succ k ih => change (1+ratio i*_)-(1+ratio i*_)=_
                   rw [prod_range_succ']
                   simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
                   linear_combination ratio i*ih (next i)
  have invstep i (p : P<1) : X i=1+ratio i*X (next i) := by
    have eq := diff n i; rw [product,acc] at eq; dsimp only [X]; field_simp; linear_combination -eq
  have back i : (next^[n]) i=i := by
    obtain ⟨t,eq⟩ := (cycle (next i)).2 i
    change (next^[t.val]) (next i)=i at eq
    have ret : (next^[t.val+1]) i=i := by rw [Function.iterate_succ_apply]; exact eq
    by_cases lt : t.val+1<n
    · let j : Fin n := ⟨t.val+1,lt⟩; let z : Fin n := ⟨0,hn⟩
      have equal : j=z := (cycle i).1 (show (next^[j.val]) i=(next^[z.val]) i from ret)
      have h := congrArg Fin.val equal; dsimp [j,z] at h; omega
    · rwa [show n=t.val+1 by have := t.isLt; omega]
  have expand (x : I → ℚ) (step : ∀ i,x i=1+ratio i*x (next i)) k i :
      x i=acc next ratio k i+(∏ j ∈ range k,ratio ((next^[j]) i))*x ((next^[k]) i) := by
    induction k generalizing i with
    | zero => simp [acc]
    | succ k ih => rw [step i,acc,prod_range_succ']
                   simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
                   linear_combination ratio i*ih (next i)
  have unique x s (ok : fits x s) : P<1 ∧ x=X ∧ s=start := by
    obtain ⟨gt,nn,sum,odd,even⟩ := ok
    have step i : x i=1+ratio i*x (next i) := by
      dsimp only [ratio]; field_simp [ (ep i).ne' ]; linear_combination -(odd i)
    have eq i := expand x step n i; simp only [back,product] at eq
    have p : P<1 := by
      let i : I := Classical.arbitrary I; by_contra! ge
      have positive : 0≤x i := by linarith [gt i]
      nlinarith [eq i,one i,mul_nonneg (sub_nonneg.mpr ge) positive]
    have ex : x=X := by funext i; apply (eq_div_iff (sub_pos.mpr p).ne').2; linear_combination eq i
    refine ⟨p,ex,?_⟩; funext i; have b := even (next.symm i); rw [next.apply_symm_apply,ex] at b
    dsimp [start]; linarith
  have existsLaw (p : P<1) (nn : ∀ i,0≤start i) : fits X start := by
    have larger i : 1<X i := by apply (lt_div_iff₀ (sub_pos.mpr p)).2; linarith [one i]
    have odd i : X (next i)*o (next i)=(X i-1)*e i := by
      have eq := invstep i p
      have bal : (X i-1)*e i=(ratio i*X (next i))*e i := by rw [eq]; ring
      dsimp only [ratio] at bal; rw [bal]; field_simp [(ep i).ne']
    have even i : X (next i)*e (next i)=start (next i)+(X i-1)*o i := by simp [start]
    refine ⟨larger,nn,?_,odd,even⟩
    have bal := sum_congr rfl (fun i (_ : i ∈ (univ : Finset I)) => odd i)
    rw [next.sum_comp (fun i => X i*o i)] at bal
    dsimp only [start]; rw [sum_sub_distrib,next.symm.sum_comp (fun i => (X i-1)*o i)]
    simp only [sub_mul,one_mul,sum_sub_distrib] at bal ⊢; linarith
  have localPrice i (p : P<1) : start (next i)*e i=X (next i)*(e i*e (next i)-o i*o (next i)) := by
    have h := invstep i p; dsimp only [ratio] at h
    have odd : (X i-1)*e i=X (next i)*o (next i) := by
      field_simp [(ep i).ne'] at h; linear_combination h
    dsimp only [start]; rw [next.symm_apply_apply]; linear_combination -o i*odd
  constructor
  · intro x s; constructor
    · intro ok; obtain ⟨p,h,g⟩ := unique _ _ ok; exact ⟨p,g ▸ ok.2.1,h,g⟩
    · rintro ⟨p,nn,rfl,rfl⟩; exact existsLaw p nn
  · constructor
    · rintro ⟨x,s,ok⟩; exact (div_lt_one (prod_pos (fun i _ => ep i))).1 (unique _ _ ok).1
    · constructor
      · rintro ⟨x,s,ok⟩; obtain ⟨pp,rfl,rfl⟩ := unique _ _ ok; refine ⟨pp,?_⟩; intro i
        have nn := mul_nonneg (ok.2.1 (next i)) (ep i).le; rw [localPrice i pp] at nn
        exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by linarith [ok.1 (next i)])).1 nn)
      · rintro ⟨pp,order⟩; refine ⟨X,start,existsLaw pp ?_⟩; intro j
        obtain ⟨i,rfl⟩ := next.surjective j
        have positive : 0<X (next i) := div_pos (by linarith [one (next i)]) (sub_pos.mpr pp)
        have nn := mul_nonneg positive.le (sub_nonneg.mpr (order i)); rw [←localPrice i pp] at nn
        exact (mul_nonneg_iff_of_pos_right (ep i)).1 nn

end RetryParity
