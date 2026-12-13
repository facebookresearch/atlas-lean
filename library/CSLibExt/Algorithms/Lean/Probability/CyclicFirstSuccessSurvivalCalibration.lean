/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Recovering site rates on a cyclic one-lap scan -/

@[expose] public section
namespace RingStop
open Finset

/-- **For $k$ between zero and the number of sites inclusive, arrival mass uses the possible
non-wrapping suffixes of the scan before a given label.**
The ring has finitely many sites, at least one. The predecessor permutation follows the known ring
backwards. The launch label is
hidden, with known mass function $s$. At each visited site the scan fails its
independent test with the indicated probability. Only the first success label or
complete failure of the lap is observed. The summands start zero through $k-1$
steps before the current site.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite randomized
computations. The one-lap arrival sum is local. Defined here. -/
def reach {I : Type*} (prev : I → I) (s f : I → ℚ) : Nat → I → ℚ
  | 0,_ => 0
  | k+1,i => s i+f (prev i)*reach prev s f k (prev i)

/-- **Known site rates give an explicit launch simplex and sharp local mass-transfer tests.**
The first success label is observed but the launch site is not. With the failure
probability at every site known and strictly between zero and one, characterize
*all* exact unconditional first-success probability vectors attainable by a distribution
on launch sites, with failure mass implicit. Each has explicit unique launch masses.
If terminal mass is moved from one label to
another, feasibility only needs to be checked at the donor and the successor of
the recipient, even when those labels coincide.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. The launch inverse and transfer test are local. Proved here. -/
theorem launches {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (prev : I ≃ I) (n : Nat)
    (cycle : ∀ i : I, Function.Bijective (fun j : Fin n => (prev^[j.val]) i))
    (back : ∀ i : I,(prev^[n]) i=i) (f : I → ℚ) (pf : ∀ i, 0 < f i ∧ f i < 1) :
    let P := ∏ i,f i
    let report := fun s i => (1-f i)*reach prev s f n i
    let diff := fun (q : I → ℚ) i => q i/(1-f i)-f (prev i)*(q (prev i)/(1-f (prev i)))
    let law := fun (s : I → ℚ) => (∀ i,0≤s i) ∧ ∑ i,s i=1
    let possible := fun q => ∃ s,law s ∧ report s=q
    (∀ q s,report s=q ↔ ∀ i,s i=diff q i/(1-P)) ∧
      (∀ q,possible q ↔ (∑ i,q i)=1-P ∧ ∀ i,0≤diff q i) ∧
      (∀ q,possible q → ∀ a b : I,∀ d : ℚ,0≤d →
        let q' := fun i => q i+(if i=a then d else 0)-(if i=b then d else 0)
        possible q' ↔ 0≤diff q' b ∧ 0≤diff q' (prev.symm a)) := by
  classical
  intro P report diff law possible
  have small : P<1 := by
    have h := prod_lt_prod_of_nonempty₀ (s:=univ) (fun j _ => (pf j).1)
      (fun j _ => (pf j).2) univ_nonempty
    simpa [P] using h
  have pos := sub_pos.mpr small
  have nz i := (sub_pos.mpr (pf i).2).ne'
  have loop (s : I → ℚ) (i : I) :
      reach prev s f (n+1) i-reach prev s f n i=P*s i := by
    have entry (p : I → ℚ) (k : Nat) i : reach prev s p (k+1) i-reach prev s p k i=
        (∏ j ∈ range k,p ((prev^[j+1]) i))*s ((prev^[k]) i) := by
      induction k generalizing i with
      | zero => simp [reach]
      | succ k ih =>
        change (s i+p (prev i)*_)-(s i+p (prev i)*_)=_
        have h := ih (prev i); rw [prod_range_succ']
        simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at *
        linear_combination p (prev i)*h
    rw [entry,back,←Fin.prod_univ_eq_prod_range]; congr 1
    let e : Fin n ≃ I := (Equiv.ofBijective _ (cycle i)).trans prev
    convert e.prod_comp f using 2; simp [e,Function.iterate_succ_apply']
  have forward s i : diff (report s) i=(1-P)*s i := by
    have e := loop s i; rw [reach] at e; dsimp only [diff,report]
    rw [mul_div_cancel_left₀ _ (nz _),mul_div_cancel_left₀ _ (nz _)]; linarith
  have unique (a b : I → ℚ) (h : ∀ i,diff a i=diff b i) : a=b := by
    let v := fun i => a i/(1-f i)-b i/(1-f i)
    have step i : v i=f (prev i)*v (prev i) := by
      dsimp [v]; have e := h i; dsimp [diff] at e; linarith
    have path k i : v i=(∏ j ∈ range k,f ((prev^[j+1]) i))*v ((prev^[k]) i) := by
      induction k generalizing i with
      | zero => simp
      | succ k ih => rw [step i,prod_range_succ',ih (prev i)]
                     simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]; ring
    funext i; have h' := path n i; rw [back,←Fin.prod_univ_eq_prod_range] at h'
    have prodEq : (∏ j : Fin n,f ((prev^[j.val+1]) i))=P := by
      let e : Fin n ≃ I := (Equiv.ofBijective _ (cycle i)).trans prev
      convert e.prod_comp f using 2; simp [e,Function.iterate_succ_apply']
    rw [prodEq] at h'; have z : (1-P)*v i=0 := by linarith
    have zz := (mul_eq_zero.mp z).resolve_left pos.ne'; dsimp [v] at zz
    exact (div_left_inj₀ (nz i)).1 (sub_eq_zero.mp zz)
  have inverse q s : report s=q ↔ ∀ i,s i=diff q i/(1-P) := by
    constructor
    · rintro rfl i; exact (eq_div_iff pos.ne').2 (by rw [forward,mul_comm])
    · intro h; apply unique; intro i; rw [forward,h]; field_simp
  have mass q : (∑ i,diff q i)=∑ i,q i := by
    dsimp [diff]; rw [sum_sub_distrib,prev.sum_comp (fun i => f i*(q i/(1-f i))),←sum_sub_distrib]
    apply sum_congr rfl; intro i _; field_simp [nz]
  have range q : possible q ↔ (∑ i,q i)=1-P ∧ ∀ i,0≤diff q i := by
    constructor
    · rintro ⟨s,⟨p,sum⟩,rfl⟩; constructor
      · rw [←mass (report s)]; simp only [forward,←mul_sum,sum,mul_one]
      · intro i; rw [forward]; exact mul_nonneg pos.le (p i)
    · rintro ⟨sum,p⟩; refine ⟨fun i => diff q i/(1-P),⟨fun i => div_nonneg (p i) pos.le,?_⟩,
        (inverse ..).2 (fun _ => rfl)⟩; rw [←sum_div,mass,sum,div_self pos.ne']
  refine ⟨inverse,range,?_⟩; intro q ok a b d dp q'; rw [range]; have base := (range q).1 ok
  have tot : (∑ i,q' i)=1-P := by simp [q',sum_add_distrib,sum_sub_distrib,base.1]
  rw [tot]; simp only [true_and]; constructor
  · exact fun h => ⟨h _,h _⟩
  · rintro ⟨atB,atA⟩ i; by_cases ib : i=b; · simpa [ib] using atB
    by_cases ia : i=prev.symm a; · simpa [ia] using atA
    have pa : prev i≠a := fun h => ia (prev.injective (h.trans (prev.apply_symm_apply a).symm))
    have more : q i≤q' i := by simp [q',ib]; split_ifs <;> linarith
    have less : q' (prev i)≤q (prev i) := by simp [q',pa]; split_ifs <;> linarith
    have u := div_le_div_of_nonneg_right more (sub_pos.mpr (pf i).2).le
    have v := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right less
      (sub_pos.mpr (pf (prev i)).2).le) (pf (prev i)).1.le
    have orig := base.2 i; dsimp only [diff] at orig ⊢; linarith

end RingStop
