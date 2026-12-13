/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-! # The first possible positive excess in an integer parity panel -/

@[expose] public section
namespace PanelExcess
open Finset

/-- **Count the tickets detecting a given difference between two secrets.**
Each named probe has a natural repetition count. The finite detecting set for
a difference selects just the rows with different truthful answers. The sum
counts repetitions, not distinct types of probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies input probes.
The excess-distance register is local. Defined here. -/
def hits {I : Type*} (B : I → Finset I) (m : I → Nat) (x : I) := ∑ i ∈ B x,m i

/-- **The first positive total excess forces one whole halfspace of extra tickets.**
There are four L minus one named nonzero differences and equally many named
nontrivial tests, where L is positive. Incidence is symmetric; each detecting
set has two L tests, and any two different sets meet in exactly L tests. Rows
have nonnegative integer multiplicities and every difference must be hit at
least d times. Total excess over d is either zero or at least L. At the first
positive level the book is uniform at some integer multiplicity t except for
one extra copy of every row detecting a single exceptional difference. Here
d is two L times t plus L. Conversely all such books attain exactly this
excess; only the exceptional difference exceeds the target.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies repeated binary
probes. The integral first-excess classification is local. Proved here. -/
theorem first {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (B : I → Finset I)
    (L : Nat) (lp : 0 < L) (size : Fintype.card I + 1 = 4 * L)
    (sym : ∀ i j, i ∈ B j ↔ j ∈ B i) (half : ∀ i, (B i).card = 2 * L)
    (quarter : ∀ i j, i ≠ j → (B i ∩ B j).card = L) (m : I → Nat) (d : Nat)
    (audit : ∀ x, d ≤ hits B m x) :
    let e:=fun x => hits B m x-d
    let E:=∑ x,e x
    (E=0 ∨ L≤E) ∧ (E=L ↔ ∃ x t,d=2*L*t+L ∧
      (∀ i,m i=t+(if i ∈ B x then 1 else 0)) ∧ e x=L ∧ ∀ y,y≠x → e y=0) := by
  classical
  intro e E; let M:=∑ j,m j; let A:=fun i => ∑ x ∈ B i,e x
  have spectrum i : L*(M+m i)=2*L*d+A i := by
    have h x : hits B m x=d+e x := by have :=audit x; dsimp [e]; omega
    have swap : (∑ x ∈ B i,hits B m x)=∑ j, m j*(B i ∩ B j).card := by
      have expand x : hits B m x=∑ i,if i ∈ B x then m i else 0 := by simp [hits]
      simp_rw [expand]
      rw [sum_comm]; apply sum_congr rfl; intro j _
      have one x : (if j ∈ B x then m j else 0)=if x ∈ B j then m j else 0 := by
        by_cases yes : j ∈ B x <;> simp_all [sym j x]
      simp_rw [one]
      rw [←sum_filter,filter_mem_eq_inter,sum_const_nat (fun _ _ => rfl),Nat.mul_comm]
    have atom j : m j*(B i ∩ B j).card = m j*L + (if j=i then m i*L else 0) := by
      by_cases eq : j=i
      · subst j; simp [half]; ring
      · rw [quarter i j (Ne.symm eq)]; simp [eq]
    simp_rw [atom] at swap; rw [sum_add_distrib,←sum_mul] at swap
    simp only [sum_ite_eq',mem_univ,↓reduceIte] at swap
    simp_rw [h,sum_add_distrib] at swap; simp only [sum_const_nat (fun _ _ => rfl),half] at swap
    dsimp only [A,M]; nlinarith only [swap]
  have bounds i : A i≤E :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨i,_,least⟩:=exists_min_image univ m univ_nonempty
  have mi j : m i≤m j := least j (mem_univ j)
  have read (x : I) (t : Nat) (rule : ∀ j,m j=t+(if j ∈ B x then 1 else 0)) (y : I) :
      hits B m y=2*L*t+(if y=x then 2*L else L) := by
    dsimp [hits]; simp_rw [rule,sum_add_distrib]
    rw [sum_boole,filter_mem_eq_inter,sum_const_nat (fun _ _ => rfl),half]
    by_cases eq : y=x
    · subst y; simp [half]
    · simp [eq,quarter y x eq]
  have small (pos : 0<E) (cap : E≤L) :
      E=L ∧ ∃ x t,d=2*L*t+L ∧ (∀ j,m j=t+(if j ∈ B x then 1 else 0)) ∧ e x=L ∧ ∀ y,y≠x → e y=0 := by
    have diff : ∃ j,m i<m j := by
      by_contra! none; have same j : m j=m i := (none j).antisymm (mi j)
      have val x : hits B m x=2*L*m i := by
        dsimp [hits]; rw [sum_const_nat (fun j _ => same j),half]
      have eq : E=Fintype.card I*(2*L*m i-d) := by apply sum_const_nat; intro x _; simp [e,val]
      have hp : 1≤2*L*m i-d := by
        by_contra! bad; have z : 2*L*m i-d=0 := by omega
        rw [z,mul_zero] at eq; omega
      have :=Nat.mul_le_mul_left (Fintype.card I) hp; omega
    obtain ⟨j,strict⟩:=diff; have si:=spectrum i; have sj:=spectrum j
    have gap:=Nat.mul_le_mul_left L (show m i+1≤m j by omega); rw [Nat.mul_add,Nat.mul_one] at gap
    have bj:=bounds j; rw [Nat.mul_add] at si sj
    have ex : E=L := by omega
    have bot : A i=0 := by omega
    obtain ⟨x,xp⟩ : ∃ x,0<e x := by
      by_contra! neg; have z : E=0 := by simp [E,fun x => Nat.eq_zero_of_le_zero (neg x)]
      omega
    have classify u : m u=m i ∧ A u=0 ∨ m u=m i+1 ∧ A u=E := by
      have s:=spectrum u; rw [Nat.mul_add] at s; have b:=bounds u
      rcases (mi u).eq_or_lt with q|q
      · exact Or.inl ⟨q.symm,by rw [←q] at s; omega⟩
      · have g:=Nat.mul_le_mul_left L (show m i+1≤m u by omega); rw [Nat.mul_add,Nat.mul_one] at g
        have h : m u=m i+1 := by
          by_contra! ne; have gt:=Nat.mul_le_mul_left L (show m i+2≤m u by omega);
          rw [Nat.mul_add] at gt; omega
        exact Or.inr ⟨h,by omega⟩
    have form u : m u=m i+(if u ∈ B x then 1 else 0) := by
      rcases classify u with ⟨lo,z⟩|⟨hi,z⟩
      · have no : x ∉ B u := by
          intro yes; have :=single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) yes
          change _≤A u at this; omega
        simp [lo,show u ∉ B x from fun v => no ((sym u x).mp v)]
      · have inB : x ∈ B u := by
          by_contra no; have sub : B u⊆univ.erase x := by
            intro v vm; exact mem_erase.mpr ⟨fun eq => no (eq ▸ vm),mem_univ _⟩
          have ub:=sum_le_sum_of_subset_of_nonneg (f:=e) sub (fun _ _ _ => Nat.zero_le _)
          have tot:=sum_erase_add univ e (mem_univ x); change A u≤_ at ub; change _=E at tot; omega
        simp [hi,(sym u x).mpr inB]
    obtain ⟨y,ne⟩ : ∃ y,y≠x := by
      by_contra! all; have sub : (univ:Finset I)⊆{x} := fun z _ => mem_singleton.mpr (all z)
      have h:=card_le_card sub; simp at h; omega
    have dx:=read x _ form x; have dy:=read x _ form y; simp only [ne,ite_true,ite_false] at dx dy
    have ad:=audit y; have one:=single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ x)
    change e x≤E at one; have xe : e x=L := by dsimp [e] at xp one ⊢; omega
    have dd : d=2*L*m i+L := by dsimp [e] at xe; omega
    exact ⟨ex,x,m i,dd,form,xe,fun y ne => by dsimp [e]; simp [read x _ form,ne,dd]⟩
  constructor
  · by_cases z : E=0; · exact Or.inl z
    by_contra! no; have h:=(small (by omega) (by omega)).1; omega
  · constructor
    · intro eq; exact (small (by omega) eq.le).2
    · rintro ⟨x,t,_,_,atX,other⟩; change (∑ y,e y)=L
      rw [←sum_erase_add univ e (mem_univ x),
        sum_eq_zero (fun y ym => other y (mem_erase.mp ym).1),atX,zero_add]

private def flip {I : Type*} [DecidableEq I] (i : I) (S : Finset I) :=
  if i ∈ S then S.erase i else insert i S
private def seqv {I : Type*} [DecidableEq I] (i : I) : Equiv.Perm (Finset I) where
  toFun := flip i
  invFun := flip i
  left_inv S := by by_cases m : i ∈ S <;> simp [flip,m]
  right_inv S := by by_cases m : i ∈ S <;> simp [flip,m]

private def chi {I : Type*} [DecidableEq I] (S A : Finset I) : ℤ := (-1)^((S ∩ A).card)

private theorem change {I : Type*} [DecidableEq I] (i : I) (S A : Finset I) :
    chi S (seqv i A)=if i ∈ S then -chi S A else chi S A := by
  have add (A : Finset I) (off : i ∉ A) :
      chi S (insert i A)=if i ∈ S then -chi S A else chi S A := by
    by_cases on : i ∈ S
    · have h : S ∩ insert i A=insert i (S ∩ A) := by ext x; simp; grind
      simp [chi,h,on,off,pow_succ]
    · have h : S ∩ insert i A=S ∩ A := by ext x; simp; grind
      simp [chi,h,on]
  change chi S (flip i A)=_; by_cases m : i ∈ A
  · have e:=add (A.erase i) (notMem_erase _ _); rw [insert_erase m] at e
    by_cases on : i ∈ S <;> simp_all [flip]
  · simpa [flip,m] using add A m

private theorem sign {I : Type*} [DecidableEq I] (S A : Finset I) : chi S A=1 ∨ chi S A= -1 := by
  dsimp [chi]; exact neg_one_pow_eq_or ..

private theorem cancel {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (s : S.Nonempty) :
    (∑ A : Finset I,chi S A)=0 := by
  obtain ⟨i,m⟩:=s; have eq:=Equiv.sum_comp (seqv i) (chi S)
  simp only [change,m,ite_true,sum_neg_distrib] at eq
  omega

private theorem ortho {I : Type*} [Fintype I] [DecidableEq I] (S T : Finset I) (ne : S ≠ T) :
    (∑ A : Finset I,chi S A*chi T A)=0 := by
  obtain ⟨i,m⟩ : ∃ i,¬(i ∈ S ↔ i ∈ T) := by by_contra! all; exact ne (Finset.ext all)
  have eq:=Equiv.sum_comp (seqv i) (fun A => chi S A*chi T A)
  have neg A : chi S (seqv i A)*chi T (seqv i A)= -(chi S A*chi T A) := by
    rw [change,change]; by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp_all
  simp only [neg,sum_neg_distrib] at eq; omega

/-- **Actual nonzero binary parity masks have the half-size and quarter-intersection geometry.**
Use all nonempty subsets of a finite coordinate set of size n plus two as
tests and as nonzero differences between binary secrets. A ticket detects a
difference when the intersection has odd cardinality. Each detecting set has
twice two to the power n masks; two distinct detecting sets have exactly two
to the power n in common. In particular the preceding excess classification
applies at L equal to two to the power n on the actual secret cube.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies binary probes.
The parity-audit geometry is local. Proved here. -/
theorem geometry (n : Nat) :
    let Mask:={S : Finset (Fin (n+2)) // S.Nonempty}
    let B: Mask → Finset Mask :=fun s => univ.filter (fun a => Odd ((s.1 ∩ a.1).card))
    Fintype.card Mask+1=4*2^n ∧ (∀ x y : Mask, x ∈ B y ↔ y ∈ B x) ∧
      (∀ i, (B i).card=2*2^n) ∧ ∀ i j, i≠j → (B i ∩ B j).card=2^n := by
  classical
  intro Mask B
  let U:= (univ : Finset (Finset (Fin (n+2)))).erase ∅
  have mem x : x ∈ U ↔ x.Nonempty := by simp [U,nonempty_iff_ne_empty]
  have size : Fintype.card (Finset (Fin (n+2)))=4*2^n := by
    simp [Fintype.card_finset,pow_succ]; ring
  have char (s a : Finset (Fin (n+2))) : chi s a=if Odd ((s∩a).card) then -1 else 1 := by
    rcases Nat.even_or_odd (s∩a).card with e|o
    · simp [chi,e.neg_one_pow,Nat.not_odd_iff_even.mpr e]
    · simp [chi,o.neg_one_pow,o]
  have sumMask (f : Finset (Fin (n+2)) → ℤ) (zero : f ∅=0) : (∑ a : Mask,f a.val)=∑ a,f a := by
    rw [←sum_subtype U mem f]; have h:=sum_erase_add univ f (mem_univ ∅)
    rw [zero,add_zero] at h; exact h
  have half (s : Mask) : (B s).card=2*2^n := by
    let q:=fun a : Finset (Fin (n+2)) => if Odd ((s.val ∩ a).card) then (1:ℤ) else 0
    have e a : 2*q a=1-chi s.val a := by rw [char]; dsimp [q]; split_ifs <;> norm_num
    have v:=sum_congr (s₁:=univ) rfl (fun a _ => e a)
    rw [←mul_sum,sum_sub_distrib,cancel _ s.prop] at v
    rw [←sumMask q (by simp [q])] at v
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_zero,size] at v
    dsimp only [q] at v; rw [sum_boole] at v; change 2*((B s).card:ℤ)=_ at v
    exact_mod_cast (by omega : ((B s).card:ℤ)=2*(2^n:Nat))
  refine ⟨?_,fun x y => by simp [B,inter_comm],half,?_⟩
  · have h : (∑ _x ∈ U,(1:Nat))=∑ _ : Mask,(1:Nat) := sum_subtype U mem _
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have t:=card_erase_add_one (s:=univ) (mem_univ (∅:Finset (Fin (n+2))))
    have ncard : U.card = Fintype.card Mask := by exact_mod_cast h
    rw [←ncard]; exact t.trans size
  · intro s t ne; let w:=fun a : Finset (Fin (n+2)) =>
      if Odd ((s.val ∩ a).card) ∧ Odd ((t.val ∩ a).card) then (1:ℤ) else 0
    have pair a : 4*w a=1-chi s.val a-chi t.val a+chi s.val a*chi t.val a := by
      dsimp [w]; rw [char,char]; by_cases sa : Odd ((s.val ∩ a).card) <;>
        by_cases ta : Odd ((t.val ∩ a).card) <;> simp [sa,ta]
    have z:=sum_congr (s₁:=univ) rfl (fun a _ => pair a)
    rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,cancel _ s.prop,cancel _ t.prop,
      ortho _ _ (fun e => ne (Subtype.ext e)),←sumMask w (by simp [w])] at z
    dsimp only [w] at z; rw [sum_boole] at z
    have equal : univ.filter (fun a : Mask => Odd ((s.val ∩ a.val).card) ∧
        Odd ((t.val ∩ a.val).card))=B s ∩ B t := by
      ext a; simp [B]
    rw [equal] at z
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_zero,add_zero,size] at z
    exact_mod_cast (by omega : ((B s ∩ B t).card:ℤ)=(2^n:Nat))

/-- **Build a book at every compatible target, with first positive excess for $L>0$.**
Take finitely many named tests and differences on the same set of names. Every
detecting set contains twice L names, where L is natural, and two distinct sets
meet in exactly L names. Choose one exceptional difference and any natural
baseline number of copies of every test. One further copy of every test in
its detecting set makes all other differences hit the baseline distance plus
L. The exceptional count equals that target plus L, strictly larger if $L>0$.
No other test is added.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary probes. This
sharp book construction is local. Proved here. -/
theorem attain {I : Type*} [Fintype I] [DecidableEq I] (B : I → Finset I) (L : ℕ)
    (half : ∀ i, (B i).card = 2 * L) (quarter : ∀ i j, i ≠ j → (B i ∩ B j).card = L)
    (x : I) (t : ℕ) :
    let m := fun i => t + (if i ∈ B x then 1 else 0)
    let d := 2 * L * t + L
    (∀ y, hits B m y = d + if y = x then L else 0) ∧ (∑ y, (hits B m y - d)) = L := by
  classical
  intro m d
  have h y : hits B m y = d + if y = x then L else 0 := by
    dsimp [hits,m,d]; rw [sum_add_distrib,sum_boole,filter_mem_eq_inter]
    rw [sum_const_nat (fun _ _ => rfl),half]; by_cases eq : y = x
    · subst y; simp [half]; omega
    · simp [eq,quarter y x eq]
  refine ⟨h,?_⟩
  have diff y : hits B m y-d=if y=x then L else 0 := by rw [h]; omega
  calc (∑ y, (hits B m y-d)) = ∑ y, (if y=x then L else 0) :=
         Finset.sum_congr (s₁:=univ) rfl (fun y _ => diff y)
       _ = L := by simp

end PanelExcess
