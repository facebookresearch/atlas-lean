/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Joint law of two minima under a shared random priority order -/

@[expose] public section
namespace TwoWinner
open Finset

/-- **An ordered sample chooses the first remaining label uniformly at each draw.**
With depth equal to the initial population, this samples a uniform priority order
without replacement. The callback evaluates the resulting list.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies probabilistic
branches. The finite sampler is local. Defined here. -/
noncomputable def mean {I : Type*} [DecidableEq I] : Nat → Finset I → (List I → ℚ) → ℚ
  | 0,_,f => f []
  | k+1,S,f => if S=∅ then f [] else (∑ i ∈ S,mean k (S.erase i) (fun w => f (i::w)))/S.card

/-- **The winner is the first label in the given menu in the priority order.**
Menus are sets; the order is shared, not resampled for the second menu.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random choices.
The menu observation is local. Defined here. -/
def win {I : Type*} [DecidableEq I] (A : Finset I) (w : List I) := w.find? (fun i => i ∈ A)

/-- **Exclusive first choices and a shared diagonal atom give the entire two-winner law.**
Let $U$ be the union of the two nonempty menus. For a proposed pair of winners,
multiplying its probability by $|U|$ gives one on the common diagonal, plus a term
$1/|B|$ when the first winner is outside $B$ and a term $1/|A|$ when the second
winner is outside $A$. The two uniform marginal winners are independent exactly for
disjoint menus or when at least one menu is a singleton.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic
branches. The joint distribution is local. Proved here. -/
theorem joint {I : Type*} [DecidableEq I] (A B : Finset I) (an : A.Nonempty) (bn : B.Nonempty) :
    let U := A ∪ B; let prob := mean U.card U
    let one := fun (x : I) => prob (fun w => if win A w=some x then 1 else 0)
    let two := fun (y : I) => prob (fun w => if win B w=some y then 1 else 0)
    let pair := fun x y => prob (fun w => if win A w=some x ∧ win B w=some y then 1 else 0)
    (∀ x ∈ A,one x=(1:ℚ)/A.card) ∧ (∀ y ∈ B,two y=(1:ℚ)/B.card) ∧
    (∀ x ∈ A,∀ y ∈ B,(U.card:ℚ)*pair x y=(if x=y then 1 else 0)+
      (if x ∈ B then 0 else (1:ℚ)/B.card)+(if y ∈ A then 0 else (1:ℚ)/A.card)) ∧
    ((∀ x ∈ A,∀ y ∈ B,pair x y=one x*two y) ↔ Disjoint A B ∨ A.card=1 ∨ B.card=1) := by
  classical
  intro U prob one two pair
  have pop (S : Finset I) (ne : S.Nonempty) (f : List I → ℚ) :
      mean S.card S f=(∑ i ∈ S,mean (S.card-1) (S.erase i) (fun w => f (i::w)))/S.card := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
    rw [e]; simp [mean,ne.ne_empty,e]
  have const (n) (S : Finset I) (v : ℚ) : mean n S (fun _ => v)=v := by
    induction n generalizing S with
    | zero => rfl
    | succ n ih => by_cases e : S=∅ <;> simp [mean,e,ih,nsmul_eq_mul]
  have first (k S) (H : Finset I) (h : H ⊆ S) (a) (am : a ∈ H) (sz : S.card=k) :
      mean k S (fun w => if win H w=some a then 1 else 0)=(1:ℚ)/H.card := by
    induction k generalizing S with
    | zero => have e : S=∅ := card_eq_zero.mp sz; have := h am; simp [e] at this
    | succ k ih =>
      have hh : H.Nonempty := ⟨a,am⟩; have ss : S.Nonempty := ⟨a,h am⟩; have ap := h am
      rw [←sz,pop S ss]; have nz : (S.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr ss).ne'
      apply (div_eq_iff nz).2
      have point (i) (im : i ∈ S) :
          mean (S.card-1) (S.erase i) (fun w => if win H (i::w)=some a then 1 else 0)=
            (if i=a then 1 else 0)+(if i ∈ H then 0 else 1/(H.card:ℚ)) := by
        by_cases hm : i ∈ H
        · simp [win,hm,const]
        · have sub : H ⊆ S.erase i := fun j jm => mem_erase.mpr ⟨by rintro rfl; contradiction,h jm⟩
          have eq := ih (S.erase i) sub (by rw [card_erase_of_mem im,sz]; omega)
          have ne : i≠a := by grind
          have head (w : List I) : win H (i::w)=win H w := by simp [win,hm]
          simp only [head,ite_eq_right ne,ite_eq_right hm,zero_add,sz,Nat.succ_sub_one]; exact eq
      simp_rw [sum_congr rfl point,sum_add_distrib]; simp only [sum_ite_eq',ap,ite_true]
      have tail : (∑ i ∈ S,if i ∈ H then (0:ℚ) else (1:ℚ)/H.card)=((S \ H).card:ℚ)/H.card := by
        rw [sum_ite]; simp [Finset.filter_notMem_eq_sdiff,nsmul_eq_mul,div_eq_mul_inv]
      rw [tail,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
      have nh : (H.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr hh).ne'
      field_simp; ring
  have ua : A ⊆ U := subset_union_left; have ub : B ⊆ U := subset_union_right
  have p1 (a) (am : a ∈ A) : one a=(1:ℚ)/A.card := first _ _ _ ua a am rfl
  have p2 (b) (bm : b ∈ B) : two b=(1:ℚ)/B.card := first _ _ _ ub b bm rfl
  have un : U.Nonempty := an.mono ua
  have nu : (U.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr un).ne'
  have na : (A.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr an).ne'
  have nb : (B.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr bn).ne'
  have formula (a) (am : a ∈ A) (b) (bm : b ∈ B) : (U.card:ℚ)*pair a b=
      (if a=b then 1 else 0)+(if a ∈ B then 0 else (1:ℚ)/B.card)+
        (if b ∈ A then 0 else (1:ℚ)/A.card) := by
    dsimp only [pair,prob]; rw [pop U un,mul_div_cancel₀ _ nu]
    let X : ℚ := (if a=b then 1 else 0)+(if a ∈ B then 0 else (1:ℚ)/B.card)
    let Y : ℚ := if b ∈ A then 0 else (1:ℚ)/A.card
    have point (i) (im : i ∈ U) : mean (U.card-1) (U.erase i) (fun w =>
        if win A (i::w)=some a ∧ win B (i::w)=some b then 1 else 0)=
        (if i=a then X else 0)+(if i=b then Y else 0) := by
      rcases mem_union.mp im with ai|bi
      · by_cases bi : i ∈ B
        · simp [win,ai,bi,const,X,Y]; split_ifs <;> simp_all
        · have sub : B ⊆ U.erase i := fun j jm => mem_erase.mpr ⟨by rintro rfl; contradiction,ub jm⟩
          have h := first (U.card-1) (U.erase i) B sub b bm (card_erase_of_mem im)
          have ib : i≠b := fun e => bi (e ▸ bm)
          by_cases eq : i=a
          · subst i; have hit (w) : win A (a::w)=some a := by simp [win,am]
            have miss (w) : win B (a::w)=win B w := by simp [win,bi]
            simpa only [hit,miss,eq_self,true_and,ite_true,ite_eq_right ib,X,ite_eq_right bi,
              zero_add,add_zero] using h
          · simp [win,ai,bi,eq,ib,const]
      · by_cases ai : i ∈ A
        · simp [win,ai,bi,const,X,Y]; split_ifs <;> simp_all
        · have sub : A ⊆ U.erase i := fun j jm => mem_erase.mpr ⟨by rintro rfl; contradiction,ua jm⟩
          have h := first (U.card-1) (U.erase i) A sub a am (card_erase_of_mem im)
          have ia : i≠a := fun e => ai (e ▸ am)
          by_cases eq : i=b
          · subst i; have hit (w) : win B (b::w)=some b := by simp [win,bm]
            have miss (w) : win A (b::w)=win A w := by simp [win,ai]
            simpa only [hit,miss,eq_self,and_true,ite_true,ite_eq_right ia,Y,ite_eq_right ai,
              zero_add] using h
          · simp [win,ai,bi,eq,ia,const]
    rw [sum_congr rfl point,sum_add_distrib]; simp [ua am,ub bm,X,Y]
  refine ⟨p1,p2,formula,?_⟩
  constructor
  · intro ind; by_contra! h; obtain ⟨nd,ca,cb⟩ := h
    obtain ⟨z,za,zb⟩ := not_disjoint_iff.mp nd; have f := formula z za z zb
    rw [ind z za z zb,p1 z za,p2 z zb] at f
    simp only [eq_self,ite_true,ite_eq_left za,ite_eq_left zb,add_zero] at f
    have eq : (U.card:ℚ)=A.card*B.card := by field_simp at f; linarith
    have eu : U.card=A.card*B.card := by exact_mod_cast eq
    have loss := card_union_add_card_inter A B; have non := card_pos.mpr ⟨z,mem_inter.mpr ⟨za,zb⟩⟩
    have al := card_pos.mpr an; have bl := card_pos.mpr bn
    change U.card+(A ∩ B).card=_ at loss
    have va : (2:Int) ≤ A.card := by exact_mod_cast (by omega : 2 ≤ A.card)
    have vb : (2:Int) ≤ B.card := by exact_mod_cast (by omega : 2 ≤ B.card)
    have le : A.card*B.card < A.card+B.card := by omega
    zify at le; nlinarith [mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr vb)]
  · intro cases' a am b bm; rw [p1 _ am,p2 _ bm]; apply (mul_left_cancel₀ nu)
    rw [formula a am b bm]; by_cases dis : Disjoint A B
    · have eq : a≠b := fun e => disjoint_left.mp dis am (e ▸ bm)
      have card : U.card=A.card+B.card := card_union_of_disjoint dis
      simp [eq,disjoint_left.mp dis am,disjoint_right.mp dis bm,card]; field_simp
    · obtain ⟨z,za,zb⟩ := not_disjoint_iff.mp dis; rcases cases' with bad|sa|sb
      · contradiction
      · have ea : A={a} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr am) (by simp [sa])).symm
        have az : a=z := (mem_singleton.mp (ea ▸ za)).symm
        have ab : a ∈ B := az ▸ zb
        have uc : U=B := union_eq_right.mpr (by simpa [ea] using ab)
        have ba : b ∈ A ↔ b=a := by rw [ea,mem_singleton]
        rw [uc,sa]; by_cases e : a=b
        · subst b; simp [ab,ba,nb]
        · simp [ab,ba,e,Ne.symm e,nb]
      · have eb : B={b} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr bm) (by simp [sb])).symm
        have bz : b=z := (mem_singleton.mp (eb ▸ zb)).symm
        have ba : b ∈ A := bz ▸ za
        have uc : U=A := union_eq_left.mpr (by simpa [eb] using ba)
        have ab : a ∈ B ↔ a=b := by rw [eb,mem_singleton]
        rw [uc,sb]; by_cases e : a=b
        · simp [e,bm,ba,na]
        · simp [ba,ab,e,na]

end TwoWinner
