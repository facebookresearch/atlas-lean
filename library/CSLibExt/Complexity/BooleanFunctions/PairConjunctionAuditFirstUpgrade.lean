/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # A first improvement in pair-query distance on a fixed-size Boolean slice -/

@[expose] public section
namespace PairUpgrade
open Finset

/-- **Count the pair tests whose Boolean conjunction changes between two candidate secrets.**
A secret is the finite set of active coordinates. The query on two distinct
names returns one exactly when both are active. Repetitions are allowed and
priced by their multiplicity; only pairs lying inside just one secret count.
Weights can be summed in any commutative additive monoid. The formula uses
no choice of orientation for the two names of a query.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit probes. The
pair-conjunction distance is local. Defined here. -/
def distance {I W : Type*} [DecidableEq I] [AddCommMonoid W] (w : Finset I → W) (A B : Finset I) :=
  (∑ e ∈ A.powersetCard 2 \ B.powersetCard 2, w e) +
    ∑ e ∈ B.powersetCard 2 \ A.powersetCard 2, w e

private theorem count {I : Type*} [DecidableEq I] (A B : Finset I) (t : ℕ) :
    distance (fun _ => t) A B =
      (A.card.choose 2-(A ∩ B).card.choose 2)*t + (B.card.choose 2-(A ∩ B).card.choose 2)*t := by
  simp only [distance,sum_const,nsmul_eq_mul,card_sdiff,←powersetCard_inter,card_powersetCard]
  rw [inter_comm B A]; simp

private theorem plus {I : Type*} [DecidableEq I] (A B : Finset I) (x y : Finset I → ℕ) :
    distance (fun e => x e+y e) A B=distance x A B+distance y A B := by
  simp [distance,sum_add_distrib]; omega

private theorem touching {I : Type*} [DecidableEq I] (S : Finset I) (i j : I)
    (si : i ∉ S) (ne : i ≠ j) (A : Finset I) :
    A ∈ (insert i S).powersetCard 2 \ (insert j S).powersetCard 2 ↔
      ∃ k ∈ S,A={i,k} := by
  simp only [mem_sdiff,mem_powersetCard]; constructor
  · rintro ⟨⟨sub,sz⟩,off⟩
    have im : i ∈ A := by
      by_contra no; apply off; refine ⟨?_,sz⟩; intro v vm
      exact mem_insert_of_mem ((mem_insert.mp (sub vm)).resolve_left (fun eq => no (eq ▸ vm)))
    obtain ⟨a,b,n,rfl⟩:=card_eq_two.mp sz; simp only [mem_insert,mem_singleton] at im
    rcases im with rfl|rfl
    · have t:=sub (mem_insert_of_mem (mem_singleton_self b))
      exact ⟨b,(mem_insert.mp t).resolve_left n.symm,rfl⟩
    · have t:=sub (mem_insert_self ..)
      exact ⟨a,(mem_insert.mp t).resolve_left n,Finset.pair_comm ..⟩
  · rintro ⟨k,m,rfl⟩; have ik : i ≠ k := fun e => si (e ▸ m)
    refine ⟨⟨by simp [m],card_pair ik⟩,?_⟩; intro ⟨sub,_⟩
    have v:=sub (mem_insert_self ..); simp [ne,si] at v

private theorem hit {I : Type*} [DecidableEq I] (S : Finset I) (i j : I)
    (si : i ∉ S) (sj : j ∉ S) (ne : i ≠ j) (w : Finset I → ℕ) :
    0<distance w (insert i S) (insert j S) ↔ ∃ k ∈ S,0<w {i,k} ∨ 0<w {j,k} := by
  dsimp [distance]; rw [Nat.add_pos_iff_pos_or_pos]
  simp only [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    touching S i j si ne,touching S j i sj ne.symm]; constructor <;> grind

/-- **The first extra distance unit is equivalent to forbidding one all-missing rectangle.**
The secret has exactly k plus three active coordinates in a finite population.
Every pair already has the same positive integer number of tickets. Extra
multiplicities are arbitrary natural numbers. All distinct secrets beat the
old swap distance of twice the baseline times k plus two precisely if no two
coordinates have k plus two *other* common nonneighbors in the added pairs.
Equivalently each choice of that many companions must contain a bought pair
from one of the two swapped endpoints. Extra copies on an already added pair
are immaterial for this first gain. For three active coordinates this forbids
a four-cycle in the missing-pair graph. The criterion also covers empty
comparison families without assuming that a swap exists.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input probes. The
sharp first-upgrade obstruction is local. Proved here. -/
theorem upgrade {I : Type*} [Fintype I] [DecidableEq I] (k t : ℕ) (tp : 0 < t) (w : Finset I → ℕ) :
    (∀ A B : Finset I, A.card=k+3 → B.card=k+3 → A≠B →
        2*(k+2)*t < distance (fun e => t+w e) A B) ↔
      ∀ i j : I,i≠j → ((univ.erase i \ {j}).filter
        (fun v => w {i,v}=0 ∧ w {j,v}=0)).card ≤ k+1 := by
  classical
  let common:=fun i j : I => (univ.erase i \ {j}).filter (fun v => w {i,v}=0 ∧ w {j,v}=0)
  have member v i j : v ∈ common i j ↔ v≠i ∧ v≠j ∧ w {i,v}=0 ∧ w {j,v}=0 := by
    simp [common,and_assoc]
  have level : (k+3).choose 2 = (k+2).choose 2+(k+2) := by
    rw [Nat.choose_succ_succ (k+2) 1,Nat.choose_one_right]; exact Nat.add_comm ..
  have adjacent (A B : Finset I) (a : A.card=k+3) (b : B.card=k+3) (c : (A∩B).card=k+2) :
      distance (fun _ => t) A B=2*(k+2)*t := by rw [count,a,b,c,level]; simp; ring
  constructor
  · intro pass i j ne; change (common i j).card≤_; by_contra! many
    obtain ⟨S,sub,sz⟩:=exists_subset_card_eq (s:=common i j) (n:=k+2) (by omega)
    have off : i ∉ S ∧ j ∉ S := ⟨fun m => ((member ..).mp (sub m)).1 rfl,
      fun m => ((member ..).mp (sub m)).2.1 rfl⟩
    have a : (insert i S).card=k+3 := by simp [off.1,sz]
    have b : (insert j S).card=k+3 := by simp [off.2,sz]
    have c : insert i S ∩ insert j S=S := by ext x; simp; grind
    have diff : insert i S≠insert j S := fun eq =>
      off.1 ((mem_insert.mp (eq ▸ mem_insert_self i S)).resolve_left ne)
    have p:=pass _ _ a b diff; rw [plus _ _ (fun _ => t) w,adjacent _ _ a b (by rw [c,sz])] at p
    have h:=((hit S i j off.1 off.2 ne w).mp (by omega)); obtain ⟨v,m,left|right⟩:=h <;>
      obtain ⟨_,_,u,vv⟩:=(member ..).mp (sub m) <;> omega
  · intro rule A B a b ne; rw [plus _ _ (fun _ => t) w]
    let S:=A∩B; have left : S⊆A := inter_subset_left; have right : S⊆B := inter_subset_right
    have low : S.card<k+3 := by
      have l:=card_le_card left; by_contra! high
      have x:=eq_of_subset_of_card_le left (by omega)
      have y:=eq_of_subset_of_card_le right (by omega)
      exact ne (x.symm.trans y)
    by_cases c : S.card=k+2
    · have split (Z : Finset I) (cap : Z.card=k+3) (sub : S⊆Z) : ∃ v,v ∉ S ∧ insert v S=Z := by
        have z : (Z \ S).card=1 := by rw [card_sdiff_of_subset sub,cap,c]; omega
        obtain ⟨v,patch⟩:=card_eq_one.mp z; have m : v ∈ Z \ S := patch ▸ mem_singleton_self v
        refine ⟨v,(mem_sdiff.mp m).2,?_⟩; ext x
        have h : x ∈ Z \ S ↔ x=v := by rw [patch,mem_singleton]
        simp only [mem_sdiff] at h; simp only [mem_insert]; grind
      obtain ⟨i,si,ai⟩:=split A a left; obtain ⟨j,sj,bj⟩:=split B b right
      have ij : i≠j := by rintro rfl; exact ne (ai.symm.trans bj)
      have ex : ∃ v ∈ S,0<w {i,v} ∨ 0<w {j,v} := by
        by_contra! all; have sub : S⊆common i j := by
          intro v m; have vals:=all v m
          exact (member ..).2 ⟨fun eq => si (eq ▸ m),fun eq => sj (eq ▸ m),by omega,by omega⟩
        have h:=card_le_card sub; have r:=rule i j ij; change (common i j).card≤_ at r; omega
      have h:=(hit S i j si sj ij w).2 ex; rw [ai,bj] at h; rw [adjacent A B a b c]; omega
    · have sz : S.card≤k+1 := by omega
      have cmp:=Nat.choose_le_choose 2 sz
      have step : (k+2).choose 2=(k+1).choose 2+(k+1) := by
        rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]; exact Nat.add_comm ..
      have strict : k+2 < (k+3).choose 2-S.card.choose 2 := by omega
      have h:=Nat.mul_lt_mul_of_pos_right strict tp; rw [count,a,b]
      change _ < ((k+3).choose 2-S.card.choose 2)*t+((k+3).choose 2-S.card.choose 2)*t+_
      rw [Nat.mul_assoc]; omega

private theorem sampling {I : Type*} (T : Finset I) (r : ℕ) (sz : r + 1 ≤ T.card)
    (f : I → ℝ) (all : ∀ S ∈ T.powersetCard (r + 1), 0 ≤ ∑ x ∈ S, f x) : 0 ≤ ∑ x ∈ T, f x := by
  classical
  have h:=sum_nonneg all
  have expand S (sm : S ∈ T.powersetCard (r+1)) :
      (∑ x ∈ S,f x)=∑ x ∈ T,if x ∈ S then f x else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (mem_powersetCard.mp sm).1]
  rw [sum_congr rfl expand,sum_comm] at h
  have col x (xm : x ∈ T) :
      (∑ S ∈ T.powersetCard (r+1),if x ∈ S then f x else 0)=((T.card-1).choose r:ℝ)*f x := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]; congr 1
    have c:=card_filter_powersetCard_subset {x} T (r+1) (singleton_subset_iff.mpr xm) (by simp)
    simpa using c
  rw [sum_congr rfl col,←mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Nat.choose_pos (show r≤T.card-1 by omega))

private theorem sw {I : Type*} [DecidableEq I] (w : Finset I → ℝ) (S : Finset I) (i j : I)
    (off : i ∉ S) (ne : i ≠ j) :
    (∑ e ∈ (insert i S).powersetCard 2 \ (insert j S).powersetCard 2,w e)=
      ∑ x ∈ S,w {i,x} := by
  have rep : (insert i S).powersetCard 2 \ (insert j S).powersetCard 2=
      S.image (fun x => {i,x}) := by
    ext e; rw [touching S i j off ne,mem_image]; grind
  rw [rep,sum_image]; intro x xm y ym eq
  have m : x ∈ ({i,y}:Finset I) := by
    change ({i,x}:Finset I)={i,y} at eq; rw [←eq]; simp
  exact mem_singleton.mp ((mem_insert.mp m).resolve_left (fun a => off (a ▸ xm)))

/-- **Uniform weights uniquely maximize worst pair-conjunction distance at a fixed budget.**
Use a finite population of at least five named coordinates. A secret consists
of k plus two active names, with at least one inactive name. A test returns
the conjunction of one unordered pair; compare real weights with the same
total as the uniform table of nonnegative weight t on every distinct pair.
Summing the budget over ordered distinct pairs simply charges both tables
twice. Every two different secrets are separated by at least twice t times
k plus one exactly when every pair has weight t. Diagonal and nonpair entries
are never measured. Nonnegative weights give the ordinary fractional design;
the rigidity implication even allows signed rivals.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint draft supplies bit probes.
The fixed-slice rigidity test is local. Proved here. -/
theorem uniform {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (large : 5 ≤ Fintype.card I)
    (room : k + 3 ≤ Fintype.card I) (t : ℝ) (tp : 0 ≤ t) (w : Finset I → ℝ)
    (budget : (∑ i, ∑ j ∈ univ.erase i, w {i, j}) = ∑ i : I, ∑ _j ∈ univ.erase i, t) :
    (∀ A B : Finset I, A.card=k+2 → B.card=k+2 → A≠B → 2*(k+1:ℕ)*t≤distance w A B) ↔
      ∀ i j : I, i≠j → w {i,j}=t := by
  classical
  let g:=fun i j : I => if i=j then (0:ℝ) else w {i,j}-t
  let row:=fun i => ∑ j,g i j
  have sym i j : g i j=g j i := by by_cases eq : i=j <;> simp [g,eq,Ne.symm,Finset.pair_comm]
  have diag i : g i i=0 := by simp [g]
  have del (f : I → ℝ) (i : I) : (∑ j ∈ univ.erase i,f j)=(∑ j,f j)-f i := by
    have h:=sum_erase_add univ f (mem_univ i); linarith
  have rows i : row i=(∑ j ∈ univ.erase i,w {i,j})-(∑ _j ∈ univ.erase i,t) := by
    dsimp only [row]; rw [←sum_sub_distrib,←sum_erase_add univ (g i) (mem_univ i),diag,add_zero]
    apply sum_congr rfl; intro j jm; simp [g,Ne.symm (mem_erase.mp jm).1]
  have total : (∑ i,row i)=0 := by simp_rw [rows]; rw [sum_sub_distrib,budget,sub_self]
  constructor
  · intro pass
    have pair i j (ne : i≠j) : 2*g i j≤row i+row j := by
      let T:=(univ.erase i).erase j
      have jm : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
      have sz : T.card=Fintype.card I-2 := by simp [T,card_erase_of_mem jm]; omega
      have good S (sm : S ∈ T.powersetCard (k+1)) : 0≤∑ x ∈ S,(g i x+g j x) := by
        obtain ⟨sub,num⟩:=mem_powersetCard.mp sm
        have off : i ∉ S ∧ j ∉ S := ⟨fun m => (mem_erase.mp (mem_erase.mp (sub m)).2).1 rfl,
          fun m => (mem_erase.mp (sub m)).1 rfl⟩
        have distinct : insert i S ≠ insert j S := fun eq => off.1
          ((mem_insert.mp (eq ▸ mem_insert_self i S)).resolve_left ne)
        have h:=pass (insert i S) (insert j S) (by simp [off.1,num]) (by simp [off.2,num]) distinct
        rw [distance,sw w S i j off.1 ne,sw w S j i off.2 ne.symm] at h
        have rewrite' x (xm : x ∈ S) : g i x+g j x=(w {i,x}+w {j,x})-(t+t) := by
          have a : i≠x := fun eq => off.1 (eq ▸ xm); have b : j≠x := fun eq => off.2 (eq ▸ xm)
          simp [g,a,b]; ring
        rw [sum_congr rfl rewrite',sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,num]
        push_cast at *; linarith
      have s:=sampling T k (by omega) _ good
      have one a : (∑ x ∈ T,g a x)=row a-g a i-g a j := by
        have h:=sum_erase_add (univ.erase i) (g a) jm; rw [del] at h; dsimp [T,row]; linarith
      rw [sum_add_distrib,one,one,diag,diag,sym j i] at s; linarith
    have nn i : 0≤row i := by
      have b:=sum_le_sum (s:=univ.erase i) (fun j jm => pair i j (mem_erase.mp jm).1.symm)
      rw [←mul_sum,del,sum_add_distrib,sum_const,nsmul_eq_mul,del,total,diag] at b
      have n : ((univ.erase i).card:ℝ) > 3 := by
        exact_mod_cast (show 3<(univ.erase i).card by simp; omega)
      change 2*(row i-0)≤_*row i+(0-row i) at b
      by_contra! neg; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr n) neg]
    have z i : row i=0 := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp total i (mem_univ _)
    have le i j : g i j≤0 := by
      by_cases eq : i=j; · simp [eq,diag]
      have a:=pair i j eq; rw [z,z] at a; linarith
    intro i j ne
    have sm : (∑ x,-g i x)=0 := by rw [sum_neg_distrib]; change -row i=0; rw [z,neg_zero]
    have zero:=(sum_eq_zero_iff_of_nonneg (fun x _ => neg_nonneg.mpr (le i x))).mp sm j (mem_univ j)
    dsimp [g] at zero; rw [ite_eq_right ne] at zero; linarith
  · intro same A B a b ne
    have on (C D : Finset I) (e : Finset I)
        (em : e ∈ C.powersetCard 2 \ D.powersetCard 2) : w e=t := by
      obtain ⟨i,j,ij,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp (mem_sdiff.mp em).1).2
      exact same i j ij
    rw [distance,sum_congr rfl (on A B),sum_congr rfl (on B A),sum_const,sum_const]
    simp only [card_sdiff,←powersetCard_inter,card_powersetCard,a,b,inter_comm B A,nsmul_eq_mul]
    have size : (A∩B).card≤k+1 := by
      have sa : A∩B⊆A := inter_subset_left; have sb : A∩B⊆B := inter_subset_right
      by_contra! m; exact ne ((eq_of_subset_of_card_le sa (by omega)).symm.trans
        (eq_of_subset_of_card_le sb (by omega)))
    have m:=Nat.choose_le_choose 2 size
    have c : (k+2).choose 2=(k+1).choose 2+(k+1) := by
      rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]; exact Nat.add_comm ..
    have v : (k+1:ℝ)≤↑((k+2).choose 2-(A∩B).card.choose 2) := by exact_mod_cast (by omega : k+1≤_)
    push_cast; nlinarith [mul_le_mul_of_nonneg_right v tp]

/-- **Minimum extra pair-ticket cost is complementary to the largest allowed missing graph.**
Use a finite population and secrets of k plus three names. A positive integer
baseline is already present on every unordered pair. Each further ticket
costs one. An extra budget B can improve every distance beyond the uniform
swap bound exactly when a graph of missing pairs leaves at most B pairs
outside it and no two distinct names have k plus two other common neighbors
in that graph. In particular, for three active names the least number of
extra tickets is the total pair count minus the largest four-cycle-free edge
count. This concerns the first distance gain, not subsequent gains.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies input queries.
The first-gain budget equivalence is local. Proved here. -/
theorem budget {I : Type*} [Fintype I] [DecidableEq I] (k t B : ℕ) (tp : 0 < t) :
    let E := (univ : Finset I).powersetCard 2
    (∃ w : Finset I → ℕ, (∑ z ∈ E,w z)≤B ∧
      ∀ A C : Finset I,A.card=k+3 → C.card=k+3 → A≠C →
        2*(k+2)*t<distance (fun z => t+w z) A C) ↔
      ∃ M ⊆ E, E.card-M.card≤B ∧ ∀ i j : I,i≠j →
        ((univ.erase i \ {j}).filter (fun v => {i,v} ∈ M ∧ {j,v} ∈ M)).card≤k+1 := by
  classical
  intro E; constructor
  · rintro ⟨w,cost,good⟩; let M:=E.filter (fun z => w z=0)
    have sub : M⊆E := filter_subset ..
    refine ⟨M,sub,?_,?_⟩
    · have h : (E \ M).card ≤ ∑ z ∈ E \ M,w z := by
        rw [card_eq_sum_ones]; apply sum_le_sum; intro z zm
        have no : w z≠0 := fun eq => (mem_sdiff.mp zm).2 (mem_filter.mpr ⟨(mem_sdiff.mp zm).1,eq⟩)
        omega
      rw [card_sdiff_of_subset sub] at h
      exact h.trans
        ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans cost)
    · intro i j ne; apply le_trans (card_le_card ?_) ((upgrade k t tp w).mp good i j ne)
      intro v vm; obtain ⟨yes,a,b⟩:=mem_filter.mp vm
      exact mem_filter.mpr ⟨yes,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  · rintro ⟨M,sub,cost,test⟩; let w:=fun z : Finset I => if z ∈ M then 0 else 1
    refine ⟨w,?_,(upgrade k t tp w).mpr ?_⟩
    · have h : (∑ z ∈ E,w z)=(E \ M).card := by simp [w,sum_ite,sdiff_eq_filter]
      rw [h,card_sdiff_of_subset sub]; exact cost
    · intro i j ne; simpa [w] using test i j ne

end PairUpgrade
