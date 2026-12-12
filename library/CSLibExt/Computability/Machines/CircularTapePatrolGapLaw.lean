/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import MathlibExt.Combinatorics.Words.BalancedFactorExtremeReturns
import Mathlib.Tactic

/-! # Shortest closed head patrol on a ring of cells -/

@[expose] public section
namespace RingPatrol
open Finset EqualReturns

/-- **A visit list contains the successive lifted head positions, including both endpoints.**
A true move goes one cell clockwise and a false move one cell the other way. Addresses
are projected modulo the circumference only when checking coverage and closure.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit movements on a tape. Defined here. -/
def trace (a : Int) : List Bool → List Int
  | [] => [a] | b::s => a::trace (if b then a+1 else a-1) s

private theorem height_nil : height []=0 := by simp [height]

private theorem height_cons (b : Bool) (s : List Bool) :
    height (b::s)=(if b then 1 else -1)+height s := by
  cases b <;> simp [height] <;> omega

/-- **The best closed patrol is a full revolution or a return along a shortest covering arc.** The
circumference $N$ is positive, the home address is zero, and the required addresses are a finite
subset of the integer interval $[0,N)$. Add home as an endpoint at both $0$ and $N$. If $g$ is the
largest gap with no required address strictly between its endpoints, the least move count is
$\min(N,2(N-g))$. The displacement of a move list is its balance `EqualReturns.height`, the number
of clockwise moves minus the number of moves the other way. This includes the empty request set
and the one-cell tape. A closed patrol can have nonzero winding number.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
unit head motions. Proved here. -/
theorem tour (N : Nat) (pos : 0 < N) (S : Finset Nat) (bounded : ∀ x ∈ S, x < N) :
    let gap := fun (a b : Nat) => a≤b ∧ b≤N ∧ ∀ x ∈ S,x≤a ∨ b≤x
    let G := (range (N+1)).sup (fun a => (range (N+1)).sup fun b => if gap a b then b-a else 0)
    IsLeast {c : Nat | ∃ w : List Bool,w.length=c ∧ height w%(N : Int)=0 ∧
      ∀ x ∈ S,∃ z ∈ trace 0 w,z%(N : Int)=(x : Int)} (min N (2*(N-G))) := by
  classical
  intro gap G
  have directed (a : Int) (b : Bool) (n : Nat) :
      height (List.replicate n b)=(if b then (n:Int) else -(n:Int)) ∧
      ∀ j≤n,(if b then a+j else a-j) ∈ trace a (List.replicate n b) := by
    induction n generalizing a with
    | zero => cases b <;> simp [height_nil,trace]
    | succ n ih =>
      constructor
      · rw [List.replicate_succ,height_cons,(ih a).1]; cases b <;> simp; omega
      · intro j le; rw [List.replicate_succ,trace]; cases j with
        | zero => cases b <;> simp
        | succ j => apply List.mem_cons_of_mem; have less : j≤n := by omega
                    cases b
                    · simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
                        (ih (a-1)).2 j less
                    · simpa [add_assoc,add_comm,add_left_comm] using (ih (a+1)).2 j less
  have nd (s t : List Bool) : height (s++t)=height s+height t := by
    induction s with
    | nil => simp [height_nil]
    | cons b s ih => simp [height_cons,ih,add_assoc]
  have tailMem (a : Int) (p s : List Bool) {v : Int} (m : v ∈ trace (a+height p) s) :
      v ∈ trace a (p++s) := by
    induction p generalizing a with
    | nil => simpa [height_nil] using m
    | cons b p ih => apply List.mem_cons_of_mem; apply ih
                     cases b <;> simpa [height_cons,sub_eq_add_neg,add_assoc] using m
  have prefixMem (a : Int) (p s : List Bool) {v : Int} (m : v ∈ trace a p) :
      v ∈ trace a (p++s) := by
    induction p generalizing a with
    | nil => simp [trace] at m; subst v; cases s <;> simp [trace]
    | cons b p ih => simp only [List.cons_append,trace,List.mem_cons] at m ⊢
                     exact m.imp_right (ih _)
  let score (a b : Nat) := if gap a b then b-a else 0
  let D := range (N+1); have ne : D.Nonempty := ⟨0,by simp [D]⟩
  have supremum (f : Nat → Nat) : ∃ j ∈ D,f j=D.sup f := by
    obtain ⟨j,m,z⟩ := exists_max_image D f ne
    exact ⟨j,m,le_antisymm (le_sup m) (Finset.sup_le z)⟩
  obtain ⟨a,am,atMax⟩ := supremum (fun a => D.sup (score a))
  obtain ⟨b,bm,bMax⟩ := supremum (score a)
  have ga : score a b=G := bMax.trans atMax
  have nonzero : 1≤G := by
    have g : gap 0 1 := ⟨by omega,pos,fun _ _ => by omega⟩
    have l : score 0 1≤D.sup (score 0) := le_sup (mem_range.mpr (by omega))
    exact (show 1≤D.sup (score 0) by simpa [score,g] using l).trans
      (le_sup (s:=D) (f:=fun a => D.sup (score a)) (mem_range.mpr (by omega)))
  have good : gap a b := by by_contra no; simp [score,no] at ga; omega
  have width : b-a=G := by simpa [score,good] using ga
  have cover : ∃ s : List Bool,s.length=2*(N-G) ∧ height s=0 ∧
      ∀ x ∈ S,∃ z ∈ trace 0 s,z%(N:Int)=x := by
    let l := N-b; let m := l+a; let L := List.replicate l false; let M := List.replicate m true
    let R := List.replicate a false
    have c := good.2.1; have ab := good.1
    have lh := (directed 0 false l).1; have mh := (directed 0 true m).1
    have rh := (directed 0 false a).1
    refine ⟨L++(M++R),by simp [L,M,R,m,l]; omega,by simp [nd,L,M,R,lh,mh,rh,m],?_⟩
    intro x xm; let z : Int := if x≤a then x else (x:Int)-N
    have cz := good.2.2 x xm; have xn := bounded x xm
    have lo : -(l:Int)≤z := by dsimp [z,l]; split_ifs <;> omega
    have hi : z≤a := by dsimp [z]; split_ifs <;> omega
    let j := (z+l).toNat; have zj : (j:Int)=z+l := Int.toNat_of_nonneg (by omega)
    have jl : j≤m := by dsimp [m]; omega
    refine ⟨z,tailMem 0 L _ (prefixMem _ M R ?_),?_⟩
    · have h := (directed (0+height L) true m).2 j jl; dsimp only [M]
      convert h using 1; simp [L,lh,zj]
    · dsimp [z]; split_ifs <;>
        simp [Int.emod_eq_of_lt (by omega : (0:Int)≤x) (by omega : (x:Int)<N)]
  have full : ∃ s : List Bool,s.length=N ∧ height s%(N:Int)=0 ∧
      ∀ x ∈ S,∃ z ∈ trace 0 s,z%(N:Int)=x := by
    refine ⟨List.replicate N true,by simp,by simp [(directed 0 true N).1],?_⟩; intro x xm
    have v := (directed 0 true N).2 x (bounded _ xm).le
    exact ⟨x,by simpa using v,Int.emod_eq_of_lt (by omega) (by have := bounded _ xm; omega)⟩
  constructor
  · rcases le_total N (2*(N-G)) with h|h
    · simpa [min_eq_left h] using full
    · obtain ⟨s,len,cl,ok⟩ := cover; exact ⟨s,len.trans (min_eq_right h).symm,by simp [cl],ok⟩
  · rintro _ ⟨s,rfl,cl,ok⟩; by_cases long : N≤s.length; · exact (min_le_left ..).trans long
    have steps (v : List Bool) : height v=(v.count true:Int)-(v.count false:Int) ∧
        v.count true+v.count false=v.length := by
      refine ⟨rfl,?_⟩
      induction v with | nil => simp | cons b v ih => cases b <;> simp <;> omega
    have sz := steps s; have zero : height s=0 := by
      obtain ⟨k,e⟩ := Int.dvd_of_emod_eq_zero cl; rcases lt_trichotomy k 0 with lt|eq|gt
      · exfalso
        have := Int.mul_le_mul_of_nonneg_left (by omega : k≤-1) (by omega : 0≤(N:Int)); omega
      · simp [e,eq]
      · exfalso
        have := Int.mul_le_mul_of_nonneg_left (by omega : 1≤k) (by omega : 0≤(N:Int)); omega
    have cut (v : List Bool) (a x : Int) (m : x ∈ trace a v) :
        ∃ i≤v.length,x=a+height (v.take i) := by
      induction v generalizing a with
      | nil => have eq : x=a := by simpa [trace] using m
               exact ⟨0,by simp,by simp [height_nil,eq]⟩
      | cons b v ih => rcases List.mem_cons.mp m with e|m
                       · exact ⟨0,by simp,by simp [height_nil,e]⟩
                       · obtain ⟨i,le,eq⟩ := ih _ m; refine ⟨i+1,by simp; omega,?_⟩
                         cases b <;> simp [height_cons] at eq ⊢ <;> omega
    let V := (trace 0 s).toFinset; have home : (0:Int) ∈ V := by cases s <;> simp [V,trace]
    let l := V.min' ⟨0,home⟩; let r := V.max' ⟨0,home⟩
    have lm := min'_mem V ⟨0,home⟩; have rm := max'_mem V ⟨0,home⟩
    have lr : l≤0 ∧ 0≤r := ⟨min'_le _ _ home,le_max' _ _ home⟩
    have bound (x) (xm : x ∈ V) (y) (ym : y ∈ V) : 2*(y-x)≤s.length := by
      obtain ⟨i,_,ex⟩ := cut s 0 x (List.mem_toFinset.mp xm)
      obtain ⟨j,_,ey⟩ := cut s 0 y (List.mem_toFinset.mp ym)
      have eqi := (steps (s.take i)).1; have eqj := (steps (s.take j)).1
      have sub (i j : Nat) (le : i≤j) (c : Bool) : (s.take i).count c≤(s.take j).count c := by
        have h := List.take_sublist (l:=s.take j) i; rw [List.take_take,min_eq_left le] at h
        exact h.count_le _
      have ci := (List.take_sublist (l:=s) i).count_le false
      have cj := (List.take_sublist (l:=s) j).count_le true
      rcases le_total i j with h|h
      · have := sub i j h false; omega
      · have := sub j i h true; omega
    have span := bound l lm r rm; let A := r.toNat; let B := (N+l).toNat
    have gn : gap A B := by
      refine ⟨by dsimp [A,B]; omega,by dsimp [B]; omega,?_⟩; intro x xm
      obtain ⟨v,vm,eq⟩ := ok x xm; have low : l≤v := min'_le _ _ (List.mem_toFinset.mpr vm)
      have high : v≤r := le_max' _ _ (List.mem_toFinset.mpr vm)
      by_cases sign : 0≤v
      · left; rw [Int.emod_eq_of_lt sign (by omega)] at eq; dsimp [A]; omega
      · right; have mod : v%(N:Int)=(v+N)%(N:Int) := (Int.add_emod_right ..).symm
        rw [mod,Int.emod_eq_of_lt (by omega) (by omega)] at eq; dsimp [B]; omega
    have lim : score A B≤G :=
      (le_sup (s:=D) (f:=score A) (mem_range.mpr (by dsimp [B]; omega))).trans
      (le_sup (s:=D) (f:=fun a => D.sup (score a)) (mem_range.mpr (by dsimp [A]; omega)))
    rw [show score A B=B-A from ite_eq_left gn] at lim; apply (min_le_right ..).trans
    dsimp [A,B] at lim; omega

end RingPatrol
