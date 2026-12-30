/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Iterate
import Mathlib.Tactic

/-! # Earliest subsequence cursors over a repeated text -/

@[expose] public section
namespace RepeatCursor
open Function

/-- **An embedding lies between a starting cursor and an exclusive finishing bound.**
Letters are taken at strictly increasing positions of the text, with any skipped
positions ignored.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
subsequences and word positions. This cursor formulation is local. Defined here. -/
def Fits {A : Type*} (text : Nat → A) (x : Nat) : List A → Nat → Prop
  | [],y => x ≤ y | a::s,y => ∃ j,x ≤ j ∧ text j=a ∧ Fits text (j+1) s y

open scoped Classical in
/-- **One greedy step finishes immediately after the earliest matching position.**
The fallback leaves the cursor unchanged; the theorem assumes every requested letter
occurs arbitrarily far out, so the fallback is never used there.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered text positions. The greedy cursor is local. Defined here. -/
noncomputable def step {A : Type*} (text : Nat → A) (a : A) (x : Nat) :=
  if h : ∃ j,x ≤ j ∧ text j=a then Nat.find h+1 else x

/-- **Greedy repeated embedding has eventually periodic displacement with a common winding rate.**
For one target block, greedy computes the earliest finishing cursor. Beyond a bounded
transient its iterates repeat a residue cycle with a fixed whole-period advance.
Every two periodic residue trajectories have the same advance per block, even if they
have different cycle lengths or lie at different addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives word
indices and subsequences. The periodic cursor and drift are local. Proved here. -/
theorem drift {A : Type*} (text : Nat → A) (n : Nat) (pos : 0 < n)
    (period : ∀ j, text (j + n) = text j) (block : List A)
    (live : ∀ a ∈ block, ∀ x, ∃ j, x ≤ j ∧ text j = a) :
    let F := fun x => block.foldl (fun k a => step text a k) x
    (∀ k x y,Fits text x (List.replicate k block).flatten y ↔ F^[k] x ≤ y) ∧
      (∀ x,∃ t < n,∃ p,0 < p ∧ p ≤ n ∧ ∃ a,∀ k,F^[t+k*p] x=F^[t] x+k*(a*n)) ∧
      ∀ x y p q a b,0 < p → 0 < q → F^[p] x=x+a*n → F^[q] y=y+b*n → a*q=b*p := by
  classical
  intro F
  have single {a} (m : a ∈ block) (x) :
      x < step text a x ∧ text (step text a x-1)=a ∧
      ∀ j,x ≤ j → text j=a → step text a x ≤ j+1 := by
    obtain h := live a m x; rw [step,dite_eq_left h]; have spec := Nat.find_spec h
    exact ⟨by omega,by simpa using spec.2,fun j le eq => Nat.succ_le_succ (Nat.find_min' h ⟨le,eq⟩)⟩
  have monoStep {a} (m : a ∈ block) : Monotone (step text a) := by
    intro x y le; have ⟨h,at',_⟩ := single m y
    have bound := (single m x).2.2 _ (by omega) at'; omega
  have shiftStep {a} (m : a ∈ block) (x) : step text a (x+n)=step text a x+n := by
    let u := step text a x; let v := step text a (x+n)
    obtain ⟨(hu : x < u),au,minU⟩ := single m x
    obtain ⟨(hv : x+n < v),av,minV⟩ := single m (x+n)
    have left := minV (u-1+n) (by omega) (by rw [period]; exact au)
    have right := minU (v-1-n) (by omega) (by rw [←period,show v-1-n+n=v-1 by omega]; exact av)
    change v=u+n; change u ≤ _ at right; change v ≤ _ at left; omega
  have foldLaw (s : List A) (sub : ∀ a ∈ s,a ∈ block) :
      let G := fun x => s.foldl (fun k a => step text a k) x
      Monotone G ∧ (∀ x,x ≤ G x ∧ G (x+n)=G x+n) ∧ ∀ x y,Fits text x s y ↔ G x ≤ y := by
    intro G; induction s with
    | nil => exact ⟨fun _ _ h => h,fun _ => ⟨le_rfl,rfl⟩,fun _ _ => Iff.rfl⟩
    | cons a s ih =>
      have m := sub a (by simp); obtain ⟨mono,props,iff'⟩ := ih (fun b bm => sub b (by simp [bm]))
      refine ⟨mono.comp (monoStep m),?_,?_⟩
      · intro x; refine ⟨(single m x).1.le.trans (props _).1,?_⟩
        change s.foldl _ (step text a (x+n))=_; rw [shiftStep m]; exact (props _).2
      · intro x y; constructor
        · rintro ⟨j,le,eq,h⟩; exact (mono ((single m x).2.2 j le eq)).trans ((iff' ..).1 h)
        · intro h; have ⟨lt,eq,_⟩ := single m x; refine ⟨step text a x-1,by omega,eq,(iff' ..).2 ?_⟩
          rwa [show step text a x-1+1=step text a x by omega]
  obtain ⟨mono,props,fit⟩ := foldLaw block (fun _ m => m)
  have cat (u v : List A) (x y) : Fits text x (u++v) y ↔ ∃ z,Fits text x u z ∧ Fits text z v y := by
    have weaken (v : List A) {a b c} (ab : a ≤ b) (h : Fits text b v c) : Fits text a v c := by
      cases v with
      | nil => exact ab.trans h
      | cons x v => obtain ⟨j,le,e,r⟩ := h; exact ⟨j,ab.trans le,e,r⟩
    induction u generalizing x with
    | nil => exact ⟨fun h => ⟨x,le_rfl,h⟩,fun ⟨_,a,b⟩ => weaken v a b⟩
    | cons a u ih =>
      change (∃ j,x ≤ j ∧ text j=a ∧ Fits text (j+1) (u++v) y) ↔ _
      simp_rw [ih]; constructor
      · rintro ⟨j,l,e,z,f,g⟩; exact ⟨z,⟨j,l,e,f⟩,g⟩
      · rintro ⟨z,⟨j,l,e,f⟩,g⟩; exact ⟨j,l,e,z,f,g⟩
  have unitShift (x) : F (x+n)=F x+n := (props x).2
  have shift (k x d) : F^[k] (x+d*n)=F^[k] x+d*n := by
    have baseShift (x d) : F (x+d*n)=F x+d*n := by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.succ_mul,←Nat.add_assoc,unitShift,ih]; omega
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply,iterate_succ_apply,baseShift,ih]
  have laps {p x a} (h : F^[p] x=x+a*n) (k) : F^[k*p] x=x+k*(a*n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,iterate_add_apply,h,shift,ih,Nat.succ_mul]; omega
  refine ⟨?_,?_,?_⟩
  · intro k x y; induction k generalizing x with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,cat,iterate_succ_apply]; simp_rw [fit,ih]
      exact ⟨fun ⟨z,l,r⟩ => ((mono.iterate k) l).trans r,fun h => ⟨_,le_rfl,h⟩⟩
  · intro x; let res (k : Fin (n+1)) : Fin n := ⟨F^[k.val] x%n,Nat.mod_lt _ pos⟩
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt res (by simp)
    wlog lt : i < j generalizing i j
    · exact this j i (Ne.symm ne) eq.symm (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
    let u := F^[i.val] x; let v := F^[j.val] x; let p := j.val-i.val
    have inc : u ≤ v := by
      have step' (k x) : x ≤ F^[k] x := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iterate_succ_apply']; exact ih.trans (props _).1
      have d : j.val=p+i.val := by dsimp [p]; omega
      change _ ≤ F^[j.val] x; rw [d,iterate_add_apply]; exact step' _ _
    have modEq : u%n=v%n := congrArg Fin.val eq
    have div : u/n ≤ v/n := Nat.div_le_div_right inc
    let a := v/n-u/n
    have add : v=u+a*n := by
      have h₁ := Nat.mod_add_div u n; have h₂ := Nat.mod_add_div v n
      dsimp [a]; rw [Nat.sub_mul,Nat.mul_comm (v/n),Nat.mul_comm (u/n)]; omega
    have h : F^[p] u=u+a*n := by
      rw [←add]; dsimp [v,u]; rw [←iterate_add_apply]; congr 1; dsimp [p]; omega
    refine ⟨i.val,by omega,p,by dsimp [p]; omega,by dsimp [p]; omega,a,?_⟩
    intro k; rw [Nat.add_comm,iterate_add_apply]; exact laps h k
  · intro x y p q a b _ _ hx hy
    have rate {x y p q a b : Nat} (hx : F^[p] x=x+a*n) (hy : F^[q] y=y+b*n) : a*q ≤ b*p := by
      let d := x+1; have bound : x ≤ y+d*n := by dsimp [d]; nlinarith
      have le (k : Nat) := (mono.iterate (k*q*p)) bound
      have h₁ k := laps hx (k*q); have h₂ k := laps hy (k*p)
      let k := y+d*n+1; have cmp := le k
      change F^[k*q*p] x ≤ F^[k*q*p] (y+d*n) at cmp
      rw [shift,h₁,show k*q*p=k*p*q by ring,h₂] at cmp
      by_contra! bad; have plus := Nat.mul_le_mul_right (k*n) (show b*p+1 ≤ a*q from bad)
      rw [Nat.add_mul,one_mul] at plus; have kpos : k ≤ k*n := by nlinarith
      dsimp [k] at *; nlinarith only [cmp,plus,kpos]
    exact le_antisymm (rate hx hy) (rate hy hx)

end RepeatCursor
