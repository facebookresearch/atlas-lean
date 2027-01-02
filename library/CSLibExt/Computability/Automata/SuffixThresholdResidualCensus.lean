/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Residual histories of a threshold on the last input window -/

@[expose] public section
namespace QuotaSuffix
open Finset

/-- **The newest history is read until its ones or its zeros reach their quota.**
Beyond the window the history can be padded arbitrarily: the stopping prefix never
uses more than the sum of two positive quotas minus one bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and input runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic word runs. The stopping prefix is local. Defined here. -/
def key : Nat → Nat → (Nat → Bool) → List Bool
  | 0,_,_ => [] | _+1,0,_ => []
  | a+1,b+1,h => if h 0 then true::key a (b+1) (fun i => h (i+1))
                  else false::key (a+1) b (fun i => h (i+1))

/-- **Count the ones among the newest specified number of bits.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and input runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary runs. The prefix count uses `Nat.count`. -/
abbrev ones (h : Nat → Bool) (j : Nat) : Nat := Nat.count (fun i => h i = true) j

private theorem ones_succ (h : Nat → Bool) (j : Nat) :
    ones h (j+1) = (if h 0 then 1 else 0) + ones (fun i => h (i+1)) j := by
  simp only [ones, Nat.count_succ', Nat.add_comm]

/-- **Histories agree if every future continuation gives the same threshold verdict.**
Keep the newest $j$ letters and append enough new bits to fill the window. Their
number of ones can be any $t$ with $j+t$ at most the window length. After the whole
window has been replaced, the verdict no longer depends on the original history.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and input runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies future-word observations. This threshold test is local. Defined here. -/
def Same (a b : Nat) (h g : Nat → Bool) := ∀ j t,j+t ≤ a+b-1 →
  (a ≤ ones h j+t ↔ a ≤ ones g j+t)

private def codes : Nat → Nat → Finset (List Bool)
  | 0,_ => {[]} | _+1,0 => {[]}
  | a+1,b+1 => ((codes a (b+1)).image (true::·)) ∪ ((codes (a+1) b).image (false::·))

private theorem bound (h : Nat → Bool) (j) : ones h j ≤ j := Nat.count_le _

private theorem compare (a b : Nat) (h g : Nat → Bool) : Same a b h g ↔ key a b h=key a b g := by
  cases a with
  | zero => simp [Same,key]
  | succ a => cases b with
    | zero =>
      simp only [key,iff_true]; intro j t cap; have p := bound h j; have q := bound g j; omega
    | succ b =>
      let H := fun i => h (i+1); let G := fun i => g (i+1)
      have lead (e : Same (a+1) (b+1) h g) : h 0=g 0 := by
        have v := e 1 a (by omega); cases p : h 0 <;> cases q : g 0 <;> simp_all [ones_succ]
      constructor
      · intro e; have same := lead e; cases p : h 0
        · have r : Same (a+1) b H G := by
            intro j t cap; have v := e (j+1) t (by omega); simpa [ones_succ,p,←same,H,G] using v
          have z := (compare (a+1) b H G).1 r
          simpa only [key,←same,p,ite_false,Bool.false_eq_true,List.cons.injEq,true_and,H,G] using z
        · have r : Same a (b+1) H G := by
            intro j t cap; have v := e (j+1) t (by omega)
            simp only [ones_succ,←same,p,ite_true] at v; change _ ↔ _; dsimp [H,G]; omega
          have z := (compare a (b+1) H G).1 r
          simpa only [key,←same,p,ite_true,List.cons.injEq,true_and,H,G] using z
      · intro e j t cap; cases j with
        | zero => simp [ones]
        | succ j =>
          cases p : h 0 <;> cases q : g 0 <;> simp only [key,p,q,ite_true,ite_false,List.cons.injEq,
            Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at e
          · have v := ((compare (a+1) b H G).2 e) j t (by omega); simpa [ones_succ,p,q,H,G] using v
          · have v := ((compare a (b+1) H G).2 e) j t (by omega)
            simp only [ones_succ,p,q,ite_true]; dsimp only [H,G] at v; omega
termination_by a+b

private theorem menu (a b : Nat) : (codes a b).card=(a+b).choose a ∧
    ∀ w,w ∈ codes a b ↔ ∃ h,key a b h=w := by
  cases a with
  | zero => simp [codes,key,eq_comm]
  | succ a => cases b with
    | zero => simp [codes,key,eq_comm]
    | succ b =>
      obtain ⟨l,L⟩ := menu a (b+1); obtain ⟨r,R⟩ := menu (a+1) b
      have dis : Disjoint ((codes a (b+1)).image (true::·)) ((codes (a+1) b).image (false::·)) := by
        apply disjoint_left.mpr; intro x lm rm; obtain ⟨_,_,rfl⟩ := mem_image.mp lm
        obtain ⟨_,_,e⟩ := mem_image.mp rm; cases e
      constructor
      · rw [codes,card_union_of_disjoint dis,card_image_of_injective _ List.cons_injective,
          card_image_of_injective _ List.cons_injective,l,r]
        rw [show a+1+b=a+(b+1) by omega,show a+1+(b+1)=(a+(b+1))+1 by omega,Nat.choose_succ_succ]
      · intro w; rw [codes,mem_union]; constructor
        · rintro (m|m)
          · obtain ⟨v,vm,rfl⟩ := mem_image.mp m; obtain ⟨h,rfl⟩ := (L _).1 vm
            exact ⟨fun i => Nat.casesOn i true h,by simp [key]⟩
          · obtain ⟨v,vm,rfl⟩ := mem_image.mp m; obtain ⟨h,rfl⟩ := (R _).1 vm
            exact ⟨fun i => Nat.casesOn i false h,by simp [key]⟩
        · rintro ⟨h,rfl⟩; cases p : h 0
          · right; exact mem_image.mpr ⟨_,(R _).2 ⟨fun i => h (i+1),rfl⟩,by simp [key,p]⟩
          · left; exact mem_image.mpr ⟨_,(L _).2 ⟨fun i => h (i+1),rfl⟩,by simp [key,p]⟩
termination_by a+b

/-- **The full window has exactly a binomial number of distinguishable histories.**
Their complete invariant is the prefix stopping when either quota is first met.
The all-accept and all-reject thresholds each have just one history class.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and input runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state distinguishability. The threshold census is local. Proved here. -/
theorem residuals (a b : Nat) : (∀ h g,Same a b h g ↔ key a b h=key a b g) ∧
    ∃ S : Finset (List Bool),S.card=(a+b).choose a ∧ ∀ w,w ∈ S ↔ ∃ h,key a b h=w :=
  ⟨compare a b,_,menu a b⟩

end QuotaSuffix
