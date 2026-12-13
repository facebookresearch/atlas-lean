/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Blind rate fits from weighted pivot endpoint shares -/

@[expose] public section
namespace PivotShare
open Finset

/-- **Compare the combined endpoint share of the first pivot on one key interval.**
There are $k$ internal keys. Cross multiplication compares the odds against
selecting an internal key, avoiding division for empty interiors. Positive
priority rates are assumed by the identification theorem.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random choices. The
endpoint-share comparison is local. Defined here. -/
def agrees (w v : Nat → ℚ) (i k : Nat) :=
  (w i+w (i+k+1))*(∑ j ∈ range k,v (i+1+j))=(v i+v (i+k+1))*(∑ j ∈ range k,w (i+1+j))

/-- **Three- and four-key comparisons distinguish rates unless the three-key odds are flat.**
For keys zero through $n$, a change between consecutive three-key odds makes
short-interval observations identify all positive priority rates up to one scale.
If the three-key odds are constant, a nonproportional positive competitor fits
not only the short observations but every interval, for every layout with at least
two keys ($n ≥ 1$). The result concerns comparison probabilities, not a realized
pivot order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized
computation. The classification of rate ambiguity is local. Proved here. -/
theorem aliases (n : Nat) (size : 1 ≤ n) (w : Nat → ℚ) (pos : ∀ j, 0 < w j) :
    let c := fun i => (w i+w (i+2))/w (i+1)
    ((∃ j,j+3≤n ∧ c j≠c (j+1)) → ∀ v : Nat → ℚ,(∀ j,0<v j) →
      (∀ j,j+2≤n → agrees w v j 1) → (∀ j,j+3≤n → agrees w v j 2) →
        ∃ a>0,∀ j≤n,v j=a*w j) ∧
      ((∀ j,j+2≤n → c j=c 0) → ∃ v : Nat → ℚ,(∀ j,0<v j) ∧
        (¬∃ a : ℚ,∀ j≤n,v j=a*w j) ∧ ∀ i k,i+k+1≤n → agrees w v i k) := by
  intro c
  have cw i : w i+w (i+2)=c i*w (i+1) := (div_mul_cancel₀ _ (pos _).ne').symm
  constructor
  · rintro ⟨j,jn,jump⟩ v vp three four
    have cv i (h : i+2≤n) : v i+v (i+2)=c i*v (i+1) := by
      have z := three i h; simp [agrees] at z; dsimp [c]; rw [div_mul_eq_mul_div]
      exact (eq_div_iff (pos _).ne').2 z.symm
    let D := fun i => w i*v (i+1)-v i*w (i+1)
    have flat i (h : i+1≤n) : D i=D 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [←ih (by omega)]; dsimp [D]
                     linear_combination (w (i+1))*(cv i (by omega))-(v (i+1))*(cw i)
    have cross : (w j+w (j+3))*(v (j+1)+v (j+2))=
        (v j+v (j+3))*(w (j+1)+w (j+2)) := by simpa [agrees,sum_range_succ] using four j jn
    have collapse (a b c d A B C D K L : ℚ) (p : a+c=K*b) (q : b+d=L*c)
        (r : A+C=K*B) (s : B+D=L*C) (t : (a+d)*(B+C)=(A+D)*(b+c)) : (K-L)*(b*C-B*c)=0 := by
      rw [show a=K*b-c by linarith,show d=L*c-b by linarith,
        show A=K*B-C by linarith,show D=L*C-B by linarith] at t; linarith only [t]
    have zero := collapse _ _ _ _ _ _ _ _ _ _ (cw j) (cw (j+1)) (cv j (by omega))
      (cv (j+1) (by omega)) cross
    have anchor : D (j+1)=0 := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr jump)
    rw [flat _ (by omega)] at anchor
    refine ⟨v 0/w 0,div_pos (vp _) (pos _),?_⟩; intro i h
    induction i with
    | zero => exact (div_mul_cancel₀ _ (pos 0).ne').symm
    | succ i ih => have det := flat i h; rw [anchor] at det; dsimp [D] at det
                   rw [ih (by omega)] at det; apply mul_left_cancel₀ (pos i).ne'; nlinarith
  · intro frozen; let K:=c 0
    have recW i (h : i+2≤n) : w i+w (i+2)=K*w (i+1) := by rw [cw,frozen i h]
    let s := fun i => 1+∑ j ∈ range i,1/(w j*w (j+1))
    let v := fun i => w i*s i
    have vp i : 0<v i := mul_pos (pos _) (add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg (fun j _ => (one_div_pos.mpr (mul_pos (pos j) (pos (j+1)))).le)))
    have wr i : w i*v (i+1)-v i*w (i+1)=1 := by
      dsimp [v,s]; rw [sum_range_succ]; field_simp [(pos i).ne',(pos (i+1)).ne']; ring
    have recV i (h : i+2≤n) : v i+v (i+2)=K*v (i+1) := by
      apply mul_left_cancel₀ (pos (i+1)).ne'; linear_combination wr (i+1)-wr i+(v (i+1))*(recW i h)
    refine ⟨v,vp,?_,?_⟩
    · rintro ⟨a,all⟩; have h:=wr 0; rw [all 0 (by omega),all 1 size] at h
      linarith only [h]
    · have shell k i (hi : i+k≤n) : ∃ a>0,∀ j≤k,
          v (i+j)+v (i+(k-j))=a*(w (i+j)+w (i+(k-j))) := by
        induction k using Nat.strong_induction_on generalizing i with
        | ind k ih =>
          rcases k with _|k
          · refine ⟨v i/w i,div_pos (vp _) (pos _),?_⟩; intro j hj; have z : j=0 := by omega
            subst j; simp only [Nat.add_zero,Nat.sub_zero]; field_simp [(pos i).ne']
          rcases k with _|k
          · let a:=(v i+v (i+1))/(w i+w (i+1))
            have den := add_pos (pos i) (pos (i+1))
            have step : v i+v (i+1)=a*(w i+w (i+1)) := (div_mul_cancel₀ _ den.ne').symm
            refine ⟨a,div_pos (add_pos (vp _) (vp _)) den,?_⟩; intro j hj
            rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
            · exact step
            · change v (i+1)+v i=a*(w (i+1)+w i); linarith only [step]
          obtain ⟨a,ap,all⟩ := ih k (by omega) (i+1) (by omega)
          have wall : v i+v (i+(k+2))=a*(w i+w (i+(k+2))) := by
            cases k with
            | zero => have h:=all 0 le_rfl; simp at h
                      linear_combination recV i (by omega)-a*(recW i (by omega))+K/2*h
            | succ k =>
              have e:=all 0 (by omega); have f:=all 1 (by omega)
              simp only [Nat.add_zero,Nat.sub_zero,Nat.add_one_sub_one] at e f
              rw [show i+1+k=i+k+1 by omega] at f
              rw [show i+1+(k+1)=i+k+1+1 by omega] at e
              linear_combination recV i (by omega)+recV (i+k+1) (by omega)-
                a*(recW i (by omega))-a*(recW (i+k+1) (by omega))+K*e-f
          refine ⟨a,ap,?_⟩; intro j bound; by_cases left : j=0
          · simpa [left] using wall
          by_cases right : j=k+2
          · subst j; rw [show k+1+1-(k+2)=0 by omega]; simp only [Nat.add_zero]
            linarith only [wall]
          have mid:=all (j-1) (by omega)
          rw [show i+1+(j-1)=i+j by omega,show i+1+(k-(j-1))=i+(k+2-j) by omega] at mid; exact mid
      intro i k h; obtain ⟨a,_,all⟩ := shell (k+1) i h
      have edge:=all 0 (by omega); simp only [Nat.add_zero,Nat.sub_zero] at edge
      have refl (F : Nat → ℚ) : (∑ j ∈ range k,F (i+(k+1-(j+1))))=∑ j ∈ range k,F (i+1+j) := by
        rw [←sum_range_reflect (fun j => F (i+1+j)) k]; apply sum_congr rfl; intro j mem
        congr 1; have := mem_range.mp mem; omega
      have total := sum_congr (s₁:=range k) rfl (fun j mem =>
        all (j+1) (by have := mem_range.mp mem; omega))
      simp only [sum_add_distrib,←mul_sum,refl] at total
      have idx (j : Nat) : i+(j+1)=i+1+j := by omega
      have shift (F : Nat → ℚ) : (∑ j ∈ range k,F (i+(j+1)))=∑ j ∈ range k,F (i+1+j) :=
        sum_congr rfl (fun j _ => congrArg F (idx j))
      rw [shift,shift] at total; dsimp [agrees]
      rw [show i+k+1=i+(k+1) by omega,edge]
      linear_combination (w i+w (i+(k+1)))/2*total

end PivotShare
