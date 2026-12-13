/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Bucket pooling under hidden per-label inclusion fees

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan compares independent draws through collisions. The
squared mass of one merged bucket with a separately charged activation cost is used here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BlindPairTripleBucketCollision
open Finset

/-- **Detector reading for a named list of distinct pooled labels.** Two independent draws from
the same probability law both land in the pool with probability equal to the square of its mass.
The observed bill includes a common gain and offset and a fee for every participating label. The
experiment below uses only lists of lengths two and three, without repeats.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan discusses probabilities of collisions of independent
draws. The unknown additive costs of pooling particular labels are introduced here. -/
def bill {I : Type*} (p u : I → ℝ) (g f : ℝ) (l : List I) :=
  f+(l.map u).sum+g*(l.map p).sum^2

/-- **Two adjacent pool sizes separate the hidden gain from the inclusion fees.**
There are finitely many labels, at least two, and the reference gain is positive. Given any two
different labels there are two other labels of different mass. The normalized positive mass
vector and the detector calibration are then determined by all pair and triple bills. In the
four-label example the exceptional mass and the common mass of the remaining labels both change,
yet compensating fees, gain and floor preserve both measured layers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan considers a collision statistic. Identifiability
without single-label bills or a known baseline, and its one-exception failure, are derived here.
-/
theorem calibrate {I : Type*} [Fintype I] (a b : I) (ab : a ≠ b) (p P u U : I → ℝ)
    (g f G F : ℝ) (gain : 0 < g) (live : ∀ i, 0 < p i ∧ 0 < P i)
    (mass : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1)
    (spare : ∀ h k : I,h≠k → ∃ i j,i≠h ∧ i≠k ∧ j≠h ∧ j≠k ∧ p i≠p j) :
    ((∀ l : List I,l.Nodup → (l.length=2 ∨ l.length=3) → bill p u g f l=bill P U G F l) ↔
      p=P ∧ g=G ∧ u=U ∧ f=F) ∧
      (let x : Fin 4 → ℝ := fun i ↦ if i=0 then 2/5 else 1/5
       let y : Fin 4 → ℝ := fun i ↦ if i=0 then 1/2 else 1/6
       let fee : Fin 4 → ℝ := fun i ↦ if i=0 then 3/50 else 1/10
       (∑ i,x i)=1 ∧ (∑ i,y i)=1 ∧ x≠y ∧ ∀ i j k : Fin 4,i≠j → i≠k → j≠k →
         bill x (fun _ ↦ 0) 1 1 [i,j]=bill y fee (18/25) (22/25) [i,j] ∧
         bill x (fun _ ↦ 0) 1 1 [i,j,k]=bill y fee (18/25) (22/25) [i,j,k]) := by
  classical
  constructor
  · constructor
    · intro h
      have pair i j (e : i≠j) := h [i,j] (by simp [e]) (Or.inl rfl)
      have triple i j k (e : i≠j) (l : i≠k) (r : j≠k) := h [i,j,k] (by simp [e,l,r]) (Or.inr rfl)
      simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at pair triple
      have cross i j h k (ih : i≠h) (ik : i≠k) (jh : j≠h) (jk : j≠k) (hk : h≠k) :
          g*(p i-p j)*p h=G*(P i-P j)*P h := by
        linear_combination (triple i k h ik ih (Ne.symm hk)-triple j k h jk jh (Ne.symm hk)
          - pair i k ik + pair j k jk)/2
      have ratio h k : p h*P k=p k*P h := by
        by_cases eq : h=k
        · rw [eq]
        · obtain ⟨i,j,ih,ik,jh,jk,diff⟩ := spare h k eq
          apply mul_left_cancel₀ (mul_ne_zero gain.ne' (sub_ne_zero.mpr diff))
          linear_combination P k*cross i j h k ih ik jh jk eq
            - P h*cross i j k h ik ih jk jh (Ne.symm eq)
      have laws : p=P := funext fun i ↦ by
        have q := sum_congr (s₁:=(univ : Finset I)) rfl (fun j _ ↦ ratio i j)
        simpa only [←mul_sum,←sum_mul,mass.1,mass.2,mul_one,one_mul] using q
      have scalar : g=G := by
        obtain ⟨i,j,ia,ib,ja,jb,e⟩ := spare a b ab
        have v := cross i j a b ia ib ja jb ab; rw [←laws] at v
        exact mul_right_cancel₀ (sub_ne_zero.mpr e) (mul_right_cancel₀ (live a).1.ne' v)
      subst P; subst G
      have equal t : u t=U t := by
        let k := if t=a then b else a; have ne : t≠k := by dsimp only [k]; split <;> grind
        obtain ⟨i,j,it,ik,jt,jk,sep⟩ := spare t k ne
        have ij : i≠j := fun e ↦ sep (congrArg p e)
        linear_combination triple i j t ij it jt-pair i j ij
      have floor : f=F := by have q := pair a b ab; rw [equal a,equal b] at q; linarith only [q]
      exact ⟨rfl,rfl,funext equal,floor⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; intros; rfl
  · intro x y fee
    refine ⟨by norm_num [x,Fin.sum_univ_four],by norm_num [y,Fin.sum_univ_four],?_,?_⟩
    · intro e; have q := congrFun e 0; norm_num [x,y] at q
    · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [bill,x,y,fee]

end MathlibExt.Combinatorics.BlindPairTripleBucketCollision
