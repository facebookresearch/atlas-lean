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

namespace InformationTheory
open Finset

/-- **Identifying a binary count, at half weight up to its complement, after exactly a fixed number
of random flips.**
Flip exactly $k$ of $N>1$ coordinates, with the one- and two-coordinate inclusion chances
of simple random sampling. If the original word has $m$ ones, the reported count has mean
$k+(1-2k/N)m$ and variance $4k(N-k)m(N-m)/(N^2(N-1))$. Unless half the coordinates are
flipped, the mean alone identifies $m$. At half weight the mean is constant, but equality
of variances identifies $m$ up to its complement $N-m$; these two candidates have the same
first two moments.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling balls without replacement).
Proved here: exact count moments for random masks of fixed weight and their identification boundary.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_weight_flip_identification {I Ω : Type*} [Fintype I] [Fintype Ω]
    [DecidableEq I] (A : Finset I) (mask : Ω → Finset I) (k : ℕ) (p : Ω → ℝ)
    (mass : ∑ w, p w = 1) (size : ∀ w, (mask w).card = k) (many : 1 < Fintype.card I)
    (hit : ∀ i : I,(∑ w,p w*(if i∈mask w then 1 else 0))=k/(Fintype.card I:ℝ))
    (pair : ∀ i j : I,i≠j → (∑ w,p w*(if i∈mask w ∧ j∈mask w then 1 else 0))=
      k*((k:ℝ)-1)/((Fintype.card I:ℝ)*(Fintype.card I-1:ℝ))) :
    let N : ℝ := Fintype.card I; let m : ℝ := A.card
    let B := fun w => ((A \ mask w).card:ℝ)+((mask w \ A).card:ℝ)
    let mean := fun t : ℝ => k+(1-2*k/N)*t
    let var := fun t : ℝ => 4*k*(N-k)*t*(N-t)/(N^2*(N-1))
    (∑ w,p w*B w)=mean m ∧ (∑ w,p w*(B w-mean m)^2)=var m ∧ ∀ u v : ℝ,
      (2*k≠N → (mean u=mean v ↔ u=v)) ∧
      (2*k=N → (mean u=mean v ∧ var u=var v ↔ u=v ∨ u+v=N)) := by
  classical
  intro N m B mean var
  have n1 : 1<N := by dsimp only [N]; exact_mod_cast many
  have np : 0<N := by linarith only [n1]
  let V := fun (w : Ω) (i : I) => if i∈mask w then (1:ℝ) else 0
  let Z := fun w => ∑ i ∈ A,V w i
  let h : ℝ := k/N; let g : ℝ := k*(k-1:ℝ)/(N*(N-1))
  have law w : Z w=((A∩mask w).card:ℝ) := by simp [Z,V]
  have count w : B w=m+k-2*Z w := by
    rw [law]; have e₁ := card_sdiff_add_card_inter A (mask w)
    have e₂ := card_sdiff_add_card_inter (mask w) A; rw [inter_comm (mask w),size] at e₂
    dsimp only [B,m]; exact_mod_cast (by omega : (↑(A \ mask w).card:ℤ)+(mask w \ A).card=
      (A.card:ℤ)+k-2*(A∩mask w).card)
  have first : (∑ w,p w*Z w)=m*h := by
    dsimp only [Z]; simp_rw [mul_sum]; rw [sum_comm]
    simp only [show ∀ i,(∑ w,p w*V w i)=h from hit]
    simp [m]
  have two i j : (∑ w,p w*(V w i*V w j))=g+if i=j then h-g else 0 := by
    by_cases eq : i=j
    · subst j; simp only [ite_true,add_sub_cancel]; convert hit i using 1
      apply sum_congr rfl; intro w _
      by_cases hi : i∈mask w <;> simp [V,hi]
    · simp only [eq,ite_false,add_zero]; convert pair i j eq using 1; apply sum_congr rfl; intro w _
      dsimp only [V]; split_ifs <;> simp_all
  have second : (∑ w,p w*(Z w)^2)=m*h+m*(m-1)*g := by
    have sq w : p w*(Z w)^2=∑ i ∈ A,∑ j ∈ A,p w*(V w i*V w j) := by
      dsimp only [Z]; simp_rw [pow_two,sum_mul,mul_sum]
    simp_rw [sq]; rw [sum_comm]; simp_rw [sum_comm (s:=univ) (t:=A),two,sum_add_distrib]
    simp [m]; ring
  have av : (∑ w,p w*B w)=mean m := by
    have eq w : p w*B w=(k+m)*p w-2*(p w*Z w) := by rw [count]; ring
    simp_rw [eq,sum_sub_distrib,←mul_sum,mass,first]; dsimp only [h,mean]; ring
  refine ⟨av,?_,?_⟩
  · have pt w : p w*(B w-mean m)^2=4*((p w*(Z w)^2)-2*(m*h)*(p w*Z w)+(m*h)^2*p w) := by
      rw [count]; dsimp only [mean,h]; ring
    simp_rw [pt,←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,first,second,mass]
    dsimp only [h,g,var]; field_simp [(sub_pos.mpr n1).ne',np.ne']; ring
  · intro u v; constructor
    · intro nc; dsimp only [mean]; have nz : 1-2*k/N≠0 := by
        intro e; exact nc ((div_eq_one_iff_eq np.ne').mp (by linarith only [e]))
      constructor
      · intro e; apply mul_left_cancel₀ nz; linarith only [e]
      · rintro rfl; rfl
    · intro half; have co : 0<4*(k:ℝ)*(N-k)/(N^2*(N-1)) := by
        have kp : 0<(k:ℝ) := by linarith only [np,half]
        exact div_pos (mul_pos (by positivity) (by linarith only [np,half]))
          (mul_pos (sq_pos_of_pos np) (sub_pos.mpr n1))
      have Vform t : var t=(4*k*(N-k)/(N^2*(N-1)))*(t*(N-t)) := by dsimp only [var]; ring
      have Mform t : mean t=k := by dsimp only [mean]; rw [half,div_self np.ne']; ring
      rw [Mform,Mform,Vform,Vform,mul_right_inj' co.ne']; simp only [true_and]
      constructor
      · intro e; have zero : (u-v)*(N-u-v)=0 := by linarith only [e]
        rcases mul_eq_zero.mp zero with z|z
        · exact Or.inl (sub_eq_zero.mp z)
        · right; linarith
      · rintro (rfl|e)
        · rfl
        · rw [←e]; ring

end InformationTheory
