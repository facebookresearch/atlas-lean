/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Two nested randomized collision screens calibrate a ternary source without rejection counts.**
A receiver uses either a fresh source label or the first of two independent source draws
conditioned to differ. All gate choices are independent of the draws, and each gate opens
with probability $k$. Use the latter label when one gate opens in the first arm and when
both of two independent gates open in the second arm, hence with probability $k^2$ there.
Only normalized label frequencies
are available. For a positive ternary source with three strictly ordered masses and
$0<k<1$, both frequency vectors together determine the source and the gate probability.
A competing positive ternary source need not be supplied in sorted order.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186, compares two finite sampling schemes.
Proved here: simultaneous inversion of these two gated noncollision marginals.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nested_collision_gate_inverse (p P : Fin 3 → ℝ) (k K : ℝ)
    (pp : ∀ i, 0 < p i) (Pp : ∀ i, 0 < P i) (pn : ∑ i, p i = 1) (Pn : ∑ i, P i = 1)
    (order : p 0 < p 1 ∧ p 1 < p 2) (ki : k ∈ Ioo (0 : ℝ) 1) (Ki : K ∈ Ioo (0 : ℝ) 1) :
    let S := fun (q : Fin 3 → ℝ) => ∑ i,(q i)^2
    let R := fun (q : Fin 3 → ℝ) g i => (1-g)*q i+g*(q i*(1-q i)/(1-S q))
    (R p k=R P K ∧ R p (k^2)=R P (K^2)) ↔ p=P ∧ k=K := by
  intro S R; constructor
  · rintro ⟨e,f⟩; have pos (q : Fin 3 → ℝ) (qp : ∀ i,0<q i) (unit : ∑ i,q i=1) : 0<1-S q := by
      simp only [Fin.sum_univ_three] at unit; dsimp only [S]; rw [Fin.sum_univ_three]
      nlinarith only [congrArg (fun v : ℝ => v^2) unit,mul_pos (qp 0) (qp 1),
        mul_pos (qp 1) (qp 2),mul_pos (qp 0) (qp 2)]
    have s := pos p pp pn; have S' := pos P Pp Pn
    let t := k*(k-K)/((1-K)*(1-S p)); let a := 1+t*S p
    let b := k*(1-k)*(1-S P)/(K*(1-K)*(1-S p))
    have kr := ki.1; have Kr := Ki.1; have ku := sub_pos.mpr ki.2; have Ku := sub_pos.mpr Ki.2
    have form (q : Fin 3 → ℝ) (z : ℝ) (i : Fin 3) (ne : 1-S q≠0) :
        (R q z i-q i)*(1-S q)=z*q i*(S q-q i) := by
      dsimp only [R]; field_simp; ring
    have laws i : P i=p i*(a-t*p i) ∧ (a-t*p i)*(S P-p i*(a-t*p i))=b*(S p-p i) := by
      have m := form p k i s.ne'; have n := form p (k^2) i s.ne'
      have v := form P K i S'.ne'; have w := form P (K^2) i S'.ne'
      rw [←e] at v; rw [←f] at w
      have qrel : R p (k^2) i-K*R p k i=(1-K)*P i := by
        apply (mul_right_cancel₀ S'.ne'); linear_combination w-K*v
      have c : P i=p i*(a-t*p i) := by
        dsimp only [a,t]; field_simp [Ku.ne',s.ne'];
        linear_combination n-K*m-(1-S p)*qrel
      refine ⟨c,?_⟩; apply mul_left_cancel₀ (pp i).ne'
      dsimp only [b]; field_simp [Kr.ne',Ku.ne',s.ne'];
      have eq : p i*(a-t*p i)*(S P-p i*(a-t*p i))=P i*(S P-P i) := by rw [←c]
      linear_combination (1-S P)*(m-n)-(1-S p)*(v-w)+K*(1-K)*(1-S p)*eq
    let E := fun z => (a-t*z)*(S P-z*(a-t*z))-b*(S p-z)
    have root i : E (p i)=0 := sub_eq_zero.mpr (laws i).2
    have diff i j (ne : p i≠p j) : -t^2*((p i)^2+p i*p j+(p j)^2)+2*a*t*(p i+p j)+
        (b-t*S P-a^2)=0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr ne)); rw [mul_zero]; have h := root i
      have l := root j
      dsimp only [E] at h l; linear_combination h-l
    have neq := (order.1.trans order.2).ne
    have abc : t*(2*a-t*(p 0+p 1+p 2))=0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr neq)); rw [mul_zero]
      linear_combination diff 0 1 order.1.ne-diff 1 2 order.2.ne
    have tn : t=0 := by
      rcases mul_eq_zero.mp abc with z|z
      · exact z
      have sorted : P 1<P 2 := by
        have ord (q : Fin 3 → ℝ) (h : ℝ) : R q h 2-R q h 1=
            (q 2-q 1)*((1-h)+h*(1-q 1-q 2)/(1-S q)) := by dsimp only [R]; ring
        have Q (q : Fin 3 → ℝ) (h : ℝ) (h₁ : 0<h) (h₂ : h<1) (q₀ : 0<q 0)
            (unit : ∑ i,q i=1) (sd : 0<1-S q) : 0<(1-h)+h*(1-q 1-q 2)/(1-S q) := by
          rw [Fin.sum_univ_three] at unit; have z : 0<1-q 1-q 2 := by linarith only [unit,q₀]
          exact add_pos (sub_pos.mpr h₂) (div_pos (mul_pos h₁ z) sd)
        have v := (ord p k).trans_gt (mul_pos (sub_pos.mpr order.2) (Q p k kr ki.2 (pp 0) pn s))
        rw [e,ord] at v; exact sub_pos.mp (pos_of_mul_pos_left v (Q P K Kr Ki.2 (Pp 0) Pn S').le)
      have lo := (laws 0).1; have mid := (laws 1).1; have hi := (laws 2).1
      rcases lt_trichotomy t 0 with neg|zero|gt
      · have h := mul_neg_of_neg_of_pos neg (show 0<p 1+p 2-p 0 by linarith only [order.1,pp 2])
        nlinarith only [mul_neg_of_pos_of_neg (pp 0) h,congrArg (fun v : ℝ => p 0*v) z,lo,Pp 0]
      · exact zero
      · have h := mul_pos (mul_pos gt (sub_pos.mpr order.2))
          (show 0<p 1+p 2-p 0 by linarith only [order.1,pp 2])
        nlinarith only [mid,hi,sorted,h,congrArg (fun v : ℝ => (p 2-p 1)*v) z]
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp (by
      change k*(k-K)/_=0 at tn
      exact (div_eq_zero_iff.mp tn).resolve_right (mul_pos Ku s).ne')).resolve_left kr.ne')
    refine ⟨funext fun i => ?_,eq⟩; simpa [a,tn] using (laws i).1.symm
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end InformationTheory
