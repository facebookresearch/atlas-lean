/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Least detectable prior for a single changed Bernoulli coordinate.**
Under the null the coordinates are independent, with interior biases $p_i$. Alternative
$i$ changes just coordinate $i$ to $q_i\ne p_i$. For prior weights $a_i$ summing to one,
the mixture's Pearson divergence is $\sum_i v_i a_i^2$, where
$v_i=(q_i-p_i)^2/[p_i(1-p_i)]$. The unique least detectable prior in this metric is
proportional to $1/v_i$. Its divergence is the reciprocal of the total inverse weight;
the excess for every competing prior equals a weighted squared distance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.48(a), p. 185 (not read; unverified), for the second-moment
formula for the Pearson divergence of a mixture against one reference distribution.
Proved here: the single-coordinate mixture divergence and its optimal prior.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem disjoint_signal_mixture_design {n : ℕ} [NeZero n] (p q : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (changeAt : ∀ i, q i ≠ p i) :
    let v := fun i => (q i-p i)^2/(p i*(1-p i))
    let z := ∑ i,1/v i
    let u := fun i => (1/v i)/z
    let R := fun a : Fin n → ℝ => (List.ofFn (fun i : Fin n => i)).foldr
      (fun i (F : ℝ → ℝ) x => p i*F (x+a i*(q i/p i-1)) +
        (1-p i)*F (x+a i*((1-q i)/(1-p i)-1))) (fun x => x^2) 0
    let law := fun a : Fin n → ℝ => (∀ i,0 ≤ a i) ∧ (∑ i,a i)=1
    R u=1/z ∧ IsLeast {y | ∃ a, law a ∧ R a=y} (1/z) ∧ ∀ a,law a →
      R a=∑ i,v i*(a i)^2 ∧ R a-1/z=(∑ i,v i*(a i-u i)^2) ∧ (R a=1/z ↔ a=u) := by
  classical
  intro v z u R law
  have pos i : 0<v i := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (changeAt i)))
    (mul_pos (hp i).1 (sub_pos.mpr (hp i).2))
  have zp : 0<z := sum_pos (fun i _ => one_div_pos.mpr (pos i)) univ_nonempty
  have norm : ∑ i,u i=1 := by dsimp only [u]; rw [←sum_div,div_self zp.ne']
  have good : law u := ⟨fun i => div_nonneg (one_div_nonneg.mpr (pos i).le) zp.le,norm⟩
  have val a : R a=∑ i,v i*(a i)^2 := by
    let step := fun i (F : ℝ → ℝ) x => p i*F (x+a i*(q i/p i-1))+
      (1-p i)*F (x+a i*((1-q i)/(1-p i)-1))
    have moment (l : List (Fin n)) (x : ℝ) : l.foldr step (fun y => y^2) x =
        x^2+(l.map fun i => v i*(a i)^2).sum := by
      induction l generalizing x with
      | nil => simp
      | cons i l ih =>
        simp only [List.foldr_cons,step,List.map_cons,List.sum_cons]; rw [ih,ih]
        dsimp only [v]; field_simp [(hp i).1.ne',(sub_pos.mpr (hp i).2).ne']; ring
    have h := moment (List.ofFn (fun i : Fin n => i)) 0
    dsimp only [R,step] at h ⊢
    simpa only [Function.comp_apply,List.map_ofFn,List.sum_ofFn,
      zero_pow (by decide : 2≠0),zero_add] using h
  have gap (a : Fin n → ℝ) (h : law a) : R a-1/z=(∑ i,v i*(a i-u i)^2) := by
    have pt i : v i*(a i-u i)^2 = v i*(a i)^2-(2/z)*a i+(1/z)*u i := by
      dsimp [u]; field_simp [(pos i).ne',zp.ne']; ring
    rw [val]; simp_rw [pt]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,h.2,norm]; ring
  have win : R u=1/z := by have h := gap u good; simp only [sub_self,zero_pow (by decide : 2≠0),
      mul_zero,sum_const_zero] at h; linarith only [h]
  have nn (a : Fin n → ℝ) i : 0 ≤ v i*(a i-u i)^2 := mul_nonneg (pos i).le (sq_nonneg _)
  refine ⟨win,⟨⟨u,good,win⟩,?_⟩,?_⟩
  · rintro _ ⟨a,h,rfl⟩; exact sub_nonneg.mp ((gap a h).symm ▸ sum_nonneg fun i _ => nn a i)
  · intro a h; refine ⟨val a,gap a h,⟨?_,fun eq => eq ▸ win⟩⟩; intro e
    have zero := gap a h; rw [e,sub_self] at zero
    funext i; have pt := (sum_eq_zero_iff_of_nonneg (fun j _ => nn a j)).mp zero.symm i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp pt).resolve_left (pos i).ne'))

end InformationTheory
