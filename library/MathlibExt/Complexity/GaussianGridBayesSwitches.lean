/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Polynomial
open scoped BigOperators

/-- **Prescribing all Bayes decision boundaries fixes the prior on an alternating Gaussian grid.**
At sites $0,h,\ldots,nh$, with $h>0$, assign opposite classes to adjacent sites and use
Gaussian observations of common variance $v>0$. Given $n$ distinct real cut points,
there is exactly one strictly positive normalized prior making the prior-weighted class
densities tie at each cut. They tie nowhere else. Between cuts their difference has the sign of a
product of simple factors, so every prescribed tie is a genuine switch. A common density
normalization is omitted from the discriminant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, fixes the standard Gaussian density. The inverse
decision-boundary construction on a location grid is proved here. -/
theorem gaussian_grid_bayes_switches (B : Finset ℝ) (h v : ℝ) (ph : 0 < h) (pv : 0 < v) :
    let n := B.card
    let data := fun (p : Fin (n+1) → ℝ) x => ∑ j,(-1:ℝ)^j.val*p j*exp (-((x-h*j.val)^2)/(2*v))
    let law := fun p : Fin (n+1) → ℝ => (∀ j,0<p j) ∧ (∑ j,p j)=1
    ∃ p,law p ∧ (∀ x,data p x=0 ↔ x∈B) ∧
      (∃ c>0,∀ x,data p x=c*exp (-(x^2)/(2*v))*(∏ b∈B,(exp (h*b/v)-exp (h*x/v)))) ∧
      ∀ q,law q → (∀ b∈B,data q b=0) → q=p := by
  classical
  intro n data law
  let z := fun x => exp (h*x/v)
  let a := fun j : ℕ => exp (-((h*j)^2)/(2*v))
  have pa j : 0<a j := exp_pos _
  let P := fun (U : Finset ℝ) => ∏ b∈U,(X+C (z b) : ℝ[X])
  have deg U : (P U).natDegree=U.card := by
    dsimp only [P]; rw [natDegree_prod _ _ (fun i _ => (monic_X_add_C (z i)).ne_zero)]; simp
  have positive U j (hj : j≤U.card) : 0<(P U).coeff j := by
    induction U using Finset.induction_on generalizing j with
    | empty =>
      have eq : j=0 := by simpa using hj
      subst j; simp [P]
    | @insert b U hb ih =>
      have id : P (insert b U)=P U*X+P U*C (z b) := by
        dsimp only [P]; rw [prod_insert hb,mul_comm,mul_add]
      rw [id,coeff_add,coeff_mul_C]; cases j with
      | zero => simpa using mul_pos (ih 0 (Nat.zero_le _)) (exp_pos (h*b/v))
      | succ j => rw [coeff_mul_X]; rw [card_insert_of_notMem hb] at hj
                  apply add_pos_of_pos_of_nonneg (ih j (by omega)); by_cases size : j+1≤U.card
                  · exact mul_nonneg (ih _ size).le (exp_pos _).le
                  · rw [coeff_eq_zero_of_natDegree_lt (by rw [deg]; omega),zero_mul]
  let C₀ := fun j : Fin (n+1) => (P B).coeff j.val/a j.val
  let Z := ∑ j,C₀ j; let p := fun j => C₀ j/Z
  have ca j : 0<C₀ j := div_pos (positive B j.val (Nat.le_of_lt_succ j.isLt)) (pa _)
  have pZ : 0<Z := sum_pos (fun i _ => ca i) univ_nonempty
  have hp : law p := ⟨fun i => div_pos (ca _) pZ,by dsimp only [p]; rw [←sum_div,div_self pZ.ne']⟩
  let Q := fun (p : Fin (n+1) → ℝ) => ∑ j,C (p j*a j.val)*X^j.val
  have coef w (j : Fin (n+1)) : (Q w).coeff j.val=w j*a j.val := by
    dsimp only [Q]; simp only [finsetSum_coeff,coeff_C_mul_X_pow]; simp [Fin.val_inj]
  have bound w : (Q w).natDegree≤n := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ j.isLt)
  have eqP : Q p=C (1/Z)*P B := by
    ext k; by_cases hk : k≤n
    · let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩; rw [show k=j.val from rfl,coef,coeff_C_mul]
      dsimp only [p,C₀]; field_simp [pZ.ne',(pa _).ne']
    · rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((bound p).trans_lt (lt_of_not_ge hk)),
        coeff_eq_zero_of_natDegree_lt (p := P B) (by rw [deg]; exact lt_of_not_ge hk),mul_zero]
  have eval w x : data w x=exp (-(x^2)/(2*v))*(Q w).eval (-z x) := by
    dsimp only [Q,data]; rw [eval_finsetSum,mul_sum]; apply sum_congr rfl; intro j _
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    rw [show -z x=(-1)*z x by ring,mul_pow]; dsimp only [a,z]; rw [←exp_nat_mul]
    have id : -((x-h*(j.val:ℝ))^2)/(2*v)= -(x^2)/(2*v)+(-((h*(j.val:ℝ))^2)/(2*v)+(j.val:ℝ)*(h*x/v))
      := by ring
    rw [id,exp_add,exp_add]; ring
  have formula x : data p x=(1/Z)*exp (-(x^2)/(2*v))*(∏ b∈B,(z b-z x)) := by
    rw [eval,eqP,eval_mul,eval_C]; dsimp only [P]
    simp only [eval_prod,eval_add,eval_C,eval_X,sub_eq_neg_add]; ring
  have mono : StrictMono z := fun i j lt => exp_lt_exp.mpr (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left lt ph) pv)
  have roots x : data p x=0 ↔ x∈B := by
    rw [formula,mul_eq_zero]
    simp only [(mul_pos (one_div_pos.mpr pZ) (exp_pos _)).ne',false_or,prod_eq_zero_iff,
      sub_eq_zero,mono.injective.eq_iff]; simp
  refine ⟨p,hp,roots,⟨_,one_div_pos.mpr pZ,formula⟩,?_⟩; intro q hq all
  let scale := (q (0 : Fin (n+1)))/(p 0)
  let V := insert 0 (B.image (fun b => -z b))
  have nV : V.card=n+1 := by
    rw [card_insert_of_notMem,card_image_of_injective]
    · intro x y eq; exact mono.injective (neg_injective eq)
    · simp [z,ne_of_gt (exp_pos _)]
  have eqQ : Q q=C scale*Q p := by
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq V
    · rw [nV]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (Nat.lt_succ_of_le (bound q)))
    · rw [nV]; apply (degree_le_natDegree).trans_lt
      exact_mod_cast Nat.lt_succ_of_le ((natDegree_C_mul_le ..).trans (bound p))
    · intro x hx; rcases mem_insert.mp hx with rfl|m
      · simp only [eval_mul,eval_C,←coeff_zero_eq_eval_zero]
        change (Q q).coeff (0 : Fin (n+1)).val=scale*(Q p).coeff (0 : Fin (n+1)).val
        rw [coef,coef]; dsimp only [scale]; field_simp [(hp.1 _).ne']
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp m; have l := all b hb; have r := (roots b).mpr hb
        rw [eval] at l r
        rw [eval_mul,eval_C,(mul_eq_zero.mp r).resolve_left (exp_pos _).ne',
          (mul_eq_zero.mp l).resolve_left (exp_pos _).ne',mul_zero]
  have eq j : q j=scale*p j := by
    have e := congrArg (fun g : ℝ[X] => g.coeff j.val) eqQ; simp only [coef,coeff_C_mul] at e
    apply mul_right_cancel₀ (pa j.val).ne'; linarith only [e]
  have sum := sum_congr (s₁ := (univ : Finset (Fin (n+1)))) rfl (fun j _ => eq j)
  rw [hq.2,←mul_sum,hp.2,mul_one] at sum; funext j; rw [eq,sum.symm,one_mul]

end MathlibExt.Probability
