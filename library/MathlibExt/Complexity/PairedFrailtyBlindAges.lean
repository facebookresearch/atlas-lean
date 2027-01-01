/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set
open scoped BigOperators Polynomial

/-- **Dependent paired rates can hide on exactly the prescribed joint-survival age levels.**
With $z=\exp(-\mathrm{age})$, the exponential rates are consecutive integers $2j+1$ and
$2j+2$, so survival values at fixed $z$ form a geometric grid. Given the type pair, use
independent waits. At a transformed age $z$ the survival of a type is
$z^{2j+1}$ or $z^{2j+2}$. There is a positive symmetric coupling with both marginals
uniform, differing from independence only inside disjoint two-by-two type blocks.
The entire paired survival equals independence precisely when the product of its two
interior age coordinates is on a prescribed finite list. In ordinary exponential
age coordinates these are lines of constant *total* age, not just equal-age tests.
The block count is sharp: a shorter signed array of consecutive block contrasts
that vanishes on all those product levels must vanish identically.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the product law for the two
independently assigned rate labels. The positive dependent frailty construction is proved here. -/
theorem paired_frailty_blind_ages (T : Finset ℝ) (box : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1) :
    ∃ (n : ℕ) (m c : ℝ) (W : ℕ → Bool → ℕ → Bool → ℝ),n=T.card+1 ∧ 0<c ∧ 2*n*m=1 ∧
      (∀ k≤T.card,∀ d : Fin k → ℝ,(∀ t∈T,∑ i,d i*(t^2)^i.val=0) → ∀ i,d i=0) ∧
      (∀ i<n,∀ b j d,0<W i b j d ∧ W i b j d=W j d i b ∧ (i≠j → W i b j d=m^2)) ∧
      (∀ i<n,∀ b,(∑ j∈range n,(W i b j false+W i b j true))=m) ∧
      ∀ z∈Ioo (0:ℝ) 1,∀ w∈Ioo (0:ℝ) 1,
        let f := fun (x : ℝ) (i : ℕ) (b : Bool) => x^(2*i+1)*(if b then x else 1)
        let E := ∑ i∈range n,∑ j∈range n,∑ b : Bool,∑ d : Bool,W i b j d*f z i b*f w j d
        let F := fun x => ∑ i∈range n,m*(f x i false+f x i true)
        E-F z*F w=c*(z*w)*(1-z)*(1-w)*∏ t∈T,((z*w)^2-t^2) ∧ (E=F z*F w ↔ z*w∈T) := by
  classical
  let P : ℝ[X] := ∏ t∈T,(X-C (t^2)); let n := P.natDegree+1; let m := 1/(2*(n:ℝ))
  have pn : 0<n := Nat.succ_pos _; have nn : 0<(n:ℝ) := by exact_mod_cast pn
  have pm : 0<m := by dsimp only [m]; positivity
  let M := 1+∑ i∈range n,|P.coeff i|; let c := m^2/M
  have sumN : 0≤∑ i∈range n,|P.coeff i| := sum_nonneg fun _ _ => abs_nonneg _
  have pM : 0<M := by dsimp only [M]; linarith only [sumN]
  have pc : 0<c := div_pos (sq_pos_of_pos pm) pM
  let W := fun (i : ℕ) (b : Bool) j (d : Bool) => m^2+
    (if i=j then (if b=d then c*P.coeff i else -(c*P.coeff i)) else 0)
  have diag i (hi : i<n) : |c*P.coeff i|<m^2 := by
    have u := single_le_sum (s := range n) (fun j _ => abs_nonneg (P.coeff j)) (mem_range.mpr hi)
    rw [abs_mul,abs_of_pos pc]; dsimp only [c]; rw [div_mul_eq_mul_div,div_lt_iff₀ pM]
    exact mul_lt_mul_of_pos_left (by dsimp only [M]; linarith only [u]) (sq_pos_of_pos pm)
  have degree : P.natDegree=T.card := by
    dsimp only [P]; rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C (t^2))]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
  refine ⟨n,m,c,W,by simp only [n,degree],pc,by dsimp only [m]; field_simp,?_,?_,?_,?_⟩
  · intro k cap d vanish i; let Q : ℝ[X] := ∑ j,monomial j.val (d j)
    have inj : Function.Injective (fun t : T => (t.val)^2) := by
      intro u v eq; apply Subtype.ext; nlinarith only [eq,(box _ u.property).1,
        (box _ v.property).1,sq_nonneg (u.val-v.val)]
    have small : Q.natDegree<k := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le univ _ (n := k-1) ?_)
        (by have := i.isLt; omega)
      intro j _; exact (natDegree_monomial_le (d j)).trans (by have := j.isLt; omega)
    have zz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q inj (fun t => by
      simpa only [Q,eval_finsetSum,eval_monomial] using vanish t.val t.property)
      (by simpa using small.trans_le cap)
    have e := congrArg (fun u : ℝ[X] => u.coeff i.val) zz
    change Q.coeff i.val=0 at e
    dsimp only [Q] at e; rw [finsetSum_coeff] at e
    simp only [coeff_monomial_apply,←Fin.ext_iff] at e; simpa using e
  · intro i hi b j d; have bound := abs_lt.mp (diag i hi); dsimp only [W]
    by_cases h : i=j
    · subst j; cases b <;> cases d <;> simp <;> linarith only [bound.1,bound.2]
    · simp [h,Ne.symm h,(sq_pos_of_pos pm)]
  · intro i hi b; have one j : W i b j false+W i b j true=2*m^2 := by
      cases b <;> by_cases eq : i=j <;> simp [W,eq] <;> ring
    simp_rw [one]; simp only [sum_const,card_range,nsmul_eq_mul]; dsimp only [m]; field_simp
  · intro z hz w hw f E F
    have cell i j : (∑ b : Bool,∑ d : Bool,W i b j d*f z i b*f w j d)=
        m*(f z i false+f z i true)*(m*(f w j false+f w j true))+
        if i=j then c*(z*w)*(1-z)*(1-w)*(P.coeff i*((z*w)^2)^i) else 0 := by
      by_cases eq : i=j
      · subst j; simp [W,f,mul_pow,pow_succ,pow_mul]; ring
      · simp [W,f,eq]; ring
    have a : E=F z*F w+c*(z*w)*(1-z)*(1-w)*P.eval ((z*w)^2) := by
      dsimp only [E]; simp_rw [cell,sum_add_distrib]
      have pick i (hi : i∈range n) : (∑ j∈range n,if i=j then c*(z*w)*(1-z)*(1-w)*
          (P.coeff i*((z*w)^2)^i) else 0)=c*(z*w)*(1-z)*(1-w)*(P.coeff i*((z*w)^2)^i) := by
        simp [hi]
      rw [sum_congr rfl (fun i hi => pick i hi),←mul_sum,eval_eq_sum_range]; dsimp only [n,F]
      simp_rw [←mul_sum]; rw [←sum_mul,←mul_sum]
    have poly : P.eval ((z*w)^2)=∏ t∈T,((z*w)^2-t^2) := by simp [P,eval_prod]
    rw [poly] at a; refine ⟨by linarith only [a],?_⟩
    have p := mul_pos
      (mul_pos (mul_pos pc (mul_pos hz.1 hw.1)) (sub_pos.mpr hz.2)) (sub_pos.mpr hw.2)
    rw [a,add_eq_left,mul_eq_zero,or_iff_right p.ne',prod_eq_zero_iff]; constructor
    · rintro ⟨t,mem,e⟩; have same : z*w=t := by
        have h := sub_eq_zero.mp e; nlinarith only [h,mul_pos hz.1 hw.1,(box t mem).1,
          sq_nonneg (z*w-t)]
      simpa only [same] using mem
    · intro mem; exact ⟨z*w,mem,sub_self _⟩

end MathlibExt.Probability
