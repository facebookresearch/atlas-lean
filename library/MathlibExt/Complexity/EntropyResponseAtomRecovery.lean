/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Polynomial Set
open scoped BigOperators

/-- **Entropy response on a nonempty open interval avoiding tilt zeros identifies masses given
moments through degree two.**
Take two real weight profiles on the same finite set of real scores, with equal total, first moment
and second moment. In particular these may be probability laws. For each profile form the entropy
response of $(1+t x)^2$, subtracting the total tilted mass times its Lean `Real.log`, which is the
logarithm of the absolute value for nonzero mass and zero at mass zero. On any nonempty open
interval avoiding the zeros of $1+tx$ on the candidate scores, the two response curves agree if and
only if all masses agree. The interval need not contain the unperturbed point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.24(a), p. 320, asks for local second-order behavior of
entropy under a squared perturbation. Identification of finite score masses from its response on
an interval is proved here. -/
theorem entropy_response_atom_recovery (S : Finset ℝ) (p q : ℝ → ℝ) (l r : ℝ) (lr : l < r)
    (safe : ∀ x ∈ S, ∀ t ∈ Ioo l r, 1 + t * x ≠ 0)
    (mom : ∀ j ≤ 2, (∑ x ∈ S, p x * x ^ j) = ∑ x ∈ S, q x * x ^ j) :
    let h := fun t x : ℝ => (1+t*x)^2
    let mass := fun (w : ℝ → ℝ) t => ∑ x∈S,w x*h t x
    let E := fun w t => (∑ x∈S,w x*h t x*log (h t x))-mass w t*log (mass w t)
    (∀ t∈Ioo l r,E p t=E q t) ↔ ∀ x∈S,p x=q x := by
  classical
  intro h mass E
  have moments t : mass p t=mass q t := by
    have f (w : ℝ → ℝ) : mass w t=(∑ x∈S,w x*x^0)+2*t*(∑ x∈S,w x*x^1)+t^2*(∑ x∈S,w x*x^2) := by
      dsimp only [mass,h]; simp_rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro x _; ring
    rw [f,f,mom 0 (by decide),mom 1 (by decide),mom 2 (by decide)]
  let c := fun x => p x-q x
  let a := fun x t : ℝ => 1+t*x
  let k := fun x t => 2*(a x t)^2*log (a x t)
  let u := fun x t => (4*a x t*log (a x t)+2*a x t)*x
  let v := fun x t => (4*log (a x t)+6)*x^2
  let z := fun x t => 4*x^3/a x t
  let avg := fun (g : ℝ → ℝ → ℝ) t => ∑ x∈S,c x*g x t
  have pass (f g : ℝ → ℝ → ℝ) (der : ∀ x∈S,∀ t∈Ioo l r,HasDerivAt (f x) (g x t) t)
      (zero : ∀ t∈Ioo l r,avg f t=0) t (ht : t∈Ioo l r) : avg g t=0 := by
    have d : HasDerivAt (avg f) (avg g t) t := HasDerivAt.fun_sum (fun x hx => (der x hx t
      ht).const_mul (c x))
    have eq : (Ioo l r).EqOn (avg f) (fun _ => 0) := zero
    simpa only [deriv_const,d.deriv] using eq.deriv isOpen_Ioo ht
  have dx x t : HasDerivAt (a x) x t := by
    simpa [a] using ((hasDerivAt_id t).mul_const x).const_add 1
  have d1 x (hx : x∈S) t (ht : t∈Ioo l r) : HasDerivAt (k x) (u x t) t := by
    have d := dx x t; have ne := safe x hx t ht
    convert (((d.pow 2).const_mul 2).mul (d.log ne)) using 1
    dsimp [k,u,a]; field_simp [ne]; ring
  have d2 x (hx : x∈S) t (ht : t∈Ioo l r) : HasDerivAt (u x) (v x t) t := by
    have d := dx x t; have ne := safe x hx t ht
    convert ((((d.const_mul 4).mul (d.log ne)).add (d.const_mul 2)).mul_const x) using 1
    dsimp [u,v,a]; field_simp [ne]; ring
  have d3 x (hx : x∈S) t (ht : t∈Ioo l r) : HasDerivAt (v x) (z x t) t := by
    convert (((((dx x t).log (safe x hx t ht)).const_mul 4).add_const 6).mul_const (x^2)) using 1
    dsimp [v,z]; ring
  constructor
  · intro agree
    have first t (ht : t∈Ioo l r) : avg k t=0 := by
      have eq := agree t ht; dsimp only [E] at eq; rw [moments t] at eq
      have sums := sub_left_inj.mp eq
      dsimp only [avg,k,c,a]; rw [←sub_eq_zero] at sums; rw [←sum_sub_distrib] at sums
      convert sums using 1; apply sum_congr rfl; intro x _; simp only [h,log_pow]; push_cast; ring
    have last := pass v z d3 (pass u v d2 (pass k u d1 first))
    let F := fun x : ℝ => 1+C x*X
    let P : ℝ[X] := ∑ x∈S,C (c x*4*x^3)*∏ y∈S.erase x,F y
    have prod t x (hx : x∈S) : (∏ y∈S,(1+t*y))=(1+t*x)*∏ y∈S.erase x,(1+t*y) :=
      (mul_prod_erase S (fun y => 1+t*y) hx).symm
    have pe t : P.eval t=∑ x∈S,c x*4*x^3*∏ y∈S.erase x,(1+t*y) := by
      simp [P,F,eval_prod,eval_finsetSum,mul_comm t]
    have null : P=0 := by
      apply Polynomial.eq_of_infinite_eval_eq; apply (Set.Ioo_infinite lr).mono; intro t ht
      change P.eval t=eval t 0; rw [pe,eval_zero]
      have e := congrArg (fun y : ℝ => y*∏ j∈S,(1+t*j)) (last t ht); dsimp only [avg,z,a] at e
      rw [sum_mul,zero_mul] at e; convert e using 1; apply sum_congr rfl; intro x hx
      rw [prod t x hx]; have nz := safe x hx t ht
      have nz' : 1+x*t≠0 := by simpa only [mul_comm x t] using nz
      field_simp [nz,nz']
    have ident x (hx : x∈S) (nz : x≠0) : c x=0 := by
      let t := -x⁻¹; have root : 1+t*x=0 := by simp [t,nz]
      have eq := pe t; rw [null,eval_zero,sum_eq_single x] at eq
      · have other : (∏ y∈S.erase x,(1+t*y))≠0 := by
          apply prod_ne_zero_iff.mpr; intro y hy e; apply (mem_erase.mp hy).1
          dsimp only [t] at e; field_simp [nz] at e; linarith only [e]
        rcases mul_eq_zero.mp eq.symm with a|a
        · exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (pow_ne_zero _
          nz))).resolve_right (by norm_num)
        exact (other a).elim
      · intro j hj ne; rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hx⟩) root,mul_zero]
      · exact fun no => (no hx).elim
    intro x hx; apply sub_eq_zero.mp; change c x=0
    by_cases nz : x=0
    · subst x; have e := mom 0 (by decide); simp only [pow_zero,mul_one] at e
      have zz : (∑ x∈S,c x)=0 := by dsimp only [c]; rw [sum_sub_distrib,e,sub_self]
      rwa [sum_eq_single 0 (fun x h ne => ident x h ne) (fun no => (no hx).elim)] at zz
    · exact ident x hx nz
  · intro eq t _; dsimp only [E]; rw [moments t]; congr 1
    exact sum_congr rfl (fun x hx => by rw [eq x hx])

end MathlibExt.Probability
