/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

private lemma reduceZeros {k : ℕ} (f g : ℝ → ℝ) (der : ∀ t, HasDerivAt f (g t) t)
    (x : Fin (k + 1) → ℝ) (inc : StrictMono x) (zero : ∀ i, f (x i) = 0) :
    ∃ y : Fin k → ℝ,StrictMono y ∧ ∀ j,g (y j)=0 := by
  have cont := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  have roll (i : Fin k) := exists_hasDerivAt_eq_zero (inc (Fin.castSucc_lt_succ (i := i)))
    cont.continuousOn ((zero _).trans (zero _).symm) (fun t _ => der t)
  choose y hy zy using roll; refine ⟨y,?_,zy⟩; intro i j le
  exact (hy i).2.trans_le ((inc.monotone (show i.succ≤j.castSucc from le)).trans (hy j).1.le)

private lemma affineZeros (k : ℕ) (a b l : Fin k → ℝ) (distinct : Function.Injective l)
    (x : Fin (2 * k) → ℝ) (inc : StrictMono x)
    (zero : ∀ i, (∑ j, (a j + b j * x i) * exp (l j * x i)) = 0) : ∀ j,a j=0 ∧ b j=0 := by
  induction k with
  | zero => intro j; exact j.elim0
  | succ k ih =>
    let d := fun j : Fin k => l j.succ-l 0
    let A := fun j => b j.succ+d j*a j.succ
    let B := fun j => d j*b j.succ
    let F := fun t => (a 0+b 0*t)+∑ j : Fin k,(a j.succ+b j.succ*t)*exp (d j*t)
    let G := fun t => b 0+∑ j : Fin k,(A j+B j*t)*exp (d j*t)
    let H := fun t => ∑ j : Fin k,(B j+d j*A j+d j*B j*t)*exp (d j*t)
    have single (a b l t : ℝ) : HasDerivAt (fun z => (a+b*z)*exp (l*z))
        ((b+l*a+l*b*t)*exp (l*t)) t := by
      convert (((hasDerivAt_id t).const_mul b).const_add a).mul
        (((hasDerivAt_id t).const_mul l).exp) using 1 <;>
        first | rfl | (dsimp; ring)
    have df t : HasDerivAt F (G t) t := by
      apply HasDerivAt.add _ (HasDerivAt.fun_sum fun j _ => single (a j.succ) (b j.succ) (d j) t)
      simpa using (((hasDerivAt_id t).const_mul (b 0)).const_add (a 0))
    have dg t : HasDerivAt G (H t) t :=
      (HasDerivAt.fun_sum fun j (_ : j∈univ) => single (A j) (B j) (d j) t).const_add _
    let idx := Fin.cast (show 2*k+1+1=2*(k+1) by omega)
    have ordered : StrictMono (x ∘ idx) := fun i j le => inc le
    have zeros i : F (x (idx i))=0 := by
      let t := x (idx i); have e := congrArg (· *exp (-l 0*t)) (zero (idx i))
      rw [sum_mul,Fin.sum_univ_succ] at e; change (a 0+b 0*t)*exp (l 0*t)*exp (-l 0*t)+_=0*_ at e
      have id j : (a j+b j*t)*exp (l j*t)*exp (-l 0*t)=(a j+b j*t)*exp ((l j-l 0)*t) := by
        rw [mul_assoc,←exp_add]; congr 2; ring
      simpa only [id,sub_self,zero_mul,exp_zero,mul_one,F,d,t] using e
    obtain ⟨y,iy,zy⟩ := reduceZeros F G df (x ∘ idx) ordered zeros
    obtain ⟨z,iz,zz⟩ := reduceZeros G H dg y iy zy
    have sep : Function.Injective d := fun i j h =>
      Fin.succ_injective _ (distinct (sub_left_inj.mp h))
    have gone := ih (fun j => B j+d j*A j) (fun j => d j*B j) d sep z iz zz
    have tail j : a (Fin.succ j)=0 ∧ b j.succ=0 := by
      have nd : d j≠0 := sub_ne_zero.mpr (fun e => Fin.succ_ne_zero j (distinct e))
      have bz := (mul_eq_zero.mp (gone j).2).resolve_left nd
      have bj := (mul_eq_zero.mp bz).resolve_left nd
      have e := (gone j).1; rw [bz,zero_add] at e; have az := (mul_eq_zero.mp e).resolve_left nd
      dsimp only [A] at az; rw [bj,zero_add] at az; exact ⟨(mul_eq_zero.mp az).resolve_left nd,bj⟩
    have at0 := zeros (0 : Fin (2*k+1+1)); have at1 := zeros (1 : Fin (2*k+1+1))
    simp only [F,(tail _).1,(tail _).2,zero_mul,add_zero,sum_const_zero] at at0 at1
    have lt := ordered (show (0 : Fin (2*k+1+1))<1 by exact Fin.zero_lt_one)
    change x (idx 0)<x (idx 1) at lt
    have dz : b 0*(x (idx 0)-x (idx 1))=0 := by linarith only [at0,at1]
    have b0 : b 0=0 := (mul_eq_zero.mp dz).resolve_right (sub_ne_zero.mpr lt.ne)
    intro j; refine Fin.cases ?_ tail j; exact ⟨by simpa [b0] using at0,b0⟩

/-- **A mixture of $k$ equal-width Gaussian translates has at most $2k-1$ stationary points.**
For a positive number of distinct real centers, positive weights and a common positive
variance, the derivative of their unnormalized Gaussian mixture cannot vanish at $2k$
strictly ordered real sites. More generally, a sum of $k$ distinct real exponentials times
affine functions cannot vanish at $2k$ sites unless all its affine coefficients are zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The
distinct stationary-point bound for finite equal-width Gaussian mixtures is proved here. -/
theorem gaussian_mixture_stationary_point_bound {k : ℕ} (hk : 0 < k) (m w : Fin k → ℝ)
    (distinct : Function.Injective m) (pos : ∀ i, 0 < w i) (v : ℝ) (pv : 0 < v) :
    let f := fun x : ℝ => ∑ i,w i*exp (-((x-m i)^2)/(2*v))
    (∀ (a b : Fin k → ℝ) (x : Fin (2 * k) → ℝ),StrictMono x →
      (∀ t,(∑ i,(a i+b i*x t)*exp (m i*x t))=0) → ∀ i,a i=0 ∧ b i=0) ∧
      ∀ x : Fin (2*k) → ℝ,StrictMono x → ∃ j,deriv f (x j)≠0 := by
  classical
  intro f; refine ⟨fun a b x inc z => affineZeros k a b m distinct x inc z,?_⟩
  intro x inc; by_contra! all
  let u := fun i => w i*exp (-(m i)^2/(2*v))/v; let l := fun i => m i/v
  have der i t : HasDerivAt (fun y : ℝ => w i*exp (-((y-m i)^2)/(2*v)))
      ((w i*((m i-t)/v))*exp (-((t-m i)^2)/(2*v))) t := by
    have arg : HasDerivAt (fun y : ℝ => -((y-m i)^2)/(2*v)) ((m i-t)/v) t := by
      convert ((((hasDerivAt_id t).sub_const (m i)).pow 2).neg.div_const (2*v)) using 1 <;>
        first | rfl | (dsimp; ring)
    convert (arg.exp.const_mul (w i)) using 1; ring
  have van j : (∑ i,(u i*m i+(-u i)*x j)*exp (l i*x j))=0 := by
    have eq := all j; rw [(HasDerivAt.fun_sum (fun i (_ : i∈univ) => der i (x j))).deriv] at eq
    apply mul_left_cancel₀ (exp_pos (-((x j)^2)/(2*v))).ne'; rw [mul_zero,←eq,mul_sum]
    apply sum_congr rfl; intro i _; dsimp only [u,l]
    rw [show -((x j-m i)^2)/(2*v)= -((x j)^2)/(2*v)+(-(m i)^2/(2*v))+m i/v*x j by ring,
      exp_add,exp_add]; ring
  have got := affineZeros k (fun i => u i*m i) (fun i => -u i) l
    (fun i j h => distinct ((div_left_inj₀ pv.ne').mp h)) x inc van
  let i : Fin k := ⟨0,hk⟩; have bad := (got i).2
  exact (neg_ne_zero.mpr (div_pos (mul_pos (pos i) (exp_pos _)) pv).ne') bad

end MathlibExt.Probability
