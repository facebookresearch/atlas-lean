/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private lemma telescope (f : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ range t, (f (j+1)-f j)) = f t-f 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih]; ring

/-- **Cell peaks of the absolute error of a binomial count.**
Let $n=k+m+1$ for nonnegative integers $k,m$. For a binomial count with success
probability $p$, consider its mean absolute deviation from $np$. On the closed bias
cell $k\le np\le k+1$ it equals $2(n-k)p$ times the probability of exactly $k$
successes. Its maximum on this cell is attained only at $p=(k+1)/(n+1)$. This
includes cells touching zero or one, without assigning either boundary to just one cell.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about a common-bias sampling scheme and
uniform Hamming layers. The exact expected absolute count error and its cell peaks are proved
here. -/
theorem binomial_absolute_error_cells (k m : ℕ) :
    let n := k+m+1
    let B := fun (p : ℝ) j => (n.choose j:ℝ)*p^j*(1-p)^(n-j)
    let H := fun p => ∑ j∈range (n+1),B p j*|(j:ℝ)-n*p|
    let cell := fun p => p∈Icc (0:ℝ) 1 ∧ (k:ℝ)≤n*p ∧ n*p≤(k:ℝ)+1
    let t := ((k:ℝ)+1)/((n:ℝ)+1)
    cell t ∧ ∀ p,cell p → H p=2*(n-k:ℕ)*p*B p k ∧ H p≤H t ∧ (H p=H t ↔ p=t) := by
  classical
  intro n B H cell t
  have kn : k<n := by dsimp [n]; omega
  have nr : (n:ℝ)=(k:ℝ)+m+1 := by simp [n]
  have pn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have den : 0<(n:ℝ)+1 := by linarith
  have tp : 0<t := div_pos (by positivity) den
  have tu : t<1 := (div_lt_one den).mpr (by exact_mod_cast (Nat.add_lt_add_right kn 1))
  have tc : t*((n:ℝ)+1)=k+1 := div_mul_cancel₀ _ den.ne'
  have good : cell t := ⟨⟨tp.le,tu.le⟩,by linarith only [tc,tu],by linarith only [tc,tp]⟩
  let F := fun p : ℝ => p^(k+1)*(1-p)^(m+1)
  have exactH p (ok : cell p) : H p=2*(n-k:ℕ)*p*B p k := by
    let A := fun j : ℕ => (j:ℝ)*(1-p)*B p j
    have step j (hj : j≤n) : A (j+1)=((n:ℝ)-j)*p*B p j := by
      by_cases e : j=n
      · subst j; simp [A,B]
      · have lt := hj.lt_of_ne e
        have bin : (n.choose (j+1):ℝ)*(j+1)=(n.choose j:ℝ)*((n:ℝ)-j) := by
          have z := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_succ_right_eq n j)
          simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj] using z
        dsimp only [A,B]; rw [show n-j=(n-(j+1))+1 by omega,pow_succ p j,pow_succ (1-p)]
        push_cast; nlinarith only [congrArg (fun z : ℝ => z*p^j*p*(1-p)^(n-(j+1))*(1-p)) bin]
    have point j (hj : j∈range (n+1)) : B p j*|(j:ℝ)-n*p|=
        (if j≤k then 2*(A (j+1)-A j) else 0)-(A (j+1)-A j) := by
      have sj := step j (Nat.le_of_lt_succ (mem_range.mp hj)); rw [sj]; dsimp only [A]
      by_cases low : j≤k
      · have le := (Nat.cast_le.mpr low : (j:ℝ)≤k).trans ok.2.1
        rw [ite_eq_left low,abs_of_nonpos (sub_nonpos.mpr le)]; ring
      · have high : (k:ℝ)+1≤j := by exact_mod_cast Nat.lt_of_not_ge low
        rw [ite_eq_right low,abs_of_nonneg (sub_nonneg.mpr (ok.2.2.trans high))]; ring
    have sub : (range (n+1)).filter (fun j => j≤k)=range (k+1) := by ext i; simp; omega
    dsimp only [H]; rw [sum_congr rfl point,sum_sub_distrib,←sum_filter,sub,←mul_sum,
      telescope,telescope,step k kn.le,Nat.cast_sub kn.le]
    simp [A,B]; ring
  have scale p : 2*(n-k:ℕ)*p*B p k=(2*(n-k:ℕ)*(n.choose k:ℝ))*F p := by
    dsimp only [F,B]; rw [show n-k=m+1 by dsimp [n]; omega,pow_succ p k]; ring
  have pos : 0<(2*(n-k:ℕ)*(n.choose k:ℝ)) := by
    have u := Nat.cast_pos (α := ℝ) |>.mpr (Nat.sub_pos_of_lt kn)
    have v := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos kn.le); positivity
  have deriv x : HasDerivAt F (x^k*(1-x)^m*((k+1)-((n:ℝ)+1)*x)) x := by
    have z := (hasDerivAt_pow (k+1) x).mul (((hasDerivAt_id x).const_sub 1).pow (m+1))
    convert z using 1
    · funext v; rfl
    · simp [n,Pi.pow_apply,id_eq,pow_succ]; ring
  have left : StrictMonoOn F (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (deriv x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(deriv x).deriv]
    have q := sub_pos.mpr (hx.2.trans tu)
    apply mul_pos (mul_pos (pow_pos hx.1 _) (pow_pos q _))
    nlinarith only [tc,mul_lt_mul_of_pos_right hx.2 den]
  have right : StrictAntiOn F (Icc t 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x _ => (deriv x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(deriv x).deriv]
    apply mul_neg_of_pos_of_neg (mul_pos (pow_pos (tp.trans hx.1) _) (pow_pos (sub_pos.mpr hx.2) _))
    nlinarith only [tc,mul_lt_mul_of_pos_right hx.1 den]
  refine ⟨good,?_⟩; intro p ok; refine ⟨exactH _ ok,?_⟩
  rw [exactH p ok,exactH t good,scale,scale,mul_le_mul_iff_right₀ pos,mul_right_inj' pos.ne']
  rcases lt_trichotomy p t with lt|eq|gt
  · have h := left ⟨ok.1.1,lt.le⟩ ⟨tp.le,le_rfl⟩ lt; exact ⟨h.le,iff_of_false h.ne lt.ne⟩
  · simp [eq]
  · have h := right ⟨le_rfl,tu.le⟩ ⟨gt.le,ok.1.2⟩ gt; exact ⟨h.le,iff_of_false h.ne gt.ne'⟩

end MathlibExt.Probability
