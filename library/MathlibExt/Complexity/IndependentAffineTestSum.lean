/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real
open scoped BigOperators
noncomputable section

private def N {A : Type*} [Fintype A] (u : A → ℝ) (p : ℝ) (z : A → ℝ) :=
  (∑ x, u x * (z x)^p)^(1/p)
private lemma base {A : Type*} [Fintype A] {u z : A → ℝ} (hu : ∀ x, 0 ≤ u x) (hz : ∀ x, 0 ≤ z x)
    (p : ℝ) : 0≤∑ x,u x*(z x)^p := sum_nonneg fun x _ => mul_nonneg (hu x) (rpow_nonneg (hz x) _)
private lemma Nmono {A : Type*} [Fintype A] (u : A → ℝ) (hu : ∀ x, 0 ≤ u x) {p : ℝ} (hp : 0 < p)
    {f g : A → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : N u p f≤N u p g := by
  apply rpow_le_rpow (base hu hf _) _ (by positivity); apply sum_le_sum; intro x _
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hf x) (h x) hp.le) (hu x)
private lemma prodNorm {A B : Type*} [Fintype A] [Fintype B] (u : A → ℝ) (w : B → ℝ)
    (hw : ∀ y, 0 ≤ w y) (p : ℝ) (hp : 0 < p) (h : A → B → ℝ) (hn : ∀ x y, 0 ≤ h x y) :
    N u p (fun x => N w p (h x))=(∑ x,∑ y,u x*w y*(h x y)^p)^(1/p) := by
  dsimp only [N]; congr 1; apply sum_congr rfl; intro x _
  rw [one_div,rpow_inv_rpow (base hw (hn x) p) hp.ne',mul_sum]; simp only [mul_assoc]
private lemma mixed {A B : Type*} [Fintype A] [Fintype B] (u : A → ℝ) (w : B → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ y, 0 ≤ w y) (p q : ℝ) (hp : 0 < p) (pq : p ≤ q)
    (h : A → B → ℝ) (hn : ∀ x y, 0 ≤ h x y) :
    N u q (fun x => N w p (h x)) ≤ N w p (fun y => N u q (fun x => h x y)) := by
  classical
  let t := q/p; have one : 1≤t := (one_le_div hp).mpr pq
  have tp : 0<t := zero_lt_one.trans_le one; have qp := hp.trans_le pq
  let v y x := u x^(1/t)*w y*(h x y)^p
  have vp y x : 0≤v y x :=
    mul_nonneg (mul_nonneg (rpow_nonneg (hu _) _) (hw _)) (rpow_nonneg (hn ..) _)
  have tri (s : Finset B) : (∑ x,(∑ y ∈ s,v y x)^t)^(1/t) ≤ ∑ y ∈ s,(∑ x,(v y x)^t)^(1/t) := by
    induction s using Finset.induction_on with
    | empty => simp [zero_rpow tp.ne',zero_rpow (inv_pos.mpr tp).ne']
    | @insert y s hy ih =>
      simp only [sum_insert hy]; apply le_trans _ (add_le_add le_rfl ih)
      exact Lp_add_le_of_nonneg univ one (fun x _ => vp y x)
        (fun x _ => sum_nonneg fun i _ => vp i x)
  have collapse (x : A) : (∑ y,v y x)^t=u x*(∑ y,w y*(h x y)^p)^t := by
    dsimp only [v]; simp_rw [mul_assoc]
    rw [← mul_sum,mul_rpow (rpow_nonneg (hu _) _) (base hw (hn x) _),
      one_div,rpow_inv_rpow (hu _) tp.ne']
  have val y : (∑ x,(v y x)^t)^(1/t)=w y*N u t (fun x => (h x y)^p) := by
    dsimp only [N,v]
    simp_rw [show ∀ x,u x^(1/t)*w y*(h x y)^p=w y*(u x^(1/t)*(h x y)^p) by intro x; ring,
      mul_rpow (hw y) (mul_nonneg (rpow_nonneg (hu _) _) (rpow_nonneg (hn ..) _)),
      mul_rpow (rpow_nonneg (hu _) _) (rpow_nonneg (hn ..) _),one_div,rpow_inv_rpow (hu _) tp.ne']
    rw [← mul_sum,mul_rpow (rpow_nonneg (hw _) _) (base hu (fun x => rpow_nonneg (hn x y) _) _),
      rpow_rpow_inv (hw y) tp.ne']
  have H := tri univ; simp_rw [collapse,val] at H
  have I (x : A) : (N w p (h x))^q=(∑ y,w y*(h x y)^p)^t := by
    dsimp only [N,t]; rw [← rpow_mul (base hw (hn x) _),one_div,inv_mul_eq_div]
  have J y : N u t (fun x => (h x y)^p)=(N u q (fun x => h x y))^p := by
    dsimp only [N]; simp_rw [← rpow_mul (hn ..),show p*t=q by dsimp only [t]; field_simp]
    rw [← rpow_mul (base hu (fun x => hn x y) _)]; congr 1; dsimp only [t]; field_simp
  simp_rw [J] at H
  have root := rpow_le_rpow (rpow_nonneg (base hu (fun x => base hw (hn x) p) t) _) H
    (one_div_pos.mpr hp).le
  change (∑ x,u x*(N w p (h x))^q)^(1/q)≤_
  simp_rw [I]
  rw [← rpow_mul (base hu (fun x => base hw (hn x) p) _),
    show 1/t*(1/p)=1/q by dsimp only [t]; field_simp] at root
  exact root

/-- **Independent addition preserves affine-test hypercontractivity.**
Draw two independent real inputs from finite probability spaces, and let $1\le p\le q$
be finite real exponents. Fix $0\le r<1$. Suppose each input $Z$ satisfies
$\|a+rbZ\|_q\le\|a+bZ\|_p$ for every real offset $a$ and slope $b$. Their sum satisfies
the same bound, with norms taken under the joint product law. The proof uses neither the
normalisation of the weights nor the bounds on $r$; they are kept to match the source's
setting.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.15, p. 257, for sums of independent hypercontractive
inputs. Exercise 10.1, p. 312, asks for the mixed-norm inequality; Exercise 10.2(b), p. 313,
applies it to the sum. The finite-support case with finite real exponents is proved here; no
claim for infinite exponents or general laws is made. -/
theorem independent_affine_test_sum {A B : Type*} [Fintype A] [Fintype B]
    (u : {d : A → ℝ // (∑ x, d x) = 1}) (w : {d : B → ℝ // (∑ y, d y) = 1})
    (hu : ∀ x, 0 ≤ u.val x) (hw : ∀ y, 0 ≤ w.val y) (X : A → ℝ) (Y : B → ℝ)
    (p q : ℝ) (hp : 1 ≤ p) (pq : p ≤ q) (r : Set.Ico (0 : ℝ) 1) :
    let nx := fun (t : ℝ) (f : A → ℝ) => (∑ x, u.val x*|f x|^t)^(1/t)
    let ny := fun (t : ℝ) (f : B → ℝ) => (∑ y, w.val y*|f y|^t)^(1/t)
    let joint := fun (t : ℝ) (f : A → B → ℝ) => (∑ x, ∑ y, u.val x*w.val y*|f x y|^t)^(1/t)
    (∀ a b : ℝ, nx q (fun x => a+r*b*X x) ≤ nx p (fun x => a+b*X x)) →
      (∀ a b : ℝ, ny q (fun y => a+r*b*Y y) ≤ ny p (fun y => a+b*Y y)) →
      ∀ a b : ℝ, joint q (fun x y => a+r*b*(X x+Y y)) ≤ joint p (fun x y => a+b*(X x+Y y)) := by
  intro nx ny joint hx hy a b
  let F x y := |(a+r*b*X x)+r*b*Y y|
  let H x y := |(a+r*b*X x)+b*Y y|
  let G x y := |(a+b*Y y)+b*X x|
  have pp := zero_lt_one.trans_le hp; have qp := pp.trans_le pq
  have first x : N w.val q (F x) ≤ N w.val p (H x) := hy (a+r*b*X x) b
  have second y : N u.val q (fun x => H x y) ≤ N u.val p (fun x => G x y) := by
    have eq : (fun x => H x y)=fun x => |(a+b*Y y)+r*b*X x| := by
      funext x; dsimp only [H]; congr 1; ring
    rw [eq]; exact hx (a+b*Y y) b
  have L := Nmono u.val hu qp (fun x => rpow_nonneg (base hw (fun y => abs_nonneg _) _) _) first
  have mid := mixed u.val w.val hu hw p q pp pq H (fun _ _ => abs_nonneg _)
  have R := Nmono w.val hw pp (fun y => rpow_nonneg (base hu (fun x => abs_nonneg _) _) _) second
  have E := L.trans (mid.trans R)
  change N u.val q (fun x => N w.val q (F x)) ≤ N w.val p (fun y => N u.val p (fun x => G x y)) at E
  rw [prodNorm u.val w.val hw q qp F (fun _ _ => abs_nonneg _),
    prodNorm w.val u.val hu p pp (fun y x => G x y) (fun _ _ => abs_nonneg _)] at E
  dsimp only [joint,F,G] at E ⊢; conv_rhs at E => rw [sum_comm]
  convert E using 1 <;> congr 1 <;> apply sum_congr rfl <;> intro x _ <;> apply sum_congr rfl <;>
    intro y _ <;> ring_nf

end
end MathlibExt.Complexity
