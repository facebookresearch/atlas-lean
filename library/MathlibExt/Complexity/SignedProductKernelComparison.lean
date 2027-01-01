/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Set Real
open scoped BigOperators

private def avg {A : Type*} [Fintype A] (w : A → ℝ) {n : ℕ} (f : (Fin n → A) → ℝ) :=
  ∑ x, (∏ i, w (x i))*f x
private def ker {A : Type*} [DecidableEq A] (w : A → ℝ) (t : ℝ) (a b : A) :=
  (if a=b then t else 0)+(1-t)*w b
private def act {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ) {n : ℕ} (t : Fin n → ℝ)
    (f : (Fin n → A) → ℝ) (x : Fin n → A) := ∑ y,(∏ i,ker w (t i) (x i) (y i))*f y
private abbrev bit (b : Bool) : ℝ := if b then 1 else -1
private def cons {A : Type*} {n : ℕ} (a : A) (x : Fin n → A) := Fin.cons (α := fun _ => A) a x
private lemma chop {A : Type*} [Fintype A] {n : ℕ} (h : (Fin (n + 1) → A) → ℝ) :
    (∑ x,h x)=∑ a : A, ∑ y : Fin n → A,h (cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp h,Fintype.sum_prod_type]; rfl
private lemma avg_cons {A : Type*} [Fintype A] {n : ℕ} (w : A → ℝ) (h : (Fin (n + 1) → A) → ℝ) :
    avg w h=∑ a,w a*avg w (fun x => h (cons a x)) := by
  dsimp only [avg]; rw [chop]; apply sum_congr rfl; intro a _; rw [mul_sum]
  apply sum_congr rfl; intro x _; rw [Fin.prod_univ_succ]; simp [cons,mul_assoc]
private lemma act_cons {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (w : A → ℝ)
    (t : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → A) → ℝ) (a : A) (x : Fin n → A) :
    act w t f (cons a x) =
      ∑ b,ker w (t 0) a b*act w (fun i => t i.succ) (fun y => f (cons b y)) x := by
  dsimp only [act]; rw [chop]; apply sum_congr rfl; intro b _; rw [mul_sum]; apply sum_congr rfl
  intro y _; rw [Fin.prod_univ_succ]; simp [cons,mul_assoc]
private lemma linear {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (w : A → ℝ)
    (t : Fin n → ℝ) (f : (Fin (n + 1) → A) → ℝ) (c : A → ℝ) (x : Fin n → A) :
    (∑ b,c b*act w t (fun y => f (cons b y)) x)=act w t (fun y => ∑ b,c b*f (cons b y)) x := by
  dsimp only [act]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro b _; ring
private lemma single {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ) (pos : ∀ a, 0 ≤ w a)
    (law : ∑ a, w a = 1) (φ : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ φ) (v : A → ℝ) :
    (∑ a,w a*φ (∑ b,ker w (1/2) a b*v b)) ≤
      ∑ s : Bool,(1/2)*∑ a,w a*φ (∑ b,ker w (bit s) a b*v b) := by
  classical
  let m := ∑ a,w a*v a
  have formula t a : (∑ b,ker w t a b*v b)=t*v a+(1-t)*m := by
    simp only [ker,add_mul,ite_mul,zero_mul,sum_add_distrib];
    simp [m,mul_sum,mul_assoc]
  simp_rw [formula]; rw [Fintype.sum_bool]; simp only [bit,ite_true,Bool.false_eq_true,ite_false]
  have J := cv.map_sum_le (t := univ) (p := fun a => 2*m-v a)
    (fun a _ => pos a) law (fun _ _ => mem_univ _)
  simp only [smul_eq_mul,mul_sub,sum_sub_distrib, ← sum_mul,law,one_mul] at J
  change φ (2*m-m)≤_ at J; rw [show 2*m-m=m by ring] at J
  have point a : φ ((1/2)*v a+(1-1/2)*m)≤(1/2)*φ (v a)+(1/2)*φ m := by
    convert cv.2 (mem_univ (v a)) (mem_univ m) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num) using 1; norm_num [smul_eq_mul]
  have H := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (point a) (pos a)
  simp only [mul_add,mul_left_comm (w _) (1/2:ℝ),sum_add_distrib, ← mul_sum,
    ← sum_mul,law,one_mul] at H
  simp only [one_mul,sub_self,zero_mul,add_zero,neg_one_mul];
  simp_rw [show ∀ a, -v a+(1- -1)*m=2*m-v a by intro a; ring]; linarith only [H,J]
private lemma comparison {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ) (pos : ∀ a, 0 ≤ w a)
    (law : ∑ a, w a = 1) (φ : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ φ) (n : ℕ) (f : (Fin n → A) → ℝ) :
    avg w (fun x => φ (act w (fun _ => 1/2) f x)) ≤
      avg (fun _ : Bool => 1/2) (fun z => avg w (fun x => φ (act w (fun i => bit (z i)) f x))) := by
  induction n with
  | zero => simp [avg,act]
  | succ n ih =>
    rw [avg_cons,avg_cons]; simp_rw [avg_cons w (fun x => φ (act w _ f x))]
    simp_rw [act_cons]
    let T := fun b x => act w (fun _ => 1/2) (fun y : Fin n → A => f (cons b y)) x
    have H x := single w pos law φ cv (fun b => T b x)
    have non (x : Fin n → A) : 0≤∏ i,w (x i) := prod_nonneg fun i _ => pos _
    have E := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (H x) (non x)
    dsimp only [T] at E; dsimp only [avg] at E ⊢
    simp_rw [mul_sum] at E ⊢
    rw [sum_comm] at E
    conv_rhs at E => rw [sum_comm]
    apply le_trans (le_of_eq_of_le (by
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro x _; ring) E)
    apply sum_le_sum; intro s _
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum; intro a _
    have induct := ih (fun y => ∑ b,ker w (bit s) a b*f (cons b y))
    dsimp only [avg] at induct; simp_rw [← linear] at induct
    simp only [cons,Fin.cons_zero,Fin.cons_succ]
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left induct (pos a))
      (by norm_num : (0:ℝ)≤1/2) using 1 <;>
      simp only [cons,mul_sum] <;> repeat' first | apply sum_congr rfl; intro _ _ | solve | ring

/-- **Independent sign randomization dominates half resampling of a product test.**
For a real response to $n$ independent symbols with common finite probability law $w$,
let $T_t$ use the coordinate factor $t_i\mathbf1_{x_i=y_i}+(1-t_i)w(y_i)$ when summing
against the response at $y$. For any convex real $\phi$, the mean of $\phi(T_{1/2}f)$
is at most the mean of $\phi(T_rf)$ for mutually independent fair signs $r_i$ sampled
independently of the input $x$, averaging over both signs and input. In particular,
for every finite $q\ge1$ the randomized score has at least the $q$-norm of the half-noisy
score. A negative coordinate parameter specifies a signed sum that need not be a probability law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.40, equation (10.14), p. 301, for the operator $T_r$
(not read; unverified); Theorem 10.42, equation (10.16), pp. 302–303, for the norm comparison.
The comparison for an arbitrary convex $\phi$, for every $n$, is derived here. -/
theorem signed_product_kernel_comparison {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ)
    (pos : ∀ a, 0 ≤ w a) (law : (∑ a, w a) = 1) (n : ℕ) (f : (Fin n → A) → ℝ) :
    let T := fun (t : Fin n → ℝ) (x : Fin n → A) =>
      ∑ y, (∏ i, ((if x i = y i then t i else 0)+(1-t i)*w (y i)))*f y
    let L := fun φ : ℝ → ℝ => ∑ x, (∏ i, w (x i))*φ (T (fun _ => 1/2) x)
    let R := fun φ : ℝ → ℝ => ∑ z : Fin n → Bool, (∏ _ : Fin n, (1/2:ℝ))*
      ∑ x, (∏ i, w (x i))*φ (T (fun i => if z i then 1 else -1) x)
    (∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → L φ ≤ R φ) ∧ ∀ q : ℝ, 1 ≤ q →
      (L (fun v => |v|^q))^(1/q) ≤ (R (fun v => |v|^q))^(1/q) := by
  intro T L R; have all φ (cv : ConvexOn ℝ Set.univ φ) : L φ≤R φ := comparison w pos law φ cv n f
  refine ⟨all,?_⟩; intro q q1; have qp : 0≤q := by linarith
  apply rpow_le_rpow (sum_nonneg fun x _ =>
    mul_nonneg (prod_nonneg fun _ _ => pos _) (rpow_nonneg (abs_nonneg _) _)) _ (by positivity)
  change L (fun v => |v|^q) ≤ R (fun v => |v|^q)
  apply all (fun v : ℝ => |v|^q); refine ⟨convex_univ,?_⟩; intro x _ y _ a b ha hb hab
  change |a*x+b*y|^q ≤ a*|x|^q+b*|y|^q
  have tri := abs_add_le (a*x) (b*y); rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at tri
  exact (rpow_le_rpow (abs_nonneg _) tri qp).trans
    ((convexOn_rpow q1).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)

end MathlibExt.Complexity
