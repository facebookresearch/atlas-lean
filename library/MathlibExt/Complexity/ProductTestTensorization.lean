/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset
open scoped BigOperators

private lemma block_sum {A : Type*} [Fintype A] (n : ℕ) (h : (Fin (n + 1) → A) → ℝ) :
    (∑ x,h x) = ∑ b : A, ∑ y : Fin n → A,h (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp h,Fintype.sum_prod_type]; rfl

/-- **Single-symbol correlation bounds extend to independent products.**
Draw two words of length $n$ over a finite probability alphabet. Independently in each
position, draw the first symbol from the law, then keep it with probability $r\in[0,1]$
or redraw it from the same law. Fix finite exponents $p,q\ge1$. If the expected product
of any two real tests on one such pair is bounded by their respective $p$- and $q$-norms,
the same holds for every pair of word tests, with norms under the product law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Two-Function Hypercontractivity Induction Theorem, p. 261, for positive
word length. The finite-exponent statement, including the empty word, is proved here. -/
theorem product_test_tensorization {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ)
    (prob : (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1) (r : Set.Icc (0 : ℝ) 1) (p q : ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let K := fun a b : A => w a * ((if a=b then (r:ℝ) else 0) + (1-r)*w b)
    let N := fun t (h : A → ℝ) => (∑ a, w a * |h a|^t)^(1/t)
    (∀ F G : A → ℝ, (∑ a, ∑ b, K a b*F a*G b) ≤ N p F*N q G) →
      ∀ n (F G : (Fin n → A) → ℝ),
      (∑ x, ∑ y, (∏ i, K (x i) (y i))*F x*G y) ≤
        (∑ x, (∏ i, w (x i))*|F x|^p)^(1/p)*(∑ y, (∏ i, w (y i))*|G y|^q)^(1/q) := by
  classical
  intro K N base n
  have kn a b : 0≤K a b := by
    dsimp only [K]
    apply mul_nonneg (prob.1 _) (add_nonneg _ (mul_nonneg (sub_nonneg.mpr r.property.2) (prob.1 _)))
    split_ifs <;> first | exact r.property.1 | rfl
  let norm {n : ℕ} (t : ℝ) (F : (Fin n → A) → ℝ) := (∑ x,(∏ i,w (x i))*|F x|^t)^(1/t)
  have splitNorm {n : ℕ} t (tp : 0<t) (F : (Fin (n + 1) → A) → ℝ) :
      N t (fun a => norm t (fun x => F (Fin.cons a x)))=norm t F := by
    dsimp only [N,norm]; congr 1; rw [block_sum n]; apply sum_congr rfl; intro a _
    let u := ∑ x : Fin n → A,(∏ i,w (x i))*|F (Fin.cons a x)|^t
    have un : 0≤u := sum_nonneg fun x _ =>
      mul_nonneg (prod_nonneg fun _ _ => prob.1 _) (rpow_nonneg (abs_nonneg _) _)
    change w a*|u^(1/t)|^t=_; rw [abs_of_nonneg (rpow_nonneg un _),one_div,rpow_inv_rpow un tp.ne']
    dsimp only [u]; rw [mul_sum]; apply sum_congr rfl; intro x _
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ]; ring
  induction n with
  | zero => intro F G; simp [one_div,rpow_rpow_inv (abs_nonneg _) (show p≠0 by linarith),
      rpow_rpow_inv (abs_nonneg _) (show q≠0 by linarith), ← abs_mul,le_abs_self]
  | succ n ih =>
    intro F G
    let f a (x : Fin n → A) := F (Fin.cons a x); let g b (y : Fin n → A) := G (Fin.cons b y)
    have eq : (∑ x,∑ y,(∏ i,K (x i) (y i))*F x*G y) =
        ∑ a,∑ b,K a b*(∑ x,∑ y,(∏ i,K (x i) (y i))*f a x*g b y) := by
      rw [block_sum n]; apply sum_congr rfl; intro a _
      simp_rw [block_sum n (fun y => _)]
      rw [sum_comm]; apply sum_congr rfl; intro b _; simp_rw [mul_sum]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,f,g]; ring
    rw [eq]; apply LE.le.trans (sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih (f a) (g b)) (kn a b))
    change (∑ a, ∑ b,K a b*(norm p (f a)*norm q (g b)))≤norm p F*norm q G
    simp_rw [← mul_assoc]; apply (base _ _).trans_eq
    rw [splitNorm p (by linarith) F,splitNorm q (by linarith) G]

end MathlibExt.Complexity
