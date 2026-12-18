/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private lemma gibbs {Y : Type*} [Fintype Y] (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 < q y) (pn : ∑ y, p y = 1) (qn : ∑ y, q y = 1) : 0 ≤ ∑ y, p y*log (p y/q y) := by
  have e y : q y*klFun (p y/q y) = p y*log (p y/q y)+q y-p y := by
    dsimp [klFun]; field_simp [(hq y).ne']
  have nn := sum_nonneg (s := univ) fun y _ =>
    mul_nonneg (hq y).le (klFun_nonneg (div_nonneg (hp y) (hq y).le))
  simp_rw [e,sum_sub_distrib,sum_add_distrib,pn,qn] at nn; linarith

/-- **Gibbs reconstruction update decreases the information-distortion objective.**
Let $p$ be a law on a finite source alphabet and $W$ a channel to a finite nonempty
reconstruction alphabet with positive output marginal $q=pW$. Given a real distortion table $d$,
replace each row by the normalized weights $G_x(y)\propto q_y e^{-d(x,y)}$, then replace $q$ by
$pG$. The value of mutual information in nats plus expected distortion cannot increase. More
precisely its decrease is $\sum_x p_x D(W_x\Vert G_x)+D(pG\Vert q)$; rows of $W$ may contain
zeros.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §5.6, (5.28), (5.30) and the reconstruction iterations, pp. 102–103.
The exact decrease is proved for the stated finite update.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gibbs_reconstruction_descent {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : X → ℝ) (W d : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) :
    let out := fun (K : X → Y → ℝ) y => ∑ x, p x*K x y
    let q := out W
    let w := fun x y => q y*exp (-d x y)
    let G := fun x y => w x y/(∑ z, w x z)
    let D := fun (a b : Y → ℝ) => ∑ y, a y*log (a y/b y)
    let F := fun K => ∑ x, p x*(D (K x) (out K) + ∑ y, K x y*d x y)
    (∀ y, 0 < q y) → (∀ x, ∑ y, G x y = 1) ∧ F G ≤ F W ∧
      F W-F G = (∑ x, p x*D (W x) (G x))+D (out G) q := by
  classical
  intro out q w G D F q0
  let Z := fun x => ∑ y, w x y
  have z0 x : 0 < Z x := sum_pos (fun y _ => mul_pos (q0 y) (exp_pos _)) univ_nonempty
  have g0 x y : 0 < G x y := div_pos (mul_pos (q0 _) (exp_pos _)) (z0 x)
  have gn x : ∑ y, G x y = 1 := by dsimp only [G]; rw [← sum_div,div_self (z0 x).ne']
  have norm K (h : ∀ x, ∑ y, K x y = 1) : ∑ y, out K y = 1 := by
    dsimp only [out]; rw [sum_comm]; simp only [← mul_sum,h,mul_one,pn]
  have ex : ∃ x, 0 < p x := by by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith
  obtain ⟨i,hi⟩ := ex
  have b0 y : 0 < out G y := sum_pos' (fun x _ => mul_nonneg (hp _) (g0 _ _).le)
    ⟨i,mem_univ _,mul_pos hi (g0 _ _)⟩
  have grow x y : log (G x y) = log (q y)-d x y-log (Z x) := by
    rw [log_div (mul_pos (q0 _) (exp_pos _)).ne' (z0 x).ne',
      log_mul (q0 _).ne' (exp_pos _).ne',log_exp]; ring
  have per x (K : Y → ℝ) (kn : ∑ y, K y = 1) :
      D K q + ∑ y, K y*d x y = D K (G x)-log (Z x) := by
    have e y : K y*log (K y/q y)+K y*d x y = K y*log (K y/G x y)-K y*log (Z x) := by
      by_cases z : K y=0
      · simp [z]
      · rw [log_div z (q0 _).ne',log_div z (g0 _ _).ne',grow]; ring
    dsimp only [D]
    rw [← sum_add_distrib,sum_congr rfl fun y _ => e y,sum_sub_distrib,← sum_mul,kn,one_mul]
  have switch x : D (G x) q-D (G x) (out G) = ∑ y, G x y*log (out G y/q y) := by
    dsimp only [D]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _
    rw [log_div (g0 _ _).ne' (q0 _).ne',log_div (g0 _ _).ne' (b0 _).ne',
      log_div (b0 _).ne' (q0 _).ne']; ring
  have costs x : (D (W x) q+∑ y, W x y*d x y)-(D (G x) (out G)+∑ y, G x y*d x y) =
      D (W x) (G x)+∑ y, G x y*log (out G y/q y) := by
    have self : D (G x) (G x) = 0 := by simp [D,(g0 x _).ne']
    linarith [per x (W x) (wn x),per x (G x) (gn x),switch x]
  have identity : F W-F G = (∑ x, p x*D (W x) (G x))+D (out G) q := by
    dsimp only [F]; change (∑ x, p x*(D (W x) q+_))-_ = _
    rw [← sum_sub_distrib]; simp_rw [← mul_sub,costs,mul_add,sum_add_distrib]; congr 1
    simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul]; rfl
  refine ⟨gn,?_,identity⟩
  have a := sum_nonneg (s := univ) fun x _ =>
    mul_nonneg (hp x) (gibbs _ _ (hw x) (g0 x) (wn x) (gn x))
  have b := gibbs _ _ (fun y => (b0 y).le) q0 (norm G gn) (norm W wn)
  change 0 ≤ ∑ x, p x*D (W x) (G x) at a; change 0 ≤ D (out G) q at b; linarith

end InformationTheory
