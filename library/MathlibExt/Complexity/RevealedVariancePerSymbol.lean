/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.EfronStein
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Function

private def E {A : Type*} [Fintype A] (p : A → ℝ) {k : ℕ} (f : (Fin k → A) → ℝ) :=
  ∑ x,(∏ i,p (x i))*f x

private lemma split {A : Type*} [Fintype A] (p : A → ℝ) {k : ℕ} (i : Fin (k + 1))
    (f : (Fin (k + 1) → A) → ℝ) : E p f=E p (fun y => ∑ a,p a*f (i.insertNth a y)) := by
  dsimp only [E]; rw [← (Fin.insertNthEquiv (fun _ : Fin (k+1) => A) i).sum_comp
    (fun x => (∏ j,p (x j))*f x),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl; intro y _; rw [mul_sum]; apply sum_congr rfl; intro a _
  rw [Fin.insertNthEquiv_apply]; dsimp only
  rw [Fin.prod_univ_succAbove (fun j => p (i.insertNth (α := fun _ => A) a y j)) i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]; ring

private lemma pair {A : Type*} [Fintype A] (p h : A → ℝ) (hp : ∑ a, p a = 1) :
    (∑ a,p a*∑ b,p b*(h a-h b)^2)=2*((∑ a,p a*h a^2)-(∑ a,p a*h a)^2) := by
  have term a b : p b*(h a-h b)^2 = h a^2*p b - (2*h a)*(p b*h b) + p b*h b^2 := by ring
  simp_rw [term,sum_add_distrib,sum_sub_distrib, ← mul_sum,hp,mul_one,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,hp,one_mul]; simp_rw [show ∀ a,p a*(2*h a*(∑ b,p b*h b))=
    (2*(∑ b,p b*h b))*(p a*h a) by intro; ring, ← mul_sum]; ring

/-- **Revealed variance per observed symbol is nondecreasing for symmetric product scores.**
Draw $N$ independent symbols from the same finite nonempty alphabet with law $p$. Let
$g_k$ denote the score after averaging all but $k$ revealed symbols. Each kernel is invariant under
permuting its arguments and averaging the first symbol of $g_{k+1}$ gives $g_k$. Thus the
same kernels describe all reveal orders.
For $1\le s\le t\le N$, $\operatorname{Var}(g_s)/s\le\operatorname{Var}(g_t)/t$ under the
respective product laws. Only kernels through order $N$ enter the assertion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.22, p. 237, which asks for monotonicity of revealed variance
divided by the number of observed coordinates for a symmetric function on an iid finite product.
The conditional scores are represented here by their successively marginalized kernels and the
proof uses the finite Efron–Stein inequality. -/
theorem revealed_variance_per_symbol {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ)
    (nn : ∀ a, 0 ≤ p a) (mass : (∑ a, p a) = 1) (N : ℕ)
    (g : (k : ℕ) → (Fin k → A) → ℝ)
    (sym : ∀ k ≤ N, ∀ (x : Fin k → A) (σ : Equiv.Perm (Fin k)), g k (x ∘ σ) = g k x)
    (nextMean : ∀ k < N, ∀ y, (∑ a, p a * g (k + 1) (Fin.cons a y)) = g k y) :
    let V := fun k => (∑ x, (∏ j, p (x j)) * g k x ^ 2) - (∑ x, (∏ j,p (x j)) * g k x)^2
    ∀ s t : ℕ, 0 < s → s ≤ t → t ≤ N → V s / s ≤ V t / t := by
  intro V
  have marg k (hk : k<N) (i : Fin (k+1)) (y : Fin k → A) :
      (∑ a,p a*g (k+1) (i.insertNth a y))=g k y := by
    rw [← nextMean k hk y]; apply sum_congr rfl; intro a _
    rw [← Fin.cons_comp_cycleRange]; exact congrArg (p a * ·)
      (sym (k+1) (by omega) (Fin.cons a y) i.cycleRange)
  have wmass k : E p (fun _ : Fin k → A => (1:ℝ))=1 := by
    dsimp only [E]; simp only [mul_one]; rw [← Fintype.prod_sum (fun (_ : Fin k) a => p a)]
    simp [mass]
  have adj k (hk : k<N) : (k+1:ℕ)*V k ≤ k*V (k+1) := by
    let f := g (k+1); let μ := E p f; let B := E p (fun x => f x^2)
    have mean : μ=E p (g k) := by dsimp only [μ,f]; rw [split p 0]; simp_rw [marg k hk]
    have varform : E p (fun x => (f x-μ)^2)=B-μ^2 := by
      dsimp only [E,B]; simp_rw [show ∀ x,(∏ j,p (x j))*(f x-μ)^2=
        (∏ j,p (x j))*f x^2 - (2*μ)*((∏ j,p (x j))*f x) + μ^2*((∏ j,p (x j))*1) by intro; ring]
      rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum]
      change _-2*μ*μ+μ^2*E p (fun _ : Fin (k+1) → A => 1)=_
      rw [wmass]; ring
    have diff (i : Fin (k+1)) :
        (∑ x : Fin (k+1) → A, ∑ a,(∏ j,p (x j))*p a*(f x-f (update x i a))^2)=
          2*(B-E p (fun y => g k y^2)) := by
      have rwgt x a : (∏ j,p (x j))*p a*(f x-f (update x i a))^2=
          (∏ j,p (x j))*(p a*(f x-f (update x i a))^2) := by ring
      simp_rw [rwgt, ← mul_sum]; change E p _=_; rw [split p i]
      have upd (y : Fin k → A) (a b : A) :
          update (i.insertNth (α := fun _ => A) a y) i b=i.insertNth b y := i.update_insertNth ..
      simp_rw [upd,pair p _ mass]; dsimp only [f]; simp_rw [marg k hk]
      dsimp only [B]; rw [split p i (fun x => f x^2)]; dsimp only [E]
      rw [mul_sub,mul_sum,mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    have h := MathlibExt.Probability.EfronStein.efron_stein_finite_iid_general p nn mass f
    change E p (fun x => (f x-μ)^2)≤_ at h; rw [varform] at h; simp_rw [diff] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    change _*(E p (fun x => g k x^2)-(E p (g k))^2)≤_* (B-μ^2)
    rw [← mean]; push_cast; nlinarith only [h]
  intro s t hs st tn; induction t,st using Nat.le_induction with
  | base => exact le_rfl
  | succ t st ih =>
    apply (ih (by omega)).trans; apply (div_le_div_iff₀ (by exact_mod_cast (show 0<t by omega))
      (by positivity)).mpr; nlinarith only [adj t (by omega)]

end MathlibExt.Complexity
