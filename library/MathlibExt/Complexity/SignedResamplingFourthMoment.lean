/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma local_bound {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (b : Bool) :
    let a := 𝔼 x, f x
    let c : ℝ := if b then 2/5 else -(2/5)
    (𝔼 x, (a+c*(f x-a))^4) ≤ 𝔼 x, f x^4 := by
  intro a c
  have h x : (a+c*(f x-a))^4 ≤ f x^4 - 4*(1-c)*a^3*(f x-a) := by
    have step (v : ℝ) : (a+c*v)^4 ≤ (a+v)^4-4*(1-c)*a^3*v := by
      cases b <;> dsimp [c] <;>
        nlinarith only [sq_nonneg ((315*a+133*v)*v),sq_nonneg ((315*a+117*v)*v),sq_nonneg (v^2)]
    simpa using step (f x-a)
  have J := expect_le_expect (s := univ) (fun x _ => h x)
  simpa only [expect_sub_distrib, ← mul_expect,Fintype.expect_const,show (𝔼 x,f x)=a from rfl,
    sub_self,mul_zero,sub_zero] using J

/-- **Signed resampling contracts the fourth moment of a test score.**
Let $f$ be a real response to $n$ independent uniform inputs from a finite nonempty
alphabet. A step selects a coordinate and a sign, takes the mean $a$ of the current
response over that coordinate with all others fixed, and replaces its value $v$ by
$a\pm(2/5)(v-a)$. After any finite sequence of such steps, its fourth moment is at most
the initial fourth moment. The same coordinate may be selected repeatedly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Lemma 10.43, equation (10.20), and Theorem 10.44, pp. 303–304. The proof
of Theorem 10.44 shows the bound for every fixed sign vector, applying each coordinate once,
through the one-coordinate contraction (10.21)–(10.22) and Lemma 10.43 with $c_4 = 2/5$. The
book allows any finite probability space; only the uniform distribution on a finite alphabet is
treated here. The extension to an arbitrary finite sequence of steps, with coordinates in any
order and possibly repeated, is derived here. -/
theorem signed_resampling_fourth_moment {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (f : (Fin n → A) → ℝ) (steps : List (Fin n × Bool)) :
    let step := fun (g : (Fin n → A) → ℝ) (s : Fin n × Bool) (x : Fin n → A) =>
      let a := 𝔼 t : A, g (Function.update x s.1 t)
      a + (if s.2 then (2/5:ℝ) else -(2/5))*(g x-a)
    (𝔼 x, (steps.foldl step f x)^4) ≤ 𝔼 x, f x^4 := by
  classical
  intro step
  have one (g : (Fin n → A) → ℝ) (s : Fin n × Bool) : (𝔼 x, step g s x^4) ≤ 𝔼 x,g x^4 := by
    let e := Equiv.piSplitAt s.1 (fun _ : Fin n => A)
    have split (G : (Fin n → A) → ℝ) : (𝔼 x,G x)=𝔼 z,𝔼 t : A,G (e.symm (t,z)) := by
      rw [expect_comm, ← expect_product',univ_product_univ]
      exact (Fintype.expect_equiv e.symm _ G (fun _ => rfl)).symm
    rw [split,split (fun x => g x^4)]; apply expect_le_expect; intro z _
    have view (t u : A) : Function.update (e.symm (t,z)) s.1 u=e.symm (u,z) := by
      funext j; by_cases h : j=s.1
      · subst j; simp [e,Equiv.piSplitAt]
      · simp [e,Equiv.piSplitAt,h]
    simpa only [step,view] using local_bound (fun t => g (e.symm (t,z))) s.2
  induction steps generalizing f with
  | nil => rfl
  | cons s rest ih => exact (ih (step f s)).trans (one f s)

end MathlibExt.Complexity
