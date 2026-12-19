/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real Set Filter Topology

private lemma smoothBound : ∃ C : ℝ, 0<C ∧ ∀ z, |iteratedDeriv 3 smoothTransition z|≤C := by
  have cont : Continuous (fun z => |iteratedDeriv 3 smoothTransition z|) :=
    (ContDiff.continuous_iteratedDeriv' 3 smoothTransition.contDiff).abs
  obtain ⟨u,hu,top⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) cont.continuousOn
  refine ⟨1+|iteratedDeriv 3 smoothTransition u|,by positivity,?_⟩; intro z
  rcases lt_trichotomy z 0 with l|e|r
  · have eq : smoothTransition =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds l).mono fun t h => smoothTransition.zero_of_nonpos h.le
    rw [eq.iteratedDeriv_eq 3]
    suffices (0:ℝ)≤1+|iteratedDeriv 3 smoothTransition u| by
      simpa using this
    positivity
  · subst z; have H : |iteratedDeriv 3 smoothTransition 0| ≤ |iteratedDeriv 3 smoothTransition u| :=
      top (by simp)
    linarith
  · by_cases h : z≤1
    · have H : |iteratedDeriv 3 smoothTransition z| ≤ |iteratedDeriv 3 smoothTransition u| :=
        top ⟨r.le,h⟩
      linarith
    · have eq : smoothTransition =ᶠ[𝓝 z] (fun _ => (1:ℝ)) :=
        (lt_mem_nhds (lt_of_not_ge h)).mono fun t h => smoothTransition.one_of_one_le h.le
      rw [eq.iteratedDeriv_eq 3]
      suffices (0:ℝ)≤1+|iteratedDeriv 3 smoothTransition u| by
        simpa [iteratedDeriv_const] using this
      positivity

/-- **A bound for smooth tests yields a shifted threshold bound.**
There is an absolute $C>0$ with the following property. Let $X,Y$ be real scores sampled
uniformly from finite nonempty seed sets. Suppose that for every three-times continuously
differentiable test whose third derivative has magnitude at most $M\ge0$, the two test
means differ by at most $\gamma M$, where $\gamma\ge0$. For every threshold $u$ and width
$h>0$, the probability that $X\le u$ is between the probabilities that $Y\le u-h$ and
$Y\le u+h$, with additive error $C\gamma/h^3$ on either side. In particular any $h$ with
$h^4\ge C\gamma$ gives vertical as well as horizontal error at most $h$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Figure 11.2, p. 354, describes smoothing a threshold; Corollary 11.61, p.
357, gives a shifted probability bound in the invariance principle for sums. The implication
from an abstract smooth-test error bound for the two finite score laws is proved here. -/
theorem smooth_test_threshold_transfer : ∃ C : ℝ, 0<C ∧ ∀ {A B : Type} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (X : A → ℝ) (Y : B → ℝ) (γ : ℝ), 0≤γ →
    (∀ (g : ℝ → ℝ) (M : ℝ), ContDiff ℝ 3 g → 0≤M → (∀ x, |iteratedDeriv 3 g x|≤M) →
      |(𝔼 a,g (X a))-(𝔼 b,g (Y b))|≤γ*M) → ∀ (u h : ℝ), 0<h →
    let F := fun t => 𝔼 a,if X a≤t then (1:ℝ) else 0
    let G := fun t => 𝔼 b,if Y b≤t then (1:ℝ) else 0
    G (u-h)-C*γ/h^3 ≤ F u ∧ F u ≤ G (u+h)+C*γ/h^3 ∧
      (C*γ ≤ h^4 → G (u-h)-h ≤ F u ∧ F u ≤ G (u+h)+h) := by
  obtain ⟨C,cp,bnd⟩ := smoothBound
  refine ⟨C,cp,?_⟩; intro A _ _ B _ _ X Y γ gp close u h hp F G
  let test t x := smoothTransition (h⁻¹*((t+h)-x))
  have approx t := close (test t) (C/h^3) (by dsimp [test]; fun_prop) (by positivity) (fun x => by
    dsimp only [test]
    rw [iteratedDeriv_comp_const_sub 3 (fun z => smoothTransition (h⁻¹*z)),
      iteratedDeriv_comp_const_mul smoothTransition.contDiff]
    simp only [smul_eq_mul]
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_inv,abs_of_pos hp,inv_pow]
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (bnd _) (by positivity))
  have rearr : γ*(C/h^3)=C*γ/h^3 := by ring
  have sandwich t x : (if x≤t then (1:ℝ) else 0) ≤ test t x ∧
      test t x ≤ (if x≤t+h then 1 else 0) := by
    constructor
    · split_ifs with hit
      · apply le_of_eq; symm; apply smoothTransition.one_of_one_le
        rw [inv_mul_eq_div,le_div_iff₀ hp]; linarith
      · exact smoothTransition.nonneg _
    · split_ifs with hit
      · exact smoothTransition.le_one _
      · apply le_of_eq; apply smoothTransition.zero_of_nonpos
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (by linarith)
  have hi := (expect_le_expect (s := univ) fun a _ => (sandwich u (X a)).1).trans
    (show (𝔼 a,test u (X a)) ≤ G (u+h)+C*γ/h^3 by
      have H := expect_le_expect (s := univ) fun b _ => (sandwich u (Y b)).2
      dsimp only [G]; linarith [rearr,(abs_le.mp (approx u)).2])
  have lo : G (u-h)-C*γ/h^3 ≤ F u := by
    have a := expect_le_expect (s := univ) fun b _ => (sandwich (u-h) (Y b)).1
    have b := expect_le_expect (s := univ) fun a _ => (sandwich (u-h) (X a)).2
    rw [sub_add_cancel] at b; dsimp only [F,G]; linarith [rearr,(abs_le.mp (approx (u-h))).1]
  refine ⟨lo,hi,?_⟩; intro rate
  have le : C*γ/h^3≤h := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  constructor <;> linarith

end MathlibExt.Complexity
