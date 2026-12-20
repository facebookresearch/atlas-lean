/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Polynomial Finset
open scoped Topology ContDiff

/-- **Smooth tests can realize any finite derivative data at the edge of a transition.**
For each degree $q$ a smooth real test can vanish on $(-\infty,-1/2]$ and equal a degree-$q$
polynomial on $[1/2,\infty)$. More generally one can prescribe all derivatives at $1/2$
by any eventually zero sequence, keeping the same left-hand vanishing. Finally every
real polynomial agrees on $[-1,1]$ with a smooth test vanishing for $|x|\ge2$.
Here order zero means the value of the test itself.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.43(a–c), p. 381, which asks for smooth one-sided polynomial
tails, prescribed finitely supported endpoint derivatives, and a compactly supported polynomial
extension. The cutoff constructions and derivative identities are proved here. -/
theorem smooth_endpoint_test_jets :
    (∀ q : ℕ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ≤ -(1/2:ℝ), f x = 0) ∧
      ∀ x ≥ (1/2:ℝ), f x = x^q) ∧
    (∀ (a : ℕ → ℝ) (N : ℕ), (∀ k ≥ N, a k = 0) → ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ (∀ x ≤ -(1/2:ℝ), g x = 0) ∧ ∀ k, iteratedDeriv k g (1/2) = a k) ∧
    (∀ p : ℝ[X], ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ Set.Icc (-1:ℝ) 1, g x = p.eval x) ∧
      ∀ x : ℝ, 2 ≤ |x| → g x = 0) := by
  let C x := smoothTransition (2*x+1)
  have smooth : ContDiff ℝ ∞ C := smoothTransition.contDiff.comp (by fun_prop)
  have lo {x : ℝ} (h : x≤ -(1/2:ℝ)) : C x=0 := smoothTransition.zero_of_nonpos (by linarith)
  have hi {x : ℝ} (h : 0≤x) : C x=1 := smoothTransition.one_of_one_le (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro q; refine ⟨fun x => C x*x^q,smooth.mul (by fun_prop),fun x h => by simp [lo h],?_⟩
    intro x h; simp [hi (by linarith : 0≤x)]
  · intro a N hn; let term j (x : ℝ) := (a j/j.factorial)*(x-1/2)^j
    let P x := ∑ j ∈ range N,term j x
    have sm j : ContDiff ℝ ∞ (term j) := by dsimp [term]; fun_prop
    have ps : ContDiff ℝ ∞ P := ContDiff.sum (fun j _ => sm j)
    refine ⟨fun x => C x*P x,smooth.mul ps,fun x h => by simp [lo h],?_⟩; intro k
    have near : (fun x => C x*P x)=ᶠ[𝓝 (1/2:ℝ)] P := by
      filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1/2)] with x h; simp [hi h.le]
    rw [near.iteratedDeriv_eq k]; dsimp only [P]
    rw [iteratedDeriv_fun_sum (fun j _ => (sm j).contDiffAt.of_le (by simp))]
    have value j : iteratedDeriv k (term j) (1/2)=if k=j then a j else 0 := by
      dsimp only [term]
      rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const (f := fun x : ℝ => x^j)]
      simp only [sub_self,iteratedDeriv_fun_pow_zero]; split_ifs with e
      · field_simp
      · ring
    simp_rw [value]; by_cases inR : k<N
    · simp [inR]
    · simp [inR,hn k (le_of_not_gt inR)]
  · intro p; let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    refine ⟨fun x => b x*p.eval x,b.contDiff.mul (by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞),?_,?_⟩
    · intro x hx; have eq : b x=1 := b.one_of_mem_closedBall (by
        change dist x 0≤1; rw [Real.dist_eq,sub_zero,abs_le]; exact hx)
      simp [eq]
    · intro x hx; have eq : b x=0 := b.zero_of_le_dist (by
        simpa only [Real.dist_eq,sub_zero] using hx)
      simp [eq]

end MathlibExt.Complexity
