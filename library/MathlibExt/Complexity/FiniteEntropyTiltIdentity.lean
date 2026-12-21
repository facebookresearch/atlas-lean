/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real

private lemma jensen {A : Type*} [Fintype A] (p x : A → ℝ) (p0 : ∀ i, 0 ≤ p i)
      (px : ∑ i, p i = 1) (x0 : ∀ i, 0 ≤ x i) :
      (∑ i, p i*x i)*log (∑ i, p i*x i) ≤ ∑ i, p i*(x i*log (x i)) := by
    simpa only [smul_eq_mul] using convexOn_mul_log.map_sum_le
      (fun i (_ : i∈univ) => p0 i) px (fun i _ => show x i∈Set.Ici (0:ℝ) from x0 i)

/-- **Normalizing a nonnegative tilt identifies its entropy and separates conditional costs.**
On a finite probability space with weights $w_i$, let $m=\sum_i w_i g_i>0$ and tilt the
law to $t_i=w_i g_i/m$. The unnormalized entropy is $m\sum_i t_i\log(t_i/w_i)$.
More generally, on a two-stage finite law it splits into the entropy of the conditional
means and the average of the conditional entropies. All three terms are nonnegative;
zero probability atoms contribute zero and need not be removed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.22(b–c), pp. 319–320, which asks for entropy positivity,
constancy at equality, homogeneity and a relative-entropy identity for a cube density. The
normalized finite-law identity and its additive split under a finite partition are proved here,
including zero masses. -/
theorem finite_entropy_tilt_identity {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
    (v : I → J → ℝ) (hv : ∀ i j, 0 ≤ v i j) (rows : ∀ i, ∑ j, v i j = 1)
    (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    let L := fun x : ℝ => x * log x
    let g := fun i => ∑ j, v i j * f i j
    let m := ∑ i, w i * g i
    let inner := fun i => (∑ j, v i j * L (f i j)) - L (g i)
    let between := (∑ i, w i * L (g i)) - L m
    let total := (∑ i, ∑ j, w i*v i j*L (f i j)) - L m
    let tilt := fun i j => w i*v i j*f i j/m
    total = between + ∑ i, w i * inner i ∧ 0 ≤ between ∧ (∀ i, 0 ≤ inner i) ∧
      (0 < m → (∑ i, ∑ j, tilt i j) = 1 ∧
        total = m * ∑ i, ∑ j, tilt i j * log (tilt i j / (w i*v i j))) := by
  intro L g m inner between total tilt
  have gn i : 0≤g i := sum_nonneg fun j _ => mul_nonneg (hv i j) (hf i j)
  constructor
  · dsimp only [total,between,inner]; simp_rw [mul_sub,mul_sum,sum_sub_distrib,mul_assoc]; ring
  refine ⟨sub_nonneg.mpr (jensen w g hw norm gn),fun i =>
    sub_nonneg.mpr (jensen (v i) (f i) (hv i) (rows i) (hf i)),?_⟩
  intro mp
  have weighted : (∑ i,∑ j,w i*v i j*f i j)=m := by simp only [m,g,mul_assoc,mul_sum]
  refine ⟨?_,?_⟩
  · dsimp only [tilt]; simp_rw [← sum_div]; rw [weighted,div_self mp.ne']
  · have term i j : m*(tilt i j*log (tilt i j/(w i*v i j))) =
          w i*v i j*L (f i j)-(w i*v i j*f i j)*log m := by
      by_cases h : w i*v i j=0
      · simp [tilt,h]
      by_cases z : f i j=0
      · simp [tilt,L,z]
      have ratio : tilt i j/(w i*v i j)=f i j/m := by
        dsimp only [tilt]; field_simp [h]; exact div_self h
      rw [ratio,log_div z mp.ne']; dsimp only [tilt,L]; field_simp
    rw [mul_sum]; simp_rw [mul_sum,term,sum_sub_distrib,← sum_mul,weighted]; rfl

end MathlibExt.Complexity
