/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open MeasureTheory Set Finset Real
open scoped BigOperators

/-- **Integrating threshold influences recovers the absolute variation along cube edges.**
Threshold a real score at every real level, assigning $+1$ above the level and $-1$ otherwise.
For each coordinate, the Lebesgue integral of the resulting influence is the uniform mean
absolute change along that coordinate. The integral of total influence equals the sum of
these directional variations, with no normalization of the score's range.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.10, p. 61, asks for directional pivotal probabilities of a
sign table. Integrating the influences of all sign thresholds of an arbitrary real table,
coordinatewise and in total, to recover its absolute edge variation is proved here. -/
theorem threshold_influence_coarea {n : ℕ} (f : BoolCube n → ℝ) :
    let g := fun (t : ℝ) (x : BoolCube n) => if t<f x then (1:ℝ) else -1
    let V := fun i => 𝔼 x, |f x-f (flipCoord x i)|
    (∀ i, Integrable (fun t => boolInfluence (g t) i) ∧ (∫ t, boolInfluence (g t) i)=V i) ∧
      (∫ t,boolTotalInfluence (g t))=∑ i,V i := by
  classical
  intro g V
  have sign t x : g t x=1 ∨ g t x= -1 := by dsimp [g]; split_ifs <;> simp
  let J := fun (i : Fin n) (x : BoolCube n) =>
    Ico (min (f x) (f (flipCoord x i))) (max (f x) (f (flipCoord x i)))
  let F := fun (i : Fin n) (x : BoolCube n) => (J i x).indicator (fun _ => (1:ℝ))
  have int i x : Integrable (F i x) := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by dsimp [J]; rw [volume_Ico]; finiteness))
  have e i x t : (if g t (flipCoord x i)≠g t x then (1:ℝ) else 0)=F i x t := by
    dsimp [F,J,g,Set.indicator]; simp only [Set.mem_Ico,min_def,max_def]; split_ifs <;> grind
  have form i t : boolInfluence (g t) i=(∑ x,F i x t)/(2:ℝ)^n := by
    rw [boolInfluence_eq_expect_ite_ne (sign t),expect_eq_sum_div_two_pow]; simp_rw [e]
  have value i x : (∫ t,F i x t)=|f x-f (flipCoord x i)| := by
    change (∫ t,(Set.Ico (min (f x) (f (flipCoord x i))) (max (f x) (f (flipCoord x i)))).indicator
      (1 : ℝ → ℝ) t)=_
    rw [integral_indicator_one measurableSet_Ico,volume_real_Ico_of_le (min_le_max ..)]
    simp only [min_def,max_def,abs]; split_ifs <;> linarith
  have each i : Integrable (fun t => boolInfluence (g t) i) ∧ (∫ t,boolInfluence (g t) i)=V i := by
    simp_rw [form]; refine ⟨(integrable_finsetSum _ (fun x _ => int i x)).div_const _,?_⟩
    rw [integral_div,integral_finsetSum _ (fun x _ => int i x)]; simp_rw [value]
    exact (expect_eq_sum_div_two_pow _).symm
  refine ⟨each,?_⟩; dsimp only [boolTotalInfluence]
  rw [integral_finsetSum _ (fun i _ => (each i).1)]
  exact sum_congr rfl (fun i _ => (each i).2)

end BooleanCube
