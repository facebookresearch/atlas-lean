/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **Four-draw singleton frequencies need not determine agreement on a fresh pair.**
There are two strictly positive probability laws on the same four names. For each name,
its chance of occurring exactly once in four independent draws is the same under both
laws. Nevertheless, the chance that two fresh independent draws agree is strictly larger
under the second law. Each singleton reading below omits its common factor of four.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent finite draws.
The four-name counterexample is proved here. -/
theorem singleton_panel_collision_reversal :
    ∃ p q : Fin 4 → ℝ, (∀ i, 0 < p i ∧ 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      (∀ i, p i * (1 - p i) ^ 3 = q i * (1 - q i) ^ 3) ∧ (∑ i, p i ^ 2) < ∑ i, q i ^ 2 := by
  let den := fun z : ℝ => (z+1)*(z^2+1)
  let H := fun z : ℝ => z^3/den z; let L := fun z : ℝ => 1/den z
  let G := fun z : ℝ => H z-L z
  have pos z (hz : 0<z) : 0<den z := by dsimp [den]; positivity
  have same z (hz : 0<z) : H z*(1-H z)^3=L z*(1-L z)^3 := by
    dsimp only [H,L]; field_simp [(pos z hz).ne']; dsimp only [den]; ring
  let x : ℝ := 1331/4641; let y : ℝ := 1000/4641
  have cont : ContinuousOn G (Icc (6/5:ℝ) (13/10)) := by
    dsimp [G,H,L,den]; fun_prop (disch := intro z hz; exact (pos z (by linarith [hz.1])).ne')
  obtain ⟨z,hz,gap⟩ := intermediate_value_Icc (by norm_num : (6/5:ℝ)≤13/10) cont
    (show 2*(x-y)∈Icc (G (6/5)) (G (13/10)) by norm_num [G,H,L,den,x,y])
  have zp : 0<z := by linarith [hz.1]
  change H z-L z=2*(x-y) at gap
  have bound : L z≤1/4 := by
    dsimp [L]; rw [div_le_div_iff₀ (pos z zp) (by norm_num : (0:ℝ)<4)]
    dsimp [den]; have a : 1≤z^2 := by nlinarith [hz.1,sq_nonneg (z-1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (show 0≤z+1 by linarith),a,hz.1]
  have smooth : H z+L z=1-z/(z^2+1) := by
    dsimp only [H,L]; field_simp [(pos z zp).ne',show z^2+1≠0 by positivity]; dsimp [den]; ring
  have sep : x+y<H z+L z := by
    rw [smooth]; apply lt_sub_iff_add_lt.mpr
    apply (lt_sub_iff_add_lt').mp ?_
    rw [div_lt_iff₀ (by positivity : 0<z^2+1)]; dsimp [x,y]
    nlinarith only [mul_pos (show 0<z-11/10 by linarith [hz.1])
      (show 0<(11/10:ℝ)*z-1 by linarith [hz.1])]
  let c := 1-2*x-L z
  have cp : 0<c := by dsimp [c,x]; linarith only [bound]
  have lp : 0<L z := one_div_pos.mpr (pos z zp)
  have hp : 0<H z := div_pos (pow_pos zp _) (pos z zp)
  refine ⟨![x,x,L z,c],![y,y,H z,c],?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [x,y,cp,lp,hp]
  · simp [Fin.sum_univ_four,c]; ring
  · simp [Fin.sum_univ_four,c]; linarith only [gap]
  · intro i; fin_cases i <;> norm_num [x,y,(same z zp).symm]
  · simp [Fin.sum_univ_four]; have d : 0<x-y := by norm_num [x,y]
    nlinarith only [mul_pos d (sub_pos.mpr sep),
      show (H z-L z)*(H z+L z)=2*(x-y)*(H z+L z) by rw [gap]]

end MathlibExt.Probability
