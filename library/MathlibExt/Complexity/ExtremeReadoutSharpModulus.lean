/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Filter Topology Real

/-- **Two extreme reports recover a cutoff with a sharp square-root error scale.**
For each source take batches of two and of three iid samples. Independently of their values,
report the maximum of a batch with unknown probability $p$, the same at both sizes, otherwise the
minimum. At a cutoff of probability $x$, record the below-cutoff chances for the two sizes. Two
sources may use different reporting probabilities. If their reports differ, then for source gap
$d$ the larger report error is at least $d^2(3-2d)/5$. The leading coefficient $3/5$ is sharp near
zero even with a deterministic reporter for each source.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the product law for the binary cutoff
indicators. The error modulus for coarsened extreme reports is proved here. -/
theorem extreme_readout_sharp_modulus :
    let F := fun (n : ℕ) (p x : ℝ) => p*x^n+(1-p)*(1-(1-x)^n)
    let E := fun p q x y => max |F 2 p x-F 2 q y| |F 3 p x-F 3 q y|
    (∀ p q x y : ℝ,0<E p q x y → x∈Icc (0:ℝ) 1 → y∈Icc (0:ℝ) 1 →
      |x-y|^2*(3-2*|x-y|)≤5*E p q x y) ∧
      Tendsto (fun x : ℝ => E 1 0 x (x^2/5)/(x-x^2/5)^2) (𝓝[>] 0) (𝓝 (3/5)) := by
  intro F E; let H := fun x : ℝ => 3*x^2-2*x^3
  have id p x : 3*F 2 p x-2*F 3 p x=H x := by dsimp [F,H]; ring
  have bound p q x y (px : 0≤x) (py : y≤1) (xy : x≤y) :
      (y-x)^2*(3-2*(y-x))≤5*E p q x y := by
    have e : H y-H x-(y-x)^2*(3-2*(y-x))=6*x*(1-y)*(y-x) := by dsimp [H]; ring
    have pos := mul_nonneg (mul_nonneg px (sub_nonneg.mpr py)) (sub_nonneg.mpr xy)
    have a := abs_le.mp (show |F 2 p x-F 2 q y|≤E p q x y from le_max_left ..)
    have b := abs_le.mp (show |F 3 p x-F 3 q y|≤E p q x y from le_max_right ..)
    linarith only [pos,e,id p x,id q y,a.1,b.2]
  constructor
  · intro p q x y _ hx hy; rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; convert bound p q x y hx.1 hy.2 h using 1; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have eq : E q p y x=E p q x y := by
        dsimp only [E]; rw [abs_sub_comm (F 2 q y),abs_sub_comm (F 3 q y)]
      simpa only [eq] using bound q p y x hy.1 hx.2 h
  · let G := fun x : ℝ => max |3/5+x^2/25| |x-3/5+3*x^2/25-x^4/125|/(1-x/5)^2
    have ct : ContinuousAt G 0 := by dsimp only [G]; fun_prop (disch := norm_num)
    have val : G 0=3/5 := by norm_num [G]
    apply (show Tendsto G (𝓝[>] 0) (𝓝 (3/5:ℝ)) from val ▸ ct.continuousWithinAt).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx; change 0<x at hx
    have a : F 2 1 x-F 2 0 (x^2/5)=x^2*(3/5+x^2/25) := by dsimp only [F]; ring
    have b : F 3 1 x-F 3 0 (x^2/5)=x^2*(x-3/5+3*x^2/25-x^4/125) := by dsimp only [F]; ring
    dsimp only [G,E]
    rw [a,b,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),
      ←mul_max_of_nonneg _ _ (sq_nonneg x),
      show x-x^2/5=x*(1-x/5) by ring,mul_pow]; field_simp [hx.ne']

end MathlibExt.Probability
