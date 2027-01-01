/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

/-- **Inverting the two overlap moment formulas for proper arcs.**
On a circle of circumference one, take arc lengths $0<x\le y<1$. Given the mean
$p=xy$ with $1/4<p<1$, we have $p<x\le\sqrt p$. Take the second moment formula
$x^2y-x^3/3+(x+y-1)^3/3$ as given. Its values range from $p^2$ (excluded) to its
value at $x=y=\sqrt p$ (included). Each value in this interval determines both lengths
uniquely. The result inverts these formulas; it does not derive them from a random phase.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses a uniformly sampled point of the unit
interval. The inverse for two arcs at an independent uniform phase is proved here. -/
theorem random_arc_overlap_sizes (p : ℝ) (high : (1 : ℝ) / 4 < p) (capP : p < 1) :
    let S := fun x : ℝ => p*x-x^3/3+(x+p/x-1)^3/3
    let fit := fun v x : ℝ => x∈Ioc p (sqrt p) ∧ S x=v
    (∀ x∈Icc p (sqrt p),0<x+p/x-1) ∧ StrictMonoOn S (Icc p (sqrt p)) ∧
      ∀ v : ℝ,(∃! x,fit v x) ↔ v∈Ioc (p^2) (S (sqrt p)) := by
  intro S fit; have hp : p∈Ioo (0:ℝ) 1 := ⟨by linarith only [high],capP⟩
  have ps := sqrt_pos.mpr hp.1; have sq := sq_sqrt hp.1.le
  have small : p<sqrt p := by nlinarith only [sq,mul_pos hp.1 (sub_pos.mpr hp.2),ps]
  have cont : ContinuousOn S (Icc p (sqrt p)) := by
    intro x hx; have nz := (hp.1.trans_le hx.1).ne'; dsimp only [S]; fun_prop (disch := assumption)
  have always x (hx : x∈Icc p (sqrt p)) : 0<x+p/x-1 := by
    have px := hp.1.trans_le hx.1; have h : (1-x)*x<p := by nlinarith only [high,sq_nonneg (x-1/2)]
    have le := (lt_div_iff₀ px).mpr h; linarith only [le]
  have mon : StrictMonoOn S (Icc p (sqrt p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc p (sqrt p)) cont; intro x hx
    rw [interior_Icc] at hx; have px := hp.1.trans hx.1; have nz := px.ne'
    let h := x+p/x-1
    have cap : h<x := by have m := (div_lt_one px).mpr hx.1; dsimp only [h]; linarith only [m]
    have hn : 0≤h := (always x ⟨hx.1.le,hx.2.le⟩).le
    have gap : 0<p-x^2 := by nlinarith only [sq,mul_pos (sub_pos.mpr hx.2) (add_pos ps px)]
    have g := ((hasDerivAt_id x).add ((hasDerivAt_const x p).div (hasDerivAt_id x) nz)).sub_const 1
    have r := (((hasDerivAt_id x).const_mul p).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      (((hasDerivAt_pow 3 (x+p/x-1)).comp x g).div_const 3)
    have der : deriv S x=(p-x^2)*(1-(h/x)^2) := by
      rw [show deriv S x=_ from r.deriv]; dsimp only [h,id_eq]
      generalize x+p/x-1=floor; field_simp [nz]; ring
    have partialRatio : 0≤h/x := div_nonneg hn px.le
    have hlt : h/x<1 := (div_lt_one px).mpr cap
    rw [der]
    have aux : 0<(1-h/x)*(1+h/x) := mul_pos (sub_pos.mpr hlt) (by linarith only [partialRatio])
    exact mul_pos gap (by nlinarith only [aux])
  have low : S p=p^2 := by dsimp only [S]; rw [div_self hp.1.ne']; ring
  refine ⟨always,mon,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨hx,h⟩,_⟩; rw [←h,←low]; exact ⟨mon ⟨le_rfl,small.le⟩ ⟨hx.1.le,hx.2⟩ hx.1,
      mon.monotoneOn ⟨hx.1.le,hx.2⟩ ⟨small.le,le_rfl⟩ hx.2⟩
  · intro hv; have b : v∈Icc (S p) (S (sqrt p)) := ⟨low ▸ hv.1.le,hv.2⟩
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc small.le cont b
    have strict : p<x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [low] at eq; linarith [hv.1])
    exact ⟨x,⟨⟨strict,hx.2⟩,eq⟩,fun y h => mon.injOn ⟨h.1.1.le,h.1.2⟩ hx (h.2.trans eq.symm)⟩

end MathlibExt.Probability
