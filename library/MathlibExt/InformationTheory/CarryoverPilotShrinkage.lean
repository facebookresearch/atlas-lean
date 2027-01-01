/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A washout pilot changes the minimax weight of a crossover contrast.**
The first-period arm contrast has mean equal to the direct effect. The reversed
second-period contrast has mean equal to that effect minus an unknown carryover $d$
with $|d|\le h$ and $h>0$. Their noise variances are $a,b$
with covariance $c<\min(a,b)$. An independent pilot has mean $d$ and variance $z>0$.
For every weight on the second period, using the best pilot fraction replaces its squared
bias allowance $h^2$ by $zh^2/(z+h^2)$. The joint minimax weights are unique; the exact
reduction in worst-case risk gives the break-even price for paying for the pilot.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear prediction with additive noise).
Proved here: joint carryover correction, crossover weighting and the pilot's break-even price.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem carryover_pilot_shrinkage (a b c z h : ℝ) (ca : c < a) (cb : c < b)
    (zp : 0 < z) (hp : 0 < h) :
    let V := fun w : ℝ => a*(1-w)^2+b*w^2+2*c*w*(1-w)
    let loss := fun w v d : ℝ => V w+z*v^2+((v-w)*d)^2
    let Q := fun w v => loss w v h
    let G := h^2/(z+h^2); let L := z*G; let D := a+b-2*c+L
    let D₀ := a+b-2*c+h^2; let W := (a-c)/D; let W₀ := (a-c)/D₀
    W∈Set.Ioo (0:ℝ) 1 ∧ G∈Set.Ioo (0:ℝ) 1 ∧
      (∀ w v d : ℝ, |d|≤h → loss w v d≤Q w v) ∧
      (∀ w v : ℝ,Q w v=Q W (G*W)+D*(w-W)^2+(z+h^2)*(v-G*w)^2) ∧
      (∀ w v : ℝ,Q w v=Q W (G*W) ↔ w=W ∧ v=G*W) ∧
      (∀ w : ℝ,Q W₀ 0≤Q w 0) ∧ Q W₀ 0-Q W (G*W)=
        (a-c)^2*h^4/((z+h^2)*D*D₀) ∧ 0<Q W₀ 0-Q W (G*W) := by
  intro V loss Q G L D D₀ W W₀
  have hh := sq_pos_of_pos hp; have den := add_pos zp hh
  have gp : 0<G := div_pos hh den; have lp : 0<L := mul_pos zp gp
  have dp : 0<D := by dsimp only [D]; linarith only [ca,cb,lp]
  have d₀ : 0<D₀ := by dsimp only [D₀]; linarith only [ca,cb,hh]
  have wp : 0<W := div_pos (sub_pos.mpr ca) dp
  have ws : W<1 := (div_lt_one dp).mpr (by dsimp only [D]; linarith only [cb,lp])
  have split w v : Q w v=(a-2*(a-c)*w+D*w^2)+(z+h^2)*(v-G*w)^2 := by
    dsimp only [Q,loss,V,D,L,G]; field_simp; ring
  have opt : Q W (G*W)=a-(a-c)^2/D := by rw [split,sub_self]; dsimp only [W]; field_simp; ring
  have gap w v : Q w v=Q W (G*W)+D*(w-W)^2+(z+h^2)*(v-G*w)^2 := by
    rw [opt,split]; dsimp only [W]; field_simp; ring
  have old w : Q w 0=a-(a-c)^2/D₀+D₀*(w-W₀)^2 := by
    dsimp only [Q,loss,V,W₀]; field_simp; dsimp only [D₀]; ring
  have saved : Q W₀ 0-Q W (G*W)=(a-c)^2*h^4/((z+h^2)*D*D₀) := by
    rw [old,opt,sub_self]; field_simp; dsimp only [D,D₀,L,G]; field_simp; ring
  refine ⟨⟨wp,ws⟩,⟨gp,(div_lt_one den).mpr (by linarith)⟩,?_,gap,?_,?_,saved,?_⟩
  · intro w v d bd; dsimp only [Q,loss]; apply add_le_add_right
    rw [mul_pow,mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [←sq_abs d]; exact (sq_le_sq₀ (abs_nonneg _) hp.le).mpr bd
  · intro w v; constructor
    · intro e; have z₀ := gap w v; rw [e] at z₀
      have n₁ := mul_nonneg dp.le (sq_nonneg (w-W))
      have n₂ := mul_nonneg den.le (sq_nonneg (v-G*w))
      have w₁ := (mul_eq_zero.mp (by linarith only [z₀,n₁,n₂] : D*(w-W)^2=0)).resolve_left dp.ne'
      have p₂ : (z+h^2)*(v-G*w)^2=0 := by linarith only [z₀,n₁,n₂]
      have w₂ := (mul_eq_zero.mp p₂).resolve_left den.ne'
      have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp w₁)
      exact ⟨eq,eq ▸ sub_eq_zero.mp (sq_eq_zero_iff.mp w₂)⟩
    · rintro ⟨rfl,rfl⟩; rfl
  · intro w; rw [old,old,sub_self]; nlinarith only [mul_nonneg d₀.le (sq_nonneg (w-W₀))]
  · rw [saved]; exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr ca)) (pow_pos hp 4))
      (mul_pos (mul_pos den dp) d₀)

end InformationTheory
