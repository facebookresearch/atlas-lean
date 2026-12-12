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

namespace InformationTheory
open Finset Set Real

/-- **Sharp common-factor loading bounds from cross-panel covariances.**
Two nonempty finite panels have measured cross-covariances $u_i v_j$ with $u_i,v_j>0$ and
individual standard deviations $s_i,t_j>0$. A fit has positive loadings $a_i,b_j$ on one
unit-variance factor, with $a_i b_j=u_i v_j$. Residuals have nonnegative variances and are
uncorrelated with the factor and across panels. Every fit rescales the panels by $x$ and $1/x$, with
$L=\max_j(v_j/t_j)\le x\le H=\min_i(s_i/u_i)$. Assume $L\le H$. Put $A=\sum_i u_i$ and
$B=\sum_j v_j$. For the sum of all readings the attainable common loading is a full interval.
Its lower end is $Ax+B/x$ at $\sqrt{B/A}$ clipped to $[L,H]$; its upper end is the larger
endpoint value. Squaring these positive endpoints gives the range of common signal variances.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, poses covariance estimation in a Gaussian model.
Proved here: the sharp composite loading range for a positive one-factor cross-panel fit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bipartite_loading_composite_range {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u s : ι → ℝ) (v t : κ → ℝ) (i₀ : ι) (j₀ : κ) (up : ∀ i, 0 < u i) (vp : ∀ j, 0 < v j)
    (tp : ∀ j, 0 < t j)
    (low : ∀ j, v j / t j ≤ v j₀ / t j₀) (high : ∀ i, s i₀ / u i₀ ≤ s i / u i)
    (compat : v j₀ / t j₀ ≤ s i₀ / u i₀) :
    let L := v j₀/t j₀; let H := s i₀/u i₀; let A := ∑ i,u i; let B := ∑ j,v j
    let F := fun x : ℝ => A*x+B/x; let m := min H (max L (sqrt (B/A)))
    let fit := fun (a : ι → ℝ) (b : κ → ℝ) => (∀ i j,a i*b j=u i*v j) ∧
      (∀ i,0<a i ∧ a i≤s i) ∧ (∀ j,0<b j ∧ b j≤t j)
    (∀ a b,fit a b ↔ ∃ x∈Icc L H,(∀ i,a i=x*u i) ∧ ∀ j,b j=v j/x) ∧
      ∀ y : ℝ,(∃ a b,fit a b ∧ (∑ i,a i)+(∑ j,b j)=y) ↔ y∈Icc (F m) (max (F L) (F H)) := by
  classical
  intro L H A B F m fit
  have lp : 0<L := div_pos (vp _) (tp _); have hp := lp.trans_le compat
  have ap : 0<A := sum_pos (fun i _ => up i) ⟨i₀,mem_univ _⟩
  have bp : 0<B := sum_pos (fun j _ => vp j) ⟨j₀,mem_univ _⟩
  have law a b : fit a b ↔ ∃ x∈Icc L H,(∀ i,a i=x*u i) ∧ ∀ j,b j=v j/x := by
    constructor
    · rintro ⟨cross,ac,bc⟩; let x := a i₀/u i₀; have xp : 0<x := div_pos (ac _).1 (up _)
      have bb j : b j=v j/x := by
        apply (eq_div_iff xp.ne').mpr; dsimp only [x]; field_simp [(up i₀).ne']
        linarith only [cross i₀ j]
      have aa i : a i=x*u i := by
        have z := cross i j₀; rw [bb] at z; field_simp [xp.ne'] at z
        exact mul_right_cancel₀ (vp j₀).ne' (by linarith only [z])
      refine ⟨x,⟨?_,?_⟩,aa,bb⟩
      · apply (div_le_iff₀ (tp _)).mpr; have z := (bc j₀).2; rw [bb,div_le_iff₀ xp] at z
        linarith only [z]
      · apply (le_div_iff₀ (up _)).mpr; rw [←aa]; exact (ac _).2
    · rintro ⟨x,hx,aa,bb⟩; have xp := lp.trans_le hx.1
      refine ⟨fun i j => by rw [aa,bb]; field_simp,fun i => ?_,fun j => ?_⟩
      · rw [aa]; exact ⟨mul_pos xp (up i),(le_div_iff₀ (up i)).mp (hx.2.trans (high i))⟩
      · rw [bb]
        exact ⟨div_pos (vp j) xp,(div_le_iff₀ xp).mpr
          (by linarith only [(div_le_iff₀ (tp j)).mp ((low j).trans hx.1)])⟩
  let z := sqrt (B/A); have zp : 0<z := sqrt_pos.mpr (div_pos bp ap)
  have za : z^2*A=B := (eq_div_iff ap.ne').mp (sq_sqrt (div_pos bp ap).le)
  have diff x y (xp : 0<x) (yp : 0<y) : F y-F x=(y-x)*(A*x*y-B)/(x*y) := by
    dsimp only [F]; field_simp; ring
  have down x y (xp : 0<x) (xy : x≤y) (yz : y≤z) : F y≤F x := by
    apply sub_nonpos.mp; rw [diff _ _ xp (xp.trans_le xy)]
    apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg xp.le (xp.trans_le xy).le)
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xy); rw [←za]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul (xy.trans yz) yz (xp.trans_le xy).le zp.le) ap.le]
  have up' x y (zx : z≤x) (xy : x≤y) : F x≤F y := by
    have xp := zp.trans_le zx; apply sub_nonneg.mp; rw [diff _ _ xp (xp.trans_le xy)]
    apply div_nonneg (mul_nonneg (sub_nonneg.mpr xy) _) (mul_nonneg xp.le (xp.trans_le xy).le)
    nlinarith only [za,mul_le_mul_of_nonneg_right (mul_le_mul zx (zx.trans xy) zp.le xp.le) ap.le]
  have mi : m∈Icc L H := ⟨le_min compat (le_max_left _ _),min_le_left _ _⟩
  have ran x (hx : x∈Icc L H) : F x∈Icc (F m) (max (F L) (F H)) := by
    constructor
    · by_cases zl : z≤L
      · rw [show m=L by dsimp only [m]; rw [max_eq_left zl,min_eq_right compat]]
        exact up' _ _ zl hx.1
      · have mz : m=min H z := by dsimp only [m]; rw [max_eq_right (le_of_not_ge zl)]
        rw [mz]; by_cases zh : H≤z
        · rw [min_eq_left zh]; exact down _ _ (lp.trans_le hx.1) hx.2 zh
        · rw [min_eq_right (le_of_not_ge zh)]; rcases le_total x z with a|a
          · exact down _ _ (lp.trans_le hx.1) a le_rfl
          · exact up' _ _ le_rfl a
    · rcases le_total x z with a|a
      · exact (down _ _ lp hx.1 a).trans (le_max_left _ _)
      · exact (up' _ _ a hx.2).trans (le_max_right _ _)
  have image y (hy : y∈Icc (F m) (max (F L) (F H))) : ∃ x∈Icc L H,F x=y := by
    have cont x (lx : L≤x) : ContinuousAt F x := by
      dsimp only [F]; fun_prop (disch := exact (lp.trans_le lx).ne')
    rcases le_total (F L) (F H) with h|h
    · obtain ⟨x,hx,e⟩ := intermediate_value_Icc mi.2
        (fun x hx => (cont x (mi.1.trans hx.1)).continuousWithinAt)
        (show y∈Icc (F m) (F H) by simpa [max_eq_right h] using hy)
      exact ⟨x,⟨mi.1.trans hx.1,hx.2⟩,e⟩
    · obtain ⟨x,hx,e⟩ := intermediate_value_Icc' mi.1
        (fun x hx => (cont x hx.1).continuousWithinAt)
        (show y∈Icc (F m) (F L) by simpa [max_eq_left h] using hy)
      exact ⟨x,⟨hx.1,hx.2.trans mi.2⟩,e⟩
  refine ⟨law,?_⟩; intro y; constructor
  · rintro ⟨a,b,ok,rfl⟩; obtain ⟨x,hx,aa,bb⟩ := (law _ _).mp ok
    simp_rw [aa,bb]; rw [←mul_sum,←sum_div,mul_comm x]; exact ran x hx
  · intro hy; obtain ⟨x,hx,rfl⟩ := image y hy
    exact ⟨_,_,(law _ _).mpr ⟨x,hx,fun _ => rfl,fun _ => rfl⟩,by
      rw [←mul_sum,←sum_div]; dsimp only [F,A,B]; ring⟩

end InformationTheory
