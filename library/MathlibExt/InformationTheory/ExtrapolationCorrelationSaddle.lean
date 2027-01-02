/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **The worst serial correlation for affine extrapolation leaves the boundary at a sharp range.**
Observe a line at times $-1,0,1$ with centered, unit-variance noise and lag-$k$ covariance $j^k$.
The correlation $j$ is unknown in $[-r,r]$ with $0<r<1$. To predict at $t>1$, every unbiased
linear rule has weights $((s-t)/2,1-s,(s+t)/2)$; $V(s,j)$ is its variance. There is a saddle with
a single least favorable correlation $h>0$ and unique robust sum $s=2/(3-h)$ of the two outer
weights. The worst correlation equals the cap precisely when $t^2r(3-r)^2\le4$. Beyond this
distance it is strictly interior and both endpoint correlations underestimate the worst variance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses a linear regression problem.
Proved here: the extrapolation-dependent least favorable correlation and the robust weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem extrapolation_correlation_saddle (r t : ℝ) (ri : r ∈ Ioo (0 : ℝ) 1)
    (far : 1 < t) :
    let V := fun s j : ℝ => (1-s)^2+(1+j^2)*s^2/2+(1-j^2)*t^2/2+2*j*s*(1-s)
    ∃ h∈Ioc (0:ℝ) r,(h=r ↔ t^2*r*(3-r)^2≤4) ∧ (h<r → t^2*h*(3-h)^2=4) ∧
      let z := 2/(3-h)
      (∀ j∈Icc (-r) r,j≠h → V z j<V z h) ∧
        ∀ s : ℝ,(∀ j∈Icc (-r) r,V s j≤V z h) ↔ s=z := by
  intro V; let P := fun x : ℝ => t^2*x*(3-x)^2
  have shape : ∃ h∈Ioc (0:ℝ) r,(h=r ↔ P r≤4) ∧ (h<r → P h=4) ∧ P h≤4 := by
    by_cases endpt : P r≤4
    · exact ⟨r,⟨ri.1,le_rfl⟩,iff_of_true rfl endpt,fun l => (lt_irrefl _ l).elim,endpt⟩
    · have hi := lt_of_not_ge endpt; have lo : P 0<4 := by dsimp only [P]; norm_num
      have cont : Continuous P := by dsimp only [P]; fun_prop
      obtain ⟨h,⟨a,b⟩,root⟩ := intermediate_value_Icc ri.1.le cont.continuousOn ⟨lo.le,hi.le⟩
      have hp := lt_of_le_of_ne a (by rintro rfl; exact lo.ne root)
      have hr := lt_of_le_of_ne b (by rintro rfl; exact hi.ne' root)
      exact ⟨h,⟨hp,b⟩,iff_of_false hr.ne endpt,fun _ => root,root.le⟩
  obtain ⟨h,hi,cap,inside,lim⟩ := shape; refine ⟨h,hi,cap,inside,?_⟩; intro z
  have hu := hi.2.trans_lt ri.2; have dn : 0<3-h := by linarith only [hu]
  have zp : 0<z := div_pos (by norm_num) dn
  have zu : z<1 := (div_lt_one dn).mpr (by linarith only [hu])
  have curve := sub_pos.mpr ((sq_lt_sq₀ zp.le (zero_lt_one.trans far).le).mpr (zu.trans far))
  let m := 2*z*(1-z)+h*(z^2-t^2)
  have deriv : m*(3-h)^2=4-P h := by dsimp only [m,z,P]; field_simp [dn.ne']; ring
  have sqp := sq_pos_of_pos dn
  have nonneg : 0≤m := nonneg_of_mul_nonneg_left (by linarith only [deriv,lim]) sqp
  have peak j (ji : j∈Icc (-r) r) (ne : j≠h) : V z j<V z h := by
    have first : m*(j-h)≤0 := by
      rcases eq_or_lt_of_le hi.2 with eq|lt
      · exact mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr (eq ▸ ji.2))
      · have f := inside lt; change P h=4 at f; rw [f,sub_self] at deriv
        rw [(mul_eq_zero.mp deriv).resolve_right sqp.ne',zero_mul]
    have strict := mul_pos curve (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    dsimp only [V,m] at first ⊢; nlinarith only [first,strict]
  have gap s : V s h-V z h=(1-h)*(3-h)/2*(s-z)^2 := by
    dsimp only [V,z]; field_simp [dn.ne']; ring
  refine ⟨peak,?_⟩; intro s; constructor
  · intro all; by_contra! ne; have low : -r≤h := by linarith only [hi.1,ri.1]
    have p := mul_pos (div_pos (mul_pos (sub_pos.mpr hu) dn) (by norm_num : 0<(2:ℝ)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith only [p,gap s,all h ⟨low,hi.2⟩]
  · rintro rfl j ji; rcases eq_or_ne j h with rfl|ne
    · exact le_rfl
    · exact (peak j ji ne).le

end InformationTheory
