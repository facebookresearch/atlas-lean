/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

/-- **A positive log-curvature width below its peak fits two Gaussian separations.**
For unit-variance components at opposite means $\pm\cosh u$, $u>0$, let $b\ne0$
be the half log weight ratio. The mixture's log-curvature profile is
$-1+\cosh^2(u)/\cosh^2(x\cosh u+b)$. Its positive interval is centered at
$-b/\cosh u$. Half-width rises and then falls with $u$. At every positive width below
the largest there are exactly two fitting separations, one on each side of the turn.
Only the separated, unequal-weight regime is considered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The
ambiguity in inferring a separation from the width of a positive log-curvature region is proved
here. -/
theorem gaussian_convex_width_aliases (b : ℝ) (ne : b ≠ 0) :
    let f := fun u : ℝ => u/cosh u
    let C := fun u x : ℝ => -1+(cosh u)^2/(cosh (x*cosh u+b))^2
    (∀ u>0,let k := -b/cosh u
      k≠0 ∧ {x : ℝ | 0<C u x}=Ioo (k-f u) (k+f u)) ∧
      ∃ z>0,z*sinh z=cosh z ∧ StrictMonoOn f (Icc 0 z) ∧ StrictAntiOn f (Ici z) ∧
        ∀ w∈Ioo (0:ℝ) (f z),∃ l r : ℝ,0<l ∧ l<z ∧ z<r ∧
          ∀ t>0,f t=w ↔ t=l ∨ t=r := by
  intro f C
  constructor
  · intro u pu k; refine ⟨div_ne_zero (neg_ne_zero.mpr ne) (cosh_pos _).ne',Set.ext fun x => ?_⟩
    let y := x*cosh u+b
    have e : 0<C u x ↔ cosh y<cosh u := by
      change 0< -1+(cosh u)^2/(cosh y)^2 ↔ _
      rw [show 0< -1+(cosh u)^2/(cosh y)^2 ↔ 1<(cosh u)^2/(cosh y)^2 by
        constructor <;> intro h <;> linarith,
        one_lt_div (sq_pos_of_pos (cosh_pos _)),sq_lt_sq₀ (cosh_pos y).le (cosh_pos u).le]
    change 0<C u x ↔ _; rw [e,←cosh_abs y]
    have same : cosh |y|<cosh u ↔ |y|<u := cosh_strictMonoOn.lt_iff_lt (abs_nonneg _) pu.le
    rw [same,abs_lt]
    change (-u<x*cosh u+b ∧ x*cosh u+b<u) ↔ (-b/cosh u-u/cosh u<x ∧ x< -b/cosh u+u/cosh u)
    rw [←sub_div,←add_div,
      div_lt_iff₀ (cosh_pos _),lt_div_iff₀ (cosh_pos _)]
    constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith only [l,h]
  · let G := fun u : ℝ => u*sinh u-cosh u
    have dg u : HasDerivAt G (u*cosh u) u := by
      convert ((hasDerivAt_id u).mul (hasDerivAt_sinh u)).sub (hasDerivAt_cosh u) using 1
      · funext x; rfl
      · dsimp; ring
    have cg : Continuous G := continuous_iff_continuousAt.mpr fun u => (dg u).continuousAt
    have inc : StrictMonoOn G (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) cg.continuousOn; intro x hx
      rw [interior_Ici] at hx; rw [(dg x).deriv]; exact mul_pos hx (cosh_pos _)
    have g0 : G 0= -1 := by simp [G]
    have g2 : 0<G 2 := by
      dsimp only [G]; rw [cosh_eq,sinh_eq]
      have a := add_one_le_exp (2:ℝ); have b := exp_lt_one_iff.mpr (by norm_num : -(2:ℝ)<0)
      linarith only [a,b]
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤2) cg.continuousOn
      (show 0∈Icc (G 0) (G 2) by rw [g0]; exact ⟨by norm_num,g2.le⟩)
    have pz : 0<z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith only [eq,g0])
    have df u : HasDerivAt f (-G u/(cosh u)^2) u := by
      convert (hasDerivAt_id u).div (hasDerivAt_cosh u) (cosh_pos u).ne' using 1
      · funext x; rfl
      · dsimp [G]; ring
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have up : StrictMonoOn f (Icc 0 z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) cf.continuousOn; intro x h
      rw [interior_Icc] at h; rw [(df x).deriv]; apply div_pos _ (sq_pos_of_pos (cosh_pos _))
      exact neg_pos.mpr ((inc h.1.le pz.le h.2).trans_eq eq)
    have down : StrictAntiOn f (Ici z) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) cf.continuousOn; intro x h
      rw [interior_Ici] at h; rw [(df x).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (cosh_pos _))
      exact neg_neg_of_pos (eq ▸ inc pz.le (pz.trans h).le h)
    refine ⟨z,pz,sub_eq_zero.mp eq,up,down,fun w hw => ?_⟩
    have f0 : f 0=0 := by simp [f]
    obtain ⟨l,hl,el⟩ := intermediate_value_Icc pz.le cf.continuousOn
      (show w∈Icc (f 0) (f z) by rw [f0]; exact ⟨hw.1.le,hw.2.le⟩)
    have small := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2:ℝ)
    have small' : Tendsto (fun t : ℝ => 2*t*exp (-t)) atTop (𝓝 0) := by
      simpa [mul_assoc] using small
    obtain ⟨v,zv,hv⟩ := ((eventually_ge_atTop z).and (small'.eventually_lt_const hw.1)).exists
    have pv := pz.trans_le zv
    have fv : f v<w := by
      apply lt_of_le_of_lt _ hv; apply (div_le_iff₀ (cosh_pos _)).mpr; rw [cosh_eq,exp_neg]
      have pe := exp_pos v; field_simp; nlinarith only [pv,pe,mul_nonneg pv.le (sq_nonneg (exp v))]
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc' zv cf.continuousOn ⟨fv.le,hw.2.le⟩
    refine ⟨l,r,lt_of_le_of_ne hl.1 (by rintro rfl; linarith only [f0,el,hw.1]),
      lt_of_le_of_ne hl.2 (by rintro rfl; exact hw.2.ne el.symm),
      lt_of_le_of_ne hr.1 (by rintro rfl; exact hw.2.ne er.symm),fun t pt => ?_⟩
    constructor
    · intro e; rcases le_total t z with L|H
      · exact Or.inl (up.injOn ⟨pt.le,L⟩ hl (e.trans el.symm))
      · exact Or.inr (down.injOn H hr.1 (e.trans er.symm))
    · rintro (rfl|rfl) <;> assumption

end MathlibExt.Probability
