/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Two opposite pooling rules disentangle prevalence from a common readout flip.**
Each pair consists of two iid Bernoulli($p$) items. One device reports whether either
item is positive, another whether both are. In either mode the flip probability conditional
on the ideal bit is $e$ for both bit values, $0≤e<1/2$. Let $u,v$ be the population
positive-report probabilities. Write
$D=u-v$ and $S=u+v-1$. The retained contrast of the device is
$D+\sqrt{D^2+S^2}$; dividing $S$ by it recovers the signed prevalence. Apart from the
uninformative center, the report pairs are feasible exactly when $D\ge0$ and
$S^2+2D\le1$. No unpooled calibration measurement is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (inference for a Bernoulli probability).
Proved here: the two-assay inverse, feasible region and unique recovery at the boundaries.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_extreme_bit_calibration (u v : ℝ) :
    let D := u-v; let S := u+v-1; let A := D+sqrt (D^2+S^2)
    let fit := fun (p e : ℝ) => p∈Icc 0 1 ∧ e∈Ico 0 (1/2) ∧
      u=e+(1-2*e)*(2*p-p^2) ∧ v=e+(1-2*e)*p^2
    ((∃ p e,fit p e) ↔ 0≤D ∧ S^2+2*D≤1 ∧ (D≠0 ∨ S≠0)) ∧
      (∀ p e,fit p e → p=(1+S/A)/2 ∧ e=(1-A)/2) := by
  intro D S A fit
  have root := sq_sqrt (add_nonneg (sq_nonneg D) (sq_nonneg S)); have sn := sqrt_nonneg (D^2+S^2)
  have quad : A^2-2*D*A=S^2 := by dsimp only [A]; nlinarith only [root]
  have fromfit p e (h : fit p e) : A=1-2*e ∧ S=A*(2*p-1) ∧ 0≤D := by
    obtain ⟨hp,he,hu,hv⟩ := h; let a := 1-2*e
    have ap : 0<a := by dsimp only [a]; linarith only [he.2]
    have ds : D=2*a*(p*(1-p)) := by dsimp only [D,a]; rw [hu,hv]; ring
    have ss : S=a*(2*p-1) := by dsimp only [S,a]; rw [hu,hv]; ring
    have q : a^2-2*D*a=S^2 := by rw [ds,ss]; ring
    have pos : 0≤a-D := by rw [ds]; nlinarith only [ap,mul_nonneg ap.le (sq_nonneg (2*p-1))]
    have ab : a-D=sqrt (D^2+S^2) := (sq_eq_sq₀ pos sn).mp (by nlinarith only [q,root])
    have aa : A=a := by dsimp only [A]; linarith only [ab]
    exact ⟨aa,aa ▸ ss,ds ▸ mul_nonneg (by positivity) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨p,e,h⟩; obtain ⟨ae,_,dn⟩ := fromfit p e h
    have ap : 0<A := by rw [ae]; linarith only [h.2.1.2]
    have au : A≤1 := by rw [ae]; linarith only [h.2.1.1]
    have da : 0≤A-D := by dsimp only [A]; linarith only [sn]
    have rem := mul_nonneg (sub_nonneg.mpr au) (show 0≤1+A-2*D by linarith only [da,au])
    refine ⟨dn,by nlinarith only [quad,rem],?_⟩
    by_contra! z; dsimp only [A] at ap; rw [z.1,z.2] at ap; norm_num at ap
  · rintro ⟨dn,region,away⟩
    have ap : 0<A := by
      rcases away with nz|nz
      · dsimp only [A]; linarith only [lt_of_le_of_ne dn (Ne.symm nz),sn]
      · exact add_pos_of_nonneg_of_pos dn (sqrt_pos.mpr (by
          nlinarith only [sq_pos_of_ne_zero nz,sq_nonneg D]))
    have du : D≤1 := by linarith only [region,sq_nonneg S]
    have bound : sqrt (D^2+S^2)≤1-D := (sq_le_sq₀ sn (sub_nonneg.mpr du)).mp (by
      nlinarith only [root,region])
    have au : A≤1 := by dsimp only [A]; linarith only [bound]
    have sd : S^2≤A^2 := by nlinarith only [quad,mul_nonneg dn ap.le]
    have absS : |S|≤A := (sq_le_sq₀ (abs_nonneg _) ap.le).mp (by simpa using sd)
    have l : -1≤S/A := (le_div_iff₀ ap).mpr (by linarith only [(abs_le.mp absS).1])
    have r : S/A≤1 := (div_le_iff₀ ap).mpr (by linarith only [(abs_le.mp absS).2])
    have ax : A*(S/A)=S := by field_simp
    have ax2 : A*(S/A)^2=A-2*D := by
      apply mul_left_cancel₀ ap.ne'; calc A*(A*(S/A)^2)=(A*(S/A))^2 := by ring
        _=A*(A-2*D) := by rw [ax]; linarith only [quad]
    refine ⟨(1+S/A)/2,(1-A)/2,⟨by linarith only [l],by linarith only [r]⟩,
      ⟨by linarith only [au],by linarith only [ap]⟩,?_,?_⟩
    · have z : 2*u=1+S+D := by dsimp only [S,D]; ring
      linear_combination z/2 - ax/2 + ax2/4
    · have z : 2*v=1+S-D := by dsimp only [S,D]; ring
      linear_combination z/2 - ax/2 - ax2/4
  · intro p e h; obtain ⟨ae,ss,_⟩ := fromfit p e h
    have ap : 0<A := by rw [ae]; linarith only [h.2.1.2]
    constructor
    · rw [ss]; field_simp; ring
    · linarith only [ae]

end InformationTheory
