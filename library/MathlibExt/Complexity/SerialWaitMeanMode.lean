/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

/-- **The mean and density mode of the sum of two independent exponential waiting
times determine their two unequal means, sorted by size.**
Let $M$ be the sum of the two means and let their ratio, larger over smaller, be
$e^u>1$. The modal time divided by $M$ is $u/(2\sinh u)$. This runs strictly down
from one half to zero. Thus every positive modal time below $M/2$ fits exactly one
ordered pair of scales. The density comparison uses dimensionless time equal to
elapsed time times the difference of the two rates; the positive density prefactor
is irrelevant to its maximizer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.24, p. 30, introduces convolution on the cube. The
mean-mode feasibility test for a continuous two-stage exponential convolution is proved here. -/
theorem serial_wait_mean_mode (M : ℝ) (pM : 0 < M) :
    let m := fun u : ℝ => M*u/(2*sinh u)
    let gap := fun u : ℝ => (exp u-exp (-u))/M
    let F := fun (u s : ℝ) => exp (-s/(exp u-1))*(1-exp (-s))
    (∀ u>0,∀ t≥0,F u (gap u*t)≤F u (gap u*m u) ∧
      (F u (gap u*t)=F u (gap u*m u) ↔ t=m u)) ∧
      ∀ T : ℝ,(∃! u,0<u ∧ m u=T) ↔ T∈Ioo (0:ℝ) (M/2) := by
  intro m gap F
  have sin u (p : 0<u) : 0<sinh u := sinh_pos_iff.mpr p
  have g u (p : 0<u) : 0<gap u := div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith only [p]))) pM
  have time u (p : 0<u) : gap u*m u=u := by
    dsimp only [m,gap]; rw [sinh_eq]; field_simp [pM.ne',
      (sub_pos.mpr (exp_lt_exp.mpr (by linarith : -u<u))).ne']
  constructor
  · intro u pu t _; let k := 1/(exp u-1); have ue : 1<exp u := one_lt_exp_iff.mpr pu
    have pk : 0<k := one_div_pos.mpr (sub_pos.mpr ue)
    have K : k*(exp u-1)=1 := div_mul_cancel₀ _ (sub_pos.mpr ue).ne'
    let d := fun s : ℝ => exp (-s/(exp u-1))*exp (-s)*k*(exp u-exp s)
    have der s : HasDerivAt (F u) (d s) s := by
      have a := (((hasDerivAt_id s).neg.div_const (exp u-1)).exp)
      have b := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s).neg.exp
      convert a.mul b using 1
      · funext x; rfl
      · dsimp [d]; rw [show -1/(exp u-1)= -k by dsimp [k]; ring,exp_neg s]
        dsimp only [k]; field_simp [(exp_pos s).ne',(sub_pos.mpr ue).ne']; ring
    have cc := continuous_iff_continuousAt.mpr fun s => (der s).continuousAt
    have up : StrictMonoOn (F u) (Iic u) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) cc.continuousOn; intro s h
      rw [interior_Iic] at h; rw [(der s).deriv]; dsimp only [d]
      have := sub_pos.mpr (exp_lt_exp.mpr h); positivity
    have down : StrictAntiOn (F u) (Ici u) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) cc.continuousOn; intro s h
      rw [interior_Ici] at h; rw [(der s).deriv]; dsimp only [d]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (exp_lt_exp.mpr h))
    rw [time u pu]; rcases lt_trichotomy (gap u*t) u with l|e|r
    · have lt := up l.le (show u∈Iic u from le_rfl) l
      exact ⟨lt.le,iff_of_false lt.ne (fun z => l.ne (z ▸ time u pu))⟩
    · rw [e]; exact ⟨le_rfl,iff_of_true rfl
        (mul_left_cancel₀ (g u pu).ne' (e.trans (time u pu).symm))⟩
    · have lt := down (show u∈Ici u from le_rfl) r.le r
      exact ⟨lt.le,iff_of_false lt.ne (fun z => r.ne' (z ▸ time u pu))⟩
  · let G := fun t : ℝ => sinh t/t
    have inc : StrictMonoOn G (Ioi 0) := by
      let f := fun t : ℝ => t*cosh t-sinh t
      have df t : HasDerivAt f (t*sinh t) t := by
        convert ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
        · funext x; rfl
        · simp
      have mono : StrictMonoOn f (Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _)
          (continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)).continuousOn
        intro t ht; rw [interior_Ici] at ht; rw [(df t).deriv]; exact mul_pos ht (sin _ ht)
      apply strictMonoOn_of_deriv_pos (convex_Ioi _)
        (continuous_sinh.continuousOn.div continuous_id.continuousOn (fun _ h => h.ne'))
      intro t ht; rw [interior_Ioi] at ht; have z := mono (show (0:ℝ)∈Ici 0 from le_rfl) ht.le ht
      have pos : 0<f t := by simpa only [f,zero_mul,sinh_zero,sub_zero] using z
      change 0<deriv G t
      rw [show deriv G t=(cosh t*t-sinh t*1)/t^2 from
        ((hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne').deriv]
      exact div_pos (by dsimp [f] at pos; linarith only [pos]) (sq_pos_of_pos ht)
    have low : Tendsto G (𝓝[>] 0) (𝓝 1) := by
      simpa [G,div_eq_mul_inv,mul_comm] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
    have high : Tendsto G atTop atTop := by
      have big := (tendsto_exp_div_pow_atTop 1).const_mul_atTop (show 0<(1/4:ℝ) by norm_num)
      apply tendsto_atTop_mono' _ _ big
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t h
      dsimp only [G]; rw [sinh_eq,pow_one]; have pt : 0<t := by linarith only [h]
      have small : exp (-t)≤1 := exp_le_one_iff.mpr (by linarith only [h])
      have large : 2≤exp t := by linarith only [Real.add_one_le_exp t,h]
      field_simp [pt]; linarith only [small,large]
    intro T; have eq u (pu : 0<u) (pt : 0<T) : m u=T ↔ G u=M/(2*T) := by
      change M*u/(2*sinh u)=T ↔ sinh u/u=M/(2*T)
      rw [div_eq_iff (by have := sin u pu; positivity),div_eq_div_iff pu.ne' (by positivity)]
      constructor <;> intro h <;> linarith only [h]
    constructor
    · rintro ⟨u,⟨pu,rfl⟩,_⟩
      exact ⟨div_pos (mul_pos pM pu) (by have := sin u pu; positivity),by
        dsimp only [m]; apply (div_lt_iff₀ (by have := sin u pu; positivity)).mpr
        nlinarith only [mul_pos pM (sub_pos.mpr (self_lt_sinh_iff.mpr pu))]⟩
    · intro ht; let v := M/(2*T)
      have pv : 1<v := (one_lt_div (mul_pos (by norm_num) ht.1)).mpr (by linarith only [ht.2])
      have both : ∀ᶠ a : ℝ in 𝓝[>] 0,0<a ∧ G a<v := by
        filter_upwards [self_mem_nhdsWithin,low.eventually_lt_const pv] with a ha h
        exact ⟨ha,h⟩
      obtain ⟨a,pa,la⟩ := both.exists
      obtain ⟨b,ab,lb⟩ := ((eventually_ge_atTop a).and (high.eventually_ge_atTop v)).exists
      have cont : ContinuousOn G (Icc a b) :=
        continuous_sinh.continuousOn.div continuous_id.continuousOn
          (fun _ h => (pa.trans_le h.1).ne')
      obtain ⟨u,hu,z⟩ := intermediate_value_Icc ab cont ⟨la.le,lb⟩; have p := pa.trans_le hu.1
      exact ⟨u,⟨p,(eq u p ht.1).mpr z⟩,fun t h =>
        inc.injOn h.1 p (((eq t h.1 ht.1).mp h.2).trans z.symm)⟩

end MathlibExt.Probability
