/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset Filter
open scoped BigOperators Topology

/-- **The second moment decides whether a fitted symmetric Gaussian pair splits.**
For an empirical law of positive masses summing to one, fit equally weighted unit-variance
normals at $-a,a$. Up to a constant the log likelihood is the mean of $\log\cosh(ax)$ minus
$a^2/2$. If the empirical second moment is at most one, zero uniquely maximizes it. Above
one, precisely two opposite signed separations maximize it. Their common magnitude is the
unique positive solution of $a=E[x\tanh(ax)]$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The global
empirical likelihood classification for a symmetric pair of locations is proved here. -/
theorem symmetric_gaussian_separation_fit {I : Type*} [Fintype I] (w x : I → ℝ)
    (pos : ∀ i, 0 < w i) (unit : ∑ i, w i = 1) :
    let V := ∑ i,w i*(x i)^2
    let L := fun a : ℝ => (∑ i,w i*log (cosh (a*x i)))-a^2/2
    let T := fun a : ℝ => ∑ i,w i*x i*tanh (a*x i)
    let best := fun a => ∀ b,L b≤L a
    (∀ a : ℝ,(∑ i,w i*log ((exp (-((x i-a)^2)/2)+exp (-((x i+a)^2)/2))/2))=
      L a-(∑ i,w i*(x i)^2)/2) ∧
    (V≤1 → ∀ a,best a ↔ a=0) ∧ (1<V → ∃ m,0<m ∧ T m=m ∧
      (∀ z,0<z → T z=z → z=m) ∧ ∀ a,best a ↔ |a|=m) := by
  classical
  intro V L T best
  let G := fun a => T a-a; let B := fun a : ℝ => ∑ i,w i*(x i)^2/(cosh (a*x i))^2
  have dL a : HasDerivAt L (G a) a := by
    have term i : HasDerivAt (fun b => w i*log (cosh (b*x i)))
        (w i*x i*tanh (a*x i)) a := by
      have dh := (((hasDerivAt_id a).mul_const (x i)).cosh.log (cosh_pos _).ne').const_mul (w i)
      convert dh using 1 <;> first | rfl | (dsimp; rw [tanh_eq_sinh_div_cosh]; ring)
    convert (HasDerivAt.fun_sum fun i (_ : i∈Finset.univ) => term i).sub
      (((hasDerivAt_id a).pow 2).div_const 2) using 1 <;> first | rfl | (dsimp [G,T]; ring)
  have dG a : HasDerivAt G (B a-1) a := by
    have term i : HasDerivAt (fun b => w i*x i*tanh (b*x i))
        (w i*(x i)^2/(cosh (a*x i))^2) a := by
      have d := (hasDerivAt_id a).mul_const (x i)
      have h := (d.sinh.div d.cosh (cosh_pos _).ne').const_mul (w i*x i)
      convert h using 1 <;> first
      | (funext b; simp only [tanh_eq_sinh_div_cosh,Pi.div_apply,id_eq])
      |
        (dsimp; field_simp [(cosh_pos _).ne'];
          linear_combination -(w i*(x i)^2)*cosh_sq_sub_sinh_sq (x i*a))
    exact (HasDerivAt.fun_sum fun i (_ : i∈Finset.univ) => term i).sub (hasDerivAt_id a)
  have lc : Continuous L := continuous_iff_continuousAt.mpr fun a => (dL a).continuousAt
  have gc : Continuous G := continuous_iff_continuousAt.mpr fun a => (dG a).continuousAt
  have g0 : G 0=0 := by simp [G,T]
  have b0 : B 0=V := by simp [B,V]
  have even a : L |a|=L a := by
    by_cases h : 0≤a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; simp [L,neg_mul,cosh_neg]
  have term i a b (pa : 0≤a) (lt : a<b) : w i*(x i)^2/(cosh (b*x i))^2≤
      w i*(x i)^2/(cosh (a*x i))^2 := by
    apply div_le_div_of_nonneg_left (mul_nonneg (pos i).le (sq_nonneg _))
      (sq_pos_of_pos (cosh_pos _))
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.mpr
      (by rw [abs_mul,abs_mul,abs_of_nonneg pa,abs_of_nonneg (pa.trans lt.le)]; gcongr)) _
  have drop (nz : ∃ i,x i≠0) : StrictAntiOn B (Ici 0) := by
    intro a pa b _ lt; apply sum_lt_sum (fun i _ => term i a b pa lt)
    obtain ⟨i,h⟩ := nz; refine ⟨i,mem_univ _,?_⟩
    apply div_lt_div_of_pos_left (mul_pos (pos i) (sq_pos_of_ne_zero h))
      (sq_pos_of_pos (cosh_pos _))
    apply pow_lt_pow_left₀ _ (cosh_pos _).le (by decide : 2≠0)
    apply cosh_lt_cosh.mpr; rw [abs_mul,abs_mul,abs_of_nonneg pa,abs_of_nonneg (pa.trans lt.le)]
    exact mul_lt_mul_of_pos_right lt (abs_pos.mpr h)
  have classify m (pm : 0≤m) (top : ∀ a,0≤a → L a≤L m ∧ (L a=L m ↔ a=m)) :
      ∀ a,best a ↔ |a|=m := by
    intro a; have h := top |a| (abs_nonneg _); rw [even] at h; constructor
    · intro b; exact h.2.mp (le_antisymm h.1 (b m))
    · intro eq b; have v := (top |b| (abs_nonneg _)).1; rw [even,←eq,even] at v; exact v
  refine ⟨?_,?_⟩
  · intro a
    have cell i : log ((exp (-((x i-a)^2)/2)+exp (-((x i+a)^2)/2))/2)=
        log (cosh (a*x i))-(a^2+(x i)^2)/2 := by
      have e : (exp (-((x i-a)^2)/2)+exp (-((x i+a)^2)/2))/2=
          exp (-(a^2+(x i)^2)/2)*cosh (a*x i) := by
        rw [cosh_eq,show -((x i-a)^2)/2= -(a^2+(x i)^2)/2+a*x i by ring,
          show -((x i+a)^2)/2= -(a^2+(x i)^2)/2+-(a*x i) by ring,exp_add,exp_add]; ring
      rw [e,log_mul (exp_ne_zero _) (cosh_pos _).ne',log_exp]; ring
    have part i : w i*(log (cosh (a*x i))-(a^2+(x i)^2)/2)=
        w i*log (cosh (a*x i))-a^2/2*w i-w i*(x i)^2/2 := by ring
    simp_rw [cell,part,sum_sub_distrib,←mul_sum,←sum_div,unit,mul_one]; rfl
  constructor
  · intro low; have neg a (pa : 0<a) : G a<0 := by
      obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope G (fun t => B t-1) pa gc.continuousOn
        (fun t _ => dG t)
      rw [g0,sub_zero,sub_zero] at e
      have h : B z<1 := by
        by_cases nz : ∃ i,x i≠0
        · exact ((drop nz (show (0:ℝ)∈Set.Ici 0 from le_rfl) hz.1.le hz.1).trans_le
            (b0.trans_le low))
        · push Not at nz; simp [B,nz]
      have less := (eq_div_iff pa.ne').mp e
      nlinarith only [less,mul_neg_of_neg_of_pos (sub_neg.mpr h) pa]
    have anti : StrictAntiOn L (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) lc.continuousOn; intro a ha
      rw [interior_Ici] at ha; rw [(dL a).deriv]; exact neg a ha
    have h := classify 0 le_rfl
      (fun a ha => ⟨anti.antitoneOn le_rfl ha ha,anti.injOn.eq_iff ha le_rfl⟩)
    simpa only [abs_eq_zero] using h
  · intro high
    have nz : ∃ i,x i≠0 := by
      by_contra! no
      have v0 : V=0 := by simp [V,no]
      linarith only [high,v0]
    have conc : StrictConcaveOn ℝ (Ici 0) G := by
      apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) gc.continuousOn
      intro a ha b hb lt; rw [interior_Ici] at ha hb
      rw [(dG a).deriv,(dG b).deriv]; linarith only [drop nz ha.le hb.le lt]
    have gs : StrictAntiOn (fun a => G a/a) (Ioi 0) := by
      intro a ha b hb lt
      have h := conc.slope_anti_adjacent (show (0:ℝ)∈Set.Ici 0 from le_rfl) hb.le ha lt
      rw [g0,sub_zero,sub_zero,div_lt_div_iff₀ (sub_pos.mpr lt) ha] at h
      exact (div_lt_div_iff₀ hb ha).mpr (by linarith only [h])
    have dg := (dG 0).tendsto_slope_zero_right; rw [b0] at dg
    have near := dg.eventually (lt_mem_nhds (sub_pos.mpr high))
    have nh : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    obtain ⟨l,pl,gl⟩ := (nh.and near).exists
    change 0<l at pl; simp only [zero_add,g0,sub_zero,smul_eq_mul] at gl
    have gpos := pos_of_mul_pos_right gl (inv_nonneg.mpr pl.le)
    let b := 1+|l|+∑ i,w i*|x i|
    have bl : l<b := by
      dsimp only [b]; rw [abs_of_pos pl]
      linarith only [sum_nonneg (s := Finset.univ)
        (fun i _ => mul_nonneg (pos i).le (abs_nonneg (x i)))]
    have gb : G b<0 := by
      have bd i : x i*tanh (b*x i)≤|x i| := by
        calc _ ≤ |x i*tanh (b*x i)| := le_abs_self _
             _ ≤ _ := by
               rw [abs_mul]
               exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le
      have h := sum_le_sum (s := Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (bd i) (pos i).le)
      simp only [←mul_assoc] at h; dsimp only [G,T,b]; linarith only [h,abs_nonneg l]
    obtain ⟨m,hm,root⟩ := intermediate_value_Icc' bl.le gc.continuousOn
      (show (0:ℝ)∈Icc (G b) (G l) from ⟨gb.le,gpos.le⟩)
    have pm := pl.trans_le hm.1; have zero : G m/m=0 := by rw [root,zero_div]
    have lo z (pz : 0<z) (zm : z<m) : 0<G z := by
      have h := gs pz pm zm; change G m/m<G z/z at h
      rw [zero] at h; exact (div_pos_iff_of_pos_right pz).mp h
    have hi z (mz : m<z) : G z<0 := by
      have h := gs pm (pm.trans mz) mz; change G z/z<G m/m at h; rw [zero] at h
      exact neg_of_mul_neg_left (by simpa [div_eq_mul_inv] using h)
        (inv_nonneg.mpr (pm.trans mz).le)
    have inc : StrictMonoOn L (Icc 0 m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) lc.continuousOn
      intro a ha; rw [interior_Icc] at ha; rw [(dL a).deriv]
      exact lo _ ha.1 ha.2
    have dec : StrictAntiOn L (Ici m) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) lc.continuousOn
      intro a ha; rw [interior_Ici] at ha; rw [(dL a).deriv]; exact hi _ ha
    refine ⟨m,pm,sub_eq_zero.mp root,?_,classify m pm.le ?_⟩
    · intro z pz ez; have z0 : G z=0 := sub_eq_zero.mpr ez; by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact (lo z pz lt).ne' z0
      · exact (hi z gt).ne z0
    · intro z pz; by_cases eq : z=m
      · simp [eq]
      · have lt : L z<L m := by
          rcases lt_or_gt_of_ne eq with lt|gt
          · exact inc ⟨pz,lt.le⟩ ⟨pm.le,le_rfl⟩ lt
          · exact dec le_rfl gt.le gt
        exact ⟨lt.le,iff_of_false lt.ne eq⟩

end MathlibExt.Probability
