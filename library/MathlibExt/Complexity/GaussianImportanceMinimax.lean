/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The minimax Gaussian importance proposal balances location error and variance inflation.**
Take unit-variance normal targets of means in $[-a,a]$, $a\ge0$. For a normal proposal with
center $c$ and variance $(1+d)/2$, $d>0$, the second moment of the importance weight at
mean $m$ is $(1+d)\exp((m-c)^2/d)/(2\sqrt d)$. The worst case uses a farthest endpoint.
The unique minimizer among these proposals is centered at zero and uses the positive root
of $d^2-(1+2a^2)d-2a^2=0$, including $d=1$ when the interval is a singleton.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard normal density. The
finite-variance minimax Gaussian proposal for a bounded interval of locations is proved here. -/
theorem gaussian_importance_minimax (a : ℝ) (ha : 0 ≤ a) :
    let s := fun d : ℝ => (1+d)/2
    let pdf := fun m v x : ℝ => (sqrt (2*π)*sqrt v)⁻¹*exp (-((x-m)^2)/(2*v))
    let M := fun m c d => ∫ x : ℝ,(pdf m 1 x)^2/pdf c (s d) x
    let K := fun d r : ℝ => s d/sqrt d*exp (r^2/d)
    let h := 1+2*a^2; let D := (h+sqrt (h^2+8*a^2))/2
    0<D ∧ D^2-h*D-2*a^2=0 ∧ ∀ c d : ℝ,0<d →
      (∀ m,M m c d=K d (m-c)) ∧ IsGreatest {v | ∃ m∈Icc (-a) a,M m c d=v} (K d (a+|c|)) ∧
      K D a≤K d (a+|c|) ∧ (K D a=K d (a+|c|) ↔ c=0 ∧ d=D) := by
  intro s pdf M K h D
  have ps d (pd : 0<d) : 0<s d := by dsimp only [s]; linarith
  have gauss (m v : ℝ) (pv : 0<v) : (∫ x,pdf m v x)=1 := by
    have same : pdf m v=gaussianPDFReal m ⟨v,pv.le⟩ := by
      funext x; dsimp only [pdf,gaussianPDFReal]; rw [sqrt_mul (by positivity : 0≤2*π)]; rfl
    rw [same]; exact integral_gaussianPDFReal_eq_one m (ne_of_gt (show 0<(⟨v,pv.le⟩:ℝ≥0) from pv))
  have moment m c d (pd : 0<d) : M m c d=K d (m-c) := by
    have sv := ps d pd; let u := m+(m-c)/d; let v := s d/d; have pv : 0<v := div_pos sv pd
    have point x : (pdf m 1 x)^2/pdf c (s d) x=K d (m-c)*pdf u v x := by
      have expo : 2*(-((x-m)^2)/(2*1))-(-((x-c)^2)/(2*s d))=(m-c)^2/d+(-((x-u)^2)/(2*v)) := by
        dsimp only [u,v,s]; field_simp; ring
      have root : sqrt v=sqrt (s d)/sqrt d := sqrt_div sv.le _
      have g0 : sqrt (2*π)≠0 := (sqrt_pos.mpr (by positivity)).ne'
      dsimp only [pdf,K]; rw [sqrt_one,mul_one,mul_pow,mul_div_mul_comm,←exp_nat_mul,
        ←exp_sub,Nat.cast_ofNat,expo,exp_add,root]
      field_simp [g0,(sqrt_pos.mpr pd).ne',(sqrt_pos.mpr sv).ne']; rw [sq_sqrt sv.le]
    dsimp only [M]; simp_rw [point]; rw [integral_const_mul,gauss _ _ pv,mul_one]
  have hpos : 0<h := by dsimp only [h]; positivity
  have pD : 0<D := div_pos (add_pos_of_pos_of_nonneg hpos (sqrt_nonneg _)) (by norm_num)
  have root : D^2-h*D-2*a^2=0 := by
    dsimp only [D]; nlinarith only [sq_sqrt (by positivity : 0≤h^2+8*a^2)]
  let L := fun d : ℝ => log (1+d)-log 2-log d/2+a^2/d
  have repr d (pd : 0<d) : log (K d a)=L d := by
    rw [show K d a=s d/sqrt d*exp (a^2/d) from rfl,
      log_mul (div_pos (ps d pd) (sqrt_pos.mpr pd)).ne' (exp_ne_zero _),
      log_div (ps d pd).ne' (sqrt_pos.mpr pd).ne',log_sqrt pd.le,log_exp]
    dsimp only [s,L]; rw [log_div (by positivity) (by norm_num)]
  have slope d (pd : 0<d) : HasDerivAt L ((d-D)*(d+2*a^2/D)/(2*d^2*(1+d))) d := by
    have lin : HasDerivAt (fun z : ℝ => 1+z) 1 d := by simpa using (hasDerivAt_id d).const_add 1
    have dh := (((lin.log (by positivity)).sub_const (log 2)).sub
      ((Real.hasDerivAt_log pd.ne').div_const 2)).add
      ((hasDerivAt_const d (a^2)).div (hasDerivAt_id d) pd.ne')
    convert dh using 1 <;> try rfl
    dsimp only [id]; field_simp [pD.ne',pd.ne']
    dsimp only [h] at root; linear_combination -d*root
  have cont d (pd : 0<d) := (slope d pd).continuousAt
  have before : StrictAntiOn L (Ioc 0 D) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc ..) (fun d hd => (cont d hd.1).continuousWithinAt)
    intro d hd; rw [interior_Ioc] at hd; have pd := hd.1; rw [(slope d hd.1).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hd.2)
        (add_pos_of_pos_of_nonneg hd.1 (by positivity))) (by positivity)
  have after : StrictMonoOn L (Ici D) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun d hd => (cont d (pD.trans_le hd)).continuousWithinAt)
    intro d hd; rw [interior_Ici] at hd; have pd := pD.trans hd; have g : 0<d-D := sub_pos.mpr hd
    rw [(slope d pd).deriv]; positivity
  have optimal d (pd : 0<d) : K D a≤K d a ∧ (K D a=K d a ↔ d=D) := by
    have pp z (pz : 0<z) : 0<K z a := mul_pos (div_pos (ps z pz) (sqrt_pos.mpr pz)) (exp_pos _)
    have strict (ne : d≠D) : K D a<K d a := by
      apply (log_lt_log_iff (pp _ pD) (pp _ pd)).mp; rw [repr D pD,repr d pd]
      rcases lt_or_gt_of_ne ne with l|g
      · exact before ⟨pd,l.le⟩ ⟨pD,le_rfl⟩ l
      · exact after le_rfl g.le g
    by_cases eq : d=D
    · simp [eq]
    · exact ⟨(strict eq).le,iff_of_false (strict eq).ne eq⟩
  refine ⟨pD,root,?_⟩; intro c d pd
  have scale : 0<s d/sqrt d := div_pos (ps d pd) (sqrt_pos.mpr pd)
  have compare r t : K d r≤K d t ↔ r^2≤t^2 := by
    dsimp only [K]; rw [mul_le_mul_iff_right₀ scale,exp_le_exp,div_le_div_iff_of_pos_right pd]
  have worse : K d a≤K d (a+|c|) := (compare ..).mpr
    (sq_le_sq' (by linarith only [ha,abs_nonneg c])
      (le_add_of_nonneg_right (abs_nonneg _)))
  refine ⟨fun m => moment m c d pd,⟨?_,?_⟩,(optimal d pd).1.trans worse,⟨?_,?_⟩⟩
  · rcases le_total 0 c with pc|nc
    · refine ⟨-a,⟨le_rfl,neg_le_self ha⟩,?_⟩; rw [moment _ _ _ pd,abs_of_nonneg pc]
      dsimp only [K]; ring_nf
    · exact ⟨a,⟨neg_le_self ha,le_rfl⟩,by rw [moment _ _ _ pd,abs_of_nonpos nc,sub_eq_add_neg]⟩
  · rintro _ ⟨m,hm,rfl⟩; rw [moment _ _ _ pd]; apply (compare ..).mpr; apply sq_le_sq'
    · linarith only [hm.1,le_abs_self c]
    · linarith only [hm.2,neg_le_abs c]
  · intro e; have hD := (optimal d pd).2.mp (le_antisymm (optimal d pd).1 (e ▸ worse))
    have le := (compare (a+|c|) a).mp (e ▸ (optimal d pd).1)
    refine ⟨?_,hD⟩; by_contra ne; have p := abs_pos.mpr ne
    nlinarith only [le,mul_nonneg ha p.le,sq_pos_of_pos p]
  · rintro ⟨rfl,rfl⟩; simp

end MathlibExt.Probability
