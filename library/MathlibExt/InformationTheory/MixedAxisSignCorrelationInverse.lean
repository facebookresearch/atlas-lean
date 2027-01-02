/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Sign and analog correlations separate shared-axis frequency from projection angle.**
A shared trial projects one isotropic direction onto two axes at separation $\pi/2-a$.
Use zero-mean readings with the same nonzero marginal variances in both regimes. Unshared
trials have zero cross moment and zero mean sign product. The shared analog correlation is
$\sin a$; on an antipodal half-circle the sign product is negative on the initial arc of
length $\pi/2-a$ and positive on the remainder. For analog correlation $0<c<1$, compatible
sign correlations run from $2\arcsin(c)/\pi$ to $c$, endpoints included. Each determines
the shared fraction and the angle, without knowing the radial scale of the readings.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.8, p. 176 (covariance parameters).
Proved here: identification by the projection covariance and the uniform-angle sign reading.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixed_axis_sign_correlation_inverse (c s : ℝ) (hc : c ∈ Ioo 0 1) :
    let signScore := fun a : ℝ => ((∫ _ in -(π/2)..(-a),(-1:ℝ))+(∫ _ in -a..π/2,(1:ℝ)))/π
    let fits := fun a p : ℝ => a∈Ioc (0:ℝ) (π/2) ∧ p∈Ioc (0:ℝ) 1 ∧ p*sin a=c ∧ p*signScore a=s
    (∀ a : ℝ,signScore a=2*a/π) ∧ ((∃ a p,fits a p) ↔ 2*arcsin c/π≤s ∧ s≤c) ∧
      (∀ a p b q : ℝ,fits a p → fits b q → a=b ∧ p=q) ∧
      (∀ a p : ℝ,fits a p → (s=2*arcsin c/π ↔ p=1) ∧ (s=c ↔ a=π/2)) ∧
      ∀ a : ℝ,(∫ t in -(π/2)..π/2,2*cos t*sin (t+a))/π=sin a := by
  intro signScore fits
  have sig a : signScore a=2*a/π := by dsimp only [signScore]; simp; ring
  let u := arcsin c; have ul : 0<u := arcsin_pos.mpr hc.1
  have uu : u≤π/2 := arcsin_le_pi_div_two c
  have su : sin u=c := sin_arcsin (by linarith only [hc.1]) hc.2.le
  have sn x (xj : x∈Ioc (0:ℝ) (π/2)) : 0<sin x :=
    sin_pos_of_pos_of_lt_pi xj.1 (by linarith only [xj.2,pi_pos])
  have inj : StrictMonoOn sin (Icc (0:ℝ) (π/2)) :=
    strictMonoOn_sin.mono (fun x h => ⟨by linarith only [h.1,pi_pos],h.2⟩)
  let T := fun x : ℝ => 2*c/π*(x/sin x)
  let K := fun x : ℝ => sin x-x*cos x
  have kd x : HasDerivAt K (x*sin x) x := by
    convert (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x)) using 1 <;>
      first | rfl | simp
  have km : StrictMonoOn K (Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (kd x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(kd x).deriv]; exact mul_pos hx.1 (sn x ⟨hx.1,hx.2.le⟩)
  have td x (e : x∈Ioc (0:ℝ) (π/2)) : HasDerivAt T ((2*c/π)*K x/(sin x)^2) x := by
    convert (((hasDerivAt_id x).div (hasDerivAt_sin x) (sn x e).ne').const_mul (2*c/π)) using 1 <;>
      first | rfl | simp [K]; ring
  have mono : StrictMonoOn T (Icc u (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x h => (td x ⟨ul.trans_le h.1,h.2⟩).continuousAt.continuousWithinAt)
    intro x h; rw [interior_Icc] at h; have xl := ul.trans h.1; rw [(td x ⟨xl,h.2.le⟩).deriv]
    have pos := km (show (0:ℝ)∈Icc 0 (π/2) from ⟨le_rfl,by positivity⟩) ⟨xl.le,h.2.le⟩ xl
    have z : K 0=0 := by simp [K]
    exact div_pos (mul_pos (div_pos (mul_pos (by norm_num) hc.1) pi_pos) (z ▸ pos))
      (sq_pos_of_pos (sn _ ⟨xl,h.2.le⟩))
  have left : T u=2*u/π := by dsimp only [T]; rw [su]; field_simp [hc.1.ne']
  have right : T (π/2)=c := by dsimp only [T]; rw [sin_pi_div_two]; field_simp
  have repr a p : fits a p ↔ a∈Icc u (π/2) ∧ p=c/sin a ∧ T a=s := by
    constructor
    · rintro ⟨a₁,p₁,raw,bin⟩; have nz := sn a a₁; have pe := (eq_div_iff nz.ne').mpr raw
      have cu : sin u≤sin a := by
        rw [su,←raw]; nlinarith only [mul_nonneg (sub_nonneg.mpr p₁.2) nz.le]
      refine ⟨⟨(inj.le_iff_le ⟨ul.le,uu⟩ ⟨a₁.1.le,a₁.2⟩).mp cu,a₁.2⟩,pe,?_⟩
      rw [sig,pe] at bin; dsimp only [T]; rw [←bin]; ring
    · rintro ⟨a₁,rfl,val⟩; have ax : a∈Ioc (0:ℝ) (π/2) := ⟨ul.trans_le a₁.1,a₁.2⟩
      have nz := sn a ax; have cu := inj.monotoneOn ⟨ul.le,uu⟩ ⟨ax.1.le,ax.2⟩ a₁.1
      refine ⟨ax,⟨div_pos hc.1 nz,(div_le_one nz).mpr (su ▸ cu)⟩,div_mul_cancel₀ _ nz.ne',?_⟩
      rw [sig,←val]; dsimp only [T]; ring
  refine ⟨sig,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro ⟨a,p,h⟩; obtain ⟨ad,_,val⟩ := (repr a p).mp h; rw [←val,←left,←right]
    exact ⟨mono.monotoneOn ⟨le_rfl,uu⟩ ad ad.1,mono.monotoneOn ad ⟨uu,le_rfl⟩ ad.2⟩
  · intro h; rw [←left,←right] at h
    obtain ⟨a,ad,e⟩ := intermediate_value_Icc uu
      (fun x hx => (td x ⟨ul.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt) h
    exact ⟨a,c/sin a,(repr _ _).mpr ⟨ad,rfl,e⟩⟩
  · intro a p b q x y; obtain ⟨ad,rfl,e⟩ := (repr a p).mp x; obtain ⟨bd,rfl,j⟩ := (repr b q).mp y
    have ab := mono.injOn ad bd (e.trans j.symm); rw [ab]; simp
  · intro a p h; obtain ⟨ad,rfl,e⟩ := (repr a p).mp h
    have nz := sn a ⟨ul.trans_le ad.1,ad.2⟩
    have leq : (s=2*arcsin c/π) ↔ a=u := by rw [←e,←left,mono.injOn.eq_iff ad ⟨le_rfl,uu⟩]
    have req : (s=c) ↔ a=π/2 := by rw [←e,←right,mono.injOn.eq_iff ad ⟨uu,le_rfl⟩]
    refine ⟨leq.trans ?_,req⟩; rw [div_eq_one_iff_eq nz.ne',←su]
    exact eq_comm.trans (inj.injOn.eq_iff ⟨ul.le,uu⟩ ⟨(ul.trans_le ad.1).le,ad.2⟩).symm
  · intro a
    have row t : 2*cos t*sin (t+a)=sin (a+2*t)+sin a := by
      rw [show a+2*t=(t+a)+t by ring,show sin a=sin ((t+a)-t) by congr 1; ring,
        sin_add (t+a) t,sin_sub (t+a) t]; ring
    have van : (∫ t in -(π/2)..π/2,sin (a+2*t))=0 := by
      rw [intervalIntegral.integral_comp_mul_left (fun t => sin (a+t)) (by norm_num : (2:ℝ)≠0),
        intervalIntegral.integral_comp_add_left sin a,integral_sin]
      rw [show 2* -(π/2)= -π by ring,show 2*(π/2)=π by ring]; simp [cos_add]
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _),van,intervalIntegral.integral_const]; simp

end InformationTheory
