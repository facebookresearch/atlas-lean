/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Minimax quantile regret for two possible exponential scales.** Fix $0<b<1$; weight
overprediction by $b$ and underprediction by $1-b$. For an exponential lifetime of scale one or
two, predict its $(1-b)$-quantile under this asymmetric absolute loss. For a nonnegative
prediction $d$ the normalized risks are $bd+s\exp(-d/s)$ up to a scale-dependent constant. Write
$y=\exp(-d/2)$ and $H=b(1-\log b)$. The unique minimax-regret prediction satisfies
$y=1-\sqrt{1-H}$, strictly between $b$ and $\sqrt b$. The two excess risks there agree.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (two exponential rates).
Proved here: the two-scale quantile-regret optimum and the equalizing coordinate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_quantile_minimax (b : ℝ) (hb : b ∈ Ioo 0 1) :
    let H := b*(1-log b)
    let A := fun y : ℝ => -2*b*log y+y^2-H
    let B := fun y : ℝ => -2*b*log y+2*y-2*H
    let u := sqrt b
    let z := 1-sqrt (1-H)
    (∀ s d : ℝ,0<s → 0≤d →
      b*(∫ x in (0:ℝ)..d,1-exp (-x/s))+(1-b)*(∫ x : ℝ in Ioi d,exp (-x/s))=
        b*d+s*exp (-d/s)-b*s) ∧
    b<z ∧ z<u ∧ A u=0 ∧ B b=0 ∧ A z=B z ∧ ∀ y>0,
      max (A z) (B z)≤max (A y) (B y) ∧ (max (A z) (B z)=max (A y) (B y) ↔ y=z) := by
  intro H A B u z
  constructor
  · intro s d sp _; have neg : -s⁻¹<0 := neg_lt_zero.mpr (inv_pos.mpr sp)
    have tail : (∫ x : ℝ in Ioi d,exp (-x/s))=s*exp (-d/s) := by
      have pt x : -x/s=(-s⁻¹)*x := by ring
      simp_rw [pt]; rw [integral_exp_mul_Ioi neg]; field_simp [sp.ne']
    have der x : HasDerivAt (fun y : ℝ => y+s*exp (-y/s)) (1-exp (-x/s)) x := by
      have h := (hasDerivAt_id x).add (((((hasDerivAt_id x).neg).div_const s).exp).const_mul s)
      convert h using 1 <;> first | rfl | dsimp; field_simp [sp.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (by apply Continuous.intervalIntegrable; fun_prop),tail]; simp; ring
  have bp := hb.1; have bl := hb.2; have up : 0<u := sqrt_pos.mpr bp
  have us : u^2=b := sq_sqrt bp.le
  have ul : u<1 := by nlinarith only [us,up,bl,sq_nonneg (u-1)]
  have bu : b<u := by nlinarith only [us,mul_pos up (sub_pos.mpr ul)]
  have logu : log b=2*log u := by rw [←us,log_pow]; norm_num
  have au : A u=0 := by dsimp only [A,H]; rw [us,logu]; ring
  have bb : B b=0 := by dsimp only [B,H]; ring
  have anti : StrictAntiOn A (Ioc 0 u) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (by dsimp [A]; fun_prop (disch:=grind))
    intro x hx; rw [interior_Ioc] at hx
    have dl := (hasDerivAt_log hx.1.ne').const_mul (-2*b)
    have der := (dl.add ((hasDerivAt_id x).pow 2)).sub_const H
    change deriv (fun y : ℝ => -2*b*log y+y^2-H) x<0
    rw [show deriv (fun y : ℝ => -2*b*log y+y^2-H) x= -2*b*x⁻¹+2*x by
      convert der.deriv using 1 <;> simp]
    have neg : -2*b+2*x*x<0 := by nlinarith only [us,mul_pos (sub_pos.mpr hx.2) (add_pos up hx.1)]
    calc -2*b*x⁻¹+2*x = (-2*b+2*x*x)/x := by field_simp [hx.1.ne']
         _ < 0 := div_neg_of_neg_of_pos neg hx.1
  have mono : StrictMonoOn B (Ici b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by dsimp [B]; fun_prop (disch:=grind))
    intro x hx; rw [interior_Ici] at hx; have xp := bp.trans (show b<x from hx)
    have dl := (hasDerivAt_log xp.ne').const_mul (-2*b)
    have der := (dl.add ((hasDerivAt_id x).const_mul 2)).sub_const (2*H)
    change 0<deriv (fun y : ℝ => -2*b*log y+2*y-2*H) x
    rw [show deriv (fun y : ℝ => -2*b*log y+2*y-2*H) x= -2*b*x⁻¹+2 by
      convert der.deriv using 1 <;> simp]
    have pos : 0<(-2*b+2*x)/x := div_pos (by linarith only [show b<x from hx]) xp
    convert pos using 1; field_simp [xp.ne']
  have abp : 0<A b := au ▸ anti ⟨bp,bu.le⟩ ⟨up,le_rfl⟩ bu
  have bup : 0<B u := bb ▸ mono le_rfl bu.le bu
  have dif y : A y-B y=(1-y)^2-(1-H) := by dsimp only [A,B]; ring
  have d₁ := dif b; have d₂ := dif u; rw [bb] at d₁; rw [au] at d₂
  have dom : 0<1-H := by nlinarith only [d₂,bup,sq_nonneg (1-u)]
  have root := sq_sqrt dom.le; have zp := sqrt_nonneg (1-H)
  have bz : b<z := by
    dsimp only [z]; nlinarith only [root,d₁,abp,bl,zp,sq_nonneg ((1-b)-sqrt (1-H))]
  have zu : z<u := by
    dsimp only [z]; nlinarith only [root,d₂,bup,ul,zp,sq_nonneg ((1-u)-sqrt (1-H))]
  have tie : A z=B z := by apply sub_eq_zero.mp; rw [dif]; dsimp only [z]; nlinarith only [root]
  refine ⟨bz,zu,au,bb,tie,?_⟩; intro y yp
  rcases lt_trichotomy y z with low|eq|high
  · have cmp := anti ⟨yp,low.le.trans zu.le⟩ ⟨bp.trans bz,zu.le⟩ low
    rw [max_eq_left tie.ge]; have strict := cmp.trans_le (le_max_left _ (B y))
    exact ⟨strict.le,iff_of_false strict.ne low.ne⟩
  · subst y; simp
  · have cmp := mono bz.le (bz.trans high).le high; rw [max_eq_right tie.le]
    have strict := cmp.trans_le (le_max_right (A y) _)
    exact ⟨strict.le,iff_of_false strict.ne high.ne.symm⟩

end InformationTheory
