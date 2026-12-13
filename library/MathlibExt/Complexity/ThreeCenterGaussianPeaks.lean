/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **A middle Gaussian component moves the log-curvature peak off center.**
For unit variance and centers $-a,0,a$ with $a>0$, take equal strictly positive outer
weights and a strictly positive middle weight.
Up to an additive constant the log density is $-x^2/2+\log(k+\cosh(ax))$,
where $k$ is the middle weight divided by the combined outer weight attenuated at zero.
In the split-peak regime $k>2$, the maximizing positions $x$ satisfy $\cosh(ax)=k-2/k>1$.
The sharp peak height gives the exact global sign criterion; the curvature
at the center alone can be strictly negative while the global peak is positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard normal density. The
curvature peaks of the positive three-center blur are proved here. -/
theorem three_center_gaussian_peaks (a k : ℝ) (pa : 0 < a) (big : 2 < k) :
    let L := fun x : ℝ => -(x^2)/2+log (k+cosh (a*x))
    let C := fun x : ℝ => deriv (deriv L) x
    let z := k-2/k
    let H := k^2/(4*(k^2-1))
    1<z ∧ (∀ x : ℝ,C x≤ -1+a^2*H ∧ (C x= -1+a^2*H ↔ cosh (a*x)=z)) ∧
      (∃ x : ℝ,C x= -1+a^2*H) ∧ ((∀ x,C x≤0) ↔ a^2*H≤1) := by
  intro L C z H; have pk : 0<k := by linarith only [big]
  let F := fun t : ℝ => (1+k*t)/(k+t)^2
  have cr x : 0<k+cosh (a*x) := add_pos pk (cosh_pos _)
  have lin x := (hasDerivAt_id x).const_mul a
  have ch x := (hasDerivAt_cosh (a*x)).comp x (lin x)
  have sh x := (hasDerivAt_sinh (a*x)).comp x (lin x)
  have slope : deriv L=fun x => -x+a*sinh (a*x)/(k+cosh (a*x)) := by
    funext x; have h := (((hasDerivAt_pow 2 x).neg.div_const 2).add
      (((ch x).const_add k).log (cr x).ne'))
    rw [show deriv L x=_ from h.deriv]; dsimp only [Function.comp_apply,id_eq]
    field_simp [(cr x).ne']; ring
  have curv x : C x= -1+a^2*F (cosh (a*x)) := by
    dsimp only [C]; rw [slope]; have h := (hasDerivAt_id x).neg.add
      (((sh x).const_mul a).div ((ch x).const_add k) (cr x).ne')
    rw [show deriv (fun x => -x+a*sinh (a*x)/(k+cosh (a*x))) x=_ from h.deriv]
    dsimp only [F,id_eq,Function.comp_apply]; field_simp [(cr x).ne']
    linear_combination a^2*(cosh_sq_sub_sinh_sq (a*x))
  have peak t (ht : 1≤t) : F t≤H ∧ (F t=H ↔ t=z) := by
    have den : 0<k+t := by linarith only [pk,ht]
    dsimp only [H,z]
    have d : 0<4*(k^2-1) := by nlinarith only [big,sq_nonneg (k-2)]
    have gap : k^2*(k+t)^2-4*(k^2-1)*(1+k*t)=(k*t-(k^2-2))^2 := by ring
    refine ⟨(div_le_div_iff₀ (sq_pos_of_pos den) d).mpr (by
      nlinarith only [gap,sq_nonneg (k*t-(k^2-2))]),?_⟩
    rw [show F t=k^2/(4*(k^2-1)) ↔ _ from div_eq_div_iff (sq_pos_of_pos den).ne' d.ne']
    constructor
    · intro e; have zero : (k*t-(k^2-2))^2=0 := by nlinarith only [gap,e]
      field_simp [pk.ne']; nlinarith only [sq_eq_zero_iff.mp zero]
    · intro e; field_simp [pk.ne'] at e
      have zero : k*t-(k^2-2)=0 := by linarith only [e]
      rw [zero] at gap; nlinarith only [gap]
  have all x : C x≤ -1+a^2*H ∧ (C x= -1+a^2*H ↔ cosh (a*x)=z) := by
    rw [curv]; obtain ⟨b,e⟩ := peak _ (one_le_cosh _)
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg a)],by
      rw [add_right_inj,mul_right_inj' (sq_pos_of_pos pa).ne',e]⟩
  have zv : 1<z := by
    have d := mul_pos (sub_pos.mpr big) (show 0<k+1 by positivity)
    have e : 2/k<k-1 := (div_lt_iff₀ pk).mpr (by nlinarith only [d]); dsimp only [z]; linarith
  let v := sqrt (z^2-1); have pz : 0<z := by linarith only [zv]
  have sq : v^2=z^2-1 := sq_sqrt (by nlinarith only [zv,sq_nonneg (z-1)])
  let j := log (z+v); have den : 0<z+v := add_pos_of_pos_of_nonneg pz (sqrt_nonneg _)
  have hj : cosh j=z := by rw [cosh_eq,exp_neg,exp_log den]; field_simp; nlinarith only [sq]
  have atPeak := (all (j/a)).2.mpr (by rw [show a*(j/a)=j by field_simp,hj])
  exact ⟨zv,all,⟨_,atPeak⟩,⟨fun h => by linarith only [h (j/a),atPeak],
    fun h x => by linarith only [(all x).1,h]⟩⟩

end MathlibExt.Probability
