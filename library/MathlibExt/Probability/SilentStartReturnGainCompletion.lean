/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A silent starting state in a refresh audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan analyzes a walk through repeated transitions. The return data here suppress
one starting state and hide the scale of all two-step excesses.
-/

@[expose] public section
namespace MathlibExt.Probability.SilentStartReturnGainCompletion

/-- **Normalized restart mass at a common scale for three inferred return loads.**
In a three-site Markov refresh chain with a common restart law, consider a site $i$
with positive redraw probability. Let $e_i$ be its measured one-step escape chance,
and write $x_i$ for its redraw probability times its restart mass. The redraw chance is
$e_i+x_i$ and the mass is $x_i/(e_i+x_i)$. The two-step self-return excess
above the one-step diagonal squared is $x_i$ times the sum of the other two
loads. If all three loads and the common gain are positive, pair-excursion weights $u,v,w$
read at that gain give the three shape coordinates $uv,uw,vw$, up to a single unknown
positive multiplier.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan iterates transition probabilities of a walk. This register forgets the
absolute gain of excursions that leave and return. -/
noncomputable def total (a b c u v w s : ℝ) :=
  s*(u*v)/(a+s*(u*v))+s*(u*w)/(b+s*(u*w))+s*(v*w)/(c+s*(v*w))

/-- **The largest physical scale tests one missing self-return excess.**
All three one-step escape chances $a,b,c$ lie strictly between zero and one.
Parameterize a proposed completion by positive pair weights $u,v,w$: the
observed excesses are $u+v,u+w$ and the proposed silent reading is $v+w$.
All excesses are in a single uncalibrated unit. The proposal is possible with
positive loads, positive gain, redraw chances at most one and a normalized
restart law exactly when total mass at the smallest of the three scale caps
is at least one. For three half-escape sites the same observed pair $(2,2)$
admits a third excess of two but not of seven halves, even though each
candidate satisfies the strict triangle inequalities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan describes successive random transitions. Here two-step self-return data
from one start are missing, and a gain shared across all starts must also be fitted. -/
theorem silent (a b c u v w : ℝ) (esc : a ∈ Set.Ioo (0 : ℝ) 1 ∧ b ∈ Set.Ioo (0 : ℝ) 1 ∧ c ∈
    Set.Ioo (0 : ℝ) 1)
    (pos : 0 < u ∧ 0 < v ∧ 0 < w) :
    let cap := fun a b c u v w : ℝ ↦ min ((1-a)/(u*v)) (min ((1-b)/(u*w)) ((1-c)/(v*w)))
    ((∃ x y z g : ℝ,0<x ∧ 0<y ∧ 0<z ∧ 0<g ∧ a+x≤1 ∧ b+y≤1 ∧ c+z≤1 ∧
       x/(a+x)+y/(b+y)+z/(c+z)=1 ∧ g*x*(y+z)=u+v ∧ g*y*(x+z)=u+w ∧ g*z*(x+y)=v+w) ↔
      1≤total a b c u v w (cap a b c u v w)) ∧
      (1≤total (1/2) (1/2) (1/2) 1 1 1 (cap (1/2) (1/2) (1/2) 1 1 1) ∧
       total (1/2) (1/2) (1/2) (1/4) (7/4) (7/4) (cap (1/2) (1/2) (1/2) (1/4) (7/4) (7/4))<1) := by
  intro cap; refine ⟨?_,by norm_num [cap,total]⟩; let T := cap a b c u v w
  obtain ⟨pa,pb,pc⟩ := esc; obtain ⟨pu,pv,pw⟩ := pos
  have uv := mul_pos pu pv; have uw := mul_pos pu pw; have vw := mul_pos pv pw
  have pT : 0<T := lt_min (div_pos (sub_pos.mpr pa.2) uv) (lt_min (div_pos (sub_pos.mpr pb.2)
      uw) (div_pos (sub_pos.mpr pc.2) vw))
  have limit (s : ℝ) : s≤T ↔ a+s*(u*v)≤1 ∧ b+s*(u*w)≤1 ∧ c+s*(v*w)≤1 := by
    dsimp [T,cap]
    rw [le_min_iff,le_min_iff,le_div_iff₀ uv,le_div_iff₀ uw,le_div_iff₀ vw]
    constructor <;> rintro ⟨e,f,g⟩ <;> refine ⟨by linarith,by linarith,by linarith⟩
  have term (d t s S : ℝ) (pd : 0<d) (pt : 0<t) (lo : 0≤s) (hi : s≤S) : s*t/(d+s*t)≤S*t/(d+S*t)
      := by
    have p := mul_nonneg lo pt.le; have q := mul_nonneg (lo.trans hi) pt.le
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [mul_nonneg (mul_pos pd pt).le (sub_nonneg.mpr hi)]
  constructor
  · rintro ⟨x,y,z,g,px,py,pz,pg,cx,cy,cz,norm,A,B,C⟩
    have U : g*x*y=u := by linear_combination (A+B-C)/2
    have V : g*x*z=v := by linear_combination (A+C-B)/2
    have W : g*y*z=w := by linear_combination (B+C-A)/2
    let s := x/(u*v); have ps : 0<s := div_pos px uv
    have X : s*(u*v)=x := div_mul_cancel₀ _ uv.ne'
    have Y : s*(u*w)=y := by dsimp [s]; field_simp [pu.ne',pv.ne']; linear_combination y*V-x*W
    have Z : s*(v*w)=z := by dsimp [s]; field_simp [pu.ne',pv.ne']; linear_combination z*U-x*W
    have capOK := (limit s).mpr (by rw [X,Y,Z]; exact ⟨cx,cy,cz⟩)
    have fixed : total a b c u v w s=1 := by dsimp only [total]; rwa [X,Y,Z]
    change 1≤total a b c u v w T; rw [←fixed]; unfold total
    exact add_le_add (add_le_add (term _ _ _ _ pa.1 uv ps.le capOK) (term _ _ _ _ pb.1 uw ps.le
        capOK)) (term _ _ _ _ pc.1 vw ps.le capOK)
  · intro h; have ct : ContinuousOn (total a b c u v w) (Set.Icc 0 T) := by
      intro s hs; apply ContinuousAt.continuousWithinAt
      have a0 := add_pos_of_pos_of_nonneg pa.1 (mul_nonneg hs.1 uv.le)
      have b0 := add_pos_of_pos_of_nonneg pb.1 (mul_nonneg hs.1 uw.le)
      have c0 := add_pos_of_pos_of_nonneg pc.1 (mul_nonneg hs.1 vw.le)
      unfold total; fun_prop (disch := first | exact a0.ne' | exact b0.ne' | exact c0.ne')
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc pT.le ct (show (1:ℝ)∈Set.Icc (total a b c u v w
        0) _ from ⟨by norm_num [total],h⟩)
    have ps : 0<s := lt_of_le_of_ne hs.1 (fun e ↦ by rw [←e] at eq; norm_num [total] at eq)
    have g : 0<s^2*u*v*w := by positivity
    obtain ⟨x,y,z⟩ := (limit s).mp hs.2
    refine ⟨s*(u*v),s*(u*w),s*(v*w),1/(s^2*u*v*w),mul_pos ps uv,mul_pos ps uw,mul_pos ps
        vw,one_div_pos.mpr g,x,y,z,eq,?_,?_,?_⟩ <;> field_simp [ps.ne',pu.ne',pv.ne',pw.ne']

end MathlibExt.Probability.SilentStartReturnGainCompletion
