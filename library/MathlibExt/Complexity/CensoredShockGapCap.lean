/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Conditional inter-finish gaps cap the unrecorded tie mass in a common-shock race.**
Two independent exponential private clocks have positive unequal rates $a<b$; an
independent common exponential clock of positive rate $c$ ends both. Put $s=a+b$,
$x=(b-a)/(a+b)$ and $d=1+2c/s$, so that $1<d$ and $0<x<1$. After dropping simultaneous
finishes, the remaining gap $Z$ is a two-exponential mixture. Fix its mean $M>0$ and
$E=\mathbb E[Z^2]/(2M^2)-1$ with $0<E<1/8$. Then $E$ determines the sharp cap
$(D-1)/(D+1)$, $D=(\sqrt{1+1/E}-1)/2$, on the tie probability, but there is no positive
lower bound. At the cap, which is attained, the relative private-rate imbalance $x$ is
uniquely determined.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite mixtures of outcomes. The
common-shock tie bound from censored inter-finish gaps is proved here. -/
theorem censored_shock_gap_cap (M E : ℝ) (mean : 0 < M) (shape : E ∈ Ioo (0 : ℝ) (1 / 8)) :
    let A := fun s d x : ℝ => 2*(d+x^2)/(s*(d^2-x^2))
    let Y := fun d x : ℝ => x^2/(d+x^2)
    let V := fun d x : ℝ => (Y d x)*(1-(1+d)*Y d x)/d
    let cap := (sqrt (1+1/E)-1)/2
    (∀ t : ℝ,(∃ s d x : ℝ,0<s ∧ 1<d ∧ x∈Ioo (0:ℝ) 1 ∧ (d-1)/(d+1)=t ∧
      A s d x=M ∧ V d x=E) ↔ t∈Ioc (0:ℝ) ((cap-1)/(cap+1))) ∧
      ∀ x∈Ioo (0:ℝ) 1,V cap x=E → x^2=cap/(2*cap+1) := by
  intro A Y V cap; have ec := shape.1; have ecap := shape.2
  have rad : (sqrt (1+1/E))^2=1+1/E := sq_sqrt (by positivity)
  have root : 4*E*cap*(cap+1)=1 := by
    dsimp only [cap]; field_simp [ec.ne'] at rad ⊢; nlinarith only [rad]
  have pc : 0<cap := by
    dsimp only [cap]; have p := one_div_pos.mpr ec
    have h := (sqrt_lt_sqrt (by norm_num : 0≤(1:ℝ)) (show (1:ℝ)<1+1/E by linarith only [p]))
    rw [sqrt_one] at h
    linarith only [h]
  have large : 1<cap := by
    by_contra! no
    nlinarith only [root,ecap,mul_nonneg ec.le
      (mul_nonneg (sub_nonneg.mpr no) (show 0≤cap+2 by linarith only [pc]))]
  have key d x (pd : 0<d) (fit : V d x=E) :
      (2*(d+1)*Y d x-1)^2=1-4*E*d*(d+1) := by
    have h := (div_eq_iff pd.ne').mp fit
    linear_combination -4*(d+1)*h
  refine ⟨?_,?_⟩
  · intro t; constructor
    · rintro ⟨s,d,x,_,big,_,rfl,_,fit⟩; have pd := zero_lt_one.trans big
      have h := key _ _ pd fit
      have upper : d≤cap := by
        by_contra! no; nlinarith only [h,sq_nonneg (2*(d+1)*Y d x-1),root,
          mul_pos ec (mul_pos (sub_pos.mpr no) (show 0<d+cap+1 by linarith only [pd,pc]))]
      refine ⟨div_pos (sub_pos.mpr big) (by positivity),?_⟩
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith only [upper]
    · intro ht; have tl : t<1 := ht.2.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
      let d := (1+t)/(1-t)
      have dt : 1<d := (one_lt_div (sub_pos.mpr tl)).mpr (by linarith only [ht.1])
      have pd := zero_lt_one.trans dt
      have le : d≤cap := (div_le_iff₀ (sub_pos.mpr tl)).mpr (by
        have u := (le_div_iff₀ (by positivity : 0<cap+1)).mp ht.2; linarith only [u])
      have disc : 0≤1-4*E*d*(d+1) := by
        nlinarith only [root,mul_nonneg ec.le
          (mul_nonneg (sub_nonneg.mpr le) (show 0≤d+cap+1 by linarith only [pd,pc]))]
      let v := sqrt (1-4*E*d*(d+1)); have sq : v^2=1-4*E*d*(d+1) := sq_sqrt disc
      have pv : 0≤v := sqrt_nonneg _
      have vl : v<1 := by
        nlinarith only [pv,sq,mul_pos ec (mul_pos pd (show 0<d+1 by positivity)),sq_nonneg (v-1)]
      let y := (1-v)/(2*(1+d)); have py : 0<y := div_pos (sub_pos.mpr vl) (by positivity)
      have yl : y<1/(1+d) := by
        dsimp only [y]; apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [pv,pd,mul_nonneg pv pd.le]
      have y1 := yl.trans ((div_lt_one (by positivity)).mpr (by linarith only [pd]))
      let x := sqrt (d*y/(1-y))
      have px : 0<x := sqrt_pos.mpr (div_pos (mul_pos pd py) (sub_pos.mpr y1))
      have xx : x^2=d*y/(1-y) := sq_sqrt (div_nonneg (mul_pos pd py).le (sub_pos.mpr y1).le)
      have xl : x<1 := by
        apply (sq_lt_sq₀ px.le (by norm_num : (0:ℝ)≤1)).mp; rw [xx,one_pow]
        apply (div_lt_one (sub_pos.mpr y1)).mpr
        have u := (lt_div_iff₀ (by positivity : 0<1+d)).mp yl; linarith only [u]
      have yx : Y d x=y := by
        apply (div_eq_iff (show d+x^2≠0 by positivity)).mpr
        have u := (eq_div_iff (sub_pos.mpr y1).ne').mp xx; nlinarith only [u]
      let s := 2*(d+x^2)/(M*(d^2-x^2))
      have diff : 0<d^2-x^2 := by
        nlinarith only [mul_pos (show 0<d-x by linarith only [dt,xl]) (add_pos pd px)]
      have ps : 0<s := div_pos (by positivity) (mul_pos mean diff)
      refine ⟨s,d,x,ps,dt,⟨px,xl⟩,?_,?_,?_⟩
      · dsimp only [d]; field_simp [(sub_pos.mpr tl).ne']; ring
      · dsimp only [A,s]; field_simp [mean.ne',diff.ne']
      · dsimp only [V]; rw [yx]; dsimp only [y]; field_simp; linear_combination -sq
  · intro x hx fit; have eq := key cap x pc fit; rw [root,sub_self] at eq
    have one := sq_eq_zero_iff.mp eq; dsimp only [Y] at one
    have denom : 0<cap+x^2 := by positivity
    field_simp [denom.ne'] at one; apply (eq_div_iff (show 2*cap+1≠0 by positivity)).mpr
    linarith only [one]

end MathlibExt.Probability
