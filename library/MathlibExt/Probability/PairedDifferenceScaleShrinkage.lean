/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Oracle shrinkage of paired scale estimates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle-average estimation, p. 24; §3.5.4, sample variances, pp. 68–69. Vadhan studies
averages and uses pair moments to obtain error bounds. The squared-difference variance target and
fourth-moment shrinkage calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedDifferenceScaleShrinkage
open Finset
variable {I : Type*} [Fintype I]

/-- **Variance probe from two independent reads.** Half the squared difference
between the two oracle scores estimates a central moment without subtracting an
estimated mean. The identities are invariant under shifting both scores.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle-average estimation, p. 24; §3.5.4, sample variances, pp. 68–69. Vadhan studies the
average of a finite oracle. Here paired score differences supply observations of its variance. -/
noncomputable def probe (f : I → ℝ) (i j : I) := (f i-f j)^2/2

/-- **Squared risk of a scaled panel average.** For a nonempty finite panel of
probes with common mean $v$, common centered second moment $V$ and zero pair covariances,
scaling their average by $t$ gives squared risk $t^2 V/m+((t-1)v)^2$ for target $v$.
The outer finite sampling law is normalized; given the stated common moments, pairwise
independence implies zero cross-covariances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle-average estimation, p. 24; §3.5.4, sample variances, pp. 68–69. Vadhan expands
variance into pair moments. This identity includes the bias from scaling the paired-probe
average. -/
theorem panelRisk {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] (p : I → ℝ)
    (unit : (∑ i, p i) = 1) (z : I → J → ℝ) (v V t : ℝ)
    (mean : ∀ j, (∑ i, p i * (z i j - v)) = 0)
    (cov : ∀ j k, (∑ i, p i * ((z i j - v) * (z i k - v))) = if j = k then V else 0) :
    let m : ℝ := Fintype.card J
    (∑ i,p i*(t*((∑ j,z i j)/m)-v)^2)=t^2*(V/m)+((t-1)*v)^2 := by
  intro m; have mp : m≠0 := by dsimp [m]; positivity
  let D := fun i ↦ ∑ j,(z i j-v)
  have zero : (∑ i,p i*D i)=0 := by
    dsimp only [D]; simp_rw [mul_sum]; rw [sum_comm]; simp_rw [mean]; simp
  have sqd : (∑ i,p i*(D i)^2)=m*V := by
    dsimp only [D]; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]
    calc _ = ∑ j : J,∑ k : J,(if j=k then V else 0) := by
           apply sum_congr rfl; intro j _; rw [sum_comm]; simp_rw [cov]
         _ = _ := by simp [m]
  have sum i : (∑ j,z i j)=D i+m*v := by dsimp [D,m]; simp [sum_sub_distrib]
  have cell i : p i*(t*((∑ j,z i j)/m)-v)^2=(t/m)^2*(p i*(D i)^2)+
      (2*(t/m)*(t-1)*v)*(p i*D i)+((t-1)*v)^2*p i := by rw [sum]; field_simp [mp]; ring
  simp_rw [cell,sum_add_distrib,← mul_sum,sqd,zero,unit]; field_simp [mp]; ring

/-- **Optimal scaling of an average of squared-difference probes.** For a finite
law of unit mass and positive variance $v$, let $h$ be the fourth central moment. A
probe on two independent draws from this law has mean $v$ and variance $(h+v^2)/2$. For
$m>0$ probes, all with the law of that probe and with zero cross-covariances, `panelRisk`
gives their average the variance $r=(h+v^2)/(2m)$. Among all multiples of that average the
unique smallest squared error for estimating $v$ uses multiplier $v^2/(v^2+r)$. It is an
oracle rule: no claim is made that the required moments can be learned from the same
observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle-average estimation, p. 24; §3.5.4, sample variances, pp. 68–69. Vadhan derives
second moments for sampled averages. The fourth-moment noise of a paired variance probe and its
exact shrinkage penalty are proved here. -/
theorem calibration (p f : I → ℝ) (nn : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) :
    let E := fun g : I → ℝ ↦ ∑ i,p i*g i; let g := fun i ↦ f i-E f
    let v := E (fun i ↦ (g i)^2); let h := E (fun i ↦ (g i)^4)
    let V := (h+v^2)/2; let Q := fun F : I → I → ℝ ↦ E (fun i ↦ E (F i))
    Q (probe f)=v ∧ Q (fun i j ↦ (probe f i j-v)^2)=V ∧
      ∀ m : ℕ,0<m → 0<v → let r := V/(m:ℝ); let a := v^2/(v^2+r)
        let risk := fun (t : ℝ) ↦ t^2*r+((t-1)*v)^2
        risk a=v^2*r/(v^2+r) ∧ (∀ t,risk t=risk a+(v^2+r)*(t-a)^2) ∧
          ∀ t,risk t≤risk a ↔ t=a := by
  intro E g v h V Q
  have zero : E g=0 := by dsimp only [E,g]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul,unit]; ring
  have map (u w : I → ℝ) : Q (fun i j ↦ u i*w j)=E u*E w := by
    dsimp only [Q,E]; have cell i j : p j*(u i*w j)=u i*(p j*w j) := by ring
    simp_rw [cell,← mul_sum]; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
  have plus (u w : I → I → ℝ) : Q (fun i j ↦ u i j+w i j)=Q u+Q w := by
    dsimp [Q,E]; simp only [mul_add,sum_add_distrib]
  have scale (t : ℝ) (u : I → I → ℝ) : Q (fun i j ↦ t*u i j)=t*Q u := by
    dsimp [Q,E]; simp_rw [mul_left_comm (p _) t,← mul_sum,mul_left_comm (p _) t,← mul_sum]
  have eone : E (fun _ ↦ 1)=1 := by simpa [E] using unit
  have split i j : probe f i j=(1/2)*((g i)^2*1+1*(g j)^2+(-2)*(g i*g j)) := by
    dsimp [probe,g]; ring
  have mean : Q (probe f)=v := by
    rw [show probe f=_ from funext (fun i ↦ funext (split i))]
    rw [scale (1/2),plus,plus,scale (-2),map,map,map,eone,zero]; dsimp [v]; ring
  have quart i j : (probe f i j)^2=(1/4)*((g i)^4*1+1*(g j)^4+6*((g i)^2*(g j)^2)+
      (-4)*((g i)^3*g j)+(-4)*(g i*(g j)^3)) := by rw [split]; ring
  have second : Q (fun i j ↦ (probe f i j)^2)=(h+3*v^2)/2 := by
    simp_rw [quart]; rw [scale (1/4),plus,plus,plus,plus,scale 6,scale (-4),scale (-4),
      map,map,map,map,map,eone,zero]
    dsimp [v,h]; ring
  have center : Q (fun i j ↦ (probe f i j-v)^2)=V := by
    have each i j : (probe f i j-v)^2=(probe f i j)^2+(-2*v)*probe f i j+v^2*(1*1) := by ring
    simp_rw [each]; rw [plus,plus,scale (-2*v),scale (v^2),map,eone,mean,second]; dsimp [V]; ring
  refine ⟨mean,center,?_⟩; intro m pm pv r a risk
  have hn : 0≤h := sum_nonneg fun i _ ↦ mul_nonneg (nn i) (by positivity)
  have rn : 0≤r := div_nonneg (by dsimp [V]; positivity) (by positivity)
  have pd : 0<v^2+r := add_pos_of_pos_of_nonneg (sq_pos_of_pos pv) rn
  have low : risk a=v^2*r/(v^2+r) := by dsimp [risk,a]; field_simp [pd.ne']; ring
  have gap t : risk t=risk a+(v^2+r)*(t-a)^2 := by
    rw [low]; dsimp only [risk,a]; field_simp [pd.ne']; ring
  refine ⟨low,gap,?_⟩; intro t; rw [gap]; constructor
  · intro h; by_contra ne; linarith [mul_pos pd (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  · rintro rfl; simp

end MathlibExt.Probability.PairedDifferenceScaleShrinkage
