/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Unknown positive correlation shifts the minimax budget for Gaussian polarization.**
Use two independent samples, each of iid centered Gaussian pairs $(X,Y)$, with sample counts
relaxed to $pN$ and $(1-p)N$ for $N>0$. Estimate covariance by subtracting the sample second
moments of $X+tY$ and $X-tY$ and dividing by $4t$. The pair has known positive standard
deviations $a,b$. Its correlation is only known to be in $[0,h]$, with $0<h<1$. Send a
budget fraction $p$ to the plus measurement. Among loadings $t>0$ and allocations
$0<p<1$, the unique minimax design is $t=a/b$, $p=(2+h)/4$.
In units of $a^2b^2/(2N)$ for total continuous budget $N$, its worst variance
is $16/(4-h^2)$, attained at both possible correlation endpoints, not just at $h$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, poses a Gaussian covariance-estimation question.
Proved here: joint loading and sampling allocation for the one-sided correlation interval.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unsigned_covariance_polarization_budget (a b h : ℝ) (ap : 0 < a) (bp : 0 < b)
    (hi : h ∈ Ioo (0 : ℝ) 1) :
    let z := fun t : ℝ => (a^2+(b*t)^2)/(2*t*a*b)
    let V := fun t p r : ℝ => (z t+r)^2/p+(z t-r)^2/(1-p)
    let T := a/b; let P := (2+h)/4; let M := 16/(4-h^2)
    V T P 0=M ∧ V T P h=M ∧ ∀ t>0,∀ p∈Ioo (0:ℝ) 1,
      (∀ r∈Icc (0:ℝ) h,V t p r≤M) ↔ t=T ∧ p=P := by
  intro z V T P M
  have pp : 0<P := by dsimp only [P]; linarith only [hi.1]
  have pc : 0<1-P := by dsimp only [P]; linarith only [hi.2]
  have den : 0<4-h^2 := by
    nlinarith only [mul_pos (by linarith only [hi.2] : 0<2-h) (by linarith only [hi.1] : 0<2+h)]
  have zt : z T=1 := by dsimp only [z,T]; field_simp; ring
  have hl : 0<2-h := by linarith only [hi.2]
  have hr : 0<2+h := by linarith only [hi.1]
  have bound r : (M-V T P r)*(4-h^2)=16*r*(h-r) := by
    dsimp only [V]; rw [zt,show 1-P=(2-h)/4 by dsimp only [P]; ring]
    dsimp only [M,P]; field_simp [hl.ne',hr.ne',den.ne']; ring
  have a₀ : V T P 0=M := by
    have e := bound 0; rw [mul_zero,zero_mul,mul_eq_zero] at e
    exact (sub_eq_zero.mp (e.resolve_right den.ne')).symm
  have a₁ : V T P h=M := by
    have e := bound h; rw [sub_self,mul_zero,mul_eq_zero] at e
    exact (sub_eq_zero.mp (e.resolve_right den.ne')).symm
  have lower t (tp : 0<t) : 1≤z t := by
    dsimp only [z]; apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (a-b*t)]
  have small t p r (tp : 0<t) (pi : p∈Ioo (0:ℝ) 1) (ri : r∈Icc (0:ℝ) h) : V T p r≤V t p r := by
    dsimp only [V]; rw [zt]; have m := lower t tp
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ pi.1.le
      exact (sq_le_sq₀ (by linarith only [ri.1]) (by linarith only [ri.1,m])).mpr
        (by linarith only [m])
    · apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr pi.2.le)
      exact (sq_le_sq₀ (by linarith only [ri.2,hi.2]) (by linarith only [ri.2,hi.2,m])).mpr
        (by linarith only [m])
  refine ⟨a₀,a₁,?_⟩; intro t tp p pi; constructor
  · intro all; have i₀ : (0:ℝ)∈Icc 0 h := ⟨le_rfl,hi.1.le⟩
    have i₁ : h∈Icc (0:ℝ) h := ⟨hi.1.le,le_rfl⟩
    have b₀ := (small _ _ _ tp pi i₀).trans (all 0 i₀)
    have b₁ := (small _ _ _ tp pi i₁).trans (all h i₁)
    have n := sub_pos.mpr pi.2
    have f : (V T p 0-M)*(p*(1-p))=(p-P)*(M*(p-P)+M*h/2) := by
      dsimp only [V]; rw [zt]; dsimp only [M,P]; field_simp [pi.1.ne',n.ne',den.ne']; ring
    have g : (V T p h-M)*(p*(1-p))=(p-P)*(M*(p-P)+M*h/2-4*h) := by
      dsimp only [V]; rw [zt]; dsimp only [M,P]; field_simp [pi.1.ne',n.ne',den.ne']; ring
    have mp : 0<M := div_pos (by norm_num) den
    have mc : M<8 := (div_lt_iff₀ den).mpr (by
      nlinarith only [mul_pos (sub_pos.mpr hi.2) (by linarith only [hi.1] : 0<1+h)])
    have eqp : p=P := by
      rcases lt_trichotomy p P with l|l|l
      · have bad := mul_pos_of_neg_of_neg (sub_neg.mpr l) (show M*(p-P)+M*h/2-4*h<0 by
          nlinarith only [mul_neg_of_pos_of_neg mp (sub_neg.mpr l),mul_pos hi.1 (sub_pos.mpr mc)])
        nlinarith only [bad,g,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b₁)
          (mul_pos pi.1 n).le]
      · exact l
      · have bad := mul_pos (sub_pos.mpr l) (show 0<M*(p-P)+M*h/2 by
          exact add_pos (mul_pos mp (sub_pos.mpr l)) (div_pos (mul_pos mp hi.1) (by norm_num)))
        nlinarith only [bad,f,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b₀)
          (mul_pos pi.1 n).le]
    refine ⟨?_,eqp⟩; have cut := all 0 i₀; rw [eqp,←a₀] at cut; dsimp only [V] at cut
    rw [zt,add_zero,add_zero,sub_zero,sub_zero] at cut
    have z1 : z t=1 := by
      have m := lower t tp; by_contra ne
      have v : (1:ℝ)^2<(z t)^2 := (sq_lt_sq₀ zero_le_one (zero_le_one.trans m)).mpr
        (lt_of_le_of_ne m (Ne.symm ne))
      exact (add_lt_add (div_lt_div_of_pos_right v pp) (div_lt_div_of_pos_right v pc)).not_ge cut
    dsimp only [z] at z1; have t0 := (div_eq_iff (by positivity)).mp z1
    have sq : (a-b*t)^2=0 := by linarith only [t0]
    apply (eq_div_iff bp.ne').mpr; linarith only [sub_eq_zero.mp (sq_eq_zero_iff.mp sq)]
  · rintro ⟨rfl,rfl⟩ r ri; apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left _ den
    rw [bound]; exact mul_nonneg (mul_nonneg (by norm_num) ri.1) (sub_nonneg.mpr ri.2)

end InformationTheory
