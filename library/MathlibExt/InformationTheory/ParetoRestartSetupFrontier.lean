/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Optimal restart time for a Pareto service law with setup cost.**
Transform a unit-uniform draw $U$ into a service time $1/\sqrt U-1$, whose survivor at $t$
is $(1+t)^{-2}$. A fresh attempt costs $c>0$ before service starts. At timeout $t>0$, mean
cost per completion is the capped mean service time plus setup, divided by success chance.
Restart beats the uncut mean $c+1$ exactly when $t>c$. The unique best timeout is
$c+\sqrt{c(c+2)}$; writing $b$ for this timeout, the excess cost at $t$ is $(t-b)^2/[2(1+b)t(t+2)]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, asks about upper tails of sums of independent
uniform draws. Only the uniform input is shared with the service model here.
Proved here: the timeout transition, unique optimizer and regret for this transformed service law.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pareto_restart_setup_frontier (c : ℝ) (cp : 0 < c) :
    let S := fun t : ℝ => 1/(1+t)^2
    let R := fun t : ℝ => (c+(∫ u in (0:ℝ)..t,S u))/(1-S t)
    let b := c+sqrt (c*(c+2)); let v := c+1-1/(2*(1+b))
    0<b ∧ R b=v ∧ ∀ t>0,(∫ u in (0:ℝ)..t,S u)=t/(1+t) ∧
      (R t<c+1 ↔ c<t) ∧ R t-v=(t-b)^2/(2*(1+b)*t*(t+2)) ∧
      (R b≤R t) ∧ (R b=R t ↔ t=b) := by
  intro S R b v
  have calcI t (tp : 0<t) : (∫ u in (0:ℝ)..t,S u)=t/(1+t) := by
    let F := fun x : ℝ => -(1/(1+x))
    have der x (hx : x∈uIcc 0 t) : HasDerivAt F (S x) x := by
      rw [uIcc_of_le tp.le] at hx; have nz : 1+x≠0 := by linarith only [hx.1]
      convert (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_add 1) nz).neg) using 1 <;>
        first | rfl | simp [S]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply ContinuousOn.intervalIntegrable; apply continuousOn_const.div (by fun_prop)
      intro x hx; rw [uIcc_of_le tp.le] at hx; exact pow_ne_zero 2 (by linarith only [hx.1]))]
    dsimp only [F]; norm_num; field_simp; ring
  have form t (tp : 0<t) : R t=(c+1)+(c-t)/(t*(t+2)) := by
    dsimp only [R]; rw [calcI t tp]; dsimp only [S]; have nz : (1+t)^2≠0 := by positivity
    have d : 1-1/(1+t)^2=t*(t+2)/(1+t)^2 := by field_simp; ring
    rw [d]; field_simp; ring
  have root := sq_sqrt (mul_pos cp (by linarith : 0<c+2)).le
  have bp : 0<b := add_pos cp (sqrt_pos.mpr (mul_pos cp (by linarith)))
  have bb : b^2-2*c*b-2*c=0 := by dsimp only [b]; nlinarith only [root]
  have gap t (tp : 0<t) : R t-v=(t-b)^2/(2*(1+b)*t*(t+2)) := by
    rw [form t tp]; dsimp only [v]; field_simp; linear_combination -bb
  have best : R b=v := by
    have e := gap b bp
    rw [sub_self,zero_pow (by decide : 2≠0),zero_div] at e
    exact sub_eq_zero.mp e
  refine ⟨bp,best,?_⟩; intro t tp
  have dz : 0<2*(1+b)*t*(t+2) := by positivity
  refine ⟨calcI _ tp,?_,gap _ tp,?_,?_⟩
  · rw [form _ tp]; have pos : 0<t*(t+2) := by positivity
    constructor <;> intro e
    · have z := (div_lt_iff₀ pos).mp (by linarith only [e] : (c-t)/(t*(t+2))<0)
      linarith only [z]
    · linarith only [div_neg_of_neg_of_pos (sub_neg.mpr e) pos]
  · rw [best]; exact sub_nonneg.mp ((gap t tp) ▸ div_nonneg (sq_nonneg _) dz.le)
  · constructor
    · intro e
      have z := gap t tp; rw [show R t=v from e ▸ best,sub_self] at z
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp z.symm).resolve_right dz.ne'))
    · rintro rfl; rfl

end InformationTheory
