/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A matched magnitude threshold retains the location score of a folded Laplace reading.**
For a unit-scale Laplace reading at positive location $t$, keep its absolute value. Below
$t$ the folded density is $e^{-t}\cosh x$ and above $t$ it is $e^{-x}\cosh t$. Their local
location scores are $-1$ and $\sinh(t)/\cosh(t)$, respectively. The full information is
$\sinh(t)/\cosh(t)$. For a threshold bit at $c>0$ the information is the squared lower-cell
score mass divided by the product of the two cell probabilities. This equals the full
information exactly at $c=t$ and is strictly smaller for every other threshold.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 479 (a Laplace-amplitude model) and p. 575 (Fisher information).
Proved here: the optimal magnitude threshold and its exact information retention.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_laplace_local_threshold (t : ℝ) (ht : 0 < t) :
    let P := fun c : ℝ => if c≤t then exp (-t)*sinh c else 1-exp (-c)*cosh t
    let u := sinh t/cosh t
    let D := fun c : ℝ => if c≤t then -P c else -(1-P c)*u
    let J := fun c : ℝ => (D c)^2/(P c*(1-P c))
    (∀ x : ℝ,HasDerivAt (fun z : ℝ => exp (-z)*cosh x) (-exp (-t)*cosh x) t ∧
      HasDerivAt (fun z : ℝ => exp (-x)*cosh z) (exp (-x)*cosh t*u) t) ∧
      P t+(1-P t)*u^2=u ∧ J t=u ∧ ∀ c>0,J c≤u ∧ (J c=u ↔ c=t) := by
  intro P u D J
  have hp := exp_pos (-t); have sh := sinh_pos_iff.mpr ht; have ch := cosh_pos t
  have pt : P t=exp (-t)*sinh t := by simp [P]
  have unit : exp (-t)*sinh t+exp (-t)*cosh t=1 := by
    rw [←mul_add,show sinh t+cosh t=exp t by rw [Real.sinh_eq,Real.cosh_eq]; ring,←exp_add]; simp
  have qt : 1-P t=exp (-t)*cosh t := by linarith only [pt,unit]
  have pos : 0<P t := pt ▸ mul_pos hp sh
  have neg : 0<1-P t := qt ▸ mul_pos hp ch
  have up : 0<u := div_pos sh ch
  have key : P t=(1-P t)*u := by rw [qt,pt]; dsimp only [u]; field_simp
  have all : P t+(1-P t)*u^2=u := by linear_combination (1-u)*key
  have eq : J t=u := by
    dsimp only [J,D]; simp only [le_refl,ite_true]
    rw [div_eq_iff (mul_pos pos neg).ne']
    nlinarith only [congrArg (P t*·) key]
  refine ⟨fun x => ⟨?_,?_⟩,all,eq,?_⟩
  · simpa using ((hasDerivAt_id t).neg.exp.mul_const (cosh x))
  · convert (hasDerivAt_cosh t).const_mul (exp (-x)) using 1; dsimp only [u]; field_simp
  · intro c hc; rcases lt_trichotomy c t with below|atT|above
    · have pc : P c=exp (-t)*sinh c := by simp [P,below.le]
      have cp : 0<P c := pc ▸ mul_pos hp (sinh_pos_iff.mpr hc)
      have lt : P c<P t := by rw [pc,pt]; exact mul_lt_mul_of_pos_left (sinh_strictMono below) hp
      have qc : 0<1-P c := by linarith only [neg,lt]
      have j : J c=P c/(1-P c) := by dsimp only [J,D]; simp only [below.le,ite_true]; field_simp
      have strict : J c<u := by
        rw [j,div_lt_iff₀ qc]; nlinarith only [lt,key,mul_pos up (sub_pos.mpr lt)]
      exact ⟨strict.le,iff_of_false strict.ne below.ne⟩
    · subst c; simp [eq]
    · have pc : P c=1-exp (-c)*cosh t := by simp [P,above.not_ge]
      have qc : 0<1-P c := by rw [pc,sub_sub_cancel]; positivity
      have lt : P t<P c := by
        have l := mul_lt_mul_of_pos_right (exp_lt_exp.mpr (neg_lt_neg above)) ch
        linarith only [pc,qt,l]
      have cp := pos.trans lt
      have j : J c=(1-P c)*u^2/P c := by
        dsimp only [J,D]; simp only [above.not_ge,ite_false]; field_simp
      have strict : J c<u := by
        rw [j,div_lt_iff₀ cp]; nlinarith only [congrArg (u*·) key,
          mul_pos up (sub_pos.mpr lt),mul_pos (sq_pos_of_pos up) (sub_pos.mpr lt)]
      exact ⟨strict.le,iff_of_false strict.ne above.ne.symm⟩

end InformationTheory
