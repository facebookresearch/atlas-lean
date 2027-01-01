/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Selective testing in an exponential race with swapped rates.**
With equal prior chances the two independent clocks have rates $a>b>0$ in one order or the
other. Predict that the earlier clock is the faster one when the absolute lead exceeds a
cutoff $c\ge 0$; otherwise abstain. Correct and incorrect retained masses are $ae^{-bc}/(a+b)$ and
$be^{-ac}/(a+b)$. For unit error loss and abstention price $0<r<1/2$ the unique optimal
cutoff is $c=\log((1-r)/r)/(a-b)$. Conditional error given the exact lead $d$ falls below
the price exactly for $d>c$, not merely on average over retained races.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing between exponential laws with
distinct rates. Given the lead densities, we prove the posterior threshold, tail integrals
and risk minimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem swapped_exponential_selective_risk (a b r : ℝ) (bp : 0 < b) (ba : b < a)
    (rr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    let K := a*b/(a+b); let G := fun c => a*exp (-b*c)/(a+b)
    let E := fun c => b*exp (-a*c)/(a+b)
    let Q := fun c => E c+r*(1-G c-E c)
    let p := fun d : ℝ => exp (-a*d)/(exp (-a*d)+exp (-b*d))
    let h := log ((1-r)/r)/(a-b)
    0<h ∧ (∀ d,p d<r ↔ h<d) ∧ ∀ c≥0,
      (∫ d in Ioi c,K*exp (-b*d))=G c ∧ (∫ d in Ioi c,K*exp (-a*d))=E c ∧
        Q h≤Q c ∧ (Q c=Q h ↔ c=h) := by
  intro K G E Q p h; have ap := bp.trans ba; have rp := rr.1
  have rp' : 0<1-r := by linarith only [rr.2]
  have dpos := sub_pos.mpr ba
  have hp : 0<h := div_pos (log_pos ((one_lt_div rp).mpr (by linarith only [rr.2]))) dpos
  have odds d : exp (-b*d)=exp (-a*d)*exp ((a-b)*d) := by rw [←exp_add]; congr 1; ring
  have threshold d : h<d ↔ 1-r<r*exp ((a-b)*d) := by
    dsimp only [h]
    rw [div_lt_iff₀ dpos,←exp_lt_exp,exp_log (div_pos rp' rp),mul_comm d,div_lt_iff₀ rp]
    rw [mul_comm r]
  have rev d : d<h ↔ r*exp ((a-b)*d)<1-r := by
    dsimp only [h]
    rw [lt_div_iff₀ dpos,←exp_lt_exp,exp_log (div_pos rp' rp),mul_comm d,lt_div_iff₀ rp]
    rw [mul_comm r]
  have post d : p d<r ↔ h<d := by
    dsimp only [p]; rw [div_lt_iff₀ (add_pos (exp_pos _) (exp_pos _)),threshold,odds]
    constructor <;> intro z
    · apply (mul_lt_mul_iff_right₀ (exp_pos (-a*d))).mp; linarith only [z]
    · nlinarith only [mul_lt_mul_of_pos_left z (exp_pos (-a*d))]
  have kd : 0<K := div_pos (mul_pos ap bp) (add_pos ap bp)
  have derivQ c : HasDerivAt Q (K*exp (-a*c)*(r*exp ((a-b)*c)-(1-r))) c := by
    have der k : HasDerivAt (fun x : ℝ => exp (-k*x)) (exp (-k*c)*(-k)) c := by
      convert (((hasDerivAt_id c).const_mul (-k)).exp) using 1 <;> simp
    have dg := (((der b).const_mul a).div_const (a+b))
    have de := (((der a).const_mul b).div_const (a+b))
    convert de.add (((dg.const_sub 1).sub de).const_mul r) using 1; dsimp only [K]; rw [odds]; ring
  have dec : StrictAntiOn Q (Iic h) := strictAntiOn_of_deriv_neg (convex_Iic _)
    (fun x _ => (derivQ x).continuousAt.continuousWithinAt) (by
      rw [interior_Iic]; intro x hx; rw [(derivQ x).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos kd (exp_pos _)) (sub_neg.mpr ((rev x).mp hx)))
  have inc : StrictMonoOn Q (Ici h) := strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (derivQ x).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro x hx; rw [(derivQ x).deriv]
      exact mul_pos (mul_pos kd (exp_pos _)) (sub_pos.mpr ((threshold x).mp hx)))
  refine ⟨hp,post,?_⟩; intro c _
  have tail k (kp : 0<k) : (∫ d in Ioi c,K*exp (-k*d))=K*exp (-k*c)/k := by
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr kp)]; ring
  refine ⟨?_,?_,?_⟩
  · rw [tail _ bp]; dsimp only [K,G]; field_simp
  · rw [tail _ ap]; dsimp only [K,E]; field_simp
  · rcases lt_trichotomy c h with l|e|g
    · have z := dec (show c∈Iic h from l.le) (show h∈Iic h from le_rfl) l
      exact ⟨z.le,iff_of_false z.ne' l.ne⟩
    · subst c; simp
    · have z := inc (show h∈Ici h from le_rfl) (show c∈Ici h from g.le) g
      exact ⟨z.le,iff_of_false z.ne' g.ne'⟩

end InformationTheory
