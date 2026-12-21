/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Filter Finset Real
open scoped Topology

/-- **Local KL curvature of a geometric mixture.**
Given positive laws $p,q$ on a nonempty finite alphabet, put $L_x=\log(q_x/p_x)$ and let
$r_t$ have masses proportional to $p_x\exp(tL_x)$ for real $t$. If $Z(t)$ normalizes these
masses and $\psi=\log Z$, then $D(r_t\Vert p)=t\psi'(t)-\psi(t)$. This path starts at $p$
and reaches $q$ at one. Its divergence divided by $t^2$ tends, from either side of zero, to
one half the variance of $L$ under $p$. All information quantities use natural logarithms.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.25(a–b), pp. 335–336. The exercise asks for a
log-partition formula along a geometric interpolation and conditions for a second-order
expansion. The normalized finite positive-law path, its endpoints and its two-sided limit in
nats are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_kl_curvature {X : Type*} [Fintype X] [Nonempty X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let L := fun x => log (q x / p x)
    let w := fun t x => p x * exp (t * L x)
    let Z := fun t => ∑ x, w t x
    let R := fun t x => w t x / Z t
    let D := fun t => ∑ x, R t x * log (R t x / p x)
    let ψ := fun t => log (Z t)
    let m := ∑ x, p x * L x
    R 0 = p ∧ R 1 = q ∧ (∀ t, ∑ x, R t x = 1) ∧ (∀ t, D t = t * deriv ψ t - ψ t) ∧
      Tendsto (fun t => D t / t ^ 2) (𝓝[≠] 0) (𝓝 ((∑ x, p x * (L x - m) ^ 2) / 2)) := by
  intro L w Z R D ψ m
  have wp t x : 0 < w t x := mul_pos (hp _) (exp_pos _)
  have zp t : 0 < Z t := sum_pos (fun x _ => wp t x) univ_nonempty
  let A := fun t => ∑ x, w t x*L x
  let B := fun t => ∑ x, w t x*L x^2
  have wd t x : HasDerivAt (fun s => w s x) (w t x*L x) t := by
    have h := (((hasDerivAt_id t).mul_const (L x)).exp).const_mul (p x)
    change HasDerivAt (fun s => w s x) _ t at h
    convert h using 1; dsimp [w]; ring
  have zd t : HasDerivAt Z (A t) t := HasDerivAt.fun_sum fun x _ => wd t x
  have ad t : HasDerivAt A (B t) t := by
    apply HasDerivAt.fun_sum; intro x _; convert (wd t x).mul_const (L x) using 1; ring
  let v := fun t => B t / Z t - (A t / Z t)^2
  have slope t : HasDerivAt (fun s => A s/Z s) (v t) t := by
    convert (ad t).div (zd t) (zp t).ne' using 1; dsimp [v]; field_simp
  have pd t : HasDerivAt ψ (A t/Z t) t := (zd t).log (zp t).ne'
  have rn t : ∑ x, R t x = 1 := by dsimp only [R]; rw [← sum_div,div_self (zp t).ne']
  have iden t : D t = t*(A t/Z t)-ψ t := by
    have l x : log (R t x/p x) = t*L x-ψ t := by
      have e : R t x/p x=exp (t*L x)/Z t := by dsimp [R,w]; field_simp [(hp _).ne']
      rw [e,log_div (exp_pos _).ne' (zp t).ne',log_exp]
    dsimp only [D]; simp_rw [l,mul_sub,sum_sub_distrib,← sum_mul,rn,one_mul]
    have atom x : R t x*(t*L x) = t*(w t x*L x)/Z t := by dsimp [R]; ring
    simp_rw [atom,← sum_div,← mul_sum]; dsimp [A]; ring
  have dd t : HasDerivAt D (t*v t) t := by
    rw [show D = _ from funext iden]
    have h := ((hasDerivAt_id t).mul (slope t)).sub (pd t)
    change HasDerivAt (fun s => s*(A s/Z s)-ψ s) _ t at h
    convert h using 1; simp
  have z0 : Z 0 = 1 := by simpa [Z,w] using pn
  have w1 x : w 1 x=q x := by
    dsimp [w,L]; rw [one_mul,exp_log (div_pos (hq x) (hp x))]; field_simp [(hp x).ne']
  have z1 : Z 1=1 := by simpa only [Z,w1] using qn
  refine ⟨funext fun x => by simp [R,z0,w],funext fun x => by simp [R,w1,z1],rn,
    fun t => by rw [(pd t).deriv,iden],?_⟩
  have v0 : v 0 = ∑ x, p x*(L x-m)^2 := by
    have term x : p x*(L x-m)^2=p x*L x^2-2*m*(p x*L x)+m^2*p x := by ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,← mul_sum,pn,mul_one]
    simp [v,z0,A,B,w,m]; ring
  have cv : ContinuousAt v 0 := by dsimp only [v,A,B,Z,w]; fun_prop (disch := exact (zp _).ne')
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => t*v t) (g' := fun t => 2*t)
  · exact Eventually.of_forall dd
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); positivity
  · have h := (dd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [iden,ψ,z0] using h
  · simpa using ((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · rw [← v0]; apply (cv.tendsto.div_const 2 |>.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); field_simp

end InformationTheory
