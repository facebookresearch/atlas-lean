/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

namespace InformationTheory
open Real Filter

/-- **Extrapolating a future discovery from a Poisson count.**
Let $X$ and $Y$ be independent Poisson counts of one species with means $r\ge0$ and $tr$,
where $t\ge0$. Predict from $X$ the indicator that $X=0$ and $Y>0$, that is, that the
species was not observed but appears later. The report
is zero at count zero and $-(-t)^k$ at positive count $k$. Its mean is the discovery
probability. Its squared prediction risk is $\exp((t^2-1)r)-\exp(-(t+1)r)$: the risk
stays at most one for all rates precisely when $t\le1$, and otherwise diverges with $r$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson count likelihood).
Proved here: the extrapolation report's exact risk and its duration threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_unseen_extrapolation (t : ℝ) (ht : 0 ≤ t) :
    let w := fun (r : ℝ) (k : ℕ) => exp (-r)*r^k/k.factorial
    let T := fun k : ℕ => if k=0 then 0 else -(-t)^k
    let q := fun r => 1-exp (-t*r)
    let risk := fun r => w r 0*q r+∑' k : ℕ,w r k*(T k)^2
    (∀ r ≥ 0, (∑' k : ℕ,w r k*T k)=w r 0*q r ∧
      risk r=exp ((t^2-1)*r)-exp (-(t+1)*r)) ∧
      ((∀ r ≥ 0,risk r≤1) ↔ t≤1) ∧ (1<t → Tendsto risk atTop atTop) := by
  intro w T q risk
  have pg (r z : ℝ) : HasSum (fun k : ℕ => w r k*z^k) (exp (-r)*exp (r*z)) := by
    have e := (NormedSpace.expSeries_div_hasSum_exp (r*z)).mul_left (exp (-r))
    convert e using 1
    · funext k; dsimp only [w]; rw [mul_pow]; ring
    · rw [Real.exp_eq_exp_ℝ]
  have single r : HasSum (fun k : ℕ => if k=0 then w r 0 else 0) (w r 0) := hasSum_ite_eq 0 _
  have mean r : HasSum (fun k : ℕ => w r k*T k) (w r 0*q r) := by
    convert (single r).sub (pg r (-t)) using 1
    · funext k; by_cases z : k=0 <;> simp [T,z]
    · simp [w,q,mul_comm r t]; ring
  have sq r : HasSum (fun k : ℕ => w r k*(T k)^2) (exp (-r)*exp (r*t^2)-w r 0) := by
    convert (pg r (t^2)).sub (single r) using 1
    funext k; by_cases z : k=0
    · simp [z,T]
    · have pw : ((-t)^k)^2=(t^2)^k := by rw [←pow_mul,Nat.mul_comm,pow_mul,neg_sq]
      simp [T,z,pw]
  have id r : risk r=exp ((t^2-1)*r)-exp (-(t+1)*r) := by
    dsimp only [risk]; rw [(sq r).tsum_eq]; dsimp [w,q]
    simp only [pow_zero,mul_one,Nat.cast_one,div_one]
    rw [show (t^2-1)*r= -r+r*t^2 by ring,show -(t+1)*r= -r+-t*r by ring,exp_add,exp_add]; ring
  have blows (h : 1<t) : Tendsto risk atTop atTop := by
    have slope : 0<t^2-1 := by nlinarith only [sq_nonneg (t-1),h]
    have hi := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop slope)
    have lo := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(t+1)<0))
    apply tendsto_atTop.2; intro B
    have large := hi.eventually (eventually_ge_atTop (B+1))
    have small := lo.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [large,small] with r h₁ h₂
    rw [id]; change B+1≤exp ((t^2-1)*r) at h₁; change exp (-(t+1)*r)<1 at h₂; linarith
  refine ⟨fun r _ => ⟨(mean r).tsum_eq,id r⟩,⟨?_,?_⟩,blows⟩
  · intro h; by_contra! gt
    have big := (blows gt).eventually (eventually_gt_atTop 1)
    obtain ⟨r,hr⟩ := (big.and (eventually_ge_atTop 0)).exists
    exact (h r hr.2).not_gt hr.1
  · intro h r hr; rw [id]; have co : t^2-1≤0 := by nlinarith only [mul_self_le_mul_self ht h]
    have e := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg co hr)
    linarith only [e,exp_pos (-(t+1)*r)]

end InformationTheory
