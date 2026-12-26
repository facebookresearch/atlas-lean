/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

/-- **The bias factor in the low-degree norm comparison has two different endpoint laws.**
For an atom parameter $0<p<1/2$, let $c(p)=((1-p)/p)^{1/(2(1-2p))}$. Its product with
$\sqrt{2p}$ is bounded above by $e$. The normalized factor $\sqrt p\,c(p)$ tends to one
as $p\to0^+$, and $c(p)$ tends to $e$ as $p\to(1/2)^-$. Every $M$ with $c(p)\sqrt{2p}\le M$
for all $0<p<1/2$ satisfies $e\le M$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 10.22, p. 293, which states bounds and endpoint asymptotics for
the factor in a degree-dependent norm inequality. Only scalar facts about that factor are
formalized here; the norm inequality itself is not claimed. The source states the upper bound
and the two limits; the optimality of $e$ (the last statement) is derived here. -/
theorem low_degree_bias_factor :
    let c := fun p : ℝ => ((1-p)/p)^(1/(2*(1-2*p)))
    (∀ p∈Ioo (0:ℝ) (1/2), c p*sqrt (2*p)≤exp 1) ∧
      Tendsto (fun p => c p*sqrt p) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto c (𝓝[<] (1/2)) (𝓝 (exp 1)) ∧
      ∀ M : ℝ, (∀ p∈Ioo (0:ℝ) (1/2), c p*sqrt (2*p)≤M) → exp 1≤M := by
  intro c
  let L p := (log (1-p)-log p)/(2*(1-2*p))
  have idc {p : ℝ} (hp : p∈Ioo (0:ℝ) (1/2)) : c p=exp (L p) := by
    dsimp [c,L]; rw [rpow_def_of_pos (div_pos (by linarith [hp.2]) hp.1),
      log_div (by linarith [hp.2]) hp.1.ne']; congr 1; ring
  have near : ∀ᶠ p in 𝓝[<] (1/2:ℝ), p∈Ioo (0:ℝ) (1/2) := by
    have e := lt_mem_nhds (by norm_num : (0:ℝ)<1/2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e] with p h z using ⟨z,h⟩
  have near0 : ∀ᶠ p in 𝓝[>] (0:ℝ), p∈Ioo (0:ℝ) (1/2) := by
    have e := gt_mem_nhds (by norm_num : (0:ℝ)<1/2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e] with p h z using ⟨h,z⟩
  have lim : Tendsto c (𝓝[<] (1/2)) (𝓝 (exp 1)) := by
    let F := fun p : ℝ => log (1-p)-log p
    have df : HasDerivAt F (-4) (1/2) := by
      have h := (((hasDerivAt_id (1/2:ℝ)).const_sub 1).log (by norm_num)).sub
        (hasDerivAt_log (by norm_num : (1/2:ℝ)≠0))
      convert h using 1 <;> norm_num; rfl
    have deriv := (hasDerivAt_iff_tendsto_slope_left_right.mp df).1
    have l := deriv.const_mul (-1/4:ℝ)
    apply Tendsto.congr' (near.mono fun p hp => (idc hp).symm)
    apply Real.continuous_exp.continuousAt.tendsto.comp
    convert l.congr' (near.mono fun p hp => ?_) using 1
    · norm_num
    · have z : F (1/2)=0 := by norm_num [F]
      rw [slope_def_field,z,sub_zero]; dsimp [L,F]
      rw [show 1-2*p= -2*(p-1/2) by ring]; field_simp; ring
  refine ⟨?_,?_,lim,?_⟩
  · intro p hp; let u := 1-2*p; have u0 : 0<u := by dsimp [u]; linarith [hp.2]
    have u1 : u<1 := by dsimp [u]; linarith [hp.1]
    have eql : L p=(log (1+u)-log (1-u))/(2*u) := by
      dsimp only [L]
      rw [← log_div (by linarith [hp.2]) hp.1.ne',← log_div (by linarith) (by linarith)]
      congr 2; dsimp [u]; field_simp; ring
    rw [idc hp, sqrt_eq_rpow,rpow_def_of_pos (by linarith [hp.1]),← exp_add,exp_le_exp,eql,
      show 2*p=1-u by dsimp [u]; ring]
    have l₁ := log_le_sub_one_of_pos (by linarith : 0<1+u)
    have l₂ := one_sub_inv_le_log_of_pos (by linarith : 0<1-u)
    have h := mul_le_mul_of_nonneg_left l₂ (by linarith : 0≤1-u)
    field_simp at h; rw [div_add',div_le_iff₀ (by positivity)] <;> nlinarith
  · have t : Tendsto (fun p : ℝ => p*log p) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have lp : Tendsto (fun p : ℝ => log (1-p)) (𝓝[>] 0) (𝓝 0) := by
      have z : ContinuousAt (fun p : ℝ => log (1-p)) 0 := by fun_prop (disch := norm_num)
      simpa using z.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have den : Tendsto (fun p : ℝ => 2*(1-2*p)) (𝓝[>] 0) (𝓝 2) := by
      have z : Continuous (fun p : ℝ => 2*(1-2*p)) := by fun_prop
      simpa using (z.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      ((lp.sub (t.const_mul 2)).div den (by norm_num))
    convert h.congr' (near0.mono fun p hp => ?_) using 1
    · norm_num
    · rw [idc hp,sqrt_eq_rpow,rpow_def_of_pos hp.1,← exp_add]
      apply congrArg exp
      change (log (1-p)-2*(p*log p))/(2*(1-2*p))=L p+log p*(1/2)
      dsimp only [L]; apply (div_eq_iff (by nlinarith [hp.2] : 2*(1-2*p)≠0)).mpr
      rw [add_mul,div_mul_cancel₀ _ (by nlinarith [hp.2] : 2*(1-2*p)≠0)]; ring
  · intro M hm; have s : Tendsto (fun p : ℝ => sqrt (2*p)) (𝓝[<] (1/2)) (𝓝 1) := by
      have z : Continuous (fun p : ℝ => sqrt (2*p)) := by fun_prop
      convert (z.continuousAt (x := 1/2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1/2:ℝ))) using 1; norm_num
    apply le_of_tendsto (by simpa only [mul_one] using lim.mul s)
    exact near.mono fun p hp => hm p hp

end MathlibExt.Complexity
