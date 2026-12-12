/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

/-- **Finite logistic temperature under independent label smoothing on positive margins.**
Take a nonempty finite family of strictly positive signed margins $m_i$ with positive weights $w_i$;
flip each target label with probability $0<e<1/2$. The expected logistic loss at inverse
temperature $t$ is the sum of $w_i[\log(1+e^{-tm_i})+e m_it]$. It has a unique minimizer
at positive finite $t$. If $a$ is the smallest margin and $b$ is the fraction of total
weighted margin carried by examples of margin $a$, then $e(1+\exp(at))$ lies between
$b$ and one. In particular these bounds differ by a bounded additive amount on the
logarithmic scale as the label noise tends to zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces a finite positive reference law. The
inverse-temperature fit for uniformly smoothed labels on positive margins and its sharp
logarithmic scale are proved here. -/
theorem smoothed_margin_temperature {I : Type*} [Fintype I] (w m : I → ℝ) (pw : ∀ i, 0 < w i)
    (pm : ∀ i, 0 < m i) (j : I) (small : ∀ i, m j ≤ m i) (e : ℝ) (he : e ∈ Ioo (0 : ℝ) (1 / 2)) :
    let A := ∑ i,w i*m i
    let B := (∑ i with m i=m j,w i*m i)/A
    let score := fun t : ℝ => ∑ i,(w i*m i)/(1+exp (t*m i))
    let L := fun t : ℝ => ∑ i,w i*(log (1+exp (-t*m i))+e*m i*t)
    ∃ t>0,score t=e*A ∧ (∀ s,L t≤L s ∧ (L t=L s ↔ s=t)) ∧
      B≤e*(1+exp (t*m j)) ∧ e*(1+exp (t*m j))≤1 := by
  classical
  intro A B score L
  have pa : 0<A := sum_pos' (fun i _ => (mul_pos (pw i) (pm i)).le)
    ⟨j,mem_univ _,mul_pos (pw j) (pm j)⟩
  have pd t i : 0<1+exp (t*m i) := by positivity
  have dec : StrictAnti score := by
    intro x y xy; apply sum_lt_sum (fun i _ => div_le_div_of_nonneg_left (mul_pos (pw i) (pm i)).le
      (pd _ _) (by linarith only [exp_le_exp.mpr (mul_le_mul_of_nonneg_right xy.le (pm i).le)]))
    refine ⟨j,mem_univ _,div_lt_div_of_pos_left (mul_pos (pw _) (pm _)) (pd _ _) ?_⟩
    linarith only [exp_lt_exp.mpr (mul_lt_mul_of_pos_right xy (pm j))]
  have lower t (pt : 0≤t) : score t≤A/(1+exp (t*m j)) := by
    dsimp only [score,A]; rw [sum_div]; apply sum_le_sum; intro i _
    apply div_le_div_of_nonneg_left (mul_pos (pw i) (pm i)).le (pd t j)
    linarith only [exp_le_exp.mpr (mul_le_mul_of_nonneg_left (small i) pt)]
  let H := log (1/e)/m j
  have ph : 0<H := div_pos (log_pos ((one_lt_div he.1).mpr (by linarith only [he.2]))) (pm j)
  have hi : score H≤e*A := by
    apply (lower _ ph.le).trans; apply (div_le_iff₀ (pd _ _)).mpr
    rw [show H*m j=log (1/e) from div_mul_cancel₀ _ (pm j).ne',exp_log (one_div_pos.mpr he.1)]
    field_simp [he.1.ne']; linarith only [he.1]
  have zero : score 0=A/2 := by dsimp only [score,A]; rw [sum_div]; norm_num
  have gt : e*A<score 0 := by rw [zero]; nlinarith only [mul_lt_mul_of_pos_right he.2 pa]
  have cont : Continuous score := by
    dsimp only [score]; apply continuous_finsetSum; intro i _
    exact continuous_const.div (by fun_prop) (fun t => (pd t i).ne')
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' ph.le cont.continuousOn
    (show e*A∈Icc (score H) (score 0) from ⟨hi,gt.le⟩)
  have pt : 0<t := ht.1.lt_of_ne (by intro h; rw [←h] at eq; exact gt.ne eq.symm)
  have der s : HasDerivAt L (e*A-score s) s := by
    have each i : HasDerivAt (fun t : ℝ => w i*(log (1+exp (-t*m i))+e*m i*t))
        (e*(w i*m i)-(w i*m i)/(1+exp (s*m i))) s := by
      have arg := (((hasDerivAt_id s).neg).mul_const (m i)).exp.const_add 1
      have smooth := (hasDerivAt_id s).const_mul (e*m i)
      have h := ((arg.log (by positivity)).add smooth).const_mul (w i)
      convert h using 1 <;> try rfl
      simp only [Pi.neg_apply,id_eq,mul_one,neg_mul,exp_neg]
      field_simp [(pd s i).ne',(exp_pos (s*m i)).ne']; ring
    dsimp only [A,score]; rw [mul_sum,←sum_sub_distrib]; exact HasDerivAt.fun_sum fun i _ => each i
  have down : StrictAntiOn L (Iic t) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic ..)
      (fun s _ => (der s).continuousAt.continuousWithinAt)
    intro s hs; rw [interior_Iic] at hs; rw [(der s).deriv,←eq]; exact sub_neg.mpr (dec hs)
  have up : StrictMonoOn L (Ici t) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici ..)
      (fun s _ => (der s).continuousAt.continuousWithinAt)
    intro s hs; rw [interior_Ici] at hs; rw [(der s).deriv,←eq]; exact sub_pos.mpr (dec hs)
  refine ⟨t,pt,eq,?_,?_,?_⟩
  · intro s; rcases lt_trichotomy s t with h|h|h
    · have z := down h.le le_rfl h; exact ⟨z.le,iff_of_false z.ne h.ne⟩
    · simp [h]
    · have z := up le_rfl h.le h; exact ⟨z.le,iff_of_false z.ne h.ne'⟩
  · apply (div_le_iff₀ pa).mpr
    have subs := sum_le_sum_of_subset_of_nonneg (s := Finset.univ.filter (fun i => m i=m j))
      (t := Finset.univ) (subset_univ _)
      (fun i _ _ => (div_pos (mul_pos (pw i) (pm i)) (pd t i)).le)
    have f : (∑ i with m i=m j,(w i*m i)/(1+exp (t*m i)))=
        (∑ i with m i=m j,w i*m i)/(1+exp (t*m j)) := by
      rw [sum_div]; exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [f] at subs; change _≤score t at subs; rw [eq] at subs
    linarith only [(div_le_iff₀ (pd t j)).mp subs]
  · have z := lower t pt.le; rw [eq] at z; apply (mul_le_mul_iff_left₀ pa).mp
    linarith only [(le_div_iff₀ (pd t j)).mp z]

end MathlibExt.Probability
