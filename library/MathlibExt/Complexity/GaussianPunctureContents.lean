/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Set Metric Filter Real
open scoped Topology

/-- **A Gaussian puncture separates boundary tubes, outer enlargement and noise disagreement.**
Fix a real point $a$, let $A$ be either the singleton $\{a\}$ or its complement
$\mathbb{R} \setminus \{a\}$, and let $m$ be the standard Gaussian measure on $\mathbb{R}$, with
density $g$. In both cases the Gaussian mass of the open $r$-neighbourhood of the topological
boundary of $A$, divided by $2r$, tends to $g(a)$ as $r \to 0^+$. The Gaussian mass of the open
$r$-neighbourhood of $A$ itself minus the mass of $A$, divided by $r$, tends to $2g(a)$ for the
singleton and to $0$ for its complement. For every centre $x$ and radius $r > 0$, the Gaussian
mass of $A$ inside the open ball of radius $r$ around $x$, divided by the mass of that ball, is
$0$ for the singleton and $1$ for its complement. Finally, for every measure on
$\mathbb{R} \times \mathbb{R}$ whose two marginals are both the standard Gaussian measure, the
set of pairs with exactly one coordinate in $A$ has measure zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.15(a–b), p. 372, which asks to compare boundary notions for
six subsets of the real line; the singleton and its complement are its sets $A_2$ and $A_5$,
taken at the point $0$. The extension to an arbitrary point $a$ and to every measure on the plane
with standard Gaussian marginals is derived here. The other four sets and the general
rectifiability statement are not claimed. -/
theorem gaussian_puncture_contents (a : ℝ) :
    let μ := gaussianReal 0 1
    let g := gaussianPDFReal 0 1 a
    ∀ b : Bool, let A := if b then ({a}:Set ℝ) else {a}ᶜ
      Tendsto (fun r => μ.real (thickening r (frontier A))/(2*r)) (𝓝[>] 0) (𝓝 g) ∧
      Tendsto (fun r => (μ.real (thickening r A)-μ.real A)/r) (𝓝[>] 0) (𝓝 (if b then 2*g else 0)) ∧
      (∀ x r : ℝ, 0<r → μ.real (ball x r ∩ A)/μ.real (ball x r) = if b then 0 else 1) ∧
      ∀ γ : Measure (ℝ × ℝ), γ.map Prod.fst=μ → γ.map Prod.snd=μ →
        γ {z | (z.1∈A)≠(z.2∈A)}=0 := by
  intro μ g
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have zero : μ.real {a}=0 := by rw [measureReal_def,measure_singleton,ENNReal.toReal_zero]
  let F := fun x : ℝ => cdf μ x
  have ballmass x {r : ℝ} (h : 0<r) : μ.real (ball x r)=F (x+r)-F (x-r) := by
    rw [Real.ball_eq_Ioo,measureReal_congr Ioo_ae_eq_Ioc]
    have eq : Ioc (x-r) (x+r)=Iic (x+r) \ Iic (x-r) := by ext; simp
    rw [eq,measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
    simp only [F,cdf_eq_real]
  have slope : HasDerivAt (fun t : ℝ => F (a+t)-F (a-t)) (2*g) 0 := by
    have hp := (hasDerivAt_stdNormal_cdf (a+0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_add a)
    have hm := (hasDerivAt_stdNormal_cdf (a-0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_sub a)
    convert hp.sub hm using 1 <;> simp [Function.comp_def,Pi.sub_def,F,μ,g]; ring
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ),0<r := self_mem_nhdsWithin
  have sub : Ioi (0:ℝ)⊆{0}ᶜ := fun _ h => h.ne'
  have L := slope.tendsto_slope.mono_left (nhdsWithin_mono _ sub)
  have outer : Tendsto (fun r => μ.real (ball a r)/r) (𝓝[>] 0) (𝓝 (2*g)) := by
    apply L.congr'; filter_upwards [pos] with r hr; simp [slope_def_field,ballmass a hr]
  have sym : Tendsto (fun r => μ.real (ball a r)/(2*r)) (𝓝[>] 0) (𝓝 g) := by
    convert outer.div_const 2 using 1; · funext r; ring
    ring
  have front : frontier ({a}:Set ℝ)={a} := by
    rw [frontier_eq_closure_inter_closure,closure_singleton,closure_compl_singleton,inter_univ]
  have whole {r : ℝ} (hr : 0<r) : thickening r ({a}ᶜ:Set ℝ)=univ := by
    rw [← thickening_closure,closure_compl_singleton]; ext x
    simp only [mem_thickening_iff,mem_univ,true_and,iff_true]; exact ⟨x,by simpa⟩
  have null (γ : Measure (ℝ × ℝ)) (hf : γ.map Prod.fst=μ) (hs : γ.map Prod.snd=μ) :
      γ ({z : ℝ × ℝ | z.1=a} ∪ {z | z.2=a})=0 := by
    apply measure_union_null
    · change γ (Prod.fst ⁻¹' {a})=0
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton a),hf]; simp
    · change γ (Prod.snd ⁻¹' {a})=0
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton a),hs]; simp
  intro b A; have fr : frontier A={a} := by cases b <;> simp [A,front,frontier_compl]
  simp_rw [fr,thickening_singleton]; refine ⟨sym,?_,?_,?_⟩
  · cases b
    · apply tendsto_const_nhds.congr'; filter_upwards [pos] with r hr
      simp [A,whole hr,probReal_compl_eq_one_sub (measurableSet_singleton a),zero]
    · simpa [A,thickening_singleton,zero] using outer
  · intro x r hr; cases b
    · have p : 0<μ.real (ball x r) := by
        rw [ballmass x hr]; apply sub_pos.mpr
        exact strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
      change μ.real (ball x r ∩ {a}ᶜ)/μ.real (ball x r)=1
      rw [← Set.sdiff_eq,measureReal_sdiff_null zero,div_self p.ne']
    · have h : μ.real (ball x r ∩ {a})=0 := measureReal_mono_null inter_subset_right zero
      simp [A,h]
  · intro γ hf hs; apply measure_mono_null _ (null γ hf hs); intro z hz
    by_contra bad; have h : z.1≠a ∧ z.2≠a := by simpa using bad
    cases b <;> simp [A,h.1,h.2] at hz

end MathlibExt.Complexity
