/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Differentiation under an integral on a closed rectangle

Integrating the parameter derivative over a subrectangle gives an increment formula by Fubini
and the fundamental theorem of calculus. The formula only involves values on the rectangle.
-/

public section

open Set MeasureTheory Function

namespace intervalIntegral

variable {a b c d : ℝ} {f p : ℝ → ℝ → ℝ}

/-- **Continuity after integrating one coordinate.** Let $a\le b$, let $S\subseteq\mathbb R$,
and let $f$ be real-valued and continuous on $[a,b]\times S$. Then
$y\mapsto\int_a^b f(x,y)\,dx$ is continuous on $S$. The integral is taken with respect to
Lebesgue length.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §7.5, Proposition 7.5.12,
p. 292, uses a closed parameter interval and the Riemann integral; the arbitrary parameter set is
derived here. -/
theorem continuousOn_integral_on_rectangle {s : Set ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f.uncurry (Icc a b ×ˢ s)) :
    ContinuousOn (fun y => ∫ x in a..b, f x y) s := by
  let F (y : s) (x : ℝ) := f (projIcc a b hab x) y
  have hF : Continuous F.uncurry :=
    hf.comp_continuous (f := fun z : s × ℝ => ((projIcc a b hab z.2 : ℝ), (z.1 : ℝ)))
      (by fun_prop) (fun z => ⟨(projIcc a b hab z.2).property, z.1.property⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF a b).congr
  intro y
  apply integral_congr
  intro x hx
  simp [F, projIcc_of_mem hab (uIcc_of_le hab ▸ hx)]

private theorem integral_sub_eq_integral_partial (hab : a ≤ b)
    (hf : ContinuousOn f.uncurry (Icc a b ×ˢ Icc c d))
    (hp : ContinuousOn p.uncurry (Icc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivWithinAt (f x) (p x y) (Icc c d) y)
    {y : ℝ} (hy : y ∈ Icc c d) :
    (∫ x in a..b, f x y) - (∫ x in a..b, f x c) = ∫ u in c..y, ∫ x in a..b, p x u := by
  have hslice {z : ℝ} (hz : z ∈ Icc c d) : ContinuousOn (fun x => f x z) (Icc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, hz⟩
  have hc : c ∈ Icc c d := ⟨le_rfl, hy.1.trans hy.2⟩
  rw [← integral_sub ((hslice hy).intervalIntegrable_of_Icc hab)
    ((hslice hc).intervalIntegrable_of_Icc hab)]
  trans ∫ x in a..b, ∫ u in c..y, p x u
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hm : MapsTo (fun u : ℝ => (x, u)) (Icc c y) (Icc a b ×ˢ Icc c d) :=
      fun u hu => ⟨hx, hu.1, hu.2.trans hy.2⟩
    apply Eq.symm
    apply integral_eq_sub_of_hasDerivAt_of_le hy.1
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn hm) _
      ((hp.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hy.1)
    intro u hu
    exact (hd x hx u ⟨hu.1.le, hu.2.le.trans hy.2⟩).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le hy.2))
  · apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le hab, uIoc_of_le hy.1]
    exact (hp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2.1.le, hz.2.2.trans hy.2⟩)

/-- **Leibniz rule up to the parameter endpoints.** Let $a\le b$, $c\le d$, and let the
real-valued functions $f,p$ be continuous on $[a,b]\times[c,d]$. For each $x\in[a,b]$ suppose
$y\mapsto f(x,y)$ has derivative $p(x,y)$ relative to $[c,d]$ at every point of that interval.
At each $y\in[c,d]$ the derivative relative to $[c,d]$ of $y\mapsto\int_a^b f(x,y)\,dx$ is
$\int_a^b p(x,y)\,dx$, meaning this value satisfies the derivative remainder condition even
when the interval is a singleton and the derivative value is not unique. Integrals here use
Lebesgue length.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Theorem 9.1.1, pp.
65–66, gives the Riemann integral formulation; the singleton convention is included here. -/
theorem hasDerivWithinAt_integral_on_rectangle (hab : a ≤ b)
    (hf : ContinuousOn f.uncurry (Icc a b ×ˢ Icc c d))
    (hp : ContinuousOn p.uncurry (Icc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivWithinAt (f x) (p x y) (Icc c d) y)
    {y : ℝ} (hy : y ∈ Icc c d) : HasDerivWithinAt (fun z => ∫ x in a..b, f x z)
      (∫ x in a..b, p x y) (Icc c d) y := by
  let P (u : ℝ) := ∫ x in a..b, p x u
  have hP : ContinuousOn P (Icc c d) := continuousOn_integral_on_rectangle hab hp
  let H := IccExtend (hy.1.trans hy.2) ((Icc c d).domRestrict P)
  have hH : Continuous H := continuous_IccExtend_iff.mpr hP.domRestrict
  have heq {u : ℝ} (hu : u ∈ Icc c d) : H u = P u := IccExtend_of_mem _ _ hu
  have hprim := integral_hasDerivAt_right (hH.intervalIntegrable c y)
    hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  rw [heq hy] at hprim
  apply (hprim.const_add (∫ x in a..b, f x c)).hasDerivWithinAt.congr_of_mem _ hy
  intro z hz
  have hz' := integral_sub_eq_integral_partial hab hf hp hd hz
  have hreplace : (∫ u in c..z, H u) = ∫ u in c..z, P u := by
    apply integral_congr
    rw [uIcc_of_le hz.1]
    exact fun u hu => heq ⟨hu.1, hu.2.trans hz.2⟩
  rw [hreplace, ← hz']
  abel

/-- **Continuous differentiability of a fixed-interval integral.** Let $a\le b$ and $c\le d$.
Let $f,p$ be real-valued continuous functions on $[a,b]\times[c,d]$ such that, for each
$x\in[a,b]$, the function $y\mapsto f(x,y)$ has derivative $p(x,y)$ relative to $[c,d]$
throughout that interval. Then $y\mapsto\int_a^b f(x,y)\,dx$, integrated with respect to
Lebesgue length, is continuously differentiable on $[c,d]$, including the singleton case.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Theorem 9.1.1, pp.
65–66, uses Riemann integrals. The case $c=d$, with differentiability relative to a singleton, is
derived here. -/
theorem contDiffOn_one_integral_on_rectangle (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f.uncurry (Icc a b ×ˢ Icc c d))
    (hp : ContinuousOn p.uncurry (Icc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivWithinAt (f x) (p x y) (Icc c d) y) :
    ContDiffOn ℝ 1 (fun y => ∫ x in a..b, f x y) (Icc c d) := by
  rcases hcd.lt_or_eq with hlt | rfl
  · have hu := uniqueDiffOn_Icc hlt
    have hder := fun y hy => hasDerivWithinAt_integral_on_rectangle hab hf hp hd (y := y) hy
    refine (contDiffOn_one_iff_derivWithin hu).2 ⟨fun y hy => (hder y hy).differentiableWithinAt, ?_⟩
    exact (continuousOn_integral_on_rectangle hab hp).congr fun y hy =>
      (hder y hy).derivWithin (hu y hy)
  · simp only [Icc_self, ContDiffOn, mem_singleton_iff, forall_eq]
    exact contDiffWithinAt_singleton

end intervalIntegral
