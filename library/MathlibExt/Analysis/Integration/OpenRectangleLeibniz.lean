/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Analysis.Integration.BoxIndicatorIntegral

/-!
# Leibniz's rule on an open rectangle

A function and its parameter derivative, both jointly continuous and uniformly bounded on the
open rectangle, give continuously differentiable integrals without any continuity assumption
at a spatial endpoint.
The tagged Riemann formulation below uses zero at the two endpoints.
-/

public section

open MeasureTheory Set Filter Function BoxIntegral
open scoped Topology

namespace OpenRectangleLeibniz

variable {a b c d : ℝ} {f p : ℝ → ℝ → ℝ}

private theorem meas_slice {y : ℝ} (hy : y ∈ Ioo c d)
    (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d)) :
    AEStronglyMeasurable (fun x => f x y) (volume.restrict (Ioo a b)) :=
  (hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hy⟩)
    ).aestronglyMeasurable measurableSet_Ioo

private theorem cont_int (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    {M : ℝ} (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M) :
    ContinuousOn (fun y => ∫ x in Ioo a b, f x y) (Ioo c d) := by
  apply continuousOn_of_dominated (bound := fun _ => M)
  · exact fun _ hz ↦ meas_slice hz hf
  · exact fun z hz ↦ (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ hb x hx z hz)
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz ↦ ⟨hx, hz⟩)

/-- **Continuous differentiability of the integral on an open rectangle.**
Suppose $f$ and $p$ are bounded and continuous on $(a,b)\times(c,d)$ with $a<b$, and for every
interior point $\partial_y f(x,y)=p(x,y)$. Then $G(y)=\int_a^b f(x,y)\,dx$ is $C^1$ on
$(c,d)$ with derivative $\int_a^b p(x,y)\,dx$. These integrals use Lebesgue length; no endpoint
data or bounds on those data are required.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.8, p. 70, with Riemann integrals. The Lebesgue-length formulation is derived
here. -/
theorem contDiffOn_intervalIntegral (hab : a < b)
    (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    (hp : ContinuousOn p.uncurry (Ioo a b ×ˢ Ioo c d))
    {M N : ℝ} (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M)
    (hbp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |p x y| ≤ N)
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (p x y) y) :
    ContDiffOn ℝ 1 (fun y => ∫ x in a..b, f x y) (Ioo c d) ∧
      ∀ y ∈ Ioo c d, HasDerivAt (fun z => ∫ x in a..b, f x z) (∫ x in a..b, p x y) y := by
  simp_rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hD (y) (hy : y ∈ Ioo c d) : HasDerivAt (fun z => ∫ x in Ioo a b, f x z)
      (∫ x in Ioo a b, p x y) y := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo a b))
      (F := fun z x => f x z) (F' := fun z x => p x z) (bound := fun _ => N)
      (isOpen_Ioo.mem_nhds hy) _ _ (meas_slice hy hp) _
      (integrableOn_const measure_Ioo_lt_top.ne) _).2
    · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using meas_slice hz hf
    · apply (integrableOn_const (C := M) measure_Ioo_lt_top.ne).mono' (meas_slice hy hf)
      exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hb x hx y hy
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hbp x hx
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hd x hx
  refine ⟨(contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨?_, ?_⟩, hD⟩
  · exact fun y hy => (hD y hy).differentiableAt.differentiableWithinAt
  · exact (cont_int hp hbp).congr fun y hy =>
      (hD y hy).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn y hy)

private abbrev seg (a b : ℝ) (h : a < b) : Box (Fin 1) := ⟨fun _ => a, fun _ => b, fun _ => h⟩

/-- **Tagged Riemann integral of a bounded slice continuous on the interior.**
If $a<b$ and $u$ is bounded and continuous on $(a,b)$, extend its restriction by zero at the
endpoints and outside the interval. The tagged Riemann integral on $[a,b]$ of that extension
exists and equals the Lebesgue interval integral of $u$ even when $u$ has no endpoint limits.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.1, Exercise
9.1.8, p. 70, poses the open-rectangle parameter problem. *Basic Analysis I*, v6.3, §5.2,
Lemma 5.2.8, p. 195, and Proposition 5.2.10, p. 197 (not read; unverified), give the Riemann
integrability of such an extension and the independence of its integral from the endpoint
values. The tagged-sum form and the identification with the Lebesgue integral are derived
here. -/
theorem hasIntegral_open_slice (hab : a < b) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioo a b))
    {M : ℝ} (hb : ∀ x ∈ Ioo a b, |u x| ≤ M) :
    HasIntegral (Box.mk (ι := Fin 1) (fun _ => a) (fun _ => b) (fun _ => hab))
      IntegrationParams.Riemann (fun z => (Ioo a b).indicator u (z 0)) BoxAdditiveMap.volume
      (∫ x in a..b, u x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let K := e ⁻¹' Ioo a b
  have hK : MeasurableSet K := e.measurable measurableSet_Ioo
  have sub : K ⊆ Box.Icc (seg a b hab) := by
    intro z hz
    change z 0 ∈ Ioo a b at hz
    exact ⟨fun i ↦ Subsingleton.elim i 0 ▸ hz.1.le, fun i ↦ Subsingleton.elim i 0 ▸ hz.2.le⟩
  have hi := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding u (Ioo a b)
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← hi]
  change HasIntegral (seg a b hab) IntegrationParams.Riemann (K.indicator (u ∘ e))
    BoxAdditiveMap.volume _
  apply BoxIntegral.hasIntegral_indicator_of_aeContinuous hK sub ⟨M, fun z hz ↦ hb _ hz⟩
  have hgc : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt ((Ioo a b).indicator u) x := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with x ha hb
    exact ContinuousOn.continuousAt_indicator (by simpa [isOpen_Ioo.interior_eq] using hu)
      (by simp [frontier_Ioo hab, ha, hb])
  filter_upwards [(volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving.ae hgc] with z hz
  exact hz.comp (continuous_apply 0).continuousAt

/-- **Leibniz's rule for tagged Riemann integrals on an open rectangle.**
Suppose $a<b$, $f$ and its parameter derivative $p$ are bounded and continuous on
$(a,b)\times(c,d)$. Extend their spatial slices by zero at the endpoints. For $c<y<d$ the tagged
Riemann integral of $f(\cdot,y)$ exists, defines a $C^1$ function of $y$, and its derivative
is the tagged Riemann integral of $p(\cdot,y)$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.8, p. 70, which refers to [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/),
§7.5, Exercise 7.5.18, p. 295. The same book's §5.2, Lemma 5.2.8, p. 195, and Proposition
5.2.10, p. 197 (not read; unverified), give the integrability of the zero-extended slices and
the independence of their integrals from the endpoint values. The tagged-sum form is derived
here. -/
theorem tagged_leibniz (hab : a < b) (hf : ContinuousOn f.uncurry (Ioo a b ×ˢ Ioo c d))
    (hp : ContinuousOn p.uncurry (Ioo a b ×ˢ Ioo c d)) {M N : ℝ}
    (hb : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |f x y| ≤ M)
    (hbp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |p x y| ≤ N)
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (p x y) y) :
    let I := Box.mk (ι := Fin 1) (fun _ => a) (fun _ => b) (fun _ => hab)
    let T := fun (v : ℝ → ℝ → ℝ) (y : ℝ) => integral I IntegrationParams.Riemann
      (fun z => (Ioo a b).indicator (fun x => v x y) (z 0)) BoxAdditiveMap.volume
    ContDiffOn ℝ 1 (T f) (Ioo c d) ∧ ∀ y ∈ Ioo c d,
      HasIntegral I IntegrationParams.Riemann (fun z => (Ioo a b).indicator (fun x => f x y) (z 0))
        BoxAdditiveMap.volume (T f y) ∧
      HasIntegral I IntegrationParams.Riemann (fun z => (Ioo a b).indicator (fun x => p x y) (z 0))
        BoxAdditiveMap.volume (T p y) ∧ HasDerivAt (T f) (T p y) y := by
  dsimp only
  have slice {v : ℝ → ℝ → ℝ} {K : ℝ} (hv : ContinuousOn v.uncurry (Ioo a b ×ˢ Ioo c d))
      (hK : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, |v x y| ≤ K) (y) (hy : y ∈ Ioo c d) :=
    hasIntegral_open_slice (u := fun x => v x y) hab
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, hy⟩)) (fun x hx => hK x hx y hy)
  obtain ⟨hC, hD⟩ := contDiffOn_intervalIntegral hab hf hp hb hbp hd
  refine ⟨hC.congr fun y hy => (slice hf hb y hy).integral_eq, fun y hy => ?_⟩
  have h₁ := slice hf hb y hy
  have h₂ := slice hp hbp y hy
  refine ⟨h₁.integrable.hasIntegral, h₂.integrable.hasIntegral, ?_⟩
  rw [h₂.integral_eq]
  apply (hD y hy).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (slice hf hb z hz).integral_eq

end OpenRectangleLeibniz
