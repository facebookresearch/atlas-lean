/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Fourier decay uniform over both endpoints of integration -/

public section

open Set Filter MeasureTheory
open scoped FourierTransform Real Topology Interval

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma oscillatory_integrable {a b : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume a b)
    (w : ℝ) : IntervalIntegrable (fun t => 𝐞 (-(t * w)) • f t) volume a b := by
  change IntervalIntegrable (fun t => (↑(𝐞 (-(t * w))) : ℂ) • f t) volume a b
  apply hf.continuousOn_smul
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_id.mul continuous_const).neg)).continuousOn

private lemma fixed_endpoint_fourier_decay {a x : ℝ} (hax : a ≤ x) (f : ℝ → E) :
    Tendsto (fun w : ℝ => ∫ t in a..x, 𝐞 (-(t * w)) • f t) (cocompact ℝ) (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact ((Ioc a x).indicator f)
  convert h using 1
  ext w
  rw [integral_of_le hax, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; ext t
  by_cases ht : t ∈ Ioc a x <;> simp [ht]

/-- **Fourier decay is uniform over subintervals.** Let $a\le b$ be real numbers and $f$ an
interval-integrable function on $[a,b]$ with values in a complex normed space. As the real
frequency $w$ leaves every compact set, the norms of the Bochner integrals of $e^{-2\pi i t w}f(t)$
from $u$ to $v$ tend to zero uniformly over $u,v\in[a,b]$, in either order. For an incomplete
target, Mathlib's Bochner integral is defined to be zero.

Source: proved here. This strengthens Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.2, Exercise 5.2.18, p. 199, which asks for sine decay at integer frequencies for a
continuous real weight with fixed endpoints. -/
theorem eventually_small_fourier_integral_subintervals {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in cocompact ℝ, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      ‖∫ t in u..v, 𝐞 (-(t * w)) • f t‖ < ε := by
  let F (w : ℝ) (x : Icc a b) := ∫ t in a..(x : ℝ), 𝐞 (-(t * w)) • f t
  let M (x : Icc a b) := ∫ t in a..(x : ℝ), ‖f t‖
  have sub {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : [[x, y]] ⊆ [[a, b]] :=
    uIcc_of_le hab ▸ uIcc_subset_Icc hx hy
  have ha := left_mem_Icc.mpr hab
  have hM : Continuous M := by
    apply ContinuousOn.domRestrict (s := Icc a b) (f := fun x => ∫ t in a..x, ‖f t‖)
    rw [← uIcc_of_le hab]
    apply continuousOn_primitive_interval
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.norm
  have heq : Equicontinuous F := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro η hη
    filter_upwards [(Metric.tendsto_nhds.mp (hM.tendsto x)) η hη] with y hy
    intro w
    have hi := oscillatory_integrable hf w
    calc
      dist (F w x) (F w y) = ‖∫ t in (y : ℝ)..(x : ℝ), 𝐞 (-(t * w)) • f t‖ := by
        simp only [F, dist_eq_norm]
        rw [integral_interval_sub_left (hi.mono_set (sub ha x.2)) (hi.mono_set (sub ha y.2))]
      _ ≤ |∫ t in (y : ℝ)..(x : ℝ), ‖f t‖| := by
        simpa only [Circle.norm_smul] using norm_integral_le_abs_integral_norm
          (μ := volume) (f := fun t => 𝐞 (-(t * w)) • f t) (a := (y : ℝ)) (b := (x : ℝ))
      _ = dist (M y) (M x) := by
        rw [dist_comm, Real.dist_eq]
        simp only [M]
        rw [integral_interval_sub_left (hf.norm.mono_set (sub ha x.2))
          (hf.norm.mono_set (sub ha y.2))]
      _ < η := hy
  have hp : Tendsto F (cocompact ℝ) (𝓝 (fun _ => 0)) :=
    tendsto_pi_nhds.mpr fun x => fixed_endpoint_fourier_decay x.2.1 f
  have hu : TendstoUniformly F (fun _ => 0) (cocompact ℝ) :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((heq.tendsto_uniformFun_iff_pi _ _).mpr hp)
  filter_upwards [(Metric.tendstoUniformly_iff.mp hu) (ε / 2) (half_pos hε)] with w hw
  intro u hu v hv
  have hi := oscillatory_integrable hf w
  have hb (z : Icc a b) : ‖F w z‖ < ε / 2 := by simpa only [dist_zero_left] using hw z
  rw [← integral_interval_sub_left (hi.mono_set (sub ha hv)) (hi.mono_set (sub ha hu))]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hb ⟨v, hv⟩) (hb ⟨u, hu⟩)).trans_eq (add_halves ε))

end intervalIntegral
