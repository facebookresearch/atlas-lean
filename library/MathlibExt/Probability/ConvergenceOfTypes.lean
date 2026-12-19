/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import MathlibExt.Probability.StableDistribution
import MathlibExt.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence of types

At two levels where the limiting quantiles differ, the scale is the ratio of the two
quantile differences. Once the scale is known, one quantile determines the shift.
-/

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped Topology
open MathlibExt.Probability.StableDistribution (IsNondegenerate)

private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

private lemma quantile_convergence {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : Tendsto P atTop (𝓝 Q)) : ∀ᵐ u ∂unitLaw,
    Tendsto (fun n ↦ cdfQuantile (P n) u) atTop (𝓝 (cdfQuantile Q u)) := by
  apply ae_tendsto_cdfQuantile
  intro t ht
  have hc := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (E := Iic t) (by simpa only [frontier_Iic] using ht)
  simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (Q : Measure ℝ) _)).comp hc

private lemma quantile_affine (P : Measure ℝ) [IsProbabilityMeasure P] {a b u : ℝ}
    (ha : 0 < a) (hu : u ∈ Ioo 0 1) :
    cdfQuantile (P.map (fun x ↦ a * x + b)) u = a * cdfQuantile P u + b := by
  let f := fun x : ℝ ↦ a * x + b
  have hf : Measurable f := by dsimp [f]; fun_prop
  apply eq_of_forall_ge_iff
  intro x
  change cdfQuantile (P.map f) u ≤ x ↔ _
  have hpre : f ⁻¹' Iic x = Iic ((x - b) / a) := by
    ext t
    change a * t + b ≤ x ↔ t ≤ (x - b) / a
    rw [le_div_iff₀ ha, mul_comm t a, le_sub_iff_add_le]
  rw [cdfQuantile_le_iff _ hu, cdf_eq_real, measureReal_def, Measure.map_apply hf measurableSet_Iic,
    hpre, ← measureReal_def, ← cdf_eq_real, ← cdfQuantile_le_iff _ hu, le_div_iff₀ ha]
  rw [le_sub_iff_add_le, mul_comm a (cdfQuantile P u)]

-- Nondegeneracy prevents the quantile from being constant on a set of full measure.
private lemma exists_distinct_quantiles {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : IsNondegenerate P) {p : ℝ → Prop} (hp : ∀ᵐ u ∂unitLaw, p u) :
    ∃ u v, p u ∧ p v ∧ cdfQuantile P v ≠ cdfQuantile P u := by
  obtain ⟨u, hu⟩ := hp.exists
  by_contra! h
  have he : cdfQuantile P =ᵐ[unitLaw] fun _ ↦ cdfQuantile P u :=
    hp.mono (fun v hv ↦ h u v hu hv)
  apply hP ⟨cdfQuantile P u, ?_⟩
  calc
    P = unitLaw.map (cdfQuantile P) := (map_cdfQuantile_restrict_Icc _).symm
    _ = unitLaw.map (fun _ ↦ cdfQuantile P u) := Measure.map_congr he
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

private lemma affine_limits {x y s t a b : ℕ → ℝ} {x₀ y₀ s₀ t₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hx₀ : y₀ ≠ x₀) (hs' : ∀ n, s n = a n * x n + b n)
    (ht' : ∀ n, t n = a n * y n + b n) :
    ∃ A B, Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) := by
  have hden := hy.sub hx
  have hA := (ht.sub hs).div hden (sub_ne_zero.mpr hx₀)
  have ha := hA.congr' (f₂ := a) (by
    filter_upwards [hden.eventually_ne (sub_ne_zero.mpr hx₀)] with n hn
    change (t n - s n) / (y n - x n) = a n
    apply (div_eq_iff hn).2
    rw [ht', hs']; ring)
  refine ⟨_, _, ha, (hs.sub (ha.mul hx)).congr (fun n ↦ ?_)⟩
  rw [hs']; ring

/-- **Convergence of types for real random variables.** Suppose $X_n$ converges in distribution
to $X$ and $a_n X_n+b_n$ converges in distribution to $Y$, where $a_n>0$ and neither limiting
law is a point mass. Then $a_n\to a$ for some $a>0$, $b_n\to b$ for some $b\in\mathbb R$,
and $Y$ has the distribution of $aX+b$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §3.8, Theorem 3.8.9,
[pp. 191–192](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=199).
The theorem states convergence of the constants; the positive limiting scale and the
identification of the limiting law are made explicit here. -/
public theorem convergence_of_types {Ω : ℕ → Type*} {S T : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace S] [MeasurableSpace T]
    {μ : (n : ℕ) → Measure (Ω n)} {ν : Measure S} {ρ : Measure T}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {X : (n : ℕ) → Ω n → ℝ} {W : S → ℝ} {Y : T → ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hX : TendstoInDistribution X atTop W μ ν)
    (hY : TendstoInDistribution (fun n ω ↦ a n * X n ω + b n) atTop Y μ ρ)
    (hW : IsNondegenerate (ν.map W)) (hY' : IsNondegenerate (ρ.map Y)) :
    ∃ A B : ℝ, 0 < A ∧ Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) ∧
      ρ.map Y = ν.map (fun ω ↦ A * W ω + B) := by
  let q n := cdfQuantile ((μ n).map (X n))
  let r n := cdfQuantile ((μ n).map (fun ω ↦ a n * X n ω + b n))
  let q₀ := cdfQuantile (ν.map W)
  let r₀ := cdfQuantile (ρ.map Y)
  have hu : ∀ᵐ u ∂unitLaw, u ∈ Ioo (0 : ℝ) 1 := by
    rw [unitLaw, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hgood : ∀ᵐ u ∂unitLaw, Tendsto (fun n ↦ q n u) atTop (𝓝 (q₀ u)) ∧
      Tendsto (fun n ↦ r n u) atTop (𝓝 (r₀ u)) ∧ ∀ n, r n u = a n * q n u + b n := by
    filter_upwards [hu, quantile_convergence hX.tendsto, quantile_convergence hY.tendsto]
      with u hu hx hy
    refine ⟨hx, hy, fun n ↦ ?_⟩
    let f := fun x : ℝ ↦ a n * x + b n
    have hf : Measurable f := by dsimp [f]; fun_prop
    change cdfQuantile ((μ n).map (f ∘ X n)) u = _
    rw [← hf.aemeasurable.map_map_of_aemeasurable (hX.forall_aemeasurable n)]
    exact quantile_affine _ (ha n) hu
  obtain ⟨u, v, hu, hv, hne⟩ := exists_distinct_quantiles hW hgood
  obtain ⟨A, B, hA, hB⟩ := affine_limits hu.1 hv.1 hu.2.1 hv.2.1 hne hu.2.2 hv.2.2
  let f := fun x : ℝ ↦ A * x + B
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he : r₀ =ᵐ[unitLaw] f ∘ q₀ := by
    filter_upwards [hgood] with u hu
    exact tendsto_nhds_unique (hu.2.1.congr fun n ↦ hu.2.2 n) ((hA.mul hu.1).add hB)
  have hmap : ρ.map Y = (ν.map W).map f := calc
    _ = unitLaw.map r₀ := (map_cdfQuantile_restrict_Icc _).symm
    _ = unitLaw.map (f ∘ q₀) := Measure.map_congr he
    _ = (unitLaw.map q₀).map f := (Measure.map_map hf (measurable_cdfQuantile _)).symm
    _ = _ := by rw [show unitLaw.map q₀ = ν.map W from map_cdfQuantile_restrict_Icc _]
  have hpos : 0 < A := by
    refine lt_of_le_of_ne (ge_of_tendsto hA (.of_forall fun n ↦ (ha n).le)) ?_
    rintro rfl
    apply hY' ⟨B, ?_⟩
    simpa [f, Measure.map_const] using hmap
  exact ⟨A, B, hpos, hA, hB, hmap.trans (hf.aemeasurable.map_map_of_aemeasurable
    hX.aemeasurable_limit)⟩

end ProbabilityTheory
