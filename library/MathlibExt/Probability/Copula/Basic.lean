/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.DistributionalTransform
import MathlibExt.Probability.Quantile

/-!
# Bivariate copulas and Sklar's theorem for continuous margins

A bivariate copula is a function `C` on the unit square `[0, 1]²` that is grounded
(`C 0 v = C u 0 = 0`), has uniform margins (`C u 1 = u`, `C 1 v = v`) and is 2-increasing: every
rectangle `[u₁, u₂] × [v₁, v₂]` in the square gets the nonnegative mass
`C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁`.

For a probability measure `μ` on `ℝ × ℝ`, the joint law of a pair `(T, C)` with marginal
distribution functions `F_T = cdf μ.fst` and `F_C = cdf μ.snd`, a copula of `μ` is a copula `𝒞`
with `P(T ≤ t, C ≤ c) = 𝒞(F_T(t), F_C(c))` for all `t, c`. When both margins are continuous, `μ`
has exactly one copula on `[0, 1]²`, the joint distribution function of `(F_T(T), F_C(C))`.

## Main definitions

* `IsCopula C`: `C` is a bivariate copula on `[0, 1]²`.

## Main results

* `isCopula_mul`, `isCopula_min`: `u v` and `min u v` are copulas.
* `map_cdf_eq_uniform`: for a probability measure on `ℝ` with a continuous distribution function
  `F`, `F` pushes it forward to the uniform law on `[0, 1]`.
* `exists_unique_isCopula_measureReal_Iic_prod`: **Sklar's theorem for continuous margins**.

## References

* C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110
  (2023), <https://doi.org/10.1093/biomet/asac067>, Section 2 (definition of a copula and the
  existence and uniqueness of the copula of `(T, C)` for continuous margins, equation (2.2));
  checked against the open-access preprint arXiv:2104.06872.
* L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula
  process*, J. Statist. Plann. Inference 139 (2009), 3921–3927, Proposition 2.1, as quoted in
  F. Oertel, *An analysis of the Rüschendorf transform - with a view towards Sklar's Theorem*,
  arXiv:1312.4997v3, §1.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- **Bivariate copula.** A function `C : ℝ → ℝ → ℝ` is a copula if on the unit square it is
grounded, `C 0 v = 0` and `C u 0 = 0`, has uniform margins, `C 1 v = v` and `C u 1 = u`, and is
2-increasing: `0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁` whenever `0 ≤ u₁ ≤ u₂ ≤ 1` and
`0 ≤ v₁ ≤ v₂ ≤ 1`. Only the values of `C` on `[0, 1]²` are constrained.

Source: standard; C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), Section 2 (checked against the open-access preprint arXiv:2104.06872),
define a copula as a bivariate distribution function on `[0, 1]²` with uniform margins rather
than by these conditions. -/
structure IsCopula (C : ℝ → ℝ → ℝ) : Prop where
  zero_left : ∀ v ∈ Icc (0 : ℝ) 1, C 0 v = 0
  zero_right : ∀ u ∈ Icc (0 : ℝ) 1, C u 0 = 0
  one_left : ∀ v ∈ Icc (0 : ℝ) 1, C 1 v = v
  one_right : ∀ u ∈ Icc (0 : ℝ) 1, C u 1 = u
  two_increasing : ∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 → 0 ≤ v₁ → v₁ ≤ v₂ →
    v₂ ≤ 1 → 0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁

namespace IsCopula

variable {C : ℝ → ℝ → ℝ}

-- Exchanging the arguments of a copula gives a copula.
theorem swap (h : IsCopula C) : IsCopula fun u v => C v u where
  zero_left := h.zero_right
  zero_right := h.zero_left
  one_left := h.one_right
  one_right := h.one_left
  two_increasing _ _ _ _ hu₁ hu₁₂ hu₂ hv₁ hv₁₂ hv₂ := by
    have := h.two_increasing hv₁ hv₁₂ hv₂ hu₁ hu₁₂ hu₂
    linarith

-- A copula is nondecreasing in its first argument on the square.
theorem mono_left (h : IsCopula C) {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : C u₁ v ≤ C u₂ v := by
  have := h.two_increasing hu₁ hu₁₂ hu₂ le_rfl hv.1 hv.2
  rw [h.zero_right u₁ ⟨hu₁, hu₁₂.trans hu₂⟩, h.zero_right u₂ ⟨hu₁.trans hu₁₂, hu₂⟩] at this
  linarith

-- A copula is `1`-Lipschitz in its first argument on the square.
theorem sub_le_left (h : IsCopula C) {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : C u₂ v - C u₁ v ≤ u₂ - u₁ := by
  have := h.two_increasing hu₁ hu₁₂ hu₂ hv.1 hv.2 le_rfl
  rw [h.one_right u₁ ⟨hu₁, hu₁₂.trans hu₂⟩, h.one_right u₂ ⟨hu₁.trans hu₁₂, hu₂⟩] at this
  linarith

-- A copula is nondecreasing in its second argument on the square.
theorem mono_right (h : IsCopula C) {u v₁ v₂ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv₁ : 0 ≤ v₁)
    (hv₁₂ : v₁ ≤ v₂) (hv₂ : v₂ ≤ 1) : C u v₁ ≤ C u v₂ :=
  h.swap.mono_left hv₁ hv₁₂ hv₂ hu

-- A copula is `1`-Lipschitz in its second argument on the square.
theorem sub_le_right (h : IsCopula C) {u v₁ v₂ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv₁ : 0 ≤ v₁)
    (hv₁₂ : v₁ ≤ v₂) (hv₂ : v₂ ≤ 1) : C u v₂ - C u v₁ ≤ v₂ - v₁ :=
  h.swap.sub_le_left hv₁ hv₁₂ hv₂ hu

-- A copula is nonnegative on the square.
theorem nonneg (h : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ C u v := by
  have := h.mono_left le_rfl hu.1 hu.2 hv
  rwa [h.zero_left v hv] at this

-- A copula lies below its first argument on the square.
theorem le_left (h : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    C u v ≤ u := by
  have := h.mono_right hu hv.1 hv.2 le_rfl
  rwa [h.one_right u hu] at this

-- A copula lies below its second argument on the square.
theorem le_right (h : IsCopula C) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    C u v ≤ v :=
  h.swap.le_left hv hu

end IsCopula

/-- **The product `u v` is a copula.** The function `(u, v) ↦ u v` satisfies `IsCopula`: it is
grounded, has uniform margins and is 2-increasing on `[0, 1]²`.

Source: standard; `u v` is known as the independence copula. -/
theorem isCopula_mul : IsCopula fun u v : ℝ => u * v where
  zero_left _ _ := zero_mul _
  zero_right _ _ := mul_zero _
  one_left _ _ := one_mul _
  one_right _ _ := mul_one _
  two_increasing u₁ u₂ v₁ v₂ _ hu₁₂ _ _ hv₁₂ _ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu₁₂) (sub_nonneg.2 hv₁₂)]

/-- **The minimum `min u v` is a copula.** The function `(u, v) ↦ min u v` satisfies `IsCopula`:
it is grounded, has uniform margins and is 2-increasing on `[0, 1]²`.

Source: standard; `min u v` is known as the comonotone copula. -/
theorem isCopula_min : IsCopula fun u v : ℝ => min u v where
  zero_left _ hv := min_eq_left hv.1
  zero_right _ hu := min_eq_right hu.1
  one_left _ hv := min_eq_right hv.2
  one_right _ hu := min_eq_left hu.2
  two_increasing u₁ u₂ v₁ v₂ _ hu₁₂ _ _ hv₁₂ _ := by
    rcases le_total u₁ v₁ with h₁ | h₁ <;> rcases le_total u₁ v₂ with h₂ | h₂ <;>
      rcases le_total u₂ v₁ with h₃ | h₃ <;> rcases le_total u₂ v₂ with h₄ | h₄ <;>
      simp only [min_eq_left, min_eq_right, h₁, h₂, h₃, h₄] <;> linarith

/-! ### The probability integral transform -/

-- A probability measure on `ℝ` with a continuous distribution function has no atoms, and the mass
-- of `(-∞, x)` is the distribution function at `x`.
private theorem measureReal_singleton_of_continuous (m : Measure ℝ) [IsProbabilityMeasure m]
    (hm : Continuous (cdf m)) (x : ℝ) : m.real {x} = 0 := by
  rw [measureReal_def,
    (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero m x).1 hm.continuousAt,
    ENNReal.toReal_zero]

-- The distributional transform of a law with a continuous distribution function is that
-- distribution function.
private theorem distribTransform_eq_cdf (m : Measure ℝ) [IsProbabilityMeasure m]
    (hm : Continuous (cdf m)) (x θ : ℝ) : distribTransform m x θ = cdf m x := by
  have hs := measureReal_singleton_of_continuous m hm x
  rw [distribTransform, hs, mul_zero, add_zero, ProbabilityTheory.cdf_eq_real, ← Iio_union_right,
    measureReal_union (disjoint_singleton_right.2 (lt_irrefl x)) (measurableSet_singleton x), hs,
    add_zero]

/-- **Probability integral transform.** Let `m` be a probability measure on `ℝ` whose distribution
function `F = cdf m` is continuous. Then `F` pushes `m` forward to the uniform law on `[0, 1]`
(Lebesgue measure restricted to `[0, 1]`): if `X` has law `m`, then `F(X)` is uniform on `[0, 1]`.

It extends `QuantileLink.cdf_pushforward_eq_volume_restrict_Icc`, which also assumes `F` strictly
increasing, and is the case of a continuous `F` of `map_distribTransform_prod`.

Source: the case of a continuous distribution function of L. Rüschendorf, *On the distributional
transform, Sklar's theorem, and the empirical copula process*, J. Statist. Plann. Inference 139
(2009), 3921–3927, Proposition 2.1, as quoted in F. Oertel, *An analysis of the Rüschendorf
transform - with a view towards Sklar's Theorem*, arXiv:1312.4997v3, §1. -/
theorem map_cdf_eq_uniform (m : Measure ℝ) [IsProbabilityMeasure m] (hm : Continuous (cdf m)) :
    m.map (fun x => cdf m x) = volume.restrict (Icc (0 : ℝ) 1) := by
  have h := map_distribTransform_prod m
  have hfun : (fun q : ℝ × unitInterval => distribTransform m q.1 q.2) =
      (fun x => cdf m x) ∘ Prod.fst := by
    funext q
    exact distribTransform_eq_cdf m hm q.1 q.2
  rw [hfun, ← Measure.map_map (monotone_cdf m).measurable measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul] at h
  exact h

-- The mass of `{x | F x ≤ u}` is `u` for `u ∈ [0, 1]`, when `F` is continuous.
private theorem measure_cdf_le_eq (m : Measure ℝ) [IsProbabilityMeasure m] (hm : Continuous (cdf m))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : m {x | cdf m x ≤ u} = ENNReal.ofReal u := by
  have h := congrArg (fun ν : Measure ℝ => ν (Iic u)) (map_cdf_eq_uniform m hm)
  rw [Measure.map_apply (monotone_cdf m).measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic] at h
  have hI : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans hu.2⟩
  rw [hI, Real.volume_Icc, sub_zero] at h
  exact h

-- The set `{x | F x ≤ F t}` differs from `(-∞, t]` by a null set, when `F` is continuous.
private theorem measure_cdf_le_cdf_diff_Iic (m : Measure ℝ) [IsProbabilityMeasure m]
    (hm : Continuous (cdf m)) (t : ℝ) : m ({x | cdf m x ≤ cdf m t} \ Iic t) = 0 := by
  have hsub : Iic t ⊆ {x | cdf m x ≤ cdf m t} := fun x hx => monotone_cdf m hx
  rw [measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top m _),
    measure_cdf_le_eq m hm ⟨cdf_nonneg m t, cdf_le_one m t⟩, ofReal_cdf, tsub_self]

/-! ### Sklar's theorem for continuous margins -/

-- Inclusion–exclusion for the mass of a product rectangle with nested sides.
private theorem measureReal_prod_sub_nonneg (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {A₁ A₂ B₁ B₂ : Set ℝ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    0 ≤ μ.real (A₂ ×ˢ B₂) - μ.real (A₂ ×ˢ B₁) - μ.real (A₁ ×ˢ B₂) + μ.real (A₁ ×ˢ B₁) := by
  have hsplit (A : Set ℝ) (hA' : MeasurableSet A) :
      μ.real (A ×ˢ B₂) = μ.real (A ×ˢ B₁) + μ.real (A ×ˢ (B₂ \ B₁)) := by
    rw [← measureReal_union _ (hA'.prod (hB₂.diff hB₁)), ← prod_union, union_sdiff_cancel hB]
    exact disjoint_prod.2 (Or.inr disjoint_sdiff_right)
  rw [hsplit A₂ hA₂, hsplit A₁ hA₁]
  have := measureReal_mono (μ := μ) (prod_mono hA (subset_refl (B₂ \ B₁)))
  linarith

-- The joint distribution function of `(F_T(T), F_C(C))` for a joint law `μ` of `(T, C)`.
private noncomputable def copulaOf (μ : Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  μ.real ({x | cdf μ.fst x ≤ u} ×ˢ {y | cdf μ.snd y ≤ v})

-- With continuous margins, `copulaOf μ` is a copula.
private theorem isCopula_copulaOf (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hT : Continuous (cdf μ.fst)) (hC : Continuous (cdf μ.snd)) : IsCopula (copulaOf μ) := by
  have hmT : ∀ u, MeasurableSet {x | cdf μ.fst x ≤ u} := fun u =>
    (monotone_cdf μ.fst).measurable measurableSet_Iic
  have hmC : ∀ v, MeasurableSet {y | cdf μ.snd y ≤ v} := fun v =>
    (monotone_cdf μ.snd).measurable measurableSet_Iic
  -- Mass of a strip `{F_T(T) ≤ u} × ℝ` and `ℝ × {F_C(C) ≤ v}`.
  have hstripT : ∀ u ∈ Icc (0 : ℝ) 1, μ.real ({x | cdf μ.fst x ≤ u} ×ˢ univ) = u := by
    intro u hu
    rw [measureReal_def, prod_univ, ← Measure.fst_apply (hmT u), measure_cdf_le_eq _ hT hu,
      ENNReal.toReal_ofReal hu.1]
  have hstripC : ∀ v ∈ Icc (0 : ℝ) 1, μ.real (univ ×ˢ {y | cdf μ.snd y ≤ v}) = v := by
    intro v hv
    rw [measureReal_def, univ_prod, ← Measure.snd_apply (hmC v), measure_cdf_le_eq _ hC hv,
      ENNReal.toReal_ofReal hv.1]
  have hone_T : {x | cdf μ.fst x ≤ 1} = univ := eq_univ_of_forall fun x => cdf_le_one _ x
  have hone_C : {y | cdf μ.snd y ≤ 1} = univ := eq_univ_of_forall fun y => cdf_le_one _ y
  refine ⟨fun v hv => ?_, fun u hu => ?_, fun v hv => ?_, fun u hu => ?_, ?_⟩
  · refine le_antisymm ?_ measureReal_nonneg
    calc copulaOf μ 0 v ≤ μ.real ({x | cdf μ.fst x ≤ 0} ×ˢ univ) :=
          measureReal_mono (prod_mono subset_rfl (subset_univ _))
      _ = 0 := hstripT 0 ⟨le_rfl, zero_le_one⟩
  · refine le_antisymm ?_ measureReal_nonneg
    calc copulaOf μ u 0 ≤ μ.real (univ ×ˢ {y | cdf μ.snd y ≤ 0}) :=
          measureReal_mono (prod_mono (subset_univ _) subset_rfl)
      _ = 0 := hstripC 0 ⟨le_rfl, zero_le_one⟩
  · rw [copulaOf, hone_T, hstripC v hv]
  · rw [copulaOf, hone_C, hstripT u hu]
  · intro u₁ u₂ v₁ v₂ _ hu₁₂ _ _ hv₁₂ _
    exact measureReal_prod_sub_nonneg μ (hmT u₁) (hmT u₂) (hmC v₁) (hmC v₂)
      (fun x hx => le_trans hx hu₁₂) (fun y hy => le_trans hy hv₁₂)

-- With continuous margins, `μ(T ≤ t, C ≤ c) = copulaOf μ (F_T t) (F_C c)`.
private theorem measureReal_Iic_prod_eq_copulaOf (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hT : Continuous (cdf μ.fst)) (hC : Continuous (cdf μ.snd)) (t c : ℝ) :
    μ.real (Iic t ×ˢ Iic c) = copulaOf μ (cdf μ.fst t) (cdf μ.snd c) := by
  set A := {x | cdf μ.fst x ≤ cdf μ.fst t}
  set B := {y | cdf μ.snd y ≤ cdf μ.snd c}
  have hA : Iic t ⊆ A := fun x hx => monotone_cdf _ hx
  have hB : Iic c ⊆ B := fun y hy => monotone_cdf _ hy
  have hAm : MeasurableSet (A \ Iic t) :=
    ((monotone_cdf μ.fst).measurable measurableSet_Iic).diff measurableSet_Iic
  have hBm : MeasurableSet (B \ Iic c) :=
    ((monotone_cdf μ.snd).measurable measurableSet_Iic).diff measurableSet_Iic
  have hnull : μ ((A ×ˢ B) \ (Iic t ×ˢ Iic c)) = 0 := by
    refine measure_mono_null (t := ((A \ Iic t) ×ˢ univ) ∪ (univ ×ˢ (B \ Iic c))) ?_ ?_
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
      by_cases hxt : x ∈ Iic t
      · exact Or.inr ⟨mem_univ _, hy, fun hyc => hxy ⟨hxt, hyc⟩⟩
      · exact Or.inl ⟨⟨hx, hxt⟩, mem_univ _⟩
    · refine measure_union_null ?_ ?_
      · rw [prod_univ, ← Measure.fst_apply hAm]
        exact measure_cdf_le_cdf_diff_Iic _ hT t
      · rw [univ_prod, ← Measure.snd_apply hBm]
        exact measure_cdf_le_cdf_diff_Iic _ hC c
  rw [copulaOf]
  refine (measureReal_congr ?_).symm
  refine (ae_eq_set.2 ⟨hnull, ?_⟩)
  rw [sdiff_eq_empty.2 (prod_mono hA hB), measure_empty]

/-- **Sklar's theorem for continuous margins.** Let `μ` be a probability measure on `ℝ × ℝ`, the
joint law of a pair `(T, C)`, whose marginal distribution functions `F_T = cdf μ.fst` and
`F_C = cdf μ.snd` are continuous. Then there is a copula `𝒞` (`IsCopula`) with
`P(T ≤ t, C ≤ c) = 𝒞(F_T(t), F_C(c))` for all real `t, c`, and it is unique on `[0, 1]²`: every
copula `𝒞'` with the same property agrees with `𝒞` at every point of `[0, 1]²`.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 2,
equation (2.2) and the sentence before it, where it is attributed to Sklar (1959). -/
theorem exists_unique_isCopula_measureReal_Iic_prod (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hT : Continuous (cdf μ.fst)) (hC : Continuous (cdf μ.snd)) :
    ∃ 𝒞 : ℝ → ℝ → ℝ, IsCopula 𝒞 ∧ (∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c)) ∧
      ∀ 𝒞' : ℝ → ℝ → ℝ, IsCopula 𝒞' →
        (∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞' (cdf μ.fst t) (cdf μ.snd c)) →
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 𝒞' u v = 𝒞 u v := by
  refine ⟨copulaOf μ, isCopula_copulaOf μ hT hC, measureReal_Iic_prod_eq_copulaOf μ hT hC, ?_⟩
  intro 𝒞' h' hμ' u hu v hv
  have h := isCopula_copulaOf μ hT hC
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [h'.zero_left v hv, h.zero_left v hv]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [h'.one_left v hv, h.one_left v hv]
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [h'.zero_right u hu, h.zero_right u hu]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [h'.one_right u hu, h.one_right u hu]
  obtain ⟨t, rfl⟩ : ∃ t, cdf μ.fst t = u :=
    ⟨cdfQuantile μ.fst u, cdf_cdfQuantile_eq_of_continuous μ.fst hT ⟨hu0, hu1⟩⟩
  obtain ⟨c, rfl⟩ : ∃ c, cdf μ.snd c = v :=
    ⟨cdfQuantile μ.snd v, cdf_cdfQuantile_eq_of_continuous μ.snd hC ⟨hv0, hv1⟩⟩
  rw [← hμ' t c, measureReal_Iic_prod_eq_copulaOf μ hT hC]

end MathlibExt.Probability
