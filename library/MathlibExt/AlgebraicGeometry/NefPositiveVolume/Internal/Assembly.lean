/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.NefClass
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.KahlerCurrent
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.PositiveTest

/-!
# Kähler currents in nef classes of positive volume

Assume `ExteriorTheory`, `WedgeTheory`, `CurrentDifferentialTheory` and `IntegrationTheory` for the
chosen coordinates and atlas. On a compact connected Hausdorff complex manifold of positive
dimension with finite-dimensional second real de Rham cohomology and a Kähler form `eta`, a closed
real two-form whose class lies in the closure of the Kähler cone and whose top power has positive
integral represents the class of a closed current of type (1,1) which dominates a positive multiple
of `eta` (`exists_kahler_current`).

The plan is that of I. Chiose, *The Kähler rank of compact complex manifolds*, J. Geom. Anal. 26
(2016), arXiv:1308.2043v1, Section 3 and Remark 3.5. For a small `t > 0` there is a Kähler form
`χ = alpha + t • eta + dθ`. When `t ∫ eta ∧ β` is subtracted from both sides of the lower bound for
`χ` against `β` satisfying `IsWedgeNonneg`, a bound for `alpha + dθ` remains, still with a positive
factor. The duality of `KahlerCurrent` is applied to this bound.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open Complex Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] (R : RealCoordinateMap n) (A : IntegrationAtlas n M)
  [IntegrationTheory n M R A]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [IntegrationTheory n M R A] in
private theorem topIntegral_power_congr {m m' : ℕ} (h : m = m') (hm : 2 * m = n * 2)
    (hm' : 2 * m' = n * 2) (α : Forms n M 2) :
    topIntegral R A hm (wedgePower n M α m) = topIntegral R A hm' (wedgePower n M α m') := by
  subst h; rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem volume_cont {m : ℕ} (hm : 2 * m = n * 2) (α η : Forms n M 2) :
    Continuous fun t : ℝ ↦ topIntegral R A hm (wedgePower n M (α + t • η) m) := by
  obtain ⟨w, hw⟩ := wedgePower_poly α η m
  have h1 : (fun t : ℝ ↦ topIntegral R A hm (wedgePower n M (α + t • η) m)) =
      fun t ↦ ∑ j ∈ Finset.range (m + 1), t ^ j * topIntegral R A hm (w j) := by
    funext t
    rw [hw t, topIntegral_sum]
    exact Finset.sum_congr rfl fun j _ ↦ topIntegral_smul R A hm _ _
  rw [h1]
  fun_prop

private theorem mixedPower_cont {k : ℕ} (hk : 2 * k + 2 = n * 2) (α η : Forms n M 2) :
    Continuous fun t : ℝ ↦ topIntegral R A hk (mixedPower k (α + t • η) η) := by
  obtain ⟨w, hw⟩ := wedgePower_poly α η k
  let L : Forms n M (2 * k) →ₗ[ℝ] ℝ :=
    { toFun := fun γ ↦ topIntegral R A hk (WedgeTheory.wedge (2 * k) 2 γ η)
      map_add' := fun γ γ' ↦ by
        rw [← topIntegral_add]
        refine topIntegral_eq R A hk hk _ _ fun x ↦ ?_
        rw [formAt_add, formAt_wedge, formAt_wedge, formAt_wedge, ← wedgeVal_add_left]; rfl
      map_smul' := fun c γ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← topIntegral_smul]
        refine topIntegral_eq R A hk hk _ _ fun x ↦ ?_
        rw [formAt_smul, formAt_wedge, formAt_wedge, ← wedgeVal_smul_left]; rfl }
  have h1 : (fun t : ℝ ↦ topIntegral R A hk (mixedPower k (α + t • η) η)) =
      fun t ↦ ∑ j ∈ Finset.range (k + 1), t ^ j * L (w j) := by
    funext t
    have h2 : topIntegral R A hk (mixedPower k (α + t • η) η) = L (wedgePower n M (α + t • η) k) :=
      rfl
    rw [h2, hw t, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [h1]
  fun_prop

private theorem orientConst_pos {k : ℕ} (hk : 2 * k + 2 = n * 2) {χ : Forms n M 2}
    (hχ : ∀ x, Pos (formAt χ.val x))
    (hV : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1))) :
      0 < orientConst R k hk := by
  by_contra h
  push Not at h
  have h1 : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) ≤
      topIntegral R A (p := 2 * (k + 1)) hk ((0 : ℝ) • wedgePower n M χ (k + 1)) := by
    refine topIntegral_mono R A (p := 2 * (k + 1)) (q := 2 * (k + 1)) hk hk _ _ fun x ↦ ?_
    rw [formAt_smul, zero_mul, topDensity_power R hk (hχ x)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg n)) (hχ x).formDet_pos.le
  rw [topIntegral_smul, zero_mul] at h1
  linarith

theorem exists_kahler_current (hn : 0 < n) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [FiniteDimensional ℝ (H2 n M)] [CurrentDifferentialTheory n M] (eta : KahlerStructure n M)
    (alpha : ClosedTwoForms n M)
    (hnef : letI := cohomologyTopology n M
      classOfClosedTwoForm ℝ (Coordinates n) M alpha ∈ closure (kahlerCone n M))
    (hvolume : 0 < integral n M R A
      (castForm n M (Nat.mul_comm 2 n) (wedgePower n M alpha.val n))) :
    ∃ T : Current n M 2, IsTypeOneOneCurrent n M T ∧ IsClosedCurrent n M T ∧
      Represents n M R A hn T alpha ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧ Dominates n M R A hn T eta.form.val epsilon := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set η := eta.form.val with hηd
  have hη : ∀ x, Pos (formAt η.val x) := formAt_kahler ⟨eta.type, eta.positive⟩
  have hηc : d ℝ (En n) M 2 η = 0 := eta.form.property
  have hαc : d ℝ (En n) M 2 alpha.val = 0 := alpha.property
  obtain ⟨k, hkn⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 2 * k + 2 = n * 2 := by omega
  have hV0 : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M alpha.val (k + 1)) := by
    rw [← topIntegral_power_congr R A hkn (Nat.mul_comm 2 n) hk alpha.val]
    exact hvolume
  -- a small parameter
  let V : ℝ → ℝ := fun t ↦
    topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M (alpha.val + t • η) (k + 1))
  let W : ℝ → ℝ := fun t ↦ topIntegral R A hk (mixedPower k (alpha.val + t • η) η)
  have hVc : Continuous V := volume_cont R A (m := k + 1) hk alpha.val η
  have hWc : Continuous W := mixedPower_cont R A hk alpha.val η
  have hV00 : 0 < V 0 := by simpa only [V, zero_smul, add_zero] using hV0
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < V t :=
    (hVc.continuousAt.eventually (lt_mem_nhds hV00)).filter_mono nhdsWithin_le_nhds
  have hfc : Continuous fun t ↦ V t - t * (n * W t) :=
    hVc.sub (continuous_id.mul (continuous_const.mul hWc))
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < V t - t * (n * W t) :=
    (hfc.continuousAt.eventually (lt_mem_nhds (by simpa using hV00))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨hVt, hVWt⟩, ht⟩ := ((ev1.and ev2).and self_mem_nhdsWithin).exists
  replace ht : 0 < t := ht
  obtain ⟨χ, θ, hχ, hχe⟩ := nef_shift eta.form alpha hη hnef ht
  have hχc : d ℝ (En n) M 2 χ.val = 0 := χ.property
  have hac : d ℝ (En n) M 2 (alpha.val + t • η) = 0 := by
    rw [map_add, map_smul, hαc, hηc, smul_zero, add_zero]
  have hVχ : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ.val (k + 1)) = V t := by
    rw [hχe]; exact topIntegral_wedgePower_add_exact R A hac θ hk
  have hWχ : topIntegral R A hk (mixedPower k χ.val η) = W t := by
    rw [hχe]; exact topIntegral_mixedPower_add_exact R A hac hηc θ hk
  have hVχ0 : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ.val (k + 1)) := by
    rw [hVχ]; exact hVt
  have hor := orientConst_pos R A hk hχ hVχ0
  have hWt : 0 < W t := by rw [← hWχ]; exact mixedPower_pos R A hk hor χ.val η hχ hη hVχ0
  have hμ₀ : ∀ x, 0 < topDensity (p := 2 * (k + 1)) hk (wedgePower n M η (k + 1)) x := fun x ↦ by
    have h1 := topDensity_power R hk (hη x)
    have h2 : 0 < orientConst R k hk * n * formDet (formAt η.val x) := by
      have := (hη x).formDet_pos; positivity
    rw [← h1] at h2; exact h2
  obtain ⟨C, hC, hlow⟩ := kahler_lower R A hk hor χ.val η hχ hχc hη hηc hVχ0
    (p := 2 * (k + 1)) hk (wedgePower n M η (k + 1)) hμ₀
  rw [hVχ, hWχ] at hlow
  set ε := V t / (n * W t) - t with hε
  have hε0 : 0 < ε := by
    rw [hε, sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have hq : 2 + (n * 2 - 2) = n * 2 := by omega
  have hq' : n * 2 - 2 + 1 + 1 = n * 2 := by omega
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_current R A hn hq hq' alpha η (fun x ↦ (hη x).1) θ
    (p := 2 * (k + 1)) hk (wedgePower n M η (k + 1)) hμ₀ (ε := ε) hC (fun β hβ s hs ↦ by
      have h1 := hlow hq hq' β hβ s hs
      have h2 : topIntegral R A hq (WedgeTheory.wedge 2 (n * 2 - 2) χ.val β) =
          wedgeIntegralL R A hq (alpha.val + d ℝ (En n) M 1 θ) β + t *
            wedgeIntegralL R A hq η β := by
        rw [wedgeIntegralL_apply, wedgeIntegralL_apply, ← topIntegral_smul, ← topIntegral_add]
        refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
        rw [formAt_add, formAt_smul, formAt_wedge, formAt_wedge, formAt_wedge,
          ← wedgeVal_smul_left, ← wedgeVal_add_left, hχe]
        congr 1
        change ⇑(formAt alpha.val.val x + t • formAt η.val x + formAt (d ℝ (En n) M 1 θ).val x) =
          ⇑(formAt alpha.val.val x + formAt (d ℝ (En n) M 1 θ).val x + t • formAt η.val x)
        congr 1; abel
      rw [h2] at h1
      rw [wedgeIntegralL_apply R A hq η β] at h1 ⊢
      rw [hε, sub_mul]
      linarith)
  exact ⟨T, hT1, hT2, hT3, ε, hε0, fun β hβ ↦ hT4 β (isWedgeNonneg_of_positiveTest R hn hq hβ)⟩

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
