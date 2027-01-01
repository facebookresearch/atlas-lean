/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ChartScaling
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.NearMaximal

/-!
# Local subsolutions are bounded by nearly maximal global subsolutions

On a Hausdorff complex manifold, fix a positive (1,1)-form `χ`, a positive top form `μ`,
`lam, κ > 0` and a subsolution `v` such that every subsolution `w` satisfies `w ≤ v + κ / 2`. On a
closed chart ball of positive radius contained in the chart target, let `g` be continuous, smooth
inside, with `g ≤ v` on the sphere and, inside, `χ + d dᶜ g ≥ 0` and
`formDet (χ + d dᶜ g) ≥ exp (lam * (v + 2 * κ))` times the chart density of `μ`. Then `g ≤ v + κ` on
the closed ball (`local_le`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem contMDiffAt_of_inChart {w : M → ℝ} {a : M} {x : M} (hx : x ∈ (realChart n a).source)
    {g : En n → ℝ}
    (hg : ContDiffAt ℝ ∞ g (realChart n a x)) (hw : ∀ᶠ y in 𝓝 x, w y = g (realChart n a y)) :
    ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) ∞ w x := by
  have h1 : ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, En n) ∞ (realChart n a) x :=
    contMDiffAt_extChartAt' (by simpa using hx)
  have h2 : ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ g (realChart n a y)) x :=
    (hg.contMDiffAt).comp x h1
  exact h2.congr_of_eventuallyEq hw

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem inChart_eventually {w : M → ℝ} {a : M} {x : M} (hx : x ∈ (realChart n a).source)
    {g : En n → ℝ}
    (hw : ∀ᶠ y in 𝓝 x, w y = g (realChart n a y)) : inChart n w a =ᶠ[𝓝 (realChart n a x)] g := by
  have hz := (realChart n a).map_source hx
  have hc : ContinuousAt (realChart n a).symm (realChart n a x) := continuousAt_extChartAt_symm'' hz
  have h1 : ∀ᶠ y in 𝓝 ((realChart n a).symm (realChart n a x)), w y = g (realChart n a y) := by
    rw [(realChart n a).left_inv hx]; exact hw
  filter_upwards [hc.eventually h1, extChartAt_target_mem_nhds' hz] with y hy hy2
  rw [inChart, hy, (realChart n a).right_inv hy2]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem ddcAt_congr {v w : M → ℝ} {x : M} (hvw : v =ᶠ[𝓝 x] w) :
    ddcAt (n := n) v x = ddcAt (n := n) w x := by
  have hc : ContinuousAt (realChart n x).symm (realChart n x x) :=
    continuousAt_extChartAt_symm'' (mem_extChartAt_target x)
  have h1 : ∀ᶠ y in 𝓝 ((realChart n x).symm (realChart n x x)), v y = w y :=
    by rw [extChartAt_to_inv]; exact hvw
  exact ddcEuclid_congr (hc.eventually h1)

variable (R : RealCoordinateMap n) (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

include R hχ hμ

omit [ExteriorTheory ℝ (En n) M] in
theorem local_le [T2Space M] {lam : ℝ} (hlam : 0 < lam) {v : M → ℝ} (hv : IsSubsolution χ h μ lam v)
    {κ : ℝ} (hκ : 0 < κ) (hmax : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) {a : M}
    {τ : ℝ} (hτ : 0 < τ) (hball : Metric.closedBall (realChart n a a) τ ⊆ (realChart n a).target)
    {g : En n → ℝ} (hgc : ContinuousOn g (Metric.closedBall (realChart n a a) τ))
    (hgs : ∀ z ∈ Metric.ball (realChart n a a) τ, ContDiffAt ℝ ∞ g z ∧
      (chartForm ℝ (En n) M χ.val a z + ddcEuclid g z,
        lam * (inChart n v a z + 2 * κ) + Real.log (chartTopDensity h μ a z)) ∈ mongeAmpereSet n)
    (hgb : ∀ z ∈ Metric.sphere (realChart n a a) τ, g z ≤ inChart n v a z) :
    ∀ z ∈ Metric.closedBall (realChart n a a) τ, g z ≤ inChart n v a z + κ := by
  set c := realChart n a a with hc
  set D := Metric.closedBall c τ with hD
  have hDc : IsCompact D := isCompact_closedBall c τ
  have hvc : ContinuousOn (inChart n v a) D := (hv.1.inChart_contDiffOn a).continuousOn.mono hball
  have hfc : ContinuousOn (fun z ↦ g z - inChart n v a z) D := hgc.sub hvc
  obtain ⟨z₀, hz₀, hz₀m⟩ := hDc.exists_isMaxOn ⟨c, Metric.mem_closedBall_self hτ.le⟩ hfc
  set m := g z₀ - inChart n v a z₀ with hm
  have hle : ∀ z ∈ D, g z ≤ inChart n v a z + m := fun z hz ↦ by
    have : g z - inChart n v a z ≤ m := hz₀m hz
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, hz₁, hz₁'⟩ := hcon
  have hmκ : κ < m := by have := hle z₁ hz₁; linarith
  set ε := min ((m - κ) / 2) (κ / 8) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (m - κ) / 2 := min_le_left _ _
  have hε2 : ε ≤ κ / 8 := min_le_right _ _
  let b : En n → ℝ := fun z ↦ g z - (m - κ)
  -- the set where the local subsolution is relevant
  let Z : Set (En n) := {z ∈ D | (m - κ) / 2 ≤ g z - inChart n v a z}
  have hZc : IsCompact Z := hDc.of_isClosed_subset
    (hfc.preimage_isClosed_of_isClosed hDc.isClosed isClosed_Ici) fun z hz ↦ hz.1
  have hZD : Z ⊆ Metric.ball c τ := fun z hz ↦ by
    have h1 := hz.1
    rw [Metric.mem_ball]
    refine lt_of_le_of_ne h1 fun h2 ↦ ?_
    have h3 := hgb z h2
    have h4 := hz.2
    linarith
  have hZt : Z ⊆ (realChart n a).target := fun z hz ↦ hball hz.1
  have hoff : ∀ z ∈ D, z ∉ Z → smoothMax ε (b z) (inChart n v a z) = inChart n v a z :=
    fun z hz hzZ ↦ by
    refine smoothMax_eq_right hε0 ?_
    have h1 : g z - inChart n v a z < (m - κ) / 2 := by
      by_contra h2; exact hzZ ⟨hz, not_lt.mp h2⟩
    simp only [b]; linarith
  set Z' : Set M := (realChart n a).symm '' Z with hZ'
  have hZ'c : IsCompact Z' := hZc.image_of_continuousOn
    ((continuousOn_extChartAt_symm a).mono hZt)
  classical
  let O : Set M := (realChart n a).source ∩ realChart n a ⁻¹' Metric.ball c τ
  have hOo : IsOpen O := isOpen_extChartAt_preimage' a Metric.isOpen_ball
  let w : M → ℝ := fun x ↦ if x ∈ O then smoothMax ε (b (realChart n a x)) (v x) else v x
  have hloc : ∀ x ∈ (realChart n a).source, inChart n v a (realChart n a x) = v x := fun x hx ↦ by
    rw [inChart, (realChart n a).left_inv hx]
  have hw1 : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, w y =
      (fun z ↦ smoothMax ε (b z) (inChart n v a z)) (realChart n a y) := fun x hx ↦ by
    filter_upwards [hOo.mem_nhds hx] with y hy
    simp only [w]
    rw [ite_eq_left hy, hloc y hy.1]
  have hw2 : ∀ x, x ∉ Z' → w x = v x := fun x hx ↦ by
    simp only [w]
    by_cases hxO : x ∈ O
    · rw [ite_eq_left hxO, ← hloc x hxO.1]
      refine hoff _ (Metric.ball_subset_closedBall hxO.2) fun h1 ↦ hx ⟨_, h1, ?_⟩
      exact (realChart n a).left_inv hxO.1
    · rw [ite_eq_right hxO]
  have hOZ : ∀ x ∉ O, x ∉ Z' := fun x hx ↦ by
    rintro ⟨z, hz, rfl⟩
    refine hx ⟨(realChart n a).map_target (hZt hz), ?_⟩
    rw [mem_preimage, (realChart n a).right_inv (hZt hz)]
    exact hZD hz
  have hw3 : ∀ x ∉ O, w =ᶠ[𝓝 x] v := fun x hx ↦ by
    filter_upwards [hZ'c.isClosed.isOpen_compl.mem_nhds (hOZ x hx)] with y hy using hw2 y hy
  have hzt : ∀ x ∈ O, realChart n a x ∈ (realChart n a).target :=
    fun x hx ↦ (realChart n a).map_source hx.1
  have hbs : ∀ x ∈ O, ContDiffAt ℝ ∞ b (realChart n a x) := fun x hx ↦
    (hgs _ hx.2).1.sub contDiffAt_const
  have hvs : ∀ x ∈ O, ContDiffAt ℝ ∞ (inChart n v a) (realChart n a x) := fun x hx ↦
    hv.1.inChart_contDiffAt (hzt x hx)
  have hgs' : ∀ x ∈ O, ContDiffAt ℝ ∞ (fun z ↦ smoothMax ε (b z) (inChart n v a z))
    (realChart n a x) :=
    fun x hx ↦ smoothMax_contDiffAt (m := ⊤) (hbs x hx) (hvs x hx) ε
  have hws : Smooth n w := fun x ↦ by
    by_cases hx : x ∈ O
    · exact contMDiffAt_of_inChart hx.1 (hgs' x hx) (hw1 x hx)
    · exact (hv.1 x).congr_of_eventuallyEq (hw3 x hx)
  have hsub : IsSubsolution χ h μ lam fun x ↦ w x - ε := by
    refine ⟨hws.sub_const ε, fun x ↦ ?_⟩
    by_cases hx : x ∈ O
    · set z := realChart n a x with hz
      have hxz : (realChart n a).symm z = x := (realChart n a).left_inv hx.1
      set q := smoothMaxWeight ε (b z) (inChart n v a z) with hq
      have hq0 : 0 ≤ q := smoothStep_nonneg _
      have k1 : (chartForm ℝ (En n) M χ.val a z + ddcEuclid b z,
          lam * (inChart n v a z + 2 * κ) + Real.log (chartTopDensity h μ a z))
            ∈ mongeAmpereSet n := by
        have e : ddcEuclid b z = ddcEuclid g z :=
          ddcEuclid_sub_const ((hgs z hx.2).1.of_le (by simp)) (m - κ)
        rw [e]; exact (hgs z hx.2).2
      have k2 : (chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n v a) z,
          lam * inChart n v a z + Real.log (chartTopDensity h μ a z)) ∈ mongeAmpereSet n :=
        (isSubsolutionAt_iff_isSubsolutionInChart R χ (fun x ↦ (hχ x).1) h μ hμ lam hv.1
          (hzt x hx)).mp (hv.2 _)
      have k3 := mongeAmpereSet_smoothMax ((hbs x hx).of_le (by simp)) ((hvs x hx).of_le (by simp))
        hε0 k1 k2
      rw [← hq, ← ddcEuclid_congr (inChart_eventually hx.1 (hw1 x hx))] at k3
      have k4 : ((1 : ℝ) • chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n w a) z,
          (lam * inChart n v a z + q * lam * (2 * κ)) + Real.log (chartTopDensity h μ a z))
            ∈ mongeAmpereSet n := by
        rw [one_smul]
        convert k3 using 2
        ring
      have k5 := mongeAmpereSet_transfer R χ (fun x ↦ (hχ x).1) h μ hμ (hzt x hx)
        (hws.inChart_contDiffAt (mem_extChartAt_target _)) k4
      rw [one_smul, hxz] at k5
      refine isSubsolutionAt_sub_const hws k5 ?_
      have k6 : w x = smoothMax ε (b z) (inChart n v a z) := (hw1 x hx).self_of_nhds
      have k7 := smoothMax_le_weight (a := b z) (b := inChart n v a z) hε0
      rw [← hq] at k7
      have k8 : b z ≤ inChart n v a z + κ := by
        have := hle z (Metric.ball_subset_closedBall hx.2)
        simp only [b]; linarith
      have k9 := mul_le_mul_of_nonneg_left k8 hq0
      have k10 : w x - ε ≤ inChart n v a z + q * κ := by rw [k6]; linarith
      have k11 := mul_le_mul_of_nonneg_left k10 hlam.le
      have k12 : 0 ≤ lam * (q * κ) := by positivity
      linarith
    · have e : ddcAt (n := n) w x = ddcAt (n := n) v x := ddcAt_congr (hw3 x hx)
      refine isSubsolutionAt_sub_const hws (s := lam * v x + Real.log (topDensity h μ x)) (by
        rw [e]; exact hv.2 x) ?_
      rw [hw2 x (hOZ x hx)]
      have := mul_pos hlam hε0
      linarith
  have hz₀Z : z₀ ∈ Z := ⟨hz₀, by linarith⟩
  have hz₀t := hZt hz₀Z
  have hx₀ : (realChart n a).symm z₀ ∈ O := by
    refine ⟨(realChart n a).map_target hz₀t, ?_⟩
    rw [mem_preimage, (realChart n a).right_inv hz₀t]; exact hZD hz₀Z
  have h1 := hmax _ hsub ((realChart n a).symm z₀)
  have h2 : w ((realChart n a).symm z₀) = smoothMax ε (b z₀) (inChart n v a z₀) := by
    have := (hw1 _ hx₀).self_of_nhds
    rwa [(realChart n a).right_inv hz₀t] at this
  have h3 := le_smoothMax_left (a := b z₀) (b := inChart n v a z₀) hε0
  have h4 : b z₀ = inChart n v a z₀ + κ := by simp only [b, hm]; ring
  have h5 : inChart n v a z₀ = v ((realChart n a).symm z₀) := rfl
  rw [h2] at h1
  rw [h4] at h3
  rw [h4, ← h5] at h1
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
