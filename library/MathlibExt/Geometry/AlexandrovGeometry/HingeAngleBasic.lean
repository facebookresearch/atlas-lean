/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.HingeAngle
-- The unfolding lemma below needs the body of `HasHingeAngle`, which its module does not expose;
-- that module holds the definition alone.
import all MathlibExt.Geometry.AlexandrovGeometry.HingeAngle

/-!
# Basic properties of the angle of a geodesic hinge

The unfolding lemma for `AlexandrovGeometry.HasHingeAngle` and the bound `0 ≤ θ ≤ π` on the angle
`θ` of a geodesic hinge.

## References

- [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations*
  (§6C)][alexander2023foundationsv6]
-/

public section

namespace AlexandrovGeometry

open Filter Topology

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p x y : X} {γ η : ℝ → X} {θ : ℝ}

/-- **Unfolding the angle of a geodesic hinge.** For a metric space `X` with distance `d`, real
numbers `κ` and `θ`, points `p x y : X` and maps `γ η : ℝ → X`,
`AlexandrovGeometry.HasHingeAngle κ p x y γ η θ` holds exactly when
`γ` is a geodesic segment from `p` to `x` and `η` a geodesic segment from `p` to `y`
(`Metric.IsGeodesicSegment`), `x ≠ p`, `y ≠ p`, and the comparison angle at `p` of `γ s` and `η t`
for curvature `κ` (`AlexandrovGeometry.comparisonAngle κ p (γ s) (η t)`) tends to `θ` as `(s, t)`
tends to `(0, 0)` through the pairs with `0 < s ≤ d(p, x)` and `0 < t ≤ d(p, y)` for which this
comparison angle is admissible (`AlexandrovGeometry.ModelAngleDefined κ p (γ s) (η t)`). -/
theorem hasHingeAngle_iff :
    HasHingeAngle κ p x y γ η θ ↔
      Metric.IsGeodesicSegment γ p x ∧ Metric.IsGeodesicSegment η p y ∧ x ≠ p ∧ y ≠ p ∧
        Tendsto (fun st : ℝ × ℝ => comparisonAngle κ p (γ st.1) (η st.2))
          (𝓝[{st : ℝ × ℝ | st.1 ∈ Set.Ioc 0 (dist p x) ∧ st.2 ∈ Set.Ioc 0 (dist p y) ∧
            ModelAngleDefined κ p (γ st.1) (η st.2)}] (0, 0)) (𝓝 θ) :=
  Iff.rfl

-- For a hinge, the points at distance `ε` from `p` on its two segments give an admissible
-- comparison angle once `ε` is small, so the admissible pairs accumulate at `(0, 0)`.
private theorem mem_closure_admissible (hγ : Metric.IsGeodesicSegment γ p x)
    (hη : Metric.IsGeodesicSegment η p y) (hx : x ≠ p) (hy : y ≠ p) :
    ((0 : ℝ), (0 : ℝ)) ∈ closure {st : ℝ × ℝ | st.1 ∈ Set.Ioc 0 (dist p x) ∧
      st.2 ∈ Set.Ioc 0 (dist p y) ∧ ModelAngleDefined κ p (γ st.1) (η st.2)} := by
  have hpx : 0 < dist p x := dist_pos.2 hx.symm
  have hpy : 0 < dist p y := dist_pos.2 hy.symm
  have hdiag : Tendsto (fun ε : ℝ => (ε, ε)) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    ((continuous_id.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hdiag ?_
  have hκ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < κ → 4 * ε < 2 * Real.pi / √κ := by
    by_cases h : 0 < κ
    · have hc : (0 : ℝ) < 2 * Real.pi / √κ / 4 := by
        have := Real.sqrt_pos.2 h
        positivity
      filter_upwards [(eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with ε hε _
      linarith
    · exact Eventually.of_forall fun _ hpos => absurd hpos h
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hpx).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hpy).filter_mono nhdsWithin_le_nhds, hκ] with ε hε0 hεx hεy hεκ
  have hε0' : (0 : ℝ) < ε := hε0
  have h1 : dist p (γ ε) = ε := hγ.dist_left hε0'.le hεx.le
  have h2 : dist p (η ε) = ε := hη.dist_left hε0'.le hεy.le
  have hab : dist (γ ε) (η ε) ≤ dist p (γ ε) + dist p (η ε) := by
    have := dist_triangle (γ ε) p (η ε)
    rw [dist_comm (γ ε) p] at this
    exact this
  refine ⟨⟨hε0', hεx.le⟩, ⟨hε0', hεy.le⟩, ⟨hab, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := dist_triangle p (η ε) (γ ε)
    rw [dist_comm (η ε) (γ ε)] at this
    linarith
  · have := dist_triangle p (γ ε) (η ε)
    linarith
  · intro hpos
    have := hεκ hpos
    linarith
  · rw [h1]
    exact hε0'
  · rw [h2]
    exact hε0'

/-- **The angle of a geodesic hinge lies in `[0, π]`.** For a metric space `X`, real numbers `κ`
and `θ`, points `p x y : X` and maps `γ η : ℝ → X`, if
`AlexandrovGeometry.HasHingeAngle κ p x y γ η θ` holds, that is, `γ` and `η` form a hinge at `p`
whose angle for curvature `κ` exists and equals `θ`, then `0 ≤ θ ≤ π`.

Source: the bound is stated on the ATLAS roadmap page *Angle of a geodesic hinge*;
[S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations* (§6C,
p. 64)][alexander2023foundationsv6] (published as [S. Alexander, V. Kapovitch and A. Petrunin,
*Alexandrov Geometry: Foundations*, Graduate Studies in Mathematics 236
(2024)][alexander2024foundations] (not read; unverified)) defines the angle but does not state the
bound; derived here. -/
theorem HasHingeAngle.mem_Icc (h : HasHingeAngle κ p x y γ η θ) : θ ∈ Set.Icc 0 Real.pi := by
  obtain ⟨hγ, hη, hx, hy, hlim⟩ := hasHingeAngle_iff.1 h
  have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_admissible (κ := κ) hγ hη hx hy)
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun _ =>
    ⟨modelAngle_nonneg _ _ _ _, modelAngle_le_pi _ _ _ _⟩)

end AlexandrovGeometry
