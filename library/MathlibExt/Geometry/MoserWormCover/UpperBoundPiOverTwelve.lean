/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
import MathlibExt.Geometry.MoserWormCover.WetzelSector

/-!
# The convex worm cover constant is at most π/12

Wetzel's sector `wetzelSector`, the closed circular sector of radius `1` and angle `30°`, is a
convex universal cover of unit arcs, and its area is `π/12`. The convex worm cover constant, the
infimum of the areas of convex universal covers, is at most `π/12`.

## Main statements

* `MoserConvexWormCoverConstant.wetzelSector_isConvexUniversalCover`: Wetzel's sector is a convex
  universal cover.
* `MoserConvexWormCoverConstant.wetzelSector_volume`: the area of Wetzel's sector is `π/12`.
* `MoserConvexWormCoverConstant.upperBoundPiOverTwelve`: the claim that the convex worm cover
  constant is at most `π/12`.
* `MoserConvexWormCoverConstant.upperBoundPiOverTwelve_holds`: the claim holds.

Source: Optimization Problems, constant 13a; Panraksa and Wichiramala, Wetzel's sector covers unit
arcs (2021); formalized here.
-/

@[expose] public section

open MeasureTheory Set

namespace MoserConvexWormCoverConstant

/-- **Proposition: the convex worm cover constant is at most π/12.** A unit arc is a
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover
constant is the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$
that contain, for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by
a translation. This proposition states that the convex worm cover constant is at most $\pi/12$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundPiOverTwelve : Prop := convexWormCoverConstant ≤ Real.pi / 12

/-- **Wetzel's sector is a convex universal cover.** The closed circular sector of radius $1$ and
angle $30^\circ$ with apex $0$ and symmetric about the positive real axis, that is, the set of
complex numbers $z$ with $|z| \le 1$, $\operatorname{Re} z \ge 0$ and
$|\operatorname{Im} z| \le \tan(\pi/12) \operatorname{Re} z$, is nonempty and convex, and it covers
every unit arc: for every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$
there are an angle $\theta \in \mathbb{R}$ and a point $c \in \mathbb{C}$ such that
$e^{i\theta}\gamma(t) + c$ lies in the sector for every $t \in [0, 1]$. -/
theorem wetzelSector_isConvexUniversalCover : IsConvexUniversalCover wetzelSector := by
  refine ⟨wetzelSectorCovers_holds.nonempty, ?_, wetzelSectorCovers_holds⟩
  have heq : wetzelSector = Metric.closedBall 0 1 ∩ (Complex.reLm ⁻¹' Ici 0 ∩
      ((Real.tan (Real.pi / 12) • Complex.reLm + Complex.imLm) ⁻¹' Ici 0 ∩
        (Real.tan (Real.pi / 12) • Complex.reLm - Complex.imLm) ⁻¹' Ici 0)) := by
    ext z
    simp [wetzelSector, abs_le, neg_le_iff_add_nonneg']
  rw [heq]
  exact (convex_closedBall _ _).inter (((convex_Ici _).linear_preimage _).inter
    (((convex_Ici _).linear_preimage _).inter ((convex_Ici _).linear_preimage _)))

/-- A nonzero complex number `z` lies in `wetzelSector` if and only if `‖z‖ ≤ 1` and
`|arg z| ≤ π / 12`. -/
private theorem mem_wetzelSector_iff {z : ℂ} (hz : z ≠ 0) :
    z ∈ wetzelSector ↔ ‖z‖ ≤ 1 ∧ |z.arg| ≤ Real.pi / 12 := by
  have hpi := Real.pi_pos
  have key (hre : 0 < z.re) :
      |z.im| ≤ Real.tan (Real.pi / 12) * z.re ↔ |z.arg| ≤ Real.pi / 12 := by
    have harg : z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre))
    rw [abs_le, abs_le, ← Real.strictMonoOn_tan.le_iff_le harg ⟨by linarith, by linarith⟩,
      ← Real.strictMonoOn_tan.le_iff_le ⟨by linarith, by linarith⟩ harg, Real.tan_neg,
      Complex.tan_arg, div_le_iff₀ hre, le_div_iff₀ hre, neg_mul]
  refine and_congr_right fun _ => ⟨fun ⟨hre, him⟩ => ?_, fun harg => ?_⟩
  · exact (key (hre.lt_of_ne' fun h => hz (Complex.ext h (by simpa [h] using him)))).1 him
  · have hre : 0 < z.re :=
      (Complex.abs_arg_lt_pi_div_two_iff.1 (by linarith)).resolve_right hz
    exact ⟨hre.le, (key hre).2 harg⟩

/-- **The area of Wetzel's sector is π/12.** The closed circular sector of radius $1$ and angle
$30^\circ$ with apex $0$ and symmetric about the positive real axis, that is, the set of complex
numbers $z$ with $|z| \le 1$, $\operatorname{Re} z \ge 0$ and
$|\operatorname{Im} z| \le \tan(\pi/12) \operatorname{Re} z$, has Lebesgue measure $\pi/12$. -/
theorem wetzelSector_volume : volume wetzelSector = ENNReal.ofReal (Real.pi / 12) := by
  have hpi := Real.pi_pos
  let I := Icc (-(Real.pi / 12)) (Real.pi / 12)
  have hsub : Ioc (0 : ℝ) 1 ×ˢ I ⊆ polarCoord.target :=
    prod_mono Ioc_subset_Ioi_self (Icc_subset_Ioo (by linarith) (by linarith))
  have hpolar : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • wetzelSector.indicator 1 (Complex.polarCoord.symm p) =
        (Ioc (0 : ℝ) 1 ×ˢ I).indicator (fun p => ENNReal.ofReal p.1) p := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Complex.polarCoord.source, Complex.polarCoord z = p :=
      ⟨_, Complex.polarCoord.map_target hp, Complex.polarCoord.right_inv hp⟩
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hiff : (‖z‖, z.arg) ∈ Ioc (0 : ℝ) 1 ×ˢ I ↔ z ∈ wetzelSector := by
      simp [I, mem_wetzelSector_iff hz0, hz0, abs_le]
    rw [Complex.polarCoord.left_inv hz, Complex.polarCoord_apply]
    by_cases h : z ∈ wetzelSector
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      simp
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h), smul_zero]
  calc volume wetzelSector = ∫⁻ z, wetzelSector.indicator 1 z :=
        (lintegral_indicator_one₀ wetzelSector_isConvexUniversalCover.nullMeasurableSet).symm
    _ = ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ I, ENNReal.ofReal p.1 := by
        rw [← Complex.lintegral_comp_polarCoord_symm,
          setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar,
          setLIntegral_indicator (measurableSet_Ioc.prod measurableSet_Icc),
          inter_eq_left.2 hsub]
    _ = (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r) * volume I := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        simpa using lintegral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
          (ν := volume.restrict I) (g := 1) ENNReal.measurable_ofReal.aemeasurable
          aemeasurable_const
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.pi / 6) := by
        congr 1
        · rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioc (0 : ℝ) 1))
            (f := fun r => r) continuous_id.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le),
            ← intervalIntegral.integral_of_le zero_le_one, integral_id]
          norm_num
        · rw [Real.volume_Icc]
          congr 1
          ring
    _ = ENNReal.ofReal (Real.pi / 12) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **The convex worm cover constant is at most π/12.** A unit arc is a continuous
curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover constant,
the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ that contain,
for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by a translation,
is at most $\pi/12$.

Source: Optimization Problems, constant 13a, closed claim `upperBoundPiOverTwelve`.
-/
theorem upperBoundPiOverTwelve_holds : upperBoundPiOverTwelve :=
  convexUpperBound_of_cover (by positivity)
    ⟨wetzelSector, wetzelSector_isConvexUniversalCover, wetzelSector_volume.le⟩

end MoserConvexWormCoverConstant
