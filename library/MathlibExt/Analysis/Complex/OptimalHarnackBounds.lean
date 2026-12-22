/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
public import MathlibExt.Analysis.PDE.HarmonicDecay
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import MathlibExt.Analysis.Complex.LogNormHarmonicPlane

/-!
# Sharp Harnack bounds on concentric discs

On each smaller circle the Poisson kernel bounds the weighted average of the nonnegative
boundary data above and below. Letting the circle radius increase gives the bounds without
assuming any boundary regularity on the original disc.

## References

* [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
  (§7.2.3, Theorem 7.2.7, pp. 179–180)][lebl2026gcca]
-/

namespace WantedExt.Analysis.OptimalHarnackBoundsWanted

open MathlibExt.Analysis.AMR22Problem3027Wanted
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted
open Complex Filter InnerProductSpace Laplacian Metric Set
open scoped Topology

private noncomputable abbrev coord := Complex.orthonormalBasisOneI.repr

-- In the real coordinates of the disc, the trace of the Hessian is the complex-plane Laplacian.
private lemma trace_eq_laplacian (u : ℂ → ℝ) (z : ℂ) :
    ∑ i : Fin 2, iteratedFDeriv ℝ 2 (fun x ↦ u (coord.symm x)) (coord z)
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] = Δ u z := by
  have h := congrFun
    (MathlibExt.Analysis.Complex.LogNormHarmonicPlaneWanted.laplacian_comp_linearIsometryEquiv
      u coord.symm) (coord z)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ coord.symm)
    (EuclideanSpace.basisFun (Fin 2) ℝ)] at h
  simpa [Function.comp_def] using h

-- Transport both the regularity and the trace condition across the coordinate isometry.
private lemma harmonic_coordinates {D : Set ℂ} (hD : IsOpen D) (u : ℂ → ℝ) :
    IsHarmonicOn (coord '' D) (fun x ↦ u (coord.symm x)) ↔ HarmonicOnNhd u D := by
  have smooth (z : ℂ) : ContDiffAt ℝ 2 (fun x ↦ u (coord.symm x)) (coord z) ↔
      ContDiffAt ℝ 2 u z := coord.symm.toContinuousLinearEquiv.contDiffAt_comp_iff
  constructor
  · intro hu z hz
    refine ⟨(smooth z).mp (hu.1.contDiffAt ?_), ?_⟩
    · exact (coord.toHomeomorph.isOpenMap D hD).mem_nhds (mem_image_of_mem _ hz)
    · filter_upwards [hD.mem_nhds hz] with w hw
      exact (trace_eq_laplacian u w).symm.trans (hu.2 _ (mem_image_of_mem _ hw))
  · intro hu
    constructor <;> rintro _ ⟨z, hz, rfl⟩
    · exact ((smooth z).mpr (hu z hz).1).contDiffWithinAt
    · exact (trace_eq_laplacian u z).trans (hu z hz).2.self_of_nhds

-- The kernel estimates at the actual distance imply the uniform estimates for distance at most r.
private lemma kernel_bounds {p w z : ℂ} {s r : ℝ} (hw : w ∈ sphere p s)
    (hz : ‖z - p‖ ≤ r) (hrs : r < s) :
    (s - r) / (s + r) ≤ (herglotzRieszKernel p z w).re ∧
      (herglotzRieszKernel p z w).re ≤ (s + r) / (s - r) := by
  have hz' := mem_ball_iff_norm.mpr (hz.trans_lt hrs)
  have hr := (norm_nonneg (z - p)).trans hz
  have hs := hr.trans_lt hrs
  rw [herglotzRieszKernel_def]
  constructor
  · refine le_trans ?_ (le_re_herglotzRieszKernel hw hz')
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  · refine (re_herglotzRieszKernel_le hw hz').trans ?_
    exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hrs) (by linarith)

-- Average the pointwise estimates on a circle contained in the domain of harmonicity.
private lemma bounds_on_smaller_circle {u : ℂ → ℝ} {p z : ℂ} {r s : ℝ}
    (hu : HarmonicOnNhd u (closedBall p s)) (hn : ∀ w ∈ sphere p s, 0 ≤ u w)
    (hz : ‖z - p‖ ≤ r) (hrs : r < s) :
    (s - r) / (s + r) * u p ≤ u z ∧ u z ≤ (s + r) / (s - r) * u p := by
  have hzs := mem_ball_iff_norm.mpr (hz.trans_lt hrs)
  have hs := abs_of_pos (pos_of_mem_ball hzs)
  let K := re ∘ herglotzRieszKernel p z
  have hi := (hu.continuousOn.mono sphere_subset_closedBall).circleIntegrable
    (pos_of_mem_ball hzs).le
  have hK : CircleIntegrable (K • u) p s := by
    apply hi.continuousOn_smul
    apply continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere ?_)
    simpa only [hs, mem_sphere_iff_norm] using (hz.trans_lt hrs).ne
  have hmean : Real.circleAverage u p s = u p :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa only [hs] using hu)
  have hpoisson : Real.circleAverage (K • u) p s = u z :=
    hu.circleAverage_re_herglotzRieszKernel_smul hzs
  rw [← hmean, ← hpoisson, ← smul_eq_mul, ← smul_eq_mul, ← Real.circleAverage_smul,
    ← Real.circleAverage_smul]
  constructor
  · apply Real.circleAverage_mono hi.const_smul hK
    intro w hw
    rw [hs] at hw
    exact mul_le_mul_of_nonneg_right (kernel_bounds hw hz hrs).1 (hn w hw)
  · apply Real.circleAverage_mono hK hi.const_smul
    intro w hw
    rw [hs] at hw
    exact mul_le_mul_of_nonneg_right (kernel_bounds hw hz hrs).2 (hn w hw)

-- Only radii strictly below R enter the Poisson formula; the constants have limits at R.
private lemma bounds_on_ball {u : ℂ → ℝ} {p z : ℂ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrR : r < R) (hu : HarmonicOnNhd u (ball p R)) (hn : ∀ w ∈ ball p R, 0 ≤ u w)
    (hz : ‖z - p‖ ≤ r) :
    (R - r) / (R + r) * u p ≤ u z ∧ u z ≤ (R + r) / (R - r) * u p := by
  have h : ∀ᶠ s in 𝓝[<] R,
      (s - r) / (s + r) * u p ≤ u z ∧ u z ≤ (s + r) / (s - r) * u p := by
    filter_upwards [Ioo_mem_nhdsLT hrR] with s hs
    exact bounds_on_smaller_circle (hu.mono (closedBall_subset_ball hs.2))
      (fun w hw ↦ hn w (sphere_subset_ball hs.2 hw)) hz hs.1
  have h₁ : ContinuousAt (fun s ↦ (s - r) / (s + r) * u p) R := by
    fun_prop (disch := positivity)
  have h₂ : ContinuousAt (fun s ↦ (s + r) / (s - r) * u p) R := by
    fun_prop (disch := exact (sub_pos.mpr hrR).ne')
  exact ⟨le_of_tendsto h₁.continuousWithinAt (h.mono fun _ hs ↦ hs.1),
    ge_of_tendsto h₂.continuousWithinAt (h.mono fun _ hs ↦ hs.2)⟩

-- The fixed public type names the hypotheses of its two inner universal quantifiers, even
-- though their conclusions do not depend on the proof terms.
set_option linter.unusedVariables false in
/-- **Optimal two-sided Harnack bounds on concentric discs.** Let $u$ be a nonnegative
real harmonic function on the open disc $|z-p|<R$, with $R>0$. If $0<r<R$ and
$|z-p|\le r$, then
$$\frac{R-r}{R+r}u(p)\le u(z)\le\frac{R+r}{R-r}u(p).$$
Harmonicity is expressed in the standard real coordinates $z\mapsto(\operatorname{Re}z,
\operatorname{Im}z)$ of the complex plane.

Both constants are optimal: on the open unit disc, the function
$v(z)=\operatorname{Re}((1+z)/(1-z))$ is positive and harmonic, satisfies $v(0)=1$, and,
for every $0<r<1$, satisfies
$$v(r)=\frac{1+r}{1-r},\qquad v(-r)=\frac{1-r}{1+r}.$$

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
version 1.10 (November 5, 2026), §7.2.3, Theorem 7.2.7 and its proof, pp. 179–180,
with the equality examples on p. 180, https://www.jirka.org/ca/ca.pdf. -/
public theorem optimal_two_sided_harnack_bounds :
    let e := Complex.orthonormalBasisOneI.repr
    (∀ (u : ℂ → ℝ) (p : ℂ) (R r : ℝ)
      (hR : 0 < R)
      (hu : IsHarmonicOn (Metric.ball (e p) R) (fun x ↦ u (e.symm x)))
      (hu_nonneg : ∀ w ∈ Metric.ball p R, 0 ≤ u w)
      (hr : 0 < r) (hrR : r < R) (z : ℂ) (hz : ‖z - p‖ ≤ r),
      (R - r) / (R + r) * u p ≤ u z ∧
        u z ≤ (R + r) / (R - r) * u p) ∧
    (let v : ℂ → ℝ := fun z ↦ ((1 + z) / (1 - z)).re;
      IsHarmonicOn (e '' unitDisk) (fun x ↦ v (e.symm x)) ∧
      (∀ z ∈ unitDisk, 0 < v z) ∧
      v 0 = 1 ∧
      ∀ (r : ℝ) (hr : 0 < r) (hr1 : r < 1),
        v (r : ℂ) = (1 + r) / (1 - r) ∧
          v (-(r : ℂ)) = (1 - r) / (1 + r)) := by
  constructor
  · intro u p R r hR hu hu_nonneg hr hrR z hz
    apply bounds_on_ball hR hr hrR _ hu_nonneg hz
    apply (harmonic_coordinates isOpen_ball u).mp
    rwa [coord.image_ball]
  · refine ⟨(harmonic_coordinates (D := unitDisk) isOpen_ball
        (fun z ↦ ((1 + z) / (1 - z)).re)).mpr ?_, ?_, by simp, ?_⟩
    · intro z hz
      apply AnalyticAt.harmonicAt_re
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        simp [← h, unitDisk] at hz
      fun_prop (disch := exact hz1)
    · intro z hz
      have h := le_re_herglotzRieszKernel (show (1 : ℂ) ∈ sphere 0 1 by simp) hz
      simp only [sub_zero] at h
      exact (div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)) (by positivity)).trans_le h
    · intro r _ _
      simp only [← ofReal_one, ← ofReal_neg, ← ofReal_add, ← ofReal_sub, ← ofReal_div,
        ofReal_re, sub_neg_eq_add, ← sub_eq_add_neg, and_self]

end WantedExt.Analysis.OptimalHarnackBoundsWanted
