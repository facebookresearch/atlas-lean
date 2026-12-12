/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathlibExt.Analysis.InnerProductSpace.NewtonianKernel

/-!
# Image charge above a grounded conducting plane

The image-charge potential, induced charge, and Coulomb force for a point charge above a
grounded conducting plane, with positive height and vacuum permittivity.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Sections 6-7 and 6-8,
Eqs. (6.28)–(6.30), https://www.feynmanlectures.caltech.edu/II_06.html.
-/

open Filter Topology MeasureTheory Real InnerProductSpace
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Calculus.NormPowTwoSubDimHarmonicWanted

private lemma kernel_harmonic (c x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ c) :
    HarmonicAt (fun y => ‖y - c‖⁻¹) x := by
  have h : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) (x - c) := by
    simpa only [Nat.reduceSub, pow_one, one_div] using
      harmonicOnNhd_one_div_norm_pow_sub_two
        (m := 3) (by norm_num) (x - c) (by simpa using sub_ne_zero.mpr hx)
  refine ⟨h.1.comp (f := fun y => y - c) x (contDiffAt_id.sub contDiffAt_const), ?_⟩
  have heq (y : EuclideanSpace ℝ (Fin 3)) :
      Laplacian.laplacian (fun z => ‖z - c‖⁻¹) y =
        Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖⁻¹) (y - c) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    rw [iteratedFDeriv_comp_sub (f := fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖⁻¹)]
  have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin 3) => y - c) (𝓝 x) (𝓝 (x - c)) :=
    continuousAt_id.sub continuousAt_const
  filter_upwards [ht.eventually h.2] with y hy
  simpa only [heq, Pi.zero_apply] using hy

private lemma kernel_gradient (c x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ c) :
    HasGradientAt (fun y => ‖y - c‖⁻¹)
      (-((‖x - c‖ ^ 2) ^ (-3 / 2 : ℝ)) • (x - c)) x := by
  have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have h := ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const c)).rpow_const (p := (-1 / 2 : ℝ))
      (Or.inl (by simpa using pow_ne_zero 2 hn))
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) => (‖y - c‖ ^ 2) ^ (-1 / 2 : ℝ)) =
      (fun y => ‖y - c‖⁻¹) := by
    funext y
    rw [← rpow_natCast_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  simp only [Function.comp_def, id_eq] at h
  rw [heq] at h
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  norm_num [toDual_apply_apply, innerSL_apply_apply]
  ring

private lemma radial_derivative (A p r : ℝ) (hA : 0 < A) (hp : 1 < p) :
    HasDerivAt (fun r => -(A + r ^ 2) ^ (1 - p) / (2 * (p - 1)))
      (r * (A + r ^ 2) ^ (-p)) r := by
  have h := (((hasDerivAt_id r).pow 2).const_add A).rpow_const
    (p := 1 - p) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hA (sq_nonneg r))))
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  convert h.neg.div_const (2 * (p - 1)) using 1
  rw [show 1 - p - 1 = -p by ring]
  field_simp [sub_ne_zero.mpr hp.ne']
  ring

private lemma radial_tendsto (A p : ℝ) (hp : 1 < p) :
    Tendsto (fun r : ℝ => -(A + r ^ 2) ^ (1 - p) / (2 * (p - 1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => A + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop A (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' : Tendsto (fun r : ℝ => r ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)
  simpa only [Function.comp_def, neg_zero, zero_div] using
    (ht'.comp ht).neg.div_const (2 * (p - 1))

private lemma radial_profile_integral (A p : ℝ) (hA : 0 < A) (hp : 1 < p) :
    IntegrableOn (fun r : ℝ => r * (A + r ^ 2) ^ (-p)) (Set.Ioi 0) ∧
      (∫ r in Set.Ioi (0 : ℝ), r * (A + r ^ 2) ^ (-p)) = A ^ (1 - p) / (2 * (p - 1)) := by
  have hd := fun r (_ : r ∈ Set.Ici (0 : ℝ)) => radial_derivative A p r hA hp
  have hw : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * (A + r ^ 2) ^ (-p) := by
    intro r hr
    exact mul_nonneg hr.le (rpow_nonneg (by positivity) _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hw (radial_tendsto A p hp)
  refine ⟨hi, ?_⟩
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, neg_div, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (radial_tendsto A p hp)

private lemma radial_integral (A p : ℝ) (hA : 0 < A) (hp : 1 < p) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) => (A + ‖u‖ ^ 2) ^ (-p)) ∧
      (∫ u : EuclideanSpace ℝ (Fin 2), (A + ‖u‖ ^ 2) ^ (-p)) =
        π * A ^ (1 - p) / (p - 1) := by
  have hi := radial_profile_integral A p hA hp
  have hie : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 2)) - 1) • (A + r ^ 2) ^ (-p)) (Set.Ioi 0) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
      pow_one, smul_eq_mul] using hi.1
  refine ⟨(integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun r : ℝ => (A + r ^ 2) ^ (-p))).mpr hie, ?_⟩
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (fun r : ℝ => (A + r ^ 2) ^ (-p))]
  have area : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    norm_num [pi_nonneg]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one,
    smul_eq_mul, nsmul_eq_mul, area]
  rw [hi.2]
  field_simp [sub_ne_zero.mpr hp.ne']
  ring

private lemma kernel_decay (c : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x => ‖x - c‖⁻¹)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 0) := by
  have hn : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) atTop := tendsto_comap
  have ht := tendsto_atTop_add_const_right _ (-‖c‖) hn
  have hs : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x - c‖)
      (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) atTop := by
    apply tendsto_atTop_mono (fun x => norm_sub_norm_le x c)
    simpa only [sub_eq_add_neg] using ht
  exact tendsto_inv_atTop_zero.comp hs

private lemma plane_norm_sq (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[u 0, u 1, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, a]‖ ^ 2 =
      a ^ 2 + ‖u‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  ring

private lemma plane_field (a ε₀ q : ℝ) (ha : 0 < a) (hε : 0 < ε₀)
    (u : EuclideanSpace ℝ (Fin 2)) :
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      q / (4 * π * ε₀) * (‖x - !₂[0, 0, a]‖⁻¹ - ‖x - !₂[0, 0, -a]‖⁻¹)
    HasGradientAt φ (gradient φ !₂[u 0, u 1, 0]) !₂[u 0, u 1, 0] ∧
      -gradient φ !₂[u 0, u 1, 0] =
        (-q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) •
          (EuclideanSpace.single 2 1) := by
  let x : EuclideanSpace ℝ (Fin 3) := !₂[u 0, u 1, 0]
  have hx (b : ℝ) (hb : b ≠ 0) : x ≠ !₂[0, 0, b] := by
    intro h
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    apply hb
    simpa [x] using h.symm
  have h1 := kernel_gradient !₂[0, 0, a] x (hx a ha.ne')
  have h2 := kernel_gradient !₂[0, 0, -a] x (hx (-a) (neg_ne_zero.mpr ha.ne'))
  have hh := (h1.hasFDerivAt.sub h2.hasFDerivAt).const_mul (q / (4 * π * ε₀))
  have hg : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        q / (4 * π * ε₀) * (‖z - !₂[0, 0, a]‖⁻¹ - ‖z - !₂[0, 0, -a]‖⁻¹))
      ((q / (4 * π * ε₀)) •
        (-((‖x - !₂[0, 0, a]‖ ^ 2) ^ (-3 / 2 : ℝ)) • (x - !₂[0, 0, a]) -
          -((‖x - !₂[0, 0, -a]‖ ^ 2) ^ (-3 / 2 : ℝ)) • (x - !₂[0, 0, -a]))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_smul, map_sub, Pi.sub_apply] using! hh
  refine ⟨hg.differentiableAt.hasGradientAt, ?_⟩
  rw [hg.gradient]
  have hB : 0 < a ^ 2 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have hs : ‖x - !₂[0, 0, a]‖ ^ 2 = a ^ 2 + u 0 ^ 2 + u 1 ^ 2 := by
    dsimp [x]
    rw [plane_norm_sq]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    ring
  have hi : ‖x - !₂[0, 0, -a]‖ ^ 2 = a ^ 2 + u 0 ^ 2 + u 1 ^ 2 := by
    dsimp [x]
    rw [plane_norm_sq]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    ring
  rw [hs, hi]
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hB.le]
  ext i
  fin_cases i <;>
    simp [x, PiLp.smul_apply]
  field_simp [pi_ne_zero, hε.ne', ne_of_gt (rpow_pos_of_pos hB (3 / 2 : ℝ))]
  ring

private lemma radial_force_integral (a C : ℝ) (ha : 0 < a) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
      (C * (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ)) • (!₂[0, 0, a] - !₂[u 0, u 1, 0])
    Integrable f ∧ (∫ u, f u) = (C * π / (2 * a ^ 3)) • EuclideanSpace.single 2 1 := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
    (C * (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ)) • (!₂[0, 0, a] - !₂[u 0, u 1, 0])
  have hB (u : EuclideanSpace ℝ (Fin 2)) : 0 < a ^ 2 + ‖u‖ ^ 2 := by positivity
  have hnorm (u : EuclideanSpace ℝ (Fin 2)) :
      ‖f u‖ = ‖C‖ * (a ^ 2 + ‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    have hn : ‖(!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)) - !₂[u 0, u 1, 0]‖ =
        (a ^ 2 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← plane_norm_sq a u, norm_sub_rev,
        ← rpow_natCast_mul (norm_nonneg _)]
      norm_num
    calc
      ‖f u‖ = ‖C‖ * ((a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ) *
          (a ^ 2 + ‖u‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        dsimp only [f]
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (rpow_nonneg (hB u).le _), hn]
        ring
      _ = _ := by rw [← rpow_add (hB u)]; norm_num
  have hi : Integrable f := by
    apply ((radial_integral (a ^ 2) (5 / 2) (by positivity) (by norm_num)).1.const_mul ‖C‖).mono'
    · have : Continuous f := by
        dsimp [f]
        have hr : Continuous (fun u : EuclideanSpace ℝ (Fin 2) =>
            (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ)) :=
          (continuous_const.add (continuous_norm.pow 2)).rpow_const
            (fun u => Or.inl (hB u).ne')
        exact (continuous_const.mul hr).smul (by fun_prop)
      exact this.aestronglyMeasurable
    · exact .of_forall fun u => (hnorm u).le
  refine ⟨hi, ?_⟩
  have hc (i : Fin 3) : (∫ u, f u) i = ∫ u, (f u) i :=
    eval_integral_piLp (fun i => hi.eval_piLp i) i
  have hzero (i : Fin 3) (hi' : i ≠ 2) : (∫ u, f u) i = 0 := by
    rw [hc]
    have ho : (fun u : EuclideanSpace ℝ (Fin 2) => (f (-u)) i) = fun u => -(f u) i := by
      funext u
      fin_cases i <;> simp [f, PiLp.smul_apply] at *
    have hn := integral_comp (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (fun u => (f u) i)
    change (∫ u, (f (-u)) i) = ∫ u, (f u) i at hn
    rw [ho, integral_neg] at hn
    linarith
  ext i
  fin_cases i
  · simpa using hzero 0 (by decide)
  · simpa using hzero 1 (by decide)
  · rw [hc]
    simp only [PiLp.smul_apply]
    simp only [Fin.reduceFinMk, Fin.isValue, PiLp.single_eq_same, smul_eq_mul, mul_one]
    change (∫ u, (f u) 2) = C * π / (2 * a ^ 3)
    have heq : (fun u : EuclideanSpace ℝ (Fin 2) => (f u) 2) =
        fun u => (C * a) * (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ) := by
      funext u
      simp [f, PiLp.smul_apply]
      ring
    rw [heq, integral_const_mul, (radial_integral (a ^ 2) 3 (by positivity) (by norm_num)).2]
    norm_num [Real.rpow_neg, Real.rpow_natCast, PiLp.smul_apply]
    field_simp

namespace MathlibExt.Physics

/-- A charge `q : ℝ` at `s = (0, 0, a)`, with `a > 0`, above a grounded plane has on
`H = {x | 0 ≤ x 2 ∧ x ≠ s}` the potential
`φ x = q / (4 * π * ε₀) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)`, where
`sImage = (0, 0, -a)` carries charge `-q`. The vacuum permittivity satisfies `ε₀ > 0`.
Coordinates `0, 1, 2` represent `x₁, x₂, x₃`; `plane u = (u 0, u 1, 0)` parametrizes the
plane with its ordinary two-dimensional Lebesgue measure. Then:

1. `φ` is harmonic in the open upper half-space away from `s`, vanishes on the plane, and
   tends to zero as `‖x‖ → ∞` within `H`.
2. The regular part `regular x = -(q / (4 * π * ε₀)) * ‖x - sImage‖⁻¹` is harmonic on
   the neighbourhood `Metric.ball s a` and agrees on `H` with
   `φ x - q / (4 * π * ε₀ * ‖x - s‖)`.
3. The field `E = -gradient φ` exists on the plane and is normal there, with
   `E₃ = -q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))`.
4. The induced density `σ u = ε₀ * (E (plane u)) 2` equals
   `-q * a / (2 * π * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))`, is integrable,
   and has total charge `-q`.
5. Its Coulomb force integral at `s` is integrable and equals the force of the image charge.
   This force is `-(q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)) • e₃`, has magnitude
   `q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)`, and points strictly downward when `q ≠ 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Sections 6-7 and 6-8,
Eqs. (6.28)–(6.30), https://www.feynmanlectures.caltech.edu/II_06.html. -/
public theorem imageCharge_groundedPlane {a ε₀ : ℝ} (ha : 0 < a) (hε : 0 < ε₀)
    (q : ℝ) :
    let s : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a]
    let sImage : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -a]
    let H : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 2 ∧ x ≠ s}
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      q / (4 * π * ε₀) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)
    let regular : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      -(q / (4 * π * ε₀)) * ‖x - sImage‖⁻¹
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => -gradient φ x
    let plane : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun u => !₂[u 0, u 1, 0]
    let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => ε₀ * (E (plane u)) 2
    let forceDensity : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
      (q * σ u / (4 * π * ε₀ * ‖s - plane u‖ ^ 3)) • (s - plane u)
    let F : EuclideanSpace ℝ (Fin 3) := ∫ u, forceDensity u
    InnerProductSpace.HarmonicOnNhd φ {x | 0 < x 2 ∧ x ≠ s} ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), φ (plane u) = 0) ∧
    Tendsto φ ((comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) ⊓ 𝓟 H) (𝓝 0) ∧
    InnerProductSpace.HarmonicOnNhd regular (Metric.ball s a) ∧
    (∀ x ∈ H, regular x = φ x - q / (4 * π * ε₀ * ‖x - s‖)) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      HasGradientAt φ (-(E (plane u))) (plane u) ∧
      E (plane u) =
        (-q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) • e₃) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      σ u = -q * a / (2 * π * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) ∧
    Integrable σ ∧
    (∫ u, σ u) = -q ∧
    Integrable forceDensity ∧
    F = (q * (-q) / (4 * π * ε₀ * ‖s - sImage‖ ^ 3)) • (s - sImage) ∧
    F = -(q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)) • e₃ ∧
    ‖F‖ = q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2) ∧
    (q ≠ 0 → F 2 < 0)
    := by
  dsimp only
  set s : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a]
  set sImage : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -a]
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 2 ∧ x ≠ s}
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    q / (4 * π * ε₀) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)
  set regular : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    -(q / (4 * π * ε₀)) * ‖x - sImage‖⁻¹
  set E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => -gradient φ x
  set plane : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u => !₂[u 0, u 1, 0]
  set e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => ε₀ * (E (plane u)) 2
  set forceDensity : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
    (q * σ u / (4 * π * ε₀ * ‖s - plane u‖ ^ 3)) • (s - plane u)
  set F : EuclideanSpace ℝ (Fin 3) := ∫ u, forceDensity u
  have hsource : ‖s - sImage‖ = 2 * a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp [s, sImage, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    ring
  have himage (x : EuclideanSpace ℝ (Fin 3)) (hx : 0 ≤ x 2) : x ≠ sImage := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp [sImage] at hc
    linarith
  have hharm : HarmonicOnNhd φ {x | 0 < x 2 ∧ x ≠ s} := by
    intro x hx
    simpa only [φ, Pi.smul_def, smul_eq_mul, Pi.sub_def] using
      ((kernel_harmonic s x hx.2).sub
        (kernel_harmonic sImage x (himage x hx.1.le))).const_smul (c := q / (4 * π * ε₀))
  have hboundary (u : EuclideanSpace ℝ (Fin 2)) : φ (plane u) = 0 := by
    have hn : ‖plane u - s‖ = ‖plane u - sImage‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      dsimp [plane, s, sImage]
      rw [plane_norm_sq, plane_norm_sq]
      simp
    simp [φ, hn]
  have hdecay : Tendsto φ ((comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) ⊓ 𝓟 H)
      (𝓝 0) := by
    simpa only [φ, sub_self, mul_zero] using
      (((kernel_decay s).sub (kernel_decay sImage)).const_mul (q / (4 * π * ε₀))).mono_left
        inf_le_left
  have hregular : HarmonicOnNhd regular (Metric.ball s a) := by
    intro x hx
    have hn : x ≠ sImage := by
      intro heq
      rw [heq, Metric.mem_ball, dist_eq_norm, norm_sub_rev, hsource] at hx
      linarith
    simpa only [regular, Pi.smul_def, smul_eq_mul] using
      (kernel_harmonic sImage x hn).const_smul (c := -(q / (4 * π * ε₀)))
  have hagree (x : EuclideanSpace ℝ (Fin 3)) (_hx : x ∈ H) :
      regular x = φ x - q / (4 * π * ε₀ * ‖x - s‖) := by
    simp only [regular, φ, div_eq_mul_inv, mul_inv_rev]
    ring
  have hfield (u : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt φ (-(E (plane u))) (plane u) ∧
        E (plane u) =
          (-q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) • e₃ := by
    simpa only [φ, E, plane, e₃, s, sImage, neg_neg] using plane_field a ε₀ q ha hε u
  have hsigma (u : EuclideanSpace ℝ (Fin 2)) :
      σ u = -q * a / (2 * π * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ)) := by
    change ε₀ * (E (plane u)) 2 = _
    rw [(hfield u).2]
    simp [e₃, PiLp.smul_apply]
    field_simp
  have hsigma_radial : σ = fun u => (-q * a / (2 * π)) * (a ^ 2 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    funext u
    rw [hsigma]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [← add_assoc, Real.rpow_neg (by positivity)]
    ring
  have hcharge := radial_integral (a ^ 2) (3 / 2) (by positivity) (by norm_num)
  have hintσ : Integrable σ := by
    rw [hsigma_radial]
    exact hcharge.1.const_mul _
  have htotal : (∫ u, σ u) = -q := by
    rw [hsigma_radial, integral_const_mul, hcharge.2]
    norm_num
    rw [← rpow_natCast_mul ha.le]
    norm_num [Real.rpow_neg_one]
    field_simp
  refine ⟨hharm, hboundary, hdecay, hregular, hagree, hfield, hsigma, hintσ, htotal, ?_⟩
  let C : ℝ := -q ^ 2 * a / (8 * π ^ 2 * ε₀)
  have hd (u : EuclideanSpace ℝ (Fin 2)) :
      ‖s - plane u‖ ^ 3 = (a ^ 2 + ‖u‖ ^ 2) ^ (3 / 2 : ℝ) := by
    dsimp [s, plane]
    rw [← plane_norm_sq a u, norm_sub_rev, ← rpow_natCast_mul (norm_nonneg _)]
    norm_num [Real.rpow_natCast]
  have hf_radial : forceDensity = fun u =>
      (C * (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ)) • (s - plane u) := by
    funext u
    change (q * σ u / (4 * π * ε₀ * ‖s - plane u‖ ^ 3)) • (s - plane u) = _
    rw [hsigma_radial, hd]
    apply congrArg (fun t : ℝ => t • (s - plane u))
    have hB : 0 < a ^ 2 + ‖u‖ ^ 2 := by positivity
    have hp : (a ^ 2 + ‖u‖ ^ 2) ^ (-3 : ℝ) =
        (a ^ 2 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
          (a ^ 2 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_add hB]
      norm_num
    rw [hp]
    simp only [rpow_neg hB.le]
    dsimp [C]
    field_simp
    ring
  have hfi : Integrable forceDensity ∧ F = (C * π / (2 * a ^ 3)) • e₃ := by
    simpa only [F, hf_radial, s, plane, e₃] using radial_force_integral a C ha
  have hforce : F = -(q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)) • e₃ := by
    rw [hfi.2]
    apply congrArg (fun t : ℝ => t • e₃)
    dsimp [C]
    field_simp
    ring
  have hdiff : s - sImage = (2 * a) • e₃ := by
    ext i
    fin_cases i <;> simp [s, sImage, e₃, PiLp.smul_apply]
    ring
  have himageforce : F = (q * (-q) / (4 * π * ε₀ * ‖s - sImage‖ ^ 3)) • (s - sImage) := by
    rw [hforce, hsource, hdiff, smul_smul]
    apply congrArg (fun t : ℝ => t • e₃)
    field_simp
  have hmag : ‖F‖ = q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2) := by
    rw [hforce, norm_smul, norm_neg]
    have hp : 0 ≤ q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2) := by positivity
    simp [Real.norm_of_nonneg hp, e₃]
  have hdown (hq : q ≠ 0) : F 2 < 0 := by
    rw [hforce]
    simp only [e₃, neg_smul, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, neg_lt_zero]
    exact div_pos (sq_pos_of_ne_zero hq) (by positivity)
  exact ⟨hfi.1, himageforce, hforce, hmag, hdown⟩


end MathlibExt.Physics
