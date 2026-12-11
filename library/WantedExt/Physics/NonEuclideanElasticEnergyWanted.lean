/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.FibreReinforcedStrainInvariantsWanted
public import PhyslibExt.EarthScience.ElasticEnergy
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Target metric and non-Euclidean elastic energy -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.Frobenius NNReal ENNReal ContDiff

namespace WantedExt.Physics

public def has_lipschitz_boundary (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (r : ℝ) (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 3)) (K : ℝ≥0) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
    0 < r ∧ LipschitzWith K φ ∧ φ 0 = 0 ∧
      ∀ z ∈ Metric.ball x r,
        (z ∈ Ω ↔ φ (WithLp.toLp 2 (fun i : Fin 2 => Q (z - x) i.castSucc)) < Q (z - x) 2)

public def is_w12_deformation (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  MemLp y 2 (volume.restrict Ω) ∧ MemLp Dy 2 (volume.restrict Ω) ∧
    ∀ (φ : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i j : Fin 3,
        (∫ x in Ω, y x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          -(∫ x in Ω, Dy x i j * φ x)

public def target_metric_sqrt
    (gbar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  CFC.sqrt (gbar x)

private theorem target_metric_sqrt_spec (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef) :
    (CFC.sqrt G).PosDef ∧ CFC.sqrt G * CFC.sqrt G = G ∧
      ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B.PosDef → B * B = G → B = CFC.sqrt G := by
  refine ⟨(IsStrictlyPositive.sqrt G hG.isStrictlyPositive).posDef,
    CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg, ?_⟩
  intro B hB hsq
  exact (CFC.sqrt_unique hsq hB.posSemidef.nonneg).symm

public abbrev induced_metric
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  WantedExt.Biology.FibreReinforcedStrainInvariantsWanted.rightCauchyGreen (Dy x)

public def elastic_distortion
    (gbar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dy x * (target_metric_sqrt gbar x)⁻¹

public def StressFree (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (gbar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, induced_metric Dy x = gbar x

/-- Stress-free metric matching and positive orientation make the non-Euclidean elastic
energy integral zero for a density vanishing on `SO(3)`. -/
public theorem stress_free_energy_eq_zero
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ_open : IsOpen Ω)
    (gbar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hgbar_pos : ∀ x ∈ closure Ω, (gbar x).PosDef)
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hy_orientation : ∀ᵐ x ∂volume.restrict Ω, 0 < (Dy x).det)
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ≥0∞)
    (hW_zero : ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      W F = 0 ↔ F ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hstress : StressFree Ω gbar Dy) :
    (∫⁻ x in Ω,
      W (elastic_distortion gbar Dy x) * ENNReal.ofReal (Real.sqrt (gbar x).det)) = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hy_orientation, hstress]
    with x hx hdet hmetric
  obtain ⟨hA, hsq, _⟩ := target_metric_sqrt_spec (gbar x) (hgbar_pos x (subset_closure hx))
  let A := target_metric_sqrt gbar x
  have hA_pos : A.PosDef := hA
  have hA_symm : Aᵀ = A := hA_pos.isHermitian.isSymm
  have hA_det : 0 < A.det := hA_pos.det_pos
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_det)
  have hmetric' : (Dy x)ᵀ * Dy x = A * A := hmetric.trans hsq.symm
  have horth : (elastic_distortion gbar Dy x)ᵀ * elastic_distortion gbar Dy x = 1 := by
    change (Dy x * A⁻¹)ᵀ * (Dy x * A⁻¹) = 1
    rw [transpose_mul, transpose_nonsing_inv, hA_symm]
    calc
      A⁻¹ * (Dy x)ᵀ * (Dy x * A⁻¹) = A⁻¹ * ((Dy x)ᵀ * Dy x) * A⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * A) * A⁻¹ := by rw [hmetric']
      _ = 1 := by rw [nonsing_inv_mul_cancel_left A A hA_unit, mul_nonsing_inv A hA_unit]
  have hF_det_pos : 0 < (elastic_distortion gbar Dy x).det := by
    change 0 < (Dy x * A⁻¹).det
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_pos hdet (inv_pos.mpr hA_det)
  have hF_det_sq : (elastic_distortion gbar Dy x).det *
      (elastic_distortion gbar Dy x).det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det horth
  have hF_det : (elastic_distortion gbar Dy x).det = 1 := by nlinarith
  have hF : elastic_distortion gbar Dy x ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr horth, hF_det⟩
  simp only [(hW_zero _).mpr hF, zero_mul, Pi.zero_apply]

/-- Let `Ω ⊆ ℝ³` be bounded, connected and open with Lipschitz boundary, and let `gbar`
be a `C²` symmetric positive-definite target metric on `closure Ω`. Its unique symmetric
positive-definite square root is `A = target_metric_sqrt gbar`. For an orientation-preserving
`y ∈ W^{1,2}(Ω; ℝ³)` with weak gradient `Dy` and `det Dy > 0` almost everywhere, the induced
metric is `induced_metric Dy x = (Dy x)ᵀ * Dy x` and the elastic distortion is
`elastic_distortion gbar Dy x = Dy x * (A x)⁻¹`.

For a Borel-measurable stored-energy density `W : ℝ^{3×3} → ℝ≥0∞` that is frame indifferent,
vanishes exactly on `SO(3)`, and satisfies `W(F) ≥ c₀ dist(F, SO(3))²` for `c₀ > 0`, the
non-Euclidean three-dimensional elastic energy is the extended nonnegative real number
`E = ∫⁻ x in Ω, W (Dy x * (A x)⁻¹) * ENNReal.ofReal (Real.sqrt (gbar x).det)`.
A configuration is stress-free when `induced_metric Dy x = gbar x` almost everywhere on
`Ω`, expressed by `StressFree Ω gbar Dy`; every stress-free configuration has `E = 0`.
Distance on matrices uses the Frobenius norm. Lipschitz boundary means locally an epigraph
of a Lipschitz function after a Euclidean isometry. Sobolev membership is expressed by `L²`
membership of `y` and `Dy` and the weak-gradient integration-by-parts identities against
smooth compactly supported test functions; `gbar` is represented on all of `ℝ³`, with its
regularity and positivity required only on `closure Ω`. Borel measurability of `W` is explicit.

Sources: E. Efrati, E. Sharon and R. Kupferman, *Elastic theory of unconstrained non-Euclidean
plates*, Journal of the Mechanics and Physics of Solids 57 (2009), 762–775, Section 2,
[doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004);
M. Lewicka and M. R. Pakzad, *Scaling laws for non-Euclidean plates and the W^{2,2} isometric
immersions of Riemannian metrics*, ESAIM: Control, Optimisation and Calculus of Variations
17 (2011), 1158–1173, Section 1,
[doi:10.1051/cocv/2010039](https://doi.org/10.1051/cocv/2010039). -/
public def_wanted non_euclidean_elastic_energy
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ_bounded : Bornology.IsBounded Ω)
    (hΩ_connected : IsConnected Ω) (hΩ_open : IsOpen Ω)
    (hΩ_lipschitz : has_lipschitz_boundary Ω)
    (gbar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hgbar_C2 : ContDiffOn ℝ 2 gbar (closure Ω))
    (hgbar_pos : ∀ x ∈ closure Ω, (gbar x).PosDef)
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Dy : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hy : is_w12_deformation Ω y Dy)
    (hy_orientation : ∀ᵐ x ∂volume.restrict Ω, 0 < (Dy x).det)
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ≥0∞) (hW_measurable : Measurable W)
    (hW_frame : ∀ (R F : Matrix (Fin 3) (Fin 3) ℝ),
      R ∈ specialOrthogonalGroup (Fin 3) ℝ → W (R * F) = W F)
    (hW_zero : ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      W F = 0 ↔ F ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hW_coercive : ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      ENNReal.ofReal c₀ * ENNReal.ofReal
        (Metric.infDist F (specialOrthogonalGroup (Fin 3) ℝ :
          Set (Matrix (Fin 3) (Fin 3) ℝ))) ^ 2 ≤ W F) :
    {E : ℝ≥0∞ //
      E = ∫⁻ x in Ω,
        W (elastic_distortion gbar Dy x) * ENNReal.ofReal (Real.sqrt (gbar x).det)}

end WantedExt.Physics
