/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib

import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.RejectionSampling
import MathlibExt.Probability.Statistics.LinearModel.Inference

/-!
# A truncated Gaussian pivot for changepoint selection

The data are independent Gaussians with arbitrary means and a common known standard deviation
`σ > 0`, the contrast is fixed and nonzero, and the selection event is measurable, has positive
probability and agrees almost everywhere with its polyhedral cone. Given the selection event and
the projection of the data orthogonal to the contrast, the contrast then has a Gaussian law
truncated to an interval determined by that projection, for almost every value of the projection.
Under the null, the resulting upper-tail probability is uniform conditional on selection.

## References

* [S. Hyun, K. Z. Lin, M. G'Sell and R. J. Tibshirani, *Post-selection inference for changepoint
  detection algorithms with application to copy number variation data*][hyun2021changepoint].
* [J. D. Lee, D. L. Sun, Y. Sun and J. E. Taylor, *Exact post-selection inference, with
  application to the lasso*][lee2016postselection].
-/

namespace WantedExt.Biology.TruncatedGaussianPivotWanted

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-- The saturated data law: `θ + ε`, with independent `N(0, σ²)` noise coordinates. -/
noncomputable def dataLaw {n : ℕ} (θ : Fin n → ℝ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.map (fun ε => θ + ε)
    (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)

/-- Orthogonal projection onto `vᗮ`, using the Euclidean squared norm `v ⬝ᵥ v`. -/
noncomputable def orthogonalProjection {n : ℕ} (v y : Fin n → ℝ) : Fin n → ℝ :=
  y - ((v ⬝ᵥ y) / (v ⬝ᵥ v)) • v

/-- The coefficients `ρ = Γ v / (vᵀv)` of the contrast in the selection inequalities. -/
noncomputable def rho {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    Fin r → ℝ :=
  fun j => (Γ *ᵥ v) j / (v ⬝ᵥ v)

/-- `τ = σ * √(v ⬝ᵥ v)`, that is `σ ‖v‖₂`: the scale that standardises the contrast `vᵀy`;
it is the contrast's standard deviation under `dataLaw θ σ` when `σ ≥ 0`. -/
noncomputable def tau {n : ℕ} (v : Fin n → ℝ) (σ : ℝ) : ℝ :=
  σ * Real.sqrt (v ⬝ᵥ v)

/-- Lower truncation bound `vᵀy - min_{ρⱼ > 0} (Γy)ⱼ / ρⱼ`.
The infimum is in the extended reals; an empty infimum is `+∞`, giving bound `-∞`. -/
noncomputable def lowerBound {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : EReal :=
  (↑(v ⬝ᵥ y) : EReal) -
    ⨅ j : {j : Fin r // 0 < rho Γ v j}, (↑((Γ *ᵥ y) j / rho Γ v j) : EReal)

/-- Upper truncation bound `vᵀy - max_{ρⱼ < 0} (Γy)ⱼ / ρⱼ`.
The supremum is in the extended reals; an empty supremum is `-∞`, giving bound `+∞`. -/
noncomputable def upperBound {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : EReal :=
  (↑(v ⬝ᵥ y) : EReal) -
    ⨆ j : {j : Fin r // rho Γ v j < 0}, (↑((Γ *ᵥ y) j / rho Γ v j) : EReal)

/-- The real interval between the possibly infinite truncation bounds. -/
noncomputable def truncationInterval {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v y : Fin n → ℝ) : Set ℝ :=
  {t | lowerBound Γ v y ≤ (t : EReal) ∧ (t : EReal) ≤ upperBound Γ v y}

/-- `Φ(x / τ)`, extended to `-∞` and `+∞` by `0` and `1`. -/
noncomputable def endpointCDF (τ : ℝ) (x : EReal) : ℝ :=
  if x = ⊥ then 0 else if x = ⊤ then 1 else cdf (gaussianReal 0 1) (x.toReal / τ)

/-- The upper-tail truncated-Gaussian pivot at mean `0`,
`(Φ(U / τ) - Φ(vᵀy / τ)) / (Φ(U / τ) - Φ(L / τ))`, with `τ = tau v σ`, `L = lowerBound Γ v y`
and `U = upperBound Γ v y` evaluated at the same data `y`, `Φ` the standard Gaussian CDF, and
`Φ(-∞) = 0`, `Φ(+∞) = 1` as in `endpointCDF`. Real division is totalized (`x / 0 = 0`) outside
the positive-mass, positive-scale setting. -/
noncomputable def selectivePValue {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ)
    (v : Fin n → ℝ) (σ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (endpointCDF (tau v σ) (upperBound Γ v y) -
      cdf (gaussianReal 0 1) ((v ⬝ᵥ y) / tau v σ)) /
    (endpointCDF (tau v σ) (upperBound Γ v y) -
      endpointCDF (tau v σ) (lowerBound Γ v y))

end

open Set
open scoped ENNReal

noncomputable section

-- Reflection about a finite point interchanges arbitrary infima and suprema,
-- including the empty ones (an absent lower or upper bound).
private def reflectAt (a : ℝ) : EReal ≃o ERealᵒᵈ :=
  let f (x : EReal) := (a : EReal) - x
  have inv (x : EReal) : f (f x) = x := by
    induction x using EReal.rec with
    | bot => simp [f]
    | coe x => simp [f, ← EReal.coe_sub]
    | top => simp [f]
  have anti : Antitone f := fun _ _ h => EReal.sub_le_sub le_rfl h
  { toFun := f, invFun := f, left_inv := inv, right_inv := inv
    map_rel_iff' := by
      intro x y
      change f y ≤ f x ↔ x ≤ y
      exact ⟨fun h => by simpa only [inv] using anti h, fun h => anti h⟩ }

private theorem row_projection {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v y : Fin n → ℝ)
    (j : Fin r) : (Γ *ᵥ orthogonalProjection v y) j =
      (Γ *ᵥ y) j - rho Γ v j * (v ⬝ᵥ y) := by
  simp only [orthogonalProjection, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, rho]
  ring

private abbrev lo {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v z : Fin n → ℝ) : EReal :=
  ⨆ j : {j : Fin r // 0 < rho Γ v j}, (↑(-(Γ *ᵥ z) j / rho Γ v j) : EReal)

private abbrev hi {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v z : Fin n → ℝ) : EReal :=
  ⨅ j : {j : Fin r // rho Γ v j < 0}, (↑(-(Γ *ᵥ z) j / rho Γ v j) : EReal)

private theorem bounds_projection {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v y : Fin n → ℝ) :
    lowerBound Γ v y = lo Γ v (orthogonalProjection v y) ∧
    upperBound Γ v y = hi Γ v (orthogonalProjection v y) := by
  have h (j : Fin r) (hj : rho Γ v j ≠ 0) :
      (v ⬝ᵥ y) - (Γ *ᵥ y) j / rho Γ v j = -(Γ *ᵥ orthogonalProjection v y) j / rho Γ v j := by
    rw [row_projection]; field_simp; ring
  constructor
  · calc
      _ = ⨆ j : {j : Fin r // 0 < rho Γ v j}, (↑((v ⬝ᵥ y) - (Γ *ᵥ y) j / rho Γ v j) : EReal) :=
        (reflectAt (v ⬝ᵥ y)).map_iInf _
      _ = _ := iSup_congr fun j => congrArg ((↑) : ℝ → EReal) (h j j.2.ne')
  · calc
      _ = ⨅ j : {j : Fin r // rho Γ v j < 0}, (↑((v ⬝ᵥ y) - (Γ *ᵥ y) j / rho Γ v j) : EReal) :=
        (reflectAt (v ⬝ᵥ y)).map_iSup _
      _ = _ := iInf_congr fun j => congrArg ((↑) : ℝ → EReal) (h j j.2.ne)

private abbrev slice {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    Set ((Fin n → ℝ) × ℝ) := {p | ∀ j, 0 ≤ (Γ *ᵥ p.1) j + rho Γ v j * p.2}

private theorem slice_eq_interval {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v z : Fin n → ℝ)
    (hz : ∀ j, rho Γ v j = 0 → 0 ≤ (Γ *ᵥ z) j) :
    Prod.mk z ⁻¹' slice Γ v = {t : ℝ | lo Γ v z ≤ t ∧ (t : EReal) ≤ hi Γ v z} := by
  ext t
  change (∀ j, 0 ≤ _ + _ * t) ↔ (⨆ _, _) ≤ _ ∧ _ ≤ (⨅ _, _)
  simp only [iSup_le_iff, le_iInf_iff, EReal.coe_le_coe_iff]
  constructor
  · intro h
    exact ⟨fun j => (div_le_iff₀ j.2).2 (by linarith [h j, mul_comm t (rho Γ v j)]),
      fun j => (le_div_iff_of_neg j.2).2 (by linarith [h j, mul_comm t (rho Γ v j)])⟩
  · rintro ⟨hl, hu⟩ j
    rcases lt_trichotomy (rho Γ v j) 0 with hj | hj | hj
    · have := (le_div_iff_of_neg hj).1 (hu ⟨j, hj⟩); linarith [mul_comm t (rho Γ v j)]
    · simpa [hj] using hz j hj
    · have := (div_le_iff₀ hj).1 (hl ⟨j, hj⟩); linarith [mul_comm t (rho Γ v j)]

end

section Gaussian

variable {n : ℕ}

private theorem dot_meas (v : Fin n → ℝ) : Measurable fun y => v ⬝ᵥ y := by
  unfold dotProduct
  fun_prop

private theorem proj_meas (v : Fin n → ℝ) : Measurable (orthogonalProjection v) :=
  measurable_id.sub (((dot_meas v).div_const _).smul measurable_const)

private theorem dot_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa using dotProduct_star_self_pos_iff.mpr hv

private theorem data_ac (θ : Fin n → ℝ) {σ : ℝ} (hs : 0 < σ) : dataLaw θ σ ≪ volume := by
  let u := (σ ^ 2).toNNReal
  have hu : u ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have he : (gaussianReal 0 u) = volume.withDensity (gaussianPDF 0 u) :=
    gaussianReal_of_var_ne_zero 0 hu
  let : SigmaFinite (volume.withDensity (gaussianPDF 0 u)) := he ▸ inferInstance
  have hc : (Measure.pi fun _ : Fin n => gaussianReal 0 u) ≪ volume := by
    simp_rw [he]
    rw [Measure.pi_withDensity (μ := fun _ : Fin n => volume) (fun _ => measurable_gaussianPDF 0 u)]
    exact withDensity_absolutelyContinuous _ _
  exact (hc.map (measurable_const.add measurable_id)).trans
    (measurePreserving_add_left volume θ).quasiMeasurePreserving.absolutelyContinuous

private theorem data_from_std (θ : Fin n → ℝ) (σ : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun x => θ + σ • x) = dataLaw θ σ := by
  have hc : (gaussianReal 0 1).map (fun x => σ * x) = gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [dataLaw, show (fun x => θ + σ • x) = (fun x => θ + x) ∘ (fun x => σ • x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  change (Measure.pi _).map (fun (x : Fin n → ℝ) i => σ * x i) = _
  rw [Measure.pi_map_pi (f := fun _ x => σ * x) (hμ := fun _ => by rw [hc]; infer_instance)
    (fun _ => by fun_prop)]
  simp only [hc]

private theorem contrast_product (θ v : Fin n → ℝ) (σ : ℝ) (hv : v ≠ 0) :
    (dataLaw θ σ).map (fun y => (orthogonalProjection v y, v ⬝ᵥ y)) =
      ((dataLaw θ σ).map (orthogonalProjection v)).prod
        (gaussianReal (v ⬝ᵥ θ) (tau v σ ^ 2).toNNReal) := by
  let R : Matrix (Fin n) (Fin n) ℝ := 1 - (v ⬝ᵥ v)⁻¹ • vecMulVec v v
  let A : Matrix Unit (Fin n) ℝ := fun _ => v
  have hR (y : Fin n → ℝ) : R *ᵥ y = orthogonalProjection v y := by
    ext i
    simp [R, orthogonalProjection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, div_eq_inv_mul,
      mul_assoc]
  have hRv : R *ᵥ v = 0 := by rw [hR]; simp [orthogonalProjection, (dot_pos hv).ne']
  have hRA : R * Aᵀ = 0 := by
    ext i j
    exact congrFun hRv i
  let P := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let f (x : Fin n → ℝ) := θ + σ • x
  let g (x : Fin n → ℝ) := R *ᵥ θ + σ • x
  let k (x : Unit → ℝ) := (v ⬝ᵥ θ) + σ * x ()
  have hz (x) : orthogonalProjection v (f x) = g (R *ᵥ x) := by
    rw [← hR]; simp [f, g, mulVec_add, mulVec_smul]
  have ht (x) : v ⬝ᵥ f x = k (A *ᵥ x) := by simp [f, k, A, dotProduct_add, dotProduct_smul, mulVec]
  have hm : (P.map fun x => v ⬝ᵥ f x) = gaussianReal (v ⬝ᵥ θ) (tau v σ ^ 2).toNNReal := by
    rw [show (fun x => v ⬝ᵥ f x) = (fun t => (v ⬝ᵥ θ) + σ * t) ∘ (fun x => v ⬝ᵥ x) from
      funext fun x => by simp [f, dotProduct_add, dotProduct_smul],
      ← Measure.map_map (by fun_prop) (dot_meas v), pi_gaussianReal_map_dotProduct]
    rw [show (fun t : ℝ => (v ⬝ᵥ θ) + σ * t) = ((v ⬝ᵥ θ) + ·) ∘ (σ * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    simp [tau, Real.coe_toNNReal _ (dot_pos hv).le, mul_pow, Real.sq_sqrt (dot_pos hv).le]
  have hind := (indepFun_mulVec_mulVec_pi_gaussianReal hRA).comp (φ := g) (ψ := k)
    (by dsimp [g]; fun_prop) (by dsimp [k]; fun_prop)
  rw [← data_from_std, Measure.map_map ((proj_meas v).prodMk (dot_meas v)) (by fun_prop),
    Measure.map_map (proj_meas v) (by fun_prop), ← hm]
  simpa only [Function.comp_def, ← hz, ← ht] using hind.map_prod_eq_prod_map_map
    (by dsimp [g]; fun_prop) (by dsimp [k]; fun_prop)

end Gaussian

section Disintegration

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

-- A zero-mass section gives the zero measure, which is harmless under the selected marginal.
private noncomputable def fiberKernel (ν : Measure ℝ) [IsFiniteMeasure ν]
    {S : Set (Z × ℝ)} (hS : MeasurableSet S) : Kernel Z ℝ where
  toFun z := ν[|Prod.mk z ⁻¹' S]
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp only [cond_apply' ht]
    exact (measurable_measure_prodMk_left hS).inv.mul
      (measurable_measure_prodMk_left (hS.inter (measurable_snd ht)))

private instance {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set (Z × ℝ)} (hS : MeasurableSet S) :
    IsFiniteKernel (fiberKernel ν hS) :=
  ⟨⟨1, by simp, fun z => prob_le_one (μ := ν[|Prod.mk z ⁻¹' S])⟩⟩

private theorem selected_product {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Ω → Z} {T : Ω → ℝ} (hZ : Measurable Z₀) (hT : Measurable T)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set (Z × ℝ)} (hS : MeasurableSet S)
    {A : Set Ω} (hSel : MeasurableSet A) (hA : A =ᵐ[P] (fun y => (Z₀ y, T y)) ⁻¹' S)
    (hprod : P.map (fun y => (Z₀ y, T y)) = (P.map Z₀).prod ν) :
    ∀ᵐ z ∂(P[|A].map Z₀), 0 < ν (Prod.mk z ⁻¹' S) ∧
      condDistrib T Z₀ P[|A] z = ν[|Prod.mk z ⁻¹' S] := by
  classical
  let J (y : Ω) := (Z₀ y, T y)
  have hJ : Measurable J := hZ.prodMk hT
  let w (z : Z) := ν (Prod.mk z ⁻¹' S)
  have hw : Measurable w := measurable_measure_prodMk_left hS
  have joint : P[|A].map J = (P A)⁻¹ • ((P.map Z₀).prod ν).restrict S := by
    ext t ht
    rw [Measure.map_apply hJ ht, cond_apply hSel, smul_apply, smul_eq_mul,
      Measure.restrict_apply ht, ← hprod, Measure.map_apply hJ (ht.inter hS), preimage_inter,
      inter_comm (J ⁻¹' t)]
    exact congrArg ((P A)⁻¹ * ·) (measure_congr (ae_eq_set_inter hA .rfl))
  have marg : P[|A].map Z₀ = (P A)⁻¹ • (P.map Z₀).withDensity w := by
    rw [show Z₀ = Prod.fst ∘ J from rfl, ← Measure.map_map measurable_fst hJ, joint,
      Measure.map_smul _ measurable_fst.aemeasurable]
    congr 1
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      Measure.prod_apply ((measurable_fst hs).inter hS), withDensity_apply _ hs,
      ← lintegral_indicator hs]
    apply lintegral_congr
    intro z
    have e : Prod.mk z ⁻¹' (Prod.fst ⁻¹' s) = if z ∈ s then (univ : Set ℝ) else ∅ := by
      ext x
      by_cases hz : z ∈ s <;> simp [hz]
    by_cases hz : z ∈ s <;> simp [w, preimage_inter, e, hz]
  have factor : P[|A].map J = (P[|A].map Z₀) ⊗ₘ fiberKernel ν hS := by
    rw [joint, marg, Measure.compProd_smul_left]
    congr 1
    ext t ht
    rw [Measure.restrict_apply ht, Measure.prod_apply (ht.inter hS), Measure.compProd_apply ht,
      lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left ht)]
    apply lintegral_congr
    intro z
    change _ = w z * ν[Prod.mk z ⁻¹' t | Prod.mk z ⁻¹' S]
    rw [mul_comm, cond_mul_eq_inter (measurable_prodMk_left hS), inter_comm, preimage_inter]
  have hpos : ∀ᵐ z ∂(P[|A].map Z₀), 0 < w z := by
    rw [marg]
    apply Measure.ae_smul_measure_le
    exact (ae_withDensity_iff hw).2 (Filter.Eventually.of_forall fun _ hz =>
      pos_iff_ne_zero.mpr hz)
  filter_upwards [hpos, condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hT.aemeasurable
    factor] with z hz he using ⟨hz, he⟩

end Disintegration

section Pivot

private abbrev band (l u : EReal) := {t : ℝ | l ≤ (t : EReal) ∧ (t : EReal) ≤ u}

private theorem endpoint_real (τ t : ℝ) : endpointCDF τ (t : EReal) =
    cdf (gaussianReal 0 1) (t / τ) := by simp [endpointCDF]

private theorem endpoint_strict {τ : ℝ} (hτ : 0 < τ) : StrictMono (endpointCDF τ) := by
  have hm := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hp (t : ℝ) : 0 < cdf (gaussianReal 0 1) t :=
    (cdf_nonneg _ (t - 1)).trans_lt (hm (by linarith))
  have hu (t : ℝ) : cdf (gaussianReal 0 1) t < 1 :=
    (hm (show t < t + 1 by linarith)).trans_le (cdf_le_one _ _)
  intro a b hab
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [endpointCDF,
      fun {x y : ℝ} (h : x < y) => hm ((div_lt_div_iff_of_pos_right hτ).2 h)]

-- The null CDF sends the truncation interval to an interval of the same probability mass.
private theorem endpoint_transport {τ : ℝ} (hτ : 0 < τ) (l u : EReal) :
    let N := gaussianReal 0 (τ ^ 2).toNNReal
    let F (t : ℝ) := endpointCDF τ t
    let s := Icc (endpointCDF τ l) (endpointCDF τ u)
    N (band l u) = ENNReal.ofReal (endpointCDF τ u - endpointCDF τ l) ∧
      N[|band l u].map F = (volume : Measure ℝ)[|s] := by
  dsimp only
  let N := gaussianReal 0 (τ ^ 2).toNNReal
  let F (t : ℝ) := endpointCDF τ t
  let s := Icc (endpointCDF τ l) (endpointCDF τ u)
  have hv : (τ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hτ)).ne'
  have hF (t) : F t = cdf N t := by
    rw [cdf_gaussianReal_eq_std _ _ hv, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hτ.le,
      sub_zero]
    exact endpoint_real τ t
  have hFm : Measurable F := (funext hF) ▸ (monotone_cdf N).measurable
  have hmap : N.map F = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [funext hF]
    exact MathlibExt.Probability.map_cdf_eq_uniform _ (continuous_cdf_gaussianReal _ hv)
  have hband : band l u = F ⁻¹' s := by
    ext t
    exact ((endpoint_strict hτ).le_iff_le.and (endpoint_strict hτ).le_iff_le).symm
  have hsub : s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
    (by simpa [endpointCDF] using (endpoint_strict hτ).monotone (bot_le : ⊥ ≤ l))
    (by simpa [endpointCDF] using (endpoint_strict hτ).monotone (le_top : u ≤ ⊤))
  have hs : MeasurableSet s := measurableSet_Icc
  have hmass : N (band l u) = volume s := by
    rw [hband, ← Measure.map_apply hFm hs, hmap, Measure.restrict_apply hs, inter_eq_left.mpr hsub]
  refine ⟨hmass.trans Real.volume_Icc, ?_⟩
  change (N[|band l u]).map F = _
  rw [hband, CDIS.map_cond_preimage hFm.aemeasurable hs, hmap, ProbabilityTheory.cond,
    ProbabilityTheory.cond, Measure.restrict_restrict_of_subset hsub, Measure.restrict_apply hs,
    inter_eq_left.mpr hsub]

private theorem affine_uniform {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ)[|Icc a b]).map (fun x => (b - x) / (b - a)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  let f (x : ℝ) := (b - x) / (b - a)
  have hf : Measurable f := (measurable_const.sub measurable_id).div_const _
  have h : 0 < b - a := sub_pos.mpr hab
  have pre : f ⁻¹' Icc (0 : ℝ) 1 = Icc a b := by
    ext x
    change 0 ≤ (b - x) / (b - a) ∧ (b - x) / (b - a) ≤ 1 ↔ _
    rw [le_div_iff₀ h, div_le_iff₀ h]
    simp only [zero_mul, one_mul, mem_Icc]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  have hm : (volume : Measure ℝ).map f = ENNReal.ofReal (b - a) • volume := by
    rw [show f = ((b - a)⁻¹ * ·) ∘ (b - ·) from funext fun _ => div_eq_inv_mul _ _,
      ← Measure.map_map (by fun_prop) (by fun_prop), (volume.measurePreserving_sub_left b).map_eq,
      Real.map_volume_mul_left (inv_ne_zero h.ne'), inv_inv, abs_of_pos h]
  change ((volume : Measure ℝ)[|Icc a b]).map f = _
  rw [ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable, ← pre, ← Measure.restrict_map hf
    measurableSet_Icc, pre, Real.volume_Icc, hm, Measure.restrict_smul, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top, one_smul]

private theorem pivot_on_band {τ : ℝ} (hτ : 0 < τ) (l u : EReal)
    (hm : 0 < (gaussianReal 0 (τ ^ 2).toNNReal) (band l u)) :
    ((gaussianReal 0 (τ ^ 2).toNNReal)[|band l u]).map
      (fun t => (endpointCDF τ u - cdf (gaussianReal 0 1) (t / τ)) /
        (endpointCDF τ u - endpointCDF τ l)) = volume.restrict (Icc (0 : ℝ) 1) := by
  obtain ⟨hmass, hmap⟩ := endpoint_transport hτ l u
  rw [hmass, ENNReal.ofReal_pos] at hm
  rw [← affine_uniform (sub_pos.mp hm), ← hmap, Measure.map_map (by fun_prop)
    (by
      simp only [endpoint_real]
      exact (monotone_cdf _).measurable.comp (measurable_id.div_const _))]
  rfl

end Pivot

-- Integrating a common fiber law over the selected projection leaves that law unchanged.
private theorem marginal_pivot {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Z} {T : Ω → ℝ}
    (hX : Measurable X) (hT : Measurable T) {g : Z × ℝ → ℝ} (hg : Measurable g)
    {U : Measure ℝ} (h : ∀ᵐ z ∂μ.map X, (condDistrib T X μ z).map (fun t => g (z, t)) = U) :
    HasLaw (fun y => g (X y, T y)) U μ := by
  have hJ := hX.prodMk hT
  refine ⟨(hg.comp hJ).aemeasurable, ?_⟩
  change (μ.map (g ∘ (fun y => (X y, T y)))) = _
  rw [← Measure.map_map hg hJ, ← compProd_map_condDistrib hX.aemeasurable hT.aemeasurable]
  ext s hs
  rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs)]
  calc
    _ = ∫⁻ _ : Z, U s ∂μ.map X := by
      apply lintegral_congr_ae
      filter_upwards [h] with z hz
      rw [← hz]
      exact (Measure.map_apply (f := fun t => g (z, t)) (hg.comp measurable_prodMk_left) hs).symm
    _ = _ := by simp [Measure.map_apply hX]

private theorem slice_meas {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    MeasurableSet (slice Γ v) := by
  rw [show slice Γ v = ⋂ j, {p | 0 ≤ (Γ *ᵥ p.1) j + rho Γ v j * p.2} from
    Set.ofPred_forall _]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
    (((dot_meas (Γ j)).comp measurable_fst).add (measurable_const.mul measurable_snd))

private theorem lo_meas {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    Measurable (lo Γ v) := by
  apply Measurable.iSup
  intro j
  exact measurable_coe_real_ereal.comp (((dot_meas (Γ j)).neg).div_const _)

private theorem hi_meas {n r : ℕ} (Γ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    Measurable (hi Γ v) := by
  apply Measurable.iInf
  intro j
  exact measurable_coe_real_ereal.comp (((dot_meas (Γ j)).neg).div_const _)

private theorem endpoint_meas (τ : ℝ) : Measurable (endpointCDF τ) := by
  apply EReal.measurable_of_measurable_real
  simp only [endpoint_real]
  exact (monotone_cdf _).measurable.comp (measurable_id.div_const _)

/-- **Polyhedral selective Gaussian law and exact one-sided pivot.** Fix a selected record;
the selection matrix and nonzero contrast depend only on that record. Under the saturated
Gaussian model, suppose its measurable selection event has positive probability and agrees
with the closed selection cone up to a Lebesgue-null set. Conditional on selection, the regular
conditional law of `vᵀY` given its orthogonal projection is, almost everywhere, `N(vᵀθ, τ²)`
restricted to the indicated interval and normalized. Its normalizing mass is positive.
Under `vᵀθ = 0`, the upper-tail pivot is uniform on `[0,1]` conditional on selection, and
rejection at `p ≤ α` has conditional probability exactly `α` for every `α ∈ [0,1]`.

The nondegenerate case assumes `σ > 0`; positive selection probability and an almost-everywhere
conditional law avoid conditioning by normalization on a null projection singleton.
For binary segmentation, the cone hypothesis is supplied by
`MathlibExt.Probability.Statistics.BinarySegmentation.exists_polyhedral_selectionEvent`
with its existing `selectionEvent` and feasible ordered locations and directions. For wild
binary segmentation, Hyun et al. (2021, Section 3.1.2, Proposition 2) give a polyhedral selection
event when the selected record also contains the sampled intervals and the winning interval at
each step.

Sources: S. Hyun, K. Z. Lin, M. G'Sell and R. J. Tibshirani, "Post-selection inference for
changepoint detection algorithms with application to copy number variation data", Biometrics
77 (2021), 1037–1049, published Eqs. 5, 8–9 and Section 3.1.2, Proposition 2,
DOI: 10.1111/biom.13422; J. D. Lee, D. L. Sun, Y. Sun and J. E. Taylor, "Exact post-selection
inference, with application to the lasso", Annals of Statistics 44 (2016), 907–927,
DOI: 10.1214/15-AOS1371. -/
public theorem selective_gaussian_pivot {n r : ℕ} {Record : Type*}
    (select : (Fin n → ℝ) → Record) (selected : Record)
    (matrices : Record → Matrix (Fin r) (Fin n) ℝ)
    (contrasts : Record → (Fin n → ℝ)) (θ : Fin n → ℝ) (σ : ℝ)
    (hσ : 0 < σ) (hv : contrasts selected ≠ 0)
    (hselection : MeasurableSet {y | select y = selected})
    (hcselection : 0 < dataLaw θ σ {y | select y = selected})
    (hpoly : volume (symmDiff {y | select y = selected}
      {y | ∀ j, 0 ≤ (matrices selected *ᵥ y) j}) = 0) :
    let Γ := matrices selected
    let v := contrasts selected
    let μ := (dataLaw θ σ)[|{y | select y = selected}]
    let ν := gaussianReal (v ⬝ᵥ θ) (tau v σ ^ 2).toNNReal
    (∀ᵐ y ∂μ,
      0 < ν (truncationInterval Γ v y) ∧
      0 < endpointCDF (tau v σ) (upperBound Γ v y) -
        endpointCDF (tau v σ) (lowerBound Γ v y) ∧
      condDistrib (fun z => v ⬝ᵥ z) (orthogonalProjection v) μ (orthogonalProjection v y) =
        ν[|truncationInterval Γ v y]) ∧
    (v ⬝ᵥ θ = 0 →
      HasLaw (selectivePValue Γ v σ) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        μ {y | selectivePValue Γ v σ y ≤ α} = ENNReal.ofReal α) := by
  classical
  let Γ := matrices selected
  let v := contrasts selected
  let P := dataLaw θ σ
  let A := {y | select y = selected}
  let μ := P[|A]
  let ν := gaussianReal (v ⬝ᵥ θ) (tau v σ ^ 2).toNNReal
  let X := orthogonalProjection v
  let T := fun y => v ⬝ᵥ y
  have hX := proj_meas v
  have hT := dot_meas v
  have : IsProbabilityMeasure P := by dsimp [P, dataLaw]; infer_instance
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hcselection.ne'
  have hτ : 0 < tau v σ := mul_pos hσ (Real.sqrt_pos.mpr (dot_pos hv))
  have hse : A =ᵐ[P] (fun y => (X y, T y)) ⁻¹' slice Γ v := by
    have h := measure_symmDiff_eq_zero_iff.mp (data_ac θ hσ hpoly)
    refine h.trans (Filter.Eventually.of_forall fun y => ?_)
    change (∀ j, 0 ≤ (Γ *ᵥ y) j) ↔ ∀ j, 0 ≤ (Γ *ᵥ orthogonalProjection v y) j + _
    simp only [row_projection, sub_add_cancel, T]
  have hdis := selected_product hX hT (slice_meas Γ v) hselection hse
    (contrast_product θ v σ hv)
  have hν : ν ≪ gaussianReal 0 (tau v σ ^ 2).toNNReal := by
    have hvar := (Real.toNNReal_pos.mpr (sq_pos_of_pos hτ)).ne'
    exact (gaussianReal_absolutelyContinuous _ hvar).trans
      (gaussianReal_absolutelyContinuous' _ hvar)
  -- A nonempty section enforces all rows orthogonal to the contrast. All other rows
  -- give lower or upper bounds, including infinite endpoints if a sign is absent.
  have hfiber : ∀ᵐ z ∂μ.map X,
      0 < ν (band (lo Γ v z) (hi Γ v z)) ∧
      0 < endpointCDF (tau v σ) (hi Γ v z) - endpointCDF (tau v σ) (lo Γ v z) ∧
      condDistrib T X μ z = ν[|band (lo Γ v z) (hi Γ v z)] := by
    filter_upwards [hdis] with z ⟨hm, hk⟩
    obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hm.ne'
    have he := slice_eq_interval Γ v z fun j hj => by
      simpa [hj] using ht j
    rw [he] at hm hk
    refine ⟨hm, ?_, hk⟩
    have hn : 0 < gaussianReal 0 (tau v σ ^ 2).toNNReal (band (lo Γ v z) (hi Γ v z)) :=
      pos_iff_ne_zero.mpr (fun h => hm.ne' (hν h))
    rwa [(endpoint_transport hτ _ _).1, ENNReal.ofReal_pos] at hn
  have hbounds (y) := bounds_projection Γ v y
  constructor
  · filter_upwards [ae_of_ae_map hX.aemeasurable hfiber] with y hy
    simpa only [X, ← (hbounds y).1, ← (hbounds y).2, band, truncationInterval] using hy
  · intro hnull
    change v ⬝ᵥ θ = 0 at hnull
    let τ := tau v σ
    let g (p : (Fin n → ℝ) × ℝ) := (endpointCDF τ (hi Γ v p.1) -
      cdf (gaussianReal 0 1) (p.2 / τ)) / (endpointCDF τ (hi Γ v p.1) -
        endpointCDF τ (lo Γ v p.1))
    have hg : Measurable g := by
      have hf : Measurable (Prod.fst : (Fin n → ℝ) × ℝ → _) := measurable_fst
      have hU := ((endpoint_meas τ).comp (hi_meas Γ v)).comp hf
      have hL := ((endpoint_meas τ).comp (lo_meas Γ v)).comp hf
      exact (hU.sub ((monotone_cdf _).measurable.comp (measurable_snd.div_const _))).div
        (hU.sub hL)
    have hmap : ∀ᵐ z ∂μ.map X, (condDistrib T X μ z).map (fun t => g (z, t)) =
        volume.restrict (Icc (0 : ℝ) 1) := by
      filter_upwards [hfiber] with z ⟨hm, _, hk⟩
      rw [hk]; dsimp only [ν] at hm ⊢; rw [hnull] at hm ⊢
      exact pivot_on_band hτ _ _ hm
    have he (y) : selectivePValue Γ v σ y = g (X y, T y) := by
      simp only [selectivePValue, (hbounds y).1, (hbounds y).2, g, τ, X, T]
    have hlaw : HasLaw (selectivePValue Γ v σ) (volume.restrict (Icc (0 : ℝ) 1)) μ :=
      (funext he) ▸ marginal_pivot hX hT hg hmap
    refine ⟨hlaw, fun α h0 h1 => ?_⟩
    rw [hlaw.measure_eq (p := fun t => t ≤ α) measurableSet_Iic,
      show {x : ℝ | x ≤ α} = Iic α from rfl, Measure.restrict_apply measurableSet_Iic]
    have hiα : Iic α ∩ Icc 0 1 = Icc 0 α := by
      ext t
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1⟩⟩
    rw [hiα, Real.volume_Icc, sub_zero]

end WantedExt.Biology.TruncatedGaussianPivotWanted
