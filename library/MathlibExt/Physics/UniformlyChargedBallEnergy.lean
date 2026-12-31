/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-energy of a ball with constant volume charge density

For a uniformly charged closed ball of radius `R > 0` and total charge `Q` in three-dimensional
Euclidean space with vacuum permittivity `ε₀ > 0`, this module computes the Coulomb potential
`φ` everywhere by cylindrical slicing after a linear isometry (the identity or a Householder
reflection), differentiates `φ` to obtain the electric field `E = -∇φ` off the boundary sphere,
evaluates the electrostatic energy `U = (1/2) ∫ ρ φ` and the interior, exterior, and total field
energies `(ε₀/2) ∫ ‖E‖²` via radial integration, verifies the shell-by-shell assembly
differential and interval integral, and proves that `U Q R → +∞` as `R → 0⁺` for `Q ≠ 0`.

Source: [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II
(§8-1, (8.4)–(8.7); §8-5, (8.27)–(8.28), (8.30), (8.35);
§28-1, (28.1)–(28.2))][feynman2010II].
-/

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace MathlibExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-! ### Radial integration on `ℝ²` and `ℝ³` -/

private lemma volume_toSphere_real_fin_two :
    (volume : Measure V2).toSphere.real univ = 2 * π := by
  rw [Measure.toSphere_real_apply_univ]
  norm_num [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  exact Real.pi_pos.le

private lemma volume_toSphere_real_fin_three :
    (volume : Measure V).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ]
  norm_num [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma integrable_comap_subtype_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (f : α → ℝ) :
    Integrable (fun x : s ↦ f x.1) (μ.comap Subtype.val) ↔ IntegrableOn f s μ := by
  rw [IntegrableOn, ← map_comap_subtype_coe hs μ]
  exact ((MeasurableEmbedding.subtype_coe hs).integrable_map_iff (g := f)).symm

private lemma integrable_volumeIoiPow_iff {k : ℕ} (f : ℝ → ℝ) :
    Integrable (fun r : Ioi (0 : ℝ) ↦ f r.1) (Measure.volumeIoiPow k) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ k * f r) (Ioi 0) := by
  rw [Measure.volumeIoiPow]
  have hm : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ k)) := by fun_prop
  have hlt : ∀ᵐ r ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (r.1 ^ k) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hlt]
  have heq : (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (r.1 ^ k)).toReal • f r.1) =
      fun r : Ioi (0 : ℝ) ↦ r.1 ^ k * f r.1 := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.le k), smul_eq_mul]
  rw [heq]
  exact integrable_comap_subtype_iff measurableSet_Ioi (fun r : ℝ ↦ r ^ k * f r)

private lemma integral_volumeIoiPow {k : ℕ} (f : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), f r.1 ∂Measure.volumeIoiPow k =
      ∫ r in Ioi (0 : ℝ), r ^ k * f r := by
  rw [Measure.volumeIoiPow]
  have hm : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ k)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun r : Ioi (0 : ℝ) ↦ (ENNReal.ofReal (r.1 ^ k)).toReal • f r.1) =
      fun r : Ioi (0 : ℝ) ↦ r.1 ^ k * f r.1 := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.le k), smul_eq_mul]
  rw [heq, integral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ r ^ k * f r)]

private lemma integrable_radial_iff {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Ioi 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : ({0}ᶜ : Set E) ≃ᵐ sphere (0 : E) 1 × Ioi (0 : ℝ) :=
    (homeomorphUnitSphereProd E).toMeasurableEquiv
  have hmp : MeasurePreserving e ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hdim : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
    rwa [hdim] at h
  have hae : (({0}ᶜ : Set E) : Set E) =ᵐ[volume] univ := by
    rw [ae_eq_univ, compl_compl]
    simp
  have h0 : Integrable (fun x : E ↦ f ‖x‖) ↔
      Integrable (fun x : ({0}ᶜ : Set E) ↦ f ‖x.1‖)
        ((volume : Measure E).comap Subtype.val) := by
    rw [integrable_comap_subtype_iff (measurableSet_singleton _).compl (fun x : E ↦ f ‖x‖),
      integrableOn_congr_set_ae hae, integrableOn_univ]
  rw [h0]
  have h1 := hmp.symm.integrable_comp_emb e.symm.measurableEmbedding
    (g := fun x : ({0}ᶜ : Set E) ↦ f ‖x.1‖)
  have hfun : (fun x : ({0}ᶜ : Set E) ↦ f ‖x.1‖) ∘ e.symm =
      fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f z.2.1 := by
    funext ⟨θ, r⟩
    simp [e, homeomorphUnitSphereProd_symm_apply_coe, norm_smul, abs_of_pos r.2,
      mem_sphere_zero_iff_norm.mp θ.2]
  rw [← h1, hfun, ← integrable_volumeIoiPow_iff (k := n - 1) f]
  have hμpos : (volume : Measure E).toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hball : (0 : ENNReal) < volume (ball (0 : E) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hfin : (Module.finrank ℝ E : ENNReal) ≠ 0 := by simp [E, hn.ne']
    exact mul_ne_zero hfin hball.ne'
  constructor
  · intro hi
    have hθ := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1
    by_contra hno
    rw [ae_iff] at hθ
    have hsub : {θ : sphere (0 : E) 1 | ¬ Integrable (fun r : Ioi (0 : ℝ) ↦ f r.1)
        (Measure.volumeIoiPow (n - 1))} = univ := by
      ext θ; simp [hno]
    rw [hsub] at hθ
    exact hμpos hθ
  · intro hi
    have hconst : Integrable (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
        (volume : Measure E).toSphere :=
      integrable_const 1
    simpa [one_mul] using hconst.mul_prod hi

private lemma integral_radial {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f r := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : ({0}ᶜ : Set E) ≃ᵐ sphere (0 : E) 1 × Ioi (0 : ℝ) :=
    (homeomorphUnitSphereProd E).toMeasurableEquiv
  have hmp : MeasurePreserving e ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hdim : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
    rwa [hdim] at h
  have h0 : ∫ x : E, f ‖x‖ =
      ∫ x : ({0}ᶜ : Set E), f ‖x.1‖ ∂((volume : Measure E).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E ↦ f ‖x‖),
      ← setIntegral_univ]
    have hae : (({0}ᶜ : Set E) : Set E) =ᵐ[volume] univ := by
      rw [ae_eq_univ, compl_compl]
      simp
    rw [setIntegral_congr_set hae]
  rw [h0, ← hmp.symm.integral_comp e.symm.measurableEmbedding]
  have hfun : (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ‖(e.symm z).1‖) =
      fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ (1 : ℝ) * f z.2.1 := by
    funext ⟨θ, r⟩
    simp [e, homeomorphUnitSphereProd_symm_apply_coe, norm_smul, abs_of_pos r.2,
      mem_sphere_zero_iff_norm.mp θ.2]
  rw [hfun, integral_prod_mul (f := fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
    (g := fun r : Ioi (0 : ℝ) ↦ f r.1), integral_const, smul_eq_mul, mul_one,
    integral_volumeIoiPow (k := n - 1) f]

private lemma integrableOn_radial_ball {n : ℕ} (hn : 0 < n) {R : ℝ} (f : ℝ → ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (closedBall 0 R) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Ioc 0 R) := by
  let g : ℝ → ℝ := fun r ↦ if r ≤ R then f r else 0
  have hind : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x ↦ f ‖x‖) =
      fun x ↦ g ‖x‖ := by
    funext x
    simp [Set.indicator, g]
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet, hind,
    integrable_radial_iff hn]
  have hind2 : (Ioc (0 : ℝ) R).indicator (fun r : ℝ ↦ r ^ (n - 1) * f r) =
      (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
    funext r
    by_cases h0 : 0 < r <;> by_cases hR : r ≤ R <;> simp [Set.indicator, h0, hR, g]
  rw [← integrable_indicator_iff measurableSet_Ioc,
    ← integrable_indicator_iff measurableSet_Ioi, hind2]

private lemma setIntegral_radial_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) :
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, f ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        ∫ r in (0 : ℝ)..R, r ^ (n - 1) * f r := by
  let g : ℝ → ℝ := fun r ↦ if r ≤ R then f r else 0
  have hind : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x ↦ f ‖x‖) =
      fun x ↦ g ‖x‖ := by
    funext x
    simp [Set.indicator, g]
  rw [← integral_indicator isClosed_closedBall.measurableSet, hind, integral_radial hn]
  congr 1
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g r =
      ∫ r in Ioc (0 : ℝ) R, r ^ (n - 1) * f r := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext r
    by_cases h0 : 0 < r <;> by_cases hR' : r ≤ R <;> simp [Set.indicator, h0, hR', g]
  rw [h1, intervalIntegral.integral_of_le hR]

private lemma ball_ae_eq_closedBall_fin {n : ℕ} (hn : 0 < n) (R : ℝ) :
    (ball (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin n)) R

private lemma setIntegral_radial_ball {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        ∫ r in (0 : ℝ)..R, r ^ (n - 1) * f r := by
  rw [setIntegral_congr_set (ball_ae_eq_closedBall_fin hn R), setIntegral_radial_closedBall hn hR]

private lemma integrableOn_radial_compl_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (closedBall 0 R)ᶜ ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Ioi R) := by
  let g : ℝ → ℝ := fun r ↦ if R < r then f r else 0
  have hind : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator (fun x ↦ f ‖x‖) =
      fun x ↦ g ‖x‖ := by
    funext x
    simp [Set.indicator, g]
  rw [← integrable_indicator_iff isClosed_closedBall.isOpen_compl.measurableSet, hind,
    integrable_radial_iff hn]
  have hind2 : (Ioi R).indicator (fun r : ℝ ↦ r ^ (n - 1) * f r) =
      (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
    funext r
    by_cases h0 : 0 < r <;> by_cases hR' : R < r
    · simp [Set.indicator, h0, hR', g]
    · simp [Set.indicator, h0, hR', g]
    · exact absurd (lt_of_le_of_lt hR hR') h0
    · simp [Set.indicator, h0, hR']
  rw [← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi, hind2]

private lemma setIntegral_radial_compl_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) :
    ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, f ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        ∫ r in Ioi R, r ^ (n - 1) * f r := by
  let g : ℝ → ℝ := fun r ↦ if R < r then f r else 0
  have hind : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator (fun x ↦ f ‖x‖) =
      fun x ↦ g ‖x‖ := by
    funext x
    simp [Set.indicator, g]
  rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet, hind,
    integral_radial hn]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext r
  by_cases h0 : 0 < r <;> by_cases hR' : R < r
  · simp [Set.indicator, h0, hR', g]
  · simp [Set.indicator, h0, hR', g]
  · exact absurd (lt_of_le_of_lt hR hR') h0
  · simp [Set.indicator, h0, hR']

/-! ### Linear isometry (identity or Householder reflection) and cylindrical slicing in `ℝ³` -/

private noncomputable def e₀ : V := EuclideanSpace.single 0 1

private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

private lemma exists_isometry_to_e₀ (x : V) :
    ∃ T : V ≃ₗᵢ[ℝ] V, T x = ‖x‖ • e₀ := by
  by_cases hx : x = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ V, by simp [hx]⟩
  let u : V := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hue : u = e₀
  · refine ⟨LinearIsometryEquiv.refl ℝ V, ?_⟩
    change x = ‖x‖ • e₀
    calc x = ‖x‖ • u := by simp [u, smul_smul, norm_ne_zero_iff.mpr hx]
      _ = ‖x‖ • e₀ := by rw [hue]
  · let w : V := u - e₀
    have hw : ‖w‖ ^ 2 ≠ 0 := by
      have : w ≠ 0 := sub_ne_zero.mpr hue
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr this)
    let f : V → V := fun y ↦ y - (2 * inner ℝ w y / ‖w‖ ^ 2) • w
    have hf_lin : ∀ y z : V, f (y + z) = f y + f z := fun y z ↦ by
      simp only [f, inner_add_right]
      have : 2 * (inner ℝ w y + inner ℝ w z) / ‖w‖ ^ 2 =
          2 * inner ℝ w y / ‖w‖ ^ 2 + 2 * inner ℝ w z / ‖w‖ ^ 2 := by ring
      rw [this, add_smul]
      abel
    have hf_smul : ∀ (a : ℝ) (y : V), f (a • y) = a • f y := fun a y ↦ by
      simp only [f, real_inner_smul_right, smul_sub, smul_smul]
      congr 2; ring
    have hf_inv : ∀ y : V, f (f y) = y := fun y ↦ by
      simp only [f, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hc : 2 * (inner ℝ w y - 2 * inner ℝ w y / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w y / ‖w‖ ^ 2) := by
        rw [div_mul_cancel₀ _ hw]; ring
      rw [hc, neg_smul]
      abel
    have hf_norm : ∀ y : V, ‖f y‖ = ‖y‖ := fun y ↦ by
      have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [f, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, real_inner_comm y w]
        field_simp; ring
      nlinarith [norm_nonneg (f y), norm_nonneg y]
    let T : V ≃ₗᵢ[ℝ] V :=
      { toFun := f
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv
        map_add' := hf_lin
        map_smul' := hf_smul
        norm_map' := hf_norm }
    refine ⟨T, ?_⟩
    have hTu : f u = e₀ := by
      have hwsq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u e₀ := by
        rw [norm_sub_sq_real, hu, norm_e₀]; ring
      have hwu : inner ℝ w u = 1 - inner ℝ u e₀ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm e₀ u]; ring
      have hc : 2 * inner ℝ w u / ‖w‖ ^ 2 = 1 := by
        rw [div_eq_one_iff_eq hw, hwsq, hwu]; ring
      simp [f, hc, w]
    have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, norm_ne_zero_iff.mpr hx]
    change f x = ‖x‖ • e₀
    rw [hx_eq, hf_smul, hTu, norm_smul, hu, Real.norm_of_nonneg (norm_nonneg x), mul_one]

private noncomputable def splitV : V ≃ᵐ ℝ × V2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_splitV :
    MeasurePreserving splitV (volume : Measure V) (volume : Measure (ℝ × V2)) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  rw [Measure.volume_eq_prod]
  exact h3.comp (h2.comp h1)

private lemma norm_sq_splitV (y : V) :
    ‖y‖ ^ 2 = (splitV y).1 ^ 2 + ‖(splitV y).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  change (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = (y 0) ^ 2 + ((y 1) ^ 2 + (y 2) ^ 2)
  ring

private lemma norm_sub_e₀_sq_splitV (r : ℝ) (y : V) :
    ‖r • e₀ - y‖ ^ 2 = ((splitV y).1 - r) ^ 2 + ‖(splitV y).2‖ ^ 2 := by
  have h := norm_sq_splitV (r • e₀ - y)
  have h1 : (splitV (r • e₀ - y)).1 = r - (splitV y).1 := by
    change r * e₀ 0 - y 0 = r - y 0
    simp [e₀]
  have h2 : (splitV (r • e₀ - y)).2 = -(splitV y).2 := by
    ext i
    fin_cases i
    · change r * e₀ 1 - y 1 = -y 1; simp [e₀]
    · change r * e₀ 2 - y 2 = -y 2; simp [e₀]
  rw [h, h1, h2, norm_neg]
  ring

/-! ### Integrability and closed form of the Coulomb potential of a uniform ball -/

private lemma integrableOn_inv_norm_closedBall (x : V) (R : ℝ) :
    IntegrableOn (fun y : V ↦ 1 / ‖x - y‖) (closedBall (0 : V) R) := by
  have hsub : closedBall (0 : V) R ⊆ closedBall x (max R 0 + ‖x‖) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ ≤ max R 0 + ‖x‖ := by linarith [le_max_left R 0]
  refine IntegrableOn.mono_set ?_ hsub
  let M := max R 0 + ‖x‖
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet]
  have htrans : (closedBall x M).indicator (fun y : V ↦ 1 / ‖x - y‖) =
      fun y : V ↦ (closedBall (0 : V) M).indicator (fun z : V ↦ 1 / ‖z‖) (x - y) := by
    funext y
    by_cases hy : y ∈ closedBall x M
    · have hz : x - y ∈ closedBall (0 : V) M := by
        rw [mem_closedBall_zero_iff, norm_sub_rev]
        simpa [mem_closedBall, dist_eq_norm] using hy
      simp [Set.indicator, hy, hz]
    · have hz : x - y ∉ closedBall (0 : V) M := by
        rw [mem_closedBall_zero_iff, norm_sub_rev]
        simpa [mem_closedBall, dist_eq_norm] using hy
      simp [Set.indicator, hy, hz]
  rw [htrans]
  have h0 : Integrable ((closedBall (0 : V) M).indicator (fun z : V ↦ 1 / ‖z‖)) := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet,
      integrableOn_radial_ball (by norm_num) (fun r ↦ 1 / r)]
    have heq : EqOn (fun r : ℝ ↦ r ^ (3 - 1) * (1 / r)) (fun r : ℝ ↦ r) (Ioc 0 M) := by
      intro r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      change r ^ 2 * (1 / r) = r
      field_simp
    rw [integrableOn_congr_fun heq measurableSet_Ioc]
    exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact h0.comp_sub_left x

private lemma disk_inv_sqrt_integral {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    ∫ w in closedBall (0 : V2) a, 1 / Real.sqrt (d + ‖w‖ ^ 2) =
      2 * π * (Real.sqrt (d + a ^ 2) - Real.sqrt d) := by
  rw [setIntegral_radial_closedBall (by norm_num) ha (fun r ↦ 1 / Real.sqrt (d + r ^ 2)),
    volume_toSphere_real_fin_two]
  congr 1
  simp only [Nat.reduceSub, pow_one]
  let F : ℝ → ℝ := fun r ↦ Real.sqrt (d + r ^ 2)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) a,
      HasDerivAt F (r * (1 / Real.sqrt (d + r ^ 2))) r := by
    intro r _
    have hpos : 0 < d + r ^ 2 := by positivity
    have h1 := ((hasDerivAt_const r d).add (hasDerivAt_pow 2 r)).sqrt hpos.ne'
    convert h1 using 1
    simp [div_eq_mul_inv]
    ring
  have hcont : ContinuousOn (fun r : ℝ ↦ r * (1 / Real.sqrt (d + r ^ 2))) (uIcc 0 a) := by
    refine Continuous.continuousOn ?_
    refine continuous_id.mul
      (continuous_const.div ?_ fun r ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [F]

private lemma integral_sqrt_linear {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R : ℝ)..R, Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) =
      ((R + r) ^ 3 - |R - r| ^ 3) / (3 * r) := by
  let g : ℝ → ℝ := fun z ↦ R ^ 2 + r ^ 2 - 2 * r * z
  let F : ℝ → ℝ := fun z ↦ -(g z) ^ (3 / 2 : ℝ) / (3 * r)
  have hcontF : ContinuousOn F (uIcc (-R) R) := by
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) _
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by norm_num)
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hderivF : ∀ z ∈ Ioo (-R) R, HasDerivAt F (Real.sqrt (g z)) z := by
    intro z hz
    have hg_pos : 0 < g z := by
      have : (R - r) ^ 2 < g z := by dsimp only [g]; nlinarith [hz.2, hr]
      linarith [sq_nonneg (R - r)]
    have hdg : HasDerivAt g (-2 * r) z := by
      have h := (hasDerivAt_const z (R ^ 2 + r ^ 2)).sub
        ((hasDerivAt_id' z).const_mul (2 * r))
      convert h using 1; ring
    have hdp := hdg.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hg_pos.ne')
    have h1 := (hdp.neg).div_const (3 * r)
    convert h1 using 1
    have hpow : g z ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (g z) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hpow]; field_simp
  have hcontG : ContinuousOn (fun z ↦ Real.sqrt (g z)) (uIcc (-R) R) :=
    (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -R ≤ R)
    (by simpa [uIcc_of_le (by linarith : -R ≤ R)] using hcontF)
    hderivF hcontG.intervalIntegrable
  rw [hftc]
  have hL : g (-R) = (R + r) ^ 2 := by dsimp [g]; ring
  have hU : g R = (R - r) ^ 2 := by dsimp [g]; ring
  have hrp : ∀ t : ℝ, (t ^ 2) ^ (3 / 2 : ℝ) = |t| ^ 3 := fun t ↦ by
    rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
    norm_num
  simp only [F, hL, hU, hrp, abs_of_pos (by linarith : 0 < R + r)]
  ring

private lemma integral_abs_sub_ball {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ z in (-R : ℝ)..R, |z - r| =
      if r ≤ R then R ^ 2 + r ^ 2 else 2 * R * r := by
  have hint_sub : ∀ a b : ℝ,
      ∫ z in a..b, (r - z) = (r * b - b ^ 2 / 2) - (r * a - a ^ 2 / 2) := fun a b ↦ by
    have hderiv : ∀ z ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ r * t - t ^ 2 / 2) (r - z) z := by
      intro z _
      convert ((hasDerivAt_id' z).const_mul r).sub ((hasDerivAt_pow 2 z).div_const 2) using 1
      norm_num
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_const.sub continuous_id).continuousOn.intervalIntegrable
  have hint_add : ∀ a b : ℝ,
      ∫ z in a..b, (z - r) = (b ^ 2 / 2 - r * b) - (a ^ 2 / 2 - r * a) := fun a b ↦ by
    have hderiv : ∀ z ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - r * t) (z - r) z := by
      intro z _
      convert ((hasDerivAt_pow 2 z).div_const 2).sub ((hasDerivAt_id' z).const_mul r) using 1
      norm_num
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.sub continuous_const).continuousOn.intervalIntegrable
  split_ifs with hle
  · have h1 : ∫ z in (-R : ℝ)..r, |z - r| = (r + R) ^ 2 / 2 := by
      have heq : EqOn (fun z : ℝ ↦ |z - r|) (fun z : ℝ ↦ r - z) (uIcc (-R) r) := by
        intro z hz
        rw [uIcc_of_le (by linarith)] at hz
        dsimp only
        rw [abs_of_nonpos (by linarith [hz.2])]; ring
      rw [intervalIntegral.integral_congr heq, hint_sub]; ring
    have h2 : ∫ z in r..R, |z - r| = (R - r) ^ 2 / 2 := by
      have heq : EqOn (fun z : ℝ ↦ |z - r|) (fun z : ℝ ↦ z - r) (uIcc r R) := by
        intro z hz
        rw [uIcc_of_le hle] at hz
        dsimp only
        rw [abs_of_nonneg (by linarith [hz.1])]
      rw [intervalIntegral.integral_congr heq, hint_add]; ring
    have hcont : Continuous (fun z : ℝ ↦ |z - r|) := (continuous_id.sub continuous_const).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), h1, h2]
    ring
  · have hlt : R < r := not_le.mp hle
    have heq : EqOn (fun z : ℝ ↦ |z - r|) (fun z : ℝ ↦ r - z) (uIcc (-R) R) := by
      intro z hz
      rw [uIcc_of_le (by linarith)] at hz
      dsimp only
      rw [abs_of_nonpos (by linarith [hz.2])]; ring
    rw [intervalIntegral.integral_congr heq, hint_sub]; ring

private lemma coulomb_potential_ball_formula {R : ℝ} (hR : 0 < R) (x : V) :
    ∫ y in closedBall (0 : V) R, 1 / ‖x - y‖ =
      if ‖x‖ ≤ R then 2 * π * (R ^ 2 - ‖x‖ ^ 2 / 3)
      else 4 * π * R ^ 3 / (3 * ‖x‖) := by
  obtain ⟨T, hTx⟩ := exists_isometry_to_e₀ x
  have hiso : ∫ y in closedBall (0 : V) R, 1 / ‖x - y‖ =
      ∫ y in closedBall (0 : V) R, 1 / ‖‖x‖ • e₀ - y‖ := by
    have hmp := T.symm.measurePreserving
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_indicator isClosed_closedBall.measurableSet,
      ← hmp.integral_comp T.symm.toHomeomorph.measurableEmbedding]
    congr 1
    funext y
    have hmem : T.symm y ∈ closedBall (0 : V) R ↔ y ∈ closedBall (0 : V) R := by
      simp [T.symm.norm_map]
    have hnorm : ‖x - T.symm y‖ = ‖‖x‖ • e₀ - y‖ := by
      rw [← hTx, ← T.norm_map (x - T.symm y), map_sub, T.apply_symm_apply]
    simp [Set.indicator, hmem, hnorm]
  rw [hiso]
  set r := ‖x‖ with hr_def
  by_cases hr0 : r = 0
  · simp only [hr0, zero_smul, zero_sub, norm_neg, hR.le, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero]
    rw [setIntegral_radial_closedBall (by norm_num) hR.le (fun s ↦ 1 / s),
      volume_toSphere_real_fin_three]
    have heq : EqOn (fun s : ℝ ↦ s ^ (3 - 1) * (1 / s)) (fun s : ℝ ↦ s) (uIcc 0 R) := by
      intro s hs
      rw [uIcc_of_le hR.le] at hs
      by_cases hs0 : s = 0
      · simp [hs0]
      · change s ^ 2 * (1 / s) = s; field_simp
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      intro s _
      convert (hasDerivAt_pow 2 s).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by exact continuous_id.continuousOn.intervalIntegrable)]
    ring
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hr0)
  let F : ℝ × V2 → ℝ := fun p ↦
    if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then
      1 / Real.sqrt ((p.1 - r) ^ 2 + ‖p.2‖ ^ 2)
    else 0
  have hcomp : (closedBall (0 : V) R).indicator (fun y : V ↦ 1 / ‖r • e₀ - y‖) =
      F ∘ splitV := by
    funext y
    have hball : y ∈ closedBall (0 : V) R ↔
        (splitV y).1 ^ 2 + ‖(splitV y).2‖ ^ 2 ≤ R ^ 2 := by
      rw [mem_closedBall_zero_iff, ← norm_sq_splitV y]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg y], fun h ↦ by nlinarith [norm_nonneg y, hR]⟩
    have hn : ‖r • e₀ - y‖ =
        Real.sqrt (((splitV y).1 - r) ^ 2 + ‖(splitV y).2‖ ^ 2) := by
      rw [← norm_sub_e₀_sq_splitV r y, Real.sqrt_sq (norm_nonneg _)]
    simp [Set.indicator, F, hball, hn]
  have hiV :
      Integrable ((closedBall (0 : V) R).indicator (fun y : V ↦ 1 / ‖r • e₀ - y‖)) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_inv_norm_closedBall (r • e₀) R)
  have hiF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    rw [hcomp] at hiV
    exact (measurePreserving_splitV.integrable_comp_emb splitV.measurableEmbedding).mp hiV
  rw [← integral_indicator isClosed_closedBall.measurableSet, hcomp]
  change ∫ y : V, F (splitV y) = _
  rw [measurePreserving_splitV.integral_comp splitV.measurableEmbedding, Measure.volume_eq_prod,
    integral_prod F hiF]
  let g : ℝ → ℝ := fun z ↦
    2 * π * (Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) - |z - r|)
  have hae : (fun z : ℝ ↦ ∫ w : V2, F (z, w)) =ᵐ[volume]
      (Icc (-R) R).indicator g := by
    have hnull : ({-R, R, r} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [compl_mem_ae_iff]
      exact Set.Countable.measure_zero (by simp) volume
    filter_upwards [hnull] with z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    by_cases hzI : z ∈ Icc (-R) R
    · have hzlt : |z| < R := by
        rw [abs_lt]
        exact ⟨lt_of_le_of_ne hzI.1 (Ne.symm hz.1), lt_of_le_of_ne hzI.2 hz.2.1⟩
      have hrad : 0 < R ^ 2 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
      have hd : 0 < (z - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz.2.2)
      let a := Real.sqrt (R ^ 2 - z ^ 2)
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hslice : (fun w : V2 ↦ F (z, w)) =
          (closedBall (0 : V2) a).indicator
            (fun w : V2 ↦ 1 / Real.sqrt ((z - r) ^ 2 + ‖w‖ ^ 2)) := by
        funext w
        have hmem : w ∈ closedBall (0 : V2) a ↔ z ^ 2 + ‖w‖ ^ 2 ≤ R ^ 2 := by
          rw [mem_closedBall_zero_iff]
          constructor
          · intro hw
            have hsq : ‖w‖ ^ 2 ≤ a ^ 2 := by nlinarith [norm_nonneg w, ha]
            rw [Real.sq_sqrt hrad.le] at hsq
            linarith
          · intro hw
            have hsq : ‖w‖ ^ 2 ≤ R ^ 2 - z ^ 2 := by linarith
            exact (Real.le_sqrt (norm_nonneg w) hrad.le).mpr hsq
        simp [F, Set.indicator, hmem]
      rw [hslice, integral_indicator isClosed_closedBall.measurableSet,
        disk_inv_sqrt_integral hd ha, Set.indicator_of_mem hzI]
      have hsq1 : (z - r) ^ 2 + a ^ 2 = R ^ 2 + r ^ 2 - 2 * r * z := by
        rw [Real.sq_sqrt hrad.le]; ring
      rw [hsq1, Real.sqrt_sq_eq_abs]
    · have hout : ∀ w : V2, F (z, w) = 0 := fun w ↦ by
        simp only [F, ite_eq_right_iff]
        intro hle
        exfalso; apply hzI
        have hsq : z ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖w‖]
        exact ⟨by nlinarith [hR], by nlinarith [hR]⟩
      simp [hout, Set.indicator_of_notMem hzI]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have h1 : IntervalIntegrable (fun z : ℝ ↦ Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z))
      volume (-R) R :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id)))
      |>.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun z : ℝ ↦ |z - r|) volume (-R) R :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable _ _
  change ∫ z in (-R : ℝ)..R,
      2 * π * (Real.sqrt (R ^ 2 + r ^ 2 - 2 * r * z) - |z - r|) = _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
    integral_sqrt_linear hR hr, integral_abs_sub_ball hR hr]
  split_ifs with hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    field_simp; ring
  · have hlt : R < r := not_le.mp hle
    rw [abs_of_neg (sub_neg.mpr hlt)]
    field_simp; ring

/-! ### Main theorem -/

/-- For real charge `Q` and positive vacuum permittivity `ε₀`, take any radius `R > 0`.
The density is `c = 3 Q / (4 π R³)` on the closed ball about zero in three dimensions and zero
elsewhere. With `φ` its Coulomb potential and `E = -∇φ`, the energy `U = (1/2) ∫ ρ φ` equals
`(ε₀/2) ∫ ‖E‖²` over all space and is `(3/5) Q² / (4 π ε₀ R)`. The open interior and
strict exterior contribute `Q² / (40 π ε₀ R)` and `Q² / (8 π ε₀ R)` to the field energy,
respectively (**derived here**).

At fixed density the charge up to radius `r` is `q(r) = Q r³ / R³`. For `0 < r ≤ R`, its rate
of increase is `4 π c r²` and the energy of the growing ball has derivative
`q(r) q'(r) / (4 π ε₀ r)`. Integrating this shell cost from zero to `R` gives `U`, equivalently
`4 π c² R⁵ / (15 ε₀)`. At fixed nonzero charge, `U` tends to positive infinity as the radius
approaches zero from above (**derived here**).

The source gives the assembly calculation and the general energy integrals. It does not prove
the field-energy split for the solid ball; its point-charge discussion uses a surface charge
rather than taking the limit of uniform volume charges.

Source: [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II
(§8-1, (8.4)–(8.7); §8-5, (8.27)–(8.28), (8.30), (8.35);
§28-1, (28.1)–(28.2))][feynman2010II]. -/
public theorem uniformlyChargedBall_energy {Q ε₀ : ℝ} (hε : 0 < ε₀) :
    let density (a R : ℝ) (x : V) := if ‖x‖ ≤ R then 3 * a / (4 * π * R ^ 3) else 0
    let φ (a R : ℝ) (x : V) := 1 / (4 * π * ε₀) * ∫ y, density a R y / ‖x - y‖
    let U (a R : ℝ) := (1 / 2 : ℝ) * ∫ x, density a R x * φ a R x
    (∀ R : ℝ, 0 < R →
      let E := fun x : V ↦ -gradient (φ Q R) x
      let c := 3 * Q / (4 * π * R ^ 3)
      let q := fun r : ℝ ↦ Q * r ^ 3 / R ^ 3
      let cost := fun r : ℝ ↦ q r * (4 * π * c * r ^ 2) / (4 * π * ε₀ * r)
      U Q R = ε₀ / 2 * (∫ x, ‖E x‖ ^ 2) ∧
      U Q R = 3 / 5 * (Q ^ 2 / (4 * π * ε₀ * R)) ∧
      ε₀ / 2 * (∫ x in ball (0 : V) R, ‖E x‖ ^ 2) = Q ^ 2 / (40 * π * ε₀ * R) ∧
      ε₀ / 2 * (∫ x in (closedBall (0 : V) R)ᶜ, ‖E x‖ ^ 2) =
        Q ^ 2 / (8 * π * ε₀ * R) ∧
      (∀ r ∈ Ioc 0 R, HasDerivAt q (4 * π * c * r ^ 2) r ∧
        HasDerivAt (fun s ↦ U (q s) s) (cost r) r) ∧
      (∫ r in (0 : ℝ)..R, cost r) = U Q R ∧
      U Q R = 4 * π * c ^ 2 * R ^ 5 / (15 * ε₀)) ∧
    (Q ≠ 0 → Tendsto (U Q) (𝓝[>] 0) atTop) := by
  intro density φ U
  have hpi : 0 < π := Real.pi_pos
  have hφ_eq : ∀ a R : ℝ, 0 < R → ∀ x : V,
      φ a R x = if ‖x‖ ≤ R then a / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)
        else a / (4 * π * ε₀ * ‖x‖) := by
    intro a R hR x
    dsimp only [φ, density]
    have hfun :
        (fun y : V ↦ (if ‖y‖ ≤ R then 3 * a / (4 * π * R ^ 3) else 0) / ‖x - y‖) =
        (closedBall (0 : V) R).indicator
          (fun y : V ↦ (3 * a / (4 * π * R ^ 3)) * (1 / ‖x - y‖)) := by
      funext y
      by_cases hy : ‖y‖ ≤ R <;> simp [Set.indicator, hy, div_eq_mul_inv]
    rw [hfun, integral_indicator isClosed_closedBall.measurableSet, integral_const_mul,
      coulomb_potential_ball_formula hR x]
    split_ifs with hx
    · field_simp; ring
    · field_simp
  have hU_eq : ∀ a R : ℝ, 0 < R → U a R = 3 * a ^ 2 / (20 * π * ε₀ * R) := by
    intro a R hR
    dsimp only [U]
    have hfun : (fun x : V ↦ density a R x * φ a R x) =
        (closedBall (0 : V) R).indicator (fun x : V ↦
          (3 * a / (4 * π * R ^ 3)) * (a / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2))) := by
      funext x
      rw [hφ_eq a R hR x]
      by_cases hx : ‖x‖ ≤ R <;> simp [density, Set.indicator, hx]
    rw [hfun, integral_indicator isClosed_closedBall.measurableSet,
      setIntegral_radial_closedBall (by norm_num) hR.le
        (fun r ↦ (3 * a / (4 * π * R ^ 3)) * (a / (8 * π * ε₀ * R) * (3 - r ^ 2 / R ^ 2))),
      volume_toSphere_real_fin_three]
    have hpull : ∫ r in (0 : ℝ)..R,
        r ^ (3 - 1) *
          ((3 * a / (4 * π * R ^ 3)) * (a / (8 * π * ε₀ * R) * (3 - r ^ 2 / R ^ 2))) =
        (3 * a / (4 * π * R ^ 3)) * (a / (8 * π * ε₀ * R)) *
          ∫ r in (0 : ℝ)..R, (3 * r ^ 2 - r ^ 4 / R ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext r; simp only [Nat.reduceSub]; ring
    rw [hpull]
    have hint : ∫ r in (0 : ℝ)..R, (3 * r ^ 2 - r ^ 4 / R ^ 2) = 4 * R ^ 3 / 5 := by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ ↦ t ^ 3 - t ^ 5 / (5 * R ^ 2))
            (3 * r ^ 2 - r ^ 4 / R ^ 2) r := by
        intro r _
        have h1 := (hasDerivAt_pow 3 r).sub ((hasDerivAt_pow 5 r).div_const (5 * R ^ 2))
        convert h1 using 1
        field_simp; ring
      have hcont : Continuous (fun r : ℝ ↦ 3 * r ^ 2 - r ^ 4 / R ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      field_simp; ring
    rw [hint]
    field_simp; ring
  have hint_r4 : ∀ R : ℝ, ∫ r in (0 : ℝ)..R, r ^ 4 = R ^ 5 / 5 := fun R ↦ by
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (r ^ 4) r := by
      intro r _
      convert (hasDerivAt_pow 5 r).div_const 5 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_pow 4).intervalIntegrable _ _)]
    ring
  constructor
  · intro R hR E c q cost
    have hE_in : ∀ x ∈ ball (0 : V) R, E x = (Q / (4 * π * ε₀ * R ^ 3)) • x := by
      intro x hx
      have hev : φ Q R =ᶠ[𝓝 x]
          fun y : V ↦ Q / (8 * π * ε₀ * R) * (3 - ‖y‖ ^ 2 / R ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [hφ_eq Q R hR y, ite_eq_left (mem_ball_zero_iff.mp hy).le]
      have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hgrad :
          HasGradientAt (fun y : V ↦ Q / (8 * π * ε₀ * R) * (3 - ‖y‖ ^ 2 / R ^ 2))
          (-(Q / (4 * π * ε₀ * R ^ 3)) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have h1 := ((hasFDerivAt_const (3 : ℝ) x).sub (hfd.mul_const (R ^ 2)⁻¹)).const_mul
          (Q / (8 * π * ε₀ * R))
        convert h1 using 1
        · funext y; simp [div_eq_mul_inv]
        · ext v
          simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
          field_simp; ring
      have hg : gradient (φ Q R) x = -(Q / (4 * π * ε₀ * R ^ 3)) • x :=
        (hgrad.congr_of_eventuallyEq hev).gradient
      dsimp only [E]
      rw [hg, neg_smul, neg_neg]
    have hE_out : ∀ x ∈ (closedBall (0 : V) R)ᶜ,
        E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x := by
      intro x hx
      have hgt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      have hne : x ≠ 0 := norm_pos_iff.mp (hR.trans hgt)
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hev : φ Q R =ᶠ[𝓝 x] fun y : V ↦ Q / (4 * π * ε₀ * ‖y‖) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        rw [hφ_eq Q R hR y, ite_eq_right (by simpa [mem_closedBall_zero_iff] using hy)]
      have hnorm : HasFDerivAt (fun y : V ↦ ‖y‖)
          ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
        have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
        have heq : (fun y : V ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : V ↦ ‖y‖ :=
          funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
        rw [heq] at hsq
        convert hsq using 1
        ext v
        simp [smul_eq_mul]
        field_simp
      have hgrad : HasGradientAt (fun y : V ↦ Q / (4 * π * ε₀ * ‖y‖))
          (-(Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hposC : 4 * π * ε₀ ≠ 0 := by positivity
        have h1 := ((hasDerivAt_inv (mul_ne_zero hposC hn)).comp_hasFDerivAt
          x (hnorm.const_mul (4 * π * ε₀))).const_mul Q
        convert h1 using 1
        · ext y; simp [div_eq_mul_inv]
        · ext v
          simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
          field_simp
      have hg : gradient (φ Q R) x = -(Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x :=
        (hgrad.congr_of_eventuallyEq hev).gradient
      dsimp only [E]
      rw [hg, neg_smul, neg_neg]
    have hnormE_in : EqOn (fun x : V ↦ ‖E x‖ ^ 2)
        (fun x : V ↦ (Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * ‖x‖ ^ 2) (ball (0 : V) R) := by
      intro x hx
      dsimp only
      rw [hE_in x hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnormE_out : EqOn (fun x : V ↦ ‖E x‖ ^ 2)
        (fun x : V ↦ (Q / (4 * π * ε₀)) ^ 2 * (1 / ‖x‖ ^ 4))
        (closedBall (0 : V) R)ᶜ := by
      intro x hx
      dsimp only
      have hgt : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      have hn : ‖x‖ ≠ 0 := (hR.trans hgt).ne'
      rw [hE_out x hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
    have hEn_in_int : IntegrableOn (fun x : V ↦ ‖E x‖ ^ 2) (ball (0 : V) R) := by
      refine IntegrableOn.congr_fun ?_ hnormE_in.symm isOpen_ball.measurableSet
      refine IntegrableOn.mono_set ?_ ball_subset_closedBall
      rw [integrableOn_radial_ball (by norm_num)
        (fun r ↦ (Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * r ^ 2)]
      have hcont : Continuous (fun r : ℝ ↦
          r ^ (3 - 1) * ((Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * r ^ 2)) := by fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hEn_out_int : IntegrableOn (fun x : V ↦ ‖E x‖ ^ 2) (closedBall (0 : V) R)ᶜ := by
      refine IntegrableOn.congr_fun ?_ hnormE_out.symm
        isClosed_closedBall.isOpen_compl.measurableSet
      rw [integrableOn_radial_compl_closedBall (by norm_num) hR.le
        (fun r ↦ (Q / (4 * π * ε₀)) ^ 2 * (1 / r ^ 4))]
      have heq : EqOn (fun r : ℝ ↦ r ^ (3 - 1) * ((Q / (4 * π * ε₀)) ^ 2 * (1 / r ^ 4)))
          (fun r : ℝ ↦ (Q / (4 * π * ε₀)) ^ 2 * r ^ (-2 : ℝ)) (Ioi R) := by
        intro r hr
        have hr0 : 0 < r := hR.trans hr
        simp only [Nat.reduceSub, Real.rpow_neg hr0.le]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      rw [integrableOn_congr_fun heq measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR).const_mul _
    have hEn_in_val : ε₀ / 2 * (∫ x in ball (0 : V) R, ‖E x‖ ^ 2) =
        Q ^ 2 / (40 * π * ε₀ * R) := by
      rw [setIntegral_congr_fun isOpen_ball.measurableSet hnormE_in,
        setIntegral_radial_ball (by norm_num) hR.le
          (fun r ↦ (Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * r ^ 2),
        volume_toSphere_real_fin_three]
      have hpull : ∫ r in (0 : ℝ)..R,
          r ^ (3 - 1) * ((Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * r ^ 2) =
          (Q / (4 * π * ε₀ * R ^ 3)) ^ 2 * ∫ r in (0 : ℝ)..R, r ^ 4 := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext r; simp only [Nat.reduceSub]; ring
      rw [hpull, hint_r4 R]
      field_simp; ring
    have hEn_out_val : ε₀ / 2 * (∫ x in (closedBall (0 : V) R)ᶜ, ‖E x‖ ^ 2) =
        Q ^ 2 / (8 * π * ε₀ * R) := by
      rw [setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet hnormE_out,
        setIntegral_radial_compl_closedBall (by norm_num) hR.le
          (fun r ↦ (Q / (4 * π * ε₀)) ^ 2 * (1 / r ^ 4)),
        volume_toSphere_real_fin_three]
      have heq : EqOn (fun r : ℝ ↦ r ^ (3 - 1) * ((Q / (4 * π * ε₀)) ^ 2 * (1 / r ^ 4)))
          (fun r : ℝ ↦ (Q / (4 * π * ε₀)) ^ 2 * r ^ (-2 : ℝ)) (Ioi R) := by
        intro r hr
        have hr0 : 0 < r := hR.trans hr
        simp only [Nat.reduceSub, Real.rpow_neg hr0.le]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      field_simp; ring
    have hEn_tot : ε₀ / 2 * (∫ x, ‖E x‖ ^ 2) = 3 * Q ^ 2 / (20 * π * ε₀ * R) := by
      have hae : ball (0 : V) R ∪ (closedBall (0 : V) R)ᶜ =ᵐ[volume] univ := by
        rw [ae_eq_univ]
        have hcomp : (ball (0 : V) R ∪ (closedBall (0 : V) R)ᶜ)ᶜ = sphere (0 : V) R := by
          ext x
          simp only [mem_compl_iff, mem_union, not_or, not_not, mem_ball_zero_iff,
            mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
          constructor
          · intro ⟨h1, h2⟩; exact le_antisymm h2 (le_of_not_gt h1)
          · intro h; exact ⟨by linarith, h.le⟩
        rw [hcomp]
        exact Measure.addHaar_sphere volume (0 : V) R
      have hdisj : Disjoint (ball (0 : V) R) (closedBall (0 : V) R)ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr ball_subset_closedBall
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hdisj isClosed_closedBall.isOpen_compl.measurableSet
          hEn_in_int hEn_out_int,
        mul_add, hEn_in_val, hEn_out_val]
      field_simp; ring
    refine ⟨?_, ?_, hEn_in_val, hEn_out_val, ?_, ?_, ?_⟩
    · rw [hU_eq Q R hR, hEn_tot]
    · rw [hU_eq Q R hR]; field_simp; ring
    · intro r hr
      have hrpos : 0 < r := hr.1
      have hdq : HasDerivAt q (4 * π * c * r ^ 2) r := by
        have h1 := ((hasDerivAt_pow 3 r).const_mul Q).div_const (R ^ 3)
        convert h1 using 1
        dsimp only [c]
        field_simp; norm_num; left; ring
      refine ⟨hdq, ?_⟩
      have hev : (fun s : ℝ ↦ U (q s) s) =ᶠ[𝓝 r]
          fun s : ℝ ↦ (3 * Q ^ 2 / (20 * π * ε₀ * R ^ 6)) * s ^ 5 := by
        filter_upwards [isOpen_Ioi.mem_nhds hrpos] with s hs
        rw [hU_eq (q s) s hs]
        dsimp only [q]
        field_simp
      have hdU : HasDerivAt (fun s : ℝ ↦ (3 * Q ^ 2 / (20 * π * ε₀ * R ^ 6)) * s ^ 5)
          (cost r) r := by
        have h1 := (hasDerivAt_pow 5 r).const_mul (3 * Q ^ 2 / (20 * π * ε₀ * R ^ 6))
        convert h1 using 1
        dsimp only [cost, q, c]
        field_simp; norm_num; ring
      exact hdU.congr_of_eventuallyEq hev
    · have hcost_eq : ∀ r : ℝ, cost r = (3 * Q ^ 2 / (4 * π * ε₀ * R ^ 6)) * r ^ 4 := by
        intro r
        by_cases hr0 : r = 0
        · simp [cost, q, hr0]
        · dsimp only [cost, q, c]
          field_simp
      simp_rw [hcost_eq]
      rw [intervalIntegral.integral_const_mul, hint_r4 R, hU_eq Q R hR]
      field_simp; ring
    · rw [hU_eq Q R hR]
      dsimp only [c]
      field_simp; ring
  · intro hQ
    have hcoeff : 0 < 3 * Q ^ 2 / (20 * π * ε₀) := by positivity
    have hev : U Q =ᶠ[𝓝[>] 0] fun R : ℝ ↦ (3 * Q ^ 2 / (20 * π * ε₀)) * R⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with R hR
      rw [hU_eq Q R hR]
      ring
    exact Tendsto.congr' hev.symm (tendsto_inv_nhdsGT_zero.const_mul_atTop hcoeff)

end MathlibExt.Physics
