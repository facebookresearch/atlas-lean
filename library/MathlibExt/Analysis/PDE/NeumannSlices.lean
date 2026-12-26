/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannContractive
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial slices of square-integrable fields

Take the L² class of each spatial slice where defined, using zero on the exceptional
set of times. Tensor tests recover time integrals of spatial pairings.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T

/-- Real L² on `U × (0, T)`, with the two restricted Lebesgue measures. -/
public abbrev SpaceTimeL2 (U : Set (E n)) (T : ℝ) :=
  Lp ℝ 2 ((volume.restrict U).prod (volume.restrict (Ioo 0 T)))

/-- The L² class of the spatial slice at `t`, with value zero where the slice is not in L². -/
public def slice (u : SpaceTimeL2 U T) (t : ℝ) : ScalarL2 U := by
  classical
  exact if h : MemLp (fun x => u (x, t)) 2 (volume.restrict U) then h.toLp _ else 0

/-- Almost every spatial slice agrees almost everywhere with the corresponding section
of the chosen space-time representative. -/
public theorem slice_ae (u : SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, ⇑(slice u t) =ᵐ[volume.restrict U] fun x => u (x, t) := by
  have hu := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  filter_upwards [hu.prod_left_ae] with t ht
  have hs : MemLp (fun x => u (x, t)) 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq ((Lp.stronglyMeasurable u).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr ht
  rw [slice, dite_eq_left hs]
  exact hs.coeFn_toLp

/-- A joint almost-everywhere identity for any representative gives the corresponding
identity of almost all slices, by Fubini and `slice_ae`. -/
public theorem slice_eq {u : SpaceTimeL2 U T} {f : E n × ℝ → ℝ}
    (h : ⇑u =ᵐ[(volume.restrict U).prod (volume.restrict I)] f) :
    ∀ᵐ t ∂volume.restrict I, ⇑(slice u t) =ᵐ[volume.restrict U] fun x => f (x, t) := by
  have h' := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [slice_ae u, h'] with t ht he
  exact ht.trans he

/-- For two cylinder L² fields, the spatial inner products of their slices are
integrable in time with integral the cylinder inner product, by Fubini. -/
public theorem inner_slices (u v : SpaceTimeL2 U T) :
    Integrable (fun t => ⟪slice u t, slice v t⟫) (volume.restrict I) ∧
      ⟪u, v⟫ = ∫ t in I, ⟪slice u t, slice v t⟫ := by
  have h : Integrable (fun z => u z * v z) ((volume.restrict U).prod (volume.restrict I)) :=
    (Lp.memLp u).integrable_mul (Lp.memLp v)
  have he : (fun t => ⟪slice u t, slice v t⟫) =ᵐ[volume.restrict I]
      fun t => ∫ x in U, u (x, t) * v (x, t) := by
    filter_upwards [slice_ae u, slice_ae v] with t hx hy
    exact pairing hx hy
  refine ⟨h.integral_prod_right.congr he.symm, ?_⟩
  rw [pairing (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl,
    integral_prod_symm _ h, integral_congr_ae he]

private theorem product_mem (v : ScalarL2 U) {a : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict I)) :
    MemLp (fun z : E n × ℝ => v z.1 * a z.2) 2
      ((volume.restrict U).prod (volume.restrict I)) := by
  refine (memLp_two_iff_integrable_sq
    (((Lp.stronglyMeasurable v).comp_measurable measurable_fst).aestronglyMeasurable.mul
      (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))).mpr ?_
  change Integrable (fun z : E n × ℝ => (v z.1 * a z.2) ^ 2) _
  simp only [mul_pow]
  exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable v)).mp
    (Lp.memLp v)).mul_prod ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha)

/-- Tensor product of a spatial L² class and a square-integrable scalar time function. -/
public def tensor (v : ScalarL2 U) {a : ℝ → ℝ} (ha : MemLp a 2 (volume.restrict I)) :
    SpaceTimeL2 U T :=
  (product_mem v ha).toLp _

/-- The spatial slice of a tensor test is almost everywhere the scalar multiple of the
spatial factor by the time factor. -/
public theorem slice_tensor (v : ScalarL2 U) {a : ℝ → ℝ} (ha : MemLp a 2 (volume.restrict I)) :
    ∀ᵐ t ∂volume.restrict I, slice (tensor v ha) t = a t • v := by
  filter_upwards [slice_eq (u := tensor v ha) (product_mem v ha).coeFn_toLp] with t ht
  apply Lp.ext
  refine ht.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul (a t) v).symm)
  exact .of_forall fun x => mul_comm _ _

/-- For a spatial L² test and an L² time factor, the spatial pairings weighted by
the time factor are integrable with integral the pairing against their tensor product. -/
public theorem inner_tensor (u : SpaceTimeL2 U T) (v : ScalarL2 U) {a : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict I)) :
    Integrable (fun t => a t * ⟪slice u t, v⟫) (volume.restrict I) ∧
      ⟪u, tensor v ha⟫ = ∫ t in I, a t * ⟪slice u t, v⟫ := by
  have he : (fun t => ⟪slice u t, slice (tensor v ha) t⟫) =ᵐ[volume.restrict I]
      fun t => a t * ⟪slice u t, v⟫ := by
    filter_upwards [slice_tensor v ha] with t ht
    simp only [ht, real_inner_smul_right]
  obtain ⟨hi, h⟩ := inner_slices u (tensor v ha)
  exact ⟨hi.congr he, h.trans (integral_congr_ae he)⟩

/-- Pairing spatial slices with a fixed L² function gives an integrable time
function by `inner_tensor` with constant time factor one. -/
public theorem pairing_integrable (u : SpaceTimeL2 U T) (v : ScalarL2 U) :
    Integrable (fun t => ⟪slice u t, v⟫) (volume.restrict I) := by
  have h : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict I) := memLp_const 1
  simpa using (inner_tensor u v h).1

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
