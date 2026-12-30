/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Opposed
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.HorizontalJet
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Regularity of opposed projections

On the upper half-plane there is a holomorphic local section through each vector of a
filtration level. The opposite space has conjugate sections. Their sums, prescribed on
a basis at the center, give a real C³ family of invertible maps near the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- Through a vector at any level over the upper half-plane there is a local
holomorphic section with derivative in the preceding level. -/
theorem level_section (hz : 0 < z.im) (hx : x ∈ level H p z) :
    ∃ f : ℂ → E, f z = x ∧ AnalyticAt ℂ f z ∧ (∀ᶠ t in nhds z, f t ∈ level H p t) ∧
      deriv f z ∈ level H (p - 1) z := by
  obtain ⟨ε, hε, hb, n, s, hs, he⟩ := H.holomorphic z hz p
  let U := Metric.ball z ε
  have hU : U ∈ nhds z := Metric.ball_mem_nhds z hε
  have hx' : x ∈ Submodule.span ℂ (Set.range fun i => s i z) := by
    rw [← (he z (Metric.mem_ball_self hε)).2]
    exact hx
  have ex : ∃ f : ℂ → E, f z = x ∧ DifferentiableOn ℂ f U ∧ ∀ t ∈ U, f t ∈ level H p t := by
    clear hx
    induction hx' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      refine ⟨s i, rfl, hs i, fun t ht => ?_⟩
      rw [level, (he t ht).2]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact ⟨fun _ => 0, rfl, differentiableOn_const _, fun _ _ => Submodule.zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, df, mf⟩ := ha
      obtain ⟨g, hg, dg, mg⟩ := hb
      exact ⟨f + g, by simp [hf, hg], df.add dg, fun t ht =>
        Submodule.add_mem _ (mf t ht) (mg t ht)⟩
    | smul a b _ h =>
      obtain ⟨f, hf, df, mf⟩ := h
      exact ⟨a • f, by simp [hf], df.const_smul _, fun t ht =>
        Submodule.smul_mem _ a (mf t ht)⟩
  obtain ⟨f, hf, df, mf⟩ := ex
  exact ⟨f, hf, df.analyticAt hU, Filter.eventually_of_mem hU mf,
    (mem_level H).mpr (H.transverse z hz p ε hε hb f df fun t ht => (mem_level H).mp (mf t ht))⟩

/-- Rational conjugation in the given Euclidean coordinates, viewed as a real linear map. -/
def realStructure (e : C.complexSpace ≃ₗ[ℂ] E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => e (C.conjugation (e.symm x))
      map_add' := by intros; simp
      map_smul' := by
        intro t x
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul, map_smulₛₗ,
          Complex.conj_ofReal] }

/-- Conjugation in Euclidean coordinates is antilinear. -/
theorem realStructure_smul (a : ℂ) (x : E) :
    realStructure e (a • x) = star a • realStructure e x := by
  change e (C.conjugation (e.symm (a • x))) = star a • e (C.conjugation (e.symm x))
  rw [map_smul, map_smulₛₗ, map_smul, starRingEnd_apply]

/-- Opposite membership is equivalent to level membership after conjugation. -/
theorem mem_opposite : x ∈ opposite H p z ↔ realStructure e x ∈ level H (w + 1 - p) z := by
  rw [mem_level, opposite, Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  change e.symm x ∈ _ ↔ e.symm (e (C.conjugation (e.symm x))) ∈ _
  rw [LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨y, hy, h⟩
    change C.conjugation y = e.symm x at h
    rwa [← h, C.involutive y]
  · exact fun h => ⟨_, h, C.involutive _⟩

/-- Opposite spaces over the upper half-plane have local real C³ sections
through each vector whose holomorphic derivative vanishes and whose antiholomorphic
derivative lies in the next opposite space. -/
theorem opposite_section (hz : 0 < z.im) (hx : x ∈ opposite H p z) :
    ∃ f : ℂ → E, f z = x ∧ ContDiffAt ℝ 3 f z ∧ (∀ᶠ t in nhds z, f t ∈ opposite H p t) ∧
      dz f z = 0 ∧ db f z ∈ opposite H (p + 1) z := by
  obtain ⟨f, hf, df, mf, hd⟩ := level_section H hz ((mem_opposite H).mp hx)
  have inv (v : E) : realStructure e (realStructure e v) = v := by
    change e (C.conjugation (e.symm (e (C.conjugation (e.symm v))))) = v
    rw [LinearEquiv.symm_apply_apply, C.involutive _, LinearEquiv.apply_symm_apply]
  let g := fun t => realStructure e (f t)
  have dg : ContDiffAt ℝ 3 g z := (realStructure e).contDiff.contDiffAt.comp z
    (df.contDiffAt.restrict_scalars ℝ)
  have eq (v : ℂ) : fderiv ℝ g z v = star v • realStructure e (deriv f z) := by
    have hh := df.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hh' := ((realStructure e).hasFDerivAt.comp z hh).fderiv
    unfold g
    change fderiv ℝ (⇑(realStructure e) ∘ f) z v = _
    rw [hh']
    exact realStructure_smul v _
  refine ⟨g, by unfold g; rw [hf, inv], dg, ?_, ?_, ?_⟩
  · filter_upwards [mf] with t ht
    rwa [mem_opposite, show g t = realStructure e (f t) by rfl, inv]
  · simp [wirtinger, eq, smul_smul]
  · rw [mem_opposite]
    have he : db g z = realStructure e (deriv f z) := by
      simp [wirtinger, eq, smul_smul, ← two_smul ℂ]
    rw [he, inv, show w + 1 - (p + 1) = w + 1 - p - 1 by omega]
    exact hd

/-- A family of endomorphisms is real C³ at a point if each vector there extends
to a real C³ local section whose image is also real C³ at the point. The space
is finite dimensional and the endomorphisms are complex-linear. -/
theorem smooth_from_sections {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {A : ℂ → F →L[ℂ] F}
    (h : ∀ v : F, ∃ s : ℂ → F, s z = v ∧ ContDiffAt ℝ 3 s z ∧
      ContDiffAt ℝ 3 (fun t => A t (s t)) z) : ContDiffAt ℝ 3 A z := by
  let b := Module.finBasis ℂ F
  choose s hs ds das using fun i => h (b i)
  let l i := ContinuousLinearMap.smulRightL ℂ F F (b.coord i).toContinuousLinearMap
  let M (t : ℂ) := ∑ i, l i (s i t)
  let N (t : ℂ) := ∑ i, l i (A t (s i t))
  have dM : ContDiffAt ℝ 3 M z := ContDiffAt.sum (f := fun i t => l i (s i t))
    fun i _ => ((l i).restrictScalars ℝ).contDiff.contDiffAt.comp z (ds i)
  have dN : ContDiffAt ℝ 3 N z := ContDiffAt.sum (f := fun i t => l i (A t (s i t)))
    fun i _ => ((l i).restrictScalars ℝ).contDiff.contDiffAt.comp z (das i)
  have mz : M z = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [show M z = ∑ i, l i (s i z) from rfl, sum_apply]
    simp only [hs]
    exact b.sum_repr x
  have mn (t : ℂ) : A t * M t = N t := by
    apply ContinuousLinearMap.ext
    intro x
    change A t (M t x) = N t x
    rw [show M t = ∑ i, l i (s i t) from rfl, sum_apply, map_sum]
    unfold N
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_smul (A t) (b.repr x i) (s i t)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hi : ContDiffAt ℝ 3 Ring.inverse (M z) := by
    rw [mz]
    exact contDiffAt_ringInverse ℝ (1 : (F →L[ℂ] F)ˣ)
  have hu : ∀ᶠ t in nhds z, IsUnit (M t) :=
    dM.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (M z) by rw [mz]; exact isUnit_one))
  refine (dN.mul (hi.comp z dM)).congr_of_eventuallyEq ?_
  filter_upwards [hu] with t ht
  change A t = N t * Ring.inverse (M t)
  rw [← mn, Ring.mul_inverse_cancel_right _ _ ht]

/-- Each opposed projection is real C³ on the upper half-plane. -/
theorem project_smooth (hz : 0 < z.im) (p : ℤ) : ContDiffAt ℝ 3 (project H p) z := by
  apply smooth_from_sections
  intro v
  obtain ⟨f, hf, df, mf, -⟩ := level_section H hz (project_mem H hz p v)
  obtain ⟨g, hg, dg, mg, -⟩ := opposite_section H hz (residual_mem H hz p v)
  have d : ContDiffAt ℝ 3 f z := df.contDiffAt.restrict_scalars ℝ
  refine ⟨fun t => f t + g t, by simp [hf, hg], d.add dg,
    d.congr_of_eventuallyEq ?_⟩
  filter_upwards [mf, mg, Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds hz)] with t ht hu hpos
  rw [map_add, project_fix H hpos ht, project_kill H hpos hu, add_zero]

/-- Each Hodge component projection is real C³ on the upper half-plane. -/
theorem component_smooth (hz : 0 < z.im) (p : ℤ) : ContDiffAt ℝ 3 (component H p) z :=
  (project_smooth H hz p).sub (project_smooth H hz (p + 1))

/-- An endomorphism given by any fixed scalar on each Hodge component is real C³
on the upper half-plane. -/
theorem diagonal_smooth (hz : 0 < z.im) (c : ℤ → ℂ) : ContDiffAt ℝ 3 (diagonal H c) z :=
  ContDiffAt.sum (f := fun p t => c p • component H p t)
    fun p _ => (component_smooth H hz p).const_smul _

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
