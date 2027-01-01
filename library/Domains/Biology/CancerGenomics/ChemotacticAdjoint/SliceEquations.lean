/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Equations
public import MathlibExt.Analysis.PDE.NeumannTestProduct
public import MathlibExt.Analysis.PDE.NeumannSliceIntegral
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Integrated equations on spatial slices

First use scalar time tests for a fixed spatial test. Separability gives the
resulting identity for all smooth spatial tests at almost every time. For
the heat equation, approximate a weak gradient pair on the smooth bounded
domain to obtain the integrated identity with that pair as test.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {u F : SpaceTimeL2 Ω T}
  {g : Fin 3 → SpaceTimeL2 Ω T}

local notation "I" => Ioo (0 : ℝ) T
local notation "μ" => Measure.restrict volume I

/-- Spatial vector of the slices of the three gradient components. -/
@[expose] public def gradSlice (g : Fin 3 → SpaceTimeL2 Ω T) (t : ℝ) : Grad Ω :=
  WithLp.toLp 2 fun j => slice (g j) t

/-- Spatial vector of the later time integrals of the three gradient components. -/
@[expose] public def gradLater (g : Fin 3 → SpaceTimeL2 Ω T) (t : ℝ) : Grad Ω :=
  WithLp.toLp 2 fun j => later μ (slice (g j)) t

private theorem all_tests {W : Set (E 3)}
    (P : ℝ → ScalarL2 Ω → Grad Ω → Prop)
    (hc : ∀ t, IsClosed {z : ScalarL2 Ω × Grad Ω | P t z.1 z.2})
    (h : ∀ φ (hφ : IsTestFunctionOn W φ), ∀ᵐ t ∂μ, P t (test Ω hφ) (testGrad Ω hφ)) :
    ∀ᵐ t ∂μ, ∀ φ (hφ : IsTestFunctionOn W φ), P t (test Ω hφ) (testGrad Ω hφ) := by
  let S := {z : ScalarL2 Ω × Grad Ω | ∃ φ, ∃ hφ : IsTestFunctionOn W φ,
    z = (test Ω hφ, testGrad Ω hφ)}
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (ScalarL2 Ω) := inferInstance
  let : SecondCountableTopology (Grad Ω) := inferInstance
  let : SecondCountableTopology (ScalarL2 Ω × Grad Ω) := inferInstance
  obtain ⟨s, hS, hs, hd⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hh (z) (hz : z ∈ s) : ∀ᵐ t ∂μ, P t z.1 z.2 := by
    obtain ⟨φ, hφ, rfl⟩ := hs hz
    exact h φ hφ
  filter_upwards [(ae_ball_iff hS).mpr hh] with t ht
  intro φ hφ
  exact closure_minimal (show s ⊆ {z | P t z.1 z.2} from ht) (hc t)
    (hd (show (test Ω hφ, testGrad Ω hφ) ∈ S from ⟨φ, hφ, rfl⟩))

/-- The cylinder gradient identity gives a spatial weak gradient pair for
almost every time, simultaneously for all spatial tests. -/
public theorem WeakGrad.slices (h : WeakGrad u g) :
    ∀ᵐ t ∂μ, HasGradient (slice u t) (gradSlice g t) := by
  apply ae_all_iff.mpr
  intro j
  apply all_tests (W := Ω) (fun t v d => ⟪slice u t, d j⟫ = -⟪slice (g j) t, v⟫)
    (fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  intro φ hφ
  have hf := (pairing_integrable u (testGrad Ω hφ j)).add (pairing_integrable (g j) (test Ω hφ))
  suffices he : (fun t => ⟪slice u t, testGrad Ω hφ j⟫) +
      (fun t => ⟪slice (g j) t, test Ω hφ⟫) =ᵐ[μ] 0 from
    he.mono fun _ ht => eq_neg_of_add_eq_zero_left ht
  apply time_test_zero hf
  intro a ha
  have hp := h _ (product_test hφ ha) j
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (product_partial u hφ ha j).1 (product_pair (g j) hφ ha).1,
    ← (product_partial u hφ ha j).2, ← (product_pair (g j) hφ ha).2]
  exact add_eq_zero_iff_eq_neg.mpr hp

/-- Homogeneous terminal heat equation with right hand side already scaled. -/
@[expose] public def ZeroTerminal (u : SpaceTimeL2 Ω T) (a : ℝ)
    (g : Fin 3 → SpaceTimeL2 Ω T) (F : SpaceTimeL2 Ω T) : Prop :=
  ∀ ψ (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ),
    ⟪u, jointD Ω T h (0, 1)⟫ + a * gradPair g h = ⟪F, joint Ω T h⟫

private theorem test_identity {a : ℝ} (h : ZeroTerminal u a g F) (hT : 0 < T)
    {φ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ) :
    ∀ᵐ t ∂μ, ⟪slice u t, test Ω hφ⟫ + a * ⟪gradLater g t, testGrad Ω hφ⟫ =
      ⟪later μ (slice F) t, test Ω hφ⟫ := by
  let v := test Ω hφ
  let d := testGrad Ω hφ
  have h₁ := pairing_integrable F v
  have h₂ := integrable_finsetSum Finset.univ fun j _ => pairing_integrable (g j) (d j)
  have he := time_test_primitive hT (pairing_integrable u v) (h₁.sub (h₂.const_mul a))
  have hi : ∀ b, TimeTest (Ioi 0) b → (∫ t in I, deriv b t * ⟪slice u t, v⟫) =
      ∫ t in I, b t * (⟪slice F t, v⟫ - a * ∑ j, ⟪slice (g j) t, d j⟫) := by
    intro b hb
    have hj := h _ (product_test hφ hb)
    have hk : Integrable (fun t => ∑ j, b t * ⟪slice (g j) t, d j⟫) μ :=
      integrable_finsetSum _ (fun j _ => (product_partial (g j) hφ hb j).1)
    simp only [mul_sub, mul_left_comm (b _) a, Finset.mul_sum _ _ (b _)]
    rw [integral_sub (product_pair F hφ hb).1 (hk.const_mul a), integral_const_mul,
      integral_finsetSum _ (fun j _ => (product_partial (g j) hφ hb j).1)]
    simp only [gradPair, (product_pair F hφ hb).2, (product_time u hφ hb).2,
      fun j => (product_partial (g j) hφ hb j).2] at hj
    exact eq_sub_of_add_eq hj
  filter_upwards [he hi] with t ht
  have hl (w : SpaceTimeL2 Ω T) (x : ScalarL2 Ω) :
      (∫ s in Ioi t, ⟪slice w s, x⟫ ∂μ) = ⟪later μ (slice w) t, x⟫ := by
    simp_rw [real_inner_comm x (slice w _)]
    rw [integral_inner (slice_integrable w).integrableOn, real_inner_comm]
    rfl
  simp only [Pi.sub_apply, later, integral_sub h₁.integrableOn (h₂.const_mul a).integrableOn,
    integral_const_mul, integral_finsetSum _
      (fun j _ => (pairing_integrable (g j) (d j)).integrableOn),
    hl] at ht
  rw [PiLp.inner_apply]
  exact add_eq_of_eq_sub ht

/-- For a positive time horizon and smooth bounded domain, the homogeneous terminal
equation integrated from time `t` to the terminal time holds for all spatial weak
gradient tests on one full set of times. -/
public theorem ZeroTerminal.slices {a : ℝ} (h : ZeroTerminal u a g F)
    (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) :
    ∀ᵐ t ∂μ, ∀ v d, HasGradient v d →
      ⟪slice u t, v⟫ + a * ⟪gradLater g t, d⟫ = ⟪later μ (slice F) t, v⟫ := by
  have ht := all_tests (T := T) (W := univ)
    (fun t v d => ⟪slice u t, v⟫ + a * ⟪gradLater g t, d⟫ = ⟪later μ (slice F) t, v⟫)
    (fun _ => isClosed_eq (by fun_prop) (by fun_prop)) (fun _ hφ => test_identity h hT hφ)
  filter_upwards [ht] with t ht
  intro v d hd
  obtain ⟨φ, hφ, hv, hg⟩ := hd.approx hΩ
  exact tendsto_nhds_unique (((tendsto_const_nhds.inner hv).add
    ((tendsto_const_nhds.inner hg).const_mul a)).congr' (.of_forall fun k => ht _ (hφ k)))
    (tendsto_const_nhds.inner hv)

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
