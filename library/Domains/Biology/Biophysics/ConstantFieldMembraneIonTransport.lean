/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.MembraneCable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Domains.Biology.Biochemistry.ConstantField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Constant-field membrane transport

A steady profile for the constant-field Nernst–Planck model.
-/

namespace WantedExt.Biology

open MathlibExt.Biology.Biophysics.MembraneCable
open MathlibExt.Biology.Biophysics.HodgkinHuxley (vtrap)
open WantedExt.Biology.ConstantFieldWanted (IsSlabSolution constant_field_boundary_value)

/-- The constant-field membrane ion-transport model for a single ion species of
nonzero integer valence `z`, with positive thickness `a`, constants `R`, `T`, `F`,
diffusion coefficient `D`, partition coefficient `β`, nonnegative aqueous
concentrations `CIn`, `COut`, and inside-minus-outside voltage `V`.
The data record a pair `(c, J)` and its associated outward electric current density `I`.
The profile `c` is continuously differentiable on `[0, a]`, with derivatives taken
within that interval, and satisfies surface partitioning and constant outward
Nernst–Planck flux `J` in the linear potential `φ x = V * (1 - x / a)`.
Permeability is `P = D * β / a > 0`, reduced voltage is `w = z * F * V / (R * T)`,
and current density is `I = z * F * J`.
The physical regime retains positivity of the thermodynamic constants, nonzero valence,
and nonnegative endpoint concentrations. The slab solution used in the construction
only needs positive thickness and diffusivity. Its zero-drift case is included.

Source: O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10)
(2017), 911–920, https://doi.org/10.1085/jgp.201711839, sections "The Goldman
current equation" and "The Goldman equation for zero-current potential", and
Appendix A, Eqs. (A1)–(A10). -/
public noncomputable def constant_field_membrane_ion_transport_model
    (a R T F D β CIn COut V : ℝ) (z : ℤ)
    (ha : 0 < a) (_hR : 0 < R) (_hT : 0 < T) (_hF : 0 < F)
    (_hz : z ≠ 0) (hD : 0 < D) (hβ : 0 < β)
    (_hCIn : 0 ≤ CIn) (_hCOut : 0 ≤ COut) :
    let P := D * β / a
    let w := (z : ℝ) * F * V / (R * T)
    let φ : ℝ → ℝ := fun x => V * (1 - x / a)
    let s := Set.Icc 0 a
    { model : ((ℝ → ℝ) × ℝ) × ℝ //
      let c := model.1.1
      let J := model.1.2
      let I := model.2
      0 < P ∧
      ContDiffOn ℝ 1 c s ∧
      φ 0 = V ∧ φ a = 0 ∧
      (∀ x ∈ s, HasDerivWithinAt φ (-V / a) s x ∧
        -derivWithin φ s x = V / a) ∧
      c 0 = β * CIn ∧ c a = β * COut ∧
      (∀ x ∈ s,
        J = nernstPlanckFlux D R T (z : ℝ) F (c x)
          (derivWithin c s x) (derivWithin φ s x) ∧
        J = -D * (derivWithin c s x - w / a * c x)) ∧
      I = (z : ℝ) * F * J } := by
  let w := (z : ℝ) * F * V / (R * T)
  let s := Set.Icc (0 : ℝ) a
  let φ : ℝ → ℝ := fun x => V * (1 - x / a)
  let J := (D / a) * vtrap w * (β * CIn * Real.exp w - β * COut)
  have hExists := (constant_field_boundary_value.2.2.2.2 a D w (β * CIn) (β * COut) ha hD).2
  let c := Classical.choose hExists
  have hSlab : IsSlabSolution a D w (β * CIn) (β * COut) J c :=
    (Classical.choose_spec hExists).1
  obtain ⟨hc, hFlux, hIn, hOut⟩ := hSlab
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc ha
  have hdφ (x : ℝ) : HasDerivAt φ (-V / a) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const a)).const_mul V
    have h' : V * (0 - (1 : ℝ) / a) = -V / a := by
      simp [div_eq_mul_inv]
    rw [h'] at h
    exact h
  have hφ' (x : ℝ) (hx : x ∈ s) : derivWithin φ s x = -V / a :=
    (hdφ x).hasDerivWithinAt.derivWithin (hs x hx)
  refine ⟨((c, J), (z : ℝ) * F * J), div_pos (mul_pos hD hβ) ha, hc,
    by simp, by simp [ha.ne'], ?_, hIn, hOut, ?_, rfl⟩
  · intro x hx
    exact ⟨(hdφ x).hasDerivWithinAt, by rw [hφ' x hx]; ring⟩
  · intro x hx
    have hReduced : J = -D * (derivWithin c s x - w / a * c x) := by
      have h := hFlux x hx
      change derivWithin c s x - w / a * c x = -J / D at h
      rw [h]
      field_simp [hD.ne']
    refine ⟨?_, hReduced⟩
    rw [hReduced]
    unfold nernstPlanckFlux
    rw [hφ' x hx]
    simp only [w, div_eq_mul_inv]
    ring

end WantedExt.Biology
