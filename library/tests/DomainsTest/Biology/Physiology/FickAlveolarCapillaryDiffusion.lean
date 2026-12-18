/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.FickAlveolarCapillaryDiffusion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the flux form of the Fick capillary model and its Henry's-law reduction

With blood flow `Q = 5`, diffusing capacity `DL = 3`, alveolar pressure `PA = 100`,
entry tension `Pv = 40` and solubility `β = 2`, the exponential pressure profile `P0`
and its content scaling `C0 = 2 * P0` exercise both equivalences of
`fick_alveolar_capillary_diffusion_model` over the whole pressure domain: the flux form
yields the closed entry flux `5 * c' = 180` with an actual derivative at entry, and the
Henry reduction yields the closed entry pressure `P0 0 = 40`; both directions of each
equivalence are used.

Source: J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. B. West, Respiratory Physiology: The Essentials, 9th ed., Lippincott Williams
& Wilkins (2012), Chapter 3.
-/

namespace DomainsTest.Biology.Physiology.FickAlveolarCapillaryDiffusion

open WantedExt.Biology.FickAlveolarCapillaryDiffusionWanted

/-- Test pressure profile: exponential equilibration from `40` toward `100`. -/
private noncomputable def P0 : ℝ → ℝ := fun x => 100 - 60 * Real.exp (-(3/10) * x)

/-- Test content profile: Henry's-law scaling of `P0` with solubility `2`. -/
private noncomputable def C0 : ℝ → ℝ := fun x => 2 * P0 x

/-- Positivity of the test blood flow. -/
private theorem hQ : (0:ℝ) < 5 := by norm_num

/-- Positivity of the test diffusing capacity. -/
private theorem hDL : (0:ℝ) < 3 := by norm_num

/-- Positivity of the test alveolar pressure. -/
private theorem hPA : (0:ℝ) < 100 := by norm_num

/-- Nonnegativity of the test entry content. -/
private theorem hCv : (0:ℝ) ≤ 80 := by norm_num

/-- The test entry tension is below alveolar pressure. -/
private theorem hPv : (40:ℝ) < 100 := by norm_num

/-- Entry tension lies in the test pressure domain. -/
private theorem hPv_mem : (40:ℝ) ∈ Set.univ := trivial

/-- Alveolar pressure lies in the test pressure domain. -/
private theorem hPA_mem : (100:ℝ) ∈ Set.univ := trivial

/-- Entry content matches the test dissociation law. -/
private theorem hCv_eq : (80:ℝ) = (fun p => (2:ℝ) * p) 40 := by norm_num

/-- The test dissociation law is strictly increasing. -/
private theorem hΦ_mono : StrictMonoOn (fun p => (2:ℝ) * p) Set.univ := by
  intro a _ b _ hab
  change (2:ℝ) * a < 2 * b
  exact mul_lt_mul_of_pos_left hab (by norm_num)

/-- The test dissociation law is C¹. -/
private theorem hΦ_smooth : ContDiffOn ℝ 1 (fun p => (2:ℝ) * p) Set.univ := by
  fun_prop

/-- The test inverse law inverts the dissociation law. -/
private theorem hInv : Set.LeftInvOn (fun c => c / (2:ℝ)) (fun p => (2:ℝ) * p)
    Set.univ := by
  intro p _
  change (2:ℝ) * p / 2 = p
  ring

/-- The main theorem at the test parameters. -/
private theorem hmain :
    (∀ C : ℝ → ℝ,
      IsFickCapillarySolution 5 3 100 80 Set.univ (fun p => (2:ℝ) * p)
          (fun c => c / 2) C ↔
        Set.MapsTo C (Set.Icc 0 1) ((fun p => (2:ℝ) * p) '' Set.univ) ∧ C 0 = 80 ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ c' : ℝ,
            HasDerivWithinAt C c' (Set.Icc 0 1) x ∧
              5 * c' = 3 * (100 - (fun c => c / (2:ℝ)) (C x))) ∧
    (∀ β : ℝ, 0 < β → (∀ p ∈ Set.univ, (fun p => (2:ℝ) * p) p = β * p) →
      ∀ P : ℝ → ℝ, Set.MapsTo P (Set.Icc 0 1) Set.univ →
        (IsFickCapillarySolution 5 3 100 80 Set.univ (fun p => (2:ℝ) * p)
            (fun c => c / 2) (fun x => β * P x) ↔
          P 0 = 40 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ p' : ℝ,
            HasDerivWithinAt P p' (Set.Icc 0 1) x ∧
              β * 5 * p' = 3 * (100 - P x))) :=
  fick_alveolar_capillary_diffusion_model 5 3 100 80 40 Set.univ
    (fun p => (2:ℝ) * p) (fun c => c / 2) hQ hDL hPA hCv hPv hPv_mem hPA_mem
    hCv_eq hΦ_mono hΦ_smooth hInv

/-- Value of the test content profile at venous entry. -/
private theorem hC0_0 : C0 0 = 80 := by
  change 2 * (100 - 60 * Real.exp (-(3/10) * (0:ℝ))) = 80
  rw [mul_zero, Real.exp_zero]
  norm_num

/-- Closed form of the test content profile. -/
private theorem hC0_eq (x : ℝ) :
    C0 x = 200 - 120 * Real.exp (-(3/10) * x) := by
  change 2 * (100 - 60 * Real.exp (-(3/10) * x))
    = 200 - 120 * Real.exp (-(3/10) * x)
  ring

/-- Derivative of the test pressure profile. -/
private theorem hP0_deriv (x : ℝ) :
    HasDerivAt P0 (0 - 60 * (Real.exp (-(3/10) * x) * (-(3/10)))) x := by
  have hlin : HasDerivAt (fun x : ℝ => (-(3/10):ℝ) * x) (-(3/10)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(3/10))
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(3/10) * x))
      (Real.exp (-(3/10) * x) * (-(3/10))) x := hlin.exp
  have hsub := (hasDerivAt_const x (100:ℝ)).fun_sub (hexp.const_mul 60)
  exact hsub

/-- The test content profile solves the model. -/
private theorem hC0sol : IsFickCapillarySolution 5 3 100 80 Set.univ
    (fun p => (2:ℝ) * p) (fun c => c / 2) C0 := by
  refine ⟨?_, ?_, fun x _ => ?_⟩
  · intro y _
    refine ⟨C0 y / 2, trivial, ?_⟩
    change (2:ℝ) * (C0 y / 2) = C0 y
    ring
  · exact hC0_0
  · have hC : HasDerivWithinAt C0
        (2 * (0 - 60 * (Real.exp (-(3/10) * x) * (-(3/10))))) (Set.Icc 0 1) x :=
      (hP0_deriv x).hasDerivWithinAt.const_mul (2:ℝ)
    have heq : (2:ℝ) * (0 - 60 * (Real.exp (-(3/10) * x) * (-(3/10))))
        = 3 * (100 - (fun c => c / (2:ℝ)) (C0 x)) / 5 := by
      rw [hC0_eq x]
      change 2 * (0 - 60 * (Real.exp (-(3/10) * x) * (-(3/10))))
        = 3 * (100 - (200 - 120 * Real.exp (-(3/10) * x)) / 2) / 5
      ring
    rw [← heq]
    exact hC

/-- Entry flux of the test profile in closed form. -/
private theorem hentry : ∃ c' : ℝ, HasDerivWithinAt C0 c' (Set.Icc 0 1) 0 ∧
    (5:ℝ) * c' = 180 := by
  have hflux := (hmain.1 C0).mp hC0sol
  obtain ⟨c', hc'deriv, hc'eq⟩ :=
    hflux.2.2 0 (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  refine ⟨c', hc'deriv, ?_⟩
  rw [hC0_0] at hc'eq
  norm_num at hc'eq
  exact hc'eq

/-- The flux form recovers the test solution. -/
private theorem hC0sol_back : IsFickCapillarySolution 5 3 100 80 Set.univ
    (fun p => (2:ℝ) * p) (fun c => c / 2) C0 :=
  (hmain.1 C0).mpr ((hmain.1 C0).mp hC0sol)

/-- The test pressure profile stays in the pressure domain. -/
private theorem hP0maps : Set.MapsTo P0 (Set.Icc 0 1) Set.univ :=
  fun _ _ => trivial

/-- Henry's law holds for the test dissociation law. -/
private theorem hΦlin : ∀ p ∈ Set.univ, (fun p => (2:ℝ) * p) p = 2 * p :=
  fun _ _ => rfl

/-- The test content profile as a Henry's-law scaling. -/
private theorem hC0sol' : IsFickCapillarySolution 5 3 100 80 Set.univ
    (fun p => (2:ℝ) * p) (fun c => c / 2) (fun x => 2 * P0 x) :=
  hC0sol

/-- The Henry reduction at the test parameters. -/
private theorem hhenry :
    (IsFickCapillarySolution 5 3 100 80 Set.univ (fun p => (2:ℝ) * p)
        (fun c => c / 2) (fun x => 2 * P0 x) ↔
      P0 0 = 40 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ p' : ℝ,
        HasDerivWithinAt P0 p' (Set.Icc 0 1) x ∧
          2 * 5 * p' = 3 * (100 - P0 x)) :=
  hmain.2 2 (by norm_num) hΦlin P0 hP0maps

/-- Entry pressure of the test profile in closed form. -/
private theorem hP0_0 : P0 0 = 40 :=
  (hhenry.mp hC0sol').1

/-- The pressure equation recovers the test solution. -/
private theorem hC0sol_back' : IsFickCapillarySolution 5 3 100 80 Set.univ
    (fun p => (2:ℝ) * p) (fun c => c / 2) (fun x => 2 * P0 x) :=
  hhenry.mpr ⟨hP0_0, (hhenry.mp hC0sol').2⟩

end DomainsTest.Biology.Physiology.FickAlveolarCapillaryDiffusion
