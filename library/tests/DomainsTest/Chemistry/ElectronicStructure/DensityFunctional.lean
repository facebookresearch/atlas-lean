/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ElectronicStructure.DensityFunctional

/-!
# Checks for universal density functionals, fractional occupations and ensembles
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

private theorem isDualPotential_zero : IsDualPotential 0 :=
  ⟨0, 0, MemLp.zero, MemLp.zero, by simp⟩

example : IsDualPotential 0 := isDualPotential_zero

-- The zero potential has norm zero.
example : dualPotentialNorm 0 = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨0, 0, MemLp.zero, MemLp.zero, by simp, by simp⟩
    rintro a ⟨v₁, v₂, -, -, -, rfl⟩
    positivity
  · refine le_csInf ⟨0, 0, 0, MemLp.zero, MemLp.zero, by simp, by simp⟩ ?_
    rintro a ⟨v₁, v₂, -, -, -, rfl⟩
    positivity

example : IsDensitySpaceElement 0 := ⟨MemLp.zero, MemLp.zero⟩

example (q n : ℕ) (v : PhysicalSpace → ℝ) :
    dftEnergy q n v = manyBodyGroundStateEnergy q (n + 1) v 0 := rfl

-- Each potential gives a lower bound for Lieb's functional.
example (q n : ℕ) (ρ : PhysicalSpace → ℝ) :
    ((dftEnergy q n 0 - ∫ x, (0 : PhysicalSpace → ℝ) x * ρ x : ℝ) : EReal) ≤
      liebFunctional q n ρ := by
  unfold liebFunctional
  exact le_iSup (fun v : {v : PhysicalSpace → ℝ // IsDualPotential v} =>
    ((dftEnergy q n v.val - ∫ x, v.val x * ρ x : ℝ) : EReal)) ⟨0, isDualPotential_zero⟩

-- The zero density has no electrons.
example (n : ℕ) : ¬ IsNRepresentableDensity n 0 := by
  rintro ⟨-, -, h⟩
  simp only [Pi.zero_apply, integral_zero] at h
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) h.symm

-- Representability does not change when the density changes on a null set.
example (n : ℕ) {ρ ρ' : PhysicalSpace → ℝ} (h : ρ =ᵐ[volume] ρ')
    (hρ : IsNRepresentableDensity n ρ) : IsNRepresentableDensity n ρ' := by
  obtain ⟨h0, ⟨g, hu, hg, hw⟩, hi⟩ := hρ
  have hsqrt : (fun x => (Real.sqrt (ρ x) : ℂ)) =ᵐ[volume] fun x => (Real.sqrt (ρ' x) : ℂ) :=
    h.mono fun x hx => by simp only [hx]
  refine ⟨?_, ⟨g, hu.ae_eq hsqrt, hg, fun φ hφ hc i => ?_⟩, ?_⟩
  · filter_upwards [h0, h] with x hx hx'
    rwa [← hx']
  · rw [← hw φ hφ hc i]
    exact integral_congr_ae (hsqrt.mono fun x hx => by simp only [← hx])
  · rw [← hi]
    exact integral_congr_ae (h.mono fun x hx => hx.symm)

example (q n : ℕ) (y : PhysicalSpace) :
    stateDensity (0 : (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ) y = 0 := by
  simp [stateDensity]

-- Zero weights do not give a mixed state.
example (q n : ℕ) (Ψ : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (G : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → PhysicalSpace) → ℂ) :
    ¬ IsMixedState q n 0 Ψ G := by
  rintro ⟨-, h, -⟩
  have := hasSum_zero.unique h
  norm_num at this

-- The Levy–Lieb functional is at most the energy of each state with the given density.
example (q n : ℕ) (ρ : PhysicalSpace → ℝ)
    (Ψ : (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (G : (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (h : IsAdmissibleState q (n + 1) Ψ G ∧ stateDensity Ψ =ᵐ[volume] ρ) :
    levyLiebFunctional q n ρ ≤ ((manyBodyEnergy 0 0 Ψ G : ℝ) : EReal) :=
  iInf_le_of_le Ψ (iInf_le_of_le G (iInf_le _ h))

-- Fractional occupations: zero occupations give the zero matrix.
example (M d : ℕ) (φ : Fin M → Fin d → ℂ) :
    occupationDensityMatrix (0 : Fin M → ℝ) φ = 0 := by
  simp [occupationDensityMatrix]

example (M d : ℕ) (h : Matrix (Fin d) (Fin d) ℂ) (G : (Fin d → Fin d → ℂ) → ℝ)
    (φ : Fin M → Fin d → ℂ) :
    janakEnergy h G (0 : Fin M → ℝ) φ = G (Matrix.of.symm 0) := by
  simp [janakEnergy, occupationDensityMatrix]

-- The lower convex envelope is at most each value, when the values are bounded below.
example (E : ℕ → ℝ) (m : ℕ)
    (hb : BddBelow {S : ℝ | ∃ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * p n) (m : ℝ) ∧ Summable (fun n : ℕ => p n * E n) ∧
      S = ∑' n : ℕ, p n * E n}) :
    lowerConvexEnvelope E m ≤ E m := by
  have h1 : HasSum (fun n : ℕ => if n = m then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_single (f := fun n : ℕ => if n = m then (1 : ℝ) else 0) m
      (fun b hb => by simp [hb])
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * if n = m then (1 : ℝ) else 0) (m : ℝ) := by
    simpa using hasSum_single (f := fun n : ℕ => (n : ℝ) * if n = m then (1 : ℝ) else 0) m
      (fun b hb => by simp [hb])
  have h3 : HasSum (fun n : ℕ => (if n = m then (1 : ℝ) else 0) * E n) (E m) := by
    simpa using hasSum_single (f := fun n : ℕ => (if n = m then (1 : ℝ) else 0) * E n) m
      (fun b hb => by simp [hb])
  refine csInf_le hb ⟨fun n => if n = m then (1 : ℝ) else 0, fun n => ?_, h1, h2, h3.summable,
    h3.tsum_eq.symm⟩
  by_cases hn : n = m <;> simp [hn]

-- Zero weights do not give an ensemble.
example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (M : ℝ)
    (Ψ : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n → PhysicalSpace) → ℂ)
    (G : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n × Fin 3) → (Fin n → PhysicalSpace) → ℂ) :
    ¬ IsFockEnsemble q Z R M (fun _ _ => 0) Ψ G := by
  rintro ⟨-, h, -⟩
  have := hasSum_zero.unique h
  norm_num at this

-- When the energies are bounded below, the ensemble energy is at most each of them.
example (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (M : ℝ) (w : ℕ → ℕ → ℝ)
    (Ψ : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n → PhysicalSpace) → ℂ)
    (G : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n × Fin 3) → (Fin n → PhysicalSpace) → ℂ)
    (h : IsFockEnsemble q Z R M w Ψ G)
    (hb : BddBelow {E : ℝ | ∃ w Ψ G, IsFockEnsemble q Z R M w Ψ G ∧
      E = ∑' p : ℕ × ℕ, w p.1 p.2 *
        manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
          (Ψ p.1 p.2) (G p.1 p.2)}) :
    ensembleEnergy q Z R M ≤ ∑' p : ℕ × ℕ, w p.1 p.2 *
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
        (Ψ p.1 p.2) (G p.1 p.2) :=
  csInf_le hb ⟨w, Ψ, G, h, rfl⟩

end Domains.Chemistry.ElectronicStructure
