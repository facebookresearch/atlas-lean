/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.MolecularDynamics.ClampedNuclei
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Checks for electrons in the field of clamped nuclei

Distances and norms on exact points, the second derivatives of a quadratic function, Coulomb
potentials of one or two particles, the parts of a Schrödinger operator, antisymmetry of one
electron, and the spectra of the zero operator on the complex numbers.
-/

namespace DomainsTest.Chemistry.MolecularDynamics.ClampedNuclei

open MeasureTheory Domains.Chemistry.MolecularDynamics

private theorem distR3_unit : distR3 ![1, 0, 0] 0 = 1 := by
  simp [distR3, Fin.sum_univ_three]

-- The point (3, 4, 0) is at distance 5 from the origin.
private theorem distR3_three_four : distR3 ![3, 4, 0] 0 = 5 := by
  have h : (∑ a, ((![3, 4, 0] : Fin 3 → ℝ) a - (0 : Fin 3 → ℝ) a) ^ 2) = 5 ^ 2 := by
    simp [Fin.sum_univ_three]; norm_num
  rw [distR3, h, Real.sqrt_sq (by norm_num)]

private theorem configNorm_one : configNorm (N := 1) (fun _ => ![3, 4, 0]) = 5 := by
  have h : (∑ i : Fin 1, ∑ a, ((fun _ => ![3, 4, 0]) : ElectronConfig 1) i a ^ 2) = 5 ^ 2 := by
    simp [Fin.sum_univ_three]; norm_num
  rw [configNorm, h, Real.sqrt_sq (by norm_num)]

example : SFinite (spinMeasure 1) := by
  unfold spinMeasure; infer_instance

example : electronCoord (N := 2) 1 2 1 2 = 1 := by simp [electronCoord]

example : electronCoord (N := 2) 1 2 0 2 = 0 := by simp [electronCoord]

example : electronCoord (N := 2) 1 2 1 0 = 0 := by simp [electronCoord]

private theorem lineDeriv_sq_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E →ₗ[ℝ] ℝ)
    (y v : E) : lineDeriv ℝ (fun x => ℓ x ^ 2) y v = 2 * ℓ y * ℓ v := by
  have h1 : HasDerivAt (fun t : ℝ => ℓ y + t * ℓ v) (ℓ v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ℓ v)).const_add (ℓ y)
  have h2 : HasDerivAt (fun t : ℝ => ℓ (y + t • v) ^ 2) (2 * ℓ y * ℓ v) 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    convert h1.pow 2 using 1
    simp
  exact HasLineDerivAt.lineDeriv h2

private theorem lineDeriv_mul_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) (a : ℝ) (y v : E) : lineDeriv ℝ (fun x => a * ℓ x) y v = a * ℓ v := by
  have h1 : HasDerivAt (fun t : ℝ => a * (ℓ y + t * ℓ v)) (a * ℓ v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ℓ v)).const_add (ℓ y)).const_mul a
  have h2 : HasDerivAt (fun t : ℝ => a * ℓ (y + t • v)) (a * ℓ v) 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact h1
  exact HasLineDerivAt.lineDeriv h2

private theorem secondLineDeriv_sq {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E →ₗ[ℝ] ℝ)
    (x v : E) :
    lineDeriv ℝ (fun y => lineDeriv ℝ (fun x => ℓ x ^ 2) y v) x v = 2 * ℓ v * ℓ v := by
  have h : (fun y => lineDeriv ℝ (fun x => ℓ x ^ 2) y v) = fun y => (2 * ℓ v) * ℓ y := by
    funext y
    rw [lineDeriv_sq_linear]
    ring
  rw [h, lineDeriv_mul_linear]

/-- The coordinate $x_0$ of $\mathbb R^1$. -/
private def coord1 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

-- The Laplacian of the square of the coordinate on the line is 2.
example (x : Fin 1 → ℝ) :
    directionalLaplacian (fun c : Fin 1 => (Pi.single c 1 : Fin 1 → ℝ))
      (fun y => coord1 y ^ 2) x = 2 := by
  rw [directionalLaplacian, Fin.sum_univ_one, secondLineDeriv_sq]
  simp [coord1]

/-- The first coordinate $x_{0,0}$ of the first electron. -/
private def firstElectronCoordinate : ElectronConfig 1 →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 3 → ℝ) 0)

-- The kinetic expression of the square of one coordinate is $-\frac12 \cdot 2 = -1$.
example (x : ElectronConfig 1) : kineticTerm (fun y => firstElectronCoordinate y ^ 2) x = -1 := by
  rw [kineticTerm, directionalLaplacian]
  simp only [secondLineDeriv_sq]
  simp [firstElectronCoordinate, electronCoord, Fintype.sum_prod_type, Fin.sum_univ_three,
    LinearMap.comp_apply, LinearMap.proj_apply]

-- One electron at distance 1 from a nucleus of charge 2 at the origin.
example : electronNucleusAttraction (N := 1) (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 0)
    (fun _ => ![1, 0, 0]) = -2 := by
  simp [electronNucleusAttraction, distR3_unit]

-- Two electrons at distance 1 repel with energy 1.
example : electronElectronRepulsion (N := 2) ![![1, 0, 0], 0] = 1 := by
  simp [electronElectronRepulsion, Fin.sum_univ_two, distR3_unit]

-- Nuclei of charges 2 and 3 at distance 1 repel with energy 6.
example : nucleusNucleusRepulsion ![(2 : ℝ), 3] ![![1, 0, 0], 0] = 6 := by
  simp [nucleusNucleusRepulsion, Fin.sum_univ_two, distR3_unit]
  norm_num

-- A hydrogen atom with its electron at distance 1 from the proton: potential -1.
example : electronicPotential (N := 1) (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0)
    (fun _ => ![1, 0, 0]) = -1 := by
  simp [electronicPotential, electronNucleusAttraction, electronElectronRepulsion, distR3_unit]

private theorem hasCompactSupport_zero' {X : Type*} [TopologicalSpace X] :
    HasCompactSupport (0 : X → ℂ) := by
  unfold HasCompactSupport
  rw [tsupport_zero]
  exact isCompact_empty

-- A Schrödinger operator is self-adjoint, and the zero test function lies in its domain.
example {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (volume : Measure (ElectronConfig N)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig N)))
    (hH : IsSchrodingerOperator V H) :
    IsSelfAdjoint H ∧ ∃ hf : MemLp (0 : ElectronConfig N → ℂ) 2 volume, hf.toLp _ ∈ H.domain := by
  refine ⟨hH.1, ?_⟩
  obtain ⟨hf, hd, -⟩ := hH.2.1 0 ⟨fun k => contDiff_zero_fun, hasCompactSupport_zero'⟩
  exact ⟨hf, hd⟩

example {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : IsSpinSchrodingerOperator V H) : IsSelfAdjoint H :=
  hH.1

example {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (μ : Measure X) (𝒞 : Set (X → F)) (op : (X → F) → X → F)
    (H : Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ) (hH : IsSelfAdjointRealization μ 𝒞 op H) :
    H = (H.domRestrict
      (Submodule.span ℂ {ψ | ∃ f ∈ 𝒞, ∃ hf : MemLp f 2 μ, ψ = hf.toLp f})).closure :=
  hH.2.2

private theorem perm_fin_one (π : Equiv.Perm (Fin 1)) : π = 1 :=
  Equiv.ext fun _ => Subsingleton.elim _ _

-- The wavefunction of a single electron is always antisymmetric.
example (ψ : Lp ℂ 2 (spinMeasure 1)) : IsAntisymmetricSpinWave ψ := by
  intro π
  rw [perm_fin_one π]
  exact Filter.Eventually.of_forall fun z => by simp

example (ψ : Lp ℂ 2 (volume : Measure (ElectronConfig 1))) : IsAntisymmetricWave ψ := by
  intro π
  rw [perm_fin_one π]
  exact Filter.Eventually.of_forall fun z => by simp

/-- The zero operator on the complex numbers, defined everywhere. -/
private noncomputable def zeroOnC : ℂ →ₗ.[ℂ] ℂ := (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

private theorem zeroOnC_apply (ψ : zeroOnC.domain) : zeroOnC ψ = 0 :=
  LinearMap.toPMap_apply _ _ _

-- The spectrum of the zero operator is {0}.
private theorem relSpectrum_zeroOnC : relSpectrum zeroOnC ⊤ = {0} := by
  ext E
  simp only [relSpectrum, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hE
    have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
    apply h
    intro φ _
    refine ⟨⟨-(E : ℂ)⁻¹ * φ, Submodule.mem_top⟩, ⟨Submodule.mem_top, ?_⟩, ?_⟩
    · rw [zeroOnC_apply]
      simp only [zero_sub, smul_eq_mul]
      field_simp
    · rintro ψ ⟨-, hψ⟩
      rw [zeroOnC_apply, zero_sub, smul_eq_mul] at hψ
      apply Subtype.ext
      show (ψ : ℂ) = -(E : ℂ)⁻¹ * φ
      rw [← hψ]
      field_simp
  · rintro rfl h
    obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := h 1 Submodule.mem_top
    rw [zeroOnC_apply] at hψ
    simp at hψ

-- Every vector is an eigenvector of the zero operator for the eigenvalue 0.
private theorem relEigenspace_zeroOnC : relEigenspace zeroOnC ⊤ 0 = ⊤ := by
  ext ψ
  simp only [relEigenspace, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap,
    Submodule.mem_top, and_true, iff_true]
  show zeroOnC ψ - ((0 : ℝ) : ℂ) • (ψ : ℂ) = 0
  rw [zeroOnC_apply]
  simp

private theorem zero_mem_relDiscreteSpectrum : (0 : ℝ) ∈ relDiscreteSpectrum zeroOnC ⊤ := by
  refine ⟨by rw [relSpectrum_zeroOnC]; rfl, ⟨1, one_pos, fun E' hE' _ => ?_⟩, ?_, ?_⟩
  · rw [relSpectrum_zeroOnC] at hE'
    exact hE'
  · rw [relEigenspace_zeroOnC]
    intro h
    have h1 : (⟨1, Submodule.mem_top⟩ : zeroOnC.domain) ∈ (⊤ : Submodule ℂ zeroOnC.domain) :=
      Submodule.mem_top
    rw [h, Submodule.mem_bot] at h1
    simpa using congrArg Subtype.val h1
  · rw [relEigenspace_zeroOnC]
    infer_instance

-- The zero operator on the complex numbers has no essential spectrum.
example : relEssentialSpectrum zeroOnC ⊤ = ∅ := by
  ext E
  simp only [relEssentialSpectrum, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and,
    not_not]
  intro hE
  rw [relSpectrum_zeroOnC, Set.mem_singleton_iff] at hE
  rw [hE]
  exact zero_mem_relDiscreteSpectrum

end DomainsTest.Chemistry.MolecularDynamics.ClampedNuclei
