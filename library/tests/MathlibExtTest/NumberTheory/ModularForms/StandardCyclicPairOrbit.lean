/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.StandardCyclicPairOrbit
import MathlibExt.NumberTheory.QuadraticForms.ProperIdealRootLattice

/-!
# Distinguishing marked tori at level two

Translation by one preserves the marked torus at $i$. Multiplication by $i$ preserves the
lattice at $i$ but not the one at $i/2$, so even the unmarked tori differ. The tori at $2i$
and $i/2$, on the other hand, become isomorphic only after forgetting the marked subgroup.
-/

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ContDiff

local notation "P[" τ "]" => PeriodPair.ofTau ((τ : ℍ) : ℂ)
  (Eq.mpr (congrArg (fun x : ℝ ↦ x ≠ 0) (UpperHalfPlane.coe_im τ)) (UpperHalfPlane.im_ne_zero τ))
local notation "A[" τ "]" => ℂ ⧸ PeriodPair.lattice (P[τ])
local notation "C₂[" τ "]" => AddSubgroup.zmultiples (Submodule.Quotient.mk (1 / (2 : ℂ)) : A[τ])

-- The isomorphism from i to i + 1 is induced by the identity map on representatives.
private theorem translation_orbit :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 ∧ (1 : ℝ) +ᵥ I = γ • I := by
  rw [← modular_T_smul]
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 2 :=
    CongruenceSubgroup.Gamma0_mem.mpr (by decide)
  obtain ⟨e, hrep, -, he, hinv⟩ := (gamma0_preserves_standard_cyclic_pair (by decide) I hT).2
  have hid (z : ℂ) : e.symm (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := by
    apply e.injective
    rw [e.apply_symm_apply, hrep, ModularGroup.denom_apply]
    change Submodule.Quotient.mk z = Submodule.Quotient.mk (((0 : ℤ) * (I : ℂ) + (1 : ℤ)) * z)
    simp
  apply exists_gamma0_of_standard_cyclic_pair_iso (by decide : 0 < 2)
  refine ⟨e.symm, ?_, hinv, he⟩
  rw [AddMonoidHom.map_zmultiples]
  exact congrArg AddSubgroup.zmultiples (hid _)

private noncomputable def halfI : ℍ := ⟨Complex.I / 2, by norm_num⟩

-- Even the unmarked lattices are inequivalent: only the square lattice is stable under i.
private theorem square_not_half :
    ¬ ∃ e : A[I] ≃+ A[halfI], (C₂[I]).map e.toAddMonoidHom = C₂[halfI] ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := by
  intro hiso
  obtain ⟨γ, -, hγ⟩ := exists_gamma0_of_standard_cyclic_pair_iso (by decide : 0 < 2) hiso
  have hhom := (PeriodPair.isHomothetic_ofTau_iff I halfI).mpr ⟨γ, hγ⟩
  have hsq : Complex.I ∈ (P[I]).endomorphismRing := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice_ofTau.mp hz
    refine PeriodPair.mem_lattice_ofTau.mpr ⟨-n, m, ?_⟩
    simp only [coe_I, Int.cast_neg]
    linear_combination (n : ℂ) * Complex.I_mul_I
  have hbad : Complex.I ∈ (P[halfI]).endomorphismRing := hhom.endomorphismRing_eq ▸ hsq
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice_ofTau.mp (hbad _ (P[halfI]).ω₂_mem_lattice)
  change Complex.I * (Complex.I / 2) = m + n * (Complex.I / 2) at hmn
  have hre := congrArg Complex.re hmn
  norm_num [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at hre
  have hodd : (2 : ℤ) * m = -1 := by exact_mod_cast (show (2 : ℝ) * m = -1 by linarith)
  omega

-- Here the unmarked tori *are* isomorphic by inversion, so the marking is essential.
private theorem double_not_half : let τ : ℍ := ⟨2 * Complex.I, by norm_num⟩
    ¬ ∃ e : A[τ] ≃+ A[halfI], (C₂[τ]).map e.toAddMonoidHom = C₂[halfI] ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := by
  intro τ hiso
  obtain ⟨γ, hlevel, hγ⟩ := exists_gamma0_of_standard_cyclic_pair_iso (by decide : 0 < 2) hiso
  have heq := congrArg UpperHalfPlane.coe hγ
  rw [coe_specialLinearGroup_apply] at heq
  have hden := denom_ne_zero γ τ
  rw [ModularGroup.denom_apply] at hden
  have him := congrArg Complex.im ((eq_div_iff hden).mp heq)
  change (Complex.I / 2 * ((γ 1 0 : ℂ) * (2 * Complex.I) + γ 1 1)).im =
    ((γ 0 0 : ℂ) * (2 * Complex.I) + γ 0 1).im at him
  norm_num [Complex.mul_im, Complex.mul_re] at him
  have hd : γ 1 1 = 4 * γ 0 0 := by
    exact_mod_cast (show (γ 1 1 : ℝ) = 4 * γ 0 0 by linarith)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (CongruenceSubgroup.Gamma0_mem.mp hlevel)
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hd, hk] at hdet
  have heven : (2 : ℤ) ∣ 1 := ⟨2 * γ 0 0 ^ 2 - γ 0 1 * k, by linear_combination -hdet⟩
  exact absurd heven (by decide)
