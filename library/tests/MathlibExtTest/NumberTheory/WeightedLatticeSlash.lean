/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.WeightedLatticeSlash

#print axioms PeriodPair.weighted_lattice_functions_slash_equivalence

open PeriodPair UpperHalfPlane
open scoped MatrixGroups Pointwise

-- The translate `τ ↦ τ + 1` gives the same lattice.
example (z : ℍ) (u : ℂˣ) : modularLatticeAt (ModularGroup.T • z) u = modularLatticeAt z u := by
  apply Subtype.ext
  change u • ((ofTau _ (ModularGroup.T • z).im_pos.ne').lattice : Set ℂ) =
    u • ((ofTau _ z.im_pos.ne').lattice : Set ℂ)
  congr 1
  have hT : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
    rw [UpperHalfPlane.modular_T_smul]; simp [add_comm]
  ext w; constructor
  · intro hw; obtain ⟨m, n, rfl⟩ := mem_lattice_ofTau.mp hw
    exact mem_lattice_ofTau.mpr ⟨m + n, n, by rw [hT]; push_cast; ring⟩
  · intro hw; obtain ⟨m, n, rfl⟩ := mem_lattice_ofTau.mp hw
    exact mem_lattice_ofTau.mpr ⟨m - n, n, by rw [hT]; push_cast; ring⟩

-- Constant functions lie in both weight-zero spaces.
example (c : ℂ) : (fun _ => c : FullModularLattice → ℂ) ∈ homogeneousLatticeSpace 0 := by
  intro z u; simp

example (c : ℂ) : (fun _ => c : ℍ → ℂ) ∈ fullModularLawSpace 0 := by
  intro γ z; simp

-- The two formulas of the theorem together: the inverse, evaluated at `(z, 1)`, returns `f z`.
example (k : ℤ) : ∃ E : homogeneousLatticeSpace (2*k) ≃ₗ[ℂ] fullModularLawSpace (2*k),
    ∀ f z, (E.symm f).val (modularLatticeAt z 1) = f.val z := by
  obtain ⟨E, -, h⟩ := weighted_lattice_functions_slash_equivalence k
  exact ⟨E, fun f z => by simpa using h f z 1⟩
