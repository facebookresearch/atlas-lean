/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.MutationGeneratorMonomials

/-! # Tests for the mutation generator on monomials

Instantiations of `mutationGenerator_monomials` at `θ₁ = 1` and `θ₂ = 2`: the
constant case, the monomial cases `n = 1` and `n = 3`, the rate at `0`, and the
restricted endomorphism with its triangular matrix at `N = 2`.
-/

@[expose] public section

namespace DomainsTest.Biology.MutationGeneratorMonomials

open MathlibExt.Biology.PopulationGenetics.Diffusion

example (x : ℝ) : mutationGenerator 1 2 (fun _ => 1) x = 0 := by
  obtain ⟨hc, -, -, -⟩ :=
    Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos
  exact hc x

example (x : ℝ) : mutationGenerator 1 2 (fun y => y ^ 1) x =
    ((1 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ)) - 1 + 1) / 2 * x ^ (1 - 1) -
      ((((1 : ℕ) : ℝ)) * ((((1 : ℕ) : ℝ)) - 1 + (1 + 2)) / 2) * x ^ 1 := by
  obtain ⟨-, hm, -, -⟩ :=
    Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos
  exact hm 1 le_rfl x

example : mutationGenerator 1 2 (fun y => y ^ 3) 2 = -42 := by
  obtain ⟨-, hm, -, -⟩ :=
    Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos
  have h := hm 3 (by decide) 2
  rw [h]
  norm_num

example : (((0 : ℕ) : ℝ)) * ((((0 : ℕ) : ℝ)) - 1 + (1 + 2)) / 2 = 0 := by
  obtain ⟨-, -, hr, -⟩ :=
    Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos
  exact hr

example : ∃ A : Polynomial.degreeLT ℝ (2 + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (2 + 1),
    let M := LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ (2 + 1))
      (Polynomial.degreeLT.basis ℝ (2 + 1)) A
    (∀ i : Fin (2 + 1), M i i = -(((↑i : ℕ) : ℝ) * ((((↑i : ℕ) : ℝ)) - 1 + (1 + 2)) / 2)) ∧
      M ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
  obtain ⟨A, -, hM⟩ :=
    (Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos).2.2.2 2
  obtain ⟨htri, hdiag⟩ := hM
  refine ⟨A, ?_, ?_⟩
  · intro i
    exact hdiag i
  · exact htri (show ((⟨0, by decide⟩ : Fin (2 + 1)) < ⟨1, by decide⟩) from by decide)

example : ∃ A : Polynomial.degreeLT ℝ (2 + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (2 + 1),
    (A (Polynomial.degreeLT.basis ℝ (2 + 1) ⟨2, by decide⟩)).val.eval 2 =
      mutationGenerator 1 2 (fun y => ((Polynomial.X : Polynomial ℝ) ^ 2).eval y) 2 := by
  obtain ⟨A, heval, -⟩ :=
    (Domains.Biology.MutationGeneratorMonomials.mutationGenerator_monomials 1 2 one_pos
      two_pos).2.2.2 2
  refine ⟨A, ?_⟩
  have h := heval (Polynomial.degreeLT.basis ℝ (2 + 1) ⟨2, by decide⟩) 2
  simpa [Polynomial.degreeLT.basis_val] using h

end DomainsTest.Biology.MutationGeneratorMonomials
