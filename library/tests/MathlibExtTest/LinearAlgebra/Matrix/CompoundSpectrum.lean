/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CompoundSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Tests for the characteristic polynomial of a compound matrix -/

open Matrix Polynomial Finset

namespace CompoundBoundary

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hμ : A.charpoly = ∏ i, (X - C (μ i)))

-- The empty minor is 1, so its single linear factor is X − 1.
example : (Matrix.compound 0 A).charpoly = X - 1 := by
  rw [Matrix.charpoly_compound_of_charpoly_eq_prod A μ 0 hμ]
  have hu : Unique (Set.powersetCard (Fin n) 0) :=
    { default := ⟨∅, by simp⟩, uniq := fun s ↦ Subtype.ext (Finset.card_eq_zero.mp s.property) }
  rw [Fintype.prod_unique, Finset.card_eq_zero.mp (default : Set.powersetCard (Fin n) 0).prop]
  simp

-- At a degree above n the index type is empty and the characteristic polynomial is 1.
example {k : ℕ} (hk : n < k) : (Matrix.compound k A).charpoly = 1 := by
  have : IsEmpty (Set.powersetCard (Fin n) k) := not_nonempty_iff.mp fun h ↦ by
    have := Set.powersetCard.nonempty_iff.mp h
    simp at this
    omega
  rw [Matrix.charpoly_compound_of_charpoly_eq_prod A μ k hμ]
  exact Fintype.prod_empty _

end CompoundBoundary

namespace CompoundNumericTest

open Matrix Polynomial Set.powersetCard

private def jordan : Matrix (Fin 3) (Fin 3) ℂ := !![2, 1, 0; 0, 2, 0; 0, 0, 3]

-- The three increasing pairs, in the order 01, 02, 12.
private def pair : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![0, 2], ![1, 2]]

private def pairEmb (i : Fin 3) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono (pair i)
    ((by decide : ∀ i : Fin 3, ∀ a b : Fin 2, a < b → pair i a < pair i b) i · ·)

private noncomputable def pairEquiv : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
  Equiv.ofBijective (fun i ↦ ofFinEmbEquiv (pairEmb i)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro i j h
      have he := ofFinEmbEquiv.injective h
      have sep : ∀ i j : Fin 3, pair i 0 = pair j 0 → pair i 1 = pair j 1 → i = j := by decide
      exact sep i j (congrArg (fun e : Fin 2 ↪o Fin 3 ↦ e 0) he)
        (congrArg (fun e : Fin 2 ↪o Fin 3 ↦ e 1) he)
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_fin]
      decide

private def minors : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 6, 3; 0, 0, 6]

private theorem compound_entries : reindex pairEquiv.symm pairEquiv.symm (compound 2 jordan) =
    minors := by
  ext i j
  change compound 2 jordan (ofFinEmbEquiv (pairEmb i)) (ofFinEmbEquiv (pairEmb j)) = minors i j
  simp only [compound_apply, Equiv.symm_apply_apply, det_fin_two, submatrix_apply]
  change jordan (pair i 0) (pair j 0) * jordan (pair i 1) (pair j 1) -
    jordan (pair i 0) (pair j 1) * jordan (pair i 1) (pair j 0) = minors i j
  fin_cases i <;> fin_cases j <;> norm_num [jordan, pair, minors]

-- The off-diagonal minor is 3; replacing the compound by its diagonal would lose it.
example : compound 2 jordan (pairEquiv 1) (pairEquiv 2) ≠ 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) compound_entries
  change compound 2 jordan (pairEquiv 1) (pairEquiv 2) = 3 at h
  rw [h]
  norm_num

-- The only characteristic-polynomial computation needed is ordinary triangularity on `Fin 3`.
private theorem upper_charpoly (a b c d e : ℂ) :
    (!![a, b, 0; 0, c, d; 0, 0, e] : Matrix (Fin 3) (Fin 3) ℂ).charpoly =
      (X - C a) * (X - C c) * (X - C e) := by
  rw [charpoly_of_isUpperTriangular, Fin.prod_univ_three]
  · simp [mul_assoc]
  · intro i j hji
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hji; decide)

private theorem compound_charpoly : (compound 2 jordan).charpoly = (X - 4) * (X - 6) ^ 2 := by
  rw [← charpoly_reindex pairEquiv.symm, compound_entries, minors, upper_charpoly]
  simp [C_ofNat, pow_two, mul_assoc]

example : (compound 2 jordan).charpoly.rootMultiplicity 6 = 2 := by
  rw [compound_charpoly]
  change ((X - C (4 : ℂ)) * (X - C 6) ^ 2).rootMultiplicity 6 = 2
  rw [rootMultiplicity_mul_X_sub_C_pow (X_sub_C_ne_zero _), rootMultiplicity_X_sub_C]
  norm_num

-- Both candidates have the same distinct roots; swapping their multiplicities is wrong.
example : (compound 2 jordan).charpoly ≠ (X - 4) ^ 2 * (X - 6) := by
  rw [compound_charpoly]
  intro h
  have h₀ := congrArg (Polynomial.eval (0 : ℂ)) h
  norm_num at h₀

example : jordan.charpoly = (X - 2) ^ 2 * (X - 3) := by
  rw [jordan, upper_charpoly]
  simp [C_ofNat, pow_two]

-- A nontrivial Jordan chain: e₁ maps to e₀, then to zero, under T − 2I.
example : (jordan - 2) *ᵥ ![0, 1, 0] = ![1, 0, 0] ∧
    (jordan - 2) *ᵥ ![1, 0, 0] = 0 ∧ (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [jordan, mulVec, dotProduct, Fin.sum_univ_three, Matrix.ofNat_apply]
  · funext i
    fin_cases i <;> norm_num [jordan, mulVec, dotProduct, Fin.sum_univ_three, Matrix.ofNat_apply]
  · intro h
    exact one_ne_zero (congrFun h 0)

-- Every eigenvector has zero second coordinate, so the eigenspaces do not span.
example : (⨆ μ : ℂ, Module.End.eigenspace jordan.toLin' μ) ≠ ⊤ := by
  let p : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  have hle : (⨆ μ : ℂ, Module.End.eigenspace jordan.toLin' μ) ≤ p.ker := by
    refine iSup_le fun μ v hv ↦ ?_
    change v 1 = 0
    have h := Module.End.mem_eigenspace_iff.mp hv
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [jordan, mulVec, dotProduct, Fin.sum_univ_three] at h₀ h₁
    rcases h₁ with rfl | hz
    · simpa using h₀
    · exact hz
  intro htop
  rw [htop] at hle
  have he : (![0, 1, 0] : Fin 3 → ℂ) ∈ p.ker := hle Submodule.mem_top
  exact one_ne_zero he

-- Nonnormality is already visible at the (0,0) entries: 5 versus 4.
example : jordan * jordan.conjTranspose ≠ jordan.conjTranspose * jordan := by
  intro h
  have h₀ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
  change (jordan * jordan.conjTranspose) 0 0 = (jordan.conjTranspose * jordan) 0 0 at h₀
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at h₀
  norm_num [jordan] at h₀

-- Supply a different ordering from the input diagonal; the factorization must not depend on it.
example :
    let μ : Fin 3 → ℂ := ![3, 2, 2]
    (compound 2 jordan).charpoly =
      ∏ s : Set.powersetCard (Fin 3) 2, (X - C (∏ i ∈ s.val, μ i)) := by
  apply Matrix.charpoly_compound_of_charpoly_eq_prod
  rw [jordan, upper_charpoly, Fin.prod_univ_three]
  simp
  ring

end CompoundNumericTest
