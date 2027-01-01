/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.ExampleBlocks

/-!
# Translations assigned to separate plane blocks

Orthogonality lets one exponentiate the assigned translations separately before including the
result in the group algebra. This avoids any computation in the full semidirect product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **Blockwise product map.** For complete orthogonal idempotents $e_i$ of a commutative ring
$R$, the assignment $(a_i)\mapsto\sum_i e_i a_i$ preserves multiplication and the identity.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; blockwise product proved here)][eisele-margolis2018zassenhaus]. -/
noncomputable def combineBlocks {I R : Type*} [Fintype I] [CommRing R] (e : I → R)
    (he : CompleteOrthogonalIdempotents e) : (I → R) →* R where
  toFun a := ∑ i, e i * a i
  map_one' := by simpa using he.complete
  map_mul' x y := by
    classical
    symm
    calc
      _ = ∑ i, ∑ j, e i * e j * (x i * y j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_mul_mul_comm ..
      _ = _ := by simp [he.mul_eq, ite_mul]

/-- **Action on one block.** Multiplication by $e_i$ selects $e_i a_i$ from the blockwise sum.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; blockwise formula proved here)][eisele-margolis2018zassenhaus]. -/
theorem block_mul_combine {I R : Type*} [Fintype I] [CommRing R] (e : I → R)
    (he : CompleteOrthogonalIdempotents e) (a : I → R) (i : I) :
    e i * combineBlocks e he a = e i * a i := by
  classical
  simp [combineBlocks, Finset.mul_sum, ← mul_assoc, he.mul_eq, ite_mul]

/-- **Block translation in the concrete group algebra.** Given normal-subgroup elements $n_i$
for all $189$ blocks, put $U=\sum_i E_i[n_i]$. This specifies the element in $\mathbb Q[G]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; blockwise realization here)][eisele-margolis2018zassenhaus]. -/
noncomputable def blockTranslation (n : PlaneBlockIndex → Multiplicative CoordinateRing) :
    MonoidAlgebra ℚ ExampleGroup :=
  mapDomainRingHom ℚ SemidirectProduct.inl (combineBlocks normalBlock complete_normalBlock
    (fun i ↦ of ℚ _ (n i)))

private theorem normal_pow (x : Multiplicative CoordinateRing) : x ^ 133 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  apply Prod.ext
  · rw [Prod.smul_fst]
    rw [← Nat.cast_smul_eq_nsmul (ZMod 7), show ((133 : ℕ) : ZMod 7) = 0 by decide, zero_smul]
    rfl
  · rw [Prod.smul_snd]
    rw [← Nat.cast_smul_eq_nsmul (ZMod 19), show ((133 : ℕ) : ZMod 19) = 0 by decide, zero_smul]
    rfl

/-- **Period of a block translation.** Every block translation by elements of the normal subgroup
satisfies $U^{133}=1$ in the concrete rational group algebra.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, exponent of the normal subgroup; blockwise proof here)][eisele-margolis2018zassenhaus]. -/
theorem blockTranslation_pow (n : PlaneBlockIndex → Multiplicative CoordinateRing) :
    blockTranslation n ^ 133 = 1 := by
  have h : (fun i ↦ of ℚ _ (n i)) ^ 133 = (1 : PlaneBlockIndex →
      MonoidAlgebra ℚ (Multiplicative CoordinateRing)) := by
    funext i
    change (of ℚ _ (n i)) ^ 133 = 1
    rw [← map_pow, normal_pow, map_one]
  simp only [blockTranslation, ← map_pow, h, map_one]

/-- **Action of a block translation.** On block $E_i$ the operator for the tuple $(n_j)$ is
just translation by $n_i$, so $E_i U= E_i[n_i]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; blockwise formula proved here)][eisele-margolis2018zassenhaus]. -/
theorem groupBlock_mul_translation (n : PlaneBlockIndex → Multiplicative CoordinateRing)
    (i : PlaneBlockIndex) : groupBlock i * blockTranslation n =
      groupBlock i * single (SemidirectProduct.inl (n i)) 1 := by
  let f := mapDomainRingHom ℚ (SemidirectProduct.inl : Multiplicative CoordinateRing →*
    ExampleGroup)
  have hsingle : f (single (n i) 1) = single (SemidirectProduct.inl (n i)) 1 := mapDomain_single
  simpa only [groupBlock, blockTranslation, map_mul, of_apply, ← hsingle, f] using
    congrArg f (block_mul_combine normalBlock complete_normalBlock (fun j ↦ of ℚ _ (n j)) i)

end MathlibExt.GroupTheory.ZassenhausConjecture
