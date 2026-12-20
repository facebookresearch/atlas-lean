/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GDifferenceBasesSingerProductDiffBasis

/-!
# Tests for the Singer product construction of difference bases

We instantiate `MetaMathlibExt.singer_product_diffBasis` with the Singer difference set
$\{1, 2, 4\}$ modulo $7$ ($q = 2$) and $B = \{0, 1\}$ ($v = 1$, $g = 1$). The resulting set
$F = \{1, 2, 4, 8, 9, 11\}$ represents every $s \in \{1, \dots, 7\}$ as a difference. The values
$s = 7$ (a multiple of $7$), $s = 1$ (where $s = a_1 - a_0$) and $s = 4$ (where
$s = (a_0 - a_2) + 7$) exercise the three cases of the proof.
-/

namespace MetaMathlibExtTest.SingerProductDiffBasis

open MetaMathlibExt

/-- The Singer difference set $\{1, 2, 4\}$ modulo $7$. -/
def singer7 : Fin 3 → ℤ := ![1, 2, 4]

theorem singer7_mem : ∀ i, singer7 i ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) := by
  decide

theorem singer7_singer : ∀ r ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) ^ 2 + (2 : ℕ)),
    ∃! ij : Fin 3 × Fin 3,
      ij.1 ≠ ij.2 ∧ singer7 ij.1 - singer7 ij.2 ≡ r [ZMOD ((2 : ℕ) ^ 2 + (2 : ℕ) + 1 : ℤ)] := by
  intro r hr
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    simp only [Finset.mem_Icc] at hr
    push_cast at hr
    omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by decide, by decide⟩
  · exact ⟨(2, 1), by decide, by decide⟩
  · exact ⟨(2, 0), by decide, by decide⟩
  · exact ⟨(0, 2), by decide, by decide⟩
  · exact ⟨(1, 2), by decide, by decide⟩
  · exact ⟨(0, 1), by decide, by decide⟩

theorem pair_basis :
    ∀ x ∈ Finset.Icc (1 : ℤ) (1 : ℕ), 1 ≤ subRepCount ({0, 1} : Finset ℤ) x := by
  decide

/-- Every $s \in \{1, \dots, 7\}$ is a difference of the product set. -/
theorem singer7_product (s : ℤ)
    (hs : s ∈ Finset.Icc (1 : ℤ) (((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * (1 : ℕ))) :
    1 ≤ subRepCount ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
      fun ib : Fin 3 × ℤ => singer7 ib.1 + ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * ib.2) s :=
  singer_product_diffBasis 1 2 1 singer7 singer7_mem singer7_singer {0, 1} pair_basis s hs

example : 1 ≤ subRepCount ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
    fun ib : Fin 3 × ℤ => singer7 ib.1 + ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * ib.2) 7 :=
  singer7_product 7 (by decide)

example : 1 ≤ subRepCount ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
    fun ib : Fin 3 × ℤ => singer7 ib.1 + ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * ib.2) 1 :=
  singer7_product 1 (by decide)

example : 1 ≤ subRepCount ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
    fun ib : Fin 3 × ℤ => singer7 ib.1 + ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * ib.2) 4 :=
  singer7_product 4 (by decide)

/-- The product set is $\{1, 2, 4, 8, 9, 11\}$, which is therefore a difference basis for
$\{1, \dots, 7\}$. -/
theorem product_set_eq : ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
    fun ib : Fin 3 × ℤ => singer7 ib.1 + ((2 : ℕ) ^ 2 + (2 : ℕ) + 1) * ib.2) =
    {1, 2, 4, 8, 9, 11} := by
  decide

example : ∀ s ∈ Finset.Icc (1 : ℤ) 7, 1 ≤ subRepCount ({1, 2, 4, 8, 9, 11} : Finset ℤ) s := by
  intro s hs
  rw [← product_set_eq]
  exact singer7_product s (by simpa using hs)

end MetaMathlibExtTest.SingerProductDiffBasis
