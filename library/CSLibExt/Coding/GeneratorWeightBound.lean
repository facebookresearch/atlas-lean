/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators

/-!
# Number of nonzero entries in a binary generator matrix

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.14, p. 25, and §2.7, Exercise 2.28, p. 50.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix

private lemma totalWeight {ι κ : Type*} [Fintype ι] [Fintype κ] (G : Matrix κ ι (ZMod 2)) :
    #{ij : κ × ι | G ij.1 ij.2 ≠ 0} = ∑ i, hammingNorm (G i) := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]

/-- **Generator weight lower bound.** If the $k$ rows of a binary matrix encode messages injectively
and distinct encoded words differ in at least $d$ positions, the matrix contains at least
$kd$ nonzero entries.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.14, p. 25. -/
theorem generator_weight_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix κ ι (ZMod 2)) (hinj : Function.Injective (encode G)) {d : ℕ}
    (hd : (d : ℕ∞) ≤ (ofGenerator G).minDist) :
    Fintype.card κ * d ≤ #{ij : κ × ι | G ij.1 ij.2 ≠ 0} := by
  classical
  have hr (i : κ) : d ≤ hammingNorm (G i) := by
    have hrow : encode G (Pi.single i 1) = G i := single_one_vecMul i G
    have hne : G i ≠ 0 := by
      intro h
      have hh : Pi.single i (1 : ZMod 2) = (0 : κ → ZMod 2) :=
        hinj (hrow.trans (h.trans (zero_vecMul G).symm))
      simpa using congrFun hh i
    rw [minDist_eq_minWeight] at hd
    exact_mod_cast hd.trans (minWeight_le (hrow ▸ encode_mem_ofGenerator G (Pi.single i 1)) hne)
  rw [totalWeight]
  simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset κ)) (fun i _ ↦ hr i)

/-- **Sharpness of the generator weight bound.** For all positive $k,d$ there is a binary
matrix with $k$ rows and $kd$ columns that encodes injectively, has exactly $kd$ nonzero
entries, and generates a code of minimum distance $d$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.28, p. 50, for sharpness of the bound in
Exercise 1.14; the construction here repeats each message bit on its own block. -/
theorem exists_generator_weight_eq (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    ∃ G : Matrix (Fin k) (Fin k × Fin d) (ZMod 2), Function.Injective (encode G) ∧
      (ofGenerator G).minDist = (d : ℕ∞) ∧
      #{ij : Fin k × (Fin k × Fin d) | G ij.1 ij.2 ≠ 0} = k * d := by
  let G : Matrix (Fin k) (Fin k × Fin d) (ZMod 2) := fun i j ↦ if i = j.1 then 1 else 0
  have enc (m : Fin k → ZMod 2) (j : Fin k × Fin d) : encode G m j = m j.1 := by
    simp [G, encode, vecMul, dotProduct, mul_ite]
  have inj : Function.Injective (encode G) := by
    intro x y h; funext i
    simpa only [enc] using congrFun h (i, (⟨0, hd⟩ : Fin d))
  have wt (m : Fin k → ZMod 2) : hammingNorm (encode G m) = hammingNorm m * d := by
    simp only [hammingNorm, card_filter, Fintype.sum_prod_type, enc, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : m i = 0 <;> simp [h]
  have row (i : Fin k) : hammingNorm (G i) = d := by
    have hi : encode G (Pi.single i 1) = G i := single_one_vecMul i G
    rw [← hi, wt]; simp [hammingNorm, Pi.single_apply, card_filter]
  refine ⟨G, inj, ?_, by simp [totalWeight, row]⟩
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · let i : Fin k := ⟨0, hk⟩
    have he : encode G (Pi.single i 1) = G i := single_one_vecMul i G
    have hne : G i ≠ 0 := by
      intro h
      have hz : hammingNorm (G i) = 0 := by simp [h]
      exact hd.ne' ((row i).symm.trans hz)
    exact (minWeight_le (he ▸ encode_mem_ofGenerator G (Pi.single i 1)) hne).trans_eq
      (congrArg Nat.cast (row i))
  · apply le_minWeight_iff.mpr
    intro c hc hne
    obtain ⟨m, rfl⟩ := mem_ofGenerator.mp hc
    have hm : m ≠ 0 := fun h ↦ hne (h ▸ zero_vecMul G)
    rw [wt]
    exact_mod_cast (Nat.le_mul_of_pos_left d (hammingNorm_pos_iff.mpr hm))

end Cslib.CodingTheory.LinearCode
