/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-!
# Class number one for small quadratic discriminants

## References

* K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
  §2, Example 2.1, p. 1.
-/

open Module NumberField.InfinitePlace
open scoped nonZeroDivisors Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Small quadratic discriminants.** A quadratic number field of discriminant $D$ has class
number one if $0<D<16$, or if $D<0$ and $|D|<\pi^2$.

Source: K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
§2, Example 2.1, p. 1. -/
public theorem classNumber_eq_one_of_small_quadratic_discr (hd : finrank ℚ K = 2)
    (h : (0 < discr K ∧ discr K < 16) ∨
      (discr K < 0 ∧ |(discr K : ℝ)| < Real.pi ^ 2)) : classNumber K = 1 := by
  have hc := card_add_two_mul_card_eq_rank K
  have hs := sign_discr K
  have hB : (4 / Real.pi) ^ nrComplexPlaces K *
      ((Nat.factorial (finrank ℚ K) : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) *
        Real.sqrt |(discr K : ℝ)|) < 2 := by
    rw [hd]; norm_num
    rcases h with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
    · have hr : nrComplexPlaces K = 0 := by
        have : nrComplexPlaces K ≤ 1 := by omega
        interval_cases nrComplexPlaces K <;> simp_all [Int.sign_eq_one_of_pos]
      rw [hr]; norm_num
      have ht : Real.sqrt |(discr K : ℝ)| < 4 := by
        rw [abs_of_pos (by exact_mod_cast hpos), Real.sqrt_lt' (by norm_num)]
        exact_mod_cast (by norm_num; exact hlt : discr K < (4 : ℤ) ^ 2)
      linarith
    · have hr : nrComplexPlaces K = 1 := by
        have : nrComplexPlaces K ≤ 1 := by omega
        interval_cases nrComplexPlaces K <;> simp_all [Int.sign_eq_neg_one_of_neg]
      rw [hr]; norm_num
      have ht := (Real.sqrt_lt' Real.pi_pos).mpr hlt
      field_simp [Real.pi_pos]; linarith
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 2 := hI.trans_lt hB
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have h2 : Ideal.absNorm (I : Ideal (𝓞 K)) < 2 := by exact_mod_cast hlt
  have h1 : Ideal.absNorm (I : Ideal (𝓞 K)) = 1 := by omega
  rw [Ideal.absNorm_eq_one_iff.mp h1]
  infer_instance

/-- **Eight quadratic fields of class number one.** Each field $\mathbb Q(\sqrt d)$ for
$d\in\{2,3,5,13,-1,-2,-3,-7\}$ has ideal class number one.

Source: K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
§2, Example 2.1, p. 1. -/
public theorem classNumber_eq_one_of_small_radicand (hd : finrank ℚ K = 2) {d : ℤ}
    (hm : d ∈ ({2, 3, 5, 13, -1, -2, -3, -7} : Finset ℤ)) {θ : K} (hθ : θ ^ 2 = d) :
    classNumber K = 1 := by
  apply classNumber_eq_one_of_small_quadratic_discr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [discr_eq_of_sq_eq hd hθ (Int.squarefree_natAbs.mp (by
      first | exact squarefree_one | exact (show Nat.Prime _ by decide).squarefree))
      (by decide)] <;>
    norm_num <;> nlinarith [Real.pi_gt_three]

end NumberField
