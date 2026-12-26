/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermLinearRepresentationStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

open AddMonoidAlgebra

-- At degree one the box can consist of just the origin, even for the largest digit.
example {r : ℕ} (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hP : laurentDeg P ≤ 1) (n : ℕ) :
    (P ^ (3 * n + 2)).coeff 0 ≡ (P ^ 2).coeff 0 * (P ^ n).coeff 0 [ZMOD 3] := by
  have hbox : Fintype.piFinset (fun _ : Fin r => Finset.Icc (0 : ℤ) 0) = {0} := by
    simpa only [Finset.Icc_self, Pi.zero_apply] using Fintype.piFinset_singleton (0 : Fin r → ℤ)
  simpa only [Nat.cast_zero, neg_zero, hbox, Finset.sum_singleton, smul_zero, sub_zero,
    Nat.cast_ofNat] using coeff_pow_modEq_sum_gamma_mul_V Nat.prime_three P 0 hP 2 (by decide)
      n 0 (Fintype.mem_piFinset.mpr fun _ => by simp)

-- At the nonzero endpoint i = 1, the zero binary digit kills the coefficient at -1.
example (P : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (hP : laurentDeg P ≤ 2) (n : ℕ) :
    (P ^ (2 * n)).coeff (fun _ => -1) ≡ 0 [ZMOD 2] := by
  have h := coeff_pow_modEq_sum_gamma_mul_V Nat.prime_two P 1 hP 0 (by decide) n
    (fun _ => 1) (by decide)
  have hodd (j : Fin 1 → ℤ) : (0 : Fin 1 → ℤ) ≠ 2 • j - (fun _ => 1) := by
    intro he
    have he₀ := congrFun he 0
    change (0 : ℤ) = (2 : ℕ) • j 0 - 1 at he₀
    rw [two_nsmul] at he₀
    omega
  have hodd' (j : Fin 1 → ℤ) : 2 • j - (fun _ => 1) ≠ (0 : Fin 1 → ℤ) := Ne.symm (hodd j)
  simpa only [Nat.add_zero, Pi.neg_def, pow_zero, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hodd', ite_false, zero_mul,
    Finset.sum_const_zero, Nat.cast_ofNat] using h

-- For P̃ = 5x⁻¹, p = 2, k = n = 1 and i = 3, only j = 1 contributes.
-- The left coefficient is 125 and the sum is 25: equal modulo 4, but not modulo 8.
example :
    let Pt : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := AddMonoidAlgebra.single (fun _ => -1) 5
    let i : Fin 1 → ℤ := fun _ => 3
    let T := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-3 : ℤ) 3)
    (Pt ^ 3).coeff (-i) = 125 ∧
      (∑ j ∈ T, Pt.coeff ((2 : ℕ) • j - i) * Pt.coeff (-j)) = 25 := by
  intro Pt i T
  constructor
  · norm_num [Pt, i, pow_succ, single_mul_single, coeff_single, Finsupp.single_apply,
      funext_iff, Pi.neg_def, Pi.add_apply]
  · rw [Finset.sum_eq_single (fun _ : Fin 1 => (1 : ℤ))]
    · norm_num [Pt, i, coeff_single, Finsupp.single_apply, funext_iff, Pi.neg_def,
        Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    · intro j _ hj
      have hneg : (fun _ : Fin 1 => (-1 : ℤ)) ≠ -j := by
        intro h
        apply hj
        funext t
        have ht := congrFun h t
        change (-1 : ℤ) = -j t at ht
        omega
      simp [Pt, coeff_single, Finsupp.single_apply, hneg]
    · exact fun h => (h (Fintype.mem_piFinset.mpr fun _ => by decide)).elim

-- Apply the prime-power API at the same nonzero boundary index.
example :
    let Pt : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := AddMonoidAlgebra.single (fun _ => -1) 5
    let i : Fin 1 → ℤ := fun _ => 3
    (Pt ^ 3).coeff (-i) ≡
      ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-3 : ℤ) 3),
        Pt.coeff ((2 : ℕ) • j - i) * Pt.coeff (-j) [ZMOD 4] := by
  intro Pt i
  have hPt : ∀ j, (Pt ^ 2).coeff j ≡
      (mapDomain (fun e => (2 : ℕ) • e) Pt).coeff j [ZMOD (2 : ℤ) ^ 2] := by
    intro j
    simp only [Pt, pow_two, single_mul_single, mapDomain_single, two_nsmul,
      coeff_single, Finsupp.single_apply]
    split <;> decide
  have hm : laurentDeg Pt ≤ 3 + 1 := by
    rw [laurentDeg_le_iff]
    intro j hj t
    have hj' : j = fun _ => -1 := by simpa [Pt, AddMonoidAlgebra.coeff_single] using hj
    rw [hj']
    norm_num
  have hi : i ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-3 : ℤ) 3) :=
    Fintype.mem_piFinset.mpr fun _ => by decide
  simpa only [pow_one, Nat.mul_one, Nat.reduceAdd, Nat.cast_ofNat, Int.reducePow] using
    coeff_tilde_pow_modEq_sum_gamma_mul_V (a := 2) Nat.prime_two Pt hPt 3 hm 1 (by decide) 1 i hi

-- For P = 2, the initial nonzero residue at n = 1 is 2 mod 3, not 1.
-- Appending the digit 1 gives n' = 4 and the constant coefficient 16 ≡ 1 mod 3.
example :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single 0 2
    P.coeff 0 = 2 ∧ (P ^ (3 ^ 1 * 1 + 1)).coeff 0 = 16 ∧
      (P ^ (3 ^ 1 * 1 + 1)).coeff 0 ≡ 1 [ZMOD 3] := by
  intro P
  norm_num [P, single_pow, coeff_single, Int.ModEq]

-- At p = 2, appending a zero to n = 1 already returns to the initial vector:
-- (1 + x⁻¹)² = 1 + 2x⁻¹ + x⁻², so both nonzero box indices vanish mod 2.
example :
    let xInv : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single (fun _ => -1) 1
    let P := 1 + xInv
    P.coeff 0 = 1 ∧
      (P ^ (2 ^ 1 * 1 + 0)).coeff 0 ≡ 1 [ZMOD 2] ∧
      (P ^ (2 ^ 1 * 1 + 0)).coeff (fun _ => -1) ≡ 0 [ZMOD 2] ∧
      (P ^ (2 ^ 1 * 1 + 0)).coeff (fun _ => 1) ≡ 0 [ZMOD 2] := by
  intro xInv P
  have hsq : P ^ 2 = 1 + xInv + xInv + xInv ^ 2 := by
    dsimp [P]
    ring
  have hunit (e : Fin 1 → ℤ) : (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)).coeff e =
      if (0 : Fin 1 → ℤ) = e then 1 else 0 := by
    rw [AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_apply]
    exact ite_cond_congr (propext eq_comm)
  norm_num [show 2 ^ 1 * 1 + 0 = 2 by decide, hsq, P, xInv, hunit,
    coeff_add, Pi.add_apply, single_pow, coeff_single, Finsupp.single_apply, funext_iff,
    Fin.forall_fin_one, Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul, Int.ModEq]

-- A client gets a return block for P = 2, at the nontrivial residue n = 1 mod 3.
example :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single 0 2
    ∃ t, ∃ j < 3 ^ t, (P ^ (3 ^ t + j)).coeff 0 ≡ 1 [ZMOD 3] := by
  intro P
  have hm : laurentDeg P ≤ 1 := by
    rw [laurentDeg_le_iff]
    intro e he i
    have he' : e = 0 := by simpa [P, coeff_single] using he
    simp [he']
  obtain ⟨t, ht⟩ := exists_sigma_pow_V_contains_V_zero Nat.prime_three P 0 hm
  obtain ⟨j, hj, h⟩ := ht 1 (by norm_num [P, coeff_single])
  refine ⟨t, j, hj, ?_⟩
  simpa using h 0 (Fintype.mem_piFinset.mpr fun _ => by simp)

end MetaMathlibExt
