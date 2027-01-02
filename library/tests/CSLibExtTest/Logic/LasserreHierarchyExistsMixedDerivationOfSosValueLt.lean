/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.LasserreHierarchyExistsMixedDerivationOfSosValueLt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for certificates above the sum-of-squares relaxation value
-/

namespace Cslib.Logic.LasserreHierarchy

open MvPolynomial

local notation "P" => MvPolynomial (Fin 2) ℝ

-- The equation forces the second variable to zero, so the maximum of the sum of
-- the two variables is one. At degree three the certificate still bounds each
-- summand separately and gives an identity in the polynomial ring.
example :
    ∃ (s : P) (g : Fin 1 → P) (h : Fin 2 → P),
      IsSumSq s ∧ s.totalDegree ≤ 3 ∧
      (∀ j, (g j * X 1).totalDegree ≤ 3) ∧
      (∀ i, (h i * booleanAxiom ℝ i).totalDegree ≤ 3) ∧
      s + (∑ j, g j * X 1) + ∑ i, h i * booleanAxiom ℝ i = C (3 / 2) - (X 0 + X 1) := by
  let p : P := X 0 + X 1
  let q : Fin 1 → P := fun _ => X 1 ^ 3
  have hp : multilinearize p = X 0 + X 1 := by simp [p]
  have hq (j : Fin 1) : multilinearize (q j) = X 1 := by simp [q]
  have hF : (feasibleSet q).Nonempty := ⟨fun _ => false, by intro j; simp [q, bit]⟩
  have hX (i : Fin 2) : (X i : P).totalDegree = 1 := totalDegree_X i
  have hd : Admissible p q 3 := by
    refine ⟨by decide, ?_, fun j => by simp [hq, hX]⟩
    rw [hp]
    exact (totalDegree_add _ _).trans (by simp [hX])
  have hv : sosValue p q 3 hd ≤ ((1 : ℝ) : EReal) := by
    apply iSup_le
    intro E
    let V := restrictTotalDegree (Fin 2) ℝ 3
    let x (i : Fin 2) : V := ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp [hX])⟩
    let B : V := ⟨booleanAxiom ℝ 0, (mem_restrictTotalDegree _ _ _).2
      ((totalDegree_booleanAxiom_le 0).trans (by decide))⟩
    let u : P := 1 - X 0
    have hu : 2 * u.totalDegree ≤ 3 := by
      dsimp [u]
      have hub := totalDegree_sub (1 : P) (X 0)
      simp only [totalDegree_one, hX, zero_max] at hub
      omega
    have hB : E.toLinearMap B = 0 := by
      have he := E.map_booleanAxiom_mul 0 1 (by simp)
      simpa [B] using he
    have hy : E.toLinearMap (x 1) = 0 := by
      have he := E.map_constraint_mul 0 1 (by simp [hq, hX])
      simpa [hq, x] using he
    have hsq := E.map_sq_nonneg u hu
    have heq : (⟨u ^ 2, pow_mem_restrictTotalDegree hu⟩ : V) =
        ⟨1, one_mem_restrictTotalDegree 3⟩ - x 0 + B := by
      apply Subtype.ext
      change (1 - X 0 : P) ^ 2 = 1 - X 0 + booleanAxiom ℝ 0
      rw [booleanAxiom]
      ring
    rw [heq, map_add, map_sub, E.map_one, hB] at hsq
    apply EReal.coe_le_coe
    have hobj : (⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ : V) =
        x 0 + x 1 := Subtype.ext hp
    rw [hobj, map_add, hy]
    linarith
  have hc : sosValue p q 3 hd < ((3 / 2 : ℝ) : EReal) :=
    hv.trans_lt (EReal.coe_lt_coe (by norm_num))
  obtain ⟨s, g, h, hcert⟩ := exists_mixedDerivation_of_sosValue_lt p q hF 3 hd (3 / 2) hc
  obtain ⟨⟨hs, hsd⟩, _, hg, hh, heq⟩ := SoS.mixedDerivation_iff.mp hcert
  refine ⟨s, g, h, hs, hsd, ?_, hh, ?_⟩
  · simpa only [hq] using hg
  · simpa [hp, hq, booleanAxiom, sub_eq_add_neg, add_comm] using heq

end Cslib.Logic.LasserreHierarchy
