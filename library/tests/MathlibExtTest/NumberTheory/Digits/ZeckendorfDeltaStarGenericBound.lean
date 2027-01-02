/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq
import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStarGenericBound
import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion

/-!
# The generic bound for binary digits in base four

The lists `[1, 1]` and `[3, 3]` form a periodic Zeckendorf pair with first weights `1 / 2` and
`1 / 4`, exponent `γ = 1 / 2` and generic exponent `2`, so the generic bound is `8`. Test the bound
on `(0, 1)` and at the left endpoint `1 / 4` of the range of its second part, and show that the
second part fails below that range, at `1 / 256`.
-/

namespace MathlibExtTest.ZeckendorfDeltaStarGenericBound

open MetaMathlibExt

variable {Q Q' : ℕ → ℝ}

private theorem pair : IsPeriodicZeckendorfPair [1, 1] [3, 3] := by
  refine ⟨by decide, by decide, by decide, by decide, fun μ hμ => ?_, fun h => ?_⟩
  · -- Every digit is at most two, hence a block of length one for `[3, 3]`.
    refine ⟨μ.support.toList.map fun j => (Finsupp.single j (μ j), j, j + 1), ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      have hj : μ j ≤ 2 := periodicZeckendorfCollection_digit_le_sum hμ j
      refine ⟨by simp, by simp, Or.inr ⟨?_, ?_, ?_⟩⟩
      · ext i
        by_cases h : j < i <;> simp [h, periodicTheta_apply]
      · simpa [periodicTheta_apply] using Nat.lt_succ_of_le hj
      · ext i
        simp
    · exact List.pairwise_map.mpr (μ.support.nodup_toList.imp fun h => by dsimp only; omega)
    · rw [List.map_map]
      exact μ.sum_single.symm.trans
        (Finset.sum_map_toList μ.support fun j => Finsupp.single j (μ j)).symm
  · have h3 := periodicZeckendorfCollection_digit_le_sum (h (periodicTheta_mem one_pos)) 0
    rw [periodicTheta_apply] at h3
    exact absurd h3 (by decide)

private theorem weight {c : ℕ} (hc : c ≠ 0) {R : ℕ → ℝ}
    (hR : IsLStarFundamentalSequence [c, c] R) : (c + 1) * R 0 = 1 := by
  have hd (s i : ℕ) (h : s ≤ i) : maxLStarBlock [c, c] s i = c := by
    rw [maxLStarBlock_of_le h]
    rcases Nat.mod_two_eq_zero_or_one (i - s) with h | h <;> simp [h]
  have h0 := (hR.maxBlock (by simp) (by simpa using hc) 0).1
  have h1 := (hasSum_ite_eq 0 (c * R 0)).add (hR.maxBlock (by simp) (by simpa using hc) 1).1
  have := h0.unique (h1.congr_fun fun i => by
    cases i with
    | zero => simp [hd, maxLStarBlock_of_lt]
    | succ i => simp [hd])
  linarith

private theorem constants (hQ : IsLStarFundamentalSequence [1, 1] Q)
    (hQ' : IsLStarFundamentalSequence [3, 3] Q') : Q 0 = 1 / 2 ∧ Q' 0 = 1 / 4 ∧
      (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' / Real.logb (Q' 0) (Q 0) = 8 := by
  have h : Q 0 = 1 / 2 := by
    have := weight one_ne_zero hQ
    push_cast at this
    linarith
  have h' : Q' 0 = 1 / 4 := by
    have := weight three_ne_zero hQ'
    push_cast at this
    linarith
  have hg : Real.logb (Q' 0) (Q 0) = 1 / 2 := by
    rw [h, h', Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have hp : zeckendorfGenericExponent Q Q' = 2 := by
    unfold zeckendorfGenericExponent
    rw [hg, h, h']
    refine le_antisymm (Nat.sInf_le ⟨by decide, by norm_num⟩)
      (le_csInf ⟨2, by decide, by norm_num⟩ ?_)
    rintro (_ | _ | p) ⟨hp, hlt⟩
    · omega
    · norm_num at hlt
    · omega
  refine ⟨h, h', ?_⟩
  rw [hp, hg, h, h']
  norm_num

/-- The word with a single `1`, at index `k`. -/
private def unit (k i : ℕ) : ℕ := if i = k then 1 else 0

private theorem unit_mem (k : ℕ) :
    unit k ∈ lStarCollection [1, 1] ∧ unit k ∈ lStarCollection [3, 3] := by
  have mem {L : List ℕ} {b : ℕ} (hb : k ≤ b)
      (h : ∀ i, k ≤ i → i < b → unit k i = maxLStarBlock L k i)
      (h' : unit k b < maxLStarBlock L k b) : unit k ∈ lStarCollection L := by
    refine ⟨fun h => by simpa [unit] using congrFun h k, {(k, b)}, ?_⟩
    simp only [IsLStarBlockSum, Set.mem_singleton_iff, forall_eq, Set.pairwiseDisjoint_singleton,
      true_and]
    exact ⟨hb, ⟨h, h'⟩, fun i hi => ite_eq_right fun h : i = k => hi ⟨h.ge, h.le.trans hb⟩⟩
  refine ⟨mem (b := k + 1) (by omega) (fun i hi hi' => ?_) ?_, mem le_rfl (by omega) ?_⟩
  · obtain rfl : i = k := by omega
    simp [unit, maxLStarBlock_of_le]
  · simp [unit, maxLStarBlock_of_le]
  · simp [unit, maxLStarBlock_of_le]

private theorem unit_eval (R : ℕ → ℝ) (k : ℕ) : zeckendorfRealEval R (unit k) = R k := by
  simp [zeckendorfRealEval, unit, ite_mul]

private theorem unit_revBar (k : ℕ) : zeckendorfRevBar [1, 1] (unit k) = unit k :=
  (mem_lStarClosure_iff_zeckendorfRevBar_eq pair (unit_mem k).2).mp (Or.inl (unit_mem k).1)

-- The first part bounds every value of `δ*` on `(0, 1)`.
example (hQ : IsLStarFundamentalSequence [1, 1] Q) (hQ' : IsLStarFundamentalSequence [3, 3] Q')
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : zeckendorfDeltaStar [1, 1] [3, 3] Q Q' x < 8 := by
  obtain ⟨ε, hε, rfl⟩ := hQ'.bijOn.surjOn hx
  rw [← (constants hQ hQ').2.2]
  exact (zeckendorfDeltaStar_lt_genericBound pair hQ hQ').1 ε hε

-- The second part at the left endpoint of its range, where the middle quotient is `2`.
example (hQ : IsLStarFundamentalSequence [1, 1] Q) (hQ' : IsLStarFundamentalSequence [3, 3] Q') :
    zeckendorfDeltaStar [1, 1] [3, 3] Q Q' (1 / 4) < 2 := by
  obtain ⟨h, h', -⟩ := constants hQ hQ'
  have := ((zeckendorfDeltaStar_lt_genericBound pair hQ hQ').2 (unit 0) (unit_mem 0).2
    (unit_eval Q' 0).ge).1
  rw [unit_revBar, unit_eval, unit_eval, h, h'] at this
  norm_num at this ⊢
  exact this

-- Below that range the middle quotient can exceed the bound: at `1 / 256` it is `16`.
example : ∃ Q Q' : ℕ → ℝ, IsLStarFundamentalSequence [1, 1] Q ∧
    IsLStarFundamentalSequence [3, 3] Q' ∧ ∃ ε ∈ lStarCollection [3, 3],
      (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' / Real.logb (Q' 0) (Q 0) <
        zeckendorfRealEval Q (zeckendorfRevBar [1, 1] ε) / zeckendorfRealEval Q' ε := by
  obtain ⟨Q, ⟨ha, hm, hb⟩, -⟩ :=
    (existsUnique_lStar_fundamentalSequence [1, 1] (by decide) (by decide)).1
  obtain ⟨Q', ⟨ha', hm', hb'⟩, -⟩ :=
    (existsUnique_lStar_fundamentalSequence [3, 3] (by decide) (by decide)).1
  have hQ : IsLStarFundamentalSequence [1, 1] Q := ⟨ha, hm, hb⟩
  have hQ' : IsLStarFundamentalSequence [3, 3] Q' := ⟨ha', hm', hb'⟩
  obtain ⟨h, h', hB⟩ := constants hQ hQ'
  refine ⟨Q, Q', hQ, hQ', unit 3, (unit_mem 3).2, ?_⟩
  rw [hB, unit_revBar, unit_eval, unit_eval, hQ.eq_pow (by decide) (by decide),
    hQ'.eq_pow (by decide) (by decide), h, h']
  norm_num

end MathlibExtTest.ZeckendorfDeltaStarGenericBound
