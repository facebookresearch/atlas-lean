/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarDecoderPosterior

open InformationTheory InformationTheory.PolarTransform
open scoped ENNReal

private noncomputable def coin (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then t else 1 - t)) (by
    rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add h₀ (sub_nonneg.mpr h₁)]; simp)

private noncomputable abbrev P := coin (1 / 4) (by norm_num) (by norm_num)
private noncomputable abbrev Q := coin (1 / 3) (by norm_num) (by norm_num)

-- Biases 1 / 4 and 1 / 3 produce an XOR of bias 5 / 12. Observing equality or inequality gives
-- posterior probability 1 / 7 or 3 / 5, respectively, for the second bit.
private theorem unequal_updates : let J := (prodJoint P Q).map polarBits
    let u := J.map Prod.fst
    (u true).toReal = 5 / 12 ∧ ∃ (h₀ : u false ≠ 0) (h₁ : u true ≠ 0),
      (secondGiven J false h₀ true).toReal = 1 / 7 ∧
        (secondGiven J true h₁ true).toReal = 3 / 5 := by
  intro J u
  obtain ⟨ht, hf, hpost⟩ := polarBits_bias_updates P Q
  have pt : (P true).toReal = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have qt : (Q true).toReal = 1 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have fc (w : PMF Bool) : 1 - w true ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have htrue : (u true).toReal = 5 / 12 := by
    rw [ht, ENNReal.toReal_add (ENNReal.mul_ne_top (P.apply_ne_top _) (fc Q))
      (ENNReal.mul_ne_top (fc P) (Q.apply_ne_top _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (P.coe_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (Q.coe_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one, pt, qt]
    norm_num
  have hfalse : (u false).toReal = 7 / 12 := by
    rw [hf, ENNReal.toReal_add (ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _))
      (ENNReal.mul_ne_top (fc P) (fc Q))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (P.coe_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (Q.coe_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one, pt, qt]
    norm_num
  have h₀ : u false ≠ 0 := fun hz ↦ by rw [hz, ENNReal.toReal_zero] at hfalse; norm_num at hfalse
  have h₁ : u true ≠ 0 := fun hz ↦ by rw [hz, ENNReal.toReal_zero] at htrue; norm_num at htrue
  refine ⟨htrue, h₀, h₁, ?_, ?_⟩
  · rw [hpost false h₀, ENNReal.toReal_div]
    change (P true * Q true).toReal / (u false).toReal = _
    rw [ENNReal.toReal_mul, pt, qt, hfalse]; norm_num
  · rw [hpost true h₁, ENNReal.toReal_div]
    change ((1 - P true) * Q true).toReal / (u true).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (P.coe_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_one, pt, qt, htrue]; norm_num

-- On two non-identical pairs, add the deterministic input (0,1) at coordinate true.
-- After the XOR word (0,1), the posterior joint mass at the all-ones word is 1/7.
example : let p (i : Bool) := if i then PMF.pure false else P
    let q (i : Bool) := if i then PMF.pure true else Q
    let J := splitSource p q
    ∃ h : (J.map Prod.fst) id ≠ 0,
      (secondGiven J id h (fun _ ↦ true)).toReal = 1 / 7 := by
  intro p q J
  obtain ⟨_, h₀, _, hb₀, _⟩ := unequal_updates
  let j := (prodJoint (PMF.pure false) (PMF.pure true)).map polarBits
  have hj : (j.map Prod.fst) true = 1 := by
    rw [(polarBits_bias_updates (PMF.pure false) (PMF.pure true)).1]
    simp [PMF.pure_apply]
  have hn : (J.map Prod.fst) id ≠ 0 := by
    change ((splitSource p q).map Prod.fst) id ≠ 0
    rw [splitSource_fst]
    change (∏ i, (((prodJoint (p i) (q i)).map polarBits).map Prod.fst) (id i)) ≠ 0
    rw [Fintype.prod_bool]
    change (j.map Prod.fst) true * _ ≠ 0
    rw [hj, one_mul]; exact h₀
  obtain ⟨hi, hword⟩ := splitSource_secondGiven p q id hn
  refine ⟨hn, ?_⟩
  change (secondGiven (splitSource p q) id hn _).toReal = _
  rw [hword]
  simp only [bitWordLaw, PolarResidue.productLaw, PMF.ofFintype_apply, Fintype.prod_bool,
    ENNReal.toReal_mul]
  have hdet := (polarBits_bias_updates (PMF.pure false) (PMF.pure true)).2.2 true (hi true)
  change secondGiven j true _ true = _ / (j.map Prod.fst) true at hdet
  rw [hj] at hdet
  simp [PMF.pure_apply] at hdet
  change (secondGiven j true _ true).toReal * _ = _
  rw [hdet, ENNReal.toReal_one, one_mul]
  exact hb₀

-- A pair of deterministic zeros cannot give an XOR of one. No posterior is claimed there.
example :
    (((prodJoint (PMF.pure false) (PMF.pure false)).map polarBits).map Prod.fst) true = 0 := by
  rw [(polarBits_bias_updates (PMF.pure false) (PMF.pure false)).1]
  simp [PMF.pure_apply]
