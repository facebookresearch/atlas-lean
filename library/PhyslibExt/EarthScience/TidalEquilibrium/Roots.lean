/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orbital angular momenta at tidal equilibrium

The scalar equation has zero, one or two positive solutions according to the total momentum.

## i. Overview

Write `J` for orbital angular momentum and `l` for total angular momentum. The spin
term `C h³ / J³` is positive, so every root lies in `(0, l)`. Clearing the denominator
gives a polynomial level set on this interval. The polynomial vanishes at both ends,
increases up to `3l/4` and then decreases. This avoids division at the origin.

## ii. Key results

- `orbitalRoots_finite` establishes finiteness by identifying the solution set.
- `orbitalRoots_ncard` counts the distinct roots, including one at the critical momentum.

## iii. Table of contents

- A. Counting the points of a level set
- B. The critical angular momentum
- C. The orbital equation

## iv. References

- Mathlib, `Analysis.Calculus.Deriv.MeanValue`, `strictMonoOn_of_deriv_pos`
  and `strictAntiOn_of_deriv_neg`.
- Mathlib, `Topology.Order.IntermediateValue`, `intermediate_value_Ioo`
  and `intermediate_value_Ioo'`.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Set

/-! ## A. Counting the points of a level set -/

private lemma ncard_of_peak {f : ℝ → ℝ} {d l b : ℝ} (hd : 0 < d) (hdl : d < l)
    (h₀ : f 0 < b) (hl : f l < b) (hc : Continuous f)
    (hu : StrictMonoOn f (Icc 0 d)) (hv : StrictAntiOn f (Icc d l)) :
    {x | x ∈ Ioo 0 l ∧ f x = b}.Finite ∧
    {x | x ∈ Ioo 0 l ∧ f x = b}.ncard =
      if f d < b then 0 else if f d = b then 1 else 2 := by
  have hmax {x : ℝ} (hx : x ∈ Ioo 0 l) (hne : x ≠ d) : f x < f d := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hu ⟨hx.1.le, h.le⟩ ⟨hd.le, le_rfl⟩ h
    · exact hv ⟨le_rfl, hdl.le⟩ ⟨h.le, hx.2.le⟩ h
  split_ifs with hlt heq
  · have hempty : {x | x ∈ Ioo 0 l ∧ f x = b} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx, he⟩
      by_cases hxd : x = d
      · exact hlt.ne (hxd ▸ he)
      · exact ((hmax hx hxd).trans hlt).ne he
    rw [hempty]
    exact ⟨finite_empty, ncard_empty ℝ⟩
  · have hone : {x | x ∈ Ioo 0 l ∧ f x = b} = {d} := by
      ext x
      rw [mem_singleton_iff]
      constructor
      · rintro ⟨hx, he⟩
        by_contra hne
        exact (hmax hx hne).ne (he.trans heq.symm)
      · rintro rfl
        exact ⟨⟨hd, hdl⟩, heq⟩
    rw [hone]
    exact ⟨finite_singleton d, ncard_singleton d⟩
  · have hgt : b < f d := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hd.le hc.continuousOn
      (show b ∈ Ioo (f 0) (f d) from ⟨h₀, hgt⟩)
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' hdl.le hc.continuousOn
      (show b ∈ Ioo (f l) (f d) from ⟨hl, hgt⟩)
    have hpair : {z | z ∈ Ioo 0 l ∧ f z = b} = {x, y} := by
      ext z
      rw [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hz, hfz⟩
        rcases le_total z d with h | h
        · exact Or.inl (hu.injOn ⟨hz.1.le, h⟩ ⟨hx.1.le, hx.2.le⟩ (hfz.trans hfx.symm))
        · exact Or.inr (hv.injOn ⟨h, hz.2.le⟩ ⟨hy.1.le, hy.2.le⟩ (hfz.trans hfy.symm))
      · rintro (rfl | rfl)
        · exact ⟨⟨hx.1, hx.2.trans hdl⟩, hfx⟩
        · exact ⟨⟨hd.trans hy.1, hy.2⟩, hfy⟩
    rw [hpair]
    exact ⟨(finite_singleton y).insert x, ncard_pair (hx.2.trans hy.1).ne⟩

/-! ## B. The critical angular momentum -/

private lemma quartic_levels {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    {J | J ∈ Ioo 0 l ∧ J ^ 3 * (l - J) = b}.Finite ∧
    {J | J ∈ Ioo 0 l ∧ J ^ 3 * (l - J) = b}.ncard =
      if l < 4 * (b / 27) ^ ((1 : ℝ) / 4) then 0
      else if l = 4 * (b / 27) ^ ((1 : ℝ) / 4) then 1 else 2 := by
  let f (J : ℝ) := J ^ 3 * (l - J)
  let d := 3 * l / 4
  have hd : 0 < d := by unfold d; positivity
  have hdl : d < l := by unfold d; linarith
  have df (x : ℝ) : HasDerivAt f (x ^ 2 * (3 * l - 4 * x)) x := by
    have h := hasDerivAt_id' x
    apply ((h.fun_pow 3).mul (h.const_sub l)).congr_deriv
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have hu : StrictMonoOn f (Icc 0 d) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(df x).deriv]
    exact mul_pos (pow_pos hx.1 _) (by linarith only [show x < 3 * l / 4 from hx.2])
  have hv : StrictAntiOn f (Icc d l) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(df x).deriv]
    exact mul_neg_of_pos_of_neg (pow_pos (hd.trans hx.1) _)
      (by linarith only [show 3 * l / 4 < x from hx.1])
  have hpeak : f d = 27 / 256 * l ^ 4 := by unfold f d; ring
  let t := 4 * (b / 27) ^ ((1 : ℝ) / 4)
  have ht : 0 < t := by unfold t; positivity
  have hb' : b = 27 / 256 * t ^ 4 := by
    have hpow : ((b / 27) ^ ((1 : ℝ) / 4)) ^ 4 = b / 27 := by
      simpa only [Nat.cast_ofNat, one_div] using
        Real.rpow_inv_natCast_pow (x := b / 27) (n := 4) (by positivity) (by decide)
    unfold t
    rw [mul_pow, hpow]
    ring
  have hk : (0 : ℝ) < 27 / 256 := by norm_num
  have hlt : f d < b ↔ l < t := by
    rw [hpeak, hb', mul_lt_mul_iff_right₀ hk, pow_lt_pow_iff_left₀ hl.le ht.le (by decide)]
  have heq : f d = b ↔ l = t := by
    rw [hpeak, hb', mul_right_inj' hk.ne', pow_left_inj₀ hl.le ht.le (by decide)]
  have count := ncard_of_peak (b := b) hd hdl (by simpa [f] using hb)
    (by simpa [f] using hb) hc hu hv
  simpa only [hlt, heq] using count

/-! ## C. The orbital equation -/

private lemma orbitalRoots_finite_ncard (C h l : ℝ) (hC : 0 < C) (hh : 0 < h) (hl : 0 < l) :
    {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l}.Finite ∧
    {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l}.ncard =
      if l < 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 0
      else if l = 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 1 else 2 := by
  have roots : {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l} =
      {J | J ∈ Ioo 0 l ∧ J ^ 3 * (l - J) = C * h ^ 3} := by
    ext J
    by_cases hJ : 0 < J
    · simp only [mem_ofPred_eq, mem_Ioo, hJ, true_and]
      have he : J + C * (h ^ 3 / J ^ 3) = l ↔ J ^ 3 * (l - J) = C * h ^ 3 := by
        rw [← mul_div_assoc, ← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero 3 hJ.ne'),
          mul_comm (l - J), eq_comm]
      constructor
      · intro e
        exact ⟨by rw [← e]; exact lt_add_of_pos_right _ (by positivity), he.mp e⟩
      · exact fun e => he.mpr e.2
    · simp [hJ]
  rw [roots]
  exact quartic_levels hl (mul_pos hC (pow_pos hh _))

/-- For positive total moment of inertia `C`, orbital coefficient `h` and total angular
momentum `l`, there are only finitely many positive `J` with `J + C h³ / J³ = l`.
Consequently, a cardinality of zero implies that the solution set is empty. -/
public lemma orbitalRoots_finite (C h l : ℝ) (hC : 0 < C) (hh : 0 < h) (hl : 0 < l) :
    {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l}.Finite :=
  (orbitalRoots_finite_ncard C h l hC hh hl).1

/-- For positive total moment of inertia `C`, orbital coefficient `h` and total angular
momentum `l`, count the distinct positive orbital momenta `J` with spin contribution
`C h³ / J³`. The critical value `4 (C h³ / 27)^(1/4)` separates the cases of no roots
and two roots. There is one root at equality. -/
public lemma orbitalRoots_ncard (C h l : ℝ) (hC : 0 < C) (hh : 0 < h) (hl : 0 < l) :
    {J : ℝ | 0 < J ∧ J + C * (h ^ 3 / J ^ 3) = l}.ncard =
      if l < 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 0
      else if l = 4 * (C * h ^ 3 / 27) ^ ((1 : ℝ) / 4) then 1 else 2 :=
  (orbitalRoots_finite_ncard C h l hC hh hl).2

end PhyslibExt.EarthScience.TidalEquilibrium
