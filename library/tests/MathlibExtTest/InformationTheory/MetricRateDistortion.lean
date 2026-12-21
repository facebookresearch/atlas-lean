/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MetricRateDistortion
import Mathlib.Tactic.FinCases

/-! # Distance thresholds and a positive metric rate-distortion lower bound -/

namespace InformationTheory.MetricRateDistortionTests

open Metric Real
open scoped NNReal ENNReal

private noncomputable instance (n : ℕ) : MetricSpace (Fin n) :=
  MetricSpace.induced Fin.val Fin.val_injective inferInstance

-- On {0,1} a closed ball of radius exactly one covers both points. The worst-source rate is zero.
example : (⨆ p : PMF (Fin 2), finiteRateDistortion p nndist 1).toReal = 0 := by
  have h : IsCover 1 (Set.univ : Set (Fin 2)) {0} := by
    intro x _
    refine ⟨0, rfl, ?_⟩
    change edist x (0 : Fin 2) ≤ ↑(1 : ℝ≥0)
    rw [edist_nndist, ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    change dist x.val (0 : ℕ) ≤ 1
    rw [Nat.dist_eq]; fin_cases x <;> norm_num
  have hN : coveringNumber 1 (Set.univ : Set (Fin 2)) = 1 := le_antisymm
    ((IsCover.coveringNumber_le_encard (Set.subset_univ _) h).trans_eq (Set.encard_singleton _))
    (Order.one_le_iff_pos.mpr (coveringNumber_pos_iff.mpr Set.univ_nonempty))
  have hle := (metric_rateDistortion_covering_packing (Fin 2) 1 (by norm_num)
    (c := 1/4) (by norm_num) (by norm_num)).1
  rw [hN] at hle
  exact le_antisymm (by simpa using hle) ENNReal.toReal_nonneg

-- Four integer points at spacing one form a strict packing at radius 1/2. Taking c=1/8
-- in the converse forces at least half a bit at distortion 1/16, without rounding.
example : (1 / 2 : ℝ) ≤ (⨆ p : PMF (Fin 4), finiteRateDistortion p nndist (1/16)).toReal := by
  have hs : IsSeparated ((1/2 : ℝ≥0) : ℝ≥0∞) (Set.univ : Set (Fin 4)) := by
    intro i _ j _ hne
    rw [edist_nndist, ENNReal.coe_lt_coe]
    apply NNReal.coe_lt_coe.mp
    change (1/2 : ℝ) < dist i.val j.val
    rw [Nat.dist_eq]; fin_cases i <;> fin_cases j <;> norm_num at *
  have hM : packingNumber (1/2) (Set.univ : Set (Fin 4)) = 4 := by
    have hc : (Set.univ : Set (Fin 4)).encard = 4 := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
    exact ((packingNumber_le_encard_self _).antisymm (IsSeparated.encard_le_packingNumber (by rfl) hs)).trans hc
  have hle := (metric_rateDistortion_covering_packing (Fin 4) (1/2) (by norm_num)
    (c := 1/8) (by norm_num) (by norm_num)).2.2
  have hlog : logb 2 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow]; norm_num
  rw [hM] at hle
  norm_num [hlog] at hle
  linarith

end InformationTheory.MetricRateDistortionTests
