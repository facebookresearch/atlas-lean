/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.FloquetEigenvalueConvexity
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open WantedExt.Biology.FloquetEigenvalueConvexityWanted MeasureTheory Set

private def constantRates (d b : ℝ) : Coefficients 1 := ⟨fun _ _ _ => d, fun _ _ _ _ => b⟩

-- Distinct death and birth rates test both endpoints, including the factor 0 ^ 0.
example : interpolate 0 (constantRates 3 0) (constantRates 5 7) = constantRates 5 7 ∧
    interpolate 1 (constantRates 3 0) (constantRates 5 7) = constantRates 3 0 := by
  constructor <;> simp [interpolate, constantRates]

-- A birth rate that vanishes on half the period has zero geometric mean, not exp(mean log).
example : geometricMean 1 (fun t => if t ≤ 1 / 2 then 0 else 1) = 0 := by
  classical
  have hz : ¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      0 < (if t ≤ 1 / 2 then (0 : ℝ) else 1) := by
    intro h
    have hs : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
    have h' := ae_mono (Measure.restrict_mono_set volume hs) h
    have hm : volume (Icc (0 : ℝ) (1 / 2)) ≠ 0 := by norm_num [Real.volume_Icc]
    have hn : NeZero (volume.restrict (Icc (0 : ℝ) (1 / 2))) := ⟨mt Measure.restrict_eq_zero.mp hm⟩
    obtain ⟨t, ht, hpos⟩ := (ae_restrict_mem measurableSet_Icc |>.and h').exists
    have ht' : t ≤ 1 / 2 := ht.2
    simp only [ht', ↓reduceIte, lt_self_iff_false] at hpos
  simp only [geometricMean, hz, false_and, ite_false]

-- This adjoint has a corner at age zero. Its right derivative balances the positive birth term.
example (T : ℝ) : IsAdjointSubeigenfunction T
    (⟨fun _ _ _ => 0, fun _ _ _ x => Real.exp (-x)⟩ : Coefficients 1) 0
    (fun _ _ x => Real.exp (-(max x 0))) := by
  refine ⟨fun _ => ?_, fun _ _ _ _ => rfl, ?_⟩
  · exact contDiff_snd.neg.exp.contDiffOn.congr (fun p hp => by simp [max_eq_left hp.2])
  · intro i t x hx
    have hd : HasDerivWithinAt (fun y : ℝ => Real.exp (-(max y 0)))
        (Real.exp (-x) * -1) (Ici 0) x :=
      ((hasDerivAt_id x).neg.exp.hasDerivWithinAt).congr_of_mem
        (fun y hy => by simp [max_eq_left hy]) hx
    refine ⟨Real.exp_pos _, differentiableAt_const _, hd.differentiableWithinAt, ?_⟩
    simp [hd.derivWithin (uniqueDiffOn_Ici 0 x hx)]

-- With birth at least one, a level below -d forces a positive adjoint to drop by
-- at least its minimum newborn value over a characteristic of length one.
private lemma constantRates_finite (d b : ℝ) (hb : 1 ≤ b) :
    FiniteFloquetValue 1 (constantRates d b) := by
  constructor
  · refine ⟨b - d, fun _ _ _ => 1, fun _ => contDiffOn_const, fun _ _ _ _ => rfl, ?_⟩
    intro i t x hx
    refine ⟨zero_lt_one, differentiableAt_const _, differentiableWithinAt_const _, ?_⟩
    simp [constantRates]
  refine ⟨-d, ?_⟩
  rintro μ ⟨φ, hs, hp, hd⟩
  by_contra! hμ
  let f (t : ℝ) := φ 0 t 0
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hd 0 t 0 le_rfl).2.1.continuousAt)
  have hk : IsCompact (range f) := by
    rw [← (hp 0 0 le_rfl).image_Icc zero_lt_one 0]
    exact isCompact_Icc.image hf
  obtain ⟨_, ⟨⟨a, rfl⟩, hmin⟩⟩ := hk.exists_isLeast (range_nonempty f)
  let g (x : ℝ) := φ 0 (a + x) x
  let slope (x : ℝ) := deriv (fun t => φ 0 t x) (a + x) + derivWithin (φ 0 (a + x)) (Ici 0) x
  have hgc : ContinuousOn g (Icc 0 1) := (hs 0).continuousOn.comp
    (f := fun x => (a + x, x)) (by fun_prop) (fun _ hx => ⟨trivial, hx.1⟩)
  have hgd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt g (slope x) x := by
    have h := ((hs 0).differentiableOn_one (a + x, x) ⟨trivial, hx.1.le⟩).differentiableAt
      (prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hx.1)) |>.hasFDerivAt
    have ht := (h.comp_hasDerivAt (f := fun t : ℝ => (t, x)) (a + x)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ x))).deriv
    have ha := (h.comp_hasDerivAt (f := fun y : ℝ => (a + x, y)) x
      ((hasDerivAt_const _ (a + x)).prodMk (hasDerivAt_id _))).deriv
    have hg := h.comp_hasDerivAt (f := fun y : ℝ => (a + y, y)) x
      (((hasDerivAt_id x).const_add a).prodMk (hasDerivAt_id x))
    unfold slope
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)]
    change deriv (fun t => φ 0 t x) (a + x) = _ at ht
    change deriv (φ 0 (a + x)) x = _ at ha
    rw [ht, ha, ← map_add]
    simpa only [g, Function.comp_def, Prod.mk_add_mk, add_zero, zero_add] using hg
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g slope zero_lt_one hgc hgd
  obtain ⟨hpos, _, _, hbound⟩ := hd 0 (a + x) x hx.1.le
  simp only [constantRates, Fin.sum_univ_one] at hbound
  simp only [g, slope, sub_zero, div_one, add_zero] at he
  have hborn : φ 0 a 0 ≤ φ 0 (a + x) 0 := hmin (mem_range_self (a + x))
  linarith only [he, hbound, hborn, (hd 0 (a + 1) 1 zero_le_one).1,
    mul_le_mul_of_nonneg_right hb (hd 0 (a + x) 0 le_rfl).1.le,
    mul_nonpos_of_nonpos_of_nonneg (show d + μ ≤ 0 by linarith) hpos.le]

-- The midpoint of deaths 2 and 4 is 3; the geometric midpoint of births 1 and 9 is 3, not 5.
example : floquetEigenvalue 1 (constantRates 3 3) ≤
    (floquetEigenvalue 1 (constantRates 2 1) + floquetEigenvalue 1 (constantRates 4 9)) / 2 := by
  have hr (d b : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ b) : IsPeriodicNonnegative 1 (constantRates d b) :=
    ⟨fun _ _ _ => ⟨fun _ => hd, fun _ => rfl⟩, fun _ _ _ _ => ⟨fun _ => hb, fun _ => rfl⟩⟩
  have hm : interpolate (1 / 2) (constantRates 2 1) (constantRates 4 9) = constantRates 3 3 := by
    norm_num [interpolate, constantRates, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have h := (floquet_eigenvalue_convex_and_averaged 1 Nat.zero_lt_one 1 zero_lt_one).1
    _ _ (hr 2 1 (by norm_num) (by norm_num)) (hr 4 9 (by norm_num) (by norm_num))
    (constantRates_finite _ _ le_rfl) (constantRates_finite _ _ (by norm_num)) (1 / 2)
    (by constructor <;> norm_num) (hm ▸ constantRates_finite _ _ (by norm_num))
  rw [hm] at h
  linarith
