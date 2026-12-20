/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.NetworkCalculusSubadditive

/-!
# Tests for the sub-additive closure of network-calculus curves

* The zero curve is good, so it equals its convolution with itself and its sub-additive closure.
* The curve equal to `1` from time zero on is sub-additive but not good: its convolution with
  itself is `2` at time zero, and its closure is `0` there.
* The first convolution power of a curve is the curve, and the curve `ε` of `subadditiveClosure`
  equals its convolution with itself.
-/

namespace Cslib.Algorithms.Networking.NetworkCalculus

open scoped NNReal ENNReal
open ExtendedCurve

-- The zero curve.
private noncomputable def zeroCurve : ExtendedCurve := ofNNReal (fun _ => 0) monotone_const

-- The curve equal to `1` from time zero on.
private noncomputable def oneCurve : ExtendedCurve := ofNNReal (fun _ => 1) monotone_const

private theorem zeroCurve_apply (t : ℝ) : zeroCurve t = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · exact zeroCurve.zero_of_neg ht
  · exact (ofNNReal_apply (fun _ => (0 : ℝ≥0)) monotone_const ⟨t, ht⟩).trans (by simp)

private theorem oneCurve_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) : oneCurve t = 1 :=
  (ofNNReal_apply (fun _ => (1 : ℝ≥0)) monotone_const ⟨t, ht⟩).trans (by simp)

private theorem zeroCurve_isGood : subadditiveClosure.1.2.2.2 zeroCurve := by
  obtain ⟨hsub, -, -, -, -, hgood, -⟩ := subadditiveClosure.2
  refine (hgood zeroCurve).2 ⟨(hsub zeroCurve).2 fun s t _ _ => ?_, zeroCurve_apply 0⟩
  simp [zeroCurve_apply]

example : zeroCurve.conv zeroCurve = zeroCurve := by
  obtain ⟨-, -, -, -, -, -, hconv, -⟩ := subadditiveClosure.2
  exact ((hconv zeroCurve).1 zeroCurve_isGood).2

example : zeroCurve = subadditiveClosure.1.2.2.1 zeroCurve := by
  obtain ⟨-, -, -, -, -, -, -, hcl, -⟩ := subadditiveClosure.2
  exact (hcl zeroCurve).1 zeroCurve_isGood

example : subadditiveClosure.1.1 oneCurve := by
  obtain ⟨hsub, -⟩ := subadditiveClosure.2
  refine (hsub oneCurve).2 fun s t hs ht => ?_
  rw [oneCurve_apply_of_nonneg (add_nonneg ht hs), oneCurve_apply_of_nonneg ht,
    oneCurve_apply_of_nonneg hs]
  exact le_add_self

example : ¬ subadditiveClosure.1.2.2.2 oneCurve := fun h => by
  obtain ⟨-, -, -, -, -, hgood, -⟩ := subadditiveClosure.2
  have h0 := ((hgood oneCurve).1 h).2
  rw [oneCurve_apply_of_nonneg le_rfl] at h0
  exact one_ne_zero h0

example : oneCurve.conv oneCurve 0 = 2 := by
  rw [conv_zero, oneCurve_apply_of_nonneg le_rfl]
  norm_num

example : subadditiveClosure.1.2.2.1 oneCurve 0 = 0 := by
  obtain ⟨-, hzero, -, -, hclosure, -⟩ := subadditiveClosure.2
  rw [hclosure]
  refine le_antisymm (iInf_le_of_le 0 ?_) zero_le
  rw [hzero]
  simp

example : subadditiveClosure.1.2.1 oneCurve 1 = oneCurve := by
  obtain ⟨-, -, -, hpow, -⟩ := subadditiveClosure.2
  exact (hpow oneCurve).1

example : ∃ e : ExtendedCurve, (∀ t, e t = if t < 0 then 0 else ⊤) ∧ e.conv e = e := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨e, he⟩, hfacts⟩ := subadditiveClosure.2
  exact ⟨e, he, (hfacts e he).1⟩

end Cslib.Algorithms.Networking.NetworkCalculus
