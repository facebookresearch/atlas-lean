/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigFolding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The positive-frequency Kramers–Kronig kernels

Parity gives the positive-frequency kernels, with a separate argument at zero.

## i. Overview

At a nonzero frequency, fold the full-line relations at its absolute value.
Even and odd parity produce different numerators. At zero the excluded window
touches the endpoint, so the two full-line segments agree by reflection.

## ii. Key results

* `zero_value` gives the joint improper limit at zero.
* `half_odd` handles the absorption numerator at every frequency.
* `half_even` handles the dispersion numerator at every nonzero frequency.

## iii. Table of contents

* A. The endpoint
* B. Signed frequencies

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
* [University of Washington, *Lecture 20: Kramer-Kronig Relations*
  (Chemistry 553, Spring 2011, p. 2, (20.7))][washington2011kk].
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

variable {f : ℝ → ℝ} {y : ℝ}

/-! ## A. The endpoint -/

/-- At zero, reflection of an odd trace gives twice the positive integral. -/
public lemma zero_value (ho : ∀ x, f (-x) = -f x)
    (h : Tendsto (fullPV f 0) cutoffs (𝓝 y)) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in Icc p.1 p.2, f x / x) cutoffs (𝓝 (y / 2)) := by
  refine (h.div_const 2).congr' ?_
  filter_upwards [eventual_cutoffs zero_lt_one 1] with p hp
  have hle := (hp.1.2.trans hp.2).le
  have hm := intervalIntegral.integral_comp_neg (a := p.1) (b := p.2) (fun x => f x / x)
  simp only [ho, neg_div_neg_eq] at hm
  simp only [fullPV, zero_sub, zero_add, sub_zero, ← hm, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle]
  ring

/-- The half-line kernel at zero reduces to `f x / x` on the positive segment. -/
private lemma zero_half (ho : ∀ x, f (-x) = -f x)
    (h : Tendsto (fullPV f 0) cutoffs (𝓝 y)) :
    Tendsto (halfPV (fun x => x * f x / (x ^ 2 - 0 ^ 2)) 0) cutoffs (𝓝 (y / 2)) := by
  refine (zero_value ho h).congr' ?_
  filter_upwards [eventual_cutoffs zero_lt_one 1] with p hp
  have hε := hp.1.1
  have he : Icc 0 p.2 \ Ioo (-p.1) p.1 = Icc p.1 p.2 := by
    ext x
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨hx, hR⟩, hn⟩
      exact ⟨le_of_not_gt (fun hlt => hn ⟨by linarith, hlt⟩), hR⟩
    · rintro ⟨hx, hR⟩
      exact ⟨⟨hε.le.trans hx, hR⟩, fun h' => (not_lt.mpr hx) h'.2⟩
  simp only [halfPV, abs_zero, zero_sub, zero_add, he, zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hx' := (hε.trans_le hx.1).ne'
  field_simp

/-! ## B. Signed frequencies -/

/-- The odd trace gives the numerator `x f(x)`. Only its full-line value at `|ω|` is needed. -/
public lemma half_odd (hf : Continuous f) (ho : ∀ x, f (-x) = -f x) (ω : ℝ)
    (h : Tendsto (fullPV f |ω|) cutoffs (𝓝 y)) :
    Tendsto (halfPV (fun x => x * f x / (x ^ 2 - ω ^ 2)) ω) cutoffs (𝓝 (y / 2)) := by
  by_cases hω : ω = 0
  · subst ω
    rw [abs_zero] at h
    exact zero_half ho h
  have hw := abs_pos.mpr hω
  have hp := fold_limit (g := fun x => x * f x / (x ^ 2 - ω ^ 2))
    hf hw (two_ne_zero : (2 : ℝ) ≠ 0) (by
      intro x hx hx'
      have h₁ := sub_ne_zero.mpr hx'
      have h₂ := (add_pos_of_nonneg_of_pos hx hw).ne'
      rw [ho x, show -x - |ω| = -(x + |ω|) by ring, neg_div_neg_eq,
        ← sq_abs ω, sq_sub_sq]
      field_simp
      ring) h
  unfold halfPV at hp ⊢
  simpa only [abs_abs] using hp

/-- The even trace gives the numerator `f(x)` and the additional divisor `|ω|`. -/
public lemma half_even (hf : Continuous f) (he : ∀ x, f (-x) = f x) (hω : ω ≠ 0)
    (h : Tendsto (fullPV f |ω|) cutoffs (𝓝 y)) :
    Tendsto (halfPV (fun x => f x / (x ^ 2 - ω ^ 2)) ω) cutoffs (𝓝 (y / (2 * |ω|))) := by
  have hw := abs_pos.mpr hω
  have hp := fold_limit (g := fun x => f x / (x ^ 2 - ω ^ 2))
    hf hw (mul_ne_zero two_ne_zero hw.ne') (by
      intro x hx hx'
      have h₁ := sub_ne_zero.mpr hx'
      have h₂ := (add_pos_of_nonneg_of_pos hx hw).ne'
      rw [he x, show -x - |ω| = -(x + |ω|) by ring, div_neg_eq_neg_div,
        ← sq_abs ω, sq_sub_sq]
      field_simp
      ring) h
  unfold halfPV at hp ⊢
  simpa only [abs_abs] using hp

end Electromagnetism.KramersKronig
