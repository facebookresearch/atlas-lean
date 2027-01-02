/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PrincipalParts
import Mathlib.Tactic

/-!
# Recovering coordinates in Fourier order

The leading Fourier degrees need not increase with pole order.
Induction on the leading degree recovers each coefficient of a
finite expansion over the coefficient ring. The same argument
applies up to a fixed degree when only a short jet is known.
-/

open UpperHalfPlane Filter PowerSeries Finset
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Topology

namespace MathlibExt.PartitionCongruences

variable {p m n d : ℕ} {S : Subring ℂ} {a : ℂ⟦X⟧} {f : ℍ → ℂ}
  {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}

/-- A monic series over `S` has every coefficient in `S`. -/
public theorem Pivot.integral (h : Pivot S m a) : a ∈ seriesOver S := by
  obtain ⟨_, hi, _, rfl⟩ := h
  exact (shift_mem_seriesOver _).mpr hi

/-- The coefficient at the pivot degree is one. -/
public theorem Pivot.lead (h : Pivot S m a) : coeff m a = 1 := by
  obtain ⟨_, _, hc, rfl⟩ := h
  simp [coeff_X_pow_mul', hc]

/-- All coefficients below the pivot degree vanish. -/
public theorem Pivot.below (h : Pivot S m a) (hn : n < m) : coeff n a = 0 := by
  obtain ⟨_, _, _, rfl⟩ := h
  simp [coeff_X_pow_mul', hn.not_ge]

/-- A finite linear combination of functions with Fourier series has
the corresponding linear combination of Fourier series. -/
public theorem sum_series (s : Finset ℕ) (c : ℕ → ℂ) (h : ∀ i ∈ s, HasQSeries (A i) (F i)) :
    HasQSeries (∑ i ∈ s, C (c i) * A i) (∑ i ∈ s, c i • F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using! HasQSeries.constant 0
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ((h i (mem_insert_self ..)).smul _).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- For a family and any cutoff `d`, if the weighted sums of the
coefficients at each pivot through degree `d` are in `S`, then each
weight at those pivots is in `S`. -/
public theorem Family.recover (h : Family S p F A) {c : ℕ → ℂ}
    (hc : ∀ i ∈ Icc (start p) m, degree p i ≤ d →
      ∑ j ∈ Icc (start p) m, c j * coeff (degree p i) (A j) ∈ S) :
    ∀ i ∈ Icc (start p) m, degree p i ≤ d → c i ∈ S := by
  intro i hi hd
  induction i using (measure (degree p)).wf.induction with
  | h i ih =>
    have hs := hc i hi hd
    rw [← add_sum_erase _ _ hi, (h.basis i (mem_Icc.mp hi).1).pivot.lead, mul_one] at hs
    refine (add_mem_cancel_right ?_).mp hs
    refine sum_mem fun j hj ↦ ?_
    obtain ⟨hj', hj⟩ := mem_erase.mp hj
    have hp := (h.basis j (mem_Icc.mp hj).1).pivot
    rcases lt_or_gt_of_ne (mt (degree_inj (mem_Icc.mp hj).1 (mem_Icc.mp hi).1) hj') with hl | hl
    · exact mul_mem (ih j hl hj (hl.le.trans hd)) (mem_seriesOver.mp hp.integral _)
    · rw [hp.below hl, mul_zero]
      exact zero_mem _

/-- For a prime-level family, a level function with Fourier series
over `S` of zero constant term and with principal part bound `(d,m)`
has coordinates over `S`. Each coordinate times `p^d` is also divisible
over `S` by the denominator power at its index. The expansion holds
both as functions and coefficient by coefficient. -/
public theorem Family.coordinates [Fact p.Prime] (h : Family S p F A)
    (hl : Level p f) (ha : HasQSeries a f) (ia : a ∈ seriesOver S)
    (ca : constantCoeff a = 0) (hb : Principal S p d m f) :
    ∃ c : ℕ → ℂ, f = ∑ n ∈ Icc (start p) m, c n • F n ∧
      (∀ k, coeff k a = ∑ n ∈ Icc (start p) m, c n * coeff k (A n)) ∧
      ∀ n ∈ Icc (start p) m, c n ∈ S ∧
        ∃ r ∈ S, (p : ℂ) ^ d * c n = (p : ℂ) ^ cost p n * r := by
  obtain ⟨c, hc, hh⟩ := h.descend hl (ca ▸ ha.limit) hb
  have he (k : ℕ) : coeff k a = ∑ n ∈ Icc (start p) m, c n * coeff k (A n) := by
    rw [hc] at ha
    rw [ha.unique (sum_series _ c (fun i hi ↦ (h.basis i (mem_Icc.mp hi).1).fourier))]
    simp only [map_sum, coeff_C_mul]
  refine ⟨c, hc, he, fun i hi ↦ ⟨h.recover (d := degree p i) ?_ i hi le_rfl, hh _ hi⟩⟩
  intro j _ _
  rw [← he]
  exact mem_seriesOver.mp ia _

/-- At prime level, products of family members at two allowed positive
indices have coordinates in `S` through the sum of their pole orders. -/
public theorem Family.product [Fact p.Prime] (h : Family S p F A)
    (hm : start p ≤ m) (hn : start p ≤ n) :
    ∃ c : ℕ → ℂ, F m * F n = ∑ i ∈ Icc (start p) (m + n), c i • F i ∧
      ∀ i ∈ Icc (start p) (m + n), c i ∈ S := by
  have hf := (h.basis m hm).mul (h.basis n hn)
  have hz := tendsto_nhds_unique hf.fourier.limit (hf.limit (by have := degree_pos hm; omega))
  obtain ⟨c, hc, _, hi⟩ := h.coordinates hf.level hf.fourier hf.pivot.integral hz hf.principal
  exact ⟨c, hc, fun i h ↦ (hi i h).1⟩

end MathlibExt.PartitionCongruences
