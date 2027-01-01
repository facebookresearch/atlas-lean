/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.StatisticalGenetics.AssociationTests.CollapsingAmplification

/-!
# Tests for collapsing amplification and the EM with an internal list

Instantiates the parts of `collapsing_amplifies`: a population with only the ancestral haplotype
collapses to it with probability one, a haplotype is never captured by zero draws, a strict
amplification and a strict decrease of the ancestral mass hold under their hypotheses, and the
list operations and the EM update behave as defined.
-/

namespace DomainsTest.Biology.CollapsingAmplification

open Domains.Biology.StatisticalGenetics.CollapsingAmplification
open WantedExt.Biology.CollapsedHaplotypeMLEWanted

/-- With only the ancestral haplotype in the population, pools collapse to it surely. -/
example (L k : ℕ) :
    (collapsedLaw k (PMF.pure (fun _ : Fin L => false)) fun _ => false).toReal = 1 := by
  rw [(collapsing_amplifies k (PMF.pure fun _ : Fin L => false)).2.2.1]
  simp

/-- No haplotype is captured by zero draws. -/
example (L : ℕ) (q : PMF (Haplotype L)) (y : Haplotype L) :
    ((independentDraws q 0).toOuterMeasure {zs | ∃ i, zs i = y}).toReal = 0 := by
  rw [(collapsing_amplifies 1 q).2.2.2.2.1 q 0 y]
  simp

/-- A haplotype with probability `1` is captured by one draw. -/
example (L : ℕ) (y : Haplotype L) :
    ((independentDraws (PMF.pure y) 1).toOuterMeasure {zs | ∃ i, zs i = y}).toReal = 1 := by
  rw [(collapsing_amplifies 1 (PMF.pure y)).2.2.2.2.1 (PMF.pure y) 1 y]
  simp

/-- Amplification for pairs of haplotypes (`k = 1`): the threshold is `1/2`. -/
example (L : ℕ) (f : PMF (Haplotype L)) (y : Haplotype L) (hy : y ≠ fun _ => false)
    (hfy : 0 < (f y).toReal) (h0 : 1 / 2 < (f fun _ => false).toReal) :
    (f y).toReal < (collapsedLaw 1 f y).toReal :=
  (collapsing_amplifies 1 f).2.1 le_rfl y hy hfy (by norm_num; linarith)

/-- The ancestral mass strictly decreases when it is strictly between `0` and `1`. -/
example (L : ℕ) (f : PMF (Haplotype L)) (h0 : 0 < (f fun _ => false).toReal)
    (h1 : (f fun _ => false).toReal < 1) :
    (collapsedLaw 2 f fun _ => false).toReal < (f fun _ => false).toReal :=
  (collapsing_amplifies 2 f).2.2.2.1 (by norm_num) h0 h1

/-- Every single-variant haplotype is on the internal list. -/
example (L n : ℕ) (z : Fin n → Haplotype L) (l : Fin L) :
    (fun l' => decide (l' = l)) ∈ internalList z := by
  simp [internalList]

/-- Every collapsed vector of the sample is on the internal list. -/
example (L n : ℕ) (z : Fin n → Haplotype L) (i : Fin n) : z i ∈ internalList z := by
  simp [internalList]

/-- Trimming keeps exactly the listed haplotypes at or above the threshold. -/
example (L : ℕ) (R : Finset (Haplotype L)) (f : Haplotype L → ℝ) (τ : ℝ) (y : Haplotype L) :
    y ∈ trimList R f τ ↔ y ∈ R ∧ τ ≤ f y := by
  simp [trimList]

/-- The EM update gives no weight to a haplotype off the list. -/
example (L : ℕ) (R : Finset (Haplotype L)) {n : ℕ} (t : Fin n → Fin L → ℕ)
    (f : Haplotype L → ℝ) (y : Haplotype L) (hy : y ∉ R) : emUpdate R 1 t f y = 0 := by
  have h : ∀ i, (Fintype.piFinset fun _ : Fin (2 * 1) => R).filter
      (fun ys => ys 0 = y ∧ poolTotals 1 ys = t i) = ∅ := fun i => by
    ext ys
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty, iff_false, not_and]
    intro hR h0
    exact absurd (h0 ▸ hR 0) hy
  simp [emUpdate, h]

/-- One EM iteration with trimming keeps only listed haplotypes. -/
example (L : ℕ) {n : ℕ} (t : Fin n → Fin L → ℕ) (τ : ℝ) (R : Finset (Haplotype L))
    (f : Haplotype L → ℝ) : (emListStep 1 t τ (R, f)).1 ⊆ R := by
  simp [emListStep, trimList]

end DomainsTest.Biology.CollapsingAmplification
