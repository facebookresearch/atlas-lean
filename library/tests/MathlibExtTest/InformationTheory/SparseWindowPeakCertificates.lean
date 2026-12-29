/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SparseWindowPeakCertificates
import Mathlib.Tactic

/-! # Disjoint demand certificates for sparse window peaks

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, published December
2012 version, §5.1, Definition 5.2, p. 133. Vadhan discusses corruption and recovery at indexed
symbols. Sparse realization from peak-only reports and its disjoint lower certificate are local. -/

namespace SparseWindowPeakCertificatesTest
open Finset MathlibExt.InformationTheory.SparseWindowPeakCertificates

-- A lower central report disconnects the peak sites of the outer interval.
example : eligible ({0,1} : Finset ℕ) (fun i ↦ if i=0 then 0 else 2)
    (fun i ↦ if i=0 then 4 else 2) (fun i ↦ if i=0 then 2 else 1) 0 = {0,1,3,4} := by decide

-- Two windows sharing site 2, `[0,2]` with maximum 1 and `[2,4]` with maximum 2, have disjoint
-- eligible sets `{0,1,2}` and `{3,4}`.
example : eligible ({0,1} : Finset ℕ) (fun i ↦ if i=0 then 0 else 2)
    (fun i ↦ if i=0 then 2 else 4) (fun i ↦ if i=0 then 1 else 2) 0 = {0,1,2} := by decide

example : eligible ({0,1} : Finset ℕ) (fun i ↦ if i=0 then 0 else 2)
    (fun i ↦ if i=0 then 2 else 4) (fun i ↦ if i=0 then 1 else 2) 1 = {3,4} := by decide

-- So, by `budget`, these two intersecting windows need two separate nonzero symbols.
example : ¬ ∃ T : Finset ℕ, ∃ x : ℕ → ℕ, T.card ≤ 1 ∧ (∀ t, t ∉ T → x t = 0) ∧
    ∀ i ∈ ({0,1} : Finset ℕ), (Icc ((fun i ↦ if i=0 then 0 else 2) i)
      ((fun i ↦ if i=0 then 2 else 4) i)).sup x = (fun i ↦ if i=0 then 1 else 2) i := by
  intro h
  have hb := ((budget ({0,1} : Finset ℕ) (fun i ↦ if i=0 then 0 else 2)
    (fun i ↦ if i=0 then 2 else 4) (fun i ↦ if i=0 then 1 else 2) (by decide) 1).mp h).2
    {0,1} subset_rfl (by decide)
  simp at hb

end SparseWindowPeakCertificatesTest
