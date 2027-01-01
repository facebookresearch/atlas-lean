/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.FrontYardBackYard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sizing front-yard and back-yard hash tables

For `n` keys with mean bin load `h`, the front yard of a front-yard/back-yard hash table has
`n / h` bins whose capacity is somewhat above `h`. Iceberg hashing takes the capacity
`h + τ_h`, with `τ_h = k (h log h)^{1/2}` and `k` a large enough constant.

## Main definitions

* `Table.IsSizedFor`: a front yard of `n / h` bins of capacity above `h`.
* `icebergThreshold` and `icebergBinCapacity`: the threshold `τ_h` and the bin capacity, the
  integer part of `h + τ_h`.

The definitions are not exposed; their unfolding lemmas describe them for other modules.

## References

* M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
  Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
  unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §1, p. 2, and
  §2, pp. 5–6.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FrontYardBackYard

namespace Table

variable {U : Type*}

/-- **Sizing.** A front-yard/back-yard table is sized for `n` keys with mean bin load `h` when
its front yard has `n / h` bins, in natural-number division, each of capacity greater than `h`.

Source: M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §1, p. 2, and §2,
the Iceberg Game, p. 6. -/
def IsSizedFor (T : Table U) (n h : ℕ) : Prop :=
  T.numBins = n / h ∧ h < T.binCapacity

/-- A table is sized for `n` keys with mean load `h` exactly when it has `n / h` bins of
capacity greater than `h`. -/
theorem isSizedFor_iff (T : Table U) (n h : ℕ) :
    T.IsSizedFor n h ↔ T.numBins = n / h ∧ h < T.binCapacity :=
  Iff.rfl

end Table

/-- **Iceberg threshold.** Iceberg hashing lets a bin of a front yard with mean load $h$ hold
up to $h + \tau_h$ keys, where $\tau_h = k\,(h \log h)^{1/2}$, with $k$ a large enough
constant; here $\log$ is the natural logarithm.

Source: M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §2, the Iceberg
Game, p. 6. -/
noncomputable def icebergThreshold (k h : ℝ) : ℝ :=
  k * (h * Real.log h) ^ (1 / 2 : ℝ)

/-- The Iceberg threshold is `k (h log h)^{1/2}`. -/
theorem icebergThreshold_eq (k h : ℝ) :
    icebergThreshold k h = k * (h * Real.log h) ^ (1 / 2 : ℝ) := by
  simp only [icebergThreshold]

/-- **Iceberg bin capacity.** In Iceberg hashing a bin with mean load $h$ holds at most
$h + \tau_h$ keys, with $\tau_h$ the Iceberg threshold for the constant $k$; as a number of keys
this capacity is the integer part of $h + \tau_h$.

Source: M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §2, the Iceberg
Game, p. 6, where a ball is exposed once its bin holds over $h + \tau_h$ balls. -/
noncomputable def icebergBinCapacity (k : ℝ) (h : ℕ) : ℕ :=
  ⌊(h : ℝ) + icebergThreshold k h⌋₊

/-- The Iceberg bin capacity is the integer part of `h + τ_h`. -/
theorem icebergBinCapacity_eq (k : ℝ) (h : ℕ) :
    icebergBinCapacity k h = ⌊(h : ℝ) + icebergThreshold k h⌋₊ := by
  simp only [icebergBinCapacity]

end Cslib.Algorithms.Lean.FrontYardBackYard
