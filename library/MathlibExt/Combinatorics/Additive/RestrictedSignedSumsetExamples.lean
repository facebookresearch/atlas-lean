/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetOddProgressionInverse
public import MathlibExt.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe

/-!
# Small restricted signed sumsets

The restricted signed $4$-fold sumset of $\{1, 3, 5, 7, 9\}$ has $25$ elements
(`card_restrictedSignedSumset_four_odd_five`) and that of $\{0, 1, 2, 4, 6\}$ has $21$
(`card_restrictedSignedSumset_four_counterexample`); the set $\{0, 1, 2, 4, 6\}$ is not a dilate
of $\{0, 1, 2, 3, 4\}$ (`ne_scaleFinset_zeroInterval_five`); and the restricted signed $3$-fold
sumset of $\{1, 2, 3, 4\}$ has $19$ elements (`card_restrictedSignedSumset_three_four`).
-/

namespace MetaMathlibExt

/-- **The restricted signed 4-fold sumset of $\{1, 3, 5, 7, 9\}$.** The restricted signed 4-fold
sumset $4^{\wedge}_{\pm} \{1, 3, 5, 7, 9\}$ has exactly $25$ elements.

This is an extremal five-element set of positive integers in Theorem 10 of the source: it
attains that theorem's lower bound $25$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10
example. -/
public theorem card_restrictedSignedSumset_four_odd_five :
    (restrictedSignedSumset 4 {1, 3, 5, 7, 9}).card = 25 := by
  decide +kernel

/-- **The restricted signed 4-fold sumset of $\{0, 1, 2, 4, 6\}$.** The restricted signed 4-fold
sumset $4^{\wedge}_{\pm} \{0, 1, 2, 4, 6\}$ has exactly $21 = 8 \cdot 5 - 19$ elements.

This is the extremal value $8k - 19$ at $k = 5$ of the lower bound in Theorem 11 of the source.
Since $\{0, 1, 2, 4, 6\}$ differs from $d \cdot \{0, 1, 2, 3, 4\}$ for every integer $d$, it
refutes the inverse sentence of that theorem (the counterexample is ours, not the paper's).

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 11 (lower
bound `8k - 19` at `k = 5`). -/
public theorem card_restrictedSignedSumset_four_counterexample :
    (restrictedSignedSumset 4 {0, 1, 2, 4, 6}).card = 21 := by
  decide +kernel

/-- **$\{0, 1, 2, 4, 6\}$ is not a dilate of $\{0, 1, 2, 3, 4\}$.** For every integer $d$, the
set $\{0, 1, 2, 4, 6\}$ differs from the dilation
$d \cdot \{0, 1, 2, 3, 4\} = \{0, d, 2d, 3d, 4d\}$.

Indeed, $1 = di$ with $0 \le i \le 4$ forces $d = \pm 1$, and then $6$ is not of the form $di$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 11
(inverse sentence, `A = d * [0,k-1]`). -/
public theorem ne_scaleFinset_zeroInterval_five (d : ℤ) :
    ({0, 1, 2, 4, 6} : Finset ℤ) ≠ scaleFinset d (zeroInterval 5) := by
  intro h
  have h1 : (1 : ℤ) ∈ scaleFinset d (zeroInterval 5) := h ▸ by decide
  have h6 : (6 : ℤ) ∈ scaleFinset d (zeroInterval 5) := h ▸ by decide
  simp only [scaleFinset, zeroInterval, Finset.mem_image, Finset.mem_range] at h1 h6
  obtain ⟨_, ⟨i, hi, rfl⟩, hdi⟩ := h1
  obtain ⟨_, ⟨j, hj, rfl⟩, hdj⟩ := h6
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdi with rfl | rfl <;> omega

/-- **The restricted signed 3-fold sumset of $\{1, 2, 3, 4\}$.** The restricted signed 3-fold
sumset $3^{\wedge}_{\pm} \{1, 2, 3, 4\}$ has exactly $19$ elements.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Definition of
restricted signed sumset. -/
public theorem card_restrictedSignedSumset_three_four :
    (restrictedSignedSumset 3 {1, 2, 3, 4}).card = 19 := by
  decide

end MetaMathlibExt
