/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimal and maximal conditions versus weak chain conditions (Kourovka Notebook Problem 10.14)

Kourovka Notebook, Archive of Solved Problems, Problem 10.14 (D. I. Zaitsev): (a) does every group
satisfying the minimum condition on subgroups satisfy the weak maximum condition on subgroups? (b)
does every group satisfying the maximum condition on subgroups satisfy the weak minimum condition on
subgroups?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.14 (D. I.
Zaitsev). UnsolvedMath record UM-00700631 (`KOU-10.14`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The weak maximum (minimum) condition forbids infinite ascending (descending) chains of subgroups in
which each member has infinite index in the next larger one; an infinite index is `relIndex = 0`.
The minimum and maximum conditions are `WellFoundedLT` and `WellFoundedGT` on `Subgroup G`.
-/


/-- The weak minimal condition on subgroups: there is no infinite descending chain
`H₀ ≥ H₁ ≥ ⋯` of subgroups with every index `|Hᵢ : Hᵢ₊₁|` infinite. -/
def WeakMinimalCondition (G : Type*) [Group G] : Prop :=
  ¬ ∃ H : ℕ → Subgroup G, ∀ i, H (i + 1) ≤ H i ∧ (H (i + 1)).relIndex (H i) = 0


/-- Kourovka 10.14(b): every group with the maximal condition on subgroups satisfies the weak
minimal condition on subgroups. -/
def maximalImpliesWeakMinimal : Prop :=
  ∀ (G : Type) [Group G], WellFoundedGT (Subgroup G) → WeakMinimalCondition G


/--
**A group with the maximal condition can fail the weak minimal condition.** There is a group $G$
satisfying the maximal condition on subgroups (there is no infinite strictly ascending chain of
subgroups of $G$) that has an infinite descending chain $H_0 \ge H_1 \ge \cdots$ of subgroups in
which every index $|H_i : H_{i+1}|$ is infinite. This answers Kourovka Problem 10.14(b) negatively.

The Kourovka Archive answers 10.14(b) "No, not always", citing Obraztsov (1991).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 10.14 (D. I. Zaitsev); resolution: V. N. Obraztsov, Math. USSR-Sb. 66, no.
2 (1990), 541-553 (a); V. N. Obraztsov, Siberian Math. J. 32, no. 1 (1991), 79-84 (b), Kourovka
Archive, Problem 10.14 (both parts "No, not always").
-/
public theorem_wanted maximalImpliesWeakMinimal_refuted : ¬ maximalImpliesWeakMinimal

end MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14Wanted
