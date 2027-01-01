/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.OpenSubgroup
public import MathlibExt.GroupTheory.ProP

/-!
# Lie filtrations of p-adic Lie groups

`PadicLieFiltration.antitone` and `PadicLieFiltration.mem_iff_pow_mem` follow from the
one-step condition on $p$th powers.
-/

public section

open scoped ContDiff Manifold
open MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted (IsProP)

/-- **Lie filtration of a $p$-adic Lie group.** Fix a prime $p$ and an analytic Lie group $G$
modelled on $\mathbb{Q}_p^d$ without boundary, with $d > 0$. A Lie filtration consists of open
normal subgroups $G(1), G(2), \ldots$ of $G$. The first is a nontrivial pro-$p$ group. For each
$n \ge 1$, an element of $G$ belongs to $G(n)$ exactly when its $p$th power belongs to $G(n+1)$.
We index from zero: `level n` denotes $G(n+1)$.

Source: ATLAS roadmap, *Lie filtration of a p-adic Lie group* (`af_df2295b5786e28d7098f5d6a`).
The page credits [J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
draft of 2022-05-26 (§1.4.1, p. 34)][fontaineOuyang2022padic] (not read; unverified). -/
structure PadicLieFiltration (p d : ℕ) [Fact p.Prime] [NeZero d] (G : Type) [Group G]
    [TopologicalSpace G] [ChartedSpace (Fin d → ℚ_[p]) G]
    [LieGroup 𝓘(ℚ_[p], Fin d → ℚ_[p]) ω G] where
  /-- The open normal subgroups, starting with $G(1)$. -/
  level : ℕ → OpenNormalSubgroup G
  /-- The first subgroup contains more than the identity. -/
  nontrivial : Nontrivial (level 0)
  /-- The first subgroup is pro-$p$ in its induced topology. -/
  proP : IsProP p (level 0)
  /-- Each level is the preimage of the next under the $p$th power map on $G$. -/
  mem_iff : ∀ (n : ℕ) (g : G), g ∈ level n ↔ g ^ p ∈ level (n + 1)

namespace PadicLieFiltration

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (Fin d → ℚ_[p]) G] [LieGroup 𝓘(ℚ_[p], Fin d → ℚ_[p]) ω G]
  (F : PadicLieFiltration p d G)

/-- The levels of a Lie filtration decrease under inclusion. -/
theorem antitone : Antitone F.level :=
  antitone_nat_of_succ_le fun n g hg ↦ (F.mem_iff n g).mpr (pow_mem hg p)

/-- For any natural number $k$, an element belongs to a level of a Lie filtration exactly
when its $p^k$th power belongs to the level $k$ steps later. -/
theorem mem_iff_pow_mem (n k : ℕ) (g : G) :
    g ∈ F.level n ↔ g ^ (p ^ k) ∈ F.level (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact ih.trans (F.mem_iff (n + k) (g ^ (p ^ k)))

end PadicLieFiltration
