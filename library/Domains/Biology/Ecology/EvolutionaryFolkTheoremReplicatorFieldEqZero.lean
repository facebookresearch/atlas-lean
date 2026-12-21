/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nash equilibria are rest points of the replicator equation

For a symmetric matrix game `A`, every Nash equilibrium `p` is a rest point of the
replicator equation: `replicatorField A p = 0` (`replicatorField_eq_zero_of_isNash`).

Sources: J. Hofbauer and K. Sigmund, "Evolutionary game dynamics", Bull. Amer. Math. Soc.
(N.S.) 40 (2003) 479–519, §2.3, p. 482 (statement (a)–(d)), eq. (2), p. 481.
-/

@[expose] public section

namespace Domains.Biology.Ecology.EvolutionaryFolkTheorem

open Matrix
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

/-- **Folk theorem (a)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A` and
every Nash equilibrium `p` of `A`, `p` is a rest point of the replicator equation:
`F(p) = 0`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem replicatorField_eq_zero_of_isNash {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {p : ι → ℝ} (h : IsNash A p) : replicatorField A p = 0 := by
  obtain ⟨hp, hpayoff⟩ := isNash_iff_forall_pure_payoff_le.mp h
  have hsum : ∑ i, p i * ((A *ᵥ p) i - p ⬝ᵥ A *ᵥ p) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    exact sub_self _
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp.1 j) (sub_nonpos.2 (hpayoff j))).1 hsum i
    (Finset.mem_univ i)
  simpa [replicatorField_apply] using hi

end Domains.Biology.Ecology.EvolutionaryFolkTheorem
