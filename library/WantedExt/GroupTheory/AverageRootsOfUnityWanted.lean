/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.FieldTheory.Minpoly.IntegrallyClosed
public import MathlibExt.GroupTheory.BurnsidePaqb.KillingLemma
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth

@[expose] public section

namespace MathlibExt.GroupTheory.AverageRootsOfUnityWanted

/-- **An average of roots of unity that is an algebraic integer.** If a nonempty finite family
of complex roots of unity has average integral over `ℤ`, then all its entries are equal or its
sum is zero.

Source: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
*Introduction to representation theory*, Student Mathematical Library 59, American Mathematical
Society, 2011; Lemma 4.22, p. 53, in the numbering of the arXiv version (not read; unverified). -/
public theorem_wanted all_eq_or_sum_eq_zero_of_isIntegral_average
    (n : ℕ) (hn : 1 ≤ n) (ε : Fin n → ℂ)
    (hε : ∀ i, ∃ N : ℕ, 0 < N ∧ ε i ^ N = 1)
    (havg : IsIntegral ℤ ((∑ i, ε i) / (n : ℂ))) :
    (∀ i j : Fin n, ε i = ε j) ∨ (∑ i, ε i) = 0

end MathlibExt.GroupTheory.AverageRootsOfUnityWanted
