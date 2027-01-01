/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Prime.Nth

/-!
# Moschovakis's finite-sequence coding
-/

namespace WantedExt.TheoryOfComputation.MoschovakisSequenceCodingWanted

/-- **Moschovakis's finite-sequence coding.** For each natural number $n$, the code of a tuple
$u$ of $n$ natural numbers is $\prod_{i<n} p_i^{u_i+1}$, where $p_i$ is the $(i+1)$-st prime
in increasing order. The empty tuple has code $1$. The coordinate function is total recursive
in the code and the index. On the code of $u$ it returns $u_i$ for every $i<n$; no values are
prescribed for invalid codes or out-of-range indices.

Source: Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.),
*Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer,
2017, pp. 187–208. Author's 9 November 2016 version, Appendix 4, "Sequence coding in N". -/
def_wanted finiteSequenceCoding :
    { coding : ((n : ℕ) → (Fin n → ℕ) → ℕ) × (ℕ → ℕ → ℕ) //
      (∀ (n : ℕ) (u : Fin n → ℕ),
        coding.1 n u = ∏ i : Fin n, Nat.nth Nat.Prime i.val ^ (u i + 1)) ∧
      Computable₂ coding.2 ∧
      ∀ (n : ℕ) (u : Fin n → ℕ) (i : Fin n), coding.2 (coding.1 n u) i.val = u i }

example (c : DefWanted.Val finiteSequenceCoding) : c.val.1 0 Fin.elim0 = 1 := by
  simp [c.property.1]

example (c : DefWanted.Val finiteSequenceCoding) : c.val.2 18 1 = 1 := by
  have h : c.val.1 2 Fin.val = 18 := by
    rw [c.property.1, Fin.prod_univ_two]
    change Nat.nth Nat.Prime 0 ^ 1 * Nat.nth Nat.Prime 1 ^ 2 = 18
    rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    decide
  rw [← h]
  exact c.property.2.2 2 Fin.val 1

end WantedExt.TheoryOfComputation.MoschovakisSequenceCodingWanted
