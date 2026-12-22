/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Common denominators in rational special linear groups -/

@[expose] public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- Let $d \ge 1$ and let $\Lambda$ be a finitely generated subgroup of $\mathrm{SL}_d(\mathbb Q)$.
Suppose that for every prime $p$ there is an integer $b_p \ge 0$ such that $p^{b_p+1}$ divides
none of the denominators of the entries of matrices in $\Lambda$. Denominators are positive and
in lowest terms, with denominator $1$ for zero. Then a single positive integer $D$ makes every
entry of $DA$ an integer for every $A \in \Lambda$.

Source: ATLAS, *Primewise denominator bounds give a common denominator* (statement), citing
Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press (2015), arXiv:math/0106063v6
(§16.3, common-denominator argument, pp. 328–329) (not read; unverified). -/
theorem_wanted exists_common_denominator_of_primewise_bounds {d : ℕ} (Λ : Subgroup SL(d, ℚ)) :
    1 ≤ d → Λ.FG →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ A ∈ Λ, ∀ i j : Fin d, ¬ p ^ (b + 1) ∣ (A i j).den) →
    ∃ D : ℕ, 0 < D ∧ ∀ A ∈ Λ, ∀ i j : Fin d, ∃ z : ℤ, (D : ℚ) * A i j = z

end Matrix.SpecialLinearGroup
