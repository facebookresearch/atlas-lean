/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Cyclic resultants of a complex polynomial -/

@[expose] public section

open Polynomial

namespace CyclicValues

/-- **Cyclic resultant sequence.** For a nonzero polynomial $p\in\mathbb C[X]$, the term at
positive integer $m$ is $\operatorname{Res}(p,X^m-1)$, with $p$ first. The terms are complex
numbers, not their absolute values, and equality compares matching indices. The argument
`_hp` restricts the domain to nonzero polynomials even though `Polynomial.resultant` is
also defined for the zero polynomial.

Source: Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3),
J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, p. 1, definition before
Theorem 1.1, and §3, (3.1)–(3.3), p. 10 (not read; unverified). -/
noncomputable def seq (p : ℂ[X]) (_hp : p ≠ 0) (m : ℕ+) : ℂ :=
  p.resultant (X ^ (m : ℕ) - 1)

/-- For nonzero complex polynomials $p,q$, the Sylvester sizes for the $m$-th term of $p$
are $\deg p$ and $m$ by `Polynomial.natDegree_X_pow_sub_C`. The sequences agree exactly
when their resultants agree at each positive integer. Reversing the arguments introduces
the factor $(-1)^{m\deg p}$ by `Polynomial.resultant_comm`. -/
lemma rules (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ m : ℕ+, seq p hp m = p.resultant (X ^ (m : ℕ) - 1) p.natDegree (m : ℕ)) ∧
    (seq p hp = seq q hq ↔ ∀ m : ℕ, 0 < m → p.resultant (X ^ m - 1) = q.resultant (X ^ m - 1)) ∧
    (∀ m : ℕ+, seq p hp m = (-1 : ℂ) ^ (p.natDegree * (m : ℕ)) *
      (X ^ (m : ℕ) - 1 : ℂ[X]).resultant p) := by
  have deg (m : ℕ) : (X ^ m - 1 : ℂ[X]).natDegree = m := by
    simpa only [map_one] using natDegree_X_pow_sub_C (n := m) (1 : ℂ)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro m
    rw [seq, deg]
  · exact fun h m hm ↦ congrFun h ⟨m, hm⟩
  · exact fun h ↦ funext fun m ↦ h m m.property
  · intro m
    rw [seq, resultant_comm, deg]

end CyclicValues
