/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky's zero-divisor conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyZeroDivisorWanted

/-- The statement that `MonoidAlgebra K G` has no zero divisors (`NoZeroDivisors`) for every
field `K` and every group `G` in which `g ^ n = 1` with `0 < n` forces `g = 1`. Stated as a
proposition only. -/
def conjecture : Prop :=
  ∀ (K G : Type*) [Field K] [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    NoZeroDivisors (MonoidAlgebra K G)

/--
**Negation of Kaplansky's zero divisor conjecture.** The negation of `conjecture`, as a statement:
there are a field `K` and a group `G` in which `g ^ n = 1` with `0 < n` forces `g = 1`, such that
`MonoidAlgebra K G` has nonzero elements `a` and `b` with `a * b = 0`.

Gardam (2021; arXiv v4, §1) writes that "Three long-standing open problems on the group rings of
torsion-free groups are commonly attributed to Kaplansky: the unit conjecture, the zero divisor
conjecture and the idempotent conjecture", and that the zero divisor conjecture "appeared in print
in the report of a 1956 talk of Kaplansky" (Problem 6 there). The unrefereed preprint OpenAI, "A
Torsion-Free Group Algebra with Zero Divisors" (23 September 2026, released in the openai/math
repository), claims a finitely presented torsion-free group `G` and nonzero `α`, `β` in its group
algebra over the field with two elements with `α * β = 0` (Theorem 1.1). The unrefereed preprint N.
Mghirbi and S. Douglas, "Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive
characteristic", arXiv:2611.04599 (2026), claims, for every prime `p`, a torsion-free
word-hyperbolic group whose group algebra over every field of characteristic `p` has a zero divisor
(abstract).

Source: G. Gardam, A counterexample to the unit conjecture for group rings, Ann. of Math. (2) 194(3)
(2021), 967–979, https://doi.org/10.4007/annals.2021.194.3.9 (quoted from arXiv:2102.11818v4, §1);
OpenAI, A Torsion-Free Group Algebra with Zero Divisors (preprint, 23 September 2026), Theorem 1.1;
N. Mghirbi and S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in
positive characteristic, arXiv:2611.04599 (2026), https://arxiv.org/abs/2611.04599.

Sources: One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyZeroDivisorWanted
