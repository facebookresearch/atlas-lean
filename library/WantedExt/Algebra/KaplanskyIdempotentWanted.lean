/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky's idempotent conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyIdempotentWanted

/-- **Kaplansky's idempotent conjecture**: a group algebra of a torsion-free
group has no nontrivial idempotents. -/
def conjecture : Prop :=
  ∀ (K G : Type*) [Field K] [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    ∀ (a : MonoidAlgebra K G), IsIdempotentElem a → a = 0 ∨ a = 1

/--
**Negation of Kaplansky's idempotent conjecture.** The negation of `conjecture`, as a statement:
there are a field `K`, a group `G` in which `g ^ n = 1` with `0 < n` forces `g = 1`, and an
idempotent `a` (`a * a = a`) of `MonoidAlgebra K G` with `a ≠ 0` and `a ≠ 1`.

Gardam (2021; arXiv v4, §1) writes that "Three long-standing open problems on the group rings of
torsion-free groups are commonly attributed to Kaplansky: the unit conjecture, the zero divisor
conjecture and the idempotent conjecture". The unrefereed preprint N. Mghirbi and S. Douglas,
"Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive characteristic",
arXiv:2611.04599 (2026), claims, for every prime `p`, a torsion-free word-hyperbolic group whose
group algebra over every field of characteristic `p` has a non-trivial idempotent (abstract). In the
other direction, the unrefereed preprint OpenAI, "The Bass trace conjecture and the
characteristic-zero Kaplansky idempotent conjecture" (24 September 2026, released in the openai/math
repository), claims that for every torsion-free group `G` and every commutative unital domain `R` of
characteristic zero the only idempotents of the group ring of `G` over `R` are `0` and `1`
(Corollary 1.2(ii)).

Source: G. Gardam, A counterexample to the unit conjecture for group rings, Ann. of Math. (2) 194(3)
(2021), 967–979, https://doi.org/10.4007/annals.2021.194.3.9 (quoted from arXiv:2102.11818v4, §1);
N. Mghirbi and S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in
positive characteristic, arXiv:2611.04599 (2026), https://arxiv.org/abs/2611.04599; OpenAI, The Bass
trace conjecture and the characteristic-zero Kaplansky idempotent conjecture (preprint, 24 September
2026), Corollary 1.2(ii).

Sources: One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyIdempotentWanted
