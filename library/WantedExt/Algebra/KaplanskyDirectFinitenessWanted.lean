/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky direct finiteness conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyDirectFinitenessWanted

/-!
Kaplansky's direct finiteness conjecture (Remark 4.2 of Ceccherini-Silberstein,
Coornaert, and Phung, "First-order model theory and Kaplansky's stable finiteness
conjecture for surjunctive groups", Groups Geom. Dyn. 19(2) (2025), 495-503,
https://doi.org/10.4171/ggd/885): the group ring `K[G]` is directly finite for every
group `G` and every field `K`, i.e. `a * b = 1` implies `b * a = 1`. The paper proves
this for surjunctive groups. No torsion-free or surjunctive hypothesis is included
here. Formalized with Mathlib's canonical `MonoidAlgebra K G`.
-/

/-- Kaplansky's direct finiteness conjecture: every group ring over a field is
directly finite. -/
def conjecture : Prop :=
  ∀ (K : Type*) [Field K] (G : Type*) [Group G] (a b : MonoidAlgebra K G),
    a * b = 1 → b * a = 1

/--
**Negation of Kaplansky's direct finiteness conjecture.** The negation of `conjecture`, as a
statement: there are a field `K`, a group `G` and elements `a` and `b` of `MonoidAlgebra K G` with
`a * b = 1` and `b * a ≠ 1`.

Phung (arXiv:2111.07930v1, 15 November 2021, §1) writes that Kaplansky's conjecture "was settled by
Kaplansky himself … in characteristic zero but is still open in positive characteristic", citing
Kaplansky's "Fields and Rings" (1969), and that "Results in … proved that `k[G]` is directly finite
for every field `k` and every sofic group `G`", citing Elek and Szabó (2004). The unrefereed
preprint OpenAI, "A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic
Two" (23 September 2026, released in the openai/math repository), claims a finite field `K` of
characteristic two, a finitely presented group `G` containing an element of odd prime order, and
elements `a`, `b` of the group algebra of `G` over `K` with `a * b = 1` and `b * a ≠ 1` (Theorem
1.1). The unrefereed preprint A. Jaikin-Zapirain, "A Note on the OpenAI Construction of
Counterexamples to the Kaplansky Direct-Finiteness Conjecture", arXiv:2611.08268 (2026), claims, for
every prime `p`, a hyperbolic group whose group algebra over the field with `p` elements is not
directly finite (Theorem 1.1), and the unrefereed preprint N. Mghirbi and S. Douglas, "Kaplansky's
conjectures fail for torsion-free hyperbolic groups in positive characteristic", arXiv:2611.04599
(2026), claims such a group that is moreover torsion-free (abstract).

Source: I. Kaplansky, Fields and Rings, Chicago Lectures in Mathematics, University of Chicago
Press, 1969, as cited by Phung; G. Elek and E. Szabó, Sofic groups and direct finiteness, J. Algebra
280(2) (2004), 426–434, https://doi.org/10.1016/j.jalgebra.2004.06.023; X. K. Phung, A geometric
generalization of Kaplansky's direct finiteness conjecture, Proc. Amer. Math. Soc. 151(7) (2023),
2863–2871, https://doi.org/10.1090/proc/16333 (quoted from arXiv:2111.07930v1, §1); OpenAI, A
Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two (preprint, 23
September 2026), Theorem 1.1,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026/paper.pdf;
A. Jaikin-Zapirain, A Note on the OpenAI Construction of Counterexamples to the Kaplansky
Direct-Finiteness Conjecture, arXiv:2611.08268 (2026), https://arxiv.org/abs/2611.08268; N. Mghirbi
and S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive
characteristic, arXiv:2611.04599 (2026), <https://arxiv.org/abs/2611.04599>.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyDirectFinitenessWanted
