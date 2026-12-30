/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gottschalk surjunctivity conjecture
-/
module

public import Mathlib.Topology.Constructions
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.GottschalkSurjunctivityWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `ALG-015`),
CC BY 4.0. -/

-- Shift action of G on configurations A^G : (g • x)(h) = x(g⁻¹ * h)
/-- The left shift action of `g : G` on a configuration `x : G → A`, given by
`shiftMap G g x h = x (g⁻¹ * h)`. -/
def shiftMap (G : Type) [Group G] {A : Type} (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

-- Surjunctivity question: every continuous equivariant injective self-map of A^G is surjective,
-- quantified over all groups G and all finite alphabets A.
-- Continuity is with respect to the prodiscrete (product of discrete) topology on A^G,
-- i.e. Pi.topologicalSpace coming from the discrete topology on A.
-- Equivariance is with respect to the shift action defined above.
/-- The surjunctivity statement as encoded: for every group `G : Type` and every finite type `A`
with the discrete topology, every self-map of `G → A` that is continuous for the product
topology, commutes with `shiftMap`, and is injective is also surjective. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (φ : (G → A) → (G → A)),
    @Continuous (G → A) (G → A)
      (Pi.topologicalSpace : TopologicalSpace (G → A))
      (Pi.topologicalSpace : TopologicalSpace (G → A)) φ →
    (∀ (g : G) (x : G → A), φ (shiftMap G g x) = shiftMap G g (φ x)) →
    Function.Injective φ → Function.Surjective φ

/--
**Negation of Gottschalk's conjecture.** The negation of `conjecture`, as a statement: there are a
group `G : Type`, a finite type `A` with the discrete topology and a map `φ : (G → A) → (G → A)`
that is continuous for the product topology, satisfies `φ (shiftMap G g x) = shiftMap G g (φ x)` for
all `g` and `x`, and is injective but not surjective.

Ceccherini-Silberstein, Coornaert and Phung (2025, §1) write that "Gromov … and Weiss … proved that
every sofic group is surjunctive. A conjecture going back to Gottschalk … is that every group is
surjunctive. Although Gottschalk's conjecture is believed to be false by several experts, no example
of a non-surjunctive group, not even of a non-sofic group, has been found up to now." The unrefereed
preprint OpenAI, "A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic
Two" (23 September 2026, released in the openai/math repository), claims a cellular automaton that
"is injective but not surjective, disproving Gottschalk's surjunctivity conjecture" (abstract). The
unrefereed preprint N. Mghirbi and S. Douglas, "Kaplansky's conjectures fail for torsion-free
hyperbolic groups in positive characteristic", arXiv:2611.04599 (2026), claims, for every prime `p`,
a torsion-free word-hyperbolic group that is "neither sofic nor surjunctive" (abstract).

Source: W. Gottschalk, Some general dynamical notions, in Recent Advances in Topological Dynamics,
Lecture Notes in Math. 318, Springer, 1973, 120–125, https://doi.org/10.1007/BFb0061728; M. Gromov,
Endomorphisms of symbolic algebraic varieties, J. Eur. Math. Soc. 1(2) (1999), 109–197,
https://doi.org/10.1007/PL00011162; B. Weiss, Sofic groups and dynamical systems, Sankhyā Ser. A
62(3) (2000), 350–359; T. Ceccherini-Silberstein, M. Coornaert and X. K. Phung, First-order model
theory and Kaplansky's stable finiteness conjecture for surjunctive groups, Groups Geom. Dyn. 19(2)
(2025), 495–503, §1, https://doi.org/10.4171/ggd/885; OpenAI, A Counterexample to Kaplansky's
Direct-Finiteness Conjecture in Characteristic Two (preprint, 23 September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026/paper.pdf;
N. Mghirbi and S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in
positive characteristic, arXiv:2611.04599 (2026), https://arxiv.org/abs/2611.04599.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.GottschalkSurjunctivityWanted
