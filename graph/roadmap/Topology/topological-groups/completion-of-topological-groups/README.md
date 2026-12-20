# Completion of topological groups

Let $G$ and $H$ be additive groups with uniformities for which subtraction is uniformly continuous. Write $\widehat G$ for the uniform completion of $G$. If $H$ is complete and separated, a continuous additive homomorphism $f:G\to H$ extends to an additive homomorphism $\widehat G\to H$ agreeing with $f$ on the canonical image of $G$.

## Idea

Think of a point of the completion as specified by Cauchy approximations. Applying the homomorphism gives approximations in the target; completeness supplies their limit and separation makes it unique.

## Statements

- [Extending a continuous additive homomorphism to a completion (`AddMonoidHom.extension`)](extension-of-an-additive-homomorphism.md)
- [Kourovka Problem 16.42 (Zelenyuk's question)](complete-coarser-topologies-implies-comp.md) — Asks whether completeness for every weaker Hausdorff group topology forces compactness in the abelian case.
- [Abelian groups complete in every coarser group topology are compact](complete-coarser-topologies-implies-comp-2.md) — Gives the compactness conclusion for abelian groups satisfying that completeness test.
- [Raikov completeness of a group topology](is-raikov-complete.md) — Specifies which Cauchy filters a complete group must already realise for the two-sided uniformity.
- [Kourovka Problem 10.7 (Arnautov's question on countable groups)](countable-group-topology-strengthening.md) — Asks when a countable group can be made complete by refining its topology without making it discrete.
- [Complete strengthenings of first-countable group topologies on countable groups](countable-group-topology-strengthening-h.md) — Gives the complete refinement for the first-countable case of that question.

## In Mathlib

- [The extension agrees with the original homomorphism on the canonical image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupCompletion.lean#L227 "AddMonoidHom.extension_coe")
