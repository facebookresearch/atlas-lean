# Integrality for a profinite action on a discrete ring

Let $\varphi:A\to B$ be a unital homomorphism of commutative rings. Give $B$ the discrete topology. Let $G$ be a compact, totally disconnected topological group acting continuously on $B$ by ring automorphisms that fix $\varphi(A)$ pointwise. Assume that every element fixed by all of $G$ belongs to $\varphi(A)$; equivalently, the image of $A$ is the fixed subring $B^G$. The map $\varphi$ need not be injective.

Then $B$ is integral over $A$. In other words, for each $b\in B$ there is a monic polynomial $P\in A[T]$ such that evaluating at $b$ after applying $\varphi$ to its coefficients gives zero in $B$. Neither finiteness of $G$ nor faithfulness of the action is required.

## Related results

- [A ring is integral over the fixed subring of a finite group](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/integral-over-invariants.md)
- [The polynomial of the translates of a ring element](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/polynomial-of-translates.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (10.22), p. 63 (solution on p. 194). Integrality over the actual fixed subring for a finite group of automorphisms is posed as an exercise in this source. The profinite action and the possibly noninjective base map are covered by the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsInvariant.isIntegral_of_profinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Profinite.lean#L48 "Algebra.IsInvariant.isIntegral_of_profinite").
