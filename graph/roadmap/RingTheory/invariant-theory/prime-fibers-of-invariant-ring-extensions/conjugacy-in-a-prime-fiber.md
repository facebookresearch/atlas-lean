# Primes with equal contraction are conjugate under the profinite action

Let $\varphi:A\to B$ be a unital homomorphism of commutative rings. Give $B$ the discrete topology. Let $G$ be a compact, totally disconnected topological group acting continuously on $B$ by ring automorphisms that fix $\varphi(A)$ pointwise. Assume that every element fixed by all of $G$ belongs to $\varphi(A)$; equivalently, the image of $A$ is the fixed subring $B^G$. The map $\varphi$ need not be injective.

Let $\mathfrak q$ and $\mathfrak q'$ be prime ideals of $B$. If they have the same contraction to $A$, that is, $\varphi^{-1}(\mathfrak q)=\varphi^{-1}(\mathfrak q')$, then some $g\in G$ satisfies

$$\mathfrak q'=g\mathfrak q=\{g\cdot x:x\in\mathfrak q\}.$$

This compares two given primes in one fiber. It does not require them to be maximal and makes no assertion that every prime of $A$ has a prime above it.

## Related results

- [Primes with the same contraction to an invariant ring are conjugate](../../not-yet-classified/invariant-point-maps/exists-smul-eq-of-under-eq.md)
- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Definition 7.24 and Proposition 7.25, pp. 101–102, for the profinite-group convention only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Profinite.lean#L60 "Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite").
