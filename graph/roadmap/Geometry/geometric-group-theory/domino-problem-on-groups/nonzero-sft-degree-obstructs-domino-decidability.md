# A nonzero finite-type degree implies domino undecidability

Let $G$ be finitely generated. If some **nonempty** subshift of finite type $X$ on $G$ has $m(X)>_M 0_M$, then the domino problem of $G$ is undecidable. The input to the domino problem is a finite list of forbidden pattern codings, and the membership question is whether they rule out every configuration.

## Depends on

- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Medvedev spectrum of finite-type subshifts](sft-medvedev-spectrum.md)
- [Domino problem of a finitely generated group](domino-problem-of-a-group.md)

## Proof depends on

- [Degree zero and computable configurations](degree-zero-and-computable-configurations.md): turn a computed configuration into a contradiction to the degree hypothesis.
- [An unsolvable word problem rules out a domino decision procedure](word-problem-obstruction-to-domino-decidability.md): handle the case of an unsolvable word problem.
- [Domino Problem iff carrier eq empty](domino-problem-iff-carrier-eq-empty.md): test nonemptiness by reversing the answer on well-formed inputs.

## Expansion

In the solvable word problem case use increasing word balls. At each radius choose an inclusion-minimal family of allowed patterns with nonempty subshift, restricting candidates to extensions of the preceding family. Separate the proof that every retained pattern extends from the algorithm that chooses a compatible sequence and computes a point of $X$.

## Sources

- S. Barbieri and N. Carrasco-Vargas, [*Medvedev degrees of subshifts on groups*](https://arxiv.org/abs/2406.12777v2), Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, end of p. 21 and Proposition 6.6 with proof, p. 22.
