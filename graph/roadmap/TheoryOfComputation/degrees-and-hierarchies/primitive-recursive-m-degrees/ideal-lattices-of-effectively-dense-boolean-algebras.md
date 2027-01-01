# Ideal lattices of effectively dense Σ⁰ₙ-Boolean algebras have hereditarily undecidable theories

Let $n\ge1$ and let $\mathcal B$ be an effectively dense [$\Sigma^0_n$-Boolean algebra](sigma-n-boolean-algebras-and-their-ideals.md) whose least and greatest elements are distinct. Then the [first-order theory](../../../Logic/first-order-logic/theory-of-structure.md) of the lattice $I(\mathcal B)$ of its $\Sigma^0_n$-ideals is [hereditarily undecidable](../../../Logic/model-theory/undecidable-theories/hereditarily-undecidable.md): every set $X$ of sentences of the language of lattices with $\{\text{valid sentences}\}\subseteq X\subseteq\operatorname{Th}(I(\mathcal B))$ is undecidable.

The source states the theorem without the condition on the least and greatest elements and credits it to Nies, whose Boolean algebras satisfy it (p. 686).

## Remarks

The source's claims beyond the statement above. Nies proves the theorem for c.e. Boolean algebras (Theorem 2.1, p. 686) and notes that it holds relative to any oracle set (Remark (1)) and that effective density cannot be dropped (Remark (2)). Kalmurzayev, Bazhenov and Iskakov add that Nies later showed the theory of $I(\mathcal B)$ to be $m$-equivalent to the theory of $(\mathbb N,+,\times)$ (footnote 1).

## Depends on

- [Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density](sigma-n-boolean-algebras-and-their-ideals.md)
- [Hereditarily Undecidable](../../../Logic/model-theory/undecidable-theories/hereditarily-undecidable.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

- [Hereditary undecidability passes to a structure interpreting another with parameters](transfer-of-hereditary-undecidability-through-interpretations.md)

## Expansion

A good expansion states, as their own pages: the hereditary undecidability of the theory of $(\Sigma^0_k,\subseteq)$ for every $k\ge1$, which Nies obtains by relativizing earlier proofs for the lattice of c.e. sets (p. 684); and Nies's interpretation of $(\Sigma^0_3,\subseteq)$ with parameters in $I(\mathcal B)$ (pp. 685 and 689).

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 2, Theorem 2, with footnote 1.
- A. Nies, "Intervals of the lattice of computably enumerable sets and effective Boolean algebras", *Bulletin of the London Mathematical Society* 29(6), 683–692, 1997, doi:10.1112/S0024609397003548; read in the author's copy at <https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf>: the definition of hereditary undecidability on p. 684, before (1); Theorem 2.1 with Remarks (1) and (2), and the convention that $0\not\equiv1$, on p. 686; the outline of the proof on pp. 684–685, with the interpretation on p. 689.
