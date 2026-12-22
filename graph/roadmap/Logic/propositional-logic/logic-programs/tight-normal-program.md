# Tight normal program

A [finite ground normal logic program](normal-logic-program.md) $P$ over atoms $A$ is *tight* if there is a level mapping $\lambda : A \to \mathbb{N}$ such that, for every rule of $P$, the level of its head is larger than the level of every atom of its positive body. The negative bodies are unrestricted.

## Remarks

The source's claims beyond the statement above. Lifschitz defines a *level mapping* as any function sending literals to ordinals (V. Lifschitz, “Foundations of logic programming”, §2.5, p. 15).

## Expansion

Statement prerequisites:

- [Normal logic program](normal-logic-program.md)

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, §2.5, p. 15, and §3.2, p. 26, immediately before Proposition 3.5.
- E. Erdem and V. Lifschitz, "Tight logic programs", 2003, <https://arxiv.org/abs/cs/0302038>, §5 (background).
