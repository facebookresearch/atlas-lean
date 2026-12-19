# The first-order theory of PD0L words is uniformly undecidable

There is no algorithm that takes a productive PD0L system over a finite alphabet $\Gamma$ and a first-order sentence $\varphi$ about words over $\Gamma$, and decides whether the generated infinite word satisfies $\varphi$. Positions range over $\mathbb N$ with their usual order; $P_b(x)$ says that position $x$ carries the letter $b$. The problem remains undecidable for non-erasing systems that generate infinite words.

The occurrence question is already the sentence $\exists x\,P_b(x)$. Both the system describing the word and the sentence are inputs to the stated decision problem.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [First-order logic of order over infinite words](../../../../Logic/temporal-logic/temporal-specification/first-order-logic-of-order-over-infinite-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of letter occurrence in a PD0L word](undecidable-letter-occurrence.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Corollary 4.16 and the preceding deduction from Theorem 4.15.
