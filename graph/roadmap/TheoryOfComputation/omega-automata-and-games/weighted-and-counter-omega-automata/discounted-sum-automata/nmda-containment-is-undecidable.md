# Containment of discounted-sum automata with multiple discount factors is undecidable

Whether one discounted-sum automaton with integral discount factors is below a deterministic one on every word is undecidable, on nonempty finite words for both strict and non-strict comparison and on infinite words for non-strict comparison.

Consider [discounted-sum automata with multiple discount factors](discounted-sum-automata-with-multiple-discount.md).

**Theorem.**
1. On finite words, no algorithm decides, given an integral NMDA $\mathcal N$ and an integral DMDA $\mathcal D$, whether $\mathcal N(w)\le\mathcal D(w)$ for all nonempty finite words $w \in \Sigma^+$; nor whether $\mathcal N(w)<\mathcal D(w)$ for all nonempty finite words $w \in \Sigma^+$. The source's Theorem 1 says "all finite words" but is meant for $\Sigma^+$, as its reduction (Section 3.1) quantifies over $w \in \Sigma^+$: on the empty word a DMDA has value $0$ and an NMDA has value $0$ or $+\infty$, so strict containment over all finite words never holds.
2. On infinite words, no algorithm decides, given an integral NMDA $\mathcal N$ and an integral DMDA $\mathcal D$, whether $\mathcal N(w)\le\mathcal D(w)$ for all infinite words $w$.

## Depends on

- [Discounted-sum automata with multiple discount factors](discounted-sum-automata-with-multiple-discount.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reduction from 0-halting two-counter machines to comparison of discounted-sum automata](reduction-from-two-counter-machines-to-nmda-comparison.md)
- [Two-counter machines are universal](../../../models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. The 0-halting problem asks whether $M$ halts with both counters equal to $0$. The source notes that it is undecidable too: the halting problem reduces to it by adding, before each halt command, some commands that empty the counters (Section 2). Its Theorem 3: whether two (integral) NMDAs are equivalent is undecidable, on finite words and on infinite words. Whether strict containment is undecidable on infinite words too is left open (Section 3.2). Its Theorem 4: given rational discount factors $\lambda_A, \lambda_D \in \mathbb{Q} \cap (1, \infty)$, a $\lambda_A$-NDA $\mathcal A$ and a $\lambda_D$-DDA $\mathcal D$ over finite or infinite words, one can decide in PSPACE whether $\mathcal A(w) \ge \mathcal D(w)$ for every word $w$, and also whether $\mathcal A(w) > \mathcal D(w)$ for every word $w$. Its Corollary 1: given integral discount factors $\lambda_A, \lambda_B \in \mathbb{N}$, a $\lambda_A$-NDA $\mathcal A$ and a $\lambda_B$-NDA $\mathcal B$ over finite or infinite words, one can decide whether $\mathcal A(w) > \mathcal B(w)$, whether $\mathcal A(w) \ge \mathcal B(w)$ and whether $\mathcal A(w) = \mathcal B(w)$ hold for every word $w$ (Section 4).

## Sources

- Udi Boker and Guy Hefetz, "On the Comparison of Discounted-Sum Automata with Multiple Discount Factors", in *Foundations of Software Science and Computation Structures (FoSSaCS 2023)*, Lecture Notes in Computer Science 13992, Springer, 2023, pp. 371–391, doi:[10.1007/978-3-031-30829-1_18](https://doi.org/10.1007/978-3-031-30829-1_18); numbering of arXiv:2301.04086v2 ([arXiv](https://arxiv.org/abs/2301.04086v2)): Section 2 (the 0-halting problem), Theorem 1 (finite words), Theorem 2 (infinite words) and Section 3.2, Theorem 3 (equivalence), Theorem 4 and Corollary 1 (automata with a single discount factor each).
