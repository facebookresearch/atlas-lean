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

The source's claims beyond the statement above. On the 0-halting problem: "Deciding whether M halts with both counters having value 0, termed the 0-halting problem, is also undecidable. Indeed, the halting problem can be reduced to the latter by adding some commands that clear the counters, before every halt command." (Section 2). "Theorem 3. Equivalence of (integral) NMDAs on finite as well as infinite words is undecidable." "We leave open the question of whether strict containment is also undecidable for infinite words." (Section 3.2). "Theorem 4. For input discount factors λA, λD ∈ Q ∩ (1, ∞), λA-NDA A and λD-DDA D on finite or infinite words, it is decidable in PSPACE whether A(w) ≥ D(w) and whether A(w) > D(w) for all words w." "Corollary 1. There are algorithms to decide for input integral discount factors λA, λB ∈ N, λA-NDA A and λB-NDA B on finite or infinite words whether or not A(w) > B(w), A(w) ≥ B(w), or A(w) = B(w) for all words w." (Section 4).

## Sources

- Udi Boker and Guy Hefetz, "On the Comparison of Discounted-Sum Automata with Multiple Discount Factors", in *Foundations of Software Science and Computation Structures (FoSSaCS 2023)*, Lecture Notes in Computer Science 13992, Springer, 2023, pp. 371–391, doi:[10.1007/978-3-031-30829-1_18](https://doi.org/10.1007/978-3-031-30829-1_18); numbering of arXiv:2301.04086v2 ([arXiv](https://arxiv.org/abs/2301.04086v2)): Section 2 (the 0-halting problem), Theorem 1 (finite words), Theorem 2 (infinite words) and Section 3.2, Theorem 3 (equivalence), Theorem 4 and Corollary 1 (automata with a single discount factor each).
