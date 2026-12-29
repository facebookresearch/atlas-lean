# Quantitative universality, inclusion and equivalence of nondeterministic mean-payoff automata are undecidable

Let $A$, $A_1$ and $A_2$ be [weighted automata](weighted-automaton-with-rational-weights.md), not necessarily deterministic, over a common alphabet $\Sigma$, all read with the same value, $\mathrm{LimInfAvg}$ or $\mathrm{LimSupAvg}$, from [Eval](mean-payoff-value-of-a-real-sequence.md), and write $L_A$ for the [language](quantitative-language-of-a-mean-payoff-automaton.md) of $A$, so that $L_A(w)$ is the supremum of the values of the runs of $A$ over $w$. Thresholds $\nu$ are rational numbers.

**Theorem.** None of the following problems is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md):

1. *quantitative universality*: given $A$ and $\nu$, whether $\nu \le L_A(w)$ for every $w \in \Sigma^\omega$ ([Universal At](quantitative-universality-at-a-threshold.md));
2. *quantitative inclusion*: given $A_1$ and $A_2$, whether $L_{A_1}(w) \le L_{A_2}(w)$ for every $w \in \Sigma^\omega$;
3. *quantitative equivalence*: given $A_1$ and $A_2$, whether $L_{A_1}(w) = L_{A_2}(w)$ for every $w \in \Sigma^\omega$.

## Remarks

The source's claims beyond the statement above. The source obtains universality from part 2 of the [undecidability of threshold problems for blind mean-payoff games](blind-mean-payoff-games-with-a-strict-threshold-are-undecidable.md), stated with the reduction of Degorre, Doyen, Gentilini, Raskin and Toruńczyk, who state only part 1 (Appendix B, pp. 22–23). It notes that universality is the special case of inclusion in which $L_{A_1}$ is constant (§2, p. 5). The source also states that, for [alternating mean-payoff automata](quantitative-problems-of-alternating-mean-payoff-automata-are-undecidable.md), these problems are undecidable (Theorem 5, pp. 13–14).

By contrast, [quantitative nonemptiness of nondeterministic mean-payoff automata is decidable](quantitative-nonemptiness-of-nondeterministic-me.md), [all four problems are decidable for deterministic automata](decision-problems-of-deterministic-mean-payoff.md), and [for mean-payoff automaton expressions they are decidable](quantitative-problems-of-mean-payoff-automaton-expressions-are-decidable.md), which close the deterministic automata under maximum, minimum, sum and complement (Theorem 4, p. 13).

## Depends on

- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Language](quantitative-language-of-a-mean-payoff-automaton.md)
- [Universal At](quantitative-universality-at-a-threshold.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Threshold problems for blind mean-payoff games are undecidable](blind-mean-payoff-games-with-a-strict-threshold-are-undecidable.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: weighted automata, runs, quantitative languages and the decision problems (§2, pp. 4–5); Theorem 4 (§5, p. 13) and Theorem 5 (§5, pp. 13–14); the proof sketch of Theorem 5 (Appendix B, pp. 22–23). <https://arxiv.org/abs/1006.1492v1>
