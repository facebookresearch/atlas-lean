# Quantitative universality, inclusion and equivalence of alternating mean-payoff automata are undecidable

Alternating mean-payoff automata, read with $\mathrm{LimInfAvg}$ or $\mathrm{LimSupAvg}$ as in [Eval](mean-payoff-value-of-a-real-sequence.md), generalize the nondeterministic [weighted automata](weighted-automaton-with-rational-weights.md) of this folder and define quantitative languages $L : \Sigma^\omega \to \mathbb R$. For them, no [algorithm](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides any of the following problems: given an automaton $A$ and a rational $\nu$, whether $\nu \le L_A(w)$ for every infinite word $w$ (quantitative universality, [Universal At](quantitative-universality-at-a-threshold.md)); and given automata $A_1$ and $A_2$, whether $L_{A_1}(w) \le L_{A_2}(w)$ for every $w$ (quantitative inclusion) or $L_{A_1}(w) = L_{A_2}(w)$ for every $w$ (quantitative equivalence).

## Expansion

The source states this as the second half of its Theorem 5 (pp. 13–14). It does not define alternating mean-payoff automata but refers for them to Chatterjee, Doyen and Henzinger, *Alternating weighted automata*, in *Fundamentals of Computation Theory (FCT 2009)*, Lecture Notes in Computer Science 5699, pp. 3–13 (not read; unverified), its reference [4] (footnote 6, p. 5).

Pages needed: alternating mean-payoff automata and their quantitative languages; and the reduction from [universality of nondeterministic automata](quantitative-universality-of-nondeterministic-mean-payoff-automata.md) to universality of alternating automata (Appendix B, p. 22).

## Remarks

The source's claims beyond the statement above. The source also states that quantitative emptiness, whether $\nu \le L_A(w)$ for some infinite word $w$, is undecidable for these automata; its sketch names a reduction of nondeterministic universality to it without giving the reduction (§2, p. 5; Theorem 5, pp. 13–14; Appendix B, p. 22). Alternating $\mathrm{LimInfAvg}$ automata and alternating $\mathrm{LimSupAvg}$ automata are each closed under maximum and minimum but not under complement and sum (§2, p. 5); the two kinds together are closed under complement (Table 1 and footnote 5, p. 3).

## Depends on

- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Universal At](quantitative-universality-at-a-threshold.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantitative universality, inclusion and equivalence of nondeterministic mean-payoff automata are undecidable](quantitative-universality-of-nondeterministic-mean-payoff-automata.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the decision problems, alternating automata and their closure properties, with footnote 6 (§2, p. 5); Theorem 5 (§5, pp. 13–14); the proof sketch of Theorem 5 (Appendix B, p. 22). <https://arxiv.org/abs/1006.1492v1>
